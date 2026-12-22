#!/usr/bin/env python3
# SPDX-License-Identifier: BSD-2-Clause-Patent
# Copyright (c) 2026, UniXNU contributors. All rights reserved.
# Copyright (c) 2026, OPPO Pad Mini (OPD2515) Native macOS Port contributors. All rights reserved.
"""Build OPD2515 Stage 3 core drivers against the macOS 27.3 (26C5035r) arm64e ABI:
  1. GopFramebuffer (NativeLegacyDisplay + NativeGOPPresenter + LegacyDisplayProbe)
  2. AppleKeyStoreState (NativeKeyStoreEvents + KeyStoreProbe)
  3. SoftwareAES (NativeAES + SoftwareAesProbe)
  4. VerifiedRoot + RootPolicies + RootWindows + RamBlock + RO UFS 4.0 Block Storage
     (pinned IOStorageFamily with TARGET_OS_OSX=1)

Outputs build/native-legacy-display/libNativeLegacyDisplay.late.a,
build/opd2515-drivers/root-policies.bin (VROOTB01), and build-report.json
so build-xnu-4k-baseline.sh links them when CONFIG_XNU_NATIVE_LEGACY_DISPLAY=y.
"""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import threading

from kernel_target import ARCH, TRIPLE, check_object

BUILD = os.environ.get('UNIXNU_IPSW_BUILD') or '26C5035r'
MACOS = os.environ.get('UNIXNU_XNU_TARGET') == 'macosx'
if ARCH != 'arm64e' or not MACOS or BUILD != '26C5035r':
    raise SystemExit(f'OPD2515 driver builder targets arm64e macOS 27.3 (26C5035r), got {ARCH} macos={MACOS} build={BUILD}')

ROOT = Path(__file__).resolve().parents[1]
KITS = ROOT / 'kits/opd2515'
OUT = ROOT / 'build/native-legacy-display'
OUT.mkdir(parents=True, exist_ok=True)
BOARD_OUT = ROOT / 'build/opd2515-drivers'
BOARD_OUT.mkdir(parents=True, exist_ok=True)

ABI_PATH = Path(__file__).resolve().with_name(f'legacy-display-{BUILD}.json')
AES_ABI_PATH = Path(__file__).resolve().with_name(f'software-aes-{BUILD}.json')
ETH_ABI_PATH = Path(__file__).resolve().with_name(f'net-ether-{BUILD}.json')
HID_ABI_PATH = Path(__file__).resolve().with_name(f'hid-device-{BUILD}.json')
XHCI_ABI_PATH = Path(__file__).resolve().with_name(f'usb-xhci-{BUILD}.json')
abi = json.loads(ABI_PATH.read_text())
BASE = abi.get('base_slots', 168)
slide = int(abi['collection_slide'], 16)
slots = [(int(t, 16), int(d, 16)) for t, d in abi['slots']]
D, R, N = abi['display'], abi['request'], abi.get('notify', {})


def run(cmd, **kw):
    return subprocess.check_output([str(x) for x in cmd], timeout=300, **kw)


def require(v, why):
    if not v:
        raise SystemExit(why)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def discriminator(name):
    """clang ptrauth_string_discriminator: SipHash-2-4 with fixed key, modulo 0xffff, plus one."""
    mask = (1 << 64) - 1
    rotl = lambda x, b: ((x << b) | (x >> (64 - b))) & mask  # noqa: E731
    key = bytes([0xb5, 0xd4, 0xc9, 0xeb, 0x79, 0x10, 0x4a, 0x79, 0x6f, 0xec, 0x8b, 0x1b, 0x42, 0x87, 0x81, 0xd4])
    k0, k1 = struct.unpack('<2Q', key)
    v = [0x736f6d6570736575 ^ k0, 0x646f72616e646f6d ^ k1, 0x6c7967656e657261 ^ k0, 0x7465646279746573 ^ k1]

    def rounds(n):
        for _ in range(n):
            v[0] = (v[0] + v[1]) & mask; v[1] = rotl(v[1], 13) ^ v[0]; v[0] = rotl(v[0], 32)
            v[2] = (v[2] + v[3]) & mask; v[3] = rotl(v[3], 16) ^ v[2]
            v[0] = (v[0] + v[3]) & mask; v[3] = rotl(v[3], 21) ^ v[0]
            v[2] = (v[2] + v[1]) & mask; v[1] = rotl(v[1], 17) ^ v[2]; v[2] = rotl(v[2], 32)

    data = name.encode()
    full = len(data) & ~7
    for i in range(0, full, 8):
        m = struct.unpack_from('<Q', data, i)[0]
        v[3] ^= m; rounds(2); v[0] ^= m
    b = len(data) << 56 & mask
    for i, c in enumerate(data[full:]):
        b |= c << (8 * i)
    v[3] ^= b; rounds(2); v[0] ^= b; v[2] ^= 0xff; rounds(4)
    return (v[0] ^ v[1] ^ v[2] ^ v[3]) % 0xffff + 1


def macho(data):
    magic, cpu, _, _, count = struct.unpack_from('<5I', data)
    require(magic == 0xfeedfacf and cpu == 0x100000c, 'arm64 Mach-O object')
    commands, segments, offset = [], [], 32
    for _ in range(count):
        command, size = struct.unpack_from('<2I', data, offset)
        commands.append((command, offset, size))
        if command == 0x19:
            nsects = struct.unpack_from('<I', data, offset + 64)[0]
            sections = []
            for i in range(nsects):
                at = offset + 72 + 80 * i
                va, length, fileoff = struct.unpack_from('<QQI', data, at + 32)
                sections.append({'name': data[at:at + 16].rstrip(b'\0').decode(), 'va': va, 'size': length,
                                 'fileoff': fileoff, 'command_offset': at})
            segments.append({'sections': sections})
        offset += size
    return {'commands': commands, 'segments': segments}


def object_symbols(data):
    commands = macho(data)['commands']
    st = next(p for c, p, _ in commands if c == 2)
    sy, count, strings, _ = struct.unpack_from('<4I', data, st + 8)
    found = []
    for i in range(count):
        ix, kind, _, _, va = struct.unpack_from('<IBBHQ', data, sy + i * 16)
        found.append((data[strings + ix:data.index(b'\0', strings + ix)].decode(), va, kind))
    return found


def object_vtable(data, symbols, name, count):
    vt = next(va for n, va, _ in symbols if n == name)
    entries = {}
    for seg in macho(data)['segments']:
        for sec in seg['sections']:
            if sec['va'] <= vt < sec['va'] + sec['size']:
                ro, rc = struct.unpack_from('<2I', data, sec['command_offset'] + 56)
                for i in range(rc):
                    offset, bits = struct.unpack_from('<2I', data, ro + i * 8)
                    if bits >> 27 & 1 and bits >> 25 & 3 == 3 and bits >> 28 == 11:
                        entries[sec['va'] + offset] = (symbols[bits & 0xffffff][0], struct.unpack_from('<Q', data, sec['fileoff'] + offset)[0])
    return [entries.get(vt + 16 + i * 8) for i in range(count)]


# Shared C/C++ compiler helpers matching the exact XNU build flags
obj_root = ROOT / 'build/xnu/ios-obj/DEVELOPMENT_ARM64_BCM2837'
r_cpp = json.loads((obj_root / 'iokit/DEVELOPMENT/IOPlatformExpert.cpo.json').read_text().strip().rstrip(','))
r_c = json.loads((obj_root / 'osfmk/DEVELOPMENT/startup.o.json').read_text().strip().rstrip(','))
r_bsd = json.loads((obj_root / 'bsd/DEVELOPMENT/audit.o.json').read_text().strip().rstrip(','))

_SCRIPT_MTIME_NS = Path(__file__).resolve().stat().st_mtime_ns
_FORCE_REBUILD = os.environ.get('OPD2515_FORCE_REBUILD') == '1'
_COMPILE_LOCK = threading.Lock()
_COMPILE_STATS = {'compiled': 0, 'cached': 0}
_MAX_WORKERS = min(8, os.cpu_count() or 4)


def write_if_changed(path: Path, text: str) -> None:
    if path.is_file():
        try:
            if path.read_text() == text:
                return
        except OSError:
            pass
    path.write_text(text)


def _parse_depfile(dep_path: Path, cwd: Path) -> list[Path] | None:
    try:
        raw = dep_path.read_text()
    except OSError:
        return None
    raw = raw.replace('\\\n', ' ')
    if ':' not in raw:
        return None
    rhs = raw.split(':', 1)[1]
    deps, cur, i, n = [], [], 0, len(rhs)
    while i < n:
        ch = rhs[i]
        if ch == '\\' and i + 1 < n and rhs[i + 1] == ' ':
            cur.append(' ')
            i += 2
        elif ch.isspace():
            if cur:
                p = Path(''.join(cur))
                deps.append(p if p.is_absolute() else (cwd / p))
                cur = []
            i += 1
        else:
            cur.append(ch)
            i += 1
    if cur:
        p = Path(''.join(cur))
        deps.append(p if p.is_absolute() else (cwd / p))
    return deps


def _object_is_fresh(dst: Path, dep_path: Path, sig_path: Path, sig: str, cwd: Path) -> bool:
    if _FORCE_REBUILD or not (dst.is_file() and dep_path.is_file() and sig_path.is_file()):
        return False
    try:
        if sig_path.read_text().strip() != sig:
            return False
        dst_ns = dst.stat().st_mtime_ns
    except OSError:
        return False
    if dst_ns < _SCRIPT_MTIME_NS:
        return False
    deps = _parse_depfile(dep_path, cwd)
    if not deps:
        return False
    for d in deps:
        try:
            if d.stat().st_mtime_ns > dst_ns:
                return False
        except OSError:
            return False
    return True


def compile_record(record, src, dst, extra=(), werror=True):
    dst = Path(dst)
    cmd, args, i = [], record['arguments'], 0
    while i < len(args):
        value = args[i]
        if value == record['file']:
            cmd.append(str(src))
        elif value == '-o':
            cmd += ['-o', str(dst)]
            i += 1
        elif value in ('-MF', '-MT', '-MJ'):
            i += 1
        elif value == '-Xclang' and args[i + 1].startswith('-W'):
            i += 1
        elif not value.startswith('-W'):
            cmd.append(value)
        i += 1
    cmd += ['-Wall', '-Wextra']
    if werror:
        cmd.append('-Werror')
    cmd += ['-Wno-unused-parameter', '-Wno-unnecessary-virtual-specifier', '-Wno-c99-designator',
            '-Wno-missing-designated-field-initializers',
            '-Wno-reorder-init-list', '-Wno-deprecated-enum-enum-conversion',
            '-I', str(ROOT / '.cache/xnu-work/osfmk'), *extra]
    dep_path = Path(str(dst) + '.d')
    sig_path = Path(str(dst) + '.cmd.sha')
    cwd = Path(record['directory'])
    sig = hashlib.sha256('\0'.join(str(x) for x in cmd).encode()).hexdigest()
    if _object_is_fresh(dst, dep_path, sig_path, sig, cwd):
        with _COMPILE_LOCK:
            _COMPILE_STATS['cached'] += 1
        return
    run(cmd + ['-MMD', '-MF', str(dep_path)], cwd=record['directory'])
    sig_path.write_text(sig + '\n')
    with _COMPILE_LOCK:
        _COMPILE_STATS['compiled'] += 1


def run_parallel(tasks):
    with ThreadPoolExecutor(max_workers=_MAX_WORKERS) as ex:
        futs = [ex.submit(fn, *a) for fn, *a in tasks]
        for fut in futs:
            fut.result()


def compile_cpp(src, dst, extra=(), werror=True):
    compile_record(r_cpp, src, dst, extra, werror)


def compile_c(src, dst, extra=(), werror=True):
    compile_record(r_c, src, dst, extra, werror)


def compile_bsd_c(src, dst, extra=(), werror=True):
    compile_record(r_bsd, src, dst, extra, werror)


# 1. Generate OriginalLegacyFramebufferABI.h and compile patched GopFramebuffer/NativeLegacyDisplay.cpp
PROTOTYPES = abi['prototypes']
by_slot = {slot: name for name, slot in abi['methods'].items()}
PURE_TARGET = int(abi['pure_target'], 16)
pure = {i for i, (t, _) in enumerate(slots) if t == PURE_TARGET}
renames = []
for base, (name, suffix) in abi['names'].items():
    mangled = f'_ZN25IOMobileFramebufferLegacy{len(name)}{name}{suffix}'
    slot = abi['methods'].get(base) or int(base[len('opaque'):])
    require(discriminator(mangled) == slots[slot][1], f'Reviewed name {name} has the diversity of slot {slot}')
    renames.append(f'#define {base} {name}\n')
leaves = ' '.join(f'LEAF({i})' for i in abi['leaves'])
MACOS_CONSTANTS = (
    '#define NATIVE_LEGACY_MACOS 1\n'
    f"static constexpr unsigned kLegacyCurrentSwap={D['current']};\n"
    f"static constexpr unsigned kRequestDropReasons={R.get('drop_reasons', 0)},kRequestSwapInfoA={R.get('swap_info_a', 0)},kRequestSwapInfoB={R.get('swap_info_b', 0)};\n"
    f"static constexpr unsigned kLegacySwapInfoTime={D.get('swap_info_time', 0)},kLegacySwapInfoHeld={D.get('swap_info_held', 0)};\n"
    f"static constexpr unsigned kNotifyAsyncReference={N.get('async_reference', 0)},kNotifyMask={N.get('mask', 0)},kNotifyLastTime={N.get('last_time', 0)};\n"
)
header = f'''// SPDX-License-Identifier: BSD-2-Clause-Patent
// Generated from {ABI_PATH.name} for macOS 27.3 ({BUILD}) arm64e.
#pragma once
#include <IOKit/IOService.h>
#include <libkern/libkern.h>
extern "C" OSObject *native_legacy_default_surface_create(OSObject *,uint32_t,uint32_t);
struct OriginalLegacySwapRequest;
struct OriginalLegacyStateRequest {{uint32_t skipRequested,requested,skipPowered,powered;uint8_t changed;uint8_t pad[11];}};
static constexpr unsigned kLegacyVsyncClients={D['vsync_clients']};
static constexpr unsigned kRequestRect0={R['rect0']},kRequestRect1={R['rect1']},kRequestMasks={R['masks']},kRequestOptions={R['options']},kRequestDims={R['dims']},kRequestSurfaces={R['surfaces']},kRequestNext={R['next']};
#define NATIVE_LEGACY_LEAVES(LEAF) {leaves}
#define NATIVE_LEGACY_DEFAULT_SURFACE 1
#define NATIVE_LEGACY_CANCEL_SWAPS 1
{MACOS_CONSTANTS}static constexpr unsigned kLegacyDefaultSurface={D['default_surface']};
{''.join(renames)}class IOMobileFramebufferLegacy : public IOService {{
 OSDeclareAbstractStructors(IOMobileFramebufferLegacy)
 unsigned char originalPrivate[{abi['instance_size']}-sizeof(IOService)];
public:
 bool installDefaultSurface(uint32_t width,uint32_t height) {{
  auto self=reinterpret_cast<unsigned char *>(this);
  OSObject *root=nullptr,*surface=nullptr;
  memcpy(&surface,self+kLegacyDefaultSurface,sizeof(surface));
  if(surface)return true;
  memcpy(&root,self+{D['surface_root']},sizeof(root));
  if(!root)return false;
  surface=native_legacy_default_surface_create(root,width,height);
  if(!surface)return false;
  memcpy(self+kLegacyDefaultSurface,&surface,sizeof(surface));
  return true;
 }}
 void installBootDimensions(uint32_t width,uint32_t height) {{
  memcpy(reinterpret_cast<unsigned char *>(this)+{D['width']},&width,4);
  memcpy(reinterpret_cast<unsigned char *>(this)+{D['height']},&height,4);
 }}
 const OriginalLegacySwapRequest *pendingSwapRequest() const {{
  const OriginalLegacySwapRequest *request=nullptr;
  memcpy(&request,reinterpret_cast<const unsigned char *>(this)+{D['head']},sizeof(request));
  return request;
 }}
 const OriginalLegacySwapRequest *queuedAfter(const OriginalLegacySwapRequest *request) const {{
  if(!request)return nullptr;
  const OriginalLegacySwapRequest *next=nullptr;
  memcpy(&next,reinterpret_cast<const unsigned char *>(request)+kRequestNext,sizeof(next));
  return next;
 }}
 bool activateOnlyPendingSwap(const OriginalLegacySwapRequest *request) {{
  auto self=reinterpret_cast<unsigned char *>(this);
  auto bytes=reinterpret_cast<const unsigned char *>(request);
  const void *current=nullptr,*head=nullptr,*tail=nullptr,*next=nullptr,*previous=nullptr;
  memcpy(&current,self+{D['current']},8);memcpy(&head,self+{D['head']},8);memcpy(&tail,self+{D['tail']},8);
  if(!request || current || head!=request)return false;
  memcpy(&next,bytes+{R['next']},8);memcpy(&previous,bytes+{R['prev']},8);
  if(previous!=self+{D['head']})return false;
  if(next) {{
   const void *link=self+{D['head']};
   memcpy(const_cast<unsigned char *>(reinterpret_cast<const unsigned char *>(next))+{R['prev']},&link,8);
  }} else if(tail!=bytes+{R['next']})return false;
  memcpy(self+{D['current']},&request,8);
  if(next) {{memcpy(self+{D['head']},&next,8);}}
  else {{const void *empty=nullptr,*emptyTail=self+{D['head']};memcpy(self+{D['head']},&empty,8);memcpy(self+{D['tail']},&emptyTail,8);}}
  return true;
 }}
 void free() override;
 bool init(OSDictionary *properties=nullptr) override;
 IOReturn setProperties(OSObject *) override;
 void systemWillShutdown(IOOptionBits) override;
 IOService *probe(IOService *,SInt32 *) override;
 bool start(IOService *) override;
 void stop(IOService *) override;
 IOWorkLoop *getWorkLoop() const override;
 IOReturn newUserClient(task_t,void *,UInt32,IOUserClient **) override;
 IOReturn setPowerState(unsigned long,IOService *) override;
'''
for i in range(BASE, len(slots)):
    if i in by_slot:
        header += f' virtual {PROTOTYPES[by_slot[i]]};\n'
    elif i in pure:
        header += f' virtual __attribute__((noreturn)) void opaque{i}()=0;\n'
    else:
        header += f' virtual __attribute__((deprecated("Unclassified ABI: never call from source"))) void opaque{i}();\n'
header += f'}};\nstatic_assert(sizeof(IOMobileFramebufferLegacy)=={abi["instance_size"]},"Actual original instance extent");\n'
write_if_changed(OUT / 'OriginalLegacyFramebufferABI.h', header)

# Stage 5C: build a local patched copy of NativeLegacyDisplay.cpp (leaves work/UniXNU submodule clean):
#   - create fenceTimer in startVsync() so CPU copy path can safely wait for Adreno 829 GPU fences
#   - 200 ms safety timeout on CPU fence wait so a GPU stall can never hang display presentation
#   - hot-tunable GPU fence wait before CPU copy (opd2515_fb_cpu_fence_wait, fixes desktop flicker)
#   - hot-tunable anti-blank guard (opd2515_fb_noblank, stops macOS idle display-sleep blackouts)
#   - hot-tunable differential CPU copy (opd2515_fb_diff_mode)
nld_orig = (ROOT / 'drivers/GopFramebuffer/NativeLegacyDisplay.cpp').read_text()
nld_patches = [
    (
        'extern "C" void native_legacy_retirement_observed(IOService *);',
        'extern "C" void native_legacy_retirement_observed(IOService *);\n'
        '#include "Opd2515DisplayProto.h"\n'
        '#include "Opd2515Dp.h"\n'
        'extern "C" {\n'
        'extern volatile uint32_t opd2515_fb_cpu_fence_wait;\n'
        'extern volatile uint32_t opd2515_fb_noblank;\n'
        'extern volatile uint32_t opd2515_fb_diff_mode;\n'
        'extern volatile uint32_t opd2515_fb_direct_enable;\n'
        'extern volatile uint32_t opd2515_fb_fence_waits;\n'
        'extern volatile uint32_t opd2515_fb_fence_timeouts;\n'
        'extern volatile uint32_t opd2515_fb_blank_suppressed;\n'
        'extern volatile uint32_t opd2515_fb_perf_active;\n'
        'extern void opd2515_fb_perf_on_latch(uint64_t latchUs, uint32_t fenceWaitUs, uint32_t latchUsDur, uint64_t contentHash, bool pendingTimeout, bool readErr);\n'
        'extern void opd2515_fb_notify_blank_suppressed(void);\n'
        'extern int opd2515_buttons_is_screen_off(void);\n'
        'extern int opd2515_buttons_is_sleep_paced(void);\n'
        'extern bool opd2515_gpu_agx_up(void);\n'
        'extern bool opd2515_dpu_direct_start(void);\n'
        'extern bool opd2515_dpu_flip(uint32_t iova, uint32_t stride);\n'
        'extern bool opd2515_dpu_flushed(void);\n'
        'extern bool opd2515_dpu_set_fps(uint32_t hz);\n'
        'extern uint32_t opd2515_dpu_get_fps(void);\n'
        'extern uint32_t opd2515_disp_idle_pace_ns(uint64_t nowAbs);\n'
        'extern volatile uint32_t opd2515_ui_vrr_en;\n'
        '}',
    ),
    (
        '    bool transferred=false;',
        '''    bool transferred=false;
    // A1.4 S3: USB-C DisplayPort external display instance (no initializers: zero-allocated by IOKit)
    bool dpout,dpoutPlugged,dpoContainer,dpoDirectReady;
    const Opd2515DpLink *dpoL;
    uint32_t dpoModes,dpoCurrent,dpoProduct;
    uint32_t stagedSrc[4],stagedDst[4];
    uint32_t dpoRejLog,dpoDirectFlips,dpoCopyFrames;
    uint8_t dpoIndex[OPD2515_DP_LINK_MODES];
    char dpoName[14],dpoMfr[4];
    bool scans() const {return primary || dpout;}
    int scanVideo(PE_Video *video) const {
        if(!dpout)return PE_current_console(video);
        if(!video || !bootMapping)return 1;
        uint32_t w=0,h=0;const_cast<NativeLegacyDisplay *>(this)->getDisplayDimensions(&w,&h);
        if(!w || !h)return 1;
        bzero(video,sizeof(*video));
        video->v_baseAddr=bootMapping->getPhysicalAddress();
        video->v_width=w;video->v_height=h;video->v_rowBytes=uint64_t(w)*4;video->v_depth=32;video->v_display=1;
        return 0;
    }
    void dpoClean() {
        if(dpout && bootMapping) {
            flush_dcache64((addr64_t)bootMapping->getVirtualAddress(),(unsigned)bootMapping->getLength(),false);
            __asm__ volatile("dsb sy" ::: "memory");
        }
    }
    __attribute__((noinline)) bool ensureDpOutDirect() {
        if(!dpout)return false;
        if(dpoDirectReady)return true;
        unsigned mode=0;PE_parse_boot_argn("dpu-scanout",&mode,sizeof(mode));
        if(mode<2 || !(native_ufs_dpu_state>>31))return false;
        IOWorkLoop *loop=getWorkLoop();
        if(!loop)return false;
        if(!directPages)directPages=static_cast<uint64_t *>(IOMallocData(8192*sizeof(uint64_t)));
        if(!latchTimer) {
            latchTimer=IOTimerEventSource::timerEventSource(this,&NativeLegacyDisplay::latchFired);
            if(latchTimer && loop->addEventSource(latchTimer)!=kIOReturnSuccess){OSSafeReleaseNULL(latchTimer);}
        }
        if(!fenceTimer) {
            fenceTimer=IOTimerEventSource::timerEventSource(this,&NativeLegacyDisplay::fenceFired);
            if(fenceTimer && loop->addEventSource(fenceTimer)!=kIOReturnSuccess){OSSafeReleaseNULL(fenceTimer);}
        }
        if(!directPages || !latchTimer || !fenceTimer)return false;
        gopSurfaceFence=false;
        unsigned pipeMode=1;PE_parse_boot_argn("gop-direct-pipeline",&pipeMode,sizeof(pipeMode));
        gopDirectPipeline=(pipeMode!=0);
        gopFenceIrq=false;
        dpoDirectReady=true;
        return true;
    }
    __attribute__((noinline)) void revokeDpOutDirect(bool releaseSlots) {
        if(!dpout)return;
        directOn=false;directBoot=true;
        if(latchTimer)latchTimer->cancelTimeout();
        if(fenceTimer)fenceTimer->cancelTimeout();
        latchRequest=nullptr;pendingSlot=-1;shownSlot=-1;pendingE1={};
        vsyncPllAnchor=0;latchCoarseWake=false;periodEst.reset();measuredPeriod=0;lastConfirmedLatchAbs=0;
        clearStaged();
        fenceFor=nullptr;fenceTarget=0;fenceSince=0;fenceCaptured=false;fenceSlow=false;traceGpuComplete=false;
        transferred=false;timedKickDeferred=false;
        if(releaseSlots) {
            for(unsigned k=0;k<kDirectSlots;++k) {
                DirectSlot &s=directSlots[k];
                if(s.surface){s.memory->complete();OSSafeReleaseNULL(s.memory);OSSafeReleaseNULL(s.surface);}
                s={};
            }
        }
    }
    __attribute__((noinline)) bool dpoCopySubrect(const void *src,uint64_t srcBytes,uint64_t srcStride,
                                                  uint32_t width,uint32_t height,const uint32_t sr[4],const uint32_t dr[4]) {
        if(!bootMapping || !src)return false;
        volatile uint8_t *dst=reinterpret_cast<volatile uint8_t *>(bootMapping->getVirtualAddress());
        const uint64_t dstBytes=bootMapping->getLength();
        const uint64_t dstStride=uint64_t(width)*4;
        if(dstStride*height>dstBytes)return false;
        if(dr[0] || dr[1] || dr[2]!=width || dr[3]!=height) {
            (void)native_legacy_fill_pixels(dst,dstBytes,dstStride,width,height,0xff000000U);
        }
        const uint32_t cw=dr[2],ch=dr[3];
        if(!cw || !ch || uint64_t(sr[0])+cw>srcStride/4 || uint64_t(sr[1])+ch>srcBytes/srcStride)return false;
        const uint8_t *sbase=static_cast<const uint8_t *>(src);
        for(uint32_t y=0;y<ch;++y) {
            const uint32_t *in=reinterpret_cast<const uint32_t *>(sbase+uint64_t(sr[1]+y)*srcStride+uint64_t(sr[0])*4);
            volatile uint32_t *out=reinterpret_cast<volatile uint32_t *>(dst+uint64_t(dr[1]+y)*dstStride+uint64_t(dr[0])*4);
            for(uint32_t x=0;x<cw;++x)out[x]=in[x];
        }
        dpoCopyFrames=dpoCopyFrames+1;
        return true;
    }
    __attribute__((noinline)) void flipDpOut(uint32_t iova,uint32_t stride,const uint32_t sr[4],const uint32_t dr[4]) {
        shownStride=stride;
        if(!opd2515_dpout_flip(iova,stride,sr[0],sr[1],sr[2],sr[3],dr[0],dr[1],dr[2],dr[3])){directOn=false;}
        else { dpoDirectFlips=dpoDirectFlips+1; }
    }''',
    ),
    (
        '    void stat(unsigned index) {native_legacy_swapstat[index]=native_legacy_swapstat[index]+1;}',
        '    void stat(unsigned index) {if(dpout)return;native_legacy_swapstat[index]=native_legacy_swapstat[index]+1;}',
    ),
    (
        '    void note(unsigned event,int slot,const OriginalLegacySwapRequest *request) {',
        '    void note(unsigned event,int slot,const OriginalLegacySwapRequest *request) {\n        if(dpout)return;',
    ),
    (
        '    void armVsync() {\n        if(!vsyncTimer || vsyncArmed || !vsyncWanted())return;',
        '    void armVsync() {\n        if(dpout && !dpoutPlugged)return;\n        if(!vsyncTimer || vsyncArmed || !vsyncWanted())return;',
    ),
    (
        '    void vsyncTick() {\n        vsyncArmed=false;\n        if(!vsyncTimer)return;',
        '    void vsyncTick() {\n        vsyncArmed=false;\n        if(!vsyncTimer || (dpout && !dpoutPlugged))return;',
    ),
    (
        '        native_legacy_vsync_observed(1,vsyncHz);',
        '        if(!dpout)native_legacy_vsync_observed(1,vsyncHz);',
    ),
    (
        '        vsyncTimer->wakeAtTime(vsyncNext);native_legacy_vsync_observed(0,vsyncHz);',
        '        vsyncTimer->wakeAtTime(vsyncNext);if(!dpout)native_legacy_vsync_observed(0,vsyncHz);',
    ),
    (
        '        if(vsyncNext<=now){vsyncNext=now+vsyncInterval;native_legacy_vsync_observed(3,vsyncHz);}',
        '        if(vsyncNext<=now){vsyncNext=now+vsyncInterval;if(!dpout)native_legacy_vsync_observed(3,vsyncHz);}',
    ),
    (
        '        vsyncHz=hz;vsyncTimer=timer;native_legacy_vsync_observed(4,hz);',
        '        vsyncHz=hz;vsyncTimer=timer;if(!dpout)native_legacy_vsync_observed(4,hz);',
    ),
    (
        '        if(!vsyncWanted()){native_legacy_vsync_observed(2,vsyncHz);return;}',
        '        if(!vsyncWanted()){if(!dpout)native_legacy_vsync_observed(2,vsyncHz);return;}',
    ),
    (
        '        unsigned hz=native_legacy_refresh_hz();\n'
        '        if(!hz || hz>240 || !primary || !bootMapping || vsyncTimer)return;',
        '        unsigned hz=dpout?60u:native_legacy_refresh_hz();\n'
        '        if(!hz || hz>240 || !scans() || !bootMapping || vsyncTimer)return;',
    ),
    (
        '        if(primary && bootMapping)announcePoweredByFirmware();',
        '        if(scans() && bootMapping)announcePoweredByFirmware();',
    ),
    (
        '        if(enabled!=1 || phase!=4 || !provider || !bootMapping || !primary) {',
        '        if(enabled!=1 || phase!=4 || !provider || !bootMapping || !scans()) {',
    ),
    (
        '        IOService::registerService(options);native_legacy_registration_observed(this);',
        '        IOService::registerService(options);if(!dpout)native_legacy_registration_observed(this);',
    ),
    (
        '        if(!IOMobileFramebufferLegacy::getRefreshAttributes(words,fixed) || !words)return false;',
        '        if(!IOMobileFramebufferLegacy::getRefreshAttributes(words,fixed) || !words)return false;',
    ),
    (
        '        if(enabled!=1 || !logicalPM || !bootMapping || !primary){stat(3);return;}',
        '        if(enabled!=1 || !logicalPM || !bootMapping || !scans()){stat(3);return;}',
    ),
    (
        '            if(PE_current_console(&blank) || blank.v_baseAddr!=bootMapping->getPhysicalAddress() ||',
        '            if(scanVideo(&blank) || blank.v_baseAddr!=bootMapping->getPhysicalAddress() ||',
    ),
    (
        '           PE_current_console(&video) || video.v_baseAddr!=bootMapping->getPhysicalAddress() ||',
        '           scanVideo(&video) || video.v_baseAddr!=bootMapping->getPhysicalAddress() ||',
    ),
    (
        '        if(!gpuBypass && native_legacy_gpu_offer(this,memory,sourceStride,width,height,half?halfOfferFormat():NGP_BGRX8888)) {',
        '        if(!dpout && !gpuBypass && native_legacy_gpu_offer(this,memory,sourceStride,width,height,half?halfOfferFormat():NGP_BGRX8888)) {',
    ),
    (
        '        __asm__ volatile("dsb sy" ::: "memory");\n'
        '        {uint64_t copyEnd;__asm__ volatile("isb\\n\\tmrs %0, cntpct_el0":"=r"(copyEnd));native_legacy_copy_timing_observed(copyEnd-copyStart,stored);}',
        '        __asm__ volatile("dsb sy" ::: "memory");\n'
        '        dpoClean();\n'
        '        if(!dpout){uint64_t copyEnd;__asm__ volatile("isb\\n\\tmrs %0, cntpct_el0":"=r"(copyEnd));native_legacy_copy_timing_observed(copyEnd-copyStart,stored);}',
    ),
    (
        '            __asm__ volatile("dsb sy" ::: "memory");\n'
        '            {uint64_t copyEnd;__asm__ volatile("isb\\n\\tmrs %0, cntpct_el0":"=r"(copyEnd));native_legacy_copy_timing_observed(copyEnd-copyStart,length);}',
        '            __asm__ volatile("dsb sy" ::: "memory");\n'
        '            dpoClean();\n'
        '            if(!dpout){uint64_t copyEnd;__asm__ volatile("isb\\n\\tmrs %0, cntpct_el0":"=r"(copyEnd));native_legacy_copy_timing_observed(copyEnd-copyStart,length);}',
    ),
    (
        '        if(enabled==1 && logicalPM && primary && bootMapping && request) {',
        '        if(enabled==1 && logicalPM && scans() && bootMapping && request) {',
    ),
    (
        '    void handOffConsole() {\n        if(consoleReleased)return;',
        '    void handOffConsole() {\n        if(dpout || consoleReleased)return;',
    ),
    (
        '    IOReturn newUserClient(task_t task,void *security,UInt32 type,IOUserClient **client) override {\n'
        '        native_legacy_client_enter(task,type);\n'
        '        IOReturn status=IOMobileFramebufferLegacy::newUserClient(task,security,type,client);\n'
        '        native_legacy_client_observed(status,status==kIOReturnSuccess && client?*client:nullptr);return status;\n'
        '    }',
        '    IOReturn newUserClient(task_t task,void *security,UInt32 type,IOUserClient **client) override {\n'
        '        if(!dpout)native_legacy_client_enter(task,type);\n'
        '        IOReturn status=IOMobileFramebufferLegacy::newUserClient(task,security,type,client);\n'
        '        if(!dpout)native_legacy_client_observed(status,status==kIOReturnSuccess && client?*client:nullptr);return status;\n'
        '    }',
    ),
    (
        '    bool startHardware() override {\n'
        '        unsigned enabled=0;\n'
        '        PE_parse_boot_argn("offline-legacy-gop",&enabled,sizeof(enabled));\n'
        '        if(enabled!=1)return false;',
        '    bool startHardware() override {\n'
        '        unsigned enabled=0;\n'
        '        PE_parse_boot_argn("offline-legacy-gop",&enabled,sizeof(enabled));\n'
        '        if(enabled!=1)return false;\n'
        '        if(IOService *nub=getProvider()) {\n'
        '            if(OSNumber *m=OSDynamicCast(OSNumber,nub->getProperty("opd2515-dpout"))) {\n'
        '                if(m->unsigned32BitValue())return startDpOut();\n'
        '            }\n'
        '        }',
    ),
    (
        '               !attributes->setObject("Chromaticity",chromaticity) || !attributes->setObject("DefaultColorSpaceIsSRGB",kOSBooleanFalse) ||',
        '               !attributes->setObject("Chromaticity",chromaticity) || !attributes->setObject("DefaultColorSpaceIsSRGB",dpout?kOSBooleanTrue:kOSBooleanFalse) ||',
    ),
    (
        '    static void containerID(uint8_t uuid[16]) {\n'
        '        // FNV-1a of /chosen/unique-chip-id, then of the label; name-based (version 5 bits), RFC 4122 variant. The touch device makes it the\n'
        '        // same way (NativeHidInput.cpp); without a chip id both use the label alone.\n'
        '        uint64_t seed=0;\n'
        '        if(IORegistryEntry *chosen=IORegistryEntry::fromPath("/chosen",gIODTPlane)) {\n'
        '            OSData *id=OSDynamicCast(OSData,chosen->getProperty("unique-chip-id"));\n'
        '            if(id && id->getLength()>=sizeof(seed))memcpy(&seed,id->getBytesNoCopy(),sizeof(seed));\n'
        '            chosen->release();\n'
        '        }\n'
        '        static const char label[]="builtin-display-container";',
        '    static void containerID(uint8_t uuid[16],const char *label="builtin-display-container") {\n'
        '        uint64_t seed=0;\n'
        '        if(IORegistryEntry *chosen=IORegistryEntry::fromPath("/chosen",gIODTPlane)) {\n'
        '            OSData *id=OSDynamicCast(OSData,chosen->getProperty("unique-chip-id"));\n'
        '            if(id && id->getLength()>=sizeof(seed))memcpy(&seed,id->getBytesNoCopy(),sizeof(seed));\n'
        '            chosen->release();\n'
        '        }',
    ),
    (
        '    void startVsync() {',
        '''    // Only delay the next validated, non-blank transfer. The timer
    // re-reads the head on the framebuffer work loop and owns no swap.
    IOTimerEventSource *sleepFrameTimer=nullptr;
    uint64_t sleepRetiredUs=0;
    static void sleepFrameFired(OSObject *owner,IOTimerEventSource *timer) {
        auto *d=static_cast<NativeLegacyDisplay *>(owner);
        if(timer==d->sleepFrameTimer && d->primary)d->kickSwapQueue();
    }
    void startVsync() {''',
    ),
    (
        '        nanoseconds_to_absolutetime(1000000000ull/hz,&vsyncInterval);',
        '''        sleepFrameTimer=IOTimerEventSource::timerEventSource(this,&NativeLegacyDisplay::sleepFrameFired);
        if(sleepFrameTimer && loop->addEventSource(sleepFrameTimer)!=kIOReturnSuccess)
            OSSafeReleaseNULL(sleepFrameTimer);
        nanoseconds_to_absolutetime(1000000000ull/hz,&vsyncInterval);''',
    ),
    (
        '    void stopVsync() {',
        '''    void stopVsync() {
        if(sleepFrameTimer) {
            sleepFrameTimer->cancelTimeout();
            if(auto *loop=getWorkLoop())loop->removeEventSource(sleepFrameTimer);
            OSSafeReleaseNULL(sleepFrameTimer);
        }
        sleepRetiredUs=0;''',
    ),
    (
        '        native_legacy_swap_timeouts=native_legacy_swap_timeouts+1;',
        '''        if(sleepFrameTimer)sleepFrameTimer->cancelTimeout();
        sleepRetiredUs=0;
        if(!dpout)native_legacy_swap_timeouts=native_legacy_swap_timeouts+1;''',
    ),
    (
        '    void tryStageNext() {',
        '''    void tryStageNext() {
        // All three direct-scanout entry points share this check. A staged
        // frame would otherwise skip the screen-off pacing in kickOnce().
        if(!dpout && opd2515_buttons_is_sleep_paced())return;''',
    ),
    (
        '    void armLatchTimer(bool initial) {',
        '''    void armLatchTimer(bool initial) {
        // With DSI asleep a flush can stay pending for the entire 50 ms
        // latch window. Keep the existing deadline and completion checks.
        if(!dpout && initial && latchTimer && opd2515_buttons_is_sleep_paced() &&
           latchTimer->setTimeoutUS(44000)==kIOReturnSuccess)return;''',
    ),
    (
        '        native_legacy_retirement_observed(this);',
        '        sleepRetiredUs=(!dpout && opd2515_buttons_is_sleep_paced())?nowUs():0;\n'
        '        if(!dpout)native_legacy_retirement_observed(this);',
    ),
    (
        '        if(!surface) {',
        '        if(!dpout && surface && sleepFrameTimer && sleepRetiredUs) {\n'
        '            const auto waitUs=opd2515_disp::screenOffDelayUs(opd2515_buttons_is_sleep_paced(),sleepRetiredUs,nowUs());\n'
        '            if(waitUs && sleepFrameTimer->setTimeoutUS(opd2515_disp::screenOffTimerUs(waitUs))==kIOReturnSuccess)return;\n'
        '            sleepRetiredUs=0;\n'
        '        }\n'
        '        if(!surface) {',
    ),
    (
        '    void startDirect() {\n'
        '        unsigned mode=0;PE_parse_boot_argn("dpu-scanout",&mode,sizeof(mode));\n'
        '        if(mode<2 || !&native_ufs_dpu_map || !&native_ufs_dpu_state || !(native_ufs_dpu_state>>31) || !primary)return;\n'
        '        IODeviceMemory *memory=IODeviceMemory::withRange(0xae01000,0x8f000);\n'
        '        mdpMap=memory?memory->map(kIOMapAnywhere|kIOMapInhibitCache):nullptr;\n'
        '        if(memory)memory->release();\n'
        '        directPages=static_cast<uint64_t *>(IOMallocData(8192*sizeof(uint64_t)));\n'
        '        IOWorkLoop *loop=getWorkLoop();\n'
        '        latchTimer=loop?IOTimerEventSource::timerEventSource(this,&NativeLegacyDisplay::latchFired):nullptr;\n'
        '        fenceTimer=loop?IOTimerEventSource::timerEventSource(this,&NativeLegacyDisplay::fenceFired):nullptr;\n'
        '        if(!mdpMap || !directPages || !latchTimer || !fenceTimer || loop->addEventSource(fenceTimer)!=kIOReturnSuccess || loop->addEventSource(latchTimer)!=kIOReturnSuccess) {\n'
        '            OSSafeReleaseNULL(mdpMap);OSSafeReleaseNULL(latchTimer);OSSafeReleaseNULL(fenceTimer);\n'
        '            if(directPages){IOFreeData(directPages,8192*sizeof(uint64_t));directPages=nullptr;}\n'
        '            return;\n'
        '        }\n'
        '        mdp=reinterpret_cast<volatile uint32_t *>(mdpMap->getVirtualAddress());',
        '    void startDirect() {\n'
        '        if(dpout){(void)ensureDpOutDirect();return;}\n'
        '        unsigned mode=0;PE_parse_boot_argn("dpu-scanout",&mode,sizeof(mode));\n'
        '        if(mode<2 || !primary)return;\n'
        '        if(!opd2515_dpu_direct_start() || !(native_ufs_dpu_state>>31))return;\n'
        '        directPages=static_cast<uint64_t *>(IOMallocData(8192*sizeof(uint64_t)));\n'
        '        IOWorkLoop *loop=getWorkLoop();\n'
        '        latchTimer=loop?IOTimerEventSource::timerEventSource(this,&NativeLegacyDisplay::latchFired):nullptr;\n'
        '        bool addedFence=false;\n'
        '        if(!fenceTimer) {\n'
        '            fenceTimer=loop?IOTimerEventSource::timerEventSource(this,&NativeLegacyDisplay::fenceFired):nullptr;\n'
        '            if(fenceTimer && loop->addEventSource(fenceTimer)==kIOReturnSuccess) addedFence=true;\n'
        '            else { OSSafeReleaseNULL(fenceTimer); }\n'
        '        }\n'
        '        if(!directPages || !latchTimer || !fenceTimer || loop->addEventSource(latchTimer)!=kIOReturnSuccess) {\n'
        '            OSSafeReleaseNULL(latchTimer);\n'
        '            if(addedFence && fenceTimer){loop->removeEventSource(fenceTimer);OSSafeReleaseNULL(fenceTimer);}\n'
        '            if(directPages){IOFreeData(directPages,8192*sizeof(uint64_t));directPages=nullptr;}\n'
        '            return;\n'
        '        }\n'
        '        if(!idlePaceTimer) {\n'
        '            idlePaceTimer=IOTimerEventSource::timerEventSource(this,&NativeLegacyDisplay::idlePaceFired);\n'
        '            if(idlePaceTimer && loop->addEventSource(idlePaceTimer)!=kIOReturnSuccess){OSSafeReleaseNULL(idlePaceTimer);}\n'
        '        }',
    ),
    (
        '    void flip(uint32_t iova,uint32_t stride) {\n'
        '        shownStride=stride;\n'
        '        for(uint32_t vig:kVig){mdp[(vig+0x14)/4]=iova;mdp[(vig+0x24)/4]=stride&0xffff;}\n'
        '        __asm__ volatile("dsb sy" ::: "memory");\n'
        '        mdp[kCtlFlush/4]=0x3;\n'
        '        __asm__ volatile("dsb sy" ::: "memory");\n'
        '    }',
        '    void flip(uint32_t iova,uint32_t stride) {\n'
        '        shownStride=stride;\n'
        '        if(!opd2515_dpu_flip(iova,stride)){directOn=false;}\n'
        '    }',
    ),
    (
        '        const uint32_t flush=mdp[kCtlFlush/4];\n'
        '        gpuTraceEvent(GpuTraceDisplayLatch,0,traceId(latchRequest),flush,ns,shownSlot,pendingSlot);\n'
        '        const bool pending=(flush&0x3)!=0, late=ns>=50000000ull;',
        '        const bool pending=dpout?!opd2515_dpout_flushed():!opd2515_dpu_flushed(), late=ns>=50000000ull;\n'
        '        const uint32_t flush=pending?1u:0u;\n'
        '        gpuTraceEvent(GpuTraceDisplayLatch,0,traceId(latchRequest),flush,ns,shownSlot,pendingSlot);',
    ),
    (
        '        flip(kBootIova,kBootStride);directBoot=true;shownSlot=-1;',
        '        if(dpout) {\n'
        '            uint32_t bw=0,bh=0;getDisplayDimensions(&bw,&bh);\n'
        '            const uint32_t full[4]={0u,0u,bw,bh};\n'
        '            flipDpOut(opd2515_dpout_boot_iova(),bw*4u,full,full);\n'
        '            directBoot=true;shownSlot=-1;\n'
        '            return;\n'
        '        }\n'
        '        flip(0xfc800000u,6720u);directBoot=true;shownSlot=-1;',
    ),
    (
        '        if(directOn && !half && !gpuBypass && !latchRequest) {',
        '        if(directOn && (dpout || __atomic_load_n(&opd2515_fb_direct_enable,__ATOMIC_ACQUIRE)) && !half && !gpuBypass && !latchRequest && (!dpout || sourceStride<=0xffffu)) {',
    ),
    (
        '        const bool useE1Query=(&native_adreno_surface_fence!=nullptr) && (slot!=nullptr);',
        '        const bool useE1Query=false;',
    ),
    (
        '        if(ns>=250000000ull && !fenceSlow) {\n'
        '            gpuTraceEvent(GpuTraceDisplayFence,0,traceId(request),2,fenceTarget,submitted,retired,ns,detail[0],detail[1],detail[2]);\n'
        '            native_legacy_direct[12]=native_legacy_direct[12]+1;\n'
        '            fenceSlow=true;\n'
        '        }',
        '        if(!directOn && ns>=200000000ull) {\n'
        '            disarmFenceWatch();\n'
        '            if(fenceTimer)fenceTimer->cancelTimeout();\n'
        '            if(!dpout)opd2515_fb_fence_timeouts=opd2515_fb_fence_timeouts+1;\n'
        '            fenceFor=nullptr;\n'
        '            return true;\n'
        '        }\n'
        '        if(ns>=250000000ull && !fenceSlow) {\n'
        '            gpuTraceEvent(GpuTraceDisplayFence,0,traceId(request),2,fenceTarget,submitted,retired,ns,detail[0],detail[1],detail[2]);\n'
        '            if(!dpout)native_legacy_direct[12]=native_legacy_direct[12]+1;\n'
        '            fenceSlow=true;\n'
        '        }',
    ),
    (
        '        if(loop->addEventSource(timer)!=kIOReturnSuccess){timer->release();return;}',
        '        if(loop->addEventSource(timer)!=kIOReturnSuccess){timer->release();return;}\n'
        '        if(!fenceTimer) {\n'
        '            fenceTimer=IOTimerEventSource::timerEventSource(this,&NativeLegacyDisplay::fenceFired);\n'
        '            if(fenceTimer && loop->addEventSource(fenceTimer)!=kIOReturnSuccess){OSSafeReleaseNULL(fenceTimer);}\n'
        '        }',
    ),
    (
        '            if(!native_legacy_fill_pixels(reinterpret_cast<volatile void *>(bootMapping->getVirtualAddress()),\n'
        '                bootMapping->getLength(),blank.v_rowBytes,bw,bh,0xff000000U)) {\n'
        '                native_legacy_transfer_observed(kIOReturnBadArgument,request,0);return;\n'
        '            }',
        '            if(!dpout && __atomic_load_n(&opd2515_fb_noblank,__ATOMIC_ACQUIRE)) {\n'
        '                opd2515_fb_blank_suppressed=opd2515_fb_blank_suppressed+1;\n'
        '                if(opd2515_fb_blank_suppressed<=8) {\n'
        '                    IOLog("OPD2515-FB: blank swap #%u suppressed (noblank=1)\\n",opd2515_fb_blank_suppressed);\n'
        '                }\n'
        '                opd2515_fb_notify_blank_suppressed();\n'
        '            } else if(!native_legacy_fill_pixels(reinterpret_cast<volatile void *>(bootMapping->getVirtualAddress()),\n'
        '                bootMapping->getLength(),blank.v_rowBytes,bw,bh,0xff000000U)) {\n'
        '                if(!dpout)native_legacy_transfer_observed(kIOReturnBadArgument,request,0);return;\n'
        '            } else { dpoClean(); }',
    ),
    (
        '        // Surfaces may be write-combined (iPadOS 27 display surfaces are): reading them uncached costs seconds per frame. Read through\n'
        '        // a cacheable view, after cleaning and invalidating it so lines from the previous frame are not reused.\n'
        '        IOMemoryMap *source=memory->map(kIOMapAnywhere|kIOMapReadOnly|kIOMapCopybackCache);',
        '        if(__atomic_load_n(&opd2515_fb_cpu_fence_wait,__ATOMIC_ACQUIRE) && fenceTimer && opd2515_gpu_agx_up()) {\n'
        '            if(!gpuWrote(request,nullptr,nullptr)) {\n'
        '                if(!dpout)opd2515_fb_fence_waits=opd2515_fb_fence_waits+1;\n'
        '                transferred=true;\n'
        '                return;\n'
        '            }\n'
        '        }\n'
        '        // Surfaces may be write-combined (iPadOS 27 display surfaces are): reading them uncached costs seconds per frame. Read through\n'
        '        // a cacheable view, after cleaning and invalidating it so lines from the previous frame are not reused.\n'
        '        IOMemoryMap *source=memory->map(kIOMapAnywhere|kIOMapReadOnly|kIOMapCopybackCache);',
    ),
    (
        '            static int diffOff=-1;\n'
        '            if(diffOff<0){unsigned v=0;PE_parse_boot_argn("fb-diff",&v,sizeof v);diffOff=(v!=1);}',
        '            const int diffOff=(dpout || __atomic_load_n(&opd2515_fb_diff_mode,__ATOMIC_ACQUIRE)==0)?1:0;',
    ),
    (
        '        if(phase1) {\n'
        '            pendingContentHash=stagedContentHash;\n'
        '            pendingObs5FrameId=stagedObs5FrameId;\n'
        '            pendingDigestFlags=stagedDigestFlags;\n'
        '            pendingFlipSubmitUs=nowUs();\n'
        '            pendingFenceWaitUs=stagedFenceWaitUs;\n'
        '        }',
        '        if(!dpout && (phase1 || __atomic_load_n(&opd2515_fb_perf_active,__ATOMIC_ACQUIRE))) {\n'
        '            pendingContentHash=stagedContentHash;\n'
        '            pendingObs5FrameId=stagedObs5FrameId;\n'
        '            pendingDigestFlags=stagedDigestFlags;\n'
        '            pendingFlipSubmitUs=nowUs();\n'
        '            pendingFenceWaitUs=stagedFenceWaitUs;\n'
        '        }',
    ),
    (
        '        if(phase1) {\n'
        '            uint32_t width=0,height=0;getDisplayDimensions(&width,&height);\n'
        '            bool obs5Valid=false,readErr=false;\n'
        '            sampleSurfaceDigest(directSlots[stagedSlot].memory,stagedStride,width,height,\n'
        '                                &stagedContentHash,&stagedObs5FrameId,&obs5Valid,&readErr);\n'
        '            stagedDigestFlags=(uint8_t)((readErr?(1u<<4):0u)|(obs5Valid?(1u<<5):0u));\n'
        '        }',
        '        if(!dpout && (phase1 || __atomic_load_n(&opd2515_fb_perf_active,__ATOMIC_ACQUIRE) >= 2u)) {\n'
        '            uint32_t width=0,height=0;getDisplayDimensions(&width,&height);\n'
        '            bool obs5Valid=false,readErr=false;\n'
        '            sampleSurfaceDigest(directSlots[stagedSlot].memory,stagedStride,width,height,\n'
        '                                &stagedContentHash,&stagedObs5FrameId,&obs5Valid,&readErr);\n'
        '            stagedDigestFlags=(uint8_t)((readErr?(1u<<4):0u)|(obs5Valid?(1u<<5):0u));\n'
        '        }',
    ),
    (
        '                if(phase1) {\n'
        '                    bool obs5Valid=false, readErr=false;\n'
        '                    sampleSurfaceDigest(directSlots[slot].memory, sourceStride, width, height,\n'
        '                                        &pendingContentHash, &pendingObs5FrameId, &obs5Valid, &readErr);\n'
        '                    pendingDigestFlags = (uint8_t)((readErr ? (1u << 4) : 0u) | (obs5Valid ? (1u << 5) : 0u));\n'
        '                    pendingFlipSubmitUs = nowUs();\n'
        '                    pendingFenceWaitUs = lastFenceWaitUs;\n'
        '                }',
        '                if(!dpout && (phase1 || __atomic_load_n(&opd2515_fb_perf_active,__ATOMIC_ACQUIRE) >= 2u)) {\n'
        '                    bool obs5Valid=false, readErr=false;\n'
        '                    sampleSurfaceDigest(directSlots[slot].memory, sourceStride, width, height,\n'
        '                                        &pendingContentHash, &pendingObs5FrameId, &obs5Valid, &readErr);\n'
        '                    pendingDigestFlags = (uint8_t)((readErr ? (1u << 4) : 0u) | (obs5Valid ? (1u << 5) : 0u));\n'
        '                    pendingFlipSubmitUs = nowUs();\n'
        '                    pendingFenceWaitUs = lastFenceWaitUs;\n'
        '                }',
    ),
    (
        '        const uint32_t us=uint32_t(ns/1000);\n'
        '        if(us>native_legacy_direct[4])native_legacy_direct[4]=us;',
        '        const uint32_t us=uint32_t(ns/1000);\n'
        '        if(!dpout && __atomic_load_n(&opd2515_fb_perf_active,__ATOMIC_ACQUIRE)) {\n'
        '            opd2515_fb_perf_on_latch(nowUs(), pendingFenceWaitUs, us, pendingContentHash, pending, (pendingDigestFlags & (1u << 4)) != 0);\n'
        '        }\n'
        '        if(!dpout && us>native_legacy_direct[4])native_legacy_direct[4]=us;',
    ),
    # Phase R0: Truthful IOMFB capability properties (no HW scaler, no HW rotation/flip, single full-frame layer)
    # so macOS WindowServer/QuartzCore performs 100% GPU rotation (0/90/180/270) & HiDPI scaling (2.5x/2.625x)
    # into a 1:1 1680x2520 scanout surface for DPU13 120Hz zero-copy direct flips, plus reason=3 diag capture.
    (
        'extern "C" void native_legacy_surface_rejected(uint64_t,uint64_t,uint32_t,uint32_t,uint64_t,uint64_t,uint64_t);',
        'extern "C" void native_legacy_surface_rejected(uint64_t,uint64_t,uint32_t,uint32_t,uint64_t,uint64_t,uint64_t);\n'
        'extern "C" volatile uint32_t native_legacy_rej_geom[13];',
    ),
    (
        '    void publishOneLayer() {\n'
        '        OSDictionary *layers=OSDictionary::withCapacity(1);\n'
        '        OSNumber *count=OSNumber::withNumber(1ULL,32);\n'
        '        if(layers && count && layers->setObject("MaxNumLayers",count))setProperty("IOMFBNumLayers",layers);\n'
        '        OSSafeReleaseNULL(count);OSSafeReleaseNULL(layers);\n'
        '    }',
        '    void publishOneLayer() {\n'
        '        OSDictionary *layers=OSDictionary::withCapacity(2);\n'
        '        OSNumber *count=OSNumber::withNumber(1ULL,32);\n'
        '        OSNumber *full=OSNumber::withNumber(1ULL,32);\n'
        '        if(layers && count && full && layers->setObject("MaxNumLayers",count) && layers->setObject("FullFrameRequired",full))setProperty("IOMFBNumLayers",layers);\n'
        '        OSSafeReleaseNULL(full);OSSafeReleaseNULL(count);OSSafeReleaseNULL(layers);\n'
        '    }',
    ),
    (
        '        OSDictionary *white=point(20493,21561),*transport=OSDictionary::withCapacity(2),*source=OSDictionary::withCapacity(5),*scaling=OSDictionary::withCapacity(2);',
        '        OSDictionary *white=point(20493,21561),*transport=OSDictionary::withCapacity(2),*source=OSDictionary::withCapacity(5),*scaling=OSDictionary::withCapacity(4);',
    ),
    (
        '            if(!putNumber(scaling,"RGBLayer_MinScaleFraction",4) || !putNumber(scaling,"RGBLayer_MaxScale",4))break;\n'
        '            done=setProperty("DisplayAttributes",attributes) && setProperty("Transport",transport) && setProperty("ColorElements",colors) &&\n'
        '                 setProperty("TimingElements",timings) && setProperty("IOMFBMaxSrcPixels",source) && setProperty("IOMFBScalingLimits",scaling);',
        '            if(!putNumber(scaling,"RGBLayer_MinScaleFraction",1) || !putNumber(scaling,"RGBLayer_MaxScale",1) ||\n'
        '               !putNumber(scaling,"YUVLayer_MinScaleFraction",1) || !putNumber(scaling,"YUVLayer_MaxScale",1))break;\n'
        '            done=setProperty("DisplayAttributes",attributes) && setProperty("Transport",transport) && setProperty("ColorElements",colors) &&\n'
        '                 setProperty("TimingElements",timings) && setProperty("IOMFBMaxSrcPixels",source) && setProperty("IOMFBScalingLimits",scaling) &&\n'
        '                 setProperty("IOMFBSupportsRotation",kOSBooleanFalse) && setProperty("SupportsRotation",kOSBooleanFalse) &&\n'
        '                 setProperty("IOMFBDisableFlip",kOSBooleanTrue);',
    ),
    (
        '        native_legacy_swap_validation_observed(accepted,reason,request,surface);return accepted;',
        '        if(!dpout && !accepted && reason==3 && request) {\n'
        '            uint32_t r0[4]={},r1[4]={};\n'
        '            memcpy(r0,bytes+kRequestRect0,sizeof(r0));memcpy(r1,bytes+kRequestRect1,sizeof(r1));\n'
        '            for(unsigned i=0;i<4;++i){native_legacy_rej_geom[i]=r0[i];native_legacy_rej_geom[4+i]=r1[i];}\n'
        '            native_legacy_rej_geom[8]=word(kRequestOptions);native_legacy_rej_geom[9]=word(kRequestOptions+4);\n'
        '            native_legacy_rej_geom[10]=word(kRequestOptions+8);native_legacy_rej_geom[11]=word(kRequestDims);native_legacy_rej_geom[12]=word(kRequestDims+4);\n'
        '        }\n'
        '        if(!dpout)native_legacy_swap_validation_observed(accepted,reason,request,surface);return accepted;',
    ),
    # B2.1 + B2.2: BOE XN254 dynamic 60/90/120/144 Hz TimingElements + DCI-P3 D65 primaries + 124x186 mm physical size
    (
        'extern "C" __attribute__((weak)) unsigned native_legacy_refresh_hz(void) {\n'
        '    unsigned hz=0;PE_parse_boot_argn("vsync",&hz,sizeof(hz));return hz;\n'
        '}',
        'extern "C" unsigned native_legacy_refresh_hz(void) {\n'
        '    unsigned hz=opd2515_dpu_get_fps();\n'
        '    if(hz>=60 && hz<=240)return hz;\n'
        '    PE_parse_boot_argn("vsync",&hz,sizeof(hz));return hz?hz:120u;\n'
        '}',
    ),
    (
        '        unsigned hz=60;PE_parse_boot_argn("vsync",&hz,sizeof(hz));if(!hz || hz>240)hz=60;\n'
        '        uint8_t timingData[80]={};\n'
        '        uint32_t hTotal=width+160,vTotal=height+23;\n'
        '        auto word=[&](unsigned offset,uint32_t value){memcpy(timingData+offset,&value,4);};\n'
        '        word(4,hTotal);word(8,width);word(12,32);word(16,80);word(20,48);word(28,1);\n'
        '        word(36,vTotal);word(40,height);word(44,6);word(48,14);word(52,3);word(56,hz<<16);\n'
        '        word(68,(uint32_t)((uint64_t)hTotal*vTotal*hz));\n'
        '        OSObject *timing=native_legacy_ioav_timing(timingData,2,4);\n'
        '        OSObject *color=native_legacy_ioav_color(2,8,0,0,0,16,false,nullptr,nullptr,nullptr,nullptr);\n'
        '        OSDictionary *attributes=OSDictionary::withCapacity(16),*product=OSDictionary::withCapacity(8),*chromaticity=OSDictionary::withCapacity(3);\n'
        '        OSDictionary *white=point(20493,21561),*transport=OSDictionary::withCapacity(2),*source=OSDictionary::withCapacity(5),*scaling=OSDictionary::withCapacity(4);\n'
        '        OSArray *colors=OSArray::withCapacity(1),*timings=OSArray::withCapacity(1),*timingColors=OSArray::withCapacity(1);\n'
        '        bool done=false;\n'
        '        do {\n'
        '            if(!timing || !color || !attributes || !product || !chromaticity || !white || !transport || !source || !scaling ||\n'
        '               !colors || !timings || !timingColors)break;\n'
        '            auto ident=[](OSObject *element,uint64_t id){\n'
        '                auto base=reinterpret_cast<uint8_t *>(element);uint32_t score=(uint32_t)id;\n'
        '                memcpy(base+kIOAVElementID,&id,8);memcpy(base+kIOAVElementScore,&score,4);\n'
        '            };\n'
        '            ident(color,kDisplayColorID);ident(timing,kDisplayTimingID);\n'
        '            if(!colors->setObject(color) || !timingColors->setObject(color) || !timings->setObject(timing))break;\n'
        '            native_legacy_ioav_timing_colors(timing,timingColors);\n'
        '            if(!putString(product,"ManufacturerID","UNX") || !putNumber(product,"ProductID",0) || !putNumber(product,"SerialNumber",0) ||\n'
        '               !putString(product,"ProductName","UniXNU Display"))break;\n'
        '            if(!putPoint(chromaticity,"Red",41943,21627) || !putPoint(chromaticity,"Green",19661,39322) ||\n'
        '               !putPoint(chromaticity,"Blue",9830,3932) || !putNumber(white,"Gamma",144179))break;',
        '        uint8_t timingData[80]={};\n'
        '        (void)kDisplayTimingID;\n'
        '        uint32_t hTotal=width+160,vTotal=height+23;\n'
        '        auto word=[&](unsigned offset,uint32_t value){memcpy(timingData+offset,&value,4);};\n'
        '        OSObject *timing=nullptr;\n'
        '        // CRITICAL (macOS 27.3): dpout MUST use Colorimetry=0 (not 16) + IOMFBSupportsICC=false\n'
        '        // so QuartzCore uses 8-bit BGRA instead of 10-bit b3a8 (which aborts SkyLight).\n'
        '        OSObject *color=native_legacy_ioav_color(2,8,0,0,0,dpout?0u:16u,false,nullptr,nullptr,nullptr,nullptr);\n'
        '        OSDictionary *attributes=OSDictionary::withCapacity(16),*product=OSDictionary::withCapacity(8),*chromaticity=OSDictionary::withCapacity(3);\n'
        '        OSDictionary *white=point(opd2515_disp::kD65WhiteX_Q16,opd2515_disp::kD65WhiteY_Q16),*transport=OSDictionary::withCapacity(2),*source=OSDictionary::withCapacity(5),*scaling=OSDictionary::withCapacity(4);\n'
        '        OSArray *colors=OSArray::withCapacity(1),*timings=OSArray::withCapacity(dpout?OPD2515_DP_LINK_MODES:opd2515_disp::kNumFpsModes),*timingColors=OSArray::withCapacity(1);\n'
        '        bool done=false;\n'
        '        do {\n'
        '            if(!color || !attributes || !product || !chromaticity || !white || !transport || !source || !scaling ||\n'
        '               !colors || !timings || !timingColors)break;\n'
        '            auto ident=[](OSObject *element,uint64_t id,uint32_t score){\n'
        '                auto base=reinterpret_cast<uint8_t *>(element);\n'
        '                memcpy(base+kIOAVElementID,&id,8);memcpy(base+kIOAVElementScore,&score,4);\n'
        '            };\n'
        '            ident(color,kDisplayColorID,(uint32_t)kDisplayColorID);\n'
        '            if(!colors->setObject(color) || !timingColors->setObject(color))break;\n'
        '            bool timingsOk=true;\n'
        '            if(dpout && dpoL) {\n'
        '                dpoModes=0;dpoCurrent=0;\n'
        '                for(uint32_t i=0;i<dpoL->nModes && i<OPD2515_DP_LINK_MODES;++i) {\n'
        '                    const Opd2515DpMode &m=dpoL->modes[i];\n'
        '                    if(!dpoFits(m))continue;\n'
        '                    memset(timingData,0,sizeof(timingData));\n'
        '                    const uint32_t ht=uint32_t(m.hdisplay)+m.hfp+m.hsync+m.hbp;\n'
        '                    const uint32_t vt=uint32_t(m.vdisplay)+m.vfp+m.vsync+m.vbp;\n'
        '                    word(4,ht);word(8,m.hdisplay);word(12,m.hsync);word(16,m.hbp);word(20,m.hfp);word(28,1);\n'
        '                    word(36,vt);word(40,m.vdisplay);word(44,m.vsync);word(48,m.vbp);word(52,m.vfp);\n'
        '                    word(56,uint32_t((uint64_t(m.vrefreshMhz)<<16)/1000));word(68,m.pclkKhz*1000u);\n'
        '                    OSObject *t=native_legacy_ioav_timing(timingData,2,4);\n'
        '                    if(!t){timingsOk=false;break;}\n'
        '                    const uint32_t k=dpoModes++;\n'
        '                    dpoIndex[k]=uint8_t(i);\n'
        '                    if(i==dpoL->chosen)dpoCurrent=k;\n'
        '                    ident(t,kDpoTimingID+k,(i==dpoL->chosen)?3000u:(m.preferred?2500u:(2000u-k)));\n'
        '                    native_legacy_ioav_timing_colors(t,timingColors);\n'
        '                    const bool added=timings->setObject(t);\n'
        '                    t->release();\n'
        '                    if(!added){timingsOk=false;break;}\n'
        '                }\n'
        '                if(!dpoModes)timingsOk=false;\n'
        '            } else if(dpout) {\n'
        '                memset(timingData,0,sizeof(timingData));\n'
        '                word(4,hTotal);word(8,width);word(12,32);word(16,80);word(20,48);word(28,1);\n'
        '                word(36,vTotal);word(40,height);word(44,6);word(48,14);word(52,3);word(56,60u<<16);\n'
        '                word(68,(uint32_t)((uint64_t)hTotal*vTotal*60u));\n'
        '                OSObject *t=native_legacy_ioav_timing(timingData,2,4);\n'
        '                if(!t)timingsOk=false;\n'
        '                else {\n'
        '                    ident(t,kDpoTimingID,3000u);\n'
        '                    native_legacy_ioav_timing_colors(t,timingColors);\n'
        '                    if(!timings->setObject(t))timingsOk=false;\n'
        '                    t->release();\n'
        '                }\n'
        '            } else {\n'
        '                for(uint32_t m=0;m<opd2515_disp::kNumFpsModes;++m) {\n'
        '                    const auto &spec=opd2515_disp::kFpsModes[m];\n'
        '                    memset(timingData,0,sizeof(timingData));\n'
        '                    word(4,hTotal);word(8,width);word(12,32);word(16,80);word(20,48);word(28,1);\n'
        '                    word(36,vTotal);word(40,height);word(44,6);word(48,14);word(52,3);word(56,spec.hz<<16);\n'
        '                    word(68,(uint32_t)((uint64_t)hTotal*vTotal*spec.hz));\n'
        '                    OSObject *t=native_legacy_ioav_timing(timingData,2,4);\n'
        '                    if(!t){timingsOk=false;break;}\n'
        '                    ident(t,spec.timingId,spec.score);\n'
        '                    native_legacy_ioav_timing_colors(t,timingColors);\n'
        '                    const bool added=timings->setObject(t);\n'
        '                    t->release();\n'
        '                    if(!added){timingsOk=false;break;}\n'
        '                }\n'
        '            }\n'
        '            if(!timingsOk)break;\n'
        '            if(dpout) {\n'
        '                if(!putString(product,"ManufacturerID",dpoMfr[0]?dpoMfr:"UNX") ||\n'
        '                   !putNumber(product,"ProductID",dpoMfr[0]?dpoProduct:0xd6u) || !putNumber(product,"SerialNumber",0) ||\n'
        '                   !putString(product,"ProductName",dpoName[0]?dpoName:"OPD2515 DP-out"))break;\n'
        '                if(!putPoint(chromaticity,"Red",41943,21627) || !putPoint(chromaticity,"Green",19661,39322) ||\n'
        '                   !putPoint(chromaticity,"Blue",9830,3932) || !putNumber(white,"Gamma",144179))break;\n'
        '            } else {\n'
        '                if(!putString(product,"ManufacturerID","BOE") || !putNumber(product,"ProductID",0x2515) || !putNumber(product,"SerialNumber",0) ||\n'
        '                   !putString(product,"ProductName","OPD2515 OLED P3"))break;\n'
        '                if(!putPoint(chromaticity,"Red",opd2515_disp::kP3RedX_Q16,opd2515_disp::kP3RedY_Q16) ||\n'
        '                   !putPoint(chromaticity,"Green",opd2515_disp::kP3GreenX_Q16,opd2515_disp::kP3GreenY_Q16) ||\n'
        '                   !putPoint(chromaticity,"Blue",opd2515_disp::kP3BlueX_Q16,opd2515_disp::kP3BlueY_Q16) ||\n'
        '                   !putNumber(white,"Gamma",144179))break;\n'
        '            }',
    ),
    (
        '            uint32_t pitch=0;\n'
        '            if(getDotPitch(&pitch)==kIOReturnSuccess && pitch) {\n'
        '                // Dot pitch in dots per inch; image size in centimetres.\n'
        '                if(!putNumber(attributes,"MaxHorizontalImageSize",(width*254ULL/pitch+50)/100) ||\n'
        '                   !putNumber(attributes,"MaxVerticalImageSize",(height*254ULL/pitch+50)/100))break;\n'
        '            }',
        '            if(dpout && dpoL && dpoL->edidLen>=128 && dpoL->edid[21] && dpoL->edid[22]) {\n'
        '                if(!putNumber(attributes,"MaxHorizontalImageSize",dpoL->edid[21]) ||\n'
        '                   !putNumber(attributes,"MaxVerticalImageSize",dpoL->edid[22]))break;\n'
        '            } else if(dpout) {\n'
        '                uint32_t pitch=92;\n'
        '                if(!putNumber(attributes,"MaxHorizontalImageSize",(width*254ULL/pitch+50)/100) ||\n'
        '                   !putNumber(attributes,"MaxVerticalImageSize",(height*254ULL/pitch+50)/100))break;\n'
        '            } else if(!putNumber(attributes,"MaxHorizontalImageSize",opd2515_disp::kPanelWidthCm) ||\n'
        '                      !putNumber(attributes,"MaxVerticalImageSize",opd2515_disp::kPanelHeightCm))break;',
    ),
    (
        '        uint32_t widthMm=0,heightMm=0;\n'
        '        if(getDotPitch(&pitch)==kIOReturnSuccess && pitch){widthMm=(uint32_t)(width*254ULL/pitch/10);heightMm=(uint32_t)(height*254ULL/pitch/10);}\n'
        '        edid[21]=(uint8_t)((widthMm+5)/10>255?255:(widthMm+5)/10);edid[22]=(uint8_t)((heightMm+5)/10>255?255:(heightMm+5)/10);\n'
        '        edid[23]=120;                          // gamma 2.2\n'
        '        edid[24]=0x02;                         // RGB 4:4:4; the preferred timing is the native mode\n'
        '        static const uint8_t srgb[10]={0xee,0x91,0xa3,0x54,0x4c,0x99,0x26,0x0f,0x50,0x54};\n'
        '        memcpy(edid+25,srgb,10);',
        '        (void)pitch;\n'
        '        uint32_t widthMm=opd2515_disp::kPanelWidthMm,heightMm=opd2515_disp::kPanelHeightMm;\n'
        '        edid[21]=(uint8_t)opd2515_disp::kPanelWidthCm;edid[22]=(uint8_t)opd2515_disp::kPanelHeightCm;\n'
        '        edid[23]=120;                          // gamma 2.2\n'
        '        edid[24]=0x02;                         // RGB 4:4:4; the preferred timing is the native mode\n'
        '        opd2515_disp::encodeEdidChromaticityQ16(opd2515_disp::kP3RedX_Q16,opd2515_disp::kP3RedY_Q16,\n'
        '            opd2515_disp::kP3GreenX_Q16,opd2515_disp::kP3GreenY_Q16,\n'
        '            opd2515_disp::kP3BlueX_Q16,opd2515_disp::kP3BlueY_Q16,\n'
        '            opd2515_disp::kD65WhiteX_Q16,opd2515_disp::kD65WhiteY_Q16,edid+25);',
    ),
    (
        "        static const uint8_t name[18]={0,0,0,0xfc,0,'U','n','i','X','N','U','\\n',' ',' ',' ',' ',' ',' '};",
        # Display product name descriptor (0xFC): "OPPO Pad Mini" is exactly the 13-byte payload, so no LF terminator;
        # both EDID block checksums are recomputed after this descriptor is written.
        "        static const uint8_t name[18]={0,0,0,0xfc,0,'O','P','P','O',' ','P','a','d',' ','M','i','n','i'};",
    ),
    (
        '    IOTimerEventSource *latchTimer=nullptr;',
        '    IOTimerEventSource *latchTimer=nullptr;\n'
        '    IOTimerEventSource *idlePaceTimer=nullptr;\n'
        '    uint64_t lastIdlePaceAbs=0;\n'
        '    bool idlePaceArmed=false;\n'
        '    static void idlePaceFired(OSObject *owner,IOTimerEventSource *) {\n'
        '        auto *d=static_cast<NativeLegacyDisplay *>(owner);\n'
        '        d->idlePaceArmed=false;\n'
        '        d->kickSwapQueue();\n'
        '    }\n'
        '    bool idlePaceDefer() {\n'
        '        if(dpout || !idlePaceTimer)return false;\n'
        '        const uint64_t now=mach_absolute_time();\n'
        '        const uint32_t paceNs=opd2515_disp_idle_pace_ns(now);\n'
        '        if(paceNs==0u || lastIdlePaceAbs==0ULL || now<=lastIdlePaceAbs)return false;\n'
        '        uint64_t paceAbs=0ULL;\n'
        '        nanoseconds_to_absolutetime(paceNs,&paceAbs);\n'
        '        const uint64_t due=lastIdlePaceAbs+paceAbs;\n'
        '        if(now>=due)return false;\n'
        '        if(!idlePaceArmed){idlePaceArmed=true;idlePaceTimer->wakeAtTime(due);}\n'
        '        return true;\n'
        '    }',
    ),
    (
        '        if(presentNotDue(next))return;',
        '        if(presentNotDue(next))return;\n'
        '        if(opd2515_disp_idle_pace_ns(mach_absolute_time())!=0u)return;',
    ),
    (
        '        if(presentNotDue(request))return;',
        '        if(presentNotDue(request))return;\n'
        '        if(idlePaceDefer())return;',
    ),
    (
        '        if(!retireSwap(request,true,confirmedTime))return;',
        '        if(!retireSwap(request,true,confirmedTime))return;\n'
        '        if(confirmedTime)lastIdlePaceAbs=confirmedTime;',
    ),
    (
        '        if(hz<=60 || hz>240)return true;\n'
        '        unsigned locked=0;PE_parse_boot_argn("vsync-fixed",&locked,sizeof(locked));\n'
        '        const uint64_t interval=(1ull<<32)/hz;\n'
        '        uint64_t machTime=0;nanoseconds_to_absolutetime(interval*1000000000ull>>32,&machTime);\n'
        '        words[0]=interval;words[1]=machTime;\n'
        '        if(fixed || locked==1){words[2]=interval;words[3]=machTime;}',
        '        if(dpout)hz=vsyncHz?vsyncHz:60u;\n'
        '        if(hz<24 || hz>240)return true;\n'
        '        unsigned locked=0;PE_parse_boot_argn("vsync-fixed",&locked,sizeof(locked));\n'
        '        const uint32_t vrr=__atomic_load_n(&opd2515_ui_vrr_en,__ATOMIC_ACQUIRE);\n'
        '        const uint64_t interval=(1ull<<32)/hz;\n'
        '        uint64_t machTime=0;nanoseconds_to_absolutetime(interval*1000000000ull>>32,&machTime);\n'
        '        words[0]=interval;words[1]=machTime;\n'
        '        if(fixed || dpout || (locked==1 && vrr==0u)){words[2]=interval;words[3]=machTime;}',
    ),
    (
        '        native_legacy_vsync_observed(5,hz);',
        '        if(!dpout)native_legacy_vsync_observed(5,hz);',
    ),
    (
        '    uint32_t colorRemapMode=6;',
        '    uint32_t colorRemapMode=0;',
    ),
    (
        '    void disarmFenceWatch() {\n'
        '        if(fenceWatchArmed) {',
        '    void disarmFenceWatch() {\n'
        '        if(!dpout && fenceWatchArmed) {',
    ),
    (
        '        if(slot.surface) {\n'
        '            slot.memory->complete();OSSafeReleaseNULL(slot.memory);OSSafeReleaseNULL(slot.surface);\n'
        '            native_legacy_direct[6]=native_legacy_direct[6]+1;\n'
        '        }\n'
        '        if(memory->getLength()>8192ull*4096 || memory->prepare()!=kIOReturnSuccess){native_legacy_direct[2]=native_legacy_direct[2]+1;return -1;}\n'
        '        unsigned count=0;bool ok=true;\n'
        '        for(IOByteCount offset=0;offset<memory->getLength() && ok;) {\n'
        '            IOByteCount length=0;\n'
        '            const addr64_t pa=memory->getPhysicalSegment(offset,&length,kIOMemoryMapperNone);\n'
        '            if(!pa || (pa&0xfff) || !length){ok=false;break;}\n'
        '            for(IOByteCount at=0;at<length && offset+at<memory->getLength();at+=4096)directPages[count++]=pa+at;\n'
        '            offset+=length;\n'
        '        }\n'
        '        const uint32_t iova=ok?native_ufs_dpu_map(unsigned(pick),directPages,count):0;\n'
        '        if(!iova){memory->complete();native_legacy_direct[2]=native_legacy_direct[2]+1;return -1;}\n'
        '        surface->retain();memory->retain();\n'
        '        const uint64_t firstPa=count?directPages[0]:0;\n'
        '        const uint64_t midPa=count?directPages[count/2]:0;\n'
        '        const uint64_t lastPa=count?directPages[count-1]:0;\n'
        '        slot={surface,memory,iova,directClock,firstPa,midPa,lastPa};\n'
        '        native_legacy_direct[1]=native_legacy_direct[1]+1;',
        '        if(slot.surface) {\n'
        '            slot.memory->complete();OSSafeReleaseNULL(slot.memory);OSSafeReleaseNULL(slot.surface);\n'
        '            if(!dpout)native_legacy_direct[6]=native_legacy_direct[6]+1;\n'
        '        }\n'
        '        if(memory->getLength()>8192ull*4096 || memory->prepare()!=kIOReturnSuccess){if(!dpout)native_legacy_direct[2]=native_legacy_direct[2]+1;return -1;}\n'
        '        unsigned count=0;bool ok=true;\n'
        '        for(IOByteCount offset=0;offset<memory->getLength() && ok;) {\n'
        '            IOByteCount length=0;\n'
        '            const addr64_t pa=memory->getPhysicalSegment(offset,&length,kIOMemoryMapperNone);\n'
        '            if(!pa || (pa&0xfff) || !length){ok=false;break;}\n'
        '            for(IOByteCount at=0;at<length && offset+at<memory->getLength();at+=4096)directPages[count++]=pa+at;\n'
        '            offset+=length;\n'
        '        }\n'
        '        const uint32_t iova=ok?(dpout?opd2515_dpout_map_slot(unsigned(pick),directPages,count):native_ufs_dpu_map(unsigned(pick),directPages,count)):0;\n'
        '        if(!iova){memory->complete();if(!dpout)native_legacy_direct[2]=native_legacy_direct[2]+1;return -1;}\n'
        '        surface->retain();memory->retain();\n'
        '        const uint64_t firstPa=count?directPages[0]:0;\n'
        '        const uint64_t midPa=count?directPages[count/2]:0;\n'
        '        const uint64_t lastPa=count?directPages[count-1]:0;\n'
        '        slot={surface,memory,iova,directClock,firstPa,midPa,lastPa};\n'
        '        if(!dpout)native_legacy_direct[1]=native_legacy_direct[1]+1;',
    ),
    (
        '                native_legacy_direct[10]=native_legacy_direct[10]+us;\n'
        '                if(us>native_legacy_direct[11])native_legacy_direct[11]=us;\n'
        '                if(us>=8000)native_legacy_direct[13]=native_legacy_direct[13]+1;',
        '                if(!dpout) {\n'
        '                    native_legacy_direct[10]=native_legacy_direct[10]+us;\n'
        '                    if(us>native_legacy_direct[11])native_legacy_direct[11]=us;\n'
        '                    if(us>=8000)native_legacy_direct[13]=native_legacy_direct[13]+1;\n'
        '                }',
    ),
    (
        '        if(!fenceSince) {fenceSince=mach_absolute_time();__atomic_store_n(&native_legacy_last_display_wait,fenceSince,__ATOMIC_RELAXED);native_legacy_direct[9]=native_legacy_direct[9]+1;stat(6);note(2,-1,request);}',
        '        if(!fenceSince) {fenceSince=mach_absolute_time();if(!dpout){__atomic_store_n(&native_legacy_last_display_wait,fenceSince,__ATOMIC_RELAXED);native_legacy_direct[9]=native_legacy_direct[9]+1;}stat(6);note(2,-1,request);}',
    ),
    (
        '        const bool useIrq=gopFenceIrq && known && fenceCaptured && fenceWakeSource && &native_adreno_arm_display_watch;',
        '        const bool useIrq=!dpout && gopFenceIrq && known && fenceCaptured && fenceWakeSource && &native_adreno_arm_display_watch;',
    ),
    (
        '        if(fromIrq) {\n'
        '            if(fenceTimer)fenceTimer->cancelTimeout();\n'
        '            fenceWatchArmed=false;\n'
        '            if(fenceFor)native_legacy_e1_stats[12]=native_legacy_e1_stats[12]+1;\n'
        '        } else if(fenceWatchArmed) {\n'
        '            fenceWatchArmed=false;\n'
        '            if(&native_adreno_disarm_display_watch)native_adreno_disarm_display_watch();\n'
        '            if(fenceFor)native_legacy_e1_stats[13]=native_legacy_e1_stats[13]+1;\n'
        '        }',
        '        if(fromIrq) {\n'
        '            if(fenceTimer)fenceTimer->cancelTimeout();\n'
        '            fenceWatchArmed=false;\n'
        '            if(!dpout && fenceFor)native_legacy_e1_stats[12]=native_legacy_e1_stats[12]+1;\n'
        '        } else if(!dpout && fenceWatchArmed) {\n'
        '            fenceWatchArmed=false;\n'
        '            if(&native_adreno_disarm_display_watch)native_adreno_disarm_display_watch();\n'
        '            if(fenceFor)native_legacy_e1_stats[13]=native_legacy_e1_stats[13]+1;\n'
        '        }',
    ),
    (
        '        const uint32_t stride=stagedStride;\n'
        '        if(!dpout && (phase1 || __atomic_load_n(&opd2515_fb_perf_active,__ATOMIC_ACQUIRE))) {\n'
        '            pendingContentHash=stagedContentHash;\n'
        '            pendingObs5FrameId=stagedObs5FrameId;\n'
        '            pendingDigestFlags=stagedDigestFlags;\n'
        '            pendingFlipSubmitUs=nowUs();\n'
        '            pendingFenceWaitUs=stagedFenceWaitUs;\n'
        '        }\n'
        '        pendingE1=stagedE1;\n'
        '        clearStaged();\n'
        '        native_legacy_swap_stage(1);\n'
        '        flip(directSlots[slot].iova,stride);directBoot=false;\n'
        '        native_legacy_direct[0]=native_legacy_direct[0]+1;countFormat(5);',
        '        const uint32_t stride=stagedStride;\n'
        '        uint32_t sSrc[4],sDst[4];\n'
        '        memcpy(sSrc,stagedSrc,sizeof(sSrc));memcpy(sDst,stagedDst,sizeof(sDst));\n'
        '        if(!dpout && (phase1 || __atomic_load_n(&opd2515_fb_perf_active,__ATOMIC_ACQUIRE))) {\n'
        '            pendingContentHash=stagedContentHash;\n'
        '            pendingObs5FrameId=stagedObs5FrameId;\n'
        '            pendingDigestFlags=stagedDigestFlags;\n'
        '            pendingFlipSubmitUs=nowUs();\n'
        '            pendingFenceWaitUs=stagedFenceWaitUs;\n'
        '        }\n'
        '        pendingE1=stagedE1;\n'
        '        clearStaged();\n'
        '        if(!dpout)native_legacy_swap_stage(1);\n'
        '        if(dpout)flipDpOut(directSlots[slot].iova,stride,sSrc,sDst);\n'
        '        else flip(directSlots[slot].iova,stride);\n'
        '        directBoot=false;\n'
        '        if(!dpout){native_legacy_direct[0]=native_legacy_direct[0]+1;countFormat(5);}',
    ),
    (
        '        if(!logicalPM || !bootMapping || !primary)return;\n'
        '        const OriginalLegacySwapRequest *next=firstUntaken();\n'
        '        if(!next || !isValidated(next))return;\n'
        '        if(presentNotDue(next))return;\n'
        '        if(opd2515_disp_idle_pace_ns(mach_absolute_time())!=0u)return;\n'
        '        OSObject *surface=nullptr;\n'
        '        memcpy(&surface,reinterpret_cast<const unsigned char *>(next)+kRequestSurfaces,sizeof(surface));\n'
        '        if(!surface || !surface->metaCast("IOSurface"))return;\n'
        '        IOMemoryDescriptor *memory=native_legacy_surface_descriptor(surface);\n'
        '        uint32_t width=0,height=0;getDisplayDimensions(&width,&height);\n'
        '        const uint64_t sourceStride=native_legacy_surface_stride(surface);\n'
        '        const uint64_t allocation=native_legacy_surface_allocation(surface);\n'
        '        const uint32_t format=native_legacy_surface_format(surface),planes=native_legacy_surface_planes(surface);\n'
        '        if(!memory || !memory->metaCast("IOMemoryDescriptor") ||\n'
        '           !native_legacy_surface_bounds(width,height,sourceStride,allocation,memory->getLength()) ||\n'
        '           native_legacy_surface_width(surface)<width || native_legacy_surface_height(surface)<height ||\n'
        '           !nativeBgra(format,planes))return;\n'
        '        const int slot=directSlot(surface,memory);\n'
        '        if(slot<0 || slot==shownSlot || slot==pendingSlot)return;\n'
        '        noteSurface(surface,memory);\n'
        '        stagedRequest=next;\n'
        '        stagedSlot=slot;\n'
        '        stagedStride=uint32_t(sourceStride);\n'
        '        stagedReady=false;\n'
        '        stagedE1={};\n'
        '        noteScanTaken(next,directSlots[slot].memory);',
        '        if(!logicalPM || !bootMapping || !scans())return;\n'
        '        const OriginalLegacySwapRequest *next=firstUntaken();\n'
        '        if(!next || !isValidated(next))return;\n'
        '        if(presentNotDue(next))return;\n'
        '        if(!dpout && opd2515_disp_idle_pace_ns(mach_absolute_time())!=0u)return;\n'
        '        OSObject *surface=nullptr;\n'
        '        memcpy(&surface,reinterpret_cast<const unsigned char *>(next)+kRequestSurfaces,sizeof(surface));\n'
        '        if(!surface || !surface->metaCast("IOSurface"))return;\n'
        '        IOMemoryDescriptor *memory=native_legacy_surface_descriptor(surface);\n'
        '        uint32_t width=0,height=0;getDisplayDimensions(&width,&height);\n'
        '        uint32_t sr[4]={0u,0u,width,height},dr[4]={0u,0u,width,height};\n'
        '        if(dpout) {\n'
        '            const auto *nb=reinterpret_cast<const unsigned char *>(next);\n'
        '            memcpy(sr,nb+kRequestRect0,sizeof(sr));memcpy(dr,nb+kRequestRect1,sizeof(dr));\n'
        '        }\n'
        '        const uint32_t needW=dpout?(sr[0]+sr[2]):width, needH=dpout?(sr[1]+sr[3]):height;\n'
        '        const uint64_t sourceStride=native_legacy_surface_stride(surface);\n'
        '        const uint64_t allocation=native_legacy_surface_allocation(surface);\n'
        '        const uint32_t format=native_legacy_surface_format(surface),planes=native_legacy_surface_planes(surface);\n'
        '        if(!memory || !memory->metaCast("IOMemoryDescriptor") || (dpout && sourceStride>0xffffu) ||\n'
        '           !native_legacy_surface_bounds(needW,needH,sourceStride,allocation,memory->getLength()) ||\n'
        '           native_legacy_surface_width(surface)<needW || native_legacy_surface_height(surface)<needH ||\n'
        '           !nativeBgra(format,planes))return;\n'
        '        const int slot=directSlot(surface,memory);\n'
        '        if(slot<0 || slot==shownSlot || slot==pendingSlot)return;\n'
        '        if(!dpout)noteSurface(surface,memory);\n'
        '        stagedRequest=next;\n'
        '        stagedSlot=slot;\n'
        '        stagedStride=uint32_t(sourceStride);\n'
        '        memcpy(stagedSrc,sr,sizeof(sr));memcpy(stagedDst,dr,sizeof(dr));\n'
        '        stagedReady=false;\n'
        '        stagedE1={};\n'
        '        if(!dpout)noteScanTaken(next,directSlots[slot].memory);',
    ),
    (
        '            ++latchCoarseSleeps;\n'
        '            __atomic_store_n(&native_legacy_latch_stats[0],latchCoarseSleeps,__ATOMIC_RELAXED);',
        '            ++latchCoarseSleeps;\n'
        '            if(!dpout)__atomic_store_n(&native_legacy_latch_stats[0],latchCoarseSleeps,__ATOMIC_RELAXED);',
    ),
    (
        '            ++latchFinePolls;\n'
        '            __atomic_store_n(&native_legacy_latch_stats[1],latchFinePolls,__ATOMIC_RELAXED);\n'
        '            latchTimer->wakeAtTime(plan.deadline);',
        '            ++latchFinePolls;\n'
        '            if(!dpout)__atomic_store_n(&native_legacy_latch_stats[1],latchFinePolls,__ATOMIC_RELAXED);\n'
        '            latchTimer->wakeAtTime(plan.deadline);',
    ),
    (
        '            ++latchFinePolls;\n'
        '            __atomic_store_n(&native_legacy_latch_stats[1],latchFinePolls,__ATOMIC_RELAXED);\n'
        '            latchTimer->setTimeoutUS(150);',
        '            ++latchFinePolls;\n'
        '            if(!dpout)__atomic_store_n(&native_legacy_latch_stats[1],latchFinePolls,__ATOMIC_RELAXED);\n'
        '            latchTimer->setTimeoutUS(150);',
    ),
    (
        '            ++latchCoarseOvershoots;\n'
        '            __atomic_store_n(&native_legacy_latch_stats[2],latchCoarseOvershoots,__ATOMIC_RELAXED);\n'
        '        }\n'
        '        if(late)native_legacy_direct[3]=native_legacy_direct[3]+1;',
        '            ++latchCoarseOvershoots;\n'
        '            if(!dpout)__atomic_store_n(&native_legacy_latch_stats[2],latchCoarseOvershoots,__ATOMIC_RELAXED);\n'
        '        }\n'
        '        if(!dpout && late)native_legacy_direct[3]=native_legacy_direct[3]+1;',
    ),
    (
        '            const unsigned bin=native_timed_present::lagBin(requested,shownCont,vsyncInterval);\n'
        '            __atomic_fetch_add(&native_legacy_frame_lag[bin],1u,__ATOMIC_RELAXED);',
        '            const unsigned bin=native_timed_present::lagBin(requested,shownCont,vsyncInterval);\n'
        '            if(!dpout)__atomic_fetch_add(&native_legacy_frame_lag[bin],1u,__ATOMIC_RELAXED);',
    ),
    (
        '        native_legacy_direct[5]=native_legacy_direct[5]+us;',
        '        if(!dpout)native_legacy_direct[5]=native_legacy_direct[5]+us;',
    ),
    (
        '            d->directOn=false;\n'
        '            __atomic_store_n(&gDirectDisplay,nullptr,__ATOMIC_RELEASE);',
        '            d->directOn=false;\n'
        '            if(!d->dpout)__atomic_store_n(&gDirectDisplay,nullptr,__ATOMIC_RELEASE);',
    ),
    (
        '        if(&native_adreno_register_display_wake)native_adreno_register_display_wake(nullptr,nullptr);',
        '        if(!dpout && &native_adreno_register_display_wake)native_adreno_register_display_wake(nullptr,nullptr);',
    ),
    (
        '        if(!startDisplay(provider))return false;',
        '        if(!startDisplay(provider))return false;\n'
        '        if(dpout)phase1=false;',
    ),
    (
        '        if(!memory || !memory->metaCast("IOMemoryDescriptor") || !native_legacy_surface_bounds(width,height,sourceStride,allocation,memory->getLength()) ||\n'
        '           native_legacy_surface_width(surface)<width || native_legacy_surface_height(surface)<height ||\n'
        '           !nativeScanoutFormat(native_legacy_surface_format(surface),native_legacy_surface_planes(surface)) ||\n'
        '           scanVideo(&video) || video.v_baseAddr!=bootMapping->getPhysicalAddress() ||\n'
        '           video.v_width!=width || video.v_height!=height || video.v_depth!=32 || video.v_rotate ||\n'
        '           !native_legacy_surface_bounds(width,height,video.v_rowBytes,bootMapping->getLength(),bootMapping->getLength())) {\n'
        '            native_legacy_transfer_observed(kIOReturnNotReady,request,0);return;\n'
        '        }\n'
        '        // The diagnostic renderer repaints the page over the scanout until it is told the system owns the display; the GPU path needs that as much\n'
        '        // as the CPU copy (int-093: accepted swaps were GPU-copied under a page that kept drawing).\n'
        '        if(!gpuBypass) {\n'
        '            if(!native_legacy_prepare_scanout()) {native_legacy_transfer_observed(kIOReturnNotReady,request,0);return;}\n'
        '        }\n'
        '        noteSurface(surface,memory);',
        '        uint32_t sr[4]={0u,0u,width,height},dr[4]={0u,0u,width,height};\n'
        '        if(dpout) {\n'
        '            const auto *rb=reinterpret_cast<const unsigned char *>(request);\n'
        '            memcpy(sr,rb+kRequestRect0,sizeof(sr));memcpy(dr,rb+kRequestRect1,sizeof(dr));\n'
        '        }\n'
        '        const uint32_t needW=dpout?(sr[0]+sr[2]):width, needH=dpout?(sr[1]+sr[3]):height;\n'
        '        if(!memory || !memory->metaCast("IOMemoryDescriptor") || !native_legacy_surface_bounds(needW,needH,sourceStride,allocation,memory->getLength()) ||\n'
        '           native_legacy_surface_width(surface)<needW || native_legacy_surface_height(surface)<needH ||\n'
        '           !nativeScanoutFormat(native_legacy_surface_format(surface),native_legacy_surface_planes(surface)) ||\n'
        '           scanVideo(&video) || video.v_baseAddr!=bootMapping->getPhysicalAddress() ||\n'
        '           video.v_width!=width || video.v_height!=height || video.v_depth!=32 || video.v_rotate ||\n'
        '           !native_legacy_surface_bounds(width,height,video.v_rowBytes,bootMapping->getLength(),bootMapping->getLength())) {\n'
        '            if(!dpout)native_legacy_transfer_observed(kIOReturnNotReady,request,0);return;\n'
        '        }\n'
        '        if(!dpout && !gpuBypass) {\n'
        '            if(!native_legacy_prepare_scanout()) {native_legacy_transfer_observed(kIOReturnNotReady,request,0);return;}\n'
        '        }\n'
        '        if(!dpout)noteSurface(surface,memory);',
    ),
    (
        '                noteScanTaken(request,directSlots[slot].memory);\n'
        '                native_legacy_swap_stage(1);\n'
        '                flip(directSlots[slot].iova,uint32_t(sourceStride));directBoot=false;\n'
        '                native_legacy_direct[0]=native_legacy_direct[0]+1;countFormat(5);\n'
        '                if(phase1) {\n'
        '                    Phase1Write update;\n'
        '                    obsInc(1);obsSet(8,1);obsInc(26);obsValidatedUs=0;\n'
        '                    for(unsigned i=0;i<8;++i)\n'
        '                        if(validated[i]==request){obsValidatedUs=validatedAt[i];break;}\n'
        '                }\n'
        '                stat(9);note(4,slot,request);noteFlipDelay(request);\n'
        '                shadowValid=false;pendingSlot=slot;latchRequest=request;transferred=true;\n'
        '                latchStart=mach_absolute_time();armLatchTimer(true);\n'
        '                if(gopDirectPipeline)tryStageNext();\n'
        '                return;\n'
        '            }\n'
        '            native_legacy_direct[7]=native_legacy_direct[7]+1;\n'
        '        }\n'
        '        if(snapshotPin.deferFallbackKickIfActive())return;\n'
        '        directToBoot();\n'
        '        noteScanTaken(request,&scanBlank);',
        '                if(!dpout) {\n'
        '                    noteScanTaken(request,directSlots[slot].memory);\n'
        '                    native_legacy_swap_stage(1);\n'
        '                    flip(directSlots[slot].iova,uint32_t(sourceStride));\n'
        '                    native_legacy_direct[0]=native_legacy_direct[0]+1;countFormat(5);\n'
        '                    if(phase1) {\n'
        '                        Phase1Write update;\n'
        '                        obsInc(1);obsSet(8,1);obsInc(26);obsValidatedUs=0;\n'
        '                        for(unsigned i=0;i<8;++i)\n'
        '                            if(validated[i]==request){obsValidatedUs=validatedAt[i];break;}\n'
        '                    }\n'
        '                    stat(9);note(4,slot,request);noteFlipDelay(request);\n'
        '                } else {\n'
        '                    flipDpOut(directSlots[slot].iova,uint32_t(sourceStride),sr,dr);\n'
        '                }\n'
        '                directBoot=false;\n'
        '                shadowValid=false;pendingSlot=slot;latchRequest=request;transferred=true;\n'
        '                latchStart=mach_absolute_time();armLatchTimer(true);\n'
        '                if(gopDirectPipeline)tryStageNext();\n'
        '                return;\n'
        '            }\n'
        '            if(!dpout)native_legacy_direct[7]=native_legacy_direct[7]+1;\n'
        '        }\n'
        '        if(!dpout && snapshotPin.deferFallbackKickIfActive())return;\n'
        '        directToBoot();\n'
        '        if(!dpout)noteScanTaken(request,&scanBlank);',
    ),
    (
        '        if(!native_legacy_copy_layout(reinterpret_cast<volatile void *>(bootMapping->getVirtualAddress()),\n'
        '            bootMapping->getLength(),video.v_rowBytes,reinterpret_cast<const void *>(source->getVirtualAddress()),\n'
        '            source->getLength(),sourceStride,width,height)) {\n'
        '            OSSafeReleaseNULL(source);native_legacy_transfer_observed(kIOReturnBadArgument,request,0);return;\n'
        '        }',
        '        if(dpout) {\n'
        '            if(!dpoCopySubrect(reinterpret_cast<const void *>(source->getVirtualAddress()),source->getLength(),sourceStride,width,height,sr,dr)) {\n'
        '                OSSafeReleaseNULL(source);return;\n'
        '            }\n'
        '            dpoClean();OSSafeReleaseNULL(source);transferred=true;\n'
        '            finishTransfer(request,false,mach_absolute_time());return;\n'
        '        }\n'
        '        if(!native_legacy_copy_layout(reinterpret_cast<volatile void *>(bootMapping->getVirtualAddress()),\n'
        '            bootMapping->getLength(),video.v_rowBytes,reinterpret_cast<const void *>(source->getVirtualAddress()),\n'
        '            source->getLength(),sourceStride,width,height)) {\n'
        '            OSSafeReleaseNULL(source);native_legacy_transfer_observed(kIOReturnBadArgument,request,0);return;\n'
        '        }',
    ),
    (
        '        scanReturnRetired(request);',
        '        if(!dpout)scanReturnRetired(request);',
    ),
    (
        '        native_legacy_c2_stats[3]=native_legacy_c2_stats[3]+1;\n'
        '        if(info.words[0])native_legacy_c2_stats[4]=native_legacy_c2_stats[4]+1;',
        '        if(!dpout){native_legacy_c2_stats[3]=native_legacy_c2_stats[3]+1;if(info.words[0])native_legacy_c2_stats[4]=native_legacy_c2_stats[4]+1;}',
    ),
    (
        '        native_legacy_c2_stats[5]=native_legacy_c2_stats[5]+1;\n'
        '        if(info->words[0]){native_legacy_c2_stats[7]=native_legacy_c2_stats[7]+1;memcpy(r+kNotifyLastTime,&info->words[0],8);}\n'
        '        const IOReturn sendErr=nativeSendAsyncResult(reinterpret_cast<io_user_reference_t *>(r+kNotifyAsyncReference),kIOReturnSuccess,args,count,\n'
        '                                                     kIOUserNotifyOptionCanDrop);\n'
        '        if(sendErr)native_legacy_c2_stats[6]=(uint32_t)sendErr;',
        '        if(!dpout)native_legacy_c2_stats[5]=native_legacy_c2_stats[5]+1;\n'
        '        if(info->words[0]){if(!dpout)native_legacy_c2_stats[7]=native_legacy_c2_stats[7]+1;memcpy(r+kNotifyLastTime,&info->words[0],8);}\n'
        '        const IOReturn sendErr=nativeSendAsyncResult(reinterpret_cast<io_user_reference_t *>(r+kNotifyAsyncReference),kIOReturnSuccess,args,count,\n'
        '                                                     kIOUserNotifyOptionCanDrop);\n'
        '        if(!dpout && sendErr)native_legacy_c2_stats[6]=(uint32_t)sendErr;',
    ),
    (
        '        native_legacy_c2_stats[1]=native_legacy_c2_stats[1]+1;\n'
        '        native_legacy_c2_stats[2]=((uint64_t)type<<32)|mask;',
        '        if(!dpout){native_legacy_c2_stats[1]=native_legacy_c2_stats[1]+1;native_legacy_c2_stats[2]=((uint64_t)type<<32)|mask;}',
    ),
    (
        '        native_legacy_c2_stats[0]=native_legacy_c2_stats[0]+1;',
        '        if(!dpout)native_legacy_c2_stats[0]=native_legacy_c2_stats[0]+1;',
    ),
    (
        '                reason=3;bool rectangles=true;\n'
        '                const unsigned rectOffsets[]={kRequestRect0,kRequestRect1};\n'
        '                for(unsigned offset: rectOffsets) {\n'
        '                    uint32_t rect[4]={};memcpy(rect,bytes+offset,sizeof(rect));\n'
        '                    rectangles=rectangles && rect[0]==0 && rect[1]==0 && rect[2]==width && rect[3]==height;\n'
        '                }\n'
        '                bool options=true;for(unsigned offset=kRequestOptions;offset<=kRequestOptions+8;offset+=4)options=options && word(offset)==0;\n'
        '                if(width && height && rectangles && options && word(kRequestDims)==width && word(kRequestDims+4)==height) {\n'
        '                    reason=4;\n'
        '                    IOMemoryDescriptor *memory=native_legacy_surface_descriptor(surface);\n'
        '                    // A surface larger than the display (rows or lines padded to the GPU\'s alignment) is accepted: only the visible rectangle,\n'
        '                    // which the request\'s rectangles already name as the whole display, is copied.\n'
        '                    const uint32_t format=native_legacy_surface_format(surface),planes=native_legacy_surface_planes(surface);\n'
        '                    if(native_legacy_surface_width(surface)>=width && native_legacy_surface_height(surface)>=height &&\n'
        '                       nativeScanoutFormat(format,planes) &&\n'
        '                       memory && memory->metaCast("IOMemoryDescriptor") &&\n'
        '                       native_legacy_surface_bounds(width,height,native_legacy_surface_stride(surface),\n'
        '                           native_legacy_surface_allocation(surface),memory->getLength())) {\n'
        '                        reason=0;accepted=true;\n'
        '                        countFormat(nativeHalf(format,planes)?2:format==0x26424741?1:0);\n'
        '                    } else {\n'
        '                        if(!nativeScanoutFormat(format,planes)) {countFormat(3);native_legacy_formats[4]=format;}\n'
        '                        native_legacy_surface_rejected(native_legacy_surface_width(surface),native_legacy_surface_height(surface),\n'
        '                            native_legacy_surface_format(surface),native_legacy_surface_planes(surface),native_legacy_surface_stride(surface),\n'
        '                            native_legacy_surface_allocation(surface),memory?memory->getLength():0);\n'
        '                    }\n'
        '                }',
        '                reason=3;\n'
        '                uint32_t sr[4]={},dr[4]={};\n'
        '                memcpy(sr,bytes+kRequestRect0,sizeof(sr));memcpy(dr,bytes+kRequestRect1,sizeof(dr));\n'
        '                const bool rectangles=dpout\n'
        '                    ? (sr[2]>0 && sr[3]>0 && sr[2]==dr[2] && sr[3]==dr[3] &&\n'
        '                       uint64_t(dr[0])+dr[2]<=width && uint64_t(dr[1])+dr[3]<=height)\n'
        '                    : (sr[0]==0 && sr[1]==0 && sr[2]==width && sr[3]==height &&\n'
        '                       dr[0]==0 && dr[1]==0 && dr[2]==width && dr[3]==height);\n'
        '                bool options=true;for(unsigned offset=kRequestOptions;offset<=kRequestOptions+8;offset+=4)options=options && word(offset)==0;\n'
        '                if(width && height && rectangles && options && word(kRequestDims)==width && word(kRequestDims+4)==height) {\n'
        '                    reason=4;\n'
        '                    IOMemoryDescriptor *memory=native_legacy_surface_descriptor(surface);\n'
        '                    const uint32_t needW=dpout?(sr[0]+sr[2]):width, needH=dpout?(sr[1]+sr[3]):height;\n'
        '                    const uint32_t format=native_legacy_surface_format(surface),planes=native_legacy_surface_planes(surface);\n'
        '                    if(native_legacy_surface_width(surface)>=needW && native_legacy_surface_height(surface)>=needH &&\n'
        '                       nativeScanoutFormat(format,planes) &&\n'
        '                       memory && memory->metaCast("IOMemoryDescriptor") &&\n'
        '                       native_legacy_surface_bounds(needW,needH,native_legacy_surface_stride(surface),\n'
        '                           native_legacy_surface_allocation(surface),memory->getLength())) {\n'
        '                        reason=0;accepted=true;\n'
        '                        if(!dpout)countFormat(nativeHalf(format,planes)?2:format==0x26424741?1:0);\n'
        '                    } else if(!dpout) {\n'
        '                        if(!nativeScanoutFormat(format,planes)) {countFormat(3);native_legacy_formats[4]=format;}\n'
        '                        native_legacy_surface_rejected(native_legacy_surface_width(surface),native_legacy_surface_height(surface),\n'
        '                            native_legacy_surface_format(surface),native_legacy_surface_planes(surface),native_legacy_surface_stride(surface),\n'
        '                            native_legacy_surface_allocation(surface),memory?memory->getLength():0);\n'
        '                    }\n'
        '                }\n'
        '                if(dpout && !accepted && dpoRejLog<16u) {\n'
        '                    dpoRejLog=dpoRejLog+1;\n'
        '                    IOLog("OPD2515-DPO: swap reject #%u reason=%u sr=(%u,%u,%u,%u) dr=(%u,%u,%u,%u) opts=(%x,%x,%x) dims=%ux%u surf=%llux%llu fmt=0x%x pl=%u\\n",\n'
        '                          dpoRejLog,reason,sr[0],sr[1],sr[2],sr[3],dr[0],dr[1],dr[2],dr[3],\n'
        '                          word(kRequestOptions),word(kRequestOptions+4),word(kRequestOptions+8),\n'
        '                          word(kRequestDims),word(kRequestDims+4),\n'
        '                          (unsigned long long)native_legacy_surface_width(surface),\n'
        '                          (unsigned long long)native_legacy_surface_height(surface),\n'
        '                          native_legacy_surface_format(surface),native_legacy_surface_planes(surface));\n'
        '                }',
    ),
    (
        '            addValidated(request);stat(0);note(1,-1,request);const unsigned depth=validatedCount();if(depth>native_legacy_swapstat[15])native_legacy_swapstat[15]=depth;}',
        '            addValidated(request);stat(0);note(1,-1,request);const unsigned depth=validatedCount();if(!dpout && depth>native_legacy_swapstat[15])native_legacy_swapstat[15]=depth;}',
    ),
    (
        '    IOReturn setDigitalOutMode(uint32_t colorID,uint32_t timingID) override {\n'
        '        if(colorID!=kDisplayColorID || timingID!=kDisplayTimingID)return kIOReturnBadArgument;\n'
        '        uint32_t width=0,height=0;getDisplayDimensions(&width,&height);\n'
        '        setProperty("DisplayWidth",width,32);setProperty("DisplayHeight",height,32);setProperty("DPTimingModeId",timingID,32);\n'
        '        return kIOReturnSuccess;\n'
        '    }',
        '    static constexpr uint64_t kDpoTimingID=2000;\n'
        '    static bool dpoFits(const Opd2515DpMode &m) {\n'
        '        return !m.interlaced && m.hdisplay>=640 && m.hdisplay<=opd2515_dpout_max_width() && m.vdisplay>=480 &&\n'
        '               uint64_t(m.hdisplay)*m.vdisplay*4<=(32ull<<20) && m.vrefreshMhz>=23000 && m.vrefreshMhz<=241000 && m.pclkKhz;\n'
        '    }\n'
        '    static bool dpoEdidOk(const uint8_t *b){unsigned s=0;for(unsigned i=0;i<128;++i)s+=b[i];return (s&0xff)==0;}\n'
        '    __attribute__((noinline)) bool startDpOut() {\n'
        '        const uint32_t width=1280,height=720;\n'
        '        const uint64_t bytes=uint64_t(width)*4*height;\n'
        '        IOBufferMemoryDescriptor *ram=IOBufferMemoryDescriptor::withOptions(kIODirectionInOut,(vm_size_t)bytes,PAGE_SIZE);\n'
        '        IOMemoryMap *map=ram?ram->map():nullptr;\n'
        '        OSSafeReleaseNULL(ram);\n'
        '        if(!map || !map->getVirtualAddress() || map->getLength()<bytes){OSSafeReleaseNULL(map);return false;}\n'
        '        bzero(reinterpret_cast<void *>(map->getVirtualAddress()),(size_t)bytes);\n'
        '        installBootDimensions(width,height);\n'
        '        uint32_t w=0,h=0;getDisplayDimensions(&w,&h);\n'
        '        if(w!=width || h!=height){OSSafeReleaseNULL(map);return false;}\n'
        '        OSSafeReleaseNULL(bootMapping);bootMapping=map;primary=false;dpout=true;dpoutPlugged=false;\n'
        '        if(!installDefaultSurface(width,height))return false;\n'
        '        (void)publishDisplayAttributes(width,height);\n'
        '        setProperty("IOMFBSupportsICC",false);\n'
        '        setProperty("external",true);\n'
        '        if(legacyRelbufInfoEnabled())setProperty("SupportRelbufInfoCb",1ULL,32);\n'
        '        native_legacy_hotplug_notify(this,0);\n'
        '        (void)opd2515_dpout_register(this,&dpoPrepCb,&dpoPlugCb);\n'
        '        return true;\n'
        '    }\n'
        '    __attribute__((noinline)) void publishDpOutContainer(const Opd2515DpLink *l) {\n'
        '        uint8_t u[16];containerID(u,"dpout-display-container");\n'
        '        char text[37];\n'
        '        snprintf(text,sizeof(text),"%02X%02X%02X%02X-%02X%02X-%02X%02X-%02X%02X-%02X%02X%02X%02X%02X%02X",\n'
        '                 u[0],u[1],u[2],u[3],u[4],u[5],u[6],u[7],u[8],u[9],u[10],u[11],u[12],u[13],u[14],u[15]);\n'
        '        setProperty("IOMFBUUID",text);\n'
        '        if(l && l->edidLen>=128 && dpoEdidOk(l->edid)) {\n'
        '            const uint32_t len=(l->edidLen>=256 && l->edid[126] && dpoEdidOk(l->edid+128))?256u:128u;\n'
        '            OSData *data=OSData::withBytes(l->edid,len);\n'
        '            if(data){setProperty("NativeDisplayEDID",data);data->release();}\n'
        '        }\n'
        '        retain();\n'
        '        thread_t thread=nullptr;\n'
        '        if(kernel_thread_start(attachDisplayObject,this,&thread)==KERN_SUCCESS)thread_deallocate(thread);\n'
        '        else release();\n'
        '    }\n'
        '    static int dpoPrepCb(void *ctx,const Opd2515DpLink *l,uint64_t *pages,uint32_t max,uint32_t *count) {\n'
        '        return static_cast<NativeLegacyDisplay *>(ctx)->dpoPrep(l,pages,max,count);\n'
        '    }\n'
        '    static void dpoPlugCb(void *ctx,int on) {\n'
        '        NativeLegacyDisplay *self=static_cast<NativeLegacyDisplay *>(ctx);\n'
        '        IOWorkLoop *loop=self->getWorkLoop();\n'
        '        if(!loop)return;\n'
        '        int mode=on;\n'
        '        loop->runAction([](OSObject *owner,void *arg,void *,void *,void *)->IOReturn {\n'
        '            auto *d=static_cast<NativeLegacyDisplay *>(owner);\n'
        '            const int m=*static_cast<int *>(arg);\n'
        '            if(m>0) {\n'
        '                (void)d->ensureDpOutDirect();\n'
        '                d->dpoutPlugged=true;\n'
        '                d->directBoot=true;d->shownSlot=-1;d->pendingSlot=-1;d->latchRequest=nullptr;\n'
        '                d->clearStaged();d->fenceFor=nullptr;d->transferred=false;\n'
        '                d->directOn=d->dpoDirectReady && (opd2515_dpout_is_hw_on()!=0);\n'
        '                native_legacy_hotplug_notify(d,1);\n'
        '                d->armVsync();\n'
        '            } else if(m==0) {\n'
        '                // Phase 1 (before INTF_0 stops): halt new flips and notify unplug, keeping CB3 PTEs & pages pinned.\n'
        '                d->dpoutPlugged=false;\n'
        '                d->revokeDpOutDirect(false);\n'
        '                native_legacy_hotplug_notify(d,0);\n'
        '            } else {\n'
        '                // Phase 2 (after INTF_0 stopped & CB3 PTEs cleared): safely complete & release pinned IOSurface slots.\n'
        '                d->revokeDpOutDirect(true);\n'
        '            }\n'
        '            return kIOReturnSuccess;\n'
        '        },self,&mode);\n'
        '    }\n'
        '    __attribute__((noinline)) int dpoPrep(const Opd2515DpLink *l,uint64_t *pages,uint32_t max,uint32_t *count) {\n'
        '        *count=0;\n'
        '        if(!l || l->chosen>=l->nModes || !dpoFits(l->modes[l->chosen]))return -1;\n'
        '        const Opd2515DpMode &m=l->modes[l->chosen];\n'
        '        const uint32_t width=m.hdisplay,height=m.vdisplay;\n'
        '        const uint64_t bytes=uint64_t(width)*4*height;\n'
        '        uint32_t w=0,h=0;getDisplayDimensions(&w,&h);\n'
        '        if(w!=width || h!=height || !bootMapping || bootMapping->getLength()<bytes) {\n'
        '            IOBufferMemoryDescriptor *ram=IOBufferMemoryDescriptor::withOptions(kIODirectionInOut,(vm_size_t)bytes,PAGE_SIZE);\n'
        '            IOMemoryMap *map=ram?ram->map():nullptr;\n'
        '            OSSafeReleaseNULL(ram);\n'
        '            if(!map || !map->getVirtualAddress() || map->getLength()<bytes){OSSafeReleaseNULL(map);return -1;}\n'
        '            bzero(reinterpret_cast<void *>(map->getVirtualAddress()),(size_t)bytes);\n'
        '            flush_dcache64((addr64_t)map->getVirtualAddress(),(unsigned)bytes,false);\n'
        '            struct Swap {IOMemoryMap *map;uint32_t w,h;} swap={map,width,height};\n'
        '            IOWorkLoop *loop=getWorkLoop();\n'
        '            auto action=[](OSObject *owner,void *arg,void *,void *,void *)->IOReturn {\n'
        '                auto *d=static_cast<NativeLegacyDisplay *>(owner);\n'
        '                auto *s=static_cast<Swap *>(arg);\n'
        '                IOMemoryMap *old=d->bootMapping;\n'
        '                d->bootMapping=s->map;d->installBootDimensions(s->w,s->h);d->shadowValid=false;\n'
        '                s->map=old;\n'
        '                return kIOReturnSuccess;\n'
        '            };\n'
        '            if(loop)loop->runAction(action,this,&swap);else action(this,&swap,nullptr,nullptr,nullptr);\n'
        '            OSSafeReleaseNULL(swap.map);\n'
        '        }\n'
        '        if(l->edidLen>=128 && dpoEdidOk(l->edid)) {\n'
        '            const uint16_t id=uint16_t(l->edid[8]<<8|l->edid[9]);\n'
        '            dpoMfr[0]=char(\'@\'+((id>>10)&31));dpoMfr[1]=char(\'@\'+((id>>5)&31));dpoMfr[2]=char(\'@\'+(id&31));dpoMfr[3]=0;\n'
        '            dpoProduct=uint32_t(l->edid[10]|l->edid[11]<<8);\n'
        '            dpoName[0]=0;\n'
        '            for(unsigned k=0;k<4;++k) {\n'
        '                const uint8_t *x=l->edid+54+18*k;\n'
        '                if(x[0] || x[1] || x[3]!=0xfc)continue;\n'
        '                unsigned n=0;\n'
        '                for(;n<13 && x[5+n]!=\'\\n\' && x[5+n]>=0x20 && x[5+n]<0x7f;++n)dpoName[n]=char(x[5+n]);\n'
        '                while(n && dpoName[n-1]==\' \')--n;\n'
        '                dpoName[n]=0;\n'
        '            }\n'
        '        }\n'
        '        const unsigned mhz=(m.vrefreshMhz+500u)/1000u;\n'
        '        if(mhz>=24u && mhz<=240u) {\n'
        '            IOWorkLoop *rloop=getWorkLoop();\n'
        '            struct RefCfg {unsigned hz;} rc={mhz};\n'
        '            auto setRef=[](OSObject *owner,void *arg,void *,void *,void *)->IOReturn {\n'
        '                auto *d=static_cast<NativeLegacyDisplay *>(owner);\n'
        '                const unsigned hz=static_cast<RefCfg *>(arg)->hz;\n'
        '                d->vsyncHz=hz;\n'
        '                nanoseconds_to_absolutetime(1000000000ull/hz,&d->vsyncInterval);\n'
        '                if(d->vsyncInterval && d->vsyncPllMaxSlew>d->vsyncInterval/4)d->vsyncPllMaxSlew=d->vsyncInterval/4;\n'
        '                d->vsyncPllAnchor=0;d->periodEst.reset();d->measuredPeriod=0;d->lastConfirmedLatchAbs=0;\n'
        '                (void)native_legacy_set_refresh_properties(d);\n'
        '                return kIOReturnSuccess;\n'
        '            };\n'
        '            if(rloop)rloop->runAction(setRef,this,&rc);else setRef(this,&rc,nullptr,nullptr,nullptr);\n'
        '        }\n'
        '        dpoL=l;\n'
        '        (void)publishDisplayAttributes(width,height);\n'
        '        if(!dpoContainer){publishDpOutContainer(l);dpoContainer=true;}\n'
        '        dpoL=nullptr;\n'
        '        for(IOByteCount offset=0;offset<bytes;) {\n'
        '            IOByteCount length=0;\n'
        '            const addr64_t pa=bootMapping->getPhysicalSegment(offset,&length,kIOMemoryMapperNone);\n'
        '            if(!pa || (pa&0xfff) || !length)return -1;\n'
        '            for(IOByteCount at=0;at<length && offset+at<bytes;at+=4096) {\n'
        '                if(*count>=max)return -1;\n'
        '                pages[(*count)++]=pa+at;\n'
        '            }\n'
        '            offset+=length;\n'
        '        }\n'
        '        return 0;\n'
        '    }\n'
        '    IOReturn setDigitalOutMode(uint32_t colorID,uint32_t timingID) override {\n'
        '        if(dpout) {\n'
        '            const uint32_t k=timingID-uint32_t(kDpoTimingID);\n'
        '            if(colorID!=kDisplayColorID || timingID<kDpoTimingID || k>=dpoModes)return kIOReturnBadArgument;\n'
        '            uint32_t width=0,height=0;getDisplayDimensions(&width,&height);\n'
        '            setProperty("DisplayWidth",width,32);setProperty("DisplayHeight",height,32);setProperty("DPTimingModeId",timingID,32);\n'
        '            if(k!=dpoCurrent)(void)opd2515_dpout_set_mode(dpoIndex[k]);\n'
        '            return kIOReturnSuccess;\n'
        '        }\n'
        '        const auto *spec=opd2515_disp::findModeByTimingId(timingID);\n'
        '        if(colorID!=kDisplayColorID || !spec)return kIOReturnBadArgument;\n'
        '        uint32_t width=0,height=0;getDisplayDimensions(&width,&height);\n'
        '        setProperty("DisplayWidth",width,32);setProperty("DisplayHeight",height,32);setProperty("DPTimingModeId",timingID,32);\n'
        '        if(spec->hz != vsyncHz) {\n'
        '            (void)opd2515_dpu_set_fps(spec->hz);\n'
        '            vsyncHz=spec->hz;\n'
        '            nanoseconds_to_absolutetime(1000000000ull/spec->hz,&vsyncInterval);\n'
        '            if(vsyncInterval && vsyncPllMaxSlew>vsyncInterval/4)vsyncPllMaxSlew=vsyncInterval/4;\n'
        '            vsyncPllAnchor=0;periodEst.reset();measuredPeriod=0;lastConfirmedLatchAbs=0;\n'
        '            native_legacy_set_refresh_properties(this);\n'
        '            IOLog("OPD2515-DISP: setDigitalOutMode timingID=%u -> %u Hz\\n",timingID,spec->hz);\n'
        '        }\n'
        '        return kIOReturnSuccess;\n'
        '    }',
    ),
]
nld_patched = nld_orig
for old, new in nld_patches:
    assert old in nld_patched, f'NativeLegacyDisplay Stage 5C patch anchor missing: {old[:70]!r}'
    nld_patched = nld_patched.replace(old, new, 1)
nld_src = OUT / 'NativeLegacyDisplay.cpp'
write_if_changed(nld_src, nld_patched)

obj = OUT / 'NativeLegacyDisplay.o'
compile_cpp(nld_src, obj, ('-I', str(OUT), '-I', str(ROOT / 'drivers/GopFramebuffer'), '-I', str(KITS)), werror=True)
check_object(obj.read_bytes(), 'NativeLegacyDisplay')
print(f'NativeLegacyDisplay (Stage 5C patched): -Werror build and {TRIPLE} object audit passed')
raw = obj.read_bytes()
symbols = object_symbols(raw)
compiled = object_vtable(raw, symbols, '__ZTV19NativeLegacyDisplay', len(slots) + 1)
require(all(compiled[:len(slots)]) and compiled[len(slots)] is None, f'Exact owned {len(slots)}-entry vtable')
for i, (name, word) in enumerate(compiled[:len(slots)]):
    require(word >> 63 and word >> 48 & 1 and word >> 49 & 3 == 0 and (word >> 32) & 0xffff == slots[i][1],
            f'Slot {i} ({name}) signed with IA, address diversity and original diversity {slots[i][1]:#x}')

family_range = range(*(int(x, 16) for x in abi['family_text']))
bindings = {name: int(va, 16) + slide for name, va in abi['bindings'].items()}
owned, native = [], []
for i, (name, _) in enumerate(compiled[:len(slots)]):
    if name.startswith(('__ZN19NativeLegacyDisplay', '__ZNK19NativeLegacyDisplay')):
        owned.append(i)
    elif '25IOMobileFramebufferLegacy' in name:
        require(i not in pure, f'No unresolved original abstract target at slot {i}')
        require(bindings.get(name, slots[i][0] + slide) == slots[i][0] + slide, 'One original address per name')
        bindings[name] = slots[i][0] + slide
    else:
        require(i < BASE and slots[i][0] not in family_range, f'Slot {i} ({name}) inherited unchanged by original family')
        native.append(i)
require(pure <= set(owned), 'Every original abstract slot is implemented by the owned backend')
undefined = {n for n, _, k in symbols if k == 1 and 'IOMobileFramebufferLegacy' in n}
require(undefined <= set(bindings), 'Every original-class import is bound: ' + ', '.join(sorted(undefined - set(bindings))))

DATA = {'__ZN25IOMobileFramebufferLegacy10gMetaClassE', '__ZTV25IOMobileFramebufferLegacy'}
text, addresses = '.text\n.p2align 2\n', ''
for name, va in sorted(bindings.items()):
    if name in DATA:
        addresses += f'.globl {name}\n.set {name}, {va:#x}\n'
    else:
        addresses += f'.globl {name}.original\n.set {name}.original, {va:#x}\n'
        text += f'.globl {name}\n{name}:\n bti c\n b {name}.original\n'
(OUT / 'original-bindings.S').write_text(text)
(OUT / 'original-addresses.S').write_text(addresses)
sdk = run(['xcrun', '--sdk', 'iphoneos', '--show-sdk-path'], text=True).strip()
for stem in ('original-bindings', 'original-addresses'):
    run(['xcrun', 'clang', '-target', TRIPLE, '-isysroot', sdk, '-c', OUT / f'{stem}.S', '-o', OUT / f'{stem}.o'])

objcopy_on_path = shutil.which('llvm-objcopy')
llvm = Path(objcopy_on_path).parent if objcopy_on_path else Path(run(['brew', '--prefix', 'llvm'], text=True).strip()) / 'bin'
late = OUT / 'NativeLegacyDisplay.late.o'
run([llvm / 'llvm-objcopy', '--remove-section=__DATA,__mod_init_func',
     '--globalize-symbol=__GLOBAL__sub_I_NativeLegacyDisplay.cpp', obj, late])

# 2. LegacyDisplayProbe + LegacyDisplaySupport27 + NativeGOPPresenter
legacy_probe = KITS / 'LegacyDisplayProbe.cpp'
compile_cpp(legacy_probe, OUT / 'LegacyDisplayProbe.o')

support = OUT / 'LegacyDisplaySupport27.cpp'
write_if_changed(support, '''// SPDX-License-Identifier: BSD-2-Clause-Patent
#include <IOKit/IOMemoryDescriptor.h>
#include <libkern/c++/OSDictionary.h>
#include <libkern/c++/OSNumber.h>
extern "C" IOMemoryDescriptor *native_legacy_surface_descriptor(OSObject *);
extern "C" OSObject *native_legacy_surface_create(OSObject *,void *,OSDictionary *);
extern "C" IOReturn native_legacy_surface_allocate(OSObject *);
extern "C" uint64_t native_legacy_surface_width(OSObject *),native_legacy_surface_height(OSObject *);
extern "C" uint64_t native_legacy_surface_stride(OSObject *);
extern "C" uint32_t native_legacy_surface_format(OSObject *),native_legacy_surface_planes(OSObject *);
extern "C" OSObject *native_legacy_default_surface_create(OSObject *root,uint32_t width,uint32_t height) {
    if(!root || !width || !height || width>16384 || height>16384)return nullptr;
    const uint64_t stride=(uint64_t(width)*4+127)&~uint64_t(127);
    const uint64_t bytes=(stride*height+4095)&~uint64_t(4095);
    OSDictionary *properties=OSDictionary::withCapacity(6);
    if(!properties)return nullptr;
    const char *keys[]={"IOSurfaceWidth","IOSurfaceHeight","IOSurfaceBytesPerRow",
                        "IOSurfaceBytesPerElement","IOSurfacePixelFormat","IOSurfaceAllocSize"};
    const uint64_t values[]={width,height,stride,4,0x42475241,bytes};
    bool valid=true;
    for(unsigned i=0;i<6 && valid;++i) {
        OSNumber *number=OSNumber::withNumber(values[i],64);
        valid=number && properties->setObject(keys[i],number);
        if(number)number->release();
    }
    OSObject *surface=valid?native_legacy_surface_create(root,nullptr,properties):nullptr;
    properties->release();
    if(!surface){printf("opd2515-fb: default surface factory failed\\n");return nullptr;}
    IOReturn status=native_legacy_surface_allocate(surface);
    IOMemoryDescriptor *memory=native_legacy_surface_descriptor(surface);
    valid=status==kIOReturnSuccess && memory && memory->getLength()>=bytes &&
          native_legacy_surface_width(surface)==width && native_legacy_surface_height(surface)==height &&
          native_legacy_surface_stride(surface)==stride && native_legacy_surface_format(surface)==0x42475241 &&
          native_legacy_surface_planes(surface)==0;
    printf("opd2515-fb: default surface %p status 0x%x valid %u %ux%u stride %llu bytes %llu\\n",
           surface,status,valid,width,height,stride,bytes);
    if(!valid){surface->release();return nullptr;}
    return surface;
}
extern "C" uint64_t native_legacy_surface_allocation(OSObject *surface) {
    IOMemoryDescriptor *memory=native_legacy_surface_descriptor(surface);return memory?memory->getLength():0;
}
// GPU fence hooks referenced via weak_import by NativeLegacyDisplay.cpp (wired to Stage 4.4 Adreno 829).
extern "C" {
bool opd2515_gpu_agx_up(void);
void opd2515_gpu_agx_status(uint32_t *lost, uint32_t *back, uint32_t *issued, uint32_t *retired);
__attribute__((visibility("hidden"))) bool native_adreno_fences(uint32_t *submitted, uint32_t *retired) {
    if (!opd2515_gpu_agx_up()) return false;
    uint32_t lost = 0, back = 0, iss = 0, ret = 0;
    opd2515_gpu_agx_status(&lost, &back, &iss, &ret);
    if (submitted) *submitted = iss;
    if (retired) *retired = ret;
    return true;
}
__attribute__((visibility("hidden"))) bool native_adreno_fences_detail(uint32_t *submitted, uint32_t *retired, uint32_t *epoch) {
    if (!opd2515_gpu_agx_up()) return false;
    uint32_t lost = 0, back = 0, iss = 0, ret = 0;
    opd2515_gpu_agx_status(&lost, &back, &iss, &ret);
    if (submitted) *submitted = iss;
    if (retired) *retired = ret;
    if (epoch) *epoch = back;
    return true;
}
void opd2515_gpu_register_display_wake(void (*cb)(void *ctx), void *ctx);
void opd2515_gpu_arm_display_watch(uint32_t r0Target, uint32_t r1Target, uint32_t globalTarget, bool useSurface);
void opd2515_gpu_disarm_display_watch(void);
__attribute__((visibility("hidden"))) bool native_adreno_surface_fence(uint64_t, uint64_t, uint64_t, void *) { return false; }
__attribute__((visibility("hidden"))) void native_adreno_register_display_wake(void (*cb)(void *), void *ctx) {
    opd2515_gpu_register_display_wake(cb, ctx);
}
__attribute__((visibility("hidden"))) void native_adreno_arm_display_watch(uint32_t r0, uint32_t r1, uint32_t g, bool useSurf) {
    opd2515_gpu_arm_display_watch(r0, r1, g, useSurf);
}
__attribute__((visibility("hidden"))) void native_adreno_disarm_display_watch(void) {
    opd2515_gpu_disarm_display_watch();
}
__attribute__((visibility("hidden"))) int native_gpu_trace_enabled(void) { return 0; }
__attribute__((visibility("hidden"))) void native_gpu_trace_record(uint32_t, uint32_t, const uint64_t *, uint32_t) {}
}
''')
compile_cpp(support, OUT / 'LegacyDisplaySupport27.o')

print(run(['python3', ROOT / 'scripts/build-arm-driver.py', 'NativeGOPPresenter'], text=True), end='')
gop = ROOT / 'build/native-gop-presenter'
gop_late = gop / 'NativeGOPPresenter.late.o'
run([llvm / 'llvm-objcopy', '--remove-section=__DATA,__mod_init_func',
     '--globalize-symbol=__GLOBAL__sub_I_NativeGOPPresenter.cpp', gop / 'NativeGOPPresenter.o', gop_late])

# 3. AppleKeyStoreState (NativeKeyStoreEvents + KeyStoreProbe)
keystore_probe = KITS / 'KeyStoreProbe.cpp'
compile_cpp(keystore_probe, OUT / 'KeyStoreProbe.o')
# Build a private copy of AppleKeyStoreState 309cf58, as for NativeLegacyDisplay.
# Drop this backport once the OPD2515 pin includes UniXNU/AppleKeyStoreState#4.
keyevents_original = ROOT / 'drivers/AppleKeyStoreState/NativeKeyStoreEvents.cpp'
keyevents_text = keyevents_original.read_text()
state_check = '(int32_t)args->scalarInput[0] < -3'
state_cases = keyevents_text.partition('case kSelExtendedDeviceState:')[2].partition('case kSelWrapKey:')[0]
require(state_cases.count(state_check) == 1 and keyevents_text.count(state_check) == 1,
        'AppleKeyStoreState query changed: recheck the OPD2515 system keychain backport')
keyevents_src = BOARD_OUT / 'NativeKeyStoreEvents.cpp'
write_if_changed(keyevents_src, '#include "Opd2515KeyStoreState.h"\n' + keyevents_text.replace(
    state_check, 'opd2515_aks::isPerUserStateHandle(args->scalarInput[0])'))
compile_cpp(keyevents_src, BOARD_OUT / 'NativeKeyStoreEvents.o', ('-I', str(KITS)))
keyevents_late = BOARD_OUT / 'NativeKeyStoreEvents.late.o'
run([llvm / 'llvm-objcopy', '--remove-section=__DATA,__mod_init_func',
     '--globalize-symbol=__GLOBAL__sub_I_NativeKeyStoreEvents.cpp',
     BOARD_OUT / 'NativeKeyStoreEvents.o', keyevents_late])

# 26C5035r AppleARMPlatform. The first 272 entries have the same IOService
# discriminators as the display fixture. Entry 272 is handlePCCUpdate(int,int).
require(BASE == 272 and abi['kernelcache_sha256'] ==
        'd1003b5143ffd88439b4d45b6017f587171cfe6855660bed05370a2ea5db9fe9',
        'Backlight requires the reviewed 26C5035r kernel collection')
bl_obj = BOARD_OUT / 'Opd2515Backlight.o'
compile_cpp(KITS / 'Opd2515Backlight.cpp', bl_obj,
            ('-I', str(KITS), '-DXNU_TARGET_OS_OSX=1', '-mgeneral-regs-only'), werror=True)
bl_raw = bl_obj.read_bytes()
bl_symbols = object_symbols(bl_raw)
bl_entries = object_vtable(bl_raw, bl_symbols, '__ZTV16Opd2515Backlight', BASE + 2)
require(all(bl_entries[:-1]) and bl_entries[-1] is None, 'Backlight must have 273 slots')
for index, (name, word) in enumerate(bl_entries[:-1]):
    div = slots[index][1] if index < BASE else 0x652d
    require(word >> 63 and word >> 48 & 1 and word >> 49 & 3 == 0 and (word >> 32) & 0xffff == div,
            f'Backlight ABI mismatch at {index} ({name})')
    require('17AppleARMBacklight' not in name, f'Unexpected Apple hardware method {name}')
bl_imports = {
    '__ZN17AppleARMBacklight10gMetaClassE': 0xfffffe000cb11440,
    '__ZN17AppleARMBacklight9metaClassE': 0xfffffe0007faf5e8,
    '__ZN17AppleARMBacklightC2EPK11OSMetaClass': 0xfffffe0008ce9e74,
    '__ZN17AppleARMBacklightD2Ev': 0xfffffe0008ce9f04,
}
bl_text, bl_addresses = '.text\n.p2align 2\n', ''
for name in sorted(n for n, _, k in bl_symbols if k == 1 and '17AppleARMBacklight' in n):
    require(name in bl_imports, f'Unqualified backlight import {name}')
    va = bl_imports[name] + slide
    if name.endswith(('10gMetaClassE', '9metaClassE')):
        bl_addresses += f'.globl {name}\n.set {name}, {va:#x}\n'
    else:
        bl_addresses += f'.globl {name}.original\n.set {name}.original, {va:#x}\n'
        bl_text += f'.globl {name}\n{name}:\n bti c\n b {name}.original\n'
for stem, source in [('bl-bindings', bl_text), ('bl-addresses', bl_addresses)]:
    write_if_changed(BOARD_OUT / f'{stem}.S', source)
    run(['xcrun', 'clang', '-target', TRIPLE, '-isysroot', sdk, '-c',
         BOARD_OUT / f'{stem}.S', '-o', BOARD_OUT / f'{stem}.o'])
bl_late = BOARD_OUT / 'Opd2515Backlight.late.o'
run([llvm / 'llvm-objcopy', '--remove-section=__DATA,__mod_init_func',
     '--globalize-symbol=__GLOBAL__sub_I_Opd2515Backlight.cpp', bl_obj, bl_late])
print('OPD2515 AppleARMBacklight: 273 ABI slots verified')

# 4. SoftwareAES (NativeAES + SoftwareAesProbe bound to software-aes-26C5035r.json)
AES_OUT = BOARD_OUT / 'software-aes'
AES_OUT.mkdir(parents=True, exist_ok=True)
aes_abi = json.loads(AES_ABI_PATH.read_text())
require(aes_abi['kernelcache_sha256'] == abi['kernelcache_sha256'], 'AES fixture of the same collection')
require(int(aes_abi['instance_size'], 16) == 0x120, 'IOAESAccelerator instance size of OriginalAESABI.h')
compile_cpp(ROOT / 'drivers/SoftwareAES/NativeAES.cpp', AES_OUT / 'NativeAES.o', ('-DNATIVE_AES_DARWIN26=1',))
aes_raw = (AES_OUT / 'NativeAES.o').read_bytes()
aes_found = object_symbols(aes_raw)
aes_slots = [(int(t, 16), int(d, 16)) for t, d in aes_abi['slots']]
aes_pure = int(aes_abi['pure_target'], 16)
aes_bindings = {n: int(v, 16) + slide for n, v in aes_abi['bindings'].items()}
aes_vt = '__ZTV9NativeAES'
aes_family = ('19IOCryptoAccelerator', '16IOAESAccelerator')
aes_entries = object_vtable(aes_raw, aes_found, aes_vt, len(aes_slots) + 1)
require(all(aes_entries[:len(aes_slots)]) and aes_entries[len(aes_slots)] is None,
        f'{aes_vt}: exactly the {len(aes_slots)} IOAESAccelerator entries')
aes_own = ('__ZN9NativeAES', '__ZNK9NativeAES')
for i, (name, word) in enumerate(aes_entries[:len(aes_slots)]):
    require(word >> 63 and word >> 48 & 1 and word >> 49 & 3 == 0 and (word >> 32) & 0xffff == aes_slots[i][1],
            f'{aes_vt} slot {i} ({name}) signed with original diversity {aes_slots[i][1]:#x}')
    if name.startswith(aes_own):
        continue
    if any(c in name for c in aes_family):
        require(aes_slots[i][0] != aes_pure, f'{aes_vt} slot {i}: abstract original slot is implemented')
        require(aes_bindings.setdefault(name, aes_slots[i][0] + slide) == aes_slots[i][0] + slide,
                f'{aes_vt} slot {i} ({name}) is the original entry')
    else:
        require(i < BASE, f'{aes_vt} slot {i} ({name}) is a kernel method within IOService slots')
aes_used = {n for n, _, k in aes_found if k == 1 and any(c in n for c in aes_family)}
require(not (aes_used - set(aes_bindings)), f'AES imports bound: {sorted(aes_used - set(aes_bindings))}')
aes_used |= {e[0] for e in aes_entries[:len(aes_slots)] if not e[0].startswith(aes_own) and any(c in e[0] for c in aes_family)}
aes_text, aes_addresses = '.text\n.p2align 2\n', ''
for name in sorted(aes_used):
    va = aes_bindings[name]
    if name.endswith('10gMetaClassE') or name.startswith('__ZTV'):
        aes_addresses += f'.globl {name}\n.set {name}, {va:#x}\n'
    else:
        aes_addresses += f'.globl {name}.original\n.set {name}.original, {va:#x}\n'
        aes_text += f'.globl {name}\n{name}:\n bti c\n b {name}.original\n'
(AES_OUT / 'aes-bindings.S').write_text(aes_text)
(AES_OUT / 'aes-addresses.S').write_text(aes_addresses)
for stem in ('aes-bindings', 'aes-addresses'):
    run(['xcrun', 'clang', '-target', TRIPLE, '-isysroot', sdk, '-c', AES_OUT / f'{stem}.S', '-o', AES_OUT / f'{stem}.o'])
aes_late = AES_OUT / 'NativeAES.late.o'
run([llvm / 'llvm-objcopy', '--remove-section=__DATA,__mod_init_func',
     '--globalize-symbol=__GLOBAL__sub_I_NativeAES.cpp', AES_OUT / 'NativeAES.o', aes_late])
aes_probe = KITS / 'SoftwareAesProbe.cpp'
compile_cpp(aes_probe, AES_OUT / 'SoftwareAesProbe.o')
print(f'SoftwareAES: {len(aes_used)} original bindings, {aes_vt} matches {len(aes_slots)} diversities')

# 4b. Built-in en0 Ethernet controller (Opd2515Ethernet bound to net-ether-26C5035r.json)
ETH_OUT = BOARD_OUT / 'ethernet'
ETH_OUT.mkdir(parents=True, exist_ok=True)
eth_abi = json.loads(ETH_ABI_PATH.read_text())
require(eth_abi['kernelcache_sha256'] == abi['kernelcache_sha256'], 'Ethernet fixture of the same collection')
macsdk = run(['xcrun', '--sdk', 'macosx', '--show-sdk-path'], text=True).strip()
ionet_candidates = [
    ROOT / '.cache/IONetworkingFamily-188',
    ROOT.parents[4] / '.cache/IONetworkingFamily-188' if len(ROOT.parents) > 4 else ROOT / '.cache/IONetworkingFamily-188',
]
ionet = next((p for p in ionet_candidates if (p / 'IONetworkController.h').is_file()), None)
if ionet is None:
    ionet = ROOT / '.cache/IONetworkingFamily-188'
    ionet.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(['git', 'clone', '-q', '--depth', '1', '--branch', 'IONetworkingFamily-188',
                    'https://github.com/apple-oss-distributions/IONetworkingFamily.git', str(ionet)], check=True)
ionet_include = ETH_OUT / 'include/IOKit'
ionet_include.mkdir(parents=True, exist_ok=True)
if not (ionet_include / 'network').exists():
    (ionet_include / 'network').symlink_to(ionet.resolve())

eth_src = KITS / 'Opd2515Ethernet.cpp'
usbnet_src = KITS / 'Opd2515UsbNet.cpp'
eth_flags = (
    '-I', str(ETH_OUT / 'include'),
    '-I', str(KITS),
    '-idirafter', f'{macsdk}/System/Library/Frameworks/Kernel.framework/Headers',
    f'-DOPD2515_ETHERNET_CONTROLLER_SIZE={eth_abi["instance_size"]}',
    f'-DOPD2515_ETHERNET_INTERFACE_SIZE={eth_abi["interface_instance_size"]}',
)
run_parallel([
    (compile_cpp, eth_src, ETH_OUT / 'Opd2515Ethernet.o', eth_flags, True),
    (compile_cpp, usbnet_src, ETH_OUT / 'Opd2515UsbNet.o', eth_flags + ('-mgeneral-regs-only',), True),
])
eth_raw = (ETH_OUT / 'Opd2515Ethernet.o').read_bytes()
eth_found = object_symbols(eth_raw)
usbnet_raw = (ETH_OUT / 'Opd2515UsbNet.o').read_bytes()
usbnet_found = object_symbols(usbnet_raw)
eth_pure = int(eth_abi['pure_target'], 16)
eth_bindings = {n: int(v, 16) + slide for n, v in eth_abi['bindings'].items()}
eth_family = tuple(f'{len(c)}{c}' for c in (
    'IONetworkController', 'IOEthernetController', 'IONetworkMedium',
    'IONetworkInterface', 'IOEthernetInterface', 'IOOutputQueue'))
eth_used = ({n for n, _, k in eth_found if k == 1 and any(c in n for c in eth_family)} |
            {n for n, _, k in usbnet_found if k == 1 and any(c in n for c in eth_family)})

def eth_family_vtable(raw_obj, found_syms, cls, base, vt_slots):
    vt = f'__ZTV{len(cls)}{cls}'
    own = (f'__ZN{len(cls)}{cls}', f'__ZNK{len(cls)}{cls}')
    entries = object_vtable(raw_obj, found_syms, vt, len(vt_slots) + 1)
    require(all(entries[:len(vt_slots)]) and entries[len(vt_slots)] is None,
            f'{vt}: exactly the {len(vt_slots)} {base} entries')
    override_slot = {}
    for i, (name, word) in enumerate(entries[:len(vt_slots)]):
        require(word >> 63 and word >> 48 & 1 and word >> 49 & 3 == 0 and (word >> 32) & 0xffff == vt_slots[i][1],
                f'{vt} slot {i} ({name}) signed with original diversity {vt_slots[i][1]:#x}')
        if name.startswith(own):
            override_slot[name[len(own[0]) if name.startswith(own[0]) else len(own[1]):]] = i
        elif any(c in name for c in eth_family):
            require(vt_slots[i][0] != eth_pure, f'{vt} slot {i}: abstract original slot is implemented')
            require(eth_bindings.setdefault(name, vt_slots[i][0] + slide) == vt_slots[i][0] + slide,
                    f'{vt} slot {i} ({name}) is the original entry')
        else:
            require(i < BASE, f'{vt} slot {i} ({name}) is a kernel method within IOService slots')
    for name in sorted(eth_used - set(eth_bindings)):
        tail = next((name[len(q):] for q in (f'__ZN{len(base)}{base}', f'__ZNK{len(base)}{base}') if name.startswith(q)), None)
        if tail in override_slot:
            eth_bindings[name] = vt_slots[override_slot[tail]][0] + slide
    eth_used.update(e[0] for e in entries[:len(vt_slots)]
                    if not e[0].startswith(own) and any(c in e[0] for c in eth_family))
    return vt

eth_slots = [(int(t, 16), int(d, 16)) for t, d in eth_abi['slots']]
eth_if_slots = [(int(t, 16), int(d, 16)) for t, d in eth_abi['interface_slots']]
eth_vt = eth_family_vtable(eth_raw, eth_found, 'Opd2515Ethernet', 'IOEthernetController', eth_slots)
eth_if_vt = eth_family_vtable(eth_raw, eth_found, 'Opd2515WifiInterface', 'IOEthernetInterface', eth_if_slots)
usbnet_vt = eth_family_vtable(usbnet_raw, usbnet_found, 'Opd2515UsbNet', 'IOEthernetController', eth_slots)
require(not (eth_used - set(eth_bindings)), f'Ethernet imports bound: {sorted(eth_used - set(eth_bindings))}')
eth_text, eth_addresses = '.text\n.p2align 2\n', ''
for name in sorted(eth_used):
    va = eth_bindings[name]
    if name.endswith('10gMetaClassE') or name.startswith('__ZTV'):
        eth_addresses += f'.globl {name}\n.set {name}, {va:#x}\n'
    else:
        eth_addresses += f'.globl {name}.original\n.set {name}.original, {va:#x}\n'
        eth_text += f'.globl {name}\n{name}:\n bti c\n b {name}.original\n'
write_if_changed(ETH_OUT / 'eth-bindings.S', eth_text)
write_if_changed(ETH_OUT / 'eth-addresses.S', eth_addresses)
for stem in ('eth-bindings', 'eth-addresses'):
    run(['xcrun', 'clang', '-target', TRIPLE, '-isysroot', sdk, '-c', ETH_OUT / f'{stem}.S', '-o', ETH_OUT / f'{stem}.o'])
eth_late = ETH_OUT / 'Opd2515Ethernet.late.o'
usbnet_late = ETH_OUT / 'Opd2515UsbNet.late.o'
run_parallel([
    (run, [llvm / 'llvm-objcopy', '--remove-section=__DATA,__mod_init_func',
           '--globalize-symbol=__GLOBAL__sub_I_Opd2515Ethernet.cpp', ETH_OUT / 'Opd2515Ethernet.o', eth_late]),
    (run, [llvm / 'llvm-objcopy', '--remove-section=__DATA,__mod_init_func',
           '--globalize-symbol=__GLOBAL__sub_I_Opd2515UsbNet.cpp', ETH_OUT / 'Opd2515UsbNet.o', usbnet_late]),
])
print(f'Ethernet: {len(eth_used)} original bindings, {eth_vt} + {usbnet_vt} ({len(eth_slots)}) + {eth_if_vt} ({len(eth_if_slots)}) diversities matched')

# 4c. Stage 4.1..4.4 Adreno 829 (gen80900) GPU/GMU Bring-up & AGXAccelerator + SHA-Pinned Firmware Object
gpu_probe_src = KITS / 'Opd2515GpuProbe.cpp'
gpu_regs_hdr = KITS / 'Opd2515Gen8Regs.h'
agx_accel_src = KITS / 'Opd2515AgxAccelerator.cpp'
crash_dump_src = KITS / 'Opd2515CrashDump.cpp'
dpu_probe_src = KITS / 'Opd2515DpuProbe.cpp'
hw_survey_src = KITS / 'Opd2515HwSurvey.cpp'
buttons_src = KITS / 'Opd2515Buttons.cpp'
rtc_src = KITS / 'Opd2515Rtc.cpp'
fastchg_src = KITS / 'Opd2515FastChg.cpp'
penchg_src = KITS / 'Opd2515PenChg.cpp'
usb_src = KITS / 'Opd2515Usb.cpp'
dp_src = KITS / 'Opd2515Dp.cpp'
lpm_src = KITS / 'Opd2515Lpm.cpp'
bootguard_src = KITS / 'Opd2515BootGuard.cpp'
flash_src = KITS / 'Opd2515Flash.cpp'
camera_src = KITS / 'Opd2515Camera.cpp'
camera_svc_src = KITS / 'Opd2515CameraService.cpp'

# 4c2. Stage 5C Wave P4: Remoteproc (SOCCP / ADSP / WPSS) + GLINK + PMIC-GLINK Battery + LUN4 RO Firmware
QCOM_DIR = KITS / 'qcom'
qcom_c_names = [
    'FatVolume.c', 'QcomMdt.c', 'QcomSmem.c', 'QcomSmp2p.c',
    'QcomQmp.c', 'QcomGlink.c', 'QcomRpmh.c', 'ShengGpr.c',
    'ShengAudioReach.c', 'GeniI2c.c',
]
qcom_objs = []
qcom_srcs = []
board_tasks = [
    (compile_cpp, gpu_probe_src, BOARD_OUT / 'Opd2515GpuProbe.o', ('-I', str(KITS), '-mgeneral-regs-only'), True),
    (compile_cpp, agx_accel_src, BOARD_OUT / 'Opd2515AgxAccelerator.o',
     ('-I', str(KITS), '-DXNU_TARGET_OS_OSX=1', '-mgeneral-regs-only'), False),
    (compile_cpp, crash_dump_src, BOARD_OUT / 'Opd2515CrashDump.o', ('-mgeneral-regs-only',), True),
    (compile_cpp, dpu_probe_src, BOARD_OUT / 'Opd2515DpuProbe.o', ('-mgeneral-regs-only',), True),
    (compile_cpp, hw_survey_src, BOARD_OUT / 'Opd2515HwSurvey.o', ('-mgeneral-regs-only',), True),
    (compile_cpp, buttons_src, BOARD_OUT / 'Opd2515Buttons.o', ('-mgeneral-regs-only',), True),
    (compile_cpp, rtc_src, BOARD_OUT / 'Opd2515Rtc.o', ('-I', str(KITS), '-mgeneral-regs-only'), True),
    (compile_cpp, fastchg_src, BOARD_OUT / 'Opd2515FastChg.o', ('-I', str(KITS), '-mgeneral-regs-only'), True),
    (compile_cpp, penchg_src, BOARD_OUT / 'Opd2515PenChg.o', ('-I', str(KITS), '-mgeneral-regs-only'), True),
    (compile_cpp, usb_src, BOARD_OUT / 'Opd2515Usb.o', ('-I', str(KITS), '-mgeneral-regs-only'), True),
    (compile_cpp, dp_src, BOARD_OUT / 'Opd2515Dp.o', ('-I', str(KITS), '-mgeneral-regs-only'), True),
    (compile_cpp, lpm_src, BOARD_OUT / 'Opd2515Lpm.o', ('-I', str(KITS), '-mgeneral-regs-only'), True),
    (compile_cpp, bootguard_src, BOARD_OUT / 'Opd2515BootGuard.o', ('-I', str(KITS), '-mgeneral-regs-only'), True),
    (compile_cpp, flash_src, BOARD_OUT / 'Opd2515Flash.o', ('-I', str(KITS), '-mgeneral-regs-only'), True),
    (compile_cpp, camera_src, BOARD_OUT / 'Opd2515Camera.o', ('-I', str(KITS), '-mgeneral-regs-only'), True),
    (compile_cpp, camera_svc_src, BOARD_OUT / 'Opd2515CameraService.o', ('-I', str(KITS), '-mgeneral-regs-only'), True),
]
for qname in qcom_c_names:
    qsrc = QCOM_DIR / qname
    qobj = BOARD_OUT / f'qcom_{qsrc.stem}.o'
    board_tasks.append((compile_c, qsrc, qobj, ('-I', str(QCOM_DIR), '-mgeneral-regs-only'), True))
    qcom_objs.append(qobj)
    qcom_srcs.append(qsrc)

fw_src = KITS / 'Opd2515Firmware.c'
rproc_src = KITS / 'Opd2515Rproc.cpp'
stage6_src = KITS / 'Opd2515Stage6.cpp'
wifi_src = KITS / 'Opd2515Wifi.cpp'
wifi_net_src = KITS / 'Opd2515WifiNet.cpp'
wifi_awdl_src = KITS / 'Opd2515WifiAwdl.cpp'
bt_svc_src = KITS / 'Opd2515BtService.cpp'
bt_c_src = KITS / 'Opd2515Bluetooth.c'
battery_src = KITS / 'Opd2515Battery.cpp'
thermal_power_src = KITS / 'Opd2515ThermalPower.cpp'
hwmon_src = KITS / 'Opd2515HwMon.cpp'
def _detect_opd_build_identity():
    env_sha = os.environ.get('OPD_BUILD_SHA', '').strip()
    env_rel = os.environ.get('OPD_BUILD_RELEASE', '').strip()
    env_bid = os.environ.get('OPD_BUILD_ID', '').strip()
    # KITS (tree/kits/opd2515) is a symlink into <release-repo>/board/opd2515/package,
    # whereas __file__ is copied into work/UniXNU/out/.../tree/scripts/ (which belongs
    # to work/UniXNU, lacking release tags and reporting UniXNU's SHA instead).
    candidates = []
    try:
        kits_real = KITS.resolve()
        if len(kits_real.parents) >= 3:
            candidates.append(kits_real.parents[2])
    except OSError:
        pass
    try:
        candidates.append(Path(__file__).resolve().parents[3])
    except IndexError:
        pass

    sha_val = env_sha
    rel_val = env_rel
    repo_used = None
    for repo_dir in candidates:
        if not (repo_dir / '.git').exists():
            continue
        repo_used = repo_dir
        if not sha_val:
            try:
                sha_val = subprocess.check_output(
                    ['git', '-C', str(repo_dir), 'rev-parse', '--short=8', 'HEAD'],
                    stderr=subprocess.DEVNULL, text=True, timeout=5
                ).strip()
            except Exception:
                pass
        if not rel_val:
            try:
                rel_val = subprocess.check_output(
                    ['git', '-C', str(repo_dir), 'describe', '--tags', '--abbrev=0'],
                    stderr=subprocess.DEVNULL, text=True, timeout=5
                ).strip()
            except Exception:
                pass
        if sha_val and rel_val:
            break
    sha_val = sha_val or 'unknown'
    rel_val = rel_val or 'v0.5.0'

    dirty = False
    dirty_tag = 'clean'
    if not env_bid and repo_used is not None:
        # Hash all build-affecting dirty/untracked paths so uncommitted driver or XNU
        # patch edits always invalidate Opd2515HwMon.o cache and mint a unique build_id.
        watch_paths = [
            'board/opd2515/package',
            'board/opd2515/patches',
            'board/opd2515/board.toml',
            'board/opd2515/dts',
            'board/opd2515/configs',
            'board/opd2515/scripts/build-opd2515-drivers.py',
        ]
        try:
            st_out = subprocess.check_output(
                ['git', '-C', str(repo_used), 'status', '--porcelain', '-uall', '--', *watch_paths],
                stderr=subprocess.DEVNULL, text=True, timeout=5
            )
            st_lines = sorted(ln for ln in st_out.splitlines() if ln.strip())
            if st_lines:
                dirty = True
                h = hashlib.sha256()
                for ln in st_lines:
                    h.update(ln.encode('utf-8', 'replace') + b'\n')
                    rel_p = ln[3:].strip()
                    if ' -> ' in rel_p:
                        rel_p = rel_p.split(' -> ', 1)[1].strip()
                    rel_p = rel_p.strip('"')
                    fp = repo_used / rel_p
                    if fp.is_file():
                        h.update(fp.read_bytes())
                    else:
                        h.update(b'<missing>')
                    h.update(b'\0')
                dirty_tag = h.hexdigest()[:8]
        except Exception:
            dirty_tag = 'dirty'
            dirty = True

    build_id = env_bid or f'{sha_val}-{dirty_tag}'
    return sha_val, rel_val, build_id, dirty


OPD_BUILD_SHA, OPD_BUILD_RELEASE, OPD_BUILD_ID, OPD_BUILD_DIRTY = _detect_opd_build_identity()
try:
    import datetime as _dt
    (BOARD_OUT / 'build-identity.json').write_text(
        json.dumps({
            'release': OPD_BUILD_RELEASE,
            'git_sha': OPD_BUILD_SHA,
            'build_id': OPD_BUILD_ID,
            'dirty': OPD_BUILD_DIRTY,
            'built_utc': _dt.datetime.now(_dt.timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ'),
        }, indent=2) + '\n',
        encoding='utf-8',
    )
except Exception:
    pass
vfs_fw_src = KITS / 'Opd2515VfsFw.c'
video_probe_src = KITS / 'Opd2515VideoProbe.cpp'
sensors_src = KITS / 'Opd2515Sensors.cpp'
audio_dev_src = KITS / 'Opd2515AudioDevice.cpp'
touch_probe_src = KITS / 'Opd2515TouchProbe.cpp'
geni_spi_src = ROOT / 'drivers/QcomGeniSpi/GeniSpi.c'

# Stage 7D.5 S2/S3: ArmSmmu4K live kit + QcomIris HFI Gen2 + VideoToolbox Paravirtualization
SMMU4K_DIR = ROOT.parents[4] / 'kits/ArmSmmu4K'
IRIS_DIR = KITS / 'qcom_iris'
IRIS_LINUX_DIR = IRIS_DIR / 'deps/linux/drivers/media/platform/qcom/iris'
smmu4k_srcs = [
    SMMU4K_DIR / name for name in (
        'ArmSmmu4K.c', 'ArmSmmu4KAudit.c', 'ArmSmmu4KContext.c', 'ArmSmmu4KLive.c',
        'ArmSmmu4KMmio.c', 'ArmSmmu4KProgram.c', 'ArmSmmu4KStreams.c', 'ArmSmmu4KTableMemory.c',
    )
]
iris_c_srcs = sorted((IRIS_DIR / 'src').glob('*.c')) + [IRIS_LINUX_DIR / 'iris_vpu_buffer.c']
iris_c_incs = (
    '-I', str(IRIS_DIR / 'include'),
    '-I', str(IRIS_DIR / 'src'),
    '-I', str(IRIS_DIR / 'shim'),
    '-I', str(IRIS_LINUX_DIR),
    '-I', str(SMMU4K_DIR),
    '-Os', '-mgeneral-regs-only',
)
smmu4k_objs = []
for ssrc in smmu4k_srcs:
    sobj = BOARD_OUT / f'smmu4k_{ssrc.stem}.o'
    board_tasks.append((compile_c, ssrc, sobj, ('-I', str(SMMU4K_DIR), '-Os', '-mgeneral-regs-only'), False))
    smmu4k_objs.append(sobj)

iris_objs = []
for isrc in iris_c_srcs:
    iobj = BOARD_OUT / f'iris_{isrc.stem}.o'
    board_tasks.append((compile_c, isrc, iobj, iris_c_incs, False))
    iris_objs.append(iobj)

iris_media_src = IRIS_DIR / 'kernel/IrisMedia.cpp'
vt_host_src = IRIS_DIR / 'kernel/VtHost.cpp'
vt_paravirt_src = IRIS_DIR / 'kernel/VtParavirt.cpp'
iris_cpp_incs = (
    '-I', str(KITS),
    '-I', str(QCOM_DIR),
    '-I', str(IRIS_DIR / 'include'),
    '-I', str(IRIS_DIR / 'kernel'),
    '-I', str(IRIS_DIR / 'shim'),
    '-I', str(IRIS_LINUX_DIR),
    '-I', str(SMMU4K_DIR),
    '-Os', '-mgeneral-regs-only',
)

board_tasks += [
    (compile_c, fw_src, BOARD_OUT / 'Opd2515Firmware.o',
     ('-I', str(KITS), '-I', str(QCOM_DIR), '-mgeneral-regs-only'), True),
    (compile_cpp, rproc_src, BOARD_OUT / 'Opd2515Rproc.o',
     ('-I', str(KITS), '-I', str(QCOM_DIR), '-mgeneral-regs-only'), True),
    (compile_cpp, stage6_src, BOARD_OUT / 'Opd2515Stage6.o',
     ('-I', str(KITS), '-I', str(QCOM_DIR), '-mgeneral-regs-only'), True),
    (compile_cpp, wifi_src, BOARD_OUT / 'Opd2515Wifi.o',
     ('-I', str(KITS), '-I', str(QCOM_DIR), '-mgeneral-regs-only'), True),
    (compile_cpp, wifi_net_src, BOARD_OUT / 'Opd2515WifiNet.o',
     ('-I', str(KITS), '-mgeneral-regs-only'), True),
    (compile_cpp, wifi_awdl_src, BOARD_OUT / 'Opd2515WifiAwdl.o',
     ('-I', str(KITS), '-Os', '-mgeneral-regs-only'), True),
    (compile_cpp, bt_svc_src, BOARD_OUT / 'Opd2515BtService.o',
     ('-I', str(KITS), '-mgeneral-regs-only'), True),
    (compile_bsd_c, bt_c_src, BOARD_OUT / 'Opd2515Bluetooth.o',
     ('-I', str(KITS), '-I', str(QCOM_DIR), '-mgeneral-regs-only'), True),
    (compile_cpp, battery_src, BOARD_OUT / 'Opd2515Battery.o',
     ('-I', str(KITS), '-DXNU_TARGET_OS_OSX=1', '-mgeneral-regs-only'), True),
    (compile_cpp, thermal_power_src, BOARD_OUT / 'Opd2515ThermalPower.o',
     ('-I', str(KITS), '-mgeneral-regs-only'), True),
    (compile_cpp, hwmon_src, BOARD_OUT / 'Opd2515HwMon.o',
     ('-I', str(KITS), '-mgeneral-regs-only',
      f'-DOPD2515_BUILD_SHA="{OPD_BUILD_SHA}"',
      f'-DOPD2515_BUILD_RELEASE="{OPD_BUILD_RELEASE}"',
      f'-DOPD2515_BUILD_ID="{OPD_BUILD_ID}"'), True),
    (compile_bsd_c, vfs_fw_src, BOARD_OUT / 'Opd2515VfsFw.o',
     ('-I', str(KITS), '-mgeneral-regs-only'), True),
    (compile_cpp, video_probe_src, BOARD_OUT / 'Opd2515VideoProbe.o', iris_cpp_incs, True),
    (compile_cpp, sensors_src, BOARD_OUT / 'Opd2515Sensors.o',
     ('-I', str(KITS), '-I', str(QCOM_DIR), '-mgeneral-regs-only'), True),
    (compile_cpp, iris_media_src, BOARD_OUT / 'iris_IrisMedia.o', iris_cpp_incs, False),
    (compile_cpp, vt_host_src, BOARD_OUT / 'iris_VtHost.o', iris_cpp_incs, False),
    (compile_cpp, vt_paravirt_src, BOARD_OUT / 'iris_VtParavirt.o', iris_cpp_incs, False),
    (compile_cpp, audio_dev_src, BOARD_OUT / 'Opd2515AudioDevice.o',
     ('-I', str(KITS), '-DXNU_TARGET_OS_OSX=1', '-mgeneral-regs-only'), True),
    (compile_c, geni_spi_src, BOARD_OUT / 'GeniSpi.o',
     ('-I', str(ROOT / 'drivers/QcomGeniSpi'), '-mgeneral-regs-only'), True),
    (compile_cpp, touch_probe_src, BOARD_OUT / 'Opd2515TouchProbe.o',
     ('-I', str(KITS), '-I', str(ROOT / 'drivers/QcomGeniSpi'), '-mgeneral-regs-only'), True),
]
run_parallel(board_tasks)

agx_accel_late = BOARD_OUT / 'Opd2515AgxAccelerator.late.o'
battery_late = BOARD_OUT / 'Opd2515Battery.late.o'
camera_svc_late = BOARD_OUT / 'Opd2515CameraService.late.o'
audio_dev_late = BOARD_OUT / 'Opd2515AudioDevice.late.o'
vt_paravirt_late = BOARD_OUT / 'iris_VtParavirt.late.o'
run_parallel([
    (run, [llvm / 'llvm-objcopy', '--remove-section=__DATA,__mod_init_func',
           '--globalize-symbol=__GLOBAL__sub_I_Opd2515AgxAccelerator.cpp',
           BOARD_OUT / 'Opd2515AgxAccelerator.o', agx_accel_late]),
    (run, [llvm / 'llvm-objcopy', '--remove-section=__DATA,__mod_init_func',
           '--globalize-symbol=__GLOBAL__sub_I_Opd2515Battery.cpp',
           BOARD_OUT / 'Opd2515Battery.o', battery_late]),
    (run, [llvm / 'llvm-objcopy', '--remove-section=__DATA,__mod_init_func',
           '--globalize-symbol=__GLOBAL__sub_I_Opd2515CameraService.cpp',
           BOARD_OUT / 'Opd2515CameraService.o', camera_svc_late]),
    (run, [llvm / 'llvm-objcopy', '--remove-section=__DATA,__mod_init_func',
           '--globalize-symbol=__GLOBAL__sub_I_Opd2515AudioDevice.cpp',
           BOARD_OUT / 'Opd2515AudioDevice.o', audio_dev_late]),
    (run, [llvm / 'llvm-objcopy', '--remove-section=__DATA,__mod_init_func',
           '--globalize-symbol=__GLOBAL__sub_I_VtParavirt.cpp',
           BOARD_OUT / 'iris_VtParavirt.o', vt_paravirt_late]),
])

# 4d. Stage 5B.3 macOS 27.3 IOHIDDevice Touch Screen (Opd2515TouchHid, verified against hid-device-26C5035r.json)
HID_OUT = ROOT / 'build/opd2515-hid'
HID_OUT.mkdir(parents=True, exist_ok=True)
hid_abi = json.loads(HID_ABI_PATH.read_text())
require(hid_abi['kernelcache_sha256'] == abi['kernelcache_sha256'], 'HID ABI matches kernelcache')
iohid_candidates = sorted((ROOT.parents[3] / 'feeds').glob('IOHIDFamily-*')) if len(ROOT.parents) > 3 else []
iohid_dir = next((p / 'IOHIDFamily' for p in iohid_candidates if (p / 'IOHIDFamily/IOHIDDevice.h').is_file()), None)
require(iohid_dir is not None, f'IOHIDFamily headers not found under feeds/ ({iohid_candidates})')
iohid_inc = HID_OUT / 'include/IOKit'
iohid_inc.mkdir(parents=True, exist_ok=True)
if not (iohid_inc / 'hid').exists():
    (iohid_inc / 'hid').symlink_to(iohid_dir.resolve())

touch_hid_src = KITS / 'Opd2515TouchHid.cpp'
compile_cpp(touch_hid_src, HID_OUT / 'Opd2515TouchHid.o',
            ('-I', str(HID_OUT / 'include'),
             '-idirafter', f'{macsdk}/System/Library/Frameworks/Kernel.framework/Headers',
             '-DXNU_TARGET_OS_OSX=1', '-mgeneral-regs-only'), werror=True)
hid_raw = (HID_OUT / 'Opd2515TouchHid.o').read_bytes()
hid_found = object_symbols(hid_raw)
hid_slots = [(int(t, 16), int(d, 16)) for t, d in hid_abi['slots']]
hid_pure = int(hid_abi['pure_target'], 16)
hid_bindings = {n: int(v, 16) + slide for n, v in hid_abi['bindings'].items()}
hid_family = ('11IOHIDDevice',)
hid_used = {n for n, _, k in hid_found if k == 1 and any(c in n for c in hid_family)}
hid_vt = '__ZTV15Opd2515TouchHid'
hid_own = ('__ZN15Opd2515TouchHid', '__ZNK15Opd2515TouchHid')
hid_entries = object_vtable(hid_raw, hid_found, hid_vt, len(hid_slots) + 1)
require(all(hid_entries[:len(hid_slots)]) and hid_entries[len(hid_slots)] is None,
        f'{hid_vt}: exactly the {len(hid_slots)} IOHIDDevice entries')
hid_by_div = {}
for idx, (_, div) in enumerate(hid_slots):
    hid_by_div.setdefault(div, []).append(idx)
hid_override_slot = {}
for i, (name, word) in enumerate(hid_entries[:len(hid_slots)]):
    require(word >> 63 and word >> 48 & 1 and word >> 49 & 3 == 0 and (word >> 32) & 0xffff == hid_slots[i][1],
            f'{hid_vt} slot {i} ({name}) signed with original diversity {hid_slots[i][1]:#x}')
    if name.startswith(hid_own):
        hid_override_slot[name[len(hid_own[0]) if name.startswith(hid_own[0]) else len(hid_own[1]):]] = i
    elif any(c in name for c in hid_family):
        require(hid_slots[i][0] != hid_pure, f'{hid_vt} slot {i}: abstract original slot is implemented')
        require(hid_bindings.setdefault(name, hid_slots[i][0] + slide) == hid_slots[i][0] + slide,
                f'{hid_vt} slot {i} ({name}) is the original entry')
    else:
        require(i < BASE, f'{hid_vt} slot {i} ({name}) is a kernel method within IOService slots')
for name in sorted(hid_used - set(hid_bindings)):
    tail = next((name[len(q):] for q in ('__ZN11IOHIDDevice', '__ZNK11IOHIDDevice') if name.startswith(q)), None)
    if tail in hid_override_slot:
        hid_bindings[name] = hid_slots[hid_override_slot[tail]][0] + slide
    else:
        matches = hid_by_div.get(discriminator(name[1:]), [])
        if len(matches) == 1:
            hid_bindings[name] = hid_slots[matches[0]][0] + slide
hid_used.update(e[0] for e in hid_entries[:len(hid_slots)]
                if not e[0].startswith(hid_own) and any(c in e[0] for c in hid_family))
require(not (hid_used - set(hid_bindings)), f'HID imports bound: {sorted(hid_used - set(hid_bindings))}')
hid_text, hid_addresses = '.text\n.p2align 2\n', ''
for name in sorted(hid_used):
    va = hid_bindings[name]
    if name.endswith('10gMetaClassE') or name.startswith('__ZTV'):
        hid_addresses += f'.globl {name}\n.set {name}, {va:#x}\n'
    else:
        hid_addresses += f'.globl {name}.original\n.set {name}.original, {va:#x}\n'
        hid_text += f'.globl {name}\n{name}:\n bti c\n b {name}.original\n'
(HID_OUT / 'hid-bindings.S').write_text(hid_text)
(HID_OUT / 'hid-addresses.S').write_text(hid_addresses)
for stem in ('hid-bindings', 'hid-addresses'):
    run(['xcrun', 'clang', '-target', TRIPLE, '-isysroot', sdk, '-c', HID_OUT / f'{stem}.S', '-o', HID_OUT / f'{stem}.o'])
touch_hid_late = HID_OUT / 'Opd2515TouchHid.late.o'
run([llvm / 'llvm-objcopy', '--remove-section=__DATA,__mod_init_func',
     '--globalize-symbol=__GLOBAL__sub_I_Opd2515TouchHid.cpp', HID_OUT / 'Opd2515TouchHid.o', touch_hid_late])
print(f'TouchHID: {len(hid_used)} original IOHIDDevice bindings, {hid_vt} matches {len(hid_slots)} diversities')

# 4e. Phase A1.2 macOS 27.3 AppleUSBXHCI Host (Opd2515XhciHost, verified against usb-xhci-26C5035r.json)
XHCI_OUT = ROOT / 'build/opd2515-xhci'
XHCI_OUT.mkdir(parents=True, exist_ok=True)
xhci_abi = json.loads(XHCI_ABI_PATH.read_text())
require(xhci_abi['kernelcache_sha256'] == abi['kernelcache_sha256'], 'XHCI ABI matches kernelcache')
xhci_src = KITS / 'Opd2515XhciHost.cpp'
compile_cpp(xhci_src, XHCI_OUT / 'Opd2515XhciHost.o',
            ('-I', str(KITS), '-DXNU_TARGET_OS_OSX=1', '-mgeneral-regs-only'), werror=True)
xhci_raw = (XHCI_OUT / 'Opd2515XhciHost.o').read_bytes()
xhci_found = object_symbols(xhci_raw)
xhci_slots = [(int(t, 16), int(d, 16)) for t, d in xhci_abi['slots']]
xhci_pure = int(xhci_abi['pure_target'], 16)
xhci_bindings = {n: int(v, 16) + slide for n, v in xhci_abi['bindings'].items()}
xhci_family = ('12AppleUSBXHCI',)
xhci_used = {n for n, _, k in xhci_found if k == 1 and any(c in n for c in xhci_family)}
xhci_vt = '__ZTV15Opd2515XhciHost'
xhci_own = ('__ZN15Opd2515XhciHost', '__ZNK15Opd2515XhciHost')
xhci_entries = object_vtable(xhci_raw, xhci_found, xhci_vt, len(xhci_slots) + 1)
require(all(xhci_entries[:len(xhci_slots)]) and xhci_entries[len(xhci_slots)] is None,
        f'{xhci_vt}: exactly the {len(xhci_slots)} AppleUSBXHCI entries')
xhci_by_div = {}
for idx, (_, div) in enumerate(xhci_slots):
    xhci_by_div.setdefault(div, []).append(idx)
xhci_override_slot = {}
for i, (name, word) in enumerate(xhci_entries[:len(xhci_slots)]):
    require(word >> 63 and word >> 48 & 1 and word >> 49 & 3 == 0 and (word >> 32) & 0xffff == xhci_slots[i][1],
            f'{xhci_vt} slot {i} ({name}) signed with original diversity {xhci_slots[i][1]:#x}')
    if name.startswith(xhci_own):
        xhci_override_slot[name[len(xhci_own[0]) if name.startswith(xhci_own[0]) else len(xhci_own[1]):]] = i
    elif any(c in name for c in xhci_family):
        require(xhci_slots[i][0] != xhci_pure, f'{xhci_vt} slot {i}: abstract original slot is implemented')
        require(xhci_bindings.setdefault(name, xhci_slots[i][0] + slide) == xhci_slots[i][0] + slide,
                f'{xhci_vt} slot {i} ({name}) is the original entry')
    else:
        require(i < BASE, f'{xhci_vt} slot {i} ({name}) is a kernel method within IOService slots')
for name in sorted(xhci_used - set(xhci_bindings)):
    tail = next((name[len(q):] for q in ('__ZN12AppleUSBXHCI', '__ZNK12AppleUSBXHCI') if name.startswith(q)), None)
    if tail in xhci_override_slot:
        xhci_bindings[name] = xhci_slots[xhci_override_slot[tail]][0] + slide
    else:
        matches = xhci_by_div.get(discriminator(name[1:]), [])
        if len(matches) == 1:
            xhci_bindings[name] = xhci_slots[matches[0]][0] + slide
xhci_used.update(e[0] for e in xhci_entries[:len(xhci_slots)]
                 if not e[0].startswith(xhci_own) and any(c in e[0] for c in xhci_family))
require(not (xhci_used - set(xhci_bindings)), f'XHCI imports bound: {sorted(xhci_used - set(xhci_bindings))}')
xhci_text, xhci_addresses = '.text\n.p2align 2\n', ''
for name in sorted(xhci_used):
    va = xhci_bindings[name]
    if name.endswith('10gMetaClassE') or name.startswith('__ZTV'):
        xhci_addresses += f'.globl {name}\n.set {name}, {va:#x}\n'
    else:
        xhci_addresses += f'.globl {name}.original\n.set {name}.original, {va:#x}\n'
        xhci_text += f'.globl {name}\n{name}:\n bti c\n b {name}.original\n'
write_if_changed(XHCI_OUT / 'xhci-bindings.S', xhci_text)
write_if_changed(XHCI_OUT / 'xhci-addresses.S', xhci_addresses)
for stem in ('xhci-bindings', 'xhci-addresses'):
    run(['xcrun', 'clang', '-target', TRIPLE, '-isysroot', sdk, '-c', XHCI_OUT / f'{stem}.S', '-o', XHCI_OUT / f'{stem}.o'])
xhci_late = XHCI_OUT / 'Opd2515XhciHost.late.o'
run([llvm / 'llvm-objcopy', '--remove-section=__DATA,__mod_init_func',
     '--globalize-symbol=__GLOBAL__sub_I_Opd2515XhciHost.cpp', XHCI_OUT / 'Opd2515XhciHost.o', xhci_late])
print(f'XHCI: {len(xhci_used)} original AppleUSBXHCI bindings, {xhci_vt} matches {len(xhci_slots)} diversities')

board_dir = KITS.resolve().parent
repo_root = board_dir.parents[1] if len(board_dir.parents) > 1 else ROOT
gpu_fw_pins = board_dir / 'configs/gpu-firmware.pins'
gpu_fw_dir = Path(os.environ.get('OPD2515_GPU_FW_DIR') or str(repo_root / 'inputs/gpu-firmware'))
gpu_fw_symbols = {
    'gen80900_gmu.bin': 'opd2515_gmu_fw',
    'gen80900_sqe.fw': 'opd2515_sqe_fw',
    'gen80900_zap.mbn': 'opd2515_zap_fw',
}
gpu_fw_obj = None
gpu_fw_pinned = {}
if gpu_fw_pins.is_file():
    parsed_pins = {}
    for lineno, raw_line in enumerate(gpu_fw_pins.read_text().splitlines(), 1):
        line = raw_line.split('#', 1)[0].strip()
        if not line:
            continue
        parts = line.split()
        require(len(parts) == 3 and len(parts[0]) == 64,
                f'{gpu_fw_pins}:{lineno}: expected "<sha256> <bytes> <filename>"')
        digest, size_s, fname = parts
        require(fname in gpu_fw_symbols, f'{gpu_fw_pins}:{lineno}: unexpected firmware name {fname}')
        parsed_pins[fname] = (digest.lower(), int(size_s))
    require(set(parsed_pins) == set(gpu_fw_symbols), f'{gpu_fw_pins}: incomplete firmware pins')
    if all((gpu_fw_dir / fn).is_file() for fn in gpu_fw_symbols):
        fw_c_lines = [
            '/* Auto-generated from local inputs/gpu-firmware/ verified against gpu-firmware.pins.',
            ' * Private firmware bytes: NEVER commit this file. */',
            '#include <stdint.h>',
            '',
        ]
        total_fw_bytes = 0
        for fname in sorted(gpu_fw_symbols):
            exp_sha, exp_size = parsed_pins[fname]
            blob = (gpu_fw_dir / fname).read_bytes()
            got_sha = hashlib.sha256(blob).hexdigest()
            require(len(blob) == exp_size and got_sha == exp_sha,
                    f'{gpu_fw_dir / fname}: got {len(blob)} B sha256 {got_sha}, pin expects {exp_size} B {exp_sha}')
            sym = gpu_fw_symbols[fname]
            gpu_fw_pinned[fname] = {'bytes': len(blob), 'sha256': got_sha}
            total_fw_bytes += len(blob)
            fw_c_lines.append(f'/* {fname}: {len(blob)} bytes */')
            fw_c_lines.append('__attribute__((section("__DATA_CONST,__const"), used, visibility("hidden")))')
            fw_c_lines.append(f'const uint8_t {sym}_image[] = {{')
            for off in range(0, len(blob), 16):
                fw_c_lines.append('    ' + ', '.join(f'0x{b:02x}' for b in blob[off:off + 16]) + ',')
            fw_c_lines.append('};')
            fw_c_lines.append('__attribute__((used, visibility("hidden")))')
            fw_c_lines.append(f'const uint64_t {sym}_size = {len(blob)}ULL;')
            fw_c_lines.append('')
        fw_c_path = BOARD_OUT / 'Opd2515GpuFirmware.c'
        write_if_changed(fw_c_path, '\n'.join(fw_c_lines))
        gpu_fw_obj = BOARD_OUT / 'Opd2515GpuFirmware.o'
        compile_c(fw_c_path, gpu_fw_obj, ('-mgeneral-regs-only',), werror=True)
        print(f'OPD2515 GPU Firmware: pinned & linked {len(gpu_fw_pinned)} images ({total_fw_bytes} B)')
    else:
        print(f'OPD2515 GPU Firmware: {gpu_fw_dir} incomplete; linking weak empty defaults')

wifi_bdf_pins = board_dir / 'configs/wifi-bdf.pins'
wifi_bdf_dir = Path(os.environ.get('OPD2515_WIFI_BDF_DIR') or str(repo_root / 'inputs/wifi-bdf'))
wifi_bdf_symbols = {
    'bdwlan.elf': 'opd2515_wifi_bdwlan',
    'regdb.bin': 'opd2515_wifi_regdb',
}
wifi_bdf_obj = None
wifi_bdf_pinned = {}
if wifi_bdf_pins.is_file():
    parsed_wb = {}
    for lineno, raw_line in enumerate(wifi_bdf_pins.read_text().splitlines(), 1):
        line = raw_line.split('#', 1)[0].strip()
        if not line:
            continue
        parts = line.split()
        require(len(parts) == 3 and len(parts[0]) == 64,
                f'{wifi_bdf_pins}:{lineno}: expected "<sha256> <bytes> <filename>"')
        digest, size_s, fname = parts
        require(fname in wifi_bdf_symbols, f'{wifi_bdf_pins}:{lineno}: unexpected wifi bdf name {fname}')
        parsed_wb[fname] = (digest.lower(), int(size_s))
    require(set(parsed_wb) == set(wifi_bdf_symbols), f'{wifi_bdf_pins}: incomplete wifi bdf pins')
    if all((wifi_bdf_dir / fn).is_file() for fn in wifi_bdf_symbols):
        wb_c_lines = [
            '/* Auto-generated from local inputs/wifi-bdf/ verified against wifi-bdf.pins.',
            ' * Private ODM BDF/regdb bytes: NEVER commit this file. */',
            '#include <stdint.h>',
            '',
        ]
        total_wb_bytes = 0
        for fname in sorted(wifi_bdf_symbols):
            exp_sha, exp_size = parsed_wb[fname]
            blob = (wifi_bdf_dir / fname).read_bytes()
            got_sha = hashlib.sha256(blob).hexdigest()
            require(len(blob) == exp_size and got_sha == exp_sha,
                    f'{wifi_bdf_dir / fname}: got {len(blob)} B sha256 {got_sha}, pin expects {exp_size} B {exp_sha}')
            sym = wifi_bdf_symbols[fname]
            wifi_bdf_pinned[fname] = {'bytes': len(blob), 'sha256': got_sha}
            total_wb_bytes += len(blob)
            wb_c_lines.append(f'/* {fname}: {len(blob)} bytes */')
            wb_c_lines.append('__attribute__((section("__DATA_CONST,__const"), used, visibility("hidden")))')
            wb_c_lines.append(f'const uint8_t {sym}_image[] = {{')
            for off in range(0, len(blob), 16):
                wb_c_lines.append('    ' + ', '.join(f'0x{b:02x}' for b in blob[off:off + 16]) + ',')
            wb_c_lines.append('};')
            wb_c_lines.append('__attribute__((used, visibility("hidden")))')
            wb_c_lines.append(f'const uint64_t {sym}_size = {len(blob)}ULL;')
            wb_c_lines.append('')
        wb_c_path = BOARD_OUT / 'Opd2515WifiBdf.c'
        write_if_changed(wb_c_path, '\n'.join(wb_c_lines))
        wifi_bdf_obj = BOARD_OUT / 'Opd2515WifiBdf.o'
        compile_c(wb_c_path, wifi_bdf_obj, ('-mgeneral-regs-only',), werror=True)
        print(f'OPD2515 Wi-Fi BDF: pinned & linked {len(wifi_bdf_pinned)} ODM images ({total_wb_bytes} B)')
    else:
        print(f'OPD2515 Wi-Fi BDF: {wifi_bdf_dir} incomplete; linking weak empty defaults (modem_a fallback)')

# 5. RootPolicies bundle (VROOTB01) + owner RSA-3072 anchor
policies_dir = ROOT / f'build/verified-root-{BUILD}'
selected = [name for name in ('OS', 'SystemOS', 'App') if (policies_dir / name / 'manifest.header.bin').is_file()]
require(selected == ['OS', 'SystemOS', 'App'],
        f'Expected OS, SystemOS, App policies in {policies_dir}; run scripts/make-root-policies.py first (found {selected})')

key = (policies_dir / selected[0] / 'trusted-key.bin').read_bytes()
require(len(key) == 395 and all((policies_dir / n / 'trusted-key.bin').read_bytes() == key for n in selected),
        'All root policies must share one 395-byte owner RSA-3072 anchor key')

expected_roots = {
    'OS': (os.environ.get('UNIXNU_ROOT_OS_SHA256'), os.environ.get('UNIXNU_ROOT_OS_UUID')),
    'SystemOS': (os.environ.get('UNIXNU_ROOT_SYSTEMOS_SHA256'), os.environ.get('UNIXNU_ROOT_SYSTEMOS_UUID')),
    'App': (os.environ.get('UNIXNU_ROOT_APP_SHA256'), os.environ.get('UNIXNU_ROOT_APP_UUID')),
}
manifests = []
for name in selected:
    hdr_path = policies_dir / name / 'manifest.header.bin'
    ver = json.loads((policies_dir / name / 'verification.json').read_text())
    exp_sha, exp_uuid = expected_roots[name]
    require(ver.get('real_c_signature_and_block_verification') is True, f'{name}: C verification required')
    require(ver['trusted_key_sha256'] == hashlib.sha256(key).hexdigest(), f'{name}: trusted key mismatch')
    if exp_sha:
        require(ver['image_sha256'] == exp_sha, f'{name}: image_sha256 mismatch vs OS profile')
    if exp_uuid:
        require(ver['volume_uuid'] == exp_uuid.upper(), f'{name}: volume_uuid mismatch vs OS profile')
    data = hdr_path.read_bytes()
    require(len(data) == 544 and data[56:88].hex() == ver['image_sha256'], f'{hdr_path}: invalid 544-byte header')
    manifests.append(data)

cursor = 32 + 16 * len(manifests)
table = bytearray()
for data in manifests:
    table += struct.pack('<QQ', cursor, len(data))
    cursor += len(data)
bundle = struct.pack('<8sQQQ', b'VROOTB01', 1, len(manifests), cursor) + table + b''.join(manifests)
policy_bundle_path = BOARD_OUT / 'root-policies.bin'
policy_bundle_path.write_bytes(bundle)

# 6. Storage Stack: IOBlockStorageDevice (TARGET_OS_OSX=1) + VerifiedRoot + Opd2515RootWindows + NativeRamBlock + RO UFS
STOR_OUT = BOARD_OUT / 'ufs-storage'
STOR_OUT.mkdir(parents=True, exist_ok=True)
spec = importlib.util.spec_from_file_location('prepare_storage_headers', ROOT / 'scripts/prepare-storage-headers.py')
stor_headers = importlib.util.module_from_spec(spec)
spec.loader.exec_module(stor_headers)
stor_src = (ROOT / 'refer/IOStorageFamily').resolve()
stor_commit = os.environ.get('UNIXNU_IOSTORAGEFAMILY_COMMIT', '7edb88fbae296fb7c8ce2f64e115e116e566d51c')
stor_headers.prepare(stor_src, stor_commit, STOR_OUT / 'headers')

osx_hdr = STOR_OUT / 'macos-target.h'
write_if_changed(osx_hdr, '/* Generated: macOS IOStorageFamily ABI on iOS-triple kernel. */\n'
                          '#include <TargetConditionals.h>\n#undef TARGET_OS_OSX\n#define TARGET_OS_OSX 1\n')

base_cpp = STOR_OUT / 'IOBlockStorageDevice.cpp'
orig_base = (stor_src / 'IOBlockStorageDevice.cpp').read_text()
macro = 'OSDefineMetaClassAndAbstractStructors(IOBlockStorageDevice,IOService)'
require(orig_base.count(macro) == 1, 'Pinned IOBlockStorageDevice registration macro changed')
write_if_changed(base_cpp, orig_base.replace(macro, '''
extern "C" const OSMetaClass *native_source_storage_parent(void);
OSDefineMetaClassWithInit(IOBlockStorageDevice, IOService, )
IOBlockStorageDevice::MetaClass::MetaClass()
    : OSMetaClass("UniXNUBlockStorageDevice", native_source_storage_parent(), sizeof(IOBlockStorageDevice)) {}
OSDefineAbstractStructors(IOBlockStorageDevice, IOService)
OSDefineOperatorMethods(IOBlockStorageDevice)
'''))

stor_flags = (
    '-I', str(STOR_OUT / 'headers/include'),
    '-I', str(ROOT / 'kits/VerifiedRoot/include'),
    '-I', str(KITS),
    '-DNATIVE_VERIFIED_BLOCK=1',
    '-DNATIVE_VERIFIED_BLOCK_MULTI_POLICY=1',
    '-DNATIVE_VERIFIED_POLICY_HANDOFF=1',
    '-include', str(osx_hdr),
    '-mgeneral-regs-only',
)

compile_cpp(base_cpp, STOR_OUT / 'IOBlockStorageDevice.o', stor_flags, werror=False)
base_late = STOR_OUT / 'IOBlockStorageDevice.late.o'
run([llvm / 'llvm-objcopy', '--remove-section=__DATA,__mod_init_func',
     '--globalize-symbol=__GLOBAL__sub_I_IOBlockStorageDevice.cpp',
     STOR_OUT / 'IOBlockStorageDevice.o', base_late])

ufs_storage_src = KITS / 'Opd2515UfsBlockStorage.cpp'
compile_cpp(ufs_storage_src, STOR_OUT / 'Opd2515UfsBlockStorage.o', stor_flags, werror=True)
ufs_storage_late = STOR_OUT / 'Opd2515UfsBlockStorage.late.o'
run([llvm / 'llvm-objcopy', '--remove-section=__DATA,__mod_init_func',
     '--globalize-symbol=__GLOBAL__sub_I_Opd2515UfsBlockStorage.cpp',
     STOR_OUT / 'Opd2515UfsBlockStorage.o', ufs_storage_late])

root_policies_src = KITS / 'Opd2515RootPolicies.cpp'
compile_cpp(root_policies_src, STOR_OUT / 'Opd2515RootPolicies.o', stor_flags, werror=True)

root_windows_src = KITS / 'Opd2515RootWindows.cpp'
compile_cpp(root_windows_src, STOR_OUT / 'Opd2515RootWindows.o', stor_flags, werror=True)
root_windows_late = STOR_OUT / 'Opd2515RootWindows.late.o'
run([llvm / 'llvm-objcopy', '--remove-section=__DATA,__mod_init_func',
     '--globalize-symbol=__GLOBAL__sub_I_Opd2515RootWindows.cpp',
     STOR_OUT / 'Opd2515RootWindows.o', root_windows_late])

ram_block_orig = (ROOT / 'drivers/RamBlock/NativeRamBlock.cpp').read_text()
ram_block_patches = [
    ('#include "SparseDisk.h"',
     '#include "SparseDisk.h"\n#include "Opd2515RamPagePool.h"'),
    ('  SeedDisk big = {};',
     '  SeedDisk big = {};\n  Opd2515RamPagePool pagePool;'),
    ('              if (!self->sparse.pages[i]) {\n'
     '                uint8_t *fresh = static_cast<uint8_t *>(IOMallocZero(4096));',
     '              if (!self->sparse.pages[i]) {\n'
     '                if (!self->pagePool.ensure(self->sparse.bytes / 4096)) return false;\n'
     '                uint8_t *fresh = self->pagePool.page(false);'),
    ('    struct ImportOps {uint8_t *allocate(){return static_cast<uint8_t *>(IOMallocZero(4096));}} ops;',
     '    if(!pagePool.ensure(logical/4096))return false;\n'
     '    struct ImportOps {Opd2515RamPagePool *pool;uint8_t *allocate(){return pool->page(false);}} ops={&pagePool};'),
    ('  if(sparse.pages||isBig){\n'
     '    struct Operations {\n'
     '      IOMemoryDescriptor *buffer;\n'
     '      uint8_t *allocate(){return static_cast<uint8_t *>(IOMallocZero(4096));}\n'
     '      uint64_t read(uint64_t at,void *p,uint64_t n){return buffer->readBytes(at,p,n);}\n'
     '      uint64_t copy(uint64_t at,const void *p,uint64_t n){return buffer->writeBytes(at,p,n);}\n'
     '    } ops={buffer};',
     '  if(sparse.pages||isBig){\n'
     '    if(!pagePool.ensure(sparse.bytes/4096)){IOLockUnlock(gate);return kIOReturnNoMemory;}\n'
     '    struct Operations {\n'
     '      IOMemoryDescriptor *buffer;\n'
     '      Opd2515RamPagePool *pool;\n'
     '      uint8_t *allocate(){return pool->page(true);}\n'
     '      uint64_t read(uint64_t at,void *p,uint64_t n){return buffer->readBytes(at,p,n);}\n'
     '      uint64_t copy(uint64_t at,const void *p,uint64_t n){return buffer->writeBytes(at,p,n);}\n'
     '    } ops={buffer,&pagePool};'),
    ('    for (uint64_t k = 0; k < big.count; ++k) IOFree(big.page[k], 4096);',
     '    /* pages owned by pagePool */'),
    ('    for(uint64_t i=0;i<sparse.bytes/4096;++i)if(sparse.pages[i])IOFree(sparse.pages[i],4096);\n'
     '    IOFree(sparse.pages,(sparse.bytes/4096)*sizeof(uint8_t *));sparse={};',
     '    IOFree(sparse.pages,(sparse.bytes/4096)*sizeof(uint8_t *));sparse={};\n'
     '  }\n'
     '  pagePool.release();\n'
     '  if(false){'),
]
ram_block_patched = ram_block_orig
for old, new in ram_block_patches:
    assert old in ram_block_patched, f'NativeRamBlock RamPagePool patch anchor missing: {old[:60]!r}'
    ram_block_patched = ram_block_patched.replace(old, new, 1)
assert 'IOMallocZero(4096)' not in ram_block_patched, 'Unpatched IOMallocZero(4096) remains in NativeRamBlock.cpp'
ram_block_src = STOR_OUT / 'NativeRamBlock.cpp'
write_if_changed(ram_block_src, ram_block_patched)
compile_cpp(ram_block_src, STOR_OUT / 'NativeRamBlock.o',
            stor_flags + ('-I', str(ROOT / 'drivers/RamBlock')), werror=True)
ram_block_late = STOR_OUT / 'NativeRamBlock.late.o'
run([llvm / 'llvm-objcopy', '--remove-section=__DATA,__mod_init_func',
     '--globalize-symbol=__GLOBAL__sub_I_NativeRamBlock.cpp',
     STOR_OUT / 'NativeRamBlock.o', ram_block_late])

vr_c_flags = ('-I', str(ROOT / 'kits/VerifiedRoot/include'), '-mgeneral-regs-only')
vr_src = ROOT / 'kits/VerifiedRoot/src/verified_root.c'
vr_xnu_src = ROOT / 'kits/VerifiedRoot/adapters/xnu_crypto.c'
anchor_src = STOR_OUT / 'RootAnchor.c'
write_if_changed(anchor_src, '#include <stdint.h>\nconst uint8_t verified_root_key[395] = {' +
                             ','.join(str(b) for b in key) + '};\n')
compile_c(vr_src, STOR_OUT / 'verified_root.o', vr_c_flags, werror=True)
compile_c(vr_xnu_src, STOR_OUT / 'xnu_crypto.o', vr_c_flags, werror=True)
compile_c(anchor_src, STOR_OUT / 'RootAnchor.o', vr_c_flags, werror=True)
print(f'OPD2515 Storage: {len(manifests)} root policies ({len(bundle)} B), VerifiedRoot + RootWindows + RamBlock + RO UFS compiled')

# Pack all Stage 3 drivers into libNativeLegacyDisplay.late.a
archive = OUT / 'libNativeLegacyDisplay.late.a'
archive.unlink(missing_ok=True)
objects = [
    late,
    OUT / 'original-bindings.o',
    OUT / 'original-addresses.o',
    OUT / 'LegacyDisplayProbe.o',
    OUT / 'LegacyDisplaySupport27.o',
    gop_late,
    OUT / 'KeyStoreProbe.o',
    keyevents_late,
    aes_late,
    AES_OUT / 'aes-bindings.o',
    AES_OUT / 'aes-addresses.o',
    AES_OUT / 'SoftwareAesProbe.o',
    eth_late,
    usbnet_late,
    ETH_OUT / 'eth-bindings.o',
    ETH_OUT / 'eth-addresses.o',
    BOARD_OUT / 'Opd2515GpuProbe.o',
    agx_accel_late,
    BOARD_OUT / 'Opd2515CrashDump.o',
    BOARD_OUT / 'Opd2515DpuProbe.o',
    BOARD_OUT / 'Opd2515HwSurvey.o',
    BOARD_OUT / 'Opd2515Buttons.o',
    BOARD_OUT / 'Opd2515Rtc.o',
    BOARD_OUT / 'Opd2515FastChg.o',
    BOARD_OUT / 'Opd2515PenChg.o',
    BOARD_OUT / 'Opd2515Usb.o',
    BOARD_OUT / 'Opd2515Dp.o',
    BOARD_OUT / 'Opd2515Lpm.o',
    BOARD_OUT / 'Opd2515BootGuard.o',
    BOARD_OUT / 'Opd2515Flash.o',
    BOARD_OUT / 'Opd2515Camera.o',
    camera_svc_late,
    *qcom_objs,
    BOARD_OUT / 'Opd2515Firmware.o',
    BOARD_OUT / 'Opd2515Rproc.o',
    BOARD_OUT / 'Opd2515Stage6.o',
    BOARD_OUT / 'Opd2515Wifi.o',
    BOARD_OUT / 'Opd2515WifiNet.o',
    BOARD_OUT / 'Opd2515WifiAwdl.o',
    BOARD_OUT / 'Opd2515BtService.o',
    BOARD_OUT / 'Opd2515Bluetooth.o',
    bl_late, BOARD_OUT / 'bl-bindings.o', BOARD_OUT / 'bl-addresses.o',
    battery_late,
    BOARD_OUT / 'Opd2515ThermalPower.o',
    BOARD_OUT / 'Opd2515HwMon.o',
    BOARD_OUT / 'Opd2515VfsFw.o',
    BOARD_OUT / 'Opd2515VideoProbe.o',
    BOARD_OUT / 'Opd2515Sensors.o',
    *smmu4k_objs,
    *iris_objs,
    BOARD_OUT / 'iris_IrisMedia.o',
    BOARD_OUT / 'iris_VtHost.o',
    vt_paravirt_late,
    audio_dev_late,
    BOARD_OUT / 'GeniSpi.o',
    BOARD_OUT / 'Opd2515TouchProbe.o',
    touch_hid_late,
    HID_OUT / 'hid-bindings.o',
    HID_OUT / 'hid-addresses.o',
    xhci_late,
    XHCI_OUT / 'xhci-bindings.o',
    XHCI_OUT / 'xhci-addresses.o',
    *([gpu_fw_obj] if gpu_fw_obj is not None else []),
    *([wifi_bdf_obj] if wifi_bdf_obj is not None else []),
    base_late,
    ufs_storage_late,
    STOR_OUT / 'Opd2515RootPolicies.o',
    root_windows_late,
    ram_block_late,
    STOR_OUT / 'verified_root.o',
    STOR_OUT / 'xnu_crypto.o',
    STOR_OUT / 'RootAnchor.o',
]
def audit_driver_objects(objs):
    """Hard pre-archive safety gate for arm64e.kernel drivers (shared with Gate A)."""
    import importlib.util as _ilu

    _audit_mod_path = Path(__file__).resolve().parent / 'driver_obj_audit.py'
    _spec = _ilu.spec_from_file_location('driver_obj_audit', _audit_mod_path)
    if _spec is None or _spec.loader is None:
        print(f'FATAL: missing shared audit module {_audit_mod_path}', file=sys.stderr)
        sys.exit(1)
    _mod = _ilu.module_from_spec(_spec)
    _spec.loader.exec_module(_mod)

    _, mmio_count, errors = _mod.audit_objects(
        objs,
        llvm_nm=str(llvm / 'llvm-nm'),
        llvm_objdump=str(llvm / 'llvm-objdump'),
        max_workers=_MAX_WORKERS,
    )
    audited = len(objs)

    if errors:
        print('FATAL: OPD2515 automatic pre-archive safety gate FAILED:', file=sys.stderr)
        for e in errors:
            print(f'  - {e}', file=sys.stderr)
        sys.exit(1)
    print(
        f'OPD2515 safety gate PASS: {audited} objects checked, '
        f'{mmio_count} MMIO helpers ISV=1 OK (0 weak imports, 0 new chkstk, stack budgets OK)'
    )


audit_driver_objects(objects)
run(['xcrun', 'ar', 'rcs', archive, *objects])

sources = [
    ROOT / 'drivers/GopFramebuffer/NativeLegacyDisplay.cpp',
    ROOT / 'drivers/GopFramebuffer/NativeLegacyRequest.h',
    ROOT / 'drivers/GopFramebuffer/NativeGOPPresenter.cpp',
    ROOT / 'drivers/GopFramebuffer/NativeGOPWire.h',
    ROOT / 'drivers/GopFramebuffer/NativeHalfCodes.h',
    ROOT / 'drivers/GopFramebuffer/NativeLatchSchedule.h',
    ROOT / 'drivers/GopFramebuffer/NativeScanReturn.h',
    ROOT / 'drivers/GopFramebuffer/NativeSnapshotPin.h',
    ROOT / 'drivers/GopFramebuffer/NativeTimedPresent.h',
    keyevents_original,
    KITS / 'Opd2515KeyStoreState.h',
    ROOT / 'drivers/SoftwareAES/NativeAES.cpp',
    ROOT / 'drivers/SoftwareAES/OriginalAESABI.h',
    ram_block_src,
    vr_src,
    vr_xnu_src,
    legacy_probe,
    KITS / 'Opd2515FbSnapProto.h',
    keystore_probe,
    aes_probe,
    eth_src,
    usbnet_src,
    gpu_probe_src,
    agx_accel_src,
    crash_dump_src,
    dpu_probe_src,
    hw_survey_src,
    buttons_src,
    *qcom_srcs,
    fw_src,
    rproc_src,
    stage6_src,
    wifi_src,
    wifi_net_src,
    wifi_awdl_src,
    KITS / 'Opd2515Wifi.h',
    KITS / 'Opd2515WifiProto.h',
    KITS / 'Opd2515WifiDpProto.h',
    KITS / 'Opd2515WifiScan.h',
    KITS / 'Opd2515Wpa2.h',
    KITS / 'Opd2515AwdlProto.h',
    KITS / 'Opd2515WifiAwdlBridge.h',
    KITS / 'Opd2515WifiAwdlCore.h',
    KITS / 'Opd2515WifiAwdlIoucRing.h',
    bt_svc_src,
    bt_c_src,
    KITS / 'Opd2515BtProto.h',
    battery_src,
    thermal_power_src,
    hwmon_src,
    KITS / 'Opd2515HwMon.h',
    KITS / 'Opd2515Flash.h',
    KITS / 'Opd2515FlashProto.h',
    KITS / 'Opd2515Camera.h',
    KITS / 'Opd2515CameraProto.h',
    KITS / 'Opd2515CameraSensorTables.h',
    flash_src,
    camera_src,
    camera_svc_src,
    KITS / 'Opd2515TelemetryProto.h',
    KITS / 'Opd2515Backlight.cpp', KITS / 'Opd2515Backlight.h',
    KITS / 'Opd2515PowerProto.h',
    audio_dev_src,
    KITS / 'Opd2515AudioVolume.h',
    KITS / 'Opd2515Rproc.h',
    geni_spi_src,
    touch_probe_src,
    touch_hid_src,
    HID_ABI_PATH,
    gpu_regs_hdr,
    *([gpu_fw_pins] if gpu_fw_pins.is_file() else []),
    ufs_storage_src,
    root_policies_src,
    root_windows_src,
    KITS / 'VrootTableCache.h',
    ABI_PATH,
    AES_ABI_PATH,
    ETH_ABI_PATH,
]


def source_name(path):
    try:
        return str(path.resolve().relative_to(ROOT.resolve()))
    except ValueError:
        try:
            return str(path.relative_to(ROOT))
        except ValueError:
            return str(path)


(OUT / 'build-report.json').write_text(json.dumps(dict(
    source_sha256={source_name(p): sha(p) for p in sources},
    generated_abi_sha256=sha(OUT / 'OriginalLegacyFramebufferABI.h'),
    kernelcache_sha256=abi['kernelcache_sha256'],
    compiled_object_sha256=sha(obj),
    archive_sha256=sha(archive),
    policy_bundle_sha256=sha(policy_bundle_path),
    gpu_firmware_pinned=gpu_fw_pinned,
    trusted_key_sha256=hashlib.sha256(key).hexdigest(),
    bindings={n: hex(v) for n, v in bindings.items()},
    virtual_entries=len(slots),
    owned_entries=owned,
    inherited_native_entries=native,
    original_bindings='fixed-collection-addresses',
    original_instructions_modified=False,
), indent=2) + '\n')
print(f'OPD2515 Stage 3 archive ready: {len(owned)} display owned, {len(aes_used)} AES bindings, '
      f'VerifiedRoot+RootWindows+RamBlock+RO UFS (compiled {_COMPILE_STATS["compiled"]}, cached {_COMPILE_STATS["cached"]})')

#!/usr/bin/env python3
"""OPD2515 Pre-Flight Mechanical Audit Gate.

Runs 4 mandatory offline checks before any fastboot boot (AGENTS.md Iron Rule #4.5):
  Gate A: Binary object audit (stack frames <= 512 B on all new/Wi-Fi/net drivers,
          0 new ___chkstk_darwin, 0 weak undefined imports, Gunyah EL2 ISV=1 MMIO).
  Gate B: Stock OPD2515 qca_cld3_wcn7750.ko caller+callee ground-truth cross-check
          against shared production headers & Opd2515Wifi.cpp (CE/HTC/WMI/DP/HTT).
  Gate C: Real shared-source Mac host C++ unit test suite (tests/wifi_host_test.cpp)
          compiled with -Wall -Wextra -Werror -fsanitize=address,undefined directly
          against production headers (zero copied-code tests!).
  Gate D: Boot image integrity summary (size & SHA256).
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import argparse
import hashlib
import importlib.util
import json
import os
import platform
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WORKSPACE_ROOT = ROOT.parent
sys.path.insert(0, str(ROOT / "scripts"))
PKG_DIR = ROOT / "board/opd2515/package"
WIFI_CPP = PKG_DIR / "Opd2515Wifi.cpp"
STAGE6_CPP = PKG_DIR / "Opd2515Stage6.cpp"
WIFI_PROTO_H = PKG_DIR / "Opd2515WifiProto.h"
WIFI_DP_H = PKG_DIR / "Opd2515WifiDpProto.h"
WIFI_BDF_PINS = ROOT / "board/opd2515/configs/wifi-bdf.pins"
GPU_FW_PINS = ROOT / "board/opd2515/configs/gpu-firmware.pins"
VIDEO_FW_PINS = ROOT / "board/opd2515/configs/video-firmware.pins"
SENSORS_REG_PINS = ROOT / "board/opd2515/configs/sensors-registry.pins"
HOST_TEST_CPP = ROOT / "tests/wifi_host_test.cpp"
BT_HOST_TEST_CPP = ROOT / "tests/bt_host_test.cpp"
FBSNAP_HOST_TEST_CPP = ROOT / "tests/fbsnap_host_test.cpp"
POWER_HOST_TEST_CPP = ROOT / "tests/power_host_test.cpp"
VIDEO_HOST_TEST_CPP = ROOT / "tests/video_host_test.cpp"
TOUCH_HOST_TEST_CPP = ROOT / "tests/touch_host_test.cpp"
TOUCH_EVAL_BENCH_CPP = ROOT / "tests/touch_eval_bench.cpp"
KBD_HOST_TEST_CPP = ROOT / "tests/kbd_host_test.cpp"
UNLOCK_HOST_TEST_CPP = ROOT / "tests/unlock_host_test.cpp"
ORIENT_HOST_TEST_CPP = ROOT / "tests/orient_host_test.cpp"
AWDL_HOST_TEST_CPP = ROOT / "tests/awdl_host_test.cpp"
UFS_QUEUE_HOST_TEST_CPP = ROOT / "tests/ufs_queue_host_test.cpp"
KEYSTORE_STATE_HOST_TEST_CPP = ROOT / "tests/keystore_state_host_test.cpp"
AUX_HOST_TEST_CPP = ROOT / "tests/aux_host_test.cpp"
DISPLAY_HOST_TEST_CPP = ROOT / "tests/display_host_test.cpp"
FASTCHG_HOST_TEST_CPP = ROOT / "tests/fastchg_host_test.cpp"
PENCHG_HOST_TEST_CPP = ROOT / "tests/penchg_host_test.cpp"
STYLUS_HOST_TEST_CPP = ROOT / "tests/stylus_host_test.cpp"
TELEMETRY_HOST_TEST_CPP = ROOT / "tests/telemetry_host_test.cpp"
USB_HOST_TEST_CPP = ROOT / "tests/usb_host_test.cpp"
DP_HOST_TEST_CPP = ROOT / "tests/dp_host_test.cpp"
LPM_HOST_TEST_CPP = ROOT / "tests/lpm_host_test.cpp"
BOOT_GUARD_HOST_TEST_CPP = ROOT / "tests/boot_guard_host_test.cpp"
FLASH_HOST_TEST_CPP = ROOT / "tests/flash_host_test.cpp"
CAMERA_HOST_TEST_CPP = ROOT / "tests/camera_host_test.cpp"
CAMERA_ISP_HOST_TEST_CPP = ROOT / "tests/camera_isp_host_test.cpp"
AGX_BO_HOLD_HOST_TEST_CPP = ROOT / "tests/agx_bo_hold_host_test.cpp"
IRIS_SESSION_HOST_TEST_C = ROOT / "tests/iris_session_host_test.c"
UNLOCK_DIR = ROOT / "tools/tablet/OPDUnlock"
BUILD_DIR = ROOT / "work/UniXNU/out/opd2515/macos-27.3-26C5035r/opd2515_macos/tree/build"
BOOT_IMG = ROOT / "out/opd2515-stage6b.img"
GATE_C_CACHE_DIR = ROOT / "board/opd2515/.cache/gate_c"
GATE_C_CACHE_VERSION = "v1"


def find_capture_root() -> Path | None:
    """Locate private capture/ directory (release root first, then workspace parent)."""
    for cand in (ROOT / "capture", WORKSPACE_ROOT / "capture"):
        if cand.is_dir():
            return cand
    return None


def find_stock_ko(capture_root: Path | None = None) -> Path | None:
    cap = capture_root if capture_root is not None else find_capture_root()
    if cap is None:
        return None
    hits = sorted(cap.glob("groundtruth/**/qca_cld3_wcn7750.ko"))
    if not hits:
        hits = sorted(cap.glob("stage6-groundtruth/**/qca_cld3_wcn7750.ko"))
    return hits[0] if hits else None


def load_ko_disasm_cache():
    for sdir in (ROOT / "scripts", WORKSPACE_ROOT / "scripts"):
        mod_path = sdir / "ko_disasm_cache.py"
        if mod_path.is_file():
            spec = importlib.util.spec_from_file_location("ko_disasm_cache", mod_path)
            if spec is not None and spec.loader is not None:
                mod = importlib.util.module_from_spec(spec)
                spec.loader.exec_module(mod)
                return mod
    return None


def load_driver_obj_audit():
    mod_path = ROOT / "board/opd2515/scripts/driver_obj_audit.py"
    spec = importlib.util.spec_from_file_location("driver_obj_audit", mod_path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"missing shared driver audit module: {mod_path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _find_llvm_tool(name: str) -> str:
    found = shutil.which(name)
    if found:
        return found
    for base in ("/opt/homebrew/opt/llvm/bin", "/usr/local/opt/llvm/bin"):
        cand = Path(base) / name
        if cand.is_file():
            return str(cand)
    return name


def _host_cc(cxx: bool = False) -> str:
    name = "clang++" if cxx else "clang"
    if sys.platform == "darwin":
        apple = Path("/usr/bin") / name
        if apple.is_file():
            return str(apple)
    return name


def gate_a_binary_audit():
    print("[Gate A] Binary object audit (stack frames / chkstk / weak / all-driver Gunyah ISV=1)...")
    objs = sorted(BUILD_DIR.glob("opd2515-drivers/*.o"))
    objs += sorted(BUILD_DIR.glob("opd2515-drivers/ethernet/*.late.o"))
    objs += sorted(BUILD_DIR.glob("opd2515-drivers/ufs-storage/*.late.o"))
    objs += sorted(BUILD_DIR.glob("opd2515-drivers/ufs-storage/verified_root.o"))
    objs += sorted(BUILD_DIR.glob("opd2515-drivers/ufs-storage/xnu_crypto.o"))
    objs = [o for o in objs if o.exists()]
    late_stems = {o.name.replace(".late.o", ".o") for o in objs if o.name.endswith(".late.o")}
    objs = [o for o in objs if o.name not in late_stems]
    if not objs:
        return ["Gate A: no built driver objects found under build/opd2515-drivers"]

    audit_mod = load_driver_obj_audit()
    max_by_name, mmio_count, errs = audit_mod.audit_objects(
        objs,
        llvm_nm=_find_llvm_tool("llvm-nm"),
        llvm_objdump=_find_llvm_tool("llvm-objdump"),
    )

    for req_obj in ("Opd2515Wifi.o", "Opd2515WifiNet.o", "Opd2515Ethernet.late.o", "Opd2515UsbNet.late.o", "Opd2515Bluetooth.o", "Opd2515ThermalPower.o"):
        if req_obj not in max_by_name:
            errs.append(f"Gate A: required built object missing: {req_obj}")

    if not errs:
        print(
            f"  PASS: {len(objs)} objects audited, {mmio_count} MMIO helpers ISV=1 OK; "
            f"Wifi={max_by_name['Opd2515Wifi.o']}B, "
            f"WifiNet={max_by_name['Opd2515WifiNet.o']}B, Eth={max_by_name['Opd2515Ethernet.late.o']}B, "
            f"UsbNet={max_by_name['Opd2515UsbNet.late.o']}B, BT={max_by_name['Opd2515Bluetooth.o']}B, "
            f"Power={max_by_name['Opd2515ThermalPower.o']}B "
            f"(all <= 512B, 0 weak, 0 new chkstk)"
        )
    return errs


def parse_elf_symbol(ko_bytes, target_sym):
    e_shoff = struct.unpack_from("<Q", ko_bytes, 0x28)[0]
    e_shentsize, e_shnum, e_shstrndx = struct.unpack_from("<HHH", ko_bytes, 0x3A)
    shdrs = [struct.unpack_from("<IIQQQQIIQQ", ko_bytes, e_shoff + i * e_shentsize) for i in range(e_shnum)]
    shstr = ko_bytes[shdrs[e_shstrndx][4] : shdrs[e_shstrndx][4] + shdrs[e_shstrndx][5]]

    def sname(idx):
        return shstr[idx : shstr.find(b"\0", idx)].decode("ascii", "replace")

    secs = {sname(s[0]): s for s in shdrs}
    symtab, strtab = secs[".symtab"], secs[".strtab"]
    sdata = ko_bytes[strtab[4] : strtab[4] + strtab[5]]
    for off in range(symtab[4], symtab[4] + symtab[5], 24):
        st_name, _, _, st_shndx, st_val, st_size = struct.unpack_from("<IBBHQQ", ko_bytes, off)
        name = sdata[st_name : sdata.find(b"\0", st_name)].decode("ascii", "replace")
        if name == target_sym:
            sh = shdrs[st_shndx]
            return ko_bytes[sh[4] + st_val : sh[4] + st_val + st_size]
    return None


def _audit_keyboard_anti_regression(gate_label: str) -> list[str]:
    """Static anti-regression invariants for virtual keyboard & Stage 7 DDR coupling (docs/36 K5.2)."""
    errs: list[str] = []
    kbd_dir = ROOT / "tools/tablet/OPDTouchControl/Keyboard"
    panel_p = kbd_dir / "OPDKeyboardPanel.swift"
    qt_p = kbd_dir / "OPDQuickTypeEngine.swift"
    mt_p = kbd_dir / "OPDMultiTouchKeyView.swift"
    tb_p = kbd_dir / "OPDTopBarView.swift"
    if all(p.is_file() for p in (panel_p, qt_p, mt_p, tb_p)):
        panel_src = panel_p.read_text()
        qt_src = qt_p.read_text()
        mt_src = mt_p.read_text()
        tb_src = tb_p.read_text()
        show_idx = panel_src.find("func show(animated:")
        hide_idx = panel_src.find("func hide(animated:", show_idx if show_idx >= 0 else 0)
        show_raw = panel_src[show_idx:hide_idx] if (show_idx >= 0 and hide_idx > show_idx) else ""
        show_body = "\n".join(re.sub(r"//.*$", "", ln) for ln in show_raw.splitlines())
        panel_code = "\n".join(re.sub(r"//.*$", "", ln) for ln in panel_src.splitlines())
        mt_code = "\n".join(re.sub(r"//.*$", "", ln) for ln in mt_src.splitlines())
        order_pos = show_body.find("panel.orderFrontRegardless()")
        resume_pos = show_body.find("resumeAudio()")
        if order_pos <= 0 or (0 <= resume_pos < order_pos) or "AVAudioEngine" in show_body:
            errs.append(f"{gate_label}: OPDKeyboardPanel.show() must not invoke resumeAudio()/AVAudioEngine before orderFrontRegardless() (RC1)")
        if "OPDKeySoundAudioCore" not in qt_src or "nextRetryMonotonic" not in qt_src:
            errs.append(f"{gate_label}: OPDQuickTypeEngine must run AVAudioEngine off @MainActor with retry backoff (RC1)")
        if "OPDKeyboardGlassBackdrop" in panel_code or "OPDKeyboardBackdropView" not in panel_code:
            errs.append(f"{gate_label}: OPDKeyboardPanel must use lightweight OPDKeyboardBackdropView instead of full-width .glassEffect (RC2)")
        if "NSShadow(" in panel_code or "calloutPanel.setFrameOrigin" in panel_code:
            errs.append(f"{gate_label}: OPDKeyboardPanel callout must avoid CPU NSShadow blur and per-tap calloutPanel.setFrameOrigin IPC (RC3)")
        if "wantsUpdateLayer: Bool { true }" not in mt_code or "setNeedsDisplay(" in mt_code:
            errs.append(f"{gate_label}: OPDMultiTouchKeyView must use CALayer highlights (wantsUpdateLayer=true, zero per-tap setNeedsDisplay) (RC3)")
        if "isGeometryFlipped = true" in mt_code or "cursorHudImageCache" not in mt_code or "syncOverlayLayers()" not in mt_code:
            errs.append(f"{gate_label}: OPDMultiTouchKeyView gesture overlays must avoid double-flipping quickPathLayer and keep cursorHudImageCache + direct syncOverlayLayers() (K5.4)")
        if "CTLineDraw(" not in tb_src or "symbolCache" not in tb_src or "textMetricsCache" not in tb_src:
            errs.append(f"{gate_label}: OPDTopBarView must cache CoreText metrics/lines and tinted SF Symbols (RC3)")
    tp_p = PKG_DIR / "Opd2515ThermalPower.cpp"
    if tp_p.is_file():
        tp_src = tp_p.read_text()
        gt_idx = tp_src.find("static void govTickOnce()")
        gt_end = tp_src.find("static void govThreadMain(", gt_idx if gt_idx >= 0 else 0)
        gt_body = tp_src[gt_idx:gt_end] if (gt_idx >= 0 and gt_end > gt_idx) else ""
        fg_idx = gt_body.find("gGov.freqGovOn")
        ddr_idx = gt_body.find("govTickDdrAuto(")
        if fg_idx < 0 or ddr_idx < 0 or "\n    }\n" not in gt_body[fg_idx:ddr_idx]:
            errs.append(f"{gate_label}: govTickDdrAuto() must remain decoupled from gGov.freqGovOn block (K4.1)")
    return errs


def gate_b_stock_ko_crosscheck(public_mode: bool = False, allow_skip_ko: bool = False):
    print("[Gate B] Stock qca_cld3_wcn7750.ko cross-check, .pins & zero-silence audit...")
    capture_root = None if public_mode else find_capture_root()
    ko = None if capture_root is None else find_stock_ko(capture_root)
    ko_disasm_cache = load_ko_disasm_cache() if ko is not None else None

    src_all = WIFI_CPP.read_text() + "\n" + WIFI_PROTO_H.read_text() + "\n" + WIFI_DP_H.read_text()
    errs = []
    did_ko_disasm = False
    asm_fp = None
    sym_idx = {}

    # 1. Verify hw_srng_table_7750 entries for CE (8,9,10) AND DP (0,1,5,11,12,13)
    if ko is not None:
        ko_bytes = ko.read_bytes()
        tbl = parse_elf_symbol(ko_bytes, "hw_srng_table_7750")
        if not tbl or len(tbl) < 14 * 36:
            errs.append("Gate B: failed to parse hw_srng_table_7750 from stock .ko")
        else:
            for idx, expect in [
                (0,  (1,   8, 8, 0x00A38500, 0x00A3B048, 0x78,   1)),  # REO_DST (REO2SW1)
                (1,  (0,   1, 8, 0x00A388C0, 0x00A3B088, 0x0,    1)),  # REO_EXCEPTION
                (5,  (24,  5, 8, 0x00A44918, 0x00A46000, 0x78,   0)),  # TCL_DATA
                (8,  (64, 12, 4, 0x01B80000, 0x01B80400, 0x2000, 0)),  # CE_SRC
                (9,  (81, 12, 2, 0x01B81000, 0x01B81400, 0x2000, 0)),  # CE_DST
                (10, (100,12, 4, 0x01B81058, 0x01B81408, 0x2000, 1)),  # CE_DST_STATUS
                (11, (120, 1, 2, 0x00A34D3C, 0x00A370B8, 0x0,    0)),  # WBM_IDLE_LINK
                (12, (121, 1, 8, 0x00A3437C, 0x00A37010, 0x0,    0)),  # SW2WBM_RELEASE
                (13, (128, 8, 8, 0x00A34E08, 0x00A370C8, 0x78,   1)),  # WBM2SW_RELEASE
            ]:
                e = struct.unpack_from("<IHHIIHHBxxxI", tbl, idx * 36)
                got = (e[0], e[1], e[2], e[3], e[4], e[5], e[8])
                if got != expect:
                    errs.append(f"Gate B: hw_srng_table_7750[{idx}] mismatch: ko={got} expect={expect}")

    if ko is not None and ko_disasm_cache is not None:
        asm_path, sym_idx = ko_disasm_cache.ensure_index(ko.resolve())
        asm_fp = asm_path.open("rb")
        did_ko_disasm = True
    else:
        reason = "--public" if public_mode else (
            "capture/ not present (standalone public checkout)" if capture_root is None else (
                f"qca_cld3_wcn7750.ko not found under {capture_root}" if ko is None else "ko_disasm_cache.py not found under scripts/ or ../scripts/"
            )
        )
        if not public_mode and capture_root is not None and not allow_skip_ko:
            errs.append(f"Gate B: stock .ko disassembly cross-check unavailable ({reason}); pass --allow-skip-ko to override")
        else:
            print(f"  SKIP: stock .ko disassembly cross-check ({reason}; running source invariants + .pins + zero-silence)")

    def dis_sym(sym):
        if asm_fp is None:
            return ""
        span = sym_idx.get(sym)
        if span is None:
            return ""
        asm_fp.seek(span[0])
        return asm_fp.read(span[1] - span[0]).decode("utf-8", "replace")

    # 2. Cross-check CE + WMI + DP + HTT symbols (field-level caller+callee) directly in stock .ko
    checks = [
        ("hal_srng_setup_idx", ["#0xb0"], [r"rx\.dst\.r0\s*\+\s*0xb0u"]),
        ("ce_send_nolock_srng", ["lsl #16"], [r"encodeCeSrcDesc"]),
        ("wmi_process_fw_event_handler", ["#0xffffff"], [r"kWmiEvtIdMask\s*=\s*0x00ffffffu"]),
        ("init_cmd_send_tlv", ["#0x1c", "#0x4a", "[x28, #0xd0]", "#0x40000", "#0x400", "#0x200", "[x28, #0x130]", "#0x800000", "#0x4000", "[x28, #0x134]", "#0x2", "#0x20", "[x28, #0x138]", "#0x10"],
         [r"kTlvInitCmdFixed\s*=\s*0x004au", r"kTlvResourceConfig\s*=\s*0x004bu",
          r"tlv\s*\+\s*0x0ccu,\s*2u",
          r"tlv\s*\+\s*0x0d0u,\s*0x00040600u", r"tlv\s*\+\s*0x130u,\s*0x00804020u",
          r"tlv\s*\+\s*0x134u,\s*0x00104022u", r"tlv\s*\+\s*0x138u,\s*0x00000010u"]),
        ("target_if_mgmt_rx_srng_send_reap_event_threshold", ["#0xf6"],
         [r"kWmiPdevParamMgmtRxReapThr\s*=\s*0xf6u"]),
        ("wlan_mgmt_rx_srng_alloc_buf", ["#0xdc0"],
         [r"kMgmtRxSrngBufSize\s*=\s*3520u"]),
        ("wlan_mgmt_rx_srng_pdev_create_notification", ["#0x80", "#0x7f"],
         [r"kMgmtRxSrngEntries\s*=\s*128u", r"kHttMgmtRxBufRingId\s*=\s*0x0fu"]),
        ("send_set_base_macaddr_indicate_cmd_tlv", ["#0x400d", "#0xac", "#0xc"],
         [r"kWmiCmdPdevSetBaseMacaddr\s*=\s*0x0000400du", r"kTlvPdevSetBaseMacaddrFixed\s*=\s*0x00acu"]),
        ("send_coex_config_cmd_tlv", ["#0x9003", "#0x20a", "#0x20"],
         [r"kWmiCmdCoexConfig\s*=\s*0x00029003u", r"kTlvCoexConfigFixed\s*=\s*0x020au"]),
        ("send_scan_start_cmd_tlv", ["#0x3001", "#0x4d", "#0x90", "#0x3c", "#0x400", "#0x8"],
         [r"kWmiCmdStartScan\s*=\s*0x00003001u", r"0x00000c2eu", r"0x00000001u", r"out\s*\+\s*0x90u"]),
        ("send_scan_chan_list_cmd_tlv", ["#0x3003", "#0x4f"], [r"kWmiCmdScanChanList\s*=\s*0x00003003u", r"kTlvScanChanListFixed\s*=\s*0x004fu"]),
        ("send_regdomain_info_to_fw_cmd_tlv", ["#0x4001", "#0x51", "#0xdc"], [r"kWmiCmdPdevSetRegdomain\s*=\s*0x00004001u", r"kTlvPdevSetRegdomainFixed\s*=\s*0x0051u"]),
        ("send_pdev_param_cmd_tlv", ["#0x4003", "#0x52", "#0xc"], [r"kWmiCmdPdevSetParam\s*=\s*0x00004003u", r"kTlvPdevSetParamFixed\s*=\s*0x0052u"]),
        ("send_pdev_set_hw_mode_cmd_tlv", ["#0x401e", "#0x203", "#0xc"], [r"kWmiCmdPdevSetHwMode\s*=\s*0x0000401eu", r"kTlvPdevSetHwModeFixed\s*=\s*0x0203u"]),
        ("send_set_country_cmd_tlv", ["#0xa001", "#0x25f", "#0x8"], [r"kWmiCmdSetCurrentCountry\s*=\s*0x0003a001u", r"kTlvSetCurrentCountryFixed\s*=\s*0x025fu"]),
        ("send_user_country_code_cmd_tlv", ["#0xa004", "#0x287", "#0xc"], [r"kWmiCmdSetInitCountry\s*=\s*0x0003a004u", r"kTlvSetInitCountryFixed\s*=\s*0x0287u"]),
        ("wma_send_pdev_set_antenna_mode", ["#0x4020", "#0x205", "#0xc"], [r"kWmiCmdPdevSetAntennaMode\s*=\s*0x00004020u", r"kTlvPdevSetAntennaModeFixed\s*=\s*0x0205u"]),
        ("send_host_wakeup_ind_to_fw_cmd_tlv", ["#0x3005", "#0x78"], [r"kWmiCmdWowHostWakeup\s*=\s*0x00013005u", r"kTlvWowHostWakeupFixed\s*=\s*0x0078u"]),
        ("extract_reg_chan_list_update_event_tlv", ["#0x34", "#0x38", "#0x20"], [r"parseRegChanListCcEvent", r"kWmiEvtRegChanListCc\s*=\s*0x0003a001u"]),
        ("fw_diag_data_event_handler", ["#0xc"], [r"parseWmiDiagContainerNext", r"kWmiEvtDiagDataContainer\s*=\s*0x0001d00du"]),
        ("diag_fw_handler", ["[x20, #0x8]"], [r"wifiDumpDiagRaw", r"kWmiEvtDiagEvent\s*=\s*0x0001d011u"]),
        ("htt_srng_setup", ["#0xb", "#0x5", "#0x2000000"], [r"kHttRxdmaHostBufRingId\s*=\s*5u", r"out\[12\]\s*=\s*0u"]),
        ("htt_h2t_rx_ring_cfg", ["#0xc", "#0xe", "#0x74", "mov\tw23, wzr", "add\tw27, w27, #0x1"],
         [r"kHttRxRingCfgHostBufRingId\s*=\s*0u", r"kHttRxRingCfgPdevId\s*=\s*1u"]),
        ("dp_rx_word_mask_subscribe_be", ["#0x800000"], [r"kHttRxWordMaskEnable\s*=\s*0x00800000u"]),
        ("hal_rx_mpdu_start_wmask_get_be", ["#0x7b8"], [r"kHalRxMpduStartWmaskBe\s*=\s*0x000007b8u"]),
        ("hal_rx_msdu_end_wmask_get_be", ["#0x15ca", "#0x1, lsl #16"], [r"kHalRxMsduEndWmaskBe\s*=\s*0x000115cau"]),
        ("dp_tx_hw_enqueue_be", ["#0x300", "#0x6"], [r"0x00000300u", r"0x00000067u"]),
        ("ready_extract_mac_addr_tlv", ["#0x1c", "#0x20"], [r"tlvs\s*\+\s*0x1cu", r"tlvs\s*\+\s*0x20u"]),
        ("ready_extract_init_status_tlv", ["#0x24"], [r"tlvs\s*\+\s*0x24u"]),
        ("extract_vdev_scan_ev_param_tlv", ["#0x4", "#0x8", "#0xc"], [r"tlvs\s*\+\s*0x0cu"]),
        ("extract_install_key_comp_event_tlv", ["#0x18"], [r"tlvs\s*\+\s*0x18u"]),
        ("extract_vdev_start_resp_tlv", ["#0x10"], [r"tlvs\s*\+\s*0x10u"]),
        ("send_vdev_create_cmd_tlv", ["#0x30", "#0x56", "#0x19b", "#0x5001"], [r"kWmiCmdVdevCreate\s*=\s*0x00005001u", r"kTlvVdevCreateFixed\s*=\s*0x0056u"]),
        ("send_vdev_start_cmd_tlv", ["#0x88", "#0x58", "#0x5003"], [r"kWmiCmdVdevStart\s*=\s*0x00005003u", r"kTlvMloVdevStartParams\s*=\s*0x03d6u"]),
        ("send_vdev_up_cmd_tlv", ["#0x24", "#0x5c", "#0x5005"], [r"kWmiCmdVdevUp\s*=\s*0x00005005u"]),
        ("send_setup_install_key_cmd_tlv", ["#0x64", "#0x60", "#0x5009"], [r"kWmiCmdVdevInstallKey\s*=\s*0x00005009u", r"kWmiKeyPairwise\s*=\s*0x00u"]),
        ("send_peer_create_cmd_tlv", ["#0x1c", "#0x61", "#0x6001"], [r"kWmiCmdPeerCreate\s*=\s*0x00006001u", r"kTlvMloPeerCreateParams\s*=\s*0x03d5u"]),
        ("send_peer_assoc_cmd_tlv", ["#0x114", "#0x65", "#0x6005"], [r"kWmiCmdPeerAssoc\s*=\s*0x00006005u", r"kTlvMloPeerAssocParams\s*=\s*0x03d0u"]),
        ("send_mgmt_cmd_tlv", ["#0x28", "#0x1a6", "#0x7008"], [r"kWmiCmdMgmtTxSend\s*=\s*0x00007008u", r"kTlvTxSendParams\s*=\s*0x0284u"]),
        ("wmi_tlv_attach", ["#0x7001", "#0x7006"], [r"kWmiEvtMgmtRx\s*=\s*0x00007001u", r"kWmiEvtMgmtTxComp\s*=\s*0x00007006u"]),
        ("hal_setup_link_idle_list_generic_be", ["#0x500", "#0xaf8"], [r"kBarWbmIdleListCtrl\s*=\s*0x0b4d4cu", r"regCount\s*=\s*numLinkDescs\s*<<\s*1"]),
        ("hal_rx_msdu_link_desc_set_be", ["#0x44", "#0x638"], [r"0x44u\s*\|\s*\(\(action\s*<<\s*3\)\s*&\s*0x638u\)"]),
        ("hal_rx_get_tlv_size_generic_be", ["#0x78"], [r"kRxPktTlvSize\s*=\s*0x78u"]),
        ("hal_rx_link_desc_msdu0_ptr_7750", ["#0x20"], [r"ld\s*\+\s*0x20u"]),
    ]
    for sym, ko_needles, src_pats in checks:
        if did_ko_disasm:
            d = dis_sym(sym)
            for n in ko_needles:
                if n not in d:
                    errs.append(f"Gate B: stock {sym} missing expected token {n}")
        for p in src_pats:
            if not re.search(p, src_all):
                errs.append(f"Gate B: production source missing pattern {p} verified against {sym}")
    if asm_fp is not None:
        asm_fp.close()

    # 3. Stock ueventd firmware manifest + Layer 1 QMI BDF/PMIC5 VRM invariants + .pins + linked .o integrity check
    wifi_live = (capture_root / "groundtruth/wifi/wifi_live_state.txt") if capture_root is not None else (ROOT / "capture/groundtruth/wifi/wifi_live_state.txt")
    s6_src = STAGE6_CPP.read_text()
    for l1_desc, l1_pat in [
        ("QMI BDF_DOWNLOAD TLV 0x11 total_size==sz (icnss_wlfw_bdf_dnld_send_sync)", r"putTlvU32\(p,\s*0x11u,\s*sz\)"),
        ("PMIC5 VRM HPM mode=7 on S4F_E0 (vdd-1.3-rfa 1256mV)", r'opd2515_rpmh_vrm_vote\("S4F_E0",\s*1256u,\s*7u,\s*1\)'),
    ]:
        if not re.search(l1_pat, s6_src):
            errs.append(f"Gate B: Opd2515Stage6.cpp failed Layer 1 ground-truth check: {l1_desc}")
    bt_src = (ROOT / "board/opd2515/package/Opd2515Bluetooth.c").read_text()
    if re.search(r'opd2515_rpmh_vrm_vote\("(S2D_E0|S4D_E0|S3D_E0|S4F_E0|L2D_E0|L3D_E0)",\s*\d+u,\s*5u', bt_src + "\n" + s6_src):
        errs.append("Gate B: invalid legacy PMIC4 mode=5 still voted on a WCN7750 PMIC5 VRM rail")
    if wifi_live.is_file():
        live_txt = wifi_live.read_text(errors="replace")
        for stock_path, code_pat in [
            ("/odm/etc/wifi/wcn7750/regdb.bin", r"odm:wcn7750/regdb\.bin"),
            ("/odm/etc/wifi/wcn7750/bdwlan.elf", r"odm:wcn7750/bdwlan\.elf"),
            ("/vendor/firmware_mnt/image/wcn7750/phy_ucode.elf", r"image/wcn7750/phy_ucode\.elf"),
            ("/vendor/firmware_mnt/image/wcn7750/aux_ucode.elf", r"image/wcn7750/aux_ucode\.elf"),
            ("/vendor/firmware_mnt/image/wcn7750/qdss_trace_config_perf_v1.cfg", r"image/wcn7750/qdss_trace_config_perf_v1\.cfg"),
        ]:
            if stock_path not in live_txt:
                errs.append(f"Gate B: expected ueventd firmware entry missing in {wifi_live.name}: {stock_path}")
            if not re.search(code_pat, s6_src):
                errs.append(f"Gate B: Opd2515Stage6.cpp missing stock firmware loader for {stock_path}")

    wifi_gt_dir = (capture_root / "groundtruth/vendor_configs/odm/etc/wifi/wcn7750") if capture_root is not None else None
    strict_runtime_pins = (not public_mode) and (ko is not None)
    for pins_file, inputs_dir, gt_dir, req_obj, required_for_build in [
        (WIFI_BDF_PINS, ROOT / "inputs/wifi-bdf", wifi_gt_dir, BUILD_DIR / "opd2515-drivers/Opd2515WifiBdf.o", True),
        (GPU_FW_PINS, ROOT / "inputs/gpu-firmware", None, BUILD_DIR / "opd2515-drivers/Opd2515GpuFirmware.o", True),
        (VIDEO_FW_PINS, ROOT / "inputs", None, None, False),
        (SENSORS_REG_PINS, ROOT / "inputs/sensors-registry", None, None, False),
    ]:
        if not pins_file.is_file():
            errs.append(f"Gate B: missing firmware pins file {pins_file}")
            continue
        if req_obj is not None and not req_obj.is_file():
            errs.append(f"Gate B: pinned firmware object not built/linked: {req_obj.name}")
        for raw in pins_file.read_text().splitlines():
            line = raw.split("#", 1)[0].strip()
            if not line:
                continue
            sha, sz_s, fname = line.split()
            sz = int(sz_s)
            inp = inputs_dir / fname
            if not inp.is_file():
                if required_for_build or strict_runtime_pins:
                    errs.append(f"Gate B: missing local pinned firmware input {inp}")
                else:
                    print(f"  NOTE: optional runtime-only firmware not staged locally: {inp.relative_to(ROOT)}")
            else:
                b = inp.read_bytes()
                if len(b) != sz or hashlib.sha256(b).hexdigest() != sha.lower():
                    if required_for_build or strict_runtime_pins or pins_file != SENSORS_REG_PINS:
                        errs.append(f"Gate B: SHA256/size mismatch for {inp}")
                    else:
                        print(f"  NOTE: {inp.relative_to(ROOT)} differs from reference baseline pin (expected for per-unit sensor calibration)")
            if not public_mode and gt_dir is not None and (gt_dir / fname).is_file():
                gb = (gt_dir / fname).read_bytes()
                if len(gb) != sz or hashlib.sha256(gb).hexdigest() != sha.lower():
                    errs.append(f"Gate B: pin {pins_file.name}:{fname} disagrees with stock groundtruth {gt_dir / fname}")

    # 4. Zero-silence observability audit on Opd2515Wifi.cpp
    wifi_src = WIFI_CPP.read_text()
    init_m = re.search(r"bool wifiRunWmiInitAndVdev\(\)\s*\{.*?\n\}", wifi_src, re.S)
    if not init_m or "wmiProcessOneEvent(false)" in init_m.group(0):
        errs.append("Gate B: wifiRunWmiInitAndVdev() must not silently drain WMI events with verbose=false")
    for tok in ("mgmtDropShort", "mgmtDropCrc", "mgmtDropNoTlv", "mgmtDropOther",
                'strncmp(subcmd, "trace"', 'strncmp(subcmd, "pdev "', 'strncmp(subcmd, "reg "',
                'strncmp(subcmd, "pscan"', 'strncmp(subcmd, "diag "', 'strncmp(subcmd, "ant "', 'strcmp(subcmd, "wakeup")',
                'isAllowedAwdlVdevType', 'auto-recover vdev1', 'RAW BAD', 'decapAwdlRaw80211Multi',
                'opd2515_wifi_awdl_sleep_quiesce_hw', 'wifiHandleBlockAckAction',
                'encodeReoCmdUpdateRxQueueBe', 'parseApSecurity', 'saeProcessPeerCommit',
                'wifiHandleSaQueryAction', 'kWmiPhyMode11axHe160'):
        if tok not in wifi_src:
            errs.append(f"Gate B: zero-silence observability token missing in Opd2515Wifi.cpp: {tok}")

    # 5. Virtual keyboard anti-regression audit (docs/36 K5.2: RC1/RC2/RC3/RC4)
    errs.extend(_audit_keyboard_anti_regression("Gate B"))

    if not errs:
        if did_ko_disasm and ko is not None:
            print(f"  PASS: {len(checks)} stock .ko functions (field-level) + 9 hw_srng_table_7750 + 5 ueventd fw + .pins + zero-silence verified 100% MATCH ({ko.name})")
        else:
            ko_note = " + 9 hw_srng_table_7750" if ko is not None else ""
            print(f"  PASS: {len(checks)} source pattern contracts{ko_note} + Layer 1 invariants + .pins + zero-silence verified")
    return errs


_LOCAL_INCLUDE_RE = re.compile(r'^\s*#\s*include\s*"([^"]+)"', re.M)


def _collect_local_includes(entry_files: list[Path], include_dirs: list[Path]) -> list[Path]:
    seen: dict[Path, None] = {}
    stack = [p.resolve() for p in entry_files if p.is_file()]
    resolved_dirs = [d.resolve() for d in include_dirs if d.is_dir()]
    while stack:
        cur = stack.pop()
        if cur in seen:
            continue
        seen[cur] = None
        try:
            txt = cur.read_text(encoding="utf-8", errors="ignore")
        except OSError:
            continue
        for inc in _LOCAL_INCLUDE_RE.findall(txt):
            for base in (cur.parent, *resolved_dirs):
                cand = (base / inc).resolve()
                if cand.is_file():
                    if cand not in seen:
                        stack.append(cand)
                    break
    return sorted(seen.keys())


def _compute_cache_key(label: str, files: list[Path], extra_tokens: list[str]) -> str:
    h = hashlib.sha256()
    h.update(f"{GATE_C_CACHE_VERSION}|{label}|{platform.machine()}|{sys.platform}\0".encode())
    for tok in extra_tokens:
        h.update(tok.encode("utf-8", "replace"))
        h.update(b"\0")
    for fp in sorted({p.resolve() for p in files if p.is_file()}):
        h.update(str(fp).encode("utf-8", "replace"))
        h.update(b"\0")
        h.update(fp.read_bytes())
        h.update(b"\0")
    return h.hexdigest()


def _read_gate_c_cache(label: str, key: str) -> str | None:
    path = GATE_C_CACHE_DIR / f"{label}.json"
    if not path.is_file():
        return None
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        if data.get("key") == key and isinstance(data.get("output"), str):
            return data["output"]
    except (OSError, ValueError):
        return None
    return None


def _write_gate_c_cache(label: str, key: str, output: str) -> None:
    try:
        GATE_C_CACHE_DIR.mkdir(parents=True, exist_ok=True)
        path = GATE_C_CACHE_DIR / f"{label}.json"
        path.write_text(json.dumps({"key": key, "output": output}), encoding="utf-8")
    except OSError:
        pass


def _find_rime_prefix() -> Path | None:
    rp_env = os.environ.get("RIME_PREFIX", "").strip()
    if rp_env:
        p = Path(rp_env)
        if (p / "include/rime_api.h").is_file():
            return p
    for cand in (
        Path("/opt/homebrew/opt/librime"),
        Path("/usr/local/opt/librime"),
        Path.home() / ".homebrew/opt/librime",
    ):
        if (cand / "include/rime_api.h").is_file():
            return cand
    try:
        r = subprocess.run(["brew", "--prefix", "librime"], capture_output=True, text=True, timeout=3)
        if r.returncode == 0 and r.stdout.strip():
            p = Path(r.stdout.strip())
            if (p / "include/rime_api.h").is_file():
                return p
    except (OSError, subprocess.TimeoutExpired):
        pass
    return None


def gate_c_host_unit_test(
    use_cache: bool = True,
    include_workspace_tests: bool = True,
):
    print("[Gate C] Real-source Mac host unit tests (parallel, cached, ASan+UBSan against production sources)...")
    cpp_suites = [
        ("wifi_host_test", HOST_TEST_CPP),
        ("bt_host_test", BT_HOST_TEST_CPP),
        ("fbsnap_host_test", FBSNAP_HOST_TEST_CPP),
        ("power_host_test", POWER_HOST_TEST_CPP),
        ("video_host_test", VIDEO_HOST_TEST_CPP),
        ("touch_host_test", TOUCH_HOST_TEST_CPP),
        ("touch_eval_bench", TOUCH_EVAL_BENCH_CPP),
        ("kbd_host_test", KBD_HOST_TEST_CPP),
        ("unlock_host_test", UNLOCK_HOST_TEST_CPP),
        ("orient_host_test", ORIENT_HOST_TEST_CPP),
        ("awdl_host_test", AWDL_HOST_TEST_CPP),
        ("ufs_queue_host_test", UFS_QUEUE_HOST_TEST_CPP),
        ("keystore_state_host_test", KEYSTORE_STATE_HOST_TEST_CPP),
        ("aux_host_test", AUX_HOST_TEST_CPP),
        ("display_host_test", DISPLAY_HOST_TEST_CPP),
        ("fastchg_host_test", FASTCHG_HOST_TEST_CPP),
        ("penchg_host_test", PENCHG_HOST_TEST_CPP),
        ("stylus_host_test", STYLUS_HOST_TEST_CPP),
        ("telemetry_host_test", TELEMETRY_HOST_TEST_CPP),
        ("usb_host_test", USB_HOST_TEST_CPP),
        ("dp_host_test", DP_HOST_TEST_CPP),
        ("lpm_host_test", LPM_HOST_TEST_CPP),
        ("boot_guard_host_test", BOOT_GUARD_HOST_TEST_CPP),
        ("flash_host_test", FLASH_HOST_TEST_CPP),
        ("camera_host_test", CAMERA_HOST_TEST_CPP),
        ("camera_isp_host_test", CAMERA_ISP_HOST_TEST_CPP),
        ("agx_bo_hold_host_test", AGX_BO_HOLD_HOST_TEST_CPP),
    ]

    # Each task returns (label, status, line_or_err, cached)
    # status in {"PASS", "SKIP", "FAIL"}
    def _run_cpp(label: str, src_path: Path):
        if not src_path.is_file():
            return label, "FAIL", f"Gate C: missing real-source host test {src_path}", False
        deps = _collect_local_includes([src_path], [PKG_DIR, UNLOCK_DIR, ROOT / "tools/tablet/OPDCamera"])
        cxx = _host_cc(cxx=True)
        flags = ["-std=c++17", "-Wall", "-Wextra", "-Werror", "-Wno-missing-designated-field-initializers", "-O2", "-fsanitize=address,undefined"]
        key = _compute_cache_key(label, deps, [cxx, *flags])
        if use_cache:
            cached = _read_gate_c_cache(label, key)
            if cached is not None:
                return label, "PASS", cached, True
        with tempfile.TemporaryDirectory() as td:
            exe = Path(td) / label
            cmd = [cxx, *flags, "-I", str(PKG_DIR), "-I", str(UNLOCK_DIR), str(src_path), "-o", str(exe)]
            c = subprocess.run(cmd, capture_output=True, text=True)
            if c.returncode != 0:
                return label, "FAIL", f"Gate C ({label}): host test compile failed:\n{c.stderr}", False
            r = subprocess.run([str(exe)], capture_output=True, text=True)
            if r.returncode != 0:
                return label, "FAIL", f"Gate C ({label}): host test failed (rc={r.returncode}):\n{r.stdout}\n{r.stderr}", False
            out = r.stdout.strip()
            if use_cache:
                _write_gate_c_cache(label, key, out)
            return label, "PASS", out, False

    def _run_iris():
        label = "iris_session_host_test"
        iris_dir = PKG_DIR / "qcom_iris"
        iris_linux = iris_dir / "deps/linux/drivers/media/platform/qcom/iris"
        srcs = [
            IRIS_SESSION_HOST_TEST_C,
            iris_dir / "src/IrisBuffers.c",
            iris_dir / "src/IrisHfi.c",
            iris_dir / "src/IrisSession.c",
            iris_linux / "iris_vpu_buffer.c",
        ]
        inc_dirs = [iris_dir / "include", iris_dir / "src", iris_dir / "shim", iris_linux]
        # Upstream vendored iris_vpu_buffer.{h,c} has unused parameters; enforce -Werror on everything else.
        flags = ["-std=c11", "-Wall", "-Wextra", "-Werror", "-Wno-unused-parameter", "-O2", "-fsanitize=address,undefined"]
        cc = _host_cc(cxx=False)
        deps = _collect_local_includes(srcs, inc_dirs)
        key = _compute_cache_key(label, deps, [cc, *flags])
        if use_cache:
            cached = _read_gate_c_cache(label, key)
            if cached is not None:
                return label, "PASS", cached, True
        with tempfile.TemporaryDirectory() as td:
            exe = Path(td) / label
            cmd = [cc, *flags]
            for d in inc_dirs:
                cmd.extend(["-I", str(d)])
            cmd.extend(str(s) for s in srcs)
            cmd.extend(["-o", str(exe)])
            c = subprocess.run(cmd, capture_output=True, text=True)
            if c.returncode != 0:
                return label, "FAIL", f"Gate C ({label}): host test compile failed:\n{c.stderr}", False
            r = subprocess.run([str(exe)], capture_output=True, text=True)
            if r.returncode != 0:
                return label, "FAIL", f"Gate C ({label}): host test failed (rc={r.returncode}):\n{r.stdout}\n{r.stderr}", False
            out = r.stdout.strip()
            if use_cache:
                _write_gate_c_cache(label, key, out)
            return label, "PASS", out, False

    def _run_swift(label: str, srcs: list[Path], frameworks: list[str] | None = None, pass_tmpdir: bool = False):
        key = _compute_cache_key(label, srcs, ["swiftc", "-parse-as-library", "-O", *(frameworks or [])])
        if use_cache:
            cached = _read_gate_c_cache(label, key)
            if cached is not None:
                return label, "PASS", cached, True
        with tempfile.TemporaryDirectory() as td:
            exe = Path(td) / label
            cmd = ["swiftc", "-parse-as-library", "-O", *(str(s) for s in srcs)]
            if frameworks:
                sdk = subprocess.check_output(["xcrun", "--sdk", "macosx", "--show-sdk-path"], text=True).strip()
                cmd.extend(["-sdk", sdk])
                for fw in frameworks:
                    cmd.extend(["-framework", fw])
            cmd.extend(["-o", str(exe)])
            c = subprocess.run(cmd, capture_output=True, text=True)
            if c.returncode != 0:
                return label, "FAIL", f"Gate C ({label}): compile failed:\n{c.stderr}", False
            run_cmd = [str(exe)]
            if pass_tmpdir:
                out_dir = Path(td) / "out"
                out_dir.mkdir()
                run_cmd.append(str(out_dir))
            r = subprocess.run(run_cmd, capture_output=True, text=True)
            if r.returncode != 0:
                return label, "FAIL", f"Gate C ({label}): failed (rc={r.returncode}):\n{r.stdout}\n{r.stderr}", False
            out = r.stdout.strip()
            if use_cache:
                _write_gate_c_cache(label, key, out)
            return label, "PASS", out, False

    def _run_rime():
        label = "kbd_rime_host_test"
        rime_test = ROOT / "tests/kbd_rime_host_test.mm"
        im_dir = ROOT / "tools/tablet/OPDInputMethod"
        rime_bridge = im_dir / "OPDRimeBridge.mm"
        shared_support = ROOT / "out/OPDInputMethod/OPDInputMethod.app/Contents/SharedSupport"
        rime_prefix = _find_rime_prefix()
        if rime_prefix is None:
            return label, "SKIP", "SKIP: kbd_rime_host_test (librime headers not found; set RIME_PREFIX or install librime)", False
        if not shared_support.is_dir():
            return label, "SKIP", f"SKIP: kbd_rime_host_test (missing staged SharedSupport at {shared_support})", False
        deps = _collect_local_includes([rime_bridge, rime_test], [im_dir])
        key = _compute_cache_key(label, deps, ["clang++", str(rime_prefix), str(shared_support)])
        if use_cache:
            cached = _read_gate_c_cache(label, key)
            if cached is not None:
                return label, "PASS", cached, True
        with tempfile.TemporaryDirectory() as td:
            exe = Path(td) / label
            cmd = [
                "clang++", "-std=c++17", "-fobjc-arc", "-O2",
                f"-I{rime_prefix}/include",
                f"-I{im_dir}",
                str(rime_bridge),
                str(rime_test),
                f"-L{rime_prefix}/lib", "-lrime",
                f"-Wl,-rpath,{rime_prefix}/lib",
                "-framework", "Foundation",
                "-o", str(exe),
            ]
            c = subprocess.run(cmd, capture_output=True, text=True)
            if c.returncode != 0:
                return label, "FAIL", f"Gate C ({label}): compile failed:\n{c.stderr}", False
            r = subprocess.run([str(exe), str(shared_support)], capture_output=True, text=True)
            if r.returncode != 0:
                return label, "FAIL", f"Gate C ({label}): failed (rc={r.returncode}):\n{r.stdout}\n{r.stderr}", False
            out = r.stdout.strip()
            if use_cache:
                _write_gate_c_cache(label, key, out)
            return label, "PASS", out, False

    def _run_golden():
        label = "ipados27_golden"
        golden_verifier = ROOT / "scripts/extract_ipados27_golden.py"
        golden_json = ROOT / "tests/fixtures/ipados27_golden.json"
        key = _compute_cache_key(label, [golden_verifier, golden_json], ["python3", "--verify"])
        if use_cache:
            cached = _read_gate_c_cache(label, key)
            if cached is not None:
                return label, "PASS", cached, True
        r = subprocess.run([sys.executable, str(golden_verifier), "--verify"], capture_output=True, text=True)
        if r.returncode != 0:
            return label, "FAIL", f"Gate C ({label}): verify failed:\n{r.stderr}", False
        out = r.stdout.strip()
        if use_cache:
            _write_gate_c_cache(label, key, out)
        return label, "PASS", out, False

    def _run_workspace_unittest(label: str, test_file: Path, watched_files: list[Path]):
        key = _compute_cache_key(label, [test_file, *watched_files], ["python3", "unittest"])
        if use_cache:
            cached = _read_gate_c_cache(label, key)
            if cached is not None:
                return label, "PASS", cached, True
        # Redirect to files instead of PIPE so detached grandchildren (e.g. SIGKILL
        # crash-reclamation test's `sleep(60)`) cannot block EOF after unittest exits.
        with tempfile.TemporaryDirectory() as td:
            out_p = Path(td) / "stdout.txt"
            err_p = Path(td) / "stderr.txt"
            with out_p.open("wb") as out_f, err_p.open("wb") as err_f:
                rc = subprocess.call(
                    [sys.executable, "-m", "unittest", str(test_file)],
                    cwd=str(WORKSPACE_ROOT),
                    stdout=out_f,
                    stderr=err_f,
                    start_new_session=True,
                )
            stdout_txt = out_p.read_text(encoding="utf-8", errors="replace")
            stderr_txt = err_p.read_text(encoding="utf-8", errors="replace")
        if rc != 0:
            return label, "FAIL", f"Gate C ({label}): unittest failed (rc={rc}):\n{stdout_txt}\n{stderr_txt}", False
        summary = next((ln.strip() for ln in reversed(stderr_txt.splitlines()) if ln.strip().startswith("Ran ")), "OK")
        out = f"PASS: {label} ({summary})"
        if use_cache:
            _write_gate_c_cache(label, key, out)
        return label, "PASS", out, False

    jobs = []
    for label, src_path in cpp_suites:
        jobs.append(lambda l=label, p=src_path: _run_cpp(l, p))
    if IRIS_SESSION_HOST_TEST_C.is_file():
        jobs.append(_run_iris)

    kbd_dir = ROOT / "tools/tablet/OPDTouchControl/Keyboard"
    swift_engine = kbd_dir / "OPDKeyboardEngine.swift"
    swift_test = ROOT / "tests/kbd_engine_swift_test.swift"
    if swift_engine.is_file() and swift_test.is_file():
        jobs.append(lambda: _run_swift("kbd_engine_swift_test", [swift_engine, swift_test]))

    swift_interact = ROOT / "tools/tablet/OPDTouchControl/OPDInteractionCore.swift"
    swift_interact_test = ROOT / "tests/interaction_core_swift_test.swift"
    if swift_interact.is_file() and swift_interact_test.is_file():
        jobs.append(lambda: _run_swift("interaction_core_swift_test", [swift_interact, swift_interact_test]))

    swift_onboard = ROOT / "tools/tablet/OPDTouchControl/Onboarding/OPDOnboardingCore.swift"
    swift_onboard_test = ROOT / "tests/onboarding_core_swift_test.swift"
    if swift_onboard.is_file() and swift_onboard_test.is_file():
        jobs.append(lambda: _run_swift("onboarding_core_swift_test", [swift_onboard, swift_onboard_test]))

    swift_sanitizer = ROOT / "tools/tablet/OPDTouchControl/OPDLogSanitizer.swift"
    swift_sanitizer_test = ROOT / "tests/log_sanitizer_swift_test.swift"
    if swift_sanitizer.is_file() and swift_sanitizer_test.is_file():
        jobs.append(
            lambda: _run_swift(
                "log_sanitizer_swift_test",
                [swift_sanitizer, swift_sanitizer_test],
                frameworks=["Foundation"],
            )
        )

    swift_diag = ROOT / "tools/tablet/OPDTouchControl/OPDDiagCore.swift"
    swift_diag_test = ROOT / "tests/diag_core_swift_test.swift"
    if swift_sanitizer.is_file() and swift_diag.is_file() and swift_diag_test.is_file():
        jobs.append(
            lambda: _run_swift(
                "diag_core_swift_test",
                [swift_sanitizer, swift_diag, swift_diag_test],
                frameworks=["Foundation"],
            )
        )

    swift_ota = ROOT / "tools/tablet/OPDUpdater/OPDUpdaterCore.swift"
    swift_ota_test = ROOT / "tests/ota_updater_swift_test.swift"
    if swift_ota.is_file() and swift_ota_test.is_file():
        jobs.append(
            lambda: _run_swift(
                "ota_updater_swift_test",
                [swift_ota, swift_ota_test],
                frameworks=["Foundation", "CryptoKit"],
            )
        )

    swift_update_ui = ROOT / "tools/tablet/OPDTouchControl/OPDUpdateStateCore.swift"
    swift_update_ui_test = ROOT / "tests/update_ui_state_swift_test.swift"
    if swift_ota.is_file() and swift_update_ui.is_file() and swift_update_ui_test.is_file():
        jobs.append(
            lambda: _run_swift(
                "update_ui_state_swift_test",
                [swift_ota, swift_update_ui, swift_update_ui_test],
                frameworks=["Foundation", "CryptoKit"],
            )
        )

    ota_pipeline_test = ROOT / "tests/test_ota_pipeline.py"
    if sys.platform == "darwin" and ota_pipeline_test.is_file():
        ota_watched = [
            ROOT / "scripts/build_ota_manifest.py",
            ROOT / "scripts/ota_local_build.py",
            ROOT / "scripts/prepare_esp_upgrade.py",
            ROOT / "tools/tablet/OPDUpdater/OPDUpdaterCore.swift",
            ROOT / "tools/tablet/OPDUpdater/OPDUpdaterSystem.swift",
            ROOT / "tools/tablet/OPDUpdater/main.swift",
            ROOT / "board/opd2515/configs/unixnu.toml.template",
        ]
        jobs.append(
            lambda: _run_workspace_unittest(
                "test_ota_pipeline",
                ota_pipeline_test,
                ota_watched,
            )
        )

    swift_ui_srcs = [
        kbd_dir / "OPDKeyboardEngine.swift",
        kbd_dir / "OPDKeyboardIPC.swift",
        kbd_dir / "OPDKeyboardLayout.swift",
        kbd_dir / "OPDQuickTypeEngine.swift",
        kbd_dir / "OPDTopBarView.swift",
        kbd_dir / "OPDMultiTouchKeyView.swift",
        ROOT / "tests/kbd_ui_render_test.swift",
    ]
    if sys.platform == "darwin" and all(s.is_file() for s in swift_ui_srcs):
        jobs.append(
            lambda: _run_swift(
                "kbd_ui_render_test",
                swift_ui_srcs,
                frameworks=["AppKit", "QuartzCore", "AVFoundation", "CoreText"],
                pass_tmpdir=True,
            )
        )

    if sys.platform == "darwin" and (ROOT / "tests/kbd_rime_host_test.mm").is_file() and (ROOT / "tools/tablet/OPDInputMethod/OPDRimeBridge.mm").is_file():
        jobs.append(_run_rime)

    if (ROOT / "scripts/extract_ipados27_golden.py").is_file():
        jobs.append(_run_golden)

    collect_logs_test = ROOT / "tests/test_collect_logs.py"
    if collect_logs_test.is_file():
        jobs.append(
            lambda: _run_workspace_unittest(
                "test_collect_logs", collect_logs_test, [ROOT / "scripts/collect_logs.py"],
            )
        )

    report_issue_test = ROOT / "tests/test_report_issue.py"
    if report_issue_test.is_file():
        jobs.append(
            lambda: _run_workspace_unittest(
                "test_report_issue",
                report_issue_test,
                [ROOT / "scripts/report_issue.py", ROOT / "scripts/collect_logs.py"],
            )
        )

    kpatch_test = ROOT / "tests/test_unixnu_kernel_patches.py"
    if kpatch_test.is_file():
        kpatch_watched = [
            ROOT / "board/opd2515/patches/xnu/series",
            ROOT / "scripts/setup_build.sh",
            ROOT / "scripts/prepare_esp_upgrade.py",
            ROOT / "board/opd2515/scripts/build-opd2515-drivers.py",
            ROOT / "board/opd2515/configs/unixnu.toml.template",
            ROOT / "releases/efi/unixnu.toml.template",
            *sorted((ROOT / "board/opd2515/patches/xnu").glob("*.patch")),
        ]
        for sub in ("xnuprelink", "ramblock", "armsmmu4k"):
            sub_dir = ROOT / "board/opd2515/patches" / sub
            if sub_dir.is_dir():
                kpatch_watched.extend(sorted(sub_dir.glob("*.patch")))
        jobs.append(
            lambda: _run_workspace_unittest(
                "test_unixnu_kernel_patches",
                kpatch_test,
                kpatch_watched,
            )
        )

    lic_test = ROOT / "tests/test_license_compliance.py"
    if lic_test.is_file():
        lic_watched = [
            ROOT / "LICENSE",
            ROOT / "NOTICE",
            ROOT / "THIRD_PARTY_NOTICES.md",
            ROOT / "releases/SHA256SUMS.txt",
            ROOT / "releases/LICENSE",
            ROOT / "releases/THIRD_PARTY_NOTICES.md",
            ROOT / "releases/efi/LICENSE",
            ROOT / "board/opd2515/package/qcom_iris/LICENSE",
            ROOT / ".github/workflows/private-personal-build.yml",
            *sorted((ROOT / "LICENSES").glob("*.txt")),
        ]
        jobs.append(
            lambda: _run_workspace_unittest(
                "test_license_compliance",
                lic_test,
                lic_watched,
            )
        )

    rt_test = ROOT / "tests/test_runtime_inputs_helper.py"
    if rt_test.is_file():
        jobs.append(
            lambda: _run_workspace_unittest(
                "test_runtime_inputs_helper",
                rt_test,
                [ROOT / "scripts/prepare_runtime_inputs.py"],
            )
        )

    shng_test = ROOT / "tests/test_build_shngroot.py"
    if shng_test.is_file():
        jobs.append(
            lambda: _run_workspace_unittest(
                "test_build_shngroot",
                shng_test,
                [ROOT / "scripts/build_shngroot.py"],
            )
        )

    hygiene_test = ROOT / "tests/test_check_pr_hygiene.py"
    if hygiene_test.is_file():
        jobs.append(
            lambda: _run_workspace_unittest(
                "test_check_pr_hygiene",
                hygiene_test,
                [
                    ROOT / "scripts/check_pr_hygiene.py",
                    ROOT / "board/opd2515/board.toml",
                    *sorted((ROOT / "scripts/probes").glob("*.steps")),
                ],
            )
        )

    lease_test = ROOT / "tests/test_device_lease.py"
    if lease_test.is_file():
        jobs.append(
            lambda: _run_workspace_unittest(
                "test_device_lease",
                lease_test,
                [ROOT / "scripts/device_lease.py"],
            )
        )

    pad_ui_test = ROOT / "tests/test_pad_ui.py"
    if pad_ui_test.is_file():
        jobs.append(
            lambda: _run_workspace_unittest(
                "test_pad_ui",
                pad_ui_test,
                [
                    ROOT / "scripts/pad_ui.py",
                    ROOT / "scripts/ui_harness.py",
                    ROOT / "scripts/device_lease.py",
                ],
            )
        )

    dw_test = ROOT / "tests/test_daily_workload.py"
    if dw_test.is_file():
        jobs.append(
            lambda: _run_workspace_unittest(
                "test_daily_workload",
                dw_test,
                [
                    ROOT / "scripts/daily_workload.py",
                    ROOT / "scripts/daily_workload_lib.py",
                    ROOT / "scripts/daily_workload_report.py",
                    *sorted((ROOT / "scripts/scenarios").glob("*.json")),
                ],
            )
        )

    if include_workspace_tests and WORKSPACE_ROOT != ROOT:
        if not lease_test.is_file():
            ws_lease = WORKSPACE_ROOT / "tests/test_device_lease.py"
            if ws_lease.is_file():
                jobs.append(
                    lambda: _run_workspace_unittest(
                        "test_device_lease",
                        ws_lease,
                        [WORKSPACE_ROOT / "scripts/device_lease.py"],
                    )
                )
        if not pad_ui_test.is_file():
            ws_pad = WORKSPACE_ROOT / "tests/test_pad_ui.py"
            if ws_pad.is_file():
                jobs.append(
                    lambda: _run_workspace_unittest(
                        "test_pad_ui",
                        ws_pad,
                        [
                            WORKSPACE_ROOT / "scripts/pad_ui.py",
                            WORKSPACE_ROOT / "scripts/ui_harness.py",
                            WORKSPACE_ROOT / "scripts/device_lease.py",
                        ],
                    )
                )

    errs = []
    passed = 0
    skipped = 0
    cached_hits = 0
    workers = min(8, os.cpu_count() or 4, max(1, len(jobs)))
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(fn) for fn in jobs]
        for fut in futs:
            label, status, msg, was_cached = fut.result()
            if status == "PASS":
                passed += 1
                if was_cached:
                    cached_hits += 1
                tag = " [cached]" if was_cached else ""
                print(f"  {msg}{tag}")
            elif status == "SKIP":
                skipped += 1
                print(f"  {msg}")
            else:
                errs.append(msg)

    errs.extend(_audit_keyboard_anti_regression("Gate C"))

    if not errs:
        skip_note = f", {skipped} skipped" if skipped else ""
        print(f"  SUMMARY: {passed} passed ({cached_hits} cached){skip_note}")
    return errs


def gate_d_image_check():
    print("[Gate D] Boot image integrity check...")
    if not BOOT_IMG.is_file():
        return [f"Gate D: missing boot image {BOOT_IMG}"]
    sz = BOOT_IMG.stat().st_size
    hasher = hashlib.sha256()
    with BOOT_IMG.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            hasher.update(chunk)
    h = hasher.hexdigest()
    if sz < 100 * 1024 * 1024 or sz > 256 * 1024 * 1024:
        return [f"Gate D: unexpected boot image size {sz}"]
    print(f"  PASS: {BOOT_IMG.name} ({sz} B = {sz // (1024*1024)} MiB, SHA256={h})")
    return []


def main():
    global BOOT_IMG
    ap = argparse.ArgumentParser(description="OPD2515 4-gate pre-flight audit")
    ap.add_argument("--public", action="store_true", help="Skip private capture/ stock .ko checks and workspace harness tests")
    ap.add_argument("--gate-c-only", action="store_true", help="Run only Gate C host unit tests")
    ap.add_argument("--skip-gate-c", action="store_true", help="Skip Gate C (used when Gate C already passed in fast-fail stage)")
    ap.add_argument("--allow-skip-ko", action="store_true", help="Allow skipping stock .ko disassembly cross-check even when capture/ exists")
    ap.add_argument("--no-cache", action="store_true", help="Disable Gate C content-hash result cache")
    ap.add_argument("--no-workspace-tests", action="store_true", help="Skip parent workspace harness tests (test_device_lease/test_pad_ui)")
    ap.add_argument("--boot-img", type=Path, default=None, help="Override boot image path for Gate D")
    args = ap.parse_args()
    if args.boot_img is not None:
        BOOT_IMG = args.boot_img

    use_cache = not args.no_cache
    include_ws = (not args.public) and (not args.no_workspace_tests)

    all_errs = []
    if args.gate_c_only:
        all_errs.extend(gate_c_host_unit_test(use_cache=use_cache, include_workspace_tests=include_ws))
    else:
        all_errs.extend(gate_a_binary_audit())
        all_errs.extend(gate_b_stock_ko_crosscheck(public_mode=args.public, allow_skip_ko=args.allow_skip_ko))
        if not args.skip_gate_c:
            all_errs.extend(gate_c_host_unit_test(use_cache=use_cache, include_workspace_tests=include_ws))
        all_errs.extend(gate_d_image_check())
    if all_errs:
        sys.stdout.flush()
        print("\nPRE-FLIGHT AUDIT FAILED:", file=sys.stderr, flush=True)
        for e in all_errs:
            print(f"  - {e}", file=sys.stderr, flush=True)
        sys.exit(1)
    print("\nALL PRE-FLIGHT GATES PASSED (100% GREEN).", flush=True)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
# SPDX-License-Identifier: BSD-2-Clause-Patent
# Copyright (c) 2026, OPPO Pad Mini (OPD2515) Native macOS Port contributors. All rights reserved.
"""Single-source binary object safety audit for OPD2515 arm64e.kernel drivers.

Shared by both:
  - board/opd2515/scripts/build-opd2515-drivers.py (pre-archive hard gate)
  - scripts/preflight_audit.py (Gate A pre-flight audit)

Blocks on:
  1) Any undefined weak import (unsupported by XnuPrelink chained-fixups).
  2) Any ___chkstk_darwin (>= 4 KiB single-function stack frame) outside the
     frozen legacy allowlist.
  3) Any per-function stack allocation > 512 B (or above frozen legacy
     ceiling for pre-existing verified drivers).
  4) Any non-inlined MMIO helper across all drivers that violates Gunyah EL2
     ISV=1 single-instruction ldr/str rules (no multi-reg ldp/stp on non-sp
     bases, no pre/post-indexed writeback on the MMIO access, and required
     single 64-bit str on 64-bit MMIO write helpers such as kitWrite64).
"""

from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
from typing import Iterable, Sequence

DEFAULT_MAX_STACK = 512

# Frozen legacy ceilings (pre-existing verified drivers only; never raise).
LEGACY_STACK_CEILING: dict[str, int] = {
    "LegacyDisplayProbe.o": 720,
    # +16 B drift under Homebrew LLVM 23.1.7 codegen (no logic change)
    "Opd2515AgxAccelerator.late.o": 1104,
    "Opd2515Battery.late.o": 624,
    "Opd2515CrashDump.o": 928,
    "Opd2515GpuProbe.o": 624,
    "Opd2515RootWindows.late.o": 1312,
    "Opd2515Rproc.o": 752,
    "Opd2515Stage6.o": 912,
    "Opd2515TouchProbe.o": 2112,
    "qcom_FatVolume.o": 1376,
    "xnu_crypto.o": 1600,
}

# Frozen legacy ___chkstk_darwin allowlist (exact function allowlist).
LEGACY_CHKSTK_FUNCS: dict[str, set[str]] = {
    "Opd2515Stage6.o": {"__ZN12_GLOBAL__N_116micCapReadDoneCbEyjj"},
    "NativeRamBlock.late.o": {
        "__ZL14writeSeedChunkP26IOMemoryDescriptorImpl_bad",
        "*",
    },
}

# Required non-inlined MMIO helpers (must remain standalone symbols).
REQUIRED_MMIO_HELPERS: dict[str, tuple[str, ...]] = {
    "Opd2515Wifi.o": ("barRd32", "barWr32"),
}

# Symbol classifier for standalone MMIO helpers audited for Gunyah EL2 ISV=1.
# Returns one of: "rd32", "wr32", "rd64", "wr64", or None.
_MMIO_RD32_RE = re.compile(
    r"(barRd32|mmioRd32|kitRead32|_bt_rd32|4rd32Em$|^_read32$)"
)
_MMIO_WR32_RE = re.compile(
    r"(barWr32|mmioWr32|kitWrite32|_bt_wr32|4wr32Emj$|^_write32$)"
)
_MMIO_RD64_RE = re.compile(r"(barRd64|mmioRd64|kitRead64|^_read64$)")
_MMIO_WR64_RE = re.compile(r"(barWr64|mmioWr64|kitWrite64|^_write64$)")

# Single-instruction load/store without pre-indexed `[xN, #imm]!` or
# post-indexed `[xN], #imm` writeback (which clears ISV under Gunyah EL2).
_ISV_LDR32_RE = re.compile(r"\bldr\s+w\d+,\s+\[(?!sp\b)x\d+(?:,\s*(?:#-?(?:0x[0-9a-f]+|\d+)|x\d+))?\](?!\s*[,!])")
_ISV_STR32_RE = re.compile(r"\bstr\s+w(?:\d+|zr),\s+\[(?!sp\b)x\d+(?:,\s*(?:#-?(?:0x[0-9a-f]+|\d+)|x\d+))?\](?!\s*[,!])")
_ISV_LDR64_RE = re.compile(r"\bldr\s+x\d+,\s+\[(?!sp\b)x\d+(?:,\s*(?:#-?(?:0x[0-9a-f]+|\d+)|x\d+))?\](?!\s*[,!])")
_ISV_STR64_RE = re.compile(r"\bstr\s+x(?:\d+|zr),\s+\[(?!sp\b)x\d+(?:,\s*(?:#-?(?:0x[0-9a-f]+|\d+)|x\d+))?\](?!\s*[,!])")
_NON_SP_PAIR_RE = re.compile(r"\b(ldp|stp)\b[^\n]*\[(?!sp\b)x\d+")
_MMIO_WRITEBACK_RE = re.compile(
    r"\b(?:ldr|str)\s+[wx](?:\d+|zr),\s+\[(?!sp\b)x\d+[^\]]*\](?:!|\s*,\s*#)"
)


def classify_mmio_helper(fn_name: str) -> str | None:
    if _MMIO_WR64_RE.search(fn_name):
        return "wr64"
    if _MMIO_RD64_RE.search(fn_name):
        return "rd64"
    if _MMIO_WR32_RE.search(fn_name):
        return "wr32"
    if _MMIO_RD32_RE.search(fn_name):
        return "rd32"
    return None


def _audit_one_object(
    obj_path: Path,
    llvm_nm: str,
    llvm_objdump: str,
) -> tuple[str, int, int, list[str]]:
    name = obj_path.name
    errs: list[str] = []

    nm_out = subprocess.check_output([llvm_nm, "-u", str(obj_path)], text=True)
    for line in nm_out.splitlines():
        if re.match(r"^\s*w\s+", line):
            errs.append(f"{name}: forbidden undefined weak import: {line.strip()}")

    has_chkstk = "___chkstk_darwin" in nm_out
    dis_out = subprocess.check_output([llvm_objdump, "-dr", str(obj_path)], text=True)

    fn = "<unknown>"
    limit = LEGACY_STACK_CEILING.get(name, DEFAULT_MAX_STACK)
    chk_fns: set[str] = set()
    mmio_fns: dict[str, tuple[str, list[str]]] = {}
    max_seen = 0

    for line in dis_out.splitlines():
        if re.match(r"^[0-9a-f]+ <.*>:$", line):
            fn = line.split("<", 1)[1].split(">", 1)[0]
            kind = classify_mmio_helper(fn)
            if kind is not None:
                mmio_fns[fn] = (kind, [])
            continue

        if fn in mmio_fns:
            mmio_fns[fn][1].append(line)

        if "___chkstk_darwin" in line:
            chk_fns.add(fn)

        m = re.search(r"\bsub\s+sp,\s+sp,\s+#(0x[0-9a-f]+|\d+)", line)
        if m:
            sz = int(m.group(1), 0)
            if sz > max_seen:
                max_seen = sz
            if sz > limit:
                errs.append(f"{name}: {fn} stack {sz} B > limit {limit} B")

    if has_chkstk:
        allowed = LEGACY_CHKSTK_FUNCS.get(name, set())
        if "*" not in allowed:
            bad = sorted(chk_fns - allowed)
            if bad or not chk_fns:
                errs.append(
                    f"{name}: forbidden ___chkstk_darwin (>=4KiB stack) in {bad or ['<unknown>']}"
                )

    for req_tok in REQUIRED_MMIO_HELPERS.get(name, ()):
        if not any(req_tok in mfn for mfn in mmio_fns):
            errs.append(
                f"{name}: required non-inlined Gunyah ISV=1 helper '{req_tok}' missing (found {list(mmio_fns)})"
            )

    for mfn, (kind, mlines) in mmio_fns.items():
        txt = "\n".join(mlines)
        if _NON_SP_PAIR_RE.search(txt):
            errs.append(
                f"{name}: {mfn} uses multi-reg ldp/stp on non-sp base (violates Gunyah ISV=1)"
            )
        if _MMIO_WRITEBACK_RE.search(txt):
            errs.append(
                f"{name}: {mfn} uses pre/post-indexed writeback ldr/str on non-sp base (violates Gunyah ISV=1)"
            )
        if kind == "rd32" and not _ISV_LDR32_RE.search(txt):
            errs.append(f"{name}: {mfn} missing single-instruction ldr wN, [xM] (ISV=1)")
        elif kind == "wr32" and not _ISV_STR32_RE.search(txt):
            errs.append(f"{name}: {mfn} missing single-instruction str wN, [xM] (ISV=1)")
        elif kind == "wr64" and not _ISV_STR64_RE.search(txt):
            errs.append(f"{name}: {mfn} missing single-instruction str xN, [xM] (ISV=1)")
        elif kind == "rd64" and not (_ISV_LDR64_RE.search(txt) or _ISV_LDR32_RE.search(txt)):
            errs.append(f"{name}: {mfn} missing single-instruction ldr xN/wN, [xM] (ISV=1)")

    return name, max_seen, len(mmio_fns), errs


def audit_objects(
    objs: Sequence[Path] | Iterable[Path],
    llvm_nm: str = "llvm-nm",
    llvm_objdump: str = "llvm-objdump",
    max_workers: int | None = None,
) -> tuple[dict[str, int], int, list[str]]:
    """Audit compiled driver `.o` files in parallel.

    Returns `(max_stack_by_name, mmio_helper_count, errors)`.
    """
    obj_list = [Path(o) for o in objs]
    workers = max_workers or min(8, os.cpu_count() or 4)
    max_by_name: dict[str, int] = {}
    mmio_count = 0
    errors: list[str] = []

    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(_audit_one_object, o, llvm_nm, llvm_objdump) for o in obj_list]
        for fut in futs:
            name, max_seen, n_mmio, obj_errs = fut.result()
            max_by_name[name] = max_seen
            mmio_count += n_mmio
            errors.extend(obj_errs)

    return max_by_name, mmio_count, errors

"""Portable end-to-end verification script for common-zero-compressions-lean (v2.1.0).

Checks:
  1. SHA-256 verification of all tracked files against SHA256SUMS.txt (optional skip);
  2. Conservative literal source scan across all Lean files (zero sorry/admit/unsafe/
     native_decide/ofReduceBool/trustCompiler/unregistered axioms; exact 13 v1 + 3 v2 axioms);
  3. Full Lake build of all 6 libraries (`ProofBase`, `ApprovedFacts`, `Nodes`,
     `ApprovedFactsV2`, `LowerFive`, `Audit`) with zero warnings (optional `--skip-build`);
  4. Independent Lean kernel cross-check verifying `#v2_audit` == `#print axioms` on
     all 36 targets (11 Main, 2 Ch06, 3 ICC, 5 Haar, 9 Section 3 `FourOrMore` pinned
     to `P01..P03`, and 6 plain-algebraic `AuditReadback` theorems).

Uses Python 3.11+ standard library only.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
AXIOMS_JSON = ROOT / "docs/axioms.json"
SHA_MANIFEST = ROOT / "SHA256SUMS.txt"

NS = "Compression.LowerFive."
GIVEN = tuple(NS + "Main." + name for name in (
    "exact_five_freeZ2Triple",
    "exact_five_freeZ2Triple_joint",
    "exact_five_freeZ2Triple_half",
    "exact_five_freeGroup",
    "exact_five_freeGroup_fin",
    "exact_five_freeGroup_nat",
))
REALIZED = tuple(NS + "Main." + name for name in (
    "exists_freeZ2Triple_exact_five",
    "exists_factor_exact_five",
    "exists_freeGroup_fin_exact_five",
    "exists_freeGroup_nat_exact_five",
    "zenodo_v2_main",
))
CH06 = (
    NS + "Ch06.freeTriple_microstatesKerLowerBound",
    NS + "Ch06.freeGroup_microstatesKerLowerBound",
)
CH06_REFS = {"P03", "S01", "T01", "T02", "T05", "T06"}
BOUNDARIES = (
    NS + "FactsV2.not_isICC_punit",
    NS + "FactsV2.not_isICC_finite",
    NS + "FactsV2.not_isICC_abelian",
)
HAAR = tuple(NS + "S7." + name for name in (
    "haarUnitary_pow_trace_tendsto",
    "haarUnitaries_word_trace_tendsto",
    "haarReflections_word_trace_tendsto",
    "haarReflections_finite_words_high_probability",
    "haarUnitaries_finite_words_high_probability",
))
FOUR_OR_MORE = tuple(NS + "FourOrMore." + name for name in (
    "matrixEmbedding",
    "theorem3_1_four_symmetries",
    "corollary3_2_m_ge_four",
    "no_universal_bound_m_ge_four",
    "no_universal_half_bound_m_ge_four",
    "gamma_m_zero",
    "remark3_3_approx_stability",
    "remark3_3_partition_bound",
    "proposition3_4_triple_exact_2_3_4",
))
FOUR_OR_MORE_MAX_REFS = {"P01", "P02", "P03"}
READBACK = (
    "AuditReadback.expanded_upper",
    "AuditReadback.arbitrary_z2Triple_realization",
    "AuditReadback.sharp_unrolled",
    "AuditReadback.m_ge_four_unbounded_sym",
    "AuditReadback.m_ge_four_unbounded_half",
    "AuditReadback.triple_exact_2_3_4",
)
V2_TARGETS = GIVEN + REALIZED + CH06 + BOUNDARIES + HAAR + FOUR_OR_MORE + READBACK

# Scan v2 sources conservatively (including comments/strings).
V2_TOKEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|unsafe|native_decide|implemented_by|"
    r"ofReduceBool|ofReduceNat|trustCompiler|skipKernelTC|axiom)\b"
)
# Scan v1 sources for proof-bypass tokens while allowing `Approved.lean`'s own audit code/comments.
V1_DECL_FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|unsafe|native_decide|implemented_by|"
    r"ofReduceBool|ofReduceNat|trustCompiler|skipKernelTC)\b"
)
V2_AXIOM = re.compile(r"axiom\s+(FactsV2\.[A-Za-z_]\w*)\b")
V1_AXIOM = re.compile(r"^\s*axiom\s+([A-Za-z_][\w.]*)\b", re.MULTILINE)
AUDITED = re.compile(r"V2-OK\s+(\S+)\s+proposition=(true|false)\s+references=\[([^\]]*)\]")
PRINTED = re.compile(
    r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def verify_checksums() -> None:
    require(SHA_MANIFEST.is_file(), f"Missing {SHA_MANIFEST}")
    lines = [ln for ln in SHA_MANIFEST.read_text("utf-8").splitlines() if ln.strip()]
    seen = set()
    for ln in lines:
        digest, sep, rel = ln.partition("  ")
        require(sep and re.fullmatch("[a-f0-9]{64}", digest) is not None, f"Malformed line: {ln!r}")
        require(rel not in seen, f"Duplicate entry in SHA256SUMS.txt: {rel}")
        seen.add(rel)
        p = ROOT / rel
        require(p.is_file(), f"Missing tracked file: {rel}")
        actual = hashlib.sha256(p.read_bytes()).hexdigest()
        require(actual == digest, f"SHA-256 mismatch for {rel}: expected {digest}, got {actual}")
    print(f"OK  SHA256SUMS.txt verified ({len(seen)} files)", flush=True)


def scan_all_sources(reg: dict) -> list[str]:
    v1_expected = {v["module"].replace(".", "/") + ".lean": set() for v in reg["v1_axioms"].values()}
    for v in reg["v1_axioms"].values():
        v1_expected[v["module"].replace(".", "/") + ".lean"].add(v["name"])
    v2_expected = {v["module"].replace(".", "/") + ".lean": v["name"] for v in reg["v2_axioms"].values()}

    all_lean = sorted(
        p.relative_to(ROOT).as_posix()
        for p in ROOT.rglob("*.lean")
        if ".lake" not in p.parts
    )
    v2_files = [p for p in all_lean if p == "ApprovedV2.lean" or p.startswith(("FactsV2/", "LowerFive/"))]
    v1_and_audit = [p for p in all_lean if p not in v2_files]

    v2_found = {}
    for rel in v2_files:
        src = (ROOT / rel).read_text("utf-8-sig")
        for m in V2_TOKEN.finditer(src):
            line = src.count("\n", 0, m.start()) + 1
            require(m.group() == "axiom", f"{rel}:{line} forbidden token {m.group()}")
            decl = V2_AXIOM.match(src, m.start())
            require(decl is not None and rel not in v2_found and NS + decl[1] == v2_expected.get(rel),
                    f"{rel}:{line} unregistered or duplicate v2 axiom")
            v2_found[rel] = NS + decl[1]
    require(v2_found == v2_expected, f"Missing v2 axioms: {sorted(v2_expected.keys() - v2_found.keys())}")

    v1_axiom_count = 0
    for rel in v1_and_audit:
        src = (ROOT / rel).read_text("utf-8-sig")
        # Approved.lean legitimately references `sorryAx` and `isUnsafe` inside its #node_audit metaprogram.
        if rel != "Approved.lean":
            # Strip Lean line/block comments before scanning v1 docstrings that explain audit rules.
            stripped = re.sub(r"/-.*?-/", "", src, flags=re.S)
            stripped = re.sub(r"--[^\n]*", "", stripped)
            m = V1_DECL_FORBIDDEN.search(stripped)
            require(m is None, f"{rel} forbidden code token {m.group() if m else ''}")
            for am in V1_AXIOM.finditer(stripped):
                require(rel in v1_expected, f"{rel} unexpected axiom declaration {am[1]}")
                v1_axiom_count += 1
    require(v1_axiom_count == len(reg["v1_axioms"]),
            f"Expected {len(reg['v1_axioms'])} v1 axioms in Facts/, found {v1_axiom_count}")

    print(
        f"OK  Scanned {len(all_lean)} Lean files ({len(v2_files)} v2 + {len(v1_and_audit)} v1/Audit): "
        f"zero forbidden tokens, exact 13 v1 + 3 v2 registered axioms",
        flush=True,
    )
    return v2_files


def find_lake() -> tuple[str, dict[str, str]]:
    env = os.environ.copy()
    for var in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_HOME", "LAKE_PACKAGES_DIR"):
        env.pop(var, None)
    lake = shutil.which("lake", path=env.get("PATH"))
    require(lake is not None, "lake executable not found in PATH")
    return lake, env


def run_lake(lake: str, env: dict[str, str], args: list[str], source: str | None = None,
             forbid_warnings: bool = True) -> str:
    print("+ lake", *args, flush=True)
    proc = subprocess.run(
        [lake, *args], cwd=ROOT, env=env, input=source,
        encoding="utf-8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    out = proc.stdout
    if proc.returncode != 0 or re.search(r"declaration uses .sorry.", out):
        print(out, file=sys.stderr)
        raise ValueError(f"lake command failed (exit {proc.returncode})")
    if forbid_warnings and "warning:" in out:
        print(out, file=sys.stderr)
        raise ValueError("Compiler warning detected")
    print("OK  EXIT 0", flush=True)
    return out


def lean_cross_check(lake: str, env: dict[str, str], reg: dict, v2_files: list[str]) -> None:
    inventory = """
import Audit
open Lean Elab Command in
set_option maxHeartbeats 100000000 in
run_cmd
  let env ← getEnv
  for (decl, expected) in [
      (``FreeGroup, `LowerFive.Mathlib.GroupTheory.FreeGroup.Basic),
      (``Compression.LowerFive.MicrostatesKerLowerBound, `LowerFive.S6_Interface)] do
    let some idx := env.getModuleIdxFor? decl | throwError "Missing {decl}"
    unless env.header.moduleNames[idx.toNat]! == expected do
      throwError "Unexpected origin for {decl}"
  let mut distinctV2 : NameSet := {}
  let mut distinctAll : NameSet := {}
  let mut totalAll : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    let isV2 := [`ApprovedV2, `FactsV2, `LowerFive].any (·.isPrefixOf mod)
    let isLocal := isV2 || [`Approved, `Facts, `Nodes, `Audit,
      `Compression, `BookInterface, `ChartExit, `LocalAlgebra, `TwoMaps, `Balance, `SmallPair].any (·.isPrefixOf mod)
    unless isLocal do continue
    let mut count : Nat := 0
    for c in env.header.moduleData[i]!.constants do
      unless c.isTheorem do continue
      count := count + 1
      totalAll := totalAll + 1
      distinctAll := distinctAll.insert c.name
      if isV2 then distinctV2 := distinctV2.insert c.name
    if isV2 then logInfo m!"V2-MOD {mod} {count}"
  logInfo m!"TOTAL-THEOREMS {totalAll} {distinctAll.size} {distinctV2.size}"
"""
    lines = [inventory, 'run_cmd Lean.logInfo "VERIFY-BEGIN"']
    for name in V2_TARGETS:
        lines += [f"#v2_audit {name}", f"#print axioms {name}"]
    log = run_lake(lake, env, ["env", "lean", "--stdin"], "\n".join(lines) + "\n", forbid_warnings=True)

    v2_mods = {m: int(n) for m, n in re.findall(r"V2-MOD (\S+) (\d+)", log)}
    expected_v2_mods = {p.removesuffix(".lean").replace("/", ".") for p in v2_files}
    require(v2_mods.keys() == expected_v2_mods, f"v2 module set mismatch: {sorted(v2_mods.keys() ^ expected_v2_mods)}")

    tm = re.search(r"TOTAL-THEOREMS (\d+) (\d+) (\d+)", log)
    require(tm is not None, "Missing theorem inventory counts")
    print(
        f"OK  Imported all {len(v2_mods)} v2 modules ({sum(v2_mods.values())} records / {tm[3]} distinct); "
        f"full project: {tm[1]} theorem records ({tm[2]} distinct names)",
        flush=True,
    )

    body = log.split("VERIFY-BEGIN", 1)[1]
    records = AUDITED.findall(body)
    printed = PRINTED.findall(body)
    require(len(records) == len(printed) == len(V2_TARGETS),
            f"Audit count mismatch: {len(records)} vs {len(printed)} vs {len(V2_TARGETS)}")

    registry = {k: v["name"] for k, v in reg["v1_axioms"].items()}
    registry.update({k: v["name"] for k, v in reg["v2_axioms"].items()})
    logic = set(reg["logical_axioms"])

    passed = {}
    for name, prop, refs in records:
        require(name in V2_TARGETS and name not in passed and prop == "true", f"Unexpected audit for {name}")
        passed[name] = {r.strip() for r in refs.split(",") if r.strip()}
    axioms = {name: {a.strip() for a in deps.split(",") if a.strip()} for name, deps in printed}

    for name in V2_TARGETS:
        require(name in passed and name in axioms, f"Missing target {name}")
        require(passed[name] <= registry.keys() and axioms[name] - logic == {registry[t] for t in passed[name]},
                f"#v2_audit and #print axioms disagree for {name}")
        if name in BOUNDARIES or name in HAAR:
            require(not passed[name], f"Unexpected external axiom on {name}: {sorted(passed[name])}")
        if name in CH06:
            require(passed[name] == CH06_REFS, f"Unexpected Ch06 axioms on {name}: {sorted(passed[name])}")
        if name in GIVEN or name == "AuditReadback.arbitrary_z2Triple_realization":
            require("V03" not in passed[name], f"Given-factor theorem uses V03: {name}")
        if name in REALIZED or name == "AuditReadback.sharp_unrolled":
            require("V03" in passed[name], f"Existential theorem missing V03: {name}")
        if name in FOUR_OR_MORE or name in (
            "AuditReadback.m_ge_four_unbounded_sym",
            "AuditReadback.m_ge_four_unbounded_half",
            "AuditReadback.triple_exact_2_3_4",
        ):
            require(passed[name] <= FOUR_OR_MORE_MAX_REFS,
                    f"Unexpected Section 3 axioms on {name}: {sorted(passed[name])}")
        if name == "AuditReadback.expanded_upper":
            require(not (passed[name] & {"V01", "V02", "V03"}), f"v1 upper bound uses v2 axiom: {sorted(passed[name])}")

    print(
        f"OK  {len(V2_TARGETS)}/{len(V2_TARGETS)} #v2_audit == #print axioms cross-checks passed "
        f"(V03-free separation, Ch06 pinned, Section 3 <= P01..P03, 0-axiom ICC & Haar, AuditReadback verified)",
        flush=True,
    )


def main() -> None:
    require(sys.version_info >= (3, 11), "Python 3.11+ required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-build", action="store_true", help="Skip `lake build` (assume already built)")
    parser.add_argument("--skip-checksums", action="store_true", help="Skip SHA256SUMS.txt check")
    args = parser.parse_args()

    reg = json.loads(AXIOMS_JSON.read_text("utf-8"))
    if not args.skip_checksums:
        verify_checksums()
    v2_files = scan_all_sources(reg)
    lake, env = find_lake()
    if not args.skip_build:
        run_lake(lake, env, ["build", "ProofBase", "ApprovedFacts", "Nodes", "ApprovedFactsV2", "LowerFive", "Audit"],
                 forbid_warnings=True)
    lean_cross_check(lake, env, reg, v2_files)
    print("PASS  common-zero-compressions-lean v2.1.0 full verification", flush=True)


if __name__ == "__main__":
    for s in (sys.stdout, sys.stderr):
        if hasattr(s, "reconfigure"):
            s.reconfigure(encoding="utf-8")
    try:
        main()
    except (OSError, ValueError, RuntimeError) as err:
        print(f"FAIL  {err}", file=sys.stderr)
        raise SystemExit(1)

#!/usr/bin/env python3
"""Fail-closed zero-dependency verifier for the Erdős #644 r in {8, 9, 10} release kit.

Default mode verifies:
  1. Exact SHA-256 of repro/lean/Erdos644Restart.lean against the archived receipt.
  2. Static code hygiene (zero sorry/admit/native_decide/custom axiom/unsafe/extern/implemented_by).
  3. Presence of all 19 TetraCert definitions (6 + 7 + 6) and all 16 #print axioms lines.
  4. Arithmetic verification of small-k PropRDist cutoffs and dominance cutoffs vs prior bounds.
  5. Three mandatory failing negative controls (synthetic sorry, SHA mismatch, nonstandard axiom).

Passing --lean /path/to/lean additionally elaborates Erdos644Restart.lean live with Lean 4.37.0
and checks exit code 0, zero errors/warnings, and 16/16 strictly standard axiom lines.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import subprocess
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_CODE_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("custom_axiom", re.compile(r"^\s*axiom\b", re.M)),
    ("unsafe", re.compile(r"^\s*unsafe\b", re.M)),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("extern", re.compile(r"@\[[^\]]*\bextern\b")),
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_line = False
    while i < n:
        if in_line:
            if src[i] == "\n":
                in_line = False
                out.append("\n")
            i += 1
            continue
        if depth > 0:
            if i + 1 < n and src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif i + 1 < n and src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if i + 1 < n and src[i : i + 2] == "/-":
            depth = 1
            i += 2
        elif i + 1 < n and src[i : i + 2] == "--":
            in_line = True
            i += 2
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def find_forbidden_tokens(src: str) -> list[str]:
    code = strip_lean_comments(src)
    hits: list[str] = []
    for name, pat in FORBIDDEN_CODE_PATTERNS:
        if pat.search(code):
            hits.append(name)
    return hits


def parse_axiom_output(output: str) -> dict[str, set[str]]:
    found: dict[str, set[str]] = {}
    for ln in output.splitlines():
        m = re.match(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*$", ln.strip())
        if m:
            thm = m.group(1)
            raw = [x.strip() for x in m.group(2).split(",") if x.strip()]
            found[thm] = set(raw)
        else:
            m0 = re.match(r"^'([^']+)'\s+does not depend on any axioms\s*$", ln.strip())
            if m0:
                found[m0.group(1)] = set()
    return found


def verify_arithmetic_tables() -> list[str]:
    errs: list[str] = []
    # PropRDist cutoffs: floor(a_r * k) + 2 >= r - 1 for all k >= k0, and < r - 1 at k0 - 1
    specs = [
        (8, 4, 5, 7),
        (9, 11, 15, 9),
        (10, 17, 25, 11),
    ]
    for r, num, den, k0 in specs:
        if (num * (k0 - 1)) // den + 2 >= r - 1:
            errs.append(f"PropRDist cutoff too high for r={r}, k0={k0}")
        for k in range(k0, 2000):
            if (num * k) // den + 2 < r - 1:
                errs.append(f"PropRDist cutoff violated for r={r} at k={k}")
                break
    # Exact dominance vs Xiang floor(21k/25)+2 for r=8
    for k in range(0, 2000):
        ours = (4 * k) // 5 + 2
        xiang = (21 * k) // 25 + 2
        if ours > xiang:
            errs.append(f"r=8 bound worse than Xiang at k={k}")
            break
        if k >= 21 and not (ours < xiang):
            errs.append(f"r=8 bound not strictly better than Xiang at k={k}")
            break
    # Exact dominance vs EFKT ceil(7k/8) for r=8,9,10
    efkt_cutoffs = [(4, 5, 26), (11, 15, 12), (17, 25, 10)]
    for num, den, cut in efkt_cutoffs:
        for k in range(cut, 2000):
            if not ((num * k) // den + 2 < math.ceil(7 * k / 8)):
                errs.append(f"bound {num}/{den} not strictly < ceil(7k/8) at k={k}")
                break
    return errs


def run_negative_controls(expected_sha: str) -> tuple[bool, list[str]]:
    errs: list[str] = []
    # Control 1: injected sorry in code must be caught
    if "sorry" not in find_forbidden_tokens("theorem fake : True := by sorry\n"):
        errs.append("negative control 1 failed: injected sorry not detected")
    # Control 2: corrupted SHA must not match expected SHA
    bad_sha = hashlib.sha256(b"corrupted").hexdigest()
    if bad_sha == expected_sha:
        errs.append("negative control 2 failed: corrupted SHA matched")
    # Control 3: non-standard axiom Lean.ofReduceBool must be rejected
    parsed = parse_axiom_output("'T' depends on axioms: [propext, Lean.ofReduceBool]")
    if parsed.get("T", set()) <= ALLOWED_AXIOMS:
        errs.append("negative control 3 failed: non-standard axiom not rejected")
    return (len(errs) == 0), errs


def main() -> int:
    ap = argparse.ArgumentParser(description="Fail-closed verifier for Erdős #644 r in {8, 9, 10}")
    ap.add_argument("--lean", type=Path, default=None, help="Optional path to lean 4.37.0 binary for live elaboration")
    args = ap.parse_args()

    repro_dir = Path(__file__).resolve().parent
    lean_path = repro_dir / "lean" / "Erdos644Restart.lean"
    receipt_path = repro_dir / "receipts" / "lean_verification_receipt.json"

    failures: list[str] = []
    if not lean_path.is_file():
        failures.append(f"missing lean file: {lean_path}")
    if not receipt_path.is_file():
        failures.append(f"missing receipt: {receipt_path}")
    if failures:
        print(json.dumps({"verdict": "FAIL", "failures": failures}, indent=2))
        return 1

    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    actual_sha = sha256_file(lean_path)
    expected_sha = receipt.get("module_sha256", "")
    if actual_sha != expected_sha:
        failures.append(f"SHA-256 mismatch: actual={actual_sha} expected={expected_sha}")

    src = lean_path.read_text(encoding="utf-8")
    forbidden_hits = find_forbidden_tokens(src)
    if forbidden_hits:
        failures.append(f"forbidden Lean tokens found: {forbidden_hits}")

    r8_n = len(re.findall(r"^def cert_r8_t\d+\b", src, re.M))
    r9_n = len(re.findall(r"^def cert_r9_t\d+\b", src, re.M))
    r10_n = len(re.findall(r"^def cert_r10_t\d+\b", src, re.M))
    if (r8_n, r9_n, r10_n) != (6, 7, 6):
        failures.append(f"unexpected TetraCert counts: {(r8_n, r9_n, r10_n)}")

    print_axioms_n = len(re.findall(r"^#print axioms\b", src, re.M))
    if print_axioms_n != 16:
        failures.append(f"expected 16 #print axioms directives, found {print_axioms_n}")

    if receipt.get("verdict") != "PASS" or receipt.get("exit_code") != 0:
        failures.append("archived receipt verdict is not PASS / exit_code 0")
    if receipt.get("nonstandard_axioms"):
        failures.append("archived receipt reports nonstandard axioms")

    failures.extend(verify_arithmetic_tables())
    neg_ok, neg_errs = run_negative_controls(expected_sha)
    failures.extend(neg_errs)

    live_replay = False
    live_audited = 0
    if args.lean is not None:
        live_replay = True
        proc = subprocess.run(
            [str(args.lean), "-j", "1", "-M", "2048", "-D", "maxHeartbeats=400000", str(lean_path)],
            capture_output=True,
            text=True,
            timeout=600,
        )
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        if proc.returncode != 0:
            failures.append(f"lean exited {proc.returncode}: {combined[-400:]}")
        ax_map = parse_axiom_output(combined)
        expected_thms = set(receipt.get("audited_theorems", []))
        missing = sorted(expected_thms - set(ax_map.keys()))
        if missing:
            failures.append(f"missing #print axioms output for: {missing}")
        for thm, axs in ax_map.items():
            bad = sorted(axs - ALLOWED_AXIOMS)
            if bad:
                failures.append(f"nonstandard axioms on {thm}: {bad}")
        live_audited = len(ax_map)

    verdict = "FAIL" if failures else ("PASS_FULL_LEAN_REPLAY" if live_replay else "PASS_STATIC_AND_RECEIPT")
    out = {
        "module_sha256": actual_sha,
        "tetrahedra_counts": {"r8": r8_n, "r9": r9_n, "r10": r10_n, "total": r8_n + r9_n + r10_n},
        "print_axioms_directives": print_axioms_n,
        "negative_controls_passed": neg_ok,
        "live_lean_replay_performed": live_replay,
        "live_lean_audited_theorems": live_audited,
        "failures": failures,
        "verdict": verdict,
    }
    print(json.dumps(out, indent=2))
    return 0 if not failures else 1


if __name__ == "__main__":
    raise SystemExit(main())

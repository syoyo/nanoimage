#!/usr/bin/env python3
"""Assurance gate for the nanoimage Lean formalization.

Checks, in order:

1. No `sorry`, `admit`, `native_decide`, `axiom`, or `constant` declarations in
   `formal/NANO/**/*.lean` (comments and string literals are stripped first).
2. Every theorem in `formal/tools/top_theorems.txt` appears in
   `formal/NANO/C/Proofs/Audit.lean` as `#print axioms <name>`.
3. Elaborating the audit module prints an axiom set for every manifest theorem,
   and every set is a subset of `{propext, Classical.choice, Quot.sound}`.
   `sorryAx`, `Lean.ofReduceBool`, and `Lean.trustCompiler` are always rejected.

Usage:
    python3 formal/tools/gate.py             # all checks
    python3 formal/tools/gate.py --static    # checks 1-2 only (fast)

Exit code 0 on success, 1 on any violation.
"""

from __future__ import annotations

import argparse
import re
import subprocess
import sys
from pathlib import Path

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_TOKENS = ("sorry", "admit", "native_decide")
FORBIDDEN_DECLS = re.compile(r"(?m)^[ \t]*(?:private[ \t]+|protected[ \t]+|noncomputable[ \t]+)?(axiom|constant)[ \t]+([A-Za-z_][A-Za-z0-9_'.]*)")

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / "formal"
MANIFEST = FORMAL / "tools" / "top_theorems.txt"
AUDIT = FORMAL / "NANO" / "C" / "Proofs" / "Audit.lean"


def strip_comments_and_strings(src: str) -> str:
    """Remove nested block comments, line comments, and string literals.

    Char literals are left alone (Lean's `'` is also the identifier prime), so
    the scan can only over-report, never silently hide a keyword inside code.
    """
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src.startswith("/-", i):
                depth += 1
                i += 2
            elif src.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
            continue
        if in_str:
            ch = src[i]
            if ch == "\\" and i + 1 < n:
                i += 2
            else:
                if ch == '"':
                    in_str = False
                i += 1
            continue
        if src.startswith("/-", i):
            depth = 1
            i += 2
        elif src.startswith("--", i):
            nl = src.find("\n", i)
            i = n if nl < 0 else nl
        elif src[i] == '"':
            in_str = True
            i += 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def check_static() -> list[str]:
    errors: list[str] = []
    for path in sorted((FORMAL / "NANO").rglob("*.lean")):
        rel = path.relative_to(ROOT)
        raw = path.read_text(encoding="utf-8")
        code = strip_comments_and_strings(raw)
        for token in FORBIDDEN_TOKENS:
            for m in re.finditer(rf"\b{token}\b", code):
                line = code.count("\n", 0, m.start()) + 1
                errors.append(f"{rel}:{line}: forbidden token `{token}`")
        for m in FORBIDDEN_DECLS.finditer(code):
            line = code.count("\n", 0, m.start()) + 1
            errors.append(f"{rel}:{line}: forbidden `{m.group(1)}` declaration `{m.group(2)}`")
    return errors


def read_manifest() -> list[str]:
    names: list[str] = []
    for line in MANIFEST.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        names.append(line)
    return names


def check_manifest(names: list[str]) -> list[str]:
    errors: list[str] = []
    if not AUDIT.is_file():
        return [f"missing audit module: {AUDIT.relative_to(ROOT)}"]
    audit = AUDIT.read_text(encoding="utf-8")
    printed = {
        m.group(1).strip()
        for m in re.finditer(r"(?m)^\s*#print\s+axioms\s+([^\s]+)\s*$", audit)
    }
    for name in names:
        if name not in printed:
            errors.append(f"manifest entry missing from Audit.lean: {name}")
    return errors


AXIOM_LINE = re.compile(r"'([^']+)' depends on axioms: \[(.*)\]")
NO_AXIOM_LINE = re.compile(r"'([^']+)' does not depend on any axioms")


def check_axioms(names: list[str]) -> list[str]:
    errors: list[str] = []
    proc = subprocess.run(
        ["lake", "env", "lean", "NANO/C/Proofs/Audit.lean"],
        cwd=FORMAL,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        timeout=1800,
    )
    output = proc.stdout
    seen: dict[str, list[str]] = {}
    for line in output.splitlines():
        line = line.strip()
        if line.startswith("info:"):
            line = line[len("info:"):].strip()
        m = AXIOM_LINE.search(line)
        if m:
            seen[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
            continue
        m = NO_AXIOM_LINE.search(line)
        if m:
            seen[m.group(1)] = []

    if proc.returncode != 0:
        errors.append("`lake env lean NANO/C/Proofs/Audit.lean` failed")
        errors.append(output.strip()[-4000:])
        return errors

    for name in names:
        if name not in seen:
            errors.append(f"no `#print axioms` output captured for {name}")
            continue
        bad = [a for a in seen[name] if a not in ALLOWED_AXIOMS]
        if bad:
            errors.append(f"{name}: disallowed axioms {bad}")

    for name, axioms in sorted(seen.items()):
        if name not in names:
            # Intermediate theorems may also be printed; reject only bad axioms.
            bad = [a for a in axioms if a not in ALLOWED_AXIOMS]
            if bad:
                errors.append(f"{name}: disallowed axioms {bad}")

    print(f"axiom audit: {len(seen)} theorem(s) printed, {len(names)} in manifest")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static", action="store_true", help="skip the Lean axiom run")
    args = parser.parse_args()

    names = read_manifest()
    if not names:
        print("gate: manifest is empty", file=sys.stderr)
        return 1

    errors = check_static()
    errors += check_manifest(names)
    if not errors and not args.static:
        errors += check_axioms(names)

    if errors:
        print("gate: FAILED", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1
    print(f"gate: OK ({len(names)} audited theorems, no forbidden tokens)")
    return 0


if __name__ == "__main__":
    sys.exit(main())

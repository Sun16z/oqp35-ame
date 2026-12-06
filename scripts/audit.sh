#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Static check: forbidding sorry, native_decide, axiom, admit in proof code ==="
# Note: Challenge.lean is the deliberate Palomar statement-only file with 1 sorry.
if grep -rnE '^[[:space:]]*[^-/].*\b(sorry|native_decide|axiom|admit)\b' Oqp35Ame/ Oqp35Ame.lean Solution.lean; then
  echo "ERROR: Forbidden keyword found in proof Lean code!"
  exit 1
fi
echo "PASS: Zero sorry / native_decide / axiom / admit in proof Lean code (Challenge.lean excluded by Palomar design)."

echo "=== 2. Palomar layout check: module headers and file-size caps ==="
python3 - <<'PY'
import os, pathlib, sys

lean_files = sorted(
    p for p in pathlib.Path(".").rglob("*.lean")
    if ".lake" not in p.parts and "search" not in p.parts
)
for p in lean_files:
    text = p.read_text(encoding="utf-8")
    lines = text.splitlines()
    if len(lines) > 10000:
        print(f"ERROR: {p} exceeds 10,000 lines ({len(lines)})")
        sys.exit(1)
    # Strip leading /- ... -/ block comments and blank lines
    s = text.lstrip()
    while s.startswith("/-"):
        end = s.find("-/")
        if end == -1:
            break
        s = s[end + 2:].lstrip()
    if not s.startswith("module\n") and not s.startswith("module "):
        print(f"ERROR: {p} does not start with `module` header!")
        sys.exit(1)

chal = pathlib.Path("Challenge.lean")
if chal.exists():
    clines = len(chal.read_text(encoding="utf-8").splitlines())
    cbytes = chal.stat().st_size
    if clines > 1000 or cbytes > 100 * 1024:
        print(f"ERROR: Challenge.lean exceeds Palomar cap ({clines} lines, {cbytes} bytes)")
        sys.exit(1)
    print(f"PASS: Challenge.lean within Palomar cap ({clines} lines, {cbytes} bytes).")

print(f"PASS: All {len(lean_files)} project Lean files use `module` and satisfy <=10,000 lines.")
PY

echo "=== 3. Building Lean 4.37.0-rc1 project (Oqp35Ame + Solution) ==="
lake build

echo "=== 4. Running CheckAxioms pure-kernel audit with strict axiom whitelist + parser self-tests ==="
AXIOM_OUT="$(lake env lean Oqp35Ame/CheckAxioms.lean 2>&1)"
echo "$AXIOM_OUT"

python3 - "$AXIOM_OUT" <<'PY'
import re, sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
pattern = re.compile(
    r"'([^']+)'\s+(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
    re.S,
)

def audit_output(out_text: str, expected_names: list[str]) -> tuple[bool, str]:
    matches = list(pattern.finditer(out_text))
    if len(matches) != len(expected_names):
        return False, f"Expected {len(expected_names)} declarations, parsed {len(matches)}"
    seen = []
    bad = []
    for m in matches:
        name, ax_str = m.group(1), m.group(2)
        seen.append(name)
        if ax_str is None:
            continue
        axs = {a.strip() for a in ax_str.split(",") if a.strip()}
        extra = axs - allowed
        if extra:
            bad.append((name, sorted(extra)))
    if len(set(seen)) != len(seen):
        return False, "Duplicate declaration detected in axiom output"
    if set(seen) != set(expected_names):
        missing = sorted(set(expected_names) - set(seen))
        extra_n = sorted(set(seen) - set(expected_names))
        return False, f"Declaration mismatch (missing={missing}, extra={extra_n})"
    if bad:
        return False, f"Non-standard axioms detected: {bad}"
    return True, f"All {len(matches)} unique audited declarations verified against strict subset of {sorted(allowed)}"

# Fault-injection self-tests on the parser
ok, _ = audit_output("'Foo.bar' depends on axioms: [propext, sorryAx]", ["Foo.bar"])
assert not ok, "Self-test failed: sorryAx must be rejected"
ok, _ = audit_output("'Foo.bar' depends on axioms: [propext, Custom.ax]", ["Foo.bar"])
assert not ok, "Self-test failed: custom axiom must be rejected"
ok, _ = audit_output("'Foo.bar' depends on axioms: [propext]", ["Foo.bar", "Foo.baz"])
assert not ok, "Self-test failed: missing declaration must be rejected"
ok, _ = audit_output("'Foo.bar' depends on axioms: [propext]\n'Foo.bar' depends on axioms: [propext]", ["Foo.bar", "Foo.baz"])
assert not ok, "Self-test failed: duplicate declaration must be rejected"
print("PASS: Axiom-audit parser passed all 4 fault-injection self-tests (sorryAx, custom axiom, missing, duplicate).")

with open("Oqp35Ame/CheckAxioms.lean", encoding="utf-8") as f:
    expected_names = [
        line[len("#print axioms "):].strip()
        for line in f
        if line.startswith("#print axioms ")
    ]

ok, msg = audit_output(sys.argv[1], expected_names)
if not ok:
    print(f"ERROR: {msg}")
    sys.exit(1)
print(f"PASS: {msg}")
PY

echo "=== ALL AUDITS PASSED ==="

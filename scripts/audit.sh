#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Static check: forbidding sorry, native_decide, axiom, admit in code ==="
if grep -rnE '^[[:space:]]*[^-/].*\b(sorry|native_decide|axiom|admit)\b' Oqp35Ame/ Oqp35Ame.lean; then
  echo "ERROR: Forbidden keyword found in Lean code!"
  exit 1
fi
echo "PASS: Zero sorry / native_decide / axiom / admit in Lean code."

echo "=== 2. Building Lean 4.37.0-rc1 project ==="
lake build

echo "=== 3. Running CheckAxioms pure-kernel audit ==="
lake env lean Oqp35Ame/CheckAxioms.lean

echo "=== ALL AUDITS PASSED ==="

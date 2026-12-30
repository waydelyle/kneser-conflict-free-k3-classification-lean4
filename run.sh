#!/usr/bin/env bash
# End-to-end verification and replay script for Kneser CFON classification,
# Lean 4.37.1 formalization, 56 witnesses, 50 CNF/LRAT certificates, and 44 hostile controls.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
export PYTHONDONTWRITEBYTECODE=1

echo "=== [1/7] Checksum Manifests ==="
shasum -a 256 -c verifier/verifier_frozen.sha256
if [ -f SHA256SUMS.txt ]; then
  shasum -a 256 -c SHA256SUMS.txt >/dev/null
  echo "PASS SHA256SUMS.txt ($(wc -l < SHA256SUMS.txt | tr -d ' ') files verified)"
fi

echo "=== [2/7] Lean 4.37.1 Cold Build, Kernel Replay, and Axiom Audit ==="
(
  cd "$ROOT/lean"
  lake clean
  lake build
  lake env leanchecker --fresh KneserCFON
  echo "Checking 46 main theorems in AxiomsCheck.lean and 5 parity regressions..."
  TMP_AX="$(mktemp "${TMPDIR:-/tmp}/kneser_axioms_XXXXXX.lean")"
  trap 'rm -f "$TMP_AX"' EXIT
  cat > "$TMP_AX" <<'EOF'
import KneserCFON.WitnessChecker
#print axioms KneserCFON.parity_reject_full_dup
#print axioms KneserCFON.parity_reject_full_bad_popcount
#print axioms KneserCFON.parity_reject_full_oob_mask
#print axioms KneserCFON.parity_accept_sparse_explicit_zero
#print axioms KneserCFON.parity_reject_out_of_domain
EOF
  AX_OUT="$(lake env lean KneserCFON/AxiomsCheck.lean && lake env lean "$TMP_AX")"
  echo "$AX_OUT" | python3 -O -c '
import sys
lines = [l.strip() for l in sys.stdin if "depends on axioms:" in l]
if len(lines) != 51:
    sys.exit(f"Expected 51 axiom lines (46 main + 5 parity), got {len(lines)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for line in lines:
    ax_str = line.split("depends on axioms:")[1].strip().strip("[]")
    axs = {a.strip() for a in ax_str.split(",") if a.strip()}
    bad = axs - allowed
    if bad:
        sys.exit(f"Disallowed axioms {bad} in: {line}")
print(f"PASS Lean axiom audit: {len(lines)} statements (46 main + 5 parity), standard axioms only.")
'
)

echo "=== [3/7] Frozen Verifier AST & Self-Test (4 positive + 16 negative) ==="
python3 -O -c '
import ast, pathlib
tree = ast.parse(pathlib.Path("verifier/verifier_frozen.py").read_text(encoding="ascii"))
asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
if asserts:
    raise SystemExit(f"Found {len(asserts)} ast.Assert nodes in verifier_frozen.py")
print("PASS AST check: 0 ast.Assert nodes in verifier/verifier_frozen.py")
'
python3 -O verifier/verifier_frozen.py --self-test

echo "=== [4/7] Analytical Bounds & Routine 2k^2+3k Baseline Check ==="
python3 -O scripts/verify_analytical_bounds.py

echo "=== [5/7] Portable CNF Regeneration (50/50 Clause-Multiset & Byte-Exact) ==="
python3 -O scripts/reproduce.py

echo "=== [6/7] Exhaustive Witness Verification (56/56) & Pure-RUP LRAT Replay (50/50) ==="
python3 -O scripts/audit.py

echo "=== [7/7] Hostile Negative Control Suite (44/44 Rejected) ==="
python3 -O scripts/check_hostile_controls.py

echo "=== ALL 7 VERIFICATION STAGES PASSED ==="

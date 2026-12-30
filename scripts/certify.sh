#!/usr/bin/env bash
# Portable LRAT proof generation and verification (basic filter: drops status and deletion lines).
# Usage: scripts/certify.sh <base_path_without_cnf_gz_extension>
# Note: SAT solver LRAT output depends on the local CaDiCaL version and flags;
# verifier/verifier_frozen.py certifies the generated pure-RUP proof independently.
set -euo pipefail

if [ "$#" -ne 1 ]; then
  echo "usage: $0 <base_path_without_cnf_gz>" >&2
  exit 2
fi

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
VERIFIER="$REPO_ROOT/verifier/verifier_frozen.py"
VERIFIER_SHA="$REPO_ROOT/verifier/verifier_frozen.sha256"
CADICAL_BIN="${CADICAL:-cadical}"

(cd "$REPO_ROOT" && shasum -a 256 -c "$VERIFIER_SHA" >/dev/null)

b="$1"
set +e
gzip -dc "$b.cnf.gz" \
  | "$CADICAL_BIN" --plain -q --no-binary --lrat - - \
  | awk '$1!="s" && $2!="d"' \
  | gzip -n > "$b.lrat.gz"
rc=("${PIPESTATUS[@]}")
set -e
if [ "${rc[*]}" != "0 20 0 0" ]; then
  echo "$b failed pipeline exit codes: ${rc[*]}" >&2
  exit 1
fi

python3 -O "$VERIFIER" lrat "$b.cnf.gz" "$b.lrat.gz"

#!/usr/bin/env bash
# Portable trimmed LRAT proof generation and verification (retains only ancestors of empty clause).
# Usage: scripts/trimmed.sh <base_path_without_cnf_gz_extension>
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
CXX_BIN="${CXX:-clang++}"

(cd "$REPO_ROOT" && shasum -a 256 -c "$VERIFIER_SHA" >/dev/null)

TMPBUILD="$(mktemp -d "${TMPDIR:-/tmp}/kneser_trim_XXXXXX")"
trap 'rm -rf "$TMPBUILD"' EXIT
"$CXX_BIN" -std=c++20 -O3 -DNDEBUG "$SCRIPT_DIR/trim.cpp" -o "$TMPBUILD/trim"

b="$1"
set +e
gzip -dc "$b.cnf.gz" \
  | "$CADICAL_BIN" --plain -q --no-binary --lrat - - \
  | "$TMPBUILD/trim" \
  | gzip -n > "$b.lrat.gz"
rc=("${PIPESTATUS[@]}")
set -e
if [ "${rc[*]}" != "0 20 0 0" ]; then
  echo "$b failed pipeline exit codes: ${rc[*]}" >&2
  exit 1
fi

python3 -O "$VERIFIER" lrat "$b.cnf.gz" "$b.lrat.gz"

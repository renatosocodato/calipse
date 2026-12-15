#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

case "${1:-}" in
  "" | --fresh) ;;
  *) printf 'Usage: %s [--fresh]\n' "$0" >&2; exit 2 ;;
esac
test "$#" -le 1

if grep -nE '\b(sorry|admit|sorryAx)\b|^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]' ./*.lean; then
  exit 1
fi

log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake build 2>&1 | tee "$log"
if grep -nE 'sorryAx|^warning:' "$log"; then
  exit 1
fi
if ! grep -q 'CALIPSE reviewed 68 transitive axiom sets' "$log"; then
  echo "The CALIPSE foundations check did not run." >&2
  exit 1
fi
if grep 'depends on axioms:' "$log" | grep -vF '[propext, Classical.choice, Quot.sound]'; then
  echo "A dependency report differed from the pinned Lean foundations." >&2
  exit 1
fi

bash verify_statements.sh

modules=()
for file in ./*.lean; do
  modules+=("$(basename "$file" .lean)")
done
if [[ "${1:-}" == --fresh ]]; then
  lake env leanchecker --fresh --verbose CalipseAudit
else
  lake env leanchecker --verbose "${modules[@]}"
fi

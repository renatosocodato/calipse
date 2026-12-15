#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
readonly expected="../revisao_technometrics/adversaria/enunciados.txt"
readonly expected_sha="1be9d2f06f1ea3cc4c99c6c10accb18d64e2e5d7ca94274a55972702db2c70df"
readonly expected_count=90

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

if command -v shasum >/dev/null 2>&1; then
  printf '%s  %s\n' "$expected_sha" "$expected" | shasum -a 256 -c -
else
  printf '%s  %s\n' "$expected_sha" "$expected" | sha256sum -c -
fi

grep -oE '`Calipse\.[[:alnum:]_]+' CalipseAudit.lean | cut -c 2- > "$work/audited"
grep -oE '^Calipse\.[[:alnum:]_]+' "$expected" > "$work/expected"
test "$(wc -l < "$work/audited" | tr -d '[:space:]')" -eq "$expected_count"
diff -u "$work/expected" "$work/audited"

{
  printf 'import CalipseAudit\n'
  while IFS= read -r declaration; do
    printf '#check %s\n' "$declaration"
  done < "$work/audited"
} > "$work/Statements.lean"
lake env lean "$work/Statements.lean" > "$work/statements.txt"
diff -u "$expected" "$work/statements.txt"

cat > "$work/ReferenceWidths.lean" <<'LEAN'
import CalipseFamilyData

example :
    Calipse.referenceTraceWidth 1 = (0.001377078247 : ℚ) ∧
    Calipse.referenceTraceWidth 2 = (0.001377229310 : ℚ) ∧
    Calipse.referenceTraceWidth 1 < Calipse.referenceTraceWidth 2 ∧
    Calipse.referenceTraceCap 1 < 1 := by
  decide +kernel
LEAN
lake env lean "$work/ReferenceWidths.lean"

printf 'Verified %s named and checksummed CALIPSE signatures and the rational trace-width bracket.\n' "$expected_count"

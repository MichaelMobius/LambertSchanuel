#!/usr/bin/env bash
# Independent kernel check of the manuscript-level statements.
#
# Exports every declaration that the statements of `LambertSchanuel/Paper.lean` depend on
# (the full closure, including Mathlib) with lean4export, then type-checks the export with
# five checkers bundled in the official Lean release CHECK_TOOLCHAIN:
#
#   con-leche, con-ron     independent kernels from leanprover
#   nanoda                 independent kernel in Rust (github.com/ammkrn/nanoda_lib)
#   leanchecker            Lean's own kernel, replaying the export from scratch
#   leanchecker-paranoid   Lean's kernel with the paranoid allocator and extra checks
#
# nanoda is also told which axioms are permitted (propext, Classical.choice, Quot.sound),
# which checks the axiom audit independently of `#print axioms`.
#
# Usage: bash scripts/kernel_check.sh        (from the repository root, after lake exe cache get)

set -euo pipefail

CHECK_TOOLCHAIN="${CHECK_TOOLCHAIN:-leanprover/lean4:v4.37.0-rc2}"
EXPORT_TAG="${EXPORT_TAG:-v4.34.0}"   # lean4export tag; built with this project's toolchain
JOBS="${JOBS:-$(nproc)}"
OUT=kcheck
LOG=logs/kernels.md
mkdir -p "$OUT" logs

lean_ver="$(cat lean-toolchain)"
{
  echo "# Independent kernel check"
  echo
  echo "- Repository commit: \`$(git rev-parse HEAD)\`"
  echo "- Project toolchain: \`$lean_ver\`"
  echo "- Exporter: lean4export \`$EXPORT_TAG\`, built with \`$lean_ver\`"
  echo "- Checkers: bundled in \`$CHECK_TOOLCHAIN\`"
  echo "- Started: $(date -u +%FT%TZ)"
  echo
} > "$LOG"

# 1. Build the statements.
lake build LambertSchanuel.Paper

# 2. Build the exporter with this project's toolchain, so it reads our .olean files.
if [[ ! -x "$OUT/lean4export/.lake/build/bin/lean4export" ]]; then
  rm -rf "$OUT/lean4export"
  git clone -q --depth 1 --branch "$EXPORT_TAG" https://github.com/leanprover/lean4export "$OUT/lean4export"
  cp lean-toolchain "$OUT/lean4export/lean-toolchain"
  (cd "$OUT/lean4export" && lake build)
fi
EXPORTER="$PWD/$OUT/lean4export/.lake/build/bin/lean4export"

# 3. Export the closure of the 37 audited statements of Paper.lean.
mapfile -t NAMES < <(sed -n 's/^#print axioms[[:space:]]\+//p' audit/PaperAudit.lean | sort -u)
echo "Statements exported: ${#NAMES[@]}"
t0=$(date +%s)
lake env "$EXPORTER" LambertSchanuel.Paper -- "${NAMES[@]}" > "$OUT/paper.ndjson"
t1=$(date +%s)
{
  echo "## Export"
  echo
  echo "- Statements: ${#NAMES[@]} (all \`#print axioms\` entries of \`audit/PaperAudit.lean\`)"
  echo "- File: \`paper.ndjson\`, $(stat -c %s "$OUT/paper.ndjson") bytes, $(wc -l < "$OUT/paper.ndjson") lines"
  echo "- SHA-256: \`$(sha256sum "$OUT/paper.ndjson" | cut -d' ' -f1)\`"
  echo "- Time: $((t1 - t0)) s"
  echo
} >> "$LOG"

# Every exported statement must appear in the export (as a name component).
for n in "${NAMES[@]}"; do
  short="${n##*.}"
  grep -q "\"str\":\"$short\"" "$OUT/paper.ndjson" || { echo "missing from export: $n" >&2; exit 1; }
done

# 4. Install the checkers.
elan toolchain install "$CHECK_TOOLCHAIN" >/dev/null 2>&1 || true
TC_DIR="$HOME/.elan/toolchains/$(echo "$CHECK_TOOLCHAIN" | sed 's#/#--#; s#:#---#')"
BIN="$TC_DIR/bin"
for b in con-leche con-ron nanoda_bin leanchecker leanchecker-paranoid lean; do
  [[ -x "$BIN/$b" ]] || { echo "checker not found: $BIN/$b" >&2; exit 1; }
done

# 5. Sanity check: each checker must accept a correct export and reject a tampered one
#    (`2 + 2 = 4 := rfl` with the literal 4 changed to 5). con-leche, con-ron and nanoda
#    must also reject `sorry`; Lean's kernels accept it as an axiom, which is why nanoda's
#    axiom whitelist and the `#print axioms` audit are part of the check.
NEG="$OUT/neg"; rm -rf "$NEG"; mkdir -p "$NEG"
cat > "$NEG/Neg.lean" <<'LEAN'
theorem negtest : (2 : Nat) + 2 = 4 := rfl
theorem negsorry : (1 : Nat) = 2 := sorry
LEAN
LEAN_BIN="$(elan which lean)"
"$LEAN_BIN" -o "$NEG/Neg.olean" "$NEG/Neg.lean" >/dev/null 2>&1
NEG_PATH="$NEG:$("$LEAN_BIN" --print-prefix)/lib/lean"
LEAN_PATH="$NEG_PATH" "$EXPORTER" Neg -- negtest  > "$NEG/good.ndjson"
LEAN_PATH="$NEG_PATH" "$EXPORTER" Neg -- negsorry > "$NEG/sorry.ndjson"
sed '0,/"natVal":"4"/s//"natVal":"5"/' "$NEG/good.ndjson" > "$NEG/bad.ndjson"
cmp -s "$NEG/good.ndjson" "$NEG/bad.ndjson" && { echo "tampering failed" >&2; exit 1; }

nanoda_cfg() {  # $1: export file, $2: config path
  printf '{"export_file_path": "%s", "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true, "num_threads": %s, "print_success_message": true}\n' "$1" "$JOBS" > "$2"
}
check_one() {  # $1: checker, $2: export file; returns the checker's exit code
  case "$1" in
    nanoda) nanoda_cfg "$PWD/$2" "$NEG/n.json"; PATH="$BIN:$PATH" "$BIN/nanoda_bin" "$NEG/n.json" ;;
    leanchecker|leanchecker-paranoid) PATH="$BIN:$PATH" "$BIN/$1" --from-export "$2" ;;
    *) "$BIN/$1" --verified "$2" ;;
  esac >/dev/null 2>&1
}
{
  echo "## Sanity check (each checker on a correct, a tampered and a \`sorry\` export)"
  echo
  echo "| Checker | correct | tampered | \`sorry\` |"
  echo "|---|---|---|---|"
} >> "$LOG"
for c in con-leche con-ron nanoda leanchecker leanchecker-paranoid; do
  set +e
  check_one "$c" "$NEG/good.ndjson";  g=$?
  check_one "$c" "$NEG/bad.ndjson";   b=$?
  check_one "$c" "$NEG/sorry.ndjson"; z=$?
  set -e
  gs=$([[ $g -eq 0 ]] && echo accepted || echo "REJECTED ($g)")
  bs=$([[ $b -ne 0 ]] && echo rejected || echo "ACCEPTED")
  zs=$([[ $z -ne 0 ]] && echo rejected || echo accepted)
  echo "| $c | $gs | $bs | $zs |" >> "$LOG"
  if [[ $g -ne 0 || $b -eq 0 ]]; then echo "sanity check failed for $c" >&2; exit 1; fi
  case "$c" in con-leche|con-ron|nanoda) [[ $z -ne 0 ]] || { echo "$c accepted sorry" >&2; exit 1; } ;; esac
done
echo >> "$LOG"

# 6. The real check.
cat > "$OUT/nanoda.json" <<EOF
{"export_file_path": "$PWD/$OUT/paper.ndjson",
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
 "unpermitted_axiom_hard_error": true,
 "nat_extension": true, "string_extension": true,
 "num_threads": $JOBS, "print_success_message": true}
EOF

{
  echo "## Checkers on the full closure"
  echo
  echo "| Checker | Exit | Time (s) | Last line |"
  echo "|---|---|---|---|"
} >> "$LOG"
status=0
run() {
  local name="$1"; shift
  local t0 t1 rc last
  t0=$(date +%s)
  set +e
  PATH="$BIN:$PATH" "$@" > "logs/kernel-$name.log" 2>&1
  rc=$?
  set -e
  t1=$(date +%s)
  last="$(grep -E 'accepted|accepts|Checked|error|rejected|invalid' "logs/kernel-$name.log" | tail -1 | tr '|' '/' | cut -c1-120)"
  [[ -n "$last" ]] || last="$(grep -v '^\s*$' "logs/kernel-$name.log" | tail -1 | tr '|' '/' | cut -c1-120)"
  echo "| $name | $rc | $((t1 - t0)) | $last |" >> "$LOG"
  echo "$name: exit $rc in $((t1 - t0)) s: $last"
  [[ $rc -eq 0 ]] || status=1
}

run con-leche            "$BIN/con-leche" --verified --jobs="$JOBS" "$OUT/paper.ndjson"
run con-ron              "$BIN/con-ron" --verified --jobs="$JOBS" "$OUT/paper.ndjson"
run nanoda               "$BIN/nanoda_bin" "$OUT/nanoda.json"
run leanchecker          "$BIN/leanchecker" --from-export "$OUT/paper.ndjson"
run leanchecker-paranoid "$BIN/leanchecker-paranoid" --from-export "$OUT/paper.ndjson"

# nanoda reports type errors in its summary line; require zero.
grep -q "with no typechecker errors" logs/kernel-nanoda.log || { echo "nanoda reported errors" >&2; status=1; }

{
  echo
  echo "Finished: $(date -u +%FT%TZ). Result: $([[ $status -eq 0 ]] && echo PASS || echo FAIL)"
} >> "$LOG"
cat "$LOG"
exit $status

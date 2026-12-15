#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
UPSTREAM_COMMIT=0a7d702ba75db81ba09de7600adeefcd637588c1
MATHLIB_COMMIT=d13f23b723b8a846827a245b89c10fc7d3f11612
UPSTREAM=${OAI_CHECKOUT:-"$ROOT/.work/openai-math"}
WORK="$ROOT/.work/integrated"
for cmd in git lake lean python3; do command -v "$cmd" >/dev/null || { echo "Missing $cmd" >&2; exit 1; }; done
mkdir -p "$ROOT/.work" "$ROOT/logs" "$WORK"
if [[ ! -d "$UPSTREAM/.git" ]]; then
  mkdir -p "$UPSTREAM"
  git -C "$UPSTREAM" init -q
  git -C "$UPSTREAM" remote add origin https://github.com/openai/math.git
  git -C "$UPSTREAM" sparse-checkout init --cone
  git -C "$UPSTREAM" sparse-checkout set lean/OAI
  git -C "$UPSTREAM" fetch --depth 1 --filter=blob:none origin "$UPSTREAM_COMMIT"
  git -C "$UPSTREAM" checkout --detach "$UPSTREAM_COMMIT"
fi
UPSTREAM=$(cd "$UPSTREAM" && pwd)
[[ $(git -C "$UPSTREAM" rev-parse HEAD) == "$UPSTREAM_COMMIT" ]] || { echo 'Wrong OpenAI commit' >&2; exit 1; }
[[ -z $(git -C "$UPSTREAM" status --porcelain --untracked-files=no) ]] || { echo 'OpenAI tracked files modified' >&2; exit 1; }
test -f "$UPSTREAM/lean/OAI/NumberTheory/Transcendence/Schanuel.lean"
[[ $(cat "$UPSTREAM/lean/lean-toolchain") == $(cat "$ROOT/lean-toolchain") ]]
cp "$ROOT/lean-toolchain" "$WORK/lean-toolchain"
mkdir -p "$WORK/LambertSchanuel"
# Copy the whole library, including subdirectories (Lindemann/, GelfondSchneider/).
cp -R "$ROOT"/LambertSchanuel/. "$WORK/LambertSchanuel/"
cp "$ROOT"/integration/*Bridge.lean "$WORK/LambertSchanuel/"
cp "$ROOT"/integration/*Audit.lean "$WORK/"
if [[ ! -e "$WORK/OAI" && ! -L "$WORK/OAI" ]]; then ln -s "$UPSTREAM/lean/OAI" "$WORK/OAI"; fi
[[ $(readlink -f "$WORK/OAI") == "$UPSTREAM/lean/OAI" ]] || { echo 'Unexpected OAI source link' >&2; exit 1; }
# Minimal workspace: the verified Schanuel closure needs Mathlib, not the
# many unrelated dependencies of the full OpenAI repository's Lake project.
cat > "$WORK/lakefile.lean" <<LAKE
import Lake
open Lake DSL
package LambertSchanuelIntegration
require mathlib from git "https://github.com/leanprover-community/mathlib4.git" @ "$MATHLIB_COMMIT"
lean_lib OAI where
  globs := #[\`OAI.+]
lean_lib LambertSchanuel where
  globs := #[\`LambertSchanuel.+]
LAKE
cd "$WORK"
lean --version | tee "$ROOT/logs/integrated-lean-version.txt"
lean --version | grep -q '4\.34\.1' || { echo 'Unexpected Lean version' >&2; exit 1; }
if [[ ! -f lake-manifest.json ]]; then lake update 2>&1 | tee "$ROOT/logs/integrated-update.log"; fi
lake exe cache get 2>&1 | tee "$ROOT/logs/integrated-cache.log"
[[ $(git -C .lake/packages/mathlib rev-parse HEAD) == "$MATHLIB_COMMIT" ]] || { echo 'Wrong Mathlib commit' >&2; exit 1; }
printf '%s\n' "$UPSTREAM_COMMIT" "$MATHLIB_COMMIT" > "$ROOT/logs/integrated-commits.txt"
# Build just the requested module's dependency closure, not every OAI module.
case "${1:-}" in
  --schanuel-only)
    target=LambertSchanuel.SchanuelBridge
    audit=SchanuelAudit.lean ;;
  --pi-e-independent)
    target=LambertSchanuel.PiEIndependentBridge
    audit=PiEIndependentBridgeAudit.lean ;;
  --main-theorems)
    target=LambertSchanuel.MainTheoremsBridge
    audit=MainTheoremsAudit.lean ;;
  --differentials-only)
    target=LambertSchanuel.DifferentialBridge
    audit=DifferentialAudit.lean ;;
  --strong-field)
    target=LambertSchanuel.StrongFieldBridge
    audit=StrongFieldAudit.lean ;;
  "")
    target=LambertSchanuel.DiscrepancyBridge
    audit=BridgeAudit.lean ;;
  *) echo "Unknown integration mode: $1" >&2; exit 2 ;;
esac
# Fail quickly on our local proof before starting the expensive upstream build.
if [[ "$target" == LambertSchanuel.StrongFieldBridge || "$target" == LambertSchanuel.DifferentialBridge ]]; then
  lake build +LambertSchanuel.RelativeUpper 2>&1 | tee "$ROOT/logs/integrated-local-preflight.log"
fi
lake build +"$target" 2>&1 | tee "$ROOT/logs/integrated-build.log"
lake env lean "$audit" 2>&1 | tee "$ROOT/logs/integrated-axioms.log"
python3 "$ROOT/scripts/check_axioms.py" "$audit" "$ROOT/logs/integrated-axioms.log"
[[ -z $(git -C "$UPSTREAM" status --porcelain --untracked-files=no) ]]
cp lake-manifest.json "$ROOT/logs/integrated-lake-manifest.json"
echo "Integration target and named axioms checked: $target"

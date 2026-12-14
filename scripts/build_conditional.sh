#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$ROOT"
command -v lake >/dev/null || { echo 'Install elan / Lean first.' >&2; exit 1; }
command -v python3 >/dev/null
mkdir -p logs
lean --version | tee logs/lean-version.txt
[[ $(cat lean-toolchain) == leanprover/lean4:v4.34.1 ]]
lean --version | grep -q '4\.34\.1' || { echo 'Unexpected Lean version' >&2; exit 1; }
if [[ ! -f lake-manifest.json ]]; then lake update 2>&1 | tee logs/lake-update.log; fi
lake exe cache get 2>&1 | tee logs/cache.log
actual=$(git -C .lake/packages/mathlib rev-parse HEAD)
[[ $actual == d13f23b723b8a846827a245b89c10fc7d3f11612 ]] || { echo "Wrong Mathlib: $actual" >&2; exit 1; }
printf '%s\n' "$actual" > logs/mathlib-commit.txt
lake build +LambertSchanuel 2>&1 | tee logs/build.log
lake env lean Audit.lean 2>&1 | tee logs/axioms.log
python3 scripts/check_axioms.py Audit.lean logs/axioms.log
if [[ ${1:-} == --proof-steps ]]; then
  lake build +LambertSchanuel.LambertFromClassification 2>&1 | tee logs/proof-steps-build.log
  lake env lean ProofStepsAudit.lean 2>&1 | tee logs/proof-steps-axioms.log
  python3 scripts/check_axioms.py ProofStepsAudit.lean logs/proof-steps-axioms.log
  lake build +LambertSchanuel.RelativeDerivations 2>&1 | tee logs/relative-derivations-build.log
  lake env lean DerivationsAudit.lean 2>&1 | tee logs/relative-derivations-axioms.log
  python3 scripts/check_axioms.py DerivationsAudit.lean logs/relative-derivations-axioms.log
fi

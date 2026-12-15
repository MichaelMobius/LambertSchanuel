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
  # Each candidate module has its own compile and axiom audit, so an error
  # in one mathematical route cannot suppress the diagnostic for another.
  status=0
  audit_module() {
    local module=$1 audit=$2 stem=$3
    lake build +"$module" 2>&1 | tee "logs/$stem-build.log" || return 1
    lake env lean "$audit" 2>&1 | tee "logs/$stem-axioms.log" || return 1
    python3 scripts/check_axioms.py "$audit" "logs/$stem-axioms.log" || return 1
  }
  audit_module LambertSchanuel.ProofSteps ProofStepsAudit.lean proof-steps || status=1
  audit_module LambertSchanuel.LambertFromClassification LambertAudit.lean lambert || status=1
  audit_module LambertSchanuel.RelativeDerivations DerivationsAudit.lean relative-derivations || status=1
  audit_module LambertSchanuel.RelativeRank RelativeRankAudit.lean relative-rank || status=1
  audit_module LambertSchanuel.RelativeUpper RelativeUpperAudit.lean relative-upper || status=1
  audit_module LambertSchanuel.ClassificationPrelim ClassificationPrelimAudit.lean classification-prelim || status=1
  audit_module LambertSchanuel.NormResultant NormResultantAudit.lean norm-resultant || status=1
  if [[ -f DescentAudit.lean ]]; then
    audit_module LambertSchanuel.DescentApplications DescentAudit.lean descent || status=1
  fi
  audit_module LambertSchanuel.ClassificationLinear ClassificationLinearAudit.lean classification-linear || status=1
  audit_module LambertSchanuel.GenericPolynomial GenericPolynomialAudit.lean generic-polynomial || status=1
  audit_module LambertSchanuel.NormEvaluation NormEvaluationAudit.lean norm-evaluation || status=1
  if [[ -f TowersAudit.lean ]]; then
    audit_module LambertSchanuel.DescentSC TowersAudit.lean towers || status=1
  fi
  if [[ -f TheoremAAudit.lean ]]; then
    audit_module LambertSchanuel.TheoremA TheoremAAudit.lean theorem-A || status=1
  fi
  audit_module LambertSchanuel.TheoremD TheoremDAudit.lean theorem-D || status=1
  audit_module LambertSchanuel.RelativeDescent RelativeDescentAudit.lean relative-descent || status=1
  audit_module LambertSchanuel.TowerRank TowerRankAudit.lean tower-rank || status=1
  audit_module LambertSchanuel.TowerExistence TowerExistenceAudit.lean tower-existence || status=1
  audit_module LambertSchanuel.ClassificationRank ClassificationRankAudit.lean classification-rank || status=1
  audit_module LambertSchanuel.ClassificationIndependence ClassificationIndependenceAudit.lean classification-independence || status=1
  audit_module LambertSchanuel.TheoremE TheoremEAudit.lean theorem-E || status=1
  audit_module LambertSchanuel.RootSeparation RootSeparationAudit.lean root-separation || status=1
  audit_module LambertSchanuel.TheoremAFull TheoremAFullAudit.lean theorem-A-full || status=1
  audit_module LambertSchanuel.JointIndependence JointIndependenceAudit.lean joint-independence || status=1
  audit_module LambertSchanuel.Corollaries CorollariesAudit.lean corollaries || status=1
  audit_module LambertSchanuel.PairwiseNormConsequences PairwiseNormConsequencesAudit.lean pairwise-norm || status=1
  audit_module LambertSchanuel.GenericTransport GenericTransportAudit.lean generic-transport || status=1
  audit_module LambertSchanuel.NormAssembly NormAssemblyAudit.lean norm-assembly || status=1
  audit_module LambertSchanuel.MinimalRelation MinimalRelationAudit.lean minimal-relation || status=1
  audit_module LambertSchanuel.Corollary41 Corollary41Audit.lean corollary-41 || status=1
  audit_module LambertSchanuel.NormClearing NormClearingAudit.lean norm-clearing || status=1
  audit_module LambertSchanuel.RelationObstruction RelationObstructionAudit.lean relation-obstruction || status=1
  audit_module LambertSchanuel.GlobalRelationReduction GlobalRelationReductionAudit.lean global-relation-reduction || status=1
  audit_module LambertSchanuel.TheoremB TheoremBAudit.lean theorem-B || status=1
  audit_module LambertSchanuel.TheoremC LangAudit.lean theorem-C-lang || status=1
  audit_module LambertSchanuel.MainTheorems MainAudit.lean main-theorems || status=1
  audit_module LambertSchanuel.PiE PiEAudit.lean pi-e || status=1
  audit_module LambertSchanuel.PiEIndependent PiEIndependentAudit.lean pi-e-independent || status=1
  audit_module LambertSchanuel.Fidelity FidelityAudit.lean fidelity || status=1
  audit_module LambertSchanuel.RemainingElementary RemainingElementaryAudit.lean remaining-elementary || status=1
  audit_module LambertSchanuel.LinCurves LinCurvesAudit.lean lin-curves || status=1
  audit_module LambertSchanuel.Prop23 Prop23Audit.lean prop-23 || status=1
  audit_module LambertSchanuel.NormLemma31 NormLemma31Audit.lean norm-lemma-31 || status=1
  audit_module LambertSchanuel.LindemannBridge LindemannAudit.lean lindemann || status=1
  audit_module LambertSchanuel.Remaining RemainingAudit.lean remaining || status=1
  audit_module LambertSchanuel.ResultantGcd ResultantGcdAudit.lean resultant-gcd || status=1
  audit_module LambertSchanuel.InfiniteFibres InfiniteFibresAudit.lean infinite-fibres || status=1
  audit_module LambertSchanuel.ExpPolynomialObstruction ExpPolynomialObstructionAudit.lean exp-poly-obstruction || status=1
  audit_module LambertSchanuel.EntireLogarithm EntireLogarithmAudit.lean entire-logarithm || status=1
  audit_module LambertSchanuel.EntireGrowth EntireGrowthAudit.lean entire-growth || status=1
  audit_module LambertSchanuel.EntireFiniteZeros EntireFiniteZerosAudit.lean entire-finite-zeros || status=1
  audit_module LambertSchanuel.ExpPolynomialInfinitude ExpPolynomialInfinitudeAudit.lean exp-poly-infinitude || status=1
  audit_module LambertSchanuel.TheoremDNoDegree TheoremDNoDegreeAudit.lean theorem-d-no-degree || status=1
  audit_module LambertSchanuel.ExpPolynomialIndependence ExpPolynomialIndependenceAudit.lean exp-poly-independence || status=1
  audit_module LambertSchanuel.ExpPolynomialSumZeros ExpPolynomialSumZerosAudit.lean exp-poly-sum-zeros || status=1
  audit_module LambertSchanuel.TheoremDInfinitude TheoremDInfinitudeAudit.lean theorem-d-infinitude || status=1
  audit_module LambertSchanuel.PrincipalBranch PrincipalBranchAudit.lean principal-branch || status=1
  audit_module LambertSchanuel.PropositionEInfinite PropositionEInfiniteAudit.lean proposition-e-infinite || status=1
  audit_module LambertSchanuel.UniqueComponent UniqueComponentAudit.lean unique-component || status=1
  audit_module LambertSchanuel.TwoBlock TwoBlockAudit.lean two-block || status=1
  audit_module LambertSchanuel.Section5 Section5Audit.lean section-5 || status=1
  audit_module LambertSchanuel.Section5Final Section5FinalAudit.lean section-5-final || status=1
  audit_module LambertSchanuel.NormLemma31Multi NormLemma31MultiAudit.lean norm-lemma-31-multi || status=1
  audit_module LambertSchanuel.Binomial BinomialAudit.lean binomial || status=1
  audit_module LambertSchanuel.GelfondApplications GelfondAudit.lean gelfond || status=1
  audit_module LambertSchanuel.Paper PaperAudit.lean paper || status=1
  exit "$status"
fi

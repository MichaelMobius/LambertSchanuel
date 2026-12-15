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
# Network fetches of the pinned dependencies occasionally fail on hosted runners;
# retry them instead of failing the whole audit.
retry() { local n; for n in 1 2 3; do "$@" && return 0; echo "retry $n: $*" >&2; sleep 20; done; return 1; }
if [[ ! -f lake-manifest.json ]]; then retry bash -o pipefail -c 'lake update 2>&1 | tee logs/lake-update.log'; fi
retry bash -o pipefail -c 'lake exe cache get 2>&1 | tee logs/cache.log'
actual=$(git -C .lake/packages/mathlib rev-parse HEAD)
[[ $actual == d13f23b723b8a846827a245b89c10fc7d3f11612 ]] || { echo "Wrong Mathlib: $actual" >&2; exit 1; }
printf '%s\n' "$actual" > logs/mathlib-commit.txt
lake build +LambertSchanuel 2>&1 | tee logs/build.log
lake env lean audit/Audit.lean 2>&1 | tee logs/axioms.log
python3 scripts/check_axioms.py audit/Audit.lean logs/axioms.log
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
  audit_module LambertSchanuel.ProofSteps audit/ProofStepsAudit.lean proof-steps || status=1
  audit_module LambertSchanuel.LambertFromClassification audit/LambertAudit.lean lambert || status=1
  audit_module LambertSchanuel.RelativeDerivations audit/DerivationsAudit.lean relative-derivations || status=1
  audit_module LambertSchanuel.RelativeRank audit/RelativeRankAudit.lean relative-rank || status=1
  audit_module LambertSchanuel.RelativeUpper audit/RelativeUpperAudit.lean relative-upper || status=1
  audit_module LambertSchanuel.ClassificationPrelim audit/ClassificationPrelimAudit.lean classification-prelim || status=1
  audit_module LambertSchanuel.NormResultant audit/NormResultantAudit.lean norm-resultant || status=1
  if [[ -f audit/DescentAudit.lean ]]; then
    audit_module LambertSchanuel.DescentApplications audit/DescentAudit.lean descent || status=1
  fi
  audit_module LambertSchanuel.ClassificationLinear audit/ClassificationLinearAudit.lean classification-linear || status=1
  audit_module LambertSchanuel.GenericPolynomial audit/GenericPolynomialAudit.lean generic-polynomial || status=1
  audit_module LambertSchanuel.NormEvaluation audit/NormEvaluationAudit.lean norm-evaluation || status=1
  if [[ -f audit/TowersAudit.lean ]]; then
    audit_module LambertSchanuel.DescentSC audit/TowersAudit.lean towers || status=1
  fi
  if [[ -f audit/TheoremAAudit.lean ]]; then
    audit_module LambertSchanuel.TheoremA audit/TheoremAAudit.lean theorem-A || status=1
  fi
  audit_module LambertSchanuel.TheoremD audit/TheoremDAudit.lean theorem-D || status=1
  audit_module LambertSchanuel.RelativeDescent audit/RelativeDescentAudit.lean relative-descent || status=1
  audit_module LambertSchanuel.TowerRank audit/TowerRankAudit.lean tower-rank || status=1
  audit_module LambertSchanuel.TowerExistence audit/TowerExistenceAudit.lean tower-existence || status=1
  audit_module LambertSchanuel.ClassificationRank audit/ClassificationRankAudit.lean classification-rank || status=1
  audit_module LambertSchanuel.ClassificationIndependence audit/ClassificationIndependenceAudit.lean classification-independence || status=1
  audit_module LambertSchanuel.TheoremE audit/TheoremEAudit.lean theorem-E || status=1
  audit_module LambertSchanuel.RootSeparation audit/RootSeparationAudit.lean root-separation || status=1
  audit_module LambertSchanuel.TheoremAFull audit/TheoremAFullAudit.lean theorem-A-full || status=1
  audit_module LambertSchanuel.JointIndependence audit/JointIndependenceAudit.lean joint-independence || status=1
  audit_module LambertSchanuel.Corollaries audit/CorollariesAudit.lean corollaries || status=1
  audit_module LambertSchanuel.PairwiseNormConsequences audit/PairwiseNormConsequencesAudit.lean pairwise-norm || status=1
  audit_module LambertSchanuel.GenericTransport audit/GenericTransportAudit.lean generic-transport || status=1
  audit_module LambertSchanuel.NormAssembly audit/NormAssemblyAudit.lean norm-assembly || status=1
  audit_module LambertSchanuel.MinimalRelation audit/MinimalRelationAudit.lean minimal-relation || status=1
  audit_module LambertSchanuel.Corollary41 audit/Corollary41Audit.lean corollary-41 || status=1
  audit_module LambertSchanuel.NormClearing audit/NormClearingAudit.lean norm-clearing || status=1
  audit_module LambertSchanuel.RelationObstruction audit/RelationObstructionAudit.lean relation-obstruction || status=1
  audit_module LambertSchanuel.GlobalRelationReduction audit/GlobalRelationReductionAudit.lean global-relation-reduction || status=1
  audit_module LambertSchanuel.TheoremB audit/TheoremBAudit.lean theorem-B || status=1
  audit_module LambertSchanuel.TheoremC audit/LangAudit.lean theorem-C-lang || status=1
  audit_module LambertSchanuel.MainTheorems audit/MainAudit.lean main-theorems || status=1
  audit_module LambertSchanuel.PiE audit/PiEAudit.lean pi-e || status=1
  audit_module LambertSchanuel.PiEIndependent audit/PiEIndependentAudit.lean pi-e-independent || status=1
  audit_module LambertSchanuel.Fidelity audit/FidelityAudit.lean fidelity || status=1
  audit_module LambertSchanuel.RemainingElementary audit/RemainingElementaryAudit.lean remaining-elementary || status=1
  audit_module LambertSchanuel.LinCurves audit/LinCurvesAudit.lean lin-curves || status=1
  audit_module LambertSchanuel.Prop23 audit/Prop23Audit.lean prop-23 || status=1
  audit_module LambertSchanuel.NormLemma31 audit/NormLemma31Audit.lean norm-lemma-31 || status=1
  audit_module LambertSchanuel.LindemannBridge audit/LindemannAudit.lean lindemann || status=1
  audit_module LambertSchanuel.Remaining audit/RemainingAudit.lean remaining || status=1
  audit_module LambertSchanuel.ResultantGcd audit/ResultantGcdAudit.lean resultant-gcd || status=1
  audit_module LambertSchanuel.InfiniteFibres audit/InfiniteFibresAudit.lean infinite-fibres || status=1
  audit_module LambertSchanuel.ExpPolynomialObstruction audit/ExpPolynomialObstructionAudit.lean exp-poly-obstruction || status=1
  audit_module LambertSchanuel.EntireLogarithm audit/EntireLogarithmAudit.lean entire-logarithm || status=1
  audit_module LambertSchanuel.EntireGrowth audit/EntireGrowthAudit.lean entire-growth || status=1
  audit_module LambertSchanuel.EntireFiniteZeros audit/EntireFiniteZerosAudit.lean entire-finite-zeros || status=1
  audit_module LambertSchanuel.ExpPolynomialInfinitude audit/ExpPolynomialInfinitudeAudit.lean exp-poly-infinitude || status=1
  audit_module LambertSchanuel.TheoremDNoDegree audit/TheoremDNoDegreeAudit.lean theorem-d-no-degree || status=1
  audit_module LambertSchanuel.ExpPolynomialIndependence audit/ExpPolynomialIndependenceAudit.lean exp-poly-independence || status=1
  audit_module LambertSchanuel.ExpPolynomialSumZeros audit/ExpPolynomialSumZerosAudit.lean exp-poly-sum-zeros || status=1
  audit_module LambertSchanuel.TheoremDInfinitude audit/TheoremDInfinitudeAudit.lean theorem-d-infinitude || status=1
  audit_module LambertSchanuel.PrincipalBranch audit/PrincipalBranchAudit.lean principal-branch || status=1
  audit_module LambertSchanuel.PropositionEInfinite audit/PropositionEInfiniteAudit.lean proposition-e-infinite || status=1
  audit_module LambertSchanuel.UniqueComponent audit/UniqueComponentAudit.lean unique-component || status=1
  audit_module LambertSchanuel.TwoBlock audit/TwoBlockAudit.lean two-block || status=1
  audit_module LambertSchanuel.Section5 audit/Section5Audit.lean section-5 || status=1
  audit_module LambertSchanuel.Section5Final audit/Section5FinalAudit.lean section-5-final || status=1
  audit_module LambertSchanuel.NormLemma31Multi audit/NormLemma31MultiAudit.lean norm-lemma-31-multi || status=1
  audit_module LambertSchanuel.Binomial audit/BinomialAudit.lean binomial || status=1
  audit_module LambertSchanuel.GelfondApplications audit/GelfondAudit.lean gelfond || status=1
  audit_module LambertSchanuel.Paper audit/PaperAudit.lean paper || status=1
  exit "$status"
fi

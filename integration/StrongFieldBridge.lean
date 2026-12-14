import LambertSchanuel.DiscrepancyBridge
import LambertSchanuel.DifferentialBridge

/-! Theorem B, with all three hypotheses discharged by pinned upstream theorems.
No additional axioms or paper-goal assumptions are introduced. -/
namespace LambertSchanuel

theorem strongField_verified : StrongFieldGoal :=
  strongField_of_discrepancies discrepancy_realization
    differentialRank_verified differentialClosure_verified

end LambertSchanuel

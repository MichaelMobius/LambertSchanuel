import LambertSchanuel.RelativeUpper
import OAI.NumberTheory.Transcendence.Fields.Kaehler

/-! Discharge the two general differential formulas used in Theorem B
with the exact corresponding results from pinned OpenAI Math. -/
namespace LambertSchanuel

theorem differentialRank_verified : DifferentialRankFormula := by
  intro s
  exact OAI.NumberTheory.Transcendence.Fields.rank_dSpan (↥L) s

theorem differentialClosure_verified : DifferentialClosureFormula := by
  intro s t h
  change OAI.NumberTheory.Transcendence.Fields.dSpan (↥L) s ≤
    OAI.NumberTheory.Transcendence.Fields.dSpan (↥L) t
  apply OAI.NumberTheory.Transcendence.Fields.dSpan_le_iff.mpr
  intro x hx
  exact IntermediateField.mem_acl.mpr (h x hx)

end LambertSchanuel

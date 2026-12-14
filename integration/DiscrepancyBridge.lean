import LambertSchanuel.SchanuelBridge
import OAI.NumberTheory.Transcendence.Schanuel.Discrepancy

/-! Optional integrated route: the upstream discrepancy theorem is separate from
our conditional mathematical proof. It must not be used as an unproved axiom. -/
namespace LambertSchanuel

theorem discrepancy_realization (f : ℂ →+ ℂ) :
    ∃ d : Derivation ℚ ℂ ℂ, ∀ z : ℂ,
      d z - d (Complex.exp z) / Complex.exp z = f z := by
  exact OAI.NumberTheory.Transcendence.Schanuel.exists_derivation_discrepancy_eq f

#print axioms LambertSchanuel.discrepancy_realization

end LambertSchanuel

import LambertSchanuel.SchanuelBridge
import LambertSchanuel.MainTheorems
import LambertSchanuel.PiE

/-! Optional external composition; only certified if the full pinned
upstream dependency closure and this module pass the integrated audit. -/
namespace LambertSchanuel

theorem integrated_strongField : StrongFieldGoal :=
  strongFieldGoal_of_schanuel schanuel_verified

theorem integrated_classification : ∀ (n : ℕ) (E : EqFamily n), E.ClassificationGoal :=
  classificationGoal_of_schanuel schanuel_verified

theorem integrated_algebraicRelations : AlgebraicRelationsGoal :=
  algebraicRelationsGoal_of_schanuel schanuel_verified

theorem integrated_pi_add_e : Transcendental ℚ (Real.pi + Real.exp 1) :=
  pi_add_e_transcendental schanuel_verified

end LambertSchanuel

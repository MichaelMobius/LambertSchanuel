import Mathlib
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

namespace LambertSchanuel

/-- A direct consequence of algebraic independence, without assuming
the full Schanuel inequality. -/
theorem pi_add_e_of_independence
    (h : AlgebraicIndependent ℚ (![Real.exp 1, Real.pi] : Fin 2 → ℝ)) :
    Transcendental ℚ (Real.pi + Real.exp 1) := by
  let b : Fin 2 → ℝ := ![Real.exp 1, Real.pi]
  let K := IntermediateField.adjoin ℚ ({Real.pi} : Set ℝ)
  have hb : AlgebraicIndependent ℚ b := h
  have ht : Transcendental
      (IntermediateField.adjoin ℚ (b '' ({1} : Set (Fin 2)))) (b 0) := by
    apply IntermediateField.transcendental_adjoin_iff.mpr
    exact hb.transcendental_adjoin (by simp)
  have he : Transcendental K (Real.exp 1) := by
    rw [Set.image_singleton] at ht
    exact ht
  intro hs
  have hsK : IsAlgebraic K (Real.pi + Real.exp 1) := hs.extendScalars (algebraMap ℚ K).injective
  have hpK : IsAlgebraic K Real.pi :=
    isAlgebraic_algebraMap (R := ↥K) (A := ℝ)
      ⟨Real.pi, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  apply he
  have hh := hsK.sub hpK
  convert hh using 1 <;> ring

end LambertSchanuel

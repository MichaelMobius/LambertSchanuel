import LambertSchanuel.JointIndependence

/-! A direct consequence of Schanuel, independent of the classification
theorem. The conjecture is an explicit hypothesis, not a local axiom. -/
namespace LambertSchanuel
open Complex

/-- Schanuel applied to 1 and πi excludes algebraicity of π + exp(1). -/
theorem pi_add_e_complex_transcendental (hSC : SchanuelConjecture) :
    Transcendental ℚ ((Real.pi : ℂ) + Complex.exp 1) := by
  intro hsum
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  let z : Fin 2 → ℂ := ![1, (Real.pi : ℂ) * I]
  have hli : LinearIndependent ℚ z := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hre := congrArg Complex.re hst
    have him := congrArg Complex.im hst
    simp [z, Real.pi_ne_zero] at hre him
    exact ⟨hre, him⟩
  have h := hSC 2 z hli
  obtain ⟨y, hy, hyE⟩ := exists_algIndep_of_le_trdeg _ h
  let K := IntermediateField.adjoin ℚ ({(Real.pi : ℂ)} : Set ℂ)
  have hπK : IsIntegral K (Real.pi : ℂ) :=
    isIntegral_algebraMap (x := (⟨_, IntermediateField.mem_adjoin_simple_self ℚ _⟩ : K))
  have hs : IsAlgebraic K ((Real.pi : ℂ) + Complex.exp 1) := hsum.extendScalars (algebraMap ℚ K).injective
  have he : IsAlgebraic K (Complex.exp 1) := by
    have hh := hs.sub hπK.isAlgebraic
    convert hh using 1 <;> ring
  have hgen : ∀ s ∈ Set.range z ∪ Set.range (Complex.exp ∘ z), IsAlgebraic K s := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i
    · exact isAlgebraic_one
    · exact (hπK.mul (Complex.isIntegral_I K)).isAlgebraic
    · exact he
    · show IsAlgebraic K (Complex.exp ((Real.pi : ℂ) * I))
      rw [Complex.exp_pi_mul_I]
      exact isAlgebraic_one.neg
  have hb := card_le_encard_of_algebraic y hy {(Real.pi : ℂ)}
    (fun i => isAlgebraic_of_mem_adjoin hgen (hyE i))
  rw [Set.encard_singleton] at hb
  norm_num at hb

/-- Real formulation of the same conditional transcendence result. -/
theorem pi_add_e_transcendental (hSC : SchanuelConjecture) :
    Transcendental ℚ (Real.pi + Real.exp 1) := by
  intro h
  have hc := h.algHom ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)
  apply pi_add_e_complex_transcendental hSC
  change IsAlgebraic ℚ ((↑(Real.pi + Real.exp 1) : ℂ)) at hc
  simpa only [Complex.ofReal_add, Complex.ofReal_exp, Complex.ofReal_one] using hc

end LambertSchanuel

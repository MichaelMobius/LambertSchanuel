import LambertSchanuel.ProofSteps

/-! A proof candidate for the paper's Lambert corollary from the complete
classification theorem. Classification is an explicit hypothesis, not an axiom. -/
namespace LambertSchanuel

noncomputable def lambertFamily {n : ℕ} (w : Fin n → ℂ)
    (hne : ∀ i, w i * Complex.exp (w i) ≠ 0) : EqFamily n where
  P := fun _ => Polynomial.X
  Q := fun _ => Polynomial.X
  a := fun i => w i * Complex.exp (w i)
  z := w
  P_deg := by intro i; simp
  Q_deg := by intro i; simp
  P_alg := by
    intro j i
    rw [Polynomial.coeff_X]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  Q_alg := by
    intro j i
    rw [Polynomial.coeff_X]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  a_ne := hne
  eqn := by intro i; simp

/-- The full F(i) identifies zero shifts for Lambert, and F(ii) then yields
    algebraic independence of all distinct values outside L. -/
theorem lambert_from_classification
    (hclass : ∀ (n : ℕ) (E : EqFamily n), E.ClassificationGoal) : LambertIndependenceGoal := by
  intro n w hinj harg hne hnot
  let E := lambertFamily w hne
  have haL : ∀ j, E.a j ∈ L := by simpa [E, lambertFamily] using harg
  have htL : ∀ j, E.t j ∉ L := by simpa [E, lambertFamily, EqFamily.t] using hnot
  have hF := hclass n E haL htL
  have hd : ∀ i j : Fin n, i ≠ j → ¬ E.approx i j := by
    intro i j hij h
    change E.s i - E.s j ∈ k at h
    have hr : E.t i - ((1 : ℚ) : ℂ) * E.t j ∈ L := by
      apply k_le_L
      simpa [E, lambertFamily, EqFamily.s, EqFamily.δ, EqFamily.t] using h
    obtain ⟨_, _, ⟨ρ, σ, hρ, hσ, hc⟩, _⟩ := hF.1 i j 1 (by norm_num) hr
    have hρ0 : ρ = 0 := by simpa [E, lambertFamily] using hρ
    have hσ0 : σ = 0 := by simpa [E, lambertFamily] using hσ
    have hw : w i - w j = 0 := by
      simpa [E, lambertFamily, EqFamily.t, hρ0, hσ0] using hc
    exact hij (hinj (sub_eq_zero.mp hw))
  let R : E.Representatives n := {
    cls := id
    rep := id
    section_cls := fun _ => rfl
    covers := fun j => E.approx_refl j
    distinct := hd }
  have hAI := (hF.2.2.1 n R).2.2.1
  simpa [E, R, lambertFamily, Function.comp_def] using hAI

end LambertSchanuel

import LambertSchanuel.FPairwise

/-! # Theorem F(ii): the sign lemma

Suppose `y⁰` is algebraic over `L(x⁰)` (`x⁰` algebraically independent over `L`) through
`m_Y Q_Y(y⁰) + Σ m_i Q_i(x⁰_i) = u`, and
`P_Y(y⁰)^{e_Y} Π P_i(x⁰_i)^{e_i} K₂ = Π P_i(x⁰_i)^{e'_i} K₁` with `K₁, K₂ ≠ 0`.
Then no `i₀` has `e_{i₀} > 0 = e'_{i₀}`: otherwise, evaluating the common monic factor at a
point with `x_{i₀}` a root of `P_{i₀}` and the other coordinates non-roots gives `0 = K₁·(≠0)`. -/
namespace LambertSchanuel

open Polynomial

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem evPt_eval₂_X (x : σ → ℂ) (Q : Polynomial L) (i : σ) :
    evPt x (Q.eval₂ MvPolynomial.C (MvPolynomial.X i)) = (Q.map (algebraMap L ℂ)).eval (x i) := by
  rw [Polynomial.hom_eval₂, eval_map]
  congr 1
  · ext a; simp [evPt]
  · simp [evPt]

theorem map_mapC (x : σ → ℂ) (Q : Polynomial L) :
    (Q.map (MvPolynomial.C : L →+* MvPolynomial σ L)).map (evPt x) = Q.map (algebraMap L ℂ) := by
  rw [Polynomial.map_map]
  congr 1
  ext a
  simp [evPt]

@[simp] theorem eval₂_eval₂_X (x : σ → ℂ) (Q : Polynomial L) (i : σ) :
    MvPolynomial.eval₂ (algebraMap L ℂ) x (Q.eval₂ MvPolynomial.C (MvPolynomial.X i)) =
      (Q.map (algebraMap L ℂ)).eval (x i) := evPt_eval₂_X x Q i

@[simp] theorem map_mapC' (x : σ → ℂ) (Q : Polynomial L) :
    (Q.map (MvPolynomial.C : L →+* MvPolynomial σ L)).map
      (MvPolynomial.eval₂Hom (algebraMap L ℂ) x) = Q.map (algebraMap L ℂ) := map_mapC x Q

theorem sign_lemma {x0 : σ → ℂ} (hx0 : AlgebraicIndependent L x0) {y0 : ℂ}
    (Qy Py : Polynomial L) (hQy : 0 < Qy.natDegree) (ey : ℕ)
    (Qx Px : σ → Polynomial L) (hPx : ∀ i, Px i ≠ 0) (hPdeg : ∀ i, 0 < (Px i).natDegree) {mY : L} (hmY : mY ≠ 0) (mx : σ → L)
    (u : L) (e e' : σ → ℕ) {K1 K2 : L} (hK1 : K1 ≠ 0) (hK2 : K2 ≠ 0)
    (h1 : (mY : ℂ) * (Qy.map (algebraMap L ℂ)).eval y0 +
      ∑ i, (mx i : ℂ) * ((Qx i).map (algebraMap L ℂ)).eval (x0 i) = u)
    (h2 : ((Py.map (algebraMap L ℂ)).eval y0) ^ ey *
        (∏ i, (((Px i).map (algebraMap L ℂ)).eval (x0 i)) ^ e i) * (K2 : ℂ) =
      (∏ i, (((Px i).map (algebraMap L ℂ)).eval (x0 i)) ^ e' i) * (K1 : ℂ))
    (i0 : σ) (hi0 : 0 < e i0) (hdisj : e' i0 = 0) : False := by
  classical
  let Cσ : L →+* MvPolynomial σ L := MvPolynomial.C
  let Xp : σ → Polynomial L → MvPolynomial σ L := fun i Q => Q.eval₂ Cσ (MvPolynomial.X i)
  let f : Polynomial (MvPolynomial σ L) :=
    C (Cσ mY) * Qy.map Cσ - C (Cσ u - ∑ i, Cσ (mx i) * Xp i (Qx i))
  let h : Polynomial (MvPolynomial σ L) :=
    (Py.map Cσ) ^ ey * C ((∏ i, Xp i (Px i) ^ e i) * Cσ K2) -
      C ((∏ i, Xp i (Px i) ^ e' i) * Cσ K1)
  have hinj : Function.Injective Cσ := MvPolynomial.C_injective _ _
  have hlcQ : Qy.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hQy)
  have hflc : f.leadingCoeff = MvPolynomial.C (mY * Qy.leadingCoeff) := by
    have hdeg : (C (Cσ mY) * Qy.map Cσ).natDegree = Qy.natDegree := by
      rw [natDegree_C_mul (by simpa [Cσ] using hmY), natDegree_map_eq_of_injective hinj]
    have hlt : (C (Cσ u - ∑ i, Cσ (mx i) * Xp i (Qx i))).degree <
        (C (Cσ mY) * Qy.map Cσ).degree := by
      rw [degree_eq_natDegree (p := C (Cσ mY) * Qy.map Cσ) (by
        intro h0; rw [h0, natDegree_zero] at hdeg; omega), hdeg]
      exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hQy)
    simp only [f]
    rw [leadingCoeff_sub_of_degree_lt hlt, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_map_of_injective hinj, map_mul]
  have hcne : mY * Qy.leadingCoeff ≠ 0 := mul_ne_zero hmY hlcQ
  have hevf : ∀ (x : σ → ℂ) (y : ℂ), (f.map (evPt x)).eval y =
      (mY : ℂ) * (Qy.map (algebraMap L ℂ)).eval y +
        ∑ i, (mx i : ℂ) * ((Qx i).map (algebraMap L ℂ)).eval (x i) - u := by
    intro x y
    simp only [f, Xp, Cσ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, eval_sub,
      eval_mul, eval_C]
    simp [evPt]
    ring
  have hevh : ∀ (x : σ → ℂ) (y : ℂ), (h.map (evPt x)).eval y =
      ((Py.map (algebraMap L ℂ)).eval y) ^ ey *
        ((∏ i, (((Px i).map (algebraMap L ℂ)).eval (x i)) ^ e i) * (K2 : ℂ)) -
      (∏ i, (((Px i).map (algebraMap L ℂ)).eval (x i)) ^ e' i) * (K1 : ℂ) := by
    intro x y
    simp only [h, Xp, Cσ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, eval_sub, eval_mul, eval_pow, eval_C]
    simp [evPt]
  have hfz : (f.map (evPt x0)).eval y0 = 0 := by rw [hevf, h1, sub_self]
  have hhz : (h.map (evPt x0)).eval y0 = 0 := by rw [hevh, ← mul_assoc, h2, sub_self]
  -- the special point
  have hPx' : ∀ i, (Px i).map (algebraMap L ℂ) ≠ 0 := fun i =>
    (Polynomial.map_ne_zero_iff (algebraMap L ℂ).injective).mpr (hPx i)
  have hdeg0 : 0 < ((Px i0).map (algebraMap L ℂ)).natDegree := by
    rw [natDegree_map_eq_of_injective (algebraMap L ℂ).injective]; exact hPdeg i0
  obtain ⟨r0, hr0⟩ := exists_root_of_pos hdeg0
  have hq : ∀ i, ∃ q : ℚ, ((Px i).map (algebraMap L ℂ)).eval (q : ℂ) ≠ 0 :=
    fun i => exists_rat_nonroot (hPx' i)
  choose q hq using hq
  let x : σ → ℂ := fun i => if i = i0 then r0 else (q i : ℂ)
  obtain ⟨η, -, hη⟩ := pointwise_common_root hx0 f h hcne hflc hfz hhz x
  rw [hevh] at hη
  have hz : ∏ i, (((Px i).map (algebraMap L ℂ)).eval (x i)) ^ e i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [x, hr0, hi0.ne'])
  have hnz : ∏ i, (((Px i).map (algebraMap L ℂ)).eval (x i)) ^ e' i ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    by_cases hi : i = i0
    · subst hi; simp [hdisj]
    · simp only [x, if_neg hi]
      exact pow_ne_zero _ (hq i)
  rw [hz, zero_mul, mul_zero, zero_sub, neg_eq_zero] at hη
  exact (mul_ne_zero hnz (by exact_mod_cast hK1)) hη

end LambertSchanuel

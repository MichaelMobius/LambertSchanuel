import LambertSchanuel.Fidelity
import LambertSchanuel.LindemannBridge
import LambertSchanuel.TheoremE

/-! # Examples, remarks and small claims of manuscript v6 not covered elsewhere

* Example 3.2 (algebraic shifts);
* the remarks after Corollary 4.5: `z` and `-z` are never both solutions, "nonzero" is needed,
  and the imprimitive factorization of `4X²Y² - a`;
* the examples after Corollary 4.5: `(w, 2w)` has transcendence degree one, `±z` collide;
* Proposition 1.8: every common right factor `h` of `P, Q` has `deg h ∣ deg g`;
* the examples of §6: the coprime pair has no nondegenerate collision (unconditionally),
  each solution of `ze^z = 1` gives a collision with `z²e^z = 4`, and the degenerate example;
* §5: the closure in the definition of `W_0` is needed. -/
namespace LambertSchanuel

open Polynomial

theorem isAlgebraic_coeff_X_add_C_one (i : ℕ) : IsAlgebraic ℚ ((X + C 1 : ℂ[X]).coeff i) := by
  rw [coeff_add, coeff_X, coeff_C]
  split_ifs <;> first | simp [isAlgebraic_zero, isAlgebraic_one] | (exfalso; omega)

theorem isAlgebraic_coeff_X (i : ℕ) : IsAlgebraic ℚ ((X : ℂ[X]).coeff i) := by
  rw [coeff_X]
  split_ifs <;> simp [isAlgebraic_zero, isAlgebraic_one]

theorem isAlgebraic_coeff_X_pow (n i : ℕ) : IsAlgebraic ℚ ((X ^ n : ℂ[X]).coeff i) := by
  rw [coeff_X_pow]
  split_ifs <;> simp [isAlgebraic_zero, isAlgebraic_one]

/-- **Example 3.2.** For `(z+1)e^z = a` with `a` algebraic and `z ≠ 0`, the number `w = z+1`
solves `we^w = ea`, both exponents lie outside `𝕃`, and `t₂ - t₁ = 1`. -/
theorem example_3_2 (hSC : SchanuelConjecture) {a z : ℂ} (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0)
    (hz : z ≠ 0) (h : (z + 1) * Complex.exp z = a) :
    (z + 1) * Complex.exp (z + 1) = Complex.exp 1 * a ∧ Complex.exp 1 * a ∈ L ∧
      z ∉ L ∧ z + 1 ∉ L ∧ (z + 1) - z = 1 := by
  have hzL : z ∉ L := by
    have := not_mem_L_of_algebraic_data hSC (P := X + C 1) (Q := X)
      (by rw [natDegree_X_add_C]; norm_num) (by rw [natDegree_X]; norm_num)
      isAlgebraic_coeff_X_add_C_one isAlgebraic_coeff_X ha ha0
      (by simpa using h) (by simpa using hz)
    simpa using this.2
  refine ⟨?_, L.mul_mem (L_isExpLogClosed.exp_mem _ L.one_mem) (algebraic_mem_L ha), hzL,
    fun h1 => hzL ?_, by ring⟩
  · rw [Complex.exp_add, ← h]
    ring
  · have := L.sub_mem h1 L.one_mem
    simpa using this

/-- **Remark after Corollary 4.5.** `z` and `-z` are never both nonzero solutions of
`P(z)e^z = a`. -/
theorem no_opposite_solutions (hSC : SchanuelConjecture) (P : ℂ[X]) (hP : 0 < P.natDegree)
    (hPalg : ∀ i, IsAlgebraic ℚ (P.coeff i)) {a : ℂ} (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0)
    {z : ℂ} (hz0 : z ≠ 0) (h1 : P.eval z * Complex.exp z = a)
    (h2 : P.eval (-z) * Complex.exp (-z) = a) : False := by
  have hne : z ≠ -z := by
    intro e
    apply hz0
    have h2z : (2 : ℂ) * z = 0 := by linear_combination e
    simpa using h2z
  have hinj : Function.Injective ![z, -z] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hind := marker_independence_of_schanuel hSC P hP hPalg ha ha0 ![z, -z] hinj
    (by intro j; fin_cases j <;> simp [hz0]) (by intro j; fin_cases j <;> simp [h1, h2])
  have hli := hind.linearIndependent
  have := (LinearIndependent.pair_iff.mp hli) 1 1 (by simp)
  exact one_ne_zero this.1

/-- **Remark after Corollary 4.5.** The hypothesis "nonzero" is needed: `0` solves
`(z+1)e^z = 1`, and `0` is not algebraically independent over `𝕃`. -/
theorem nonzero_needed :
    (X + C 1 : ℂ[X]).eval 0 * Complex.exp 0 = 1 ∧ ¬ AlgebraicIndependent L ![(0 : ℂ)] := by
  refine ⟨by simp, fun hind => ?_⟩
  exact hind.linearIndependent.ne_zero 0 (by simp)

/-- **Remark after Corollary 4.5.** For `z²e^z = a` the curve `p(2X, Y²)` factors:
`4X²Y² - a = (2XY - s)(2XY + s)` with `s² = a`. -/
theorem imprimitive_factorization {R : Type*} [CommRing R] (x y s : R) :
    (2 * x) ^ 2 * y ^ 2 - s ^ 2 = (2 * x * y - s) * (2 * x * y + s) := by
  ring

/-- **Example after Corollary 4.5.** `±z` with `z² e^{z²} = 1` have the same exponent. -/
theorem opposite_collide (z : ℂ) : (X ^ 2 : ℂ[X]).eval z = (X ^ 2 : ℂ[X]).eval (-z) := by
  simp

/-- The equation family `{ze^z = 1, z²e^z = 4}` of the example after Corollary 4.5. -/
noncomputable def exampleFamily (w : ℂ) (hw : w * Complex.exp w = 1) : EqFamily 2 where
  P := ![X, X ^ 2]
  Q := ![X, X]
  a := ![1, 4]
  z := ![w, 2 * w]
  P_deg := by intro j; fin_cases j <;> simp
  Q_deg := by intro j; fin_cases j <;> simp
  P_alg := by
    intro j i; fin_cases j
    · exact isAlgebraic_coeff_X i
    · exact isAlgebraic_coeff_X_pow 2 i
  Q_alg := by intro j i; fin_cases j <;> exact isAlgebraic_coeff_X i
  a_ne := by intro j; fin_cases j <;> norm_num
  eqn := by
    intro j; fin_cases j
    · simpa using hw
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, eval_pow, eval_X]
      have : Complex.exp (2 * w) = Complex.exp w ^ 2 := by
        rw [← Complex.exp_nat_mul]; norm_num
      rw [this]
      linear_combination (4 * w * Complex.exp w + 4) * hw

/-- **Example after Corollary 4.5.** With `we^w = 1`, the numbers `w` and `2w` solve
`ze^z = 1` and `z²e^z = 4`, share the normalized exponent `w`, and together have
transcendence degree one over `𝕃`. -/
theorem example_w_2w (hSC : SchanuelConjecture) {w : ℂ} (hw : w * Complex.exp w = 1) :
    (2 * w) ^ 2 * Complex.exp (2 * w) = 4 ∧
      Algebra.trdeg L (IntermediateField.adjoin L (Set.range ![w, 2 * w])) = 1 := by
  let E := exampleFamily w hw
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have hEq := E.eqn 1
  refine ⟨by simpa [E, exampleFamily] using hEq, ?_⟩
  have hs : E.s 0 = w ∧ E.s 1 = w := by
    simp only [EqFamily.s, EqFamily.t, EqFamily.δ, E, exampleFamily]
    constructor
    · simp
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, eval_X, natDegree_X,
        natDegree_pow, Nat.cast_ofNat, Nat.cast_one]
      push_cast
      field_simp
  have hcard : (Finset.univ.image E.s).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨w, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · exact hs.1
      · exact hs.2
    · rintro rfl; exact ⟨0, hs.1⟩
  have ht : ∀ j, E.t j ≠ 0 := by
    intro j; fin_cases j
    · simpa [EqFamily.t, E, exampleFamily] using hw0
    · simpa [EqFamily.t, E, exampleFamily] using hw0
  have ha : ∀ j, IsAlgebraic ℚ (E.a j) := by
    intro j; fin_cases j
    · simpa [E, exampleFamily] using isAlgebraic_one
    · simpa [E, exampleFamily] using (isAlgebraic_natCast (R := ℚ) (A := ℂ) 4)
  have := trdeg_eq_card_s_of_schanuel hSC E ha ht
  rw [hcard, Nat.cast_one] at this
  exact this

/-- **Proposition 1.8, maximality of `g`.** Every common right factor `h` of `P` and `Q`
satisfies `deg h ∣ deg g` for the polynomial generator `g` of `k(P, Q)`. -/
theorem natDegree_dvd_generator {P Q h g : Polynomial k} (P' Q' : Polynomial k)
    (hP : P = P'.comp h) (hQ : Q = Q'.comp h)
    (hg : fieldPQ P Q = IntermediateField.adjoin k {algebraMap (Polynomial k) (RatFunc k) g}) :
    h.natDegree ∣ g.natDegree := by
  let H := IntermediateField.adjoin k {algebraMap (Polynomial k) (RatFunc k) h}
  have hmem : ∀ R : Polynomial k, algebraMap (Polynomial k) (RatFunc k) (R.comp h) ∈ H := by
    intro R
    have e : algebraMap (Polynomial k) (RatFunc k) (R.comp h) =
        Polynomial.aeval (algebraMap (Polynomial k) (RatFunc k) h) R := by
      rw [Polynomial.comp_eq_aeval, Polynomial.aeval_algebraMap_apply]
    rw [e]
    exact IntermediateField.algebra_adjoin_le_adjoin k _
      (Polynomial.aeval_mem_adjoin_singleton k _)
  have hle : fieldPQ P Q ≤ H := by
    unfold fieldPQ
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | hx)
    · rw [hP]; exact hmem P'
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      rw [hQ]; exact hmem Q'
  have h1 := IntermediateField.relfinrank_mul_finrank_top hle
  rw [finrank_adjoin_poly] at h1
  rw [natDegree_eq_finrank_of_generator hg, ← h1]
  exact dvd_mul_left _ _

/-- **§6, coprime example.** `ue^{u²} = 1` and `we^w = 1` have no nondegenerate collision:
equal normalized exponents mean `w = 2u²`, which is impossible. Unconditional. -/
theorem example_coprime_no_collision {u w : ℂ} (hu : u * Complex.exp (u ^ 2) = 1)
    (hw : w * Complex.exp w = 1) (hs : w = 2 * u ^ 2) : False := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have he : Complex.exp w = Complex.exp (u ^ 2) ^ 2 := by
    rw [hs, ← Complex.exp_nat_mul]; push_cast; ring_nf
  rw [he, hs] at hw
  have : (2 : ℂ) * (u * Complex.exp (u ^ 2)) ^ 2 = 1 := by linear_combination hw
  rw [hu] at this
  norm_num at this

/-- **§6, common-factor example.** Each solution `w` of `ze^z = 1` gives the nondegenerate
collision `(w, 2w)` with `z²e^z = 4`: normalized exponents `w/1 = 2w/2`. -/
theorem example_common_factor_collision {w : ℂ} (hw : w * Complex.exp w = 1) :
    w ≠ 0 ∧ (2 * w) ^ 2 * Complex.exp (2 * w) = 4 ∧ w / 1 = (2 * w) / 2 := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  refine ⟨hw0, ?_, by ring⟩
  have : Complex.exp (2 * w) = Complex.exp w ^ 2 := by
    rw [← Complex.exp_nat_mul]; norm_num
  rw [this]
  linear_combination (4 * w * Complex.exp w + 4) * hw

/-- **§6, degenerate example.** `(z+1)e^z = 1` and `(w+2)e^w = 2` share `z = w = 0`. -/
theorem example_degenerate : ((0 : ℂ) + 1) * Complex.exp 0 = 1 ∧ ((0 : ℂ) + 2) * Complex.exp 0 = 2 := by
  simp

/-- **§5.** The closure in the definition of `W_0` is needed: the projection of `xy = 1`
to the `x`-line is `ℂ \ {0}`. -/
theorem projection_hyperbola : {x : ℂ | ∃ y, x * y = 1} = {x | x ≠ 0} := by
  ext x
  constructor
  · rintro ⟨y, hy⟩ rfl; simp at hy
  · intro hx; exact ⟨x⁻¹, mul_inv_cancel₀ hx⟩

end LambertSchanuel

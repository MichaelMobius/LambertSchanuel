import LambertSchanuel.InfiniteFibres
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A differential-algebraic obstruction to finite-zero Hadamard
factorizations. The proof does not assume Schanuel, nor the analytic
factorization theorem. -/
namespace LambertSchanuel
open Polynomial

/-- The logarithmic derivative of a nonzero rational function cannot
be the derivative of a nonconstant polynomial. -/
theorem polynomial_log_derivative_obstruction (A B Q : ℂ[X])
    (hA : A ≠ 0) (hB : B ≠ 0) (hQ : 0 < Q.natDegree) :
    B.derivative * A - B * A.derivative ≠ B * A * Q.derivative := by
  intro he
  have hQ' : Q.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr hQ.ne'
  let R := B * A * Q.derivative
  have hR : R ≠ 0 := mul_ne_zero (mul_ne_zero hB hA) hQ'
  have hn : R.natDegree = B.natDegree + A.natDegree + Q.derivative.natDegree := by
    dsimp [R]
    rw [Polynomial.natDegree_mul (mul_ne_zero hB hA) hQ',
      Polynomial.natDegree_mul hB hA]
  have h₁ : (B.derivative * A).coeff R.natDegree = 0 := by
    by_cases h : B.derivative = 0
    · simp [h]
    · have hp := Polynomial.natDegree_derivative_lt (Polynomial.derivative_ne_zero.mp h)
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Polynomial.natDegree_mul h hA, hn]
      omega
  have h₂ : (B * A.derivative).coeff R.natDegree = 0 := by
    by_cases h : A.derivative = 0
    · simp [h]
    · have hp := Polynomial.natDegree_derivative_lt (Polynomial.derivative_ne_zero.mp h)
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Polynomial.natDegree_mul hB h, hn]
      omega
  have hc := congrArg (fun p : ℂ[X] => p.coeff R.natDegree) he
  change (B.derivative * A - B * A.derivative).coeff R.natDegree =
    R.coeff R.natDegree at hc
  rw [Polynomial.coeff_sub, h₁, h₂, sub_zero, ← Polynomial.leadingCoeff] at hc
  exact (Polynomial.leadingCoeff_ne_zero.mpr hR) hc.symm

/-- Differentiate a polynomial times an exponential of a polynomial. -/
theorem hasDerivAt_poly_exp (A Q : ℂ[X]) (z : ℂ) :
    HasDerivAt (fun x => A.eval x * Complex.exp (Q.eval x))
      ((A.derivative + A * Q.derivative).eval z * Complex.exp (Q.eval z)) z := by
  have hd := (A.hasDerivAt z).mul ((Complex.hasDerivAt_exp (Q.eval z)).comp z (Q.hasDerivAt z))
  change HasDerivAt (fun x => A.eval x * Complex.exp (Q.eval x))
    (A.derivative.eval z * Complex.exp (Q.eval z) +
      A.eval z * (Complex.exp (Q.eval z) * Q.derivative.eval z)) z at hd
  convert hd using 1 <;> simp only [Polynomial.eval_add, Polynomial.eval_mul] <;> ring

/-- No nonzero rational function equals the exponential of a nonconstant
complex polynomial. Stated without division to include all complex points. -/
theorem no_rational_polynomial_exponential (A B Q : ℂ[X])
    (hQ : 0 < Q.natDegree)
    (h : ∀ z : ℂ, A.eval z * Complex.exp (Q.eval z) = B.eval z) :
    A = 0 ∧ B = 0 := by
  by_cases hA : A = 0
  · refine ⟨hA, Polynomial.funext ?_⟩
    intro z
    simpa [hA] using (h z).symm
  have hB : B ≠ 0 := by
    intro hB
    apply hA
    apply Polynomial.funext
    intro z
    have hz := h z
    rw [hB, Polynomial.eval_zero] at hz
    simpa only [Polynomial.eval_zero] using (mul_eq_zero.mp hz).resolve_right (Complex.exp_ne_zero _)
  have he : B.derivative * A - B * A.derivative = B * A * Q.derivative := by
    apply Polynomial.funext
    intro z
    have hd := hasDerivAt_poly_exp A Q z
    rw [show (fun x => A.eval x * Complex.exp (Q.eval x)) = B.eval from funext h] at hd
    have hd' := hd.unique (B.hasDerivAt z)
    simp only [Polynomial.eval_add, Polynomial.eval_mul] at hd'
    simp only [Polynomial.eval_sub, Polynomial.eval_mul]
    linear_combination -(A.eval z) * hd' +
      (A.derivative.eval z + A.eval z * Q.derivative.eval z) * h z
  exact False.elim (polynomial_log_derivative_obstruction A B Q hA hB hQ he)

/-- An exponential-polynomial minus a nonzero constant cannot be a
polynomial times a single exponential of a polynomial. This is the
algebraic contradiction needed after the finite-zero factorization. -/
theorem no_single_exp_factorization (P Q R S : ℂ[X])
    (hP : P ≠ 0) (hQ : 0 < Q.natDegree) (hR : R ≠ 0)
    (a : ℂ) (ha : a ≠ 0)
    (h : ∀ z : ℂ, P.eval z * Complex.exp (Q.eval z) - a =
      R.eval z * Complex.exp (S.eval z)) : False := by
  let U := P.derivative + P * Q.derivative
  let V := R.derivative + R * S.derivative
  have hd (z : ℂ) : U.eval z * Complex.exp (Q.eval z) =
      V.eval z * Complex.exp (S.eval z) := by
    have h₁ := (hasDerivAt_poly_exp P Q z).sub_const a
    rw [show (fun x => P.eval x * Complex.exp (Q.eval x) - a) =
      (fun x => R.eval x * Complex.exp (S.eval x)) from funext h] at h₁
    exact h₁.unique (hasDerivAt_poly_exp R S z)
  have hrel (z : ℂ) : (U * R - V * P).eval z * Complex.exp (Q.eval z) =
      (C (-a) * V).eval z := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    linear_combination R.eval z * hd z - V.eval z * h z
  obtain ⟨hUR, hV⟩ := no_rational_polynomial_exponential _ _ Q hQ hrel
  have hV0 : V = 0 := (mul_eq_zero.mp hV).resolve_left (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr ha))
  have hU0 : U = 0 := by
    rw [hV0, zero_mul, sub_zero] at hUR
    exact (mul_eq_zero.mp hUR).resolve_right hR
  have hq' := Polynomial.derivative_ne_zero.mpr hQ.ne'
  have hpq : P * Q.derivative ≠ 0 := mul_ne_zero hP hq'
  by_cases hp : P.derivative = 0
  · exact hpq (by simpa [U, hp] using hU0)
  · have hlt := Polynomial.natDegree_derivative_lt (Polynomial.derivative_ne_zero.mp hp)
    have hdeg : P.derivative.natDegree < (P * Q.derivative).natDegree := by
      rw [Polynomial.natDegree_mul hP hq']
      omega
    have he : U.natDegree = (P * Q.derivative).natDegree :=
      Polynomial.natDegree_add_eq_right_of_natDegree_lt hdeg
    rw [hU0, Polynomial.natDegree_zero] at he
    omega

/-- Exact remaining analytic premise, separated from the algebraic proof:
a nonzero entire exponential-polynomial with finitely many zeros admits
a polynomial times exponential-of-polynomial factorization. -/
def FiniteZeroExpPolynomialFactorization : Prop :=
  ∀ (P Q : ℂ[X]) (a : ℂ), P ≠ 0 → 0 < Q.natDegree → a ≠ 0 →
    {z : ℂ | P.eval z * Complex.exp (Q.eval z) = a}.Finite →
    ∃ R S : ℂ[X], R ≠ 0 ∧ ∀ z : ℂ,
      P.eval z * Complex.exp (Q.eval z) - a = R.eval z * Complex.exp (S.eval z)

/-- The finite-zero factorization premise alone implies infinitude.
It is an explicit hypothesis, not an axiom. -/
theorem infinite_exp_poly_solutions_of_factorization
    (hF : FiniteZeroExpPolynomialFactorization)
    (P Q : ℂ[X]) (a : ℂ) (hP : P ≠ 0) (hQ : 0 < Q.natDegree) (ha : a ≠ 0) :
    {z : ℂ | P.eval z * Complex.exp (Q.eval z) = a}.Infinite := by
  intro hfin
  obtain ⟨R, S, hR, he⟩ := hF P Q a hP hQ ha hfin
  exact no_single_exp_factorization P Q R S hP hQ hR a ha he

/-- Discard the finitely many zero exponents, then apply the already
certified fibre lifting to obtain the infinitude conclusion of E. -/
theorem infinite_E_collisions_of_factorization
    (hF : FiniteZeroExpPolynomialFactorization)
    (A B g : ℂ[X]) (a : ℂ) (hA : A ≠ 0)
    (hB : 0 < B.natDegree) (hg : 2 ≤ g.natDegree) (ha : a ≠ 0) :
    {p : ℂ × ℂ | p.1 ≠ p.2 ∧
      (A.comp g).eval p.1 * Complex.exp ((B.comp g).eval p.1) = a ∧
      (A.comp g).eval p.2 * Complex.exp ((B.comp g).eval p.2) = a ∧
      (B.comp g).eval p.1 = (B.comp g).eval p.2 ∧ (B.comp g).eval p.1 ≠ 0}.Infinite := by
  classical
  have hS := infinite_exp_poly_solutions_of_factorization hF A B a hA hB ha
  have hB0 : B ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hB
    omega
  have hfin : Set.Finite {y : ℂ | B.eval y = 0} := by
    refine B.roots.toFinset.finite_toSet.subset ?_
    intro x hx
    change x ∈ B.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hB0]
    exact hx
  apply infinite_collisions_of_reduced_solutions A B g hg a
  exact (hS.sdiff hfin).mono (by intro x hx; exact ⟨hx.1, hx.2⟩)

end LambertSchanuel

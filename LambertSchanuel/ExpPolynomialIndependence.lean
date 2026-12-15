import LambertSchanuel.ExpPolynomialObstruction
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Polynomial coefficients of exponentials with distinct exponents
modulo constants are linearly independent. This is the differential
algebraic part of the general exponential-polynomial zero theorem. -/
namespace LambertSchanuel
open Polynomial
open scoped BigOperators

/-- Elimination of one exponential cannot annihilate another whose
exponent differs by a nonconstant polynomial. -/
theorem exp_poly_elimination_ne_zero (A B U V : ℂ[X])
    (hA : A ≠ 0) (hB : B ≠ 0) (hUV : 0 < (U - V).natDegree) :
    A * (B.derivative + B * V.derivative) -
      (A.derivative + A * U.derivative) * B ≠ 0 := by
  intro he
  have he' := sub_eq_zero.mp he
  apply polynomial_log_derivative_obstruction A B (U - V) hA hB hUV
  rw [Polynomial.derivative_sub]
  linear_combination he'

/-- Independence of a finite nonempty family of polynomial exponentials.
Each coefficient must be nonzero and exponents differ nontrivially. -/
theorem exp_poly_sum_not_identically_zero {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A Q : ι → ℂ[X])
    (hne : s.Nonempty) (hA : ∀ i ∈ s, A i ≠ 0)
    (hQ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 < (Q i - Q j).natDegree) :
    ¬ ∀ z : ℂ, (∑ i ∈ s, (A i).eval z * Complex.exp ((Q i).eval z)) = 0 := by
  induction s using Finset.induction_on generalizing A with
  | empty => exact False.elim (by simpa using hne)
  | @insert i s hi ih =>
    intro he
    let D : ι → ℂ[X] := fun j => (A j).derivative + A j * (Q j).derivative
    have hder (z : ℂ) :
        (∑ j ∈ insert i s, (D j).eval z * Complex.exp ((Q j).eval z)) = 0 := by
      have hd : HasDerivAt
          (fun w : ℂ => ∑ j ∈ insert i s, (A j).eval w * Complex.exp ((Q j).eval w))
          (∑ j ∈ insert i s, (D j).eval z * Complex.exp ((Q j).eval z)) z :=
        HasDerivAt.fun_sum (fun j _ => hasDerivAt_poly_exp (A j) (Q j) z)
      rw [show (fun w : ℂ => ∑ j ∈ insert i s, (A j).eval w *
        Complex.exp ((Q j).eval w)) = fun _ => 0 from funext he] at hd
      exact hd.unique (hasDerivAt_const z (0 : ℂ))
    by_cases hs : s.Nonempty
    · let B : ι → ℂ[X] := fun j => A i * D j - D i * A j
      have hB (j : ι) (hj : j ∈ s) : B j ≠ 0 := by
        exact exp_poly_elimination_ne_zero (A i) (A j) (Q i) (Q j)
          (hA i (Finset.mem_insert_self _ _))
          (hA j (Finset.mem_insert_of_mem hj))
          (hQ i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
            (fun hij => hi (hij.symm ▸ hj)))
      apply ih B hs hB
        (fun j hj k hk hjk => hQ j (Finset.mem_insert_of_mem hj)
          k (Finset.mem_insert_of_mem hk) hjk)
      intro z
      have h0 := he z
      have h1 := hder z
      rw [Finset.sum_insert hi] at h0 h1
      simp only [B, Polynomial.eval_sub, Polynomial.eval_mul, sub_mul, mul_assoc,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      linear_combination (A i).eval z * h1 - (D i).eval z * h0
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      have hAz : ∀ z : ℂ, (A i).eval z = 0 := by
        intro z
        have h := he z
        rw [Finset.sum_insert hi, hse, Finset.sum_empty, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right (Complex.exp_ne_zero _)
      apply hA i (Finset.mem_insert_self _ _)
      apply Polynomial.funext
      intro z
      simpa using hAz z

end LambertSchanuel

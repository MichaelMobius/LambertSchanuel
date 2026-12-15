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

/-- A sum with at least two distinct exponent classes cannot equal a
single polynomial times a polynomial exponential. -/
theorem exp_poly_sum_no_single_factor {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A Q : ι → ℂ[X]) (R S : ℂ[X])
    (hR : R ≠ 0) (hA : ∀ i ∈ s, A i ≠ 0)
    (hQ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 < (Q i - Q j).natDegree)
    (htwo : ∃ i ∈ s, ∃ j ∈ s, i ≠ j)
    (he : ∀ z : ℂ, (∑ i ∈ s, (A i).eval z * Complex.exp ((Q i).eval z)) =
      R.eval z * Complex.exp (S.eval z)) : False := by
  classical
  let D : ι → ℂ[X] := fun i => (A i).derivative + A i * (Q i).derivative
  let T := R.derivative + R * S.derivative
  let B : ι → ℂ[X] := fun i => R * D i - T * A i
  have hd (z : ℂ) : (∑ i ∈ s, (D i).eval z * Complex.exp ((Q i).eval z)) =
      T.eval z * Complex.exp (S.eval z) := by
    have hh : HasDerivAt
        (fun w : ℂ => ∑ i ∈ s, (A i).eval w * Complex.exp ((Q i).eval w))
        (∑ i ∈ s, (D i).eval z * Complex.exp ((Q i).eval z)) z :=
      HasDerivAt.fun_sum (fun i _ => hasDerivAt_poly_exp (A i) (Q i) z)
    rw [show (fun w : ℂ => ∑ i ∈ s, (A i).eval w * Complex.exp ((Q i).eval w)) =
      (fun w => R.eval w * Complex.exp (S.eval w)) from funext he] at hh
    exact hh.unique (hasDerivAt_poly_exp R S z)
  have hz (z : ℂ) : (∑ i ∈ s, (B i).eval z * Complex.exp ((Q i).eval z)) = 0 := by
    simp only [B, Polynomial.eval_sub, Polynomial.eval_mul, sub_mul, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    linear_combination R.eval z * hd z - T.eval z * he z
  let u := s.filter (fun i => B i ≠ 0)
  have hsub : u ⊆ s := Finset.filter_subset _ _
  have hu : u.Nonempty := by
    obtain ⟨i, hi, j, hj, hij⟩ := htwo
    by_cases h : 0 < (S - Q i).natDegree
    · exact ⟨i, Finset.mem_filter.mpr ⟨hi,
        exp_poly_elimination_ne_zero R (A i) S (Q i) hR (hA i hi) h⟩⟩
    · have h' : 0 < (S - Q j).natDegree := by
        by_contra! hbad
        have hdi := Polynomial.derivative_eq_zero.mpr (by omega : (S - Q i).natDegree = 0)
        have hdj := Polynomial.derivative_eq_zero.mpr (by omega : (S - Q j).natDegree = 0)
        rw [Polynomial.derivative_sub, sub_eq_zero] at hdi hdj
        have hdij : (Q i - Q j).derivative = 0 := by
          rw [Polynomial.derivative_sub, ← hdi, ← hdj, sub_self]
        have := Polynomial.derivative_eq_zero.mp hdij
        have hpos := hQ i hi j hj hij
        omega
      exact ⟨j, Finset.mem_filter.mpr ⟨hj,
        exp_poly_elimination_ne_zero R (A j) S (Q j) hR (hA j hj) h'⟩⟩
  apply exp_poly_sum_not_identically_zero u B Q hu
    (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun i hi j hj hij => hQ i (hsub hi) j (hsub hj) hij)
  intro z
  rw [Finset.sum_subset hsub]
  · exact hz z
  · intro i hi hni
    have hb : B i = 0 := by
      by_contra hn
      exact hni (Finset.mem_filter.mpr ⟨hi, hn⟩)
    simp [hb]

end LambertSchanuel

import LambertSchanuel.NormResultant

/-! Root-support obstruction for the one-variable norm strategy in F.
The polynomial equality is the denominator-cleared norm identity; its
derivation in the actual field of exponents remains a separate obligation.
No independence or norm identity is postulated as a global axiom. -/
namespace LambertSchanuel
open Polynomial
open scoped BigOperators

section
variable {K : Type*} [Field K] {ι κ : Type*}

/-- Evaluation of a finite product of polynomial powers. -/
theorem eval_prod_polynomial_powers (s : Finset ι) (p : ι → Polynomial K)
    (m : ι → ℕ) (x : K) :
    (∏ i ∈ s, p i ^ m i).eval x = ∏ i ∈ s, (p i).eval x ^ m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.prod_insert, hi, ih, Polynomial.eval_mul, Polynomial.eval_pow]

/-- Every root of a positively powered factor on one side of a product
identity must occur on the other side (with positive exponent).
This is a necessary consequence of a cleared norm identity. -/
theorem root_occurs_on_other_side (s : Finset ι) (t : Finset κ)
    (p : ι → Polynomial K) (q : κ → Polynomial K)
    (m : ι → ℕ) (n : κ → ℕ) (c x : K) (hc : c ≠ 0)
    (h : (∏ i ∈ s, p i ^ m i) = C c * ∏ j ∈ t, q j ^ n j)
    (i : ι) (hi : i ∈ s) (hm : m i ≠ 0) (hx : (p i).eval x = 0) :
    ∃ j ∈ t, n j ≠ 0 ∧ (q j).eval x = 0 := by
  classical
  have hl : (∏ a ∈ s, (p a).eval x ^ m a) = 0 :=
    Finset.prod_eq_zero hi (by simp [hx, hm])
  have he := congrArg (fun f : Polynomial K => f.eval x) h
  simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_prod_polynomial_powers] at he
  rw [hl] at he
  have hr : (∏ j ∈ t, (q j).eval x ^ n j) = 0 :=
    (mul_eq_zero.mp he.symm).resolve_left hc
  obtain ⟨j, hj, hz⟩ := Finset.prod_eq_zero_iff.mp hr
  have hn : n j ≠ 0 := by
    intro hn
    simp [hn] at hz
  have hq : (q j).eval x = 0 := by
    by_contra hnz
    exact (pow_ne_zero _ hnz) hz
  exact ⟨j, hj, hn, hq⟩

/-- An isolated root rules out a cleared product identity, irrespective
of the positive multiplicities of the factors. -/
theorem no_product_identity_of_isolated_root (s : Finset ι) (t : Finset κ)
    (p : ι → Polynomial K) (q : κ → Polynomial K)
    (m : ι → ℕ) (n : κ → ℕ) (c x : K) (hc : c ≠ 0)
    (i : ι) (hi : i ∈ s) (hm : m i ≠ 0) (hx : (p i).eval x = 0)
    (hsep : ∀ j ∈ t, n j ≠ 0 → (q j).eval x ≠ 0) :
    (∏ a ∈ s, p a ^ m a) ≠ C c * ∏ j ∈ t, q j ^ n j := by
  intro h
  obtain ⟨j, hj, hn, hz⟩ := root_occurs_on_other_side s t p q m n c x hc h i hi hm hx
  exact hsep j hj hn hz

end
end LambertSchanuel

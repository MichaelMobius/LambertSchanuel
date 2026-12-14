import LambertSchanuel.GenericPolynomial

/-! Clearing two remaining factors of a norm identity over a field
of the other exponent coordinates. No analytic or Schanuel hypotheses
are needed for these polynomial steps. -/
namespace LambertSchanuel
open Polynomial

section
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Clear the denominator and recover an identity of polynomials by
evaluation at a transcendental coordinate. -/
theorem clear_two_factor_quotient (x : E) (hx : Transcendental K x)
    (p q : Polynomial K) (m n : ℕ) (c : K)
    (hq : Polynomial.aeval x q ≠ 0)
    (h : (Polynomial.aeval x p) ^ m / (Polynomial.aeval x q) ^ n =
      algebraMap K E c) :
    p ^ m = C c * q ^ n := by
  apply (transcendental_iff_injective.mp hx)
  rw [map_pow, map_mul, Polynomial.aeval_C, map_pow]
  exact (div_eq_iff (pow_ne_zero _ hq)).mp h

/-- Two nonconstant factors with positive powers cannot have a
constant product. -/
theorem polynomial_positive_powers_ne_constant (p q : Polynomial K)
    (hp : 0 < p.natDegree) (hq : 0 < q.natDegree)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (c : K) :
    p ^ m * q ^ n ≠ C c := by
  intro h
  have hp0 : p ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hp
    exact (Nat.lt_irrefl 0) hp
  have hq0 : q ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hq
    exact (Nat.lt_irrefl 0) hq
  have hpl := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hql := Polynomial.leadingCoeff_ne_zero.mpr hq0
  have hd := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_mul'
      (mul_ne_zero
        (Polynomial.leadingCoeff_ne_zero.mpr (pow_ne_zero m hp0))
        (Polynomial.leadingCoeff_ne_zero.mpr (pow_ne_zero n hq0))),
    Polynomial.natDegree_pow' (pow_ne_zero _ hpl),
    Polynomial.natDegree_pow' (pow_ne_zero _ hql),
    Polynomial.natDegree_C] at hd
  have hmpos : 0 < m * p.natDegree := Nat.mul_pos hm hp
  omega

/-- Positive powers cannot multiply to a scalar at a transcendental
coordinate. This eliminates the same-sign case of a minimal relation. -/
theorem no_same_sign_at_transcendental (x : E) (hx : Transcendental K x)
    (p q : Polynomial K) (hp : 0 < p.natDegree) (hq : 0 < q.natDegree)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (c : K) :
    (Polynomial.aeval x p) ^ m * (Polynomial.aeval x q) ^ n ≠
      algebraMap K E c := by
  intro h
  apply polynomial_positive_powers_ne_constant p q hp hq m n hm hn c
  apply (transcendental_iff_injective.mp hx)
  rw [map_mul, map_pow, map_pow, Polynomial.aeval_C]
  exact h

end
end LambertSchanuel

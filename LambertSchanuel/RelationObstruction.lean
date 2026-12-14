import LambertSchanuel.MinimalRelation

/-! A direct bridge from an integer-power identity at a transcendental
point to root matching. Handles both sign patterns, so the caller does
not need to choose a sign or clear denominators by hand. -/
namespace LambertSchanuel
open Polynomial

section
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Every integer power of a nonzero element is the quotient of its
positive and negative parts. -/
theorem zpow_eq_pos_div_neg (a : E) (ha : a ≠ 0) (m : ℤ) :
    a ^ m = a ^ m.toNat / a ^ (-m).toNat := by
  have hm : m = (m.toNat : ℤ) - ((-m).toNat : ℤ) := by omega
  calc
    a ^ m = a ^ ((m.toNat : ℤ) - ((-m).toNat : ℤ)) := congrArg (fun z : ℤ => a ^ z) hm
    _ = _ := by rw [zpow_sub₀ ha, zpow_natCast, zpow_natCast]

/-- Clear signed powers and recover the resulting polynomial identity
from a single transcendental evaluation. -/
theorem cleared_signed_relation (x : E) (hx : Transcendental K x)
    (p q : Polynomial K) (m n : ℤ) (A : K)
    (hp : aeval x p ≠ 0) (hq : aeval x q ≠ 0)
    (h : (aeval x p) ^ m * (aeval x q) ^ n = algebraMap K E A) :
    p ^ m.toNat * q ^ n.toNat =
      C A * (p ^ (-m).toNat * q ^ (-n).toNat) := by
  rw [zpow_eq_pos_div_neg _ hp, zpow_eq_pos_div_neg _ hq, div_mul_div_comm] at h
  have h' := (div_eq_iff (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hq))).mp h
  apply (transcendental_iff_injective.mp hx)
  simpa only [map_mul, map_pow, Polynomial.aeval_C] using h'

/-- In a cleared signed identity with nonzero scalar, any root of the
second factor is a root of the first if its exponent is nonzero.
No sign assumption on the first exponent is required. -/
theorem root_match_of_signed_identity {F : Type*} [Field F]
    (p q : Polynomial F) (m n : ℤ) (A y : F) (hA : A ≠ 0) (hn : n ≠ 0)
    (h : p ^ m.toNat * q ^ n.toNat =
      C A * (p ^ (-m).toNat * q ^ (-n).toNat))
    (hy : q.eval y = 0) : p.eval y = 0 := by
  have he := congrArg (fun f : Polynomial F => f.eval y) h
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, hy] at he
  by_contra hp
  rcases lt_or_gt_of_ne hn with hn' | hn'
  · have hpos : (-n).toNat ≠ 0 := by omega
    have hzero : n.toNat = 0 := by omega
    rw [hzero, pow_zero, mul_one, zero_pow hpos, mul_zero, mul_zero] at he
    exact (pow_ne_zero _ hp) he
  · have hpos : n.toNat ≠ 0 := by omega
    have hzero : (-n).toNat = 0 := by omega
    rw [hzero, pow_zero, mul_one, zero_pow hpos, mul_zero] at he
    exact (mul_ne_zero hA (pow_ne_zero _ hp)) he.symm

/-- Taking degrees in a cleared signed identity retains the signs of both
integer exponents. No coprimality assumption is needed. -/
theorem signed_degree_balance {F : Type*} [Field F]
    (p q : Polynomial F) (m n : ℤ) (A : F)
    (hp : p ≠ 0) (hq : q ≠ 0) (hA : A ≠ 0)
    (h : p ^ m.toNat * q ^ n.toNat =
      C A * (p ^ (-m).toNat * q ^ (-n).toNat)) :
    m * (p.natDegree : ℤ) + n * (q.natDegree : ℤ) = 0 := by
  have hd := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_mul (pow_ne_zero _ hp) (pow_ne_zero _ hq),
    Polynomial.natDegree_C_mul hA,
    Polynomial.natDegree_mul (pow_ne_zero _ hp) (pow_ne_zero _ hq)] at hd
  simp only [Polynomial.natDegree_pow] at hd
  have hd' : (m.toNat : ℤ) * (p.natDegree : ℤ) +
      (n.toNat : ℤ) * (q.natDegree : ℤ) =
      ((-m).toNat : ℤ) * (p.natDegree : ℤ) +
      ((-n).toNat : ℤ) * (q.natDegree : ℤ) := by
    exact_mod_cast hd
  have hm : m = (m.toNat : ℤ) - ((-m).toNat : ℤ) := by omega
  have hn : n = (n.toNat : ℤ) - ((-n).toNat : ℤ) := by omega
  calc
    m * (p.natDegree : ℤ) + n * (q.natDegree : ℤ) =
        ((m.toNat : ℤ) - ((-m).toNat : ℤ)) * (p.natDegree : ℤ) +
        ((n.toNat : ℤ) - ((-n).toNat : ℤ)) * (q.natDegree : ℤ) := by
          conv_lhs => rw [hm, hn]
    _ = 0 := by linear_combination hd'

end

namespace EqFamily
variable {n : ℕ} (E : EqFamily n)

/-- A non-L exponent cannot be a root of its resultant root polynomial. -/
theorem exponentRootPolynomial_eval_ne_of_not_mem_L (j : Fin n)
    (ht : E.t j ∉ L) :
    (exponentRootPolynomial (E.P j) (E.Q j)).eval (E.t j) ≠ 0 := by
  intro h
  obtain ⟨ρ, hρ, he⟩ := (exponentRootPolynomial_eval_zero_iff _ _ _).mp h
  apply ht
  rw [he]
  exact algebraic_mem_L
    (E.image_of_root_algebraic j ρ (Polynomial.isRoot_of_mem_roots hρ))

/-- An actual signed two-factor norm identity at a transcendental
coordinate forces the affine shift to be algebraic. This assembles
coefficient descent, denominator clearing and root comparison. -/
theorem algebraic_shift_of_signed_evaluation
    (K : IntermediateField ℚ ℂ) (hk : k ≤ K) (x v c A : ℂ)
    (hx : Transcendental K x) (hv : IsAlgebraic ℚ v)
    (hc : c ∈ K) (hA : A ∈ K) (hA0 : A ≠ 0)
    (j l : Fin n) (m d : ℤ) (hd : d ≠ 0)
    (hp0 : (exponentRootPolynomial (E.P j) (E.Q j)).eval (v*x+c) ≠ 0)
    (hq0 : (exponentRootPolynomial (E.P l) (E.Q l)).eval x ≠ 0)
    (h : ((exponentRootPolynomial (E.P j) (E.Q j)).eval (v*x+c)) ^ m *
      ((exponentRootPolynomial (E.P l) (E.Q l)).eval x) ^ d = A) :
    IsAlgebraic ℚ c := by
  let R := exponentRootPolynomial (E.P j) (E.Q j)
  let S := exponentRootPolynomial (E.P l) (E.Q l)
  obtain ⟨p, hp, _⟩ := lift_polynomial_of_mem K R
    (fun i => hk (E.exponentRootPolynomial_coeff_mem_k j i))
  obtain ⟨q, hq, _⟩ := lift_polynomial_of_mem K S
    (fun i => hk (E.exponentRootPolynomial_coeff_mem_k l i))
  let vK : K := ⟨v, hk (mem_algebraicClosure_iff.mpr hv)⟩
  let cK : K := ⟨c, hc⟩
  let AK : K := ⟨A, hA⟩
  let p' := p.comp (C vK * X + C cK)
  have hp' : p'.map (algebraMap K ℂ) = R.comp (C v * X + C c) := by
    simp [p', Polynomial.map_comp, hp, vK, cK]
  have hpe : aeval x p' = R.eval (v*x+c) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp', Polynomial.eval_comp]
    simp
  have hqe : aeval x q = S.eval x := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq]
  have he : (aeval x p') ^ m * (aeval x q) ^ d = algebraMap K ℂ AK := by
    rw [hpe, hqe]
    exact h
  have hpoly := cleared_signed_relation x hx p' q m d AK
    (by rw [hpe]; exact hp0) (by rw [hqe]; exact hq0) he
  have hcomplex := congrArg (Polynomial.map (algebraMap K ℂ)) hpoly
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, hp', hq] at hcomplex
  have hpos : 0 < (E.P l).roots.card := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
    exact E.P_deg l
  obtain ⟨σ, hσ⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  let y := (E.Q l).eval σ
  have hroot : S.eval y = 0 :=
    (exponentRootPolynomial_eval_zero_iff _ _ _).mpr ⟨σ, hσ, rfl⟩
  have hmatch := root_match_of_signed_identity (R.comp (C v * X + C c)) S
    m d A y hA0 hd hcomplex hroot
  rw [Polynomial.eval_comp] at hmatch
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at hmatch
  obtain ⟨ρ, hρ, hshift⟩ := (exponentRootPolynomial_eval_zero_iff _ _ _).mp hmatch
  have hc' : c = (E.Q j).eval ρ - v * (E.Q l).eval σ := by
    dsimp [y] at hshift
    rw [← hshift]
    ring
  rw [hc']
  exact (E.image_of_root_algebraic j ρ (Polynomial.isRoot_of_mem_roots hρ)).sub
    (hv.mul (E.image_of_root_algebraic l σ (Polynomial.isRoot_of_mem_roots hσ)))

end EqFamily
end LambertSchanuel

import LambertSchanuel.NormEvaluation
import LambertSchanuel.GenericPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Algebra.BigOperators.Ring.Multiset

/-! The local and global norm identities for F, with all scalar factors
and extension degrees retained. The local irreducibility hypothesis is
explicit; connecting it to the actual exponent field is a separate step. -/
namespace LambertSchanuel
open Polynomial
open scoped BigOperators

/-- An independent coordinate remains transcendental after adjoining any
subset of the other coordinates, even as a field rather than a ring. -/
theorem coordinate_transcendental_over_other_coordinates
    {K E ι : Type*} [Field K] [Field E] [Algebra K E]
    {b : ι → E} (hb : AlgebraicIndependent K b)
    {s : Set ι} {i : ι} (hi : i ∉ s) :
    Transcendental (IntermediateField.adjoin K (b '' s)) (b i) := by
  apply IntermediateField.transcendental_adjoin_iff.mpr
  exact hb.transcendental_adjoin hi

/-- Reverse the sign of each resultant root factor, including multiplicity. -/
theorem exponentRootPolynomial_reverse_product (P Q : Polynomial ℂ) (t : ℂ) :
    (P.roots.map (fun x => Q.eval x - t)).prod =
      (-1 : ℂ) ^ P.natDegree * (exponentRootPolynomial P Q).eval t := by
  rw [eval_exponentRootPolynomial]
  have he : P.roots.map (fun x => Q.eval x - t) =
      (P.roots.map (fun x => t - Q.eval x)).map Neg.neg := by
    rw [Multiset.map_map]
    congr 1
    funext x
    simp [Function.comp_def, neg_sub]
  rw [he, Multiset.prod_map_neg, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree]

section Local
variable {K M : Type*} [Field K] [Field M] [Algebra K M] [Algebra K ℂ]
    [FiniteDimensional K M] [Algebra.IsSeparable K M]

/-- The irreducible simple-extension norm is the specialized resultant
root polynomial, up to its explicitly tracked leading coefficient and sign. -/
theorem specialized_norm_scaled (pb : PowerBasis K M) (p q : Polynomial K)
    (P Q : Polynomial ℂ) (t : ℂ)
    (hp : p.map (algebraMap K ℂ) = P)
    (hq : q.map (algebraMap K ℂ) = Q - C t)
    (hirr : Irreducible q) (hz : Polynomial.aeval pb.gen q = 0) :
    (algebraMap K ℂ q.leadingCoeff) ^ P.natDegree *
      algebraMap K ℂ (Algebra.norm K (Polynomial.aeval pb.gen p)) =
    (-1 : ℂ) ^ (Q.natDegree * P.natDegree) *
      (P.leadingCoeff ^ Q.natDegree *
        ((-1 : ℂ) ^ P.natDegree * (exponentRootPolynomial P Q).eval t)) := by
  have hdP : p.natDegree = P.natDegree := by
    rw [← hp, Polynomial.natDegree_map]
  have hdQ : q.natDegree = Q.natDegree := by
    calc
      q.natDegree = (q.map (algebraMap K ℂ)).natDegree := by
        rw [Polynomial.natDegree_map]
      _ = Q.natDegree := by rw [hq, Polynomial.natDegree_sub_C]
  have h := congrArg (algebraMap K ℂ)
    (resultant_eq_leadingCoeff_pow_mul_norm pb p q hirr hz)
  rw [map_mul, map_pow, ← Polynomial.resultant_map_map (φ := algebraMap K ℂ),
    hp, hq, hdP, hdQ] at h
  rw [← h, resultant_exponent_factorization, exponentRootPolynomial_reverse_product]

/-- Scalar factor isolated from the local norm. It is nonzero whenever
P is nonzero; the denominator is nonzero by irreducibility of q. -/
theorem specialized_norm_factor (pb : PowerBasis K M) (p q : Polynomial K)
    (P Q : Polynomial ℂ) (t : ℂ)
    (hp : p.map (algebraMap K ℂ) = P)
    (hq : q.map (algebraMap K ℂ) = Q - C t)
    (hirr : Irreducible q) (hz : Polynomial.aeval pb.gen q = 0) :
    algebraMap K ℂ (Algebra.norm K (Polynomial.aeval pb.gen p)) =
      (((-1 : ℂ) ^ (Q.natDegree * P.natDegree) *
        (P.leadingCoeff ^ Q.natDegree * (-1 : ℂ) ^ P.natDegree)) /
        (algebraMap K ℂ q.leadingCoeff) ^ P.natDegree) *
      (exponentRootPolynomial P Q).eval t := by
  have hne : (algebraMap K ℂ q.leadingCoeff) ^ P.natDegree ≠ 0 :=
    pow_ne_zero _ (fun h => (Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero)
      ((algebraMap K ℂ).injective (by simpa using h)))
  have hs := specialized_norm_scaled pb p q P Q t hp hq hirr hz
  calc
    algebraMap K ℂ (Algebra.norm K (Polynomial.aeval pb.gen p)) =
      ((-1 : ℂ) ^ (Q.natDegree * P.natDegree) *
        (P.leadingCoeff ^ Q.natDegree *
          ((-1 : ℂ) ^ P.natDegree * (exponentRootPolynomial P Q).eval t))) /
        (algebraMap K ℂ q.leadingCoeff) ^ P.natDegree := by
          apply (eq_div_iff hne).mpr
          rw [mul_comm]
          exact hs
    _ = _ := by ring

end Local

section Global
variable {K M : Type*} [Field K] [Field M] [Algebra K M] [Algebra K ℂ]
    [FiniteDimensional K M]

/-- After taking a global norm, move the nonzero local scalar factors
to the right. The powers e(j) are the degrees of the relative extensions;
they are not assumed equal to each other. -/
theorem norm_product_root_factors {n : ℕ} (p : Fin n → M) (m : Fin n → ℤ)
    (c : K) (B : Fin n → ℂ) (R : Fin n → Polynomial ℂ)
    (t : Fin n → ℂ) (e : Fin n → ℕ)
    (h : (∏ j, p j ^ m j) = algebraMap K M c)
    (hB : ∀ j, B j ≠ 0)
    (hR : ∀ j, algebraMap K ℂ (Algebra.norm K (p j)) =
      (B j * (R j).eval (t j)) ^ e j) :
    (∏ j, ((R j).eval (t j) ^ e j) ^ m j) =
      (algebraMap K ℂ c) ^ Module.finrank K M /
        (∏ j, (B j ^ e j) ^ m j) := by
  have hn := congrArg (algebraMap K ℂ) (norm_product_of_base p m c h)
  simp only [map_prod, map_zpow₀, map_pow] at hn
  simp_rw [hR, mul_pow, mul_zpow] at hn
  rw [Finset.prod_mul_distrib] at hn
  have hne : (∏ j, (B j ^ e j) ^ m j) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact zpow_ne_zero _ (pow_ne_zero _ (hB j))
  apply (eq_div_iff hne).mpr
  rw [mul_comm]
  exact hn

end Global
end LambertSchanuel

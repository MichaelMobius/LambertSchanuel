import LambertSchanuel.ClassificationPrelim
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! Norm and resultant calculations for Theorem F.
The identification of a simple extension's minimal polynomial with a generic
polynomial Q(X)-T is a separate task, not assumed as an established result. -/
namespace LambertSchanuel
open scoped BigOperators
open Polynomial

section Norms

variable {K M : Type*} [Field K] [Field M] [Algebra K M]
  [FiniteDimensional K M]

/-- Taking the norm of an integer-power product whose value is in the base
field. The finite-dimensional hypothesis is essential to the zpow formula. -/
theorem norm_product_of_base {n : ℕ} (p : Fin n → M) (m : Fin n → ℤ)
    (c : K) (h : (∏ j, p j ^ m j) = algebraMap K M c) :
    (∏ j, (Algebra.norm K (p j)) ^ m j) = c ^ Module.finrank K M := by
  have hn := congrArg (Algebra.norm K : M →* K) h
  rw [map_prod, Algebra.norm_algebraMap] at hn
  simpa only [Algebra.norm_zpow] using hn

/-- Transitivity of norms for an element in an intermediate field, with its
precise multiplicity in the larger extension. -/
theorem norm_from_intermediate (J : IntermediateField K M) (x : J) :
    Algebra.norm K (algebraMap J M x) =
      (Algebra.norm K x) ^ Module.finrank J M := by
  rw [← Algebra.norm_norm (S := ↥J), Algebra.norm_algebraMap, map_pow]

/-- Assemble a norm identity from known simple-extension norms and tower
degrees. No irreducibility or resultant identification is asserted here. -/
theorem norm_product_with_factors {n : ℕ}
    (p : Fin n → M) (m : Fin n → ℤ)
    (c : K) (R : Fin n → K) (e : Fin n → ℕ)
    (h : (∏ j, p j ^ m j) = algebraMap K M c)
    (hR : ∀ j, Algebra.norm K (p j) = R j ^ e j) :
    (∏ j, (R j ^ e j) ^ m j) = c ^ Module.finrank K M := by
  have hn := norm_product_of_base p m c h
  simpa only [hR] using hn

end Norms

section Resultants

/-- The resultant at a specialized exponent, factored over the complex
roots of P, with the sign and leading coefficient retained explicitly. -/
theorem resultant_exponent_factorization (P Q : Polynomial ℂ) (t : ℂ) :
    Polynomial.resultant (Q - C t) P Q.natDegree P.natDegree =
      (-1) ^ (Q.natDegree * P.natDegree) *
      (P.leadingCoeff ^ Q.natDegree *
        (P.roots.map (fun x => Q.eval x - t)).prod) := by
  rw [Polynomial.resultant_comm]
  rw [Polynomial.resultant_eq_prod_eval P (Q - C t) Q.natDegree
    (by rw [Polynomial.natDegree_sub_C]) (IsAlgClosed.splits P)]
  simp only [Polynomial.eval_sub, Polynomial.eval_C]

/-- The same factorization, with the factors expressed as T-Q(root). -/
noncomputable def exponentRootPolynomial (P Q : Polynomial ℂ) : Polynomial ℂ :=
  (P.roots.map (fun x => X - C (Q.eval x))).prod

/-- Evaluation of the root polynomial is a product over all roots of P
with their multiplicities. -/
theorem eval_exponentRootPolynomial (P Q : Polynomial ℂ) (t : ℂ) :
    (exponentRootPolynomial P Q).eval t =
      (P.roots.map (fun x => t - Q.eval x)).prod := by
  unfold exponentRootPolynomial
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  simp [Function.comp_def]

/-- Each resultant root Q(rho) is algebraic when P and Q have algebraic
coefficients and P is nonconstant. -/
theorem EqFamily.image_of_root_algebraic {n : ℕ} (E : EqFamily n)
    (j : Fin n) (ρ : ℂ) (hρ : (E.P j).eval ρ = 0) :
    IsAlgebraic ℚ ((E.Q j).eval ρ) := by
  have hp (i : ℕ) : (E.P j).coeff i ∈ k :=
    mem_algebraicClosure_iff.mpr (E.P_alg j i)
  have hq (i : ℕ) : (E.Q j).coeff i ∈ k :=
    mem_algebraicClosure_iff.mpr (E.Q_alg j i)
  have hz : IsAlgebraic k ρ := algebraic_of_polynomial_value_mem k
    (E.P j) hp (E.P_deg j) ρ (by rw [hρ]; exact k.zero_mem)
  letI : Algebra.IsIntegral ℚ (↥k) := by
    change Algebra.IsIntegral ℚ (↥(algebraicClosure ℚ ℂ))
    infer_instance
  have hzint : IsIntegral ℚ ρ := isIntegral_trans ρ hz.isIntegral
  have hzq : IsAlgebraic ℚ ρ := hzint.isAlgebraic
  exact mem_algebraicClosure_iff.mp
    (polynomial_eval_mem k (E.Q j) hq (mem_algebraicClosure_iff.mpr hzq))

end Resultants
end LambertSchanuel

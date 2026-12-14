import LambertSchanuel.NormResultant

/-! The norm-resultant bridge for a simple separable field extension.
This module follows the root/embedding enumeration in Mathlib's
Algebra.norm_eq_prod_embeddings_gen. Irreducibility over the actual
multivariate base field is a separate obligation in Theorem F. -/
namespace LambertSchanuel
open Polynomial
open scoped BigOperators

section NormEvaluation
variable {K M E : Type*} [Field K] [Field M] [Field E]
    [Algebra K M] [Algebra K E] [IsAlgClosed E]
    [FiniteDimensional K M] [Algebra.IsSeparable K M]

/-- Evaluate a polynomial in a power-basis generator and take its norm.
The roots of the generator's minimal polynomial count each embedding once. -/
theorem norm_aeval_eq_root_product (pb : PowerBasis K M) (p : Polynomial K) :
    algebraMap K E (Algebra.norm K (Polynomial.aeval pb.gen p)) =
      (((minpoly K pb.gen).map (algebraMap K E)).roots.map
        (fun x => (p.map (algebraMap K E)).eval x)).prod := by
  classical
  rw [Algebra.norm_eq_prod_embeddings K E]
  rw [Fintype.prod_equiv pb.liftEquiv'
    (fun σ : M →ₐ[K] E => σ (Polynomial.aeval pb.gen p))
    (fun x => (p.map (algebraMap K E)).eval (x : E))]
  · rw [Finset.prod_mem_multiset, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr]
    · have hsep : (minpoly K pb.gen).Separable :=
        Algebra.IsSeparable.isSeparable K pb.gen
      exact Polynomial.nodup_roots hsep.map
    · intro x; rfl
  · intro σ
    rw [PowerBasis.liftEquiv'_apply_coe, ← Polynomial.aeval_algHom_apply σ pb.gen p]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

/-- The norm of P evaluated at a power-basis generator is its resultant
with the monic minimal polynomial of that generator. -/
theorem norm_aeval_eq_resultant (pb : PowerBasis K M) (p : Polynomial K) :
    Algebra.norm K (Polynomial.aeval pb.gen p) =
      Polynomial.resultant (minpoly K pb.gen) p
        (minpoly K pb.gen).natDegree p.natDegree := by
  let F := AlgebraicClosure K
  let f := (minpoly K pb.gen).map (algebraMap K F)
  let g := p.map (algebraMap K F)
  have hm : f.Monic := (minpoly.monic pb.isIntegral_gen).map _
  have hd : f.natDegree = (minpoly K pb.gen).natDegree := by
    simp [f]
  have hg : g.natDegree ≤ p.natDegree := Polynomial.natDegree_map_le
  have hr := Polynomial.resultant_eq_prod_eval f g p.natDegree hg (IsAlgClosed.splits f)
  rw [hm.leadingCoeff, one_pow, one_mul, hd] at hr
  apply (algebraMap K F).injective
  rw [norm_aeval_eq_root_product (E := F)]
  rw [← Polynomial.resultant_map_map (φ := algebraMap K F)]
  exact hr.symm

/-- If an irreducible equation q vanishes at a generator, its resultant
with p differs from the norm only by the explicit leading-coefficient
factor. No claim is made here that the particular equation in F is
irreducible over its multivariate base. -/
theorem resultant_eq_leadingCoeff_pow_mul_norm (pb : PowerBasis K M)
    (p q : Polynomial K) (hq : Irreducible q)
    (hz : Polynomial.aeval pb.gen q = 0) :
    Polynomial.resultant q p q.natDegree p.natDegree =
      q.leadingCoeff ^ p.natDegree * Algebra.norm K (Polynomial.aeval pb.gen p) := by
  have he : q = Polynomial.C q.leadingCoeff * minpoly K pb.gen :=
    minpoly.Irreducible.eq_minpoly hq hz
  have hd : q.natDegree = (minpoly K pb.gen).natDegree := by
    conv_lhs => rw [he]
    rw [Polynomial.natDegree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hq.ne_zero)]
  calc
    Polynomial.resultant q p q.natDegree p.natDegree =
        Polynomial.resultant (Polynomial.C q.leadingCoeff * minpoly K pb.gen)
          p (minpoly K pb.gen).natDegree p.natDegree := by
            rw [← hd, ← he]
    _ = q.leadingCoeff ^ p.natDegree *
        Polynomial.resultant (minpoly K pb.gen) p
          (minpoly K pb.gen).natDegree p.natDegree :=
            Polynomial.resultant_C_mul_left _ _ _ _ _
    _ = _ := by rw [norm_aeval_eq_resultant pb p]

end NormEvaluation
end LambertSchanuel

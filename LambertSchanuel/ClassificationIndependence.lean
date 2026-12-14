import LambertSchanuel.RelativeUpper
import LambertSchanuel.ClassificationPrelim

/-! A rank-to-independence consequence of Theorem B. All use of
StrongFieldGoal is an explicit hypothesis, so this module works with
either the tower-based proof or the discrepancy-based proof of B. -/
namespace LambertSchanuel

/-- An injective n-tuple over which an algebraically independent n-tuple
is algebraic must itself be algebraically independent. -/
theorem algebraicIndependent_of_equal_card {n : ℕ} (b y : Fin n → ℂ)
    (hb : Function.Injective b) (hy : AlgebraicIndependent L y)
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin L (Set.range b)) (y i)) :
    AlgebraicIndependent L b := by
  have hind : (matroid L ℂ).Indep (Set.range y) := by
    rw [matroid_indep_iff]
    exact hy.to_subtype_range
  have hsub : Set.range y ⊆ (matroid L ℂ).closure (Set.range b) := by
    rw [matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact (h i).restrictScalars (Algebra.adjoin L (Set.range b))
  have hr := hind.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq, hy.injective.encard_range] at hr
  have hcard : (Set.range b).encard ≤ (matroid L ℂ).eRk (Set.range b) := by
    rwa [hb.encard_range]
  have hi : (matroid L ℂ).Indep (Set.range b) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range b)).mpr
      (le_antisymm ((matroid L ℂ).eRk_le_encard _) hcard)
  rw [matroid_indep_iff] at hi
  let f : Fin n → Set.range b := fun i => ⟨b i, ⟨i, rfl⟩⟩
  have hf : Function.Injective f := fun i j hij =>
    hb (congrArg Subtype.val hij)
  exact hi.comp _ hf

/-- Extract an independent n-tuple inside a field over L. -/
theorem exists_relative_algIndep {n : ℕ} (K : IntermediateField L ℂ)
    (h : (n : Cardinal) ≤ Algebra.trdeg L K) :
    ∃ y : Fin n → ℂ, AlgebraicIndependent L y ∧ ∀ i, y i ∈ K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis L K
  rw [← hs.cardinalMk_eq_trdeg] at h
  have hle : Cardinal.mk (Fin n) ≤ Cardinal.mk s := by simpa using h
  obtain ⟨f⟩ := Cardinal.le_def _ _ |>.mp hle
  refine ⟨fun i => ((f i : s) : K), ?_, fun i => ((f i : s) : K).2⟩
  have hi : AlgebraicIndependent L (fun i => ((f i : s) : K)) :=
    hs.1.comp _ f.injective
  exact hi.map' (f := K.val) Subtype.val_injective

/-- Rational independence modulo L and algebraicity of the exponentials
imply algebraic independence of the exponents, using B. -/
theorem exponent_independent_of_strongField (hB : StrongFieldGoal)
    {n : ℕ} (b : Fin n → ℂ) (hb : LinearIndependent ℚ (Lsub.mkQ ∘ b))
    (he : ∀ i, IsAlgebraic (IntermediateField.adjoin L {b i}) (Complex.exp (b i))) :
    AlgebraicIndependent L b := by
  have hr : relativeRank b = (n : Cardinal) := by
    unfold relativeRank
    simpa using (Module.Basis.span hb).mk_eq_rank''.symm
  have htr := (hB n b).1
  rw [hr] at htr
  obtain ⟨y, hy, hyK⟩ := exists_relative_algIndep (expField b) htr
  let J := IntermediateField.adjoin L (Set.range b)
  let A := algebraicClosure J ℂ
  have hle : expField b ≤ A.restrictScalars L := by
    unfold expField
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact mem_algebraicClosure_iff.mpr
        (isAlgebraic_algebraMap (R := ↥J) (A := ℂ)
          ⟨b i, IntermediateField.subset_adjoin L _ ⟨i, rfl⟩⟩)
    · have hJ : IntermediateField.adjoin L {b i} ≤ J := by
        apply IntermediateField.adjoin_le_iff.mpr
        intro x hx
        have hx' : x = b i := Set.mem_singleton_iff.mp hx
        subst x
        exact IntermediateField.subset_adjoin L _ ⟨i, rfl⟩
      exact mem_algebraicClosure_iff.mpr
        (IsAlgebraic.tower_top_of_subalgebra_le
          (show (IntermediateField.adjoin L {b i}).toSubalgebra ≤ J.toSubalgebra from hJ)
          (he i))
  have hinj : Function.Injective b := fun i j hij =>
    hb.injective (congrArg Lsub.mkQ hij)
  exact algebraicIndependent_of_equal_card b y hinj hy
    (fun i => mem_algebraicClosure_iff.mp (show y i ∈ A from hle (hyK i)))

namespace EqFamily

/-- The selected exponents of an equation family are algebraically
independent whenever their rational classes are independent. -/
theorem selected_exponents_independent {n r : ℕ} (E : EqFamily n)
    (hB : StrongFieldGoal) (ha : ∀ j, E.a j ∈ L) (a : Fin r → Fin n)
    (hi : LinearIndependent ℚ (Lsub.mkQ ∘ E.t ∘ a)) :
    AlgebraicIndependent L (E.t ∘ a) :=
  exponent_independent_of_strongField hB (E.t ∘ a) hi
    (fun i => E.exp_algebraic_over_exponent (a i) (ha (a i)))

end EqFamily
end LambertSchanuel

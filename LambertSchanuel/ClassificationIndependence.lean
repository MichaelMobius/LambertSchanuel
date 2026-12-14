import LambertSchanuel.RelativeUpper
import LambertSchanuel.ClassificationRank
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! A rank-to-independence consequence of Theorem B. All use of
StrongFieldGoal is an explicit hypothesis, so this module works with
either the tower-based proof or the discrepancy-based proof of B. -/
namespace LambertSchanuel

open AlgebraicIndependent IntermediateField.algebraAdjoinAdjoin
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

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
  letI : FaithfulSMul (↥L) (↥K) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact (algebraMap (↥L) (↥K)).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (↥L) (↥K)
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

/-- The algebraic matroid bounds the size of an independent tuple by
the size of any finite tuple over which it is algebraic. No injectivity
of the generating tuple is required. -/
theorem finite_independent_card_le {m n : ℕ} (b : Fin n → ℂ) (y : Fin m → ℂ)
    (hy : AlgebraicIndependent L y)
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin L (Set.range b)) (y i)) :
    (Set.range y).encard ≤ (Set.range b).encard := by
  have hind : (matroid L ℂ).Indep (Set.range y) := by
    rw [matroid_indep_iff]
    exact hy.to_subtype_range
  have hsub : Set.range y ⊆ (matroid L ℂ).closure (Set.range b) := by
    rw [matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact (h i).restrictScalars (Algebra.adjoin L (Set.range b))
  have hr := hind.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq] at hr
  exact hr.trans ((matroid L ℂ).eRk_le_encard _)

/-- Equal-sized tuples: injectivity of the generating tuple follows
from the independent tuple being algebraic over it. -/
theorem algebraicIndependent_of_equal_card_auto {n : ℕ} (b y : Fin n → ℂ)
    (hy : AlgebraicIndependent L y)
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin L (Set.range b)) (y i)) :
    AlgebraicIndependent L b := by
  have hlo := finite_independent_card_le b y hy h
  rw [hy.injective.encard_range] at hlo
  have hup : (Set.range b).encard ≤ (Set.univ : Set (Fin n)).encard := by
    simpa [Set.image_univ] using (Set.encard_image_le b (Set.univ : Set (Fin n)))
  have he : (b '' (Set.univ : Set (Fin n))).encard =
      (Set.univ : Set (Fin n)).encard := by
    rw [Set.image_univ]
    exact le_antisymm hup (by simpa using hlo)
  have hi := (Set.finite_univ : (Set.univ : Set (Fin n)).Finite).injOn_of_encard_image_eq he
  exact algebraicIndependent_of_equal_card b y
    (fun i j hij => hi (Set.mem_univ i) (Set.mem_univ j) hij) hy h

/-- An intermediate field contained in the algebraic closure of a field
generated by n elements has transcendence degree at most n. -/
theorem relative_trdeg_le_of_algebraic_generators {n : ℕ} (b : Fin n → ℂ)
    (K : IntermediateField L ℂ)
    (hK : K ≤ (algebraicClosure (IntermediateField.adjoin L (Set.range b)) ℂ).restrictScalars L) :
    Algebra.trdeg L K ≤ (n : Cardinal) := by
  by_contra! h
  have hs : ((n + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg L K := by
    simpa using Cardinal.add_one_le_of_lt h
  obtain ⟨y, hy, hyK⟩ := exists_relative_algIndep K hs
  have hr := finite_independent_card_le b y hy
    (fun i => mem_algebraicClosure_iff.mp (hK (hyK i)))
  rw [hy.injective.encard_range] at hr
  have hup : (Set.range b).encard ≤ (Set.univ : Set (Fin n)).encard := by
    simpa [Set.image_univ] using (Set.encard_image_le b (Set.univ : Set (Fin n)))
  have hbad := hr.trans hup
  have hn : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by simpa using hbad
  exact (by omega : ¬ n + 1 ≤ n) (by exact_mod_cast hn)

namespace EqFamily
variable {n : ℕ} (E : EqFamily n)

/-- Algebraic independence passes from the representative exponents
to the representative solutions, without assuming distinct solutions. -/
theorem representative_solutions_independent {r : ℕ} (R : E.Representatives r)
    (ht : AlgebraicIndependent L (E.t ∘ R.rep)) :
    AlgebraicIndependent L (E.z ∘ R.rep) := by
  apply algebraicIndependent_of_equal_card_auto _ _ ht
  intro i
  exact isAlgebraic_algebraMap (R := ↥(IntermediateField.adjoin L (Set.range (E.z ∘ R.rep))))
    (A := ℂ) ⟨E.t (R.rep i), E.exponent_mem_representative_field R (R.rep i)⟩

/-- F(ii)'s exact transcendence degree follows from independence of the
representative solutions and algebraicity of all solutions over them. -/
theorem representative_solution_trdeg {r : ℕ} (R : E.Representatives r)
    (hz : AlgebraicIndependent L (E.z ∘ R.rep)) :
    Algebra.trdeg L (IntermediateField.adjoin L (Set.range E.z)) = (r : Cardinal) := by
  let K := IntermediateField.adjoin L (Set.range E.z)
  let J := IntermediateField.adjoin L (Set.range (E.z ∘ R.rep))
  let w : Fin r → K := fun i =>
    ⟨E.z (R.rep i), IntermediateField.subset_adjoin L _ ⟨R.rep i, rfl⟩⟩
  have hw : AlgebraicIndependent L w :=
    (K.val.algebraicIndependent_iff Subtype.val_injective).mp hz
  have hlo : (r : Cardinal) ≤ Algebra.trdeg L K := by
    simpa using hw.cardinalMk_le_trdeg
  have hK : K ≤ (algebraicClosure J ℂ).restrictScalars L := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact mem_algebraicClosure_iff.mpr (E.solution_algebraic_over_representatives R i)
  exact le_antisymm (relative_trdeg_le_of_algebraic_generators _ K hK) hlo

/-- All of F(ii), conditional on B and the single outstanding rational
independence assertion. -/
theorem rankGoal_of_representatives_independent (hB : StrongFieldGoal)
    (ha : ∀ j, E.a j ∈ L)
    (hi : ∀ (r : ℕ) (R : E.Representatives r),
      LinearIndependent ℚ (Lsub.mkQ ∘ E.t ∘ R.rep)) : E.RankGoal := by
  intro r R
  have ht := E.selected_exponents_independent hB ha R.rep (hi r R)
  have hz := E.representative_solutions_independent R ht
  exact ⟨hi r R, E.representative_solution_trdeg R hz, hz,
    E.solution_algebraic_over_representatives R⟩

end EqFamily

end LambertSchanuel

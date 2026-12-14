import LambertSchanuel.RelativeDerivations
import LambertSchanuel.Targets

/-! The lower bound in Theorem B via relative exponential discrepancies.
The only external mathematical inputs are explicit parameters. The differential
span rank formula is available as Fields.rank_dSpan in the pinned OpenAI Math
repository; no local axiom is introduced. -/
namespace LambertSchanuel

open KaehlerDifferential Module

/-- Exponential discrepancy in the space of differentials over L. -/
noncomputable def relativeDifferential (z : ℂ) : Ω[ℂ⁄↥L] :=
  D L ℂ z - (Complex.exp z)⁻¹ • D L ℂ (Complex.exp z)

/-- The C-span of differentials of elements of a set. -/
noncomputable def differentialSpan (s : Set ℂ) : Submodule ℂ Ω[ℂ⁄↥L] :=
  Submodule.span ℂ (D L ℂ '' s)

/-- A derivation applied to the universal discrepancy gives its ordinary
exponential discrepancy. -/
theorem lift_relativeDifferential (d : Derivation L ℂ ℂ) (z : ℂ) :
    d.liftKaehlerDifferential (relativeDifferential z) =
      d z - d (Complex.exp z) / Complex.exp z := by
  rw [relativeDifferential, map_sub, map_smul,
    Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, div_eq_inv_mul]

/-- Rational independence modulo L implies complex linear independence of
the universal relative exponential discrepancies. -/
theorem relativeDifferentials_independent (hdisc : DiscrepancyRealization)
    {ι : Type} (t : ι → ℂ) (ht : LinearIndependent ℚ (Lsub.mkQ ∘ t)) :
    LinearIndependent ℂ (relativeDifferential ∘ t) := by
  classical
  choose d hd using fun i : ι =>
    exists_relative_derivation hdisc t ht (fun j => if i = j then 1 else 0)
  apply LinearIndependent.of_pairwise_dual_eq_zero_one _
    (fun i => (d i).liftKaehlerDifferential)
  · intro i j hij
    change (d i).liftKaehlerDifferential (relativeDifferential (t j)) = 0
    rw [lift_relativeDifferential, hd i j, if_neg hij]
  · intro i
    change (d i).liftKaehlerDifferential (relativeDifferential (t i)) = 1
    rw [lift_relativeDifferential, hd i i, if_pos rfl]

/-- The differentials of a tuple and its exponentials contain all discrepancies
of that tuple. -/
theorem relativeDifferential_mem_span {n : ℕ} (b : Fin n → ℂ) (i : Fin n) :
    relativeDifferential (b i) ∈
      differentialSpan (Set.range b ∪ Set.range (Complex.exp ∘ b)) := by
  unfold relativeDifferential
  apply Submodule.sub_mem
  · exact Submodule.subset_span ⟨b i, Or.inl ⟨i, rfl⟩, rfl⟩
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨Complex.exp (b i), Or.inr ⟨i, rfl⟩, rfl⟩

/-- The differential span has dimension at least the rational rank modulo L.
This is the substantive lower-bound step, independently of any rank formula
for differentials. -/
theorem relativeRank_le_differentialSpan (hdisc : DiscrepancyRealization)
    {n : ℕ} (b : Fin n → ℂ) :
    relativeRank b ≤ Module.rank ℂ
      (differentialSpan (Set.range b ∪ Set.range (Complex.exp ∘ b))) := by
  obtain ⟨ι, a, ha, hspan, hi⟩ := exists_linearIndependent' ℚ (Lsub.mkQ ∘ b)
  have hi' : LinearIndependent ℚ (Lsub.mkQ ∘ (b ∘ a)) := hi
  let S := differentialSpan (Set.range b ∪ Set.range (Complex.exp ∘ b))
  let v : ι → S := fun i =>
    ⟨relativeDifferential (b (a i)), relativeDifferential_mem_span b (a i)⟩
  have hv : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp S.subtype
    exact relativeDifferentials_independent hdisc (b ∘ a) hi'
  have hr : relativeRank b = Cardinal.mk ι := by
    unfold relativeRank
    rw [← hspan]
    exact (Module.Basis.span hi).mk_eq_rank''.symm
  rw [hr]
  exact hv.cardinal_le_rank

/-- Standard differential rank formula, stated as an explicit input to the
Mathlib-only module. The integrated bridge can discharge this input using
OAI.NumberTheory.Transcendence.Fields.rank_dSpan. -/
def DifferentialRankFormula : Prop :=
  ∀ s : Set ℂ, Module.rank ℂ (differentialSpan s) =
    Algebra.trdeg L (IntermediateField.adjoin L s)

/-- Theorem B, lower bound. This is not the equality case, nor a proof
from the stated Schanuel inequality alone. -/
theorem relativeRank_le_trdeg_of_discrepancies
    (hdisc : DiscrepancyRealization) (hrank : DifferentialRankFormula)
    {n : ℕ} (b : Fin n → ℂ) :
    relativeRank b ≤ Algebra.trdeg L (expField b) := by
  exact (relativeRank_le_differentialSpan hdisc b).trans_eq (hrank _)

end LambertSchanuel

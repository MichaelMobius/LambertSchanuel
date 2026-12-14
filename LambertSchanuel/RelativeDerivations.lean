import LambertSchanuel.Liouvillian

/-! Auxiliary lemmas for the discrepancy route to Theorem B.
The discrepancy realization theorem is an explicit hypothesis, not a local axiom.
The change-of-scalars and minimal-polynomial arguments below follow the general
derivation lemmas in OpenAI Math, Shared/FieldDerivation.lean, commit
0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
The basis-extension argument follows Fields/Kaehler.lean at the same commit.
-/
namespace LambertSchanuel

/-- The subfield of constants of a rational derivation. -/
noncomputable def derivationConstants (d : Derivation ℚ ℂ ℂ) :
    IntermediateField ℚ ℂ where
  carrier := {x | d x = 0}
  zero_mem' := map_zero d
  one_mem' := d.map_one_eq_zero
  add_mem' := by
    intro x y hx hy
    change d x = 0 at hx
    change d y = 0 at hy
    change d (x + y) = 0
    rw [map_add, hx, hy, add_zero]
  mul_mem' := by
    intro x y hx hy
    change d x = 0 at hx
    change d y = 0 at hy
    change d (x * y) = 0
    rw [d.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  algebraMap_mem' := d.map_algebraMap
  inv_mem' := by
    intro x hx
    change d x = 0 at hx
    change d x⁻¹ = 0
    rw [d.leibniz_inv, hx, smul_zero]

/-- A rational derivation vanishing on K is a K-derivation. -/
noncomputable def derivationOver (d : Derivation ℚ ℂ ℂ)
    (K : IntermediateField ℚ ℂ) (hK : ∀ x ∈ K, d x = 0) : Derivation K ℂ ℂ where
  toFun := d
  map_add' := map_add d
  map_smul' := by
    intro a x
    change d ((a : ℂ) * x) = (a : ℂ) * d x
    rw [d.leibniz, hK a a.property, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := d.map_one_eq_zero
  leibniz' := d.leibniz

/-- Algebraic extensions of the constants still consist of constants. -/
theorem derivation_zero_of_algebraic (d : Derivation ℚ ℂ ℂ)
    (K : IntermediateField ℚ ℂ) (hK : ∀ x ∈ K, d x = 0)
    {x : ℂ} (hx : IsAlgebraic K x) : d x = 0 := by
  let D := derivationOver d K hK
  change D x = 0
  have hsep := (minpoly.irreducible hx.isIntegral).separable
  have hp := D.map_aeval (minpoly K x) x
  rw [minpoly.aeval, map_zero, smul_eq_mul] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval ..))

/-- If the exponential discrepancy vanishes on L, the derivation does too.
This is the closure/minimality step of the alternative proof of Theorem B. -/
theorem derivation_zero_on_L (d : Derivation ℚ ℂ ℂ) (f : ℂ →+ ℂ)
    (hf : ∀ x ∈ L, f x = 0)
    (hd : ∀ x, d x - d (Complex.exp x) / Complex.exp x = f x) :
    ∀ x ∈ L, d x = 0 := by
  let K : IntermediateField ℚ ℂ := L ⊓ derivationConstants d
  have hK : IsExpLogClosed K := by
    constructor
    · intro x hx
      have hle : K.toSubalgebra ≤ L.toSubalgebra :=
        (show K ≤ L from inf_le_left)
      have hxL := L_isExpLogClosed.alg_closed x
        (IsAlgebraic.tower_top_of_subalgebra_le hle hx)
      have hxD := derivation_zero_of_algebraic d K
        (fun y hy => (IntermediateField.mem_inf.mp hy).2) hx
      exact IntermediateField.mem_inf.mpr ⟨hxL, hxD⟩
    · intro x hx
      change x ∈ L ∧ d x = 0 at hx
      change Complex.exp x ∈ L ∧ d (Complex.exp x) = 0
      refine ⟨L_isExpLogClosed.exp_mem x hx.1, ?_⟩
      have he := hd x
      rw [hx.2, hf x hx.1] at he
      have hz := (sub_eq_zero.mp he).symm
      exact (div_eq_zero_iff.mp hz).resolve_right (Complex.exp_ne_zero x)
    · intro y hy
      change Complex.exp y ∈ L ∧ d (Complex.exp y) = 0 at hy
      have hyL := L_isExpLogClosed.log_mem y hy.1
      change y ∈ L ∧ d y = 0
      refine ⟨hyL, ?_⟩
      have he := hd y
      rw [hy.2, zero_div, sub_zero, hf y hyL] at he
      exact he
  intro x hx
  have h := L_le_of_closed hK hx
  change x ∈ L ∧ d x = 0 at h
  exact h.2

/-- Prescribe arbitrary rational-linear discrepancies on independent
classes modulo L, extending the functional from their span. -/
theorem exists_relative_discrepancy {ι : Type*} (t : ι → ℂ)
    (ht : LinearIndependent ℚ (Lsub.mkQ ∘ t)) (v : ι → ℂ) :
    ∃ f : ℂ →ₗ[ℚ] ℂ, (∀ x ∈ L, f x = 0) ∧ ∀ i, f (t i) = v i := by
  obtain ⟨g, hg⟩ := ((Module.Basis.span ht).constr ℚ v).exists_extend
  refine ⟨g.comp Lsub.mkQ, ?_, ?_⟩
  · intro x hx
    have hz : Lsub.mkQ x = 0 := by
      apply LinearMap.mem_ker.mp
      simpa only [Submodule.ker_mkQ] using (show x ∈ Lsub from hx)
    change g (Lsub.mkQ x) = 0
    rw [hz, map_zero]
  · intro i
    have e := (DFunLike.congr_fun hg (Module.Basis.span ht i)).trans
      ((Module.Basis.span ht).constr_basis ℚ v i)
    rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coe_span_apply] at e
    exact e

/-- External theorem type, realized by the pinned OpenAI discrepancy bridge. -/
def DiscrepancyRealization : Prop :=
  ∀ f : ℂ →+ ℂ, ∃ d : Derivation ℚ ℂ ℂ, ∀ x,
    d x - d (Complex.exp x) / Complex.exp x = f x

/-- Arbitrary discrepancies on independent classes are realized by
L-linear derivations, conditionally on the explicit realization theorem.
The relative transcendence-degree bound is a subsequent step. -/
theorem exists_relative_derivation (hdisc : DiscrepancyRealization)
    {ι : Type*} (t : ι → ℂ)
    (ht : LinearIndependent ℚ (Lsub.mkQ ∘ t)) (v : ι → ℂ) :
    ∃ d : Derivation L ℂ ℂ, ∀ i,
      d (t i) - d (Complex.exp (t i)) / Complex.exp (t i) = v i := by
  obtain ⟨f, hf, hv⟩ := exists_relative_discrepancy t ht v
  obtain ⟨d, hd⟩ := hdisc f.toAddMonoidHom
  refine ⟨derivationOver d L (derivation_zero_on_L d f.toAddMonoidHom hf hd), ?_⟩
  intro i
  exact (hd (t i)).trans (hv i)

end LambertSchanuel

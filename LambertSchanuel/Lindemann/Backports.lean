/-
Backports from current Mathlib (leanprover-community/mathlib4, master of 2026-12-14),
needed to compile the Lindemann–Weierstrass files against the pinned Mathlib.
Copyright of the original declarations: the Mathlib authors (Apache 2.0).
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Operations
import Mathlib.Data.Finsupp.Quotient
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.FieldTheory.Minpoly.ConjRootClass

noncomputable section

namespace AddMonoidAlgebra

variable {R M : Type*}

section comapDomAlgAut

variable {G : Type*} [Group G] [AddMonoid M] [DistribMulAction G M] [CommSemiring R]

variable (R M G) in
/-- An action of `G` on `M` by additive automorphisms induces an action of `G` on `R[M]`
by `R`-algebra automorphisms, through the exponents. -/
def comapDomAlgAut : G →* R[M] ≃ₐ[R] R[M] :=
  (AddMonoidHom.toMultiplicative (domCongrAut R R (M := M))).comp (DistribMulAction.toAddAut G M)

theorem comapDomAlgAut_apply (g : G) :
    comapDomAlgAut R M G g = domCongr R R (DistribMulAction.toAddEquiv M g) :=
  rfl

/-- The action of `G` on `R[M]` through the exponents. Not an instance. -/
@[reducible]
def comapMulSemiringAction : MulSemiringAction G R[M] :=
  .compHom _ (comapDomAlgAut R M G)

attribute [local instance] comapMulSemiringAction

theorem comapSMul_def (g : G) (x : R[M]) : g • x = comapDomAlgAut R M G g x :=
  rfl

@[simp]
theorem coeff_comapSMul (g : G) (x : R[M]) (m : M) : (g • x).coeff m = x.coeff (g⁻¹ • m) := by
  simp [comapSMul_def, comapDomAlgAut_apply]

@[simp]
theorem comapSMul_single (g : G) (m : M) (r : R) : g • single m r = single (g • m) r := by
  simp [comapSMul_def, comapDomAlgAut_apply]

theorem comapSMulCommClass : SMulCommClass G R R[M] where
  smul_comm g r x := by simp [comapSMul_def]

end comapDomAlgAut

end AddMonoidAlgebra

section
variable (A B' G : Type*) [CommSemiring A] [Semiring B'] [Algebra A B'] [Monoid G]
  [MulSemiringAction G B'] [SMulCommClass G A B']

variable {A B' G} in
theorem FixedPoints.mem_subalgebra {x : B'} :
    x ∈ FixedPoints.subalgebra A B' G ↔ ∀ g : G, g • x = x :=
  Iff.rfl
end

namespace Setoid

variable {α β : Type*} (s : Setoid α) [Zero β]

/-- Finitely supported functions on `α` that are constant on the classes of `s` correspond to
finitely supported functions on `Quotient s`, provided the classes are finite. -/
def liftFinsuppEquiv (hs : ∀ a, {b | s b a}.Finite) :
    {f : α →₀ β // ∀ a b, s a b → f a = f b} ≃ (Quotient s →₀ β) where
  toFun f := Quotient.liftFinsupp f.val f.property
  invFun f := ⟨Finsupp.ofSupportFinite (f ∘ Quotient.mk s) <| by
    rw [Function.support_comp_eq_preimage]
    refine f.finite_support.preimage' fun q _ ↦ ?_
    induction q using Quotient.inductionOn with | h a => ?_
    convert hs a using 1
    ext b
    simp [Quotient.eq], fun a b h ↦ by simp [Quotient.sound h]⟩
  left_inv _ := Subtype.ext <| Finsupp.ext fun _ ↦ rfl
  right_inv f := Finsupp.ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

variable {s}

@[simp]
theorem liftFinsuppEquiv_apply_mk (hs : ∀ a, {b | s b a}.Finite)
    (f : {f : α →₀ β // ∀ a b, s a b → f a = f b}) (a : α) :
    liftFinsuppEquiv s hs f ⟦a⟧ = f.val a :=
  rfl

@[simp]
theorem liftFinsuppEquiv_symm_apply (hs : ∀ a, {b | s b a}.Finite) (f : Quotient s →₀ β) (a : α) :
    ((liftFinsuppEquiv s hs).symm f).val a = f ⟦a⟧ :=
  rfl

end Setoid

namespace IsFractionRing

open IsLocalization Polynomial

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

theorem coeff_integerNormalization_eq_zero_iff (p : K[X]) (n : ℕ) :
    (integerNormalization (nonZeroDivisors A) p).coeff n = 0 ↔ p.coeff n = 0 := by
  obtain ⟨b, hb, hbp⟩ := integerNormalization_spec (nonZeroDivisors A) p
  rw [← (IsFractionRing.injective A K).eq_iff, map_zero, ← coeff_map, hbp,
    Polynomial.coeff_smul, Algebra.smul_def, mul_eq_zero,
    or_iff_right (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)]

/-- Clearing the denominators of a polynomial does not change its roots. -/
theorem aroots_integerNormalization {L : Type*} [CommRing L] [IsDomain L] [Algebra A L]
    [Algebra K L] [IsScalarTower A K L] (p : K[X]) :
    (integerNormalization (nonZeroDivisors A) p).aroots L = p.aroots L := by
  obtain ⟨b, hb, hbp⟩ := integerNormalization_spec (nonZeroDivisors A) p
  rw [← aroots_map L K, hbp, ← algebraMap_smul K, aroots_smul_nonzero]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb

end IsFractionRing

instance Algebra.isInvariant_fixedPoints_subalgebra {A B G : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra A B] [Group G] [MulSemiringAction G B] [SMulCommClass G A B] :
    Algebra.IsInvariant (FixedPoints.subalgebra A B G) B G :=
  ⟨fun b hb ↦ ⟨⟨b, hb⟩, rfl⟩⟩

instance AddMonoidAlgebra.isIntegral_of_isPushout {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] {M : Type*} [AddCommMonoid M]
    [Algebra (AddMonoidAlgebra R M) (AddMonoidAlgebra S M)]
    [IsScalarTower R (AddMonoidAlgebra R M) (AddMonoidAlgebra S M)]
    [Algebra.IsPushout R S (AddMonoidAlgebra R M) (AddMonoidAlgebra S M)] :
    Algebra.IsIntegral (AddMonoidAlgebra R M) (AddMonoidAlgebra S M) :=
  Algebra.IsPushout.isIntegral R _ S _

theorem ConjRootClass.carrier_nonempty {K L : Type*} [Field K] [Field L] [Algebra K L]
    (c : ConjRootClass K L) : c.carrier.Nonempty := by
  induction c with
  | h a => exact ⟨a, ConjRootClass.mem_carrier.mpr rfl⟩

namespace IsFractionRing

open IsLocalization

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

variable (A) in
theorem exists_linearCombination_eq_zero {V ι : Type*} [AddCommMonoid V] [Module A V]
    [Module K V] [IsScalarTower A K V] (f : ι → V) (v : ι →₀ K)
    (h : Finsupp.linearCombination K f v = 0) :
    ∃ b ∈ nonZeroDivisors A, ∃ v' : ι →₀ A, (∀ i, algebraMap A K (v' i) = b • v i) ∧
      Finsupp.linearCombination A f v' = 0 := by
  classical
  obtain ⟨⟨b, hb⟩, hv⟩ := exist_integer_multiples (nonZeroDivisors A) v.support v
  simp only [IsInteger, RingHom.mem_rangeS] at hv
  choose a ha using hv
  let v' : ι →₀ A := Finsupp.onFinset v.support
    (fun i ↦ if hi : i ∈ v.support then a i hi else 0) fun i h ↦ by by_contra hi; simp [hi] at h
  have hv' (i : ι) : algebraMap A K (v' i) = b • v i := by
    by_cases hi : i ∈ v.support
    · simp [v', Finsupp.mem_support_iff.mp hi, ha]
    · simp [v', Finsupp.notMem_support_iff.mp hi]
  refine ⟨b, hb, v', hv', ?_⟩
  rw [Finsupp.linearCombination_apply] at h ⊢
  rw [Finsupp.sum_of_support_subset _ (Finsupp.support_onFinset_subset) _ (by simp)]
  calc ∑ i ∈ v.support, v' i • f i = b • ∑ i ∈ v.support, v i • f i := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← algebraMap_smul K (v' i), hv', smul_assoc]
    _ = 0 := (congrArg (b • ·) h).trans (smul_zero b)

end IsFractionRing

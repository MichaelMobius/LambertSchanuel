import LambertSchanuel.MainTheorems
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Degree.Units

/-! Corollary 2.5 of manuscript v6. An irreducible polynomial over
the algebraic numbers involving both variables cannot specialize
identically to zero on a vertical or horizontal line. Relative
descent at the zero stage then proves Lin's conclusion. -/
namespace LambertSchanuel
open Polynomial

/-- Fix the second coordinate and keep the first indeterminate. -/
noncomputable def linSpec (f : MvPolynomial (Fin 2) k) (a : ℂ) : Polynomial ℂ :=
  MvPolynomial.eval₂ ((C : ℂ →+* ℂ[X]).comp (algebraMap k ℂ))
    (fun i => if i = 0 then X else C a) f

/-- In nested polynomial coordinates, specialization is a coefficient map. -/
theorem linSpec_eq_map (f : MvPolynomial (Fin 2) k) (a : ℂ) :
    linSpec f a =
      (MvPolynomial.finSuccEquiv k 1 f).map
        (MvPolynomial.eval₂Hom (algebraMap k ℂ) (fun _ : Fin 1 => a)) := by
  let φ : MvPolynomial (Fin 1) k →+* ℂ :=
    MvPolynomial.eval₂Hom (algebraMap k ℂ) (fun _ => a)
  have he : (Polynomial.mapRingHom φ).comp
      (MvPolynomial.finSuccEquiv k 1).toRingEquiv.toRingHom =
      MvPolynomial.eval₂Hom ((C : ℂ →+* ℂ[X]).comp (algebraMap k ℂ))
        (fun i : Fin 2 => if i = 0 then X else C a) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [φ, MvPolynomial.finSuccEquiv_apply]
    · intro i
      rcases Fin.eq_zero_or_eq_succ i with hi | ⟨j, hj⟩
      · subst i
        simp [φ, MvPolynomial.finSuccEquiv_X_zero]
      · subst i
        simp [φ, MvPolynomial.finSuccEquiv_X_succ]
  exact (RingHom.congr_fun he f).symm

/-- An irreducible curve of positive degree in the free coordinate
does not vanish identically on any line of fixed second coordinate. -/
theorem linSpec_ne_zero (f : MvPolynomial (Fin 2) k)
    (hf : Irreducible f) (hdeg : 0 < f.degreeOf 0) (a : ℂ) :
    linSpec f a ≠ 0 := by
  classical
  intro hz
  let e := MvPolynomial.finSuccEquiv k 1
  let q := e f
  let φ : MvPolynomial (Fin 1) k →+* ℂ :=
    MvPolynomial.eval₂Hom (algebraMap k ℂ) (fun _ => a)
  let u := MvPolynomial.uniqueAlgEquiv k (Fin 1)
  have hq : Irreducible q := (MulEquiv.irreducible_iff e).2 hf
  have hd : 0 < q.natDegree := by
    change 0 < (MvPolynomial.finSuccEquiv k 1 f).natDegree
    rwa [MvPolynomial.natDegree_finSuccEquiv]
  have hm : q.map φ = 0 := (linSpec_eq_map f a).symm.trans hz
  have hcoeff (i : ℕ) : (u (q.coeff i)).eval₂ (algebraMap k ℂ) a = 0 := by
    rw [MvPolynomial.eval₂_const_uniqueAlgEquiv]
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff i) hm
    simpa [Polynomial.coeff_map, φ] using hc
  have hnonzero : u q.leadingCoeff ≠ 0 := by
    intro h
    apply (Polynomial.leadingCoeff_ne_zero.mpr hq.ne_zero)
    apply u.injective
    rw [map_zero]
    exact h
  have halg : IsAlgebraic k a := ⟨u q.leadingCoeff, hnonzero, by
    rw [Polynomial.aeval_def]
    exact hcoeff q.natDegree⟩
  have hak : a ∈ k := mem_algebraicClosure_iff.mpr (halg.restrictScalars ℚ)
  let a' : k := ⟨a, hak⟩
  let d : MvPolynomial (Fin 1) k := u.symm (X - C a')
  have hd' : ¬ IsUnit d := by
    intro hu
    have hu' := hu.map u.toRingEquiv.toRingHom
    change IsUnit (u d) at hu'
    rw [show u d = X - C a' from u.apply_symm_apply _] at hu'
    exact Polynomial.not_isUnit_of_natDegree_pos _ (by simp) hu'
  have hdiv : Polynomial.C d ∣ q := by
    apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    have hr : IsRoot (u (q.coeff i)) a' := by
      change (u (q.coeff i)).eval a' = 0
      apply (algebraMap k ℂ).injective
      rw [map_zero, ← Polynomial.eval₂_at_apply]
      exact hcoeff i
    obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    refine ⟨u.symm g, ?_⟩
    apply u.injective
    simp [d, hg]
  obtain ⟨g, hg⟩ := hdiv
  have hC : ¬ IsUnit (Polynomial.C d : Polynomial (MvPolynomial (Fin 1) k)) := by
    intro hu
    apply hd'
    have h := hu.map (Polynomial.evalRingHom 0)
    simpa using h
  have hgu := (hq.isUnit_or_isUnit hg).resolve_left hC
  have hdg : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hgu
  have hd0 : d ≠ 0 := by
    intro h
    have hh : u d = 0 := by rw [h, map_zero]
    rw [show u d = X - C a' from u.apply_symm_apply _] at hh
    exact Polynomial.X_sub_C_ne_zero _ hh
  rw [hg, Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hd0) hgu.ne_zero,
    Polynomial.natDegree_C, hdg] at hd
  omega

/-- Specializing the first variable is the same operation after
swapping the two variable labels. -/
theorem linSpec_swap (f : MvPolynomial (Fin 2) k) (a : ℂ) :
    linSpec (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) f) a =
      MvPolynomial.eval₂ ((C : ℂ →+* ℂ[X]).comp (algebraMap k ℂ))
        (fun i : Fin 2 => if i = 0 then C a else X) f := by
  rw [linSpec, MvPolynomial.eval₂_rename]
  congr 1
  funext i
  fin_cases i <;> simp [Function.comp_def, Equiv.swap_apply_def]

/-- Corollary 2.5: general irreducible algebraic curves involving both
variables, with the nonzero hypothesis on the exponential argument. -/
theorem lin_curve_not_mem_L (hSC : SchanuelConjecture)
    (f : MvPolynomial (Fin 2) k) (hf : Irreducible f)
    (hX : 0 < f.degreeOf 0) (hY : 0 < f.degreeOf 1)
    (t : ℂ) (ht : t ≠ 0) (he : evalTE f t = 0) : t ∉ L := by
  intro htL
  obtain ⟨v, hv, hL⟩ := towerExistenceGoal
  have hle : k ≤ towerField v 0 := fun x hx =>
    algebraic_mem_towerField (mem_algebraicClosure_iff.mp hx)
  let ι := (IntermediateField.inclusion hle).toRingHom
  let p := MvPolynomial.map ι f
  have hmap : (algebraMap (towerField v 0) ℂ).comp ι = algebraMap k ℂ := by
    ext x
    rfl
  have hp : evalTE p t = 0 := by
    unfold evalTE p
    rw [MvPolynomial.eval₂_map, hmap]
    exact he
  have hd := relativeDescentGoal_of_schanuel hSC v hv hL 0 p t htL hp
  rcases hd with hs | hs | hs
  · rw [towerSpan_zero, Submodule.mem_bot] at hs
    exact ht hs
  · have hs' : linSpec (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) f) t = 0 := by
      rw [linSpec_swap]
      simpa only [specY, p, MvPolynomial.eval₂_map, RingHom.comp_assoc, hmap] using hs
    have hfi : Irreducible (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) f) :=
      (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1))).2 hf
    have hdeg : 0 < (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) f).degreeOf 0 := by
      simpa using (show 0 < (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) f).degreeOf
        (Equiv.swap (0 : Fin 2) 1 1) from by
          rw [MvPolynomial.degreeOf_rename_of_injective (Equiv.swap (0 : Fin 2) 1).injective]
          exact hY)
    exact linSpec_ne_zero _ hfi hdeg t hs'
  · have hs' : linSpec f (Complex.exp t) = 0 := by
      simpa only [linSpec, specX, p, MvPolynomial.eval₂_map, RingHom.comp_assoc, hmap] using hs
    exact linSpec_ne_zero f hf hX _ hs'

end LambertSchanuel

import LambertSchanuel.LangGlue
import LambertSchanuel.Corollary41

/-! # Lang's theorem, steps 2 and 3

* `linIndep_over_adjoin_k`: if `u` is algebraically independent over `L`, a `k`-linearly
  independent family in `L` stays linearly independent over `k(u)`.
* `powers_linIndep`: if `F ≤ M` and `F` is relatively algebraically closed in `M`, the powers
  `1, θ, …, θ^{N-1}` of an element `θ` of degree `N` over `F` stay linearly independent over
  `M`. (The minimal polynomial of `θ` over `M` divides that over `F`, so its coefficients are
  algebraic over `F`, hence lie in `F`.) -/
namespace LambertSchanuel

open MvPolynomial

/-- Step 2: `k(u)` and `L` are linearly disjoint over `k`. -/
theorem linIndep_over_adjoin_k (L : IntermediateField ℚ ℂ) (hkL : k ≤ L) {d : ℕ}
    {ι : Type*} [Fintype ι]
    {u : Fin d → ℂ} (hu : AlgebraicIndependent L u) (ℓ : ι → ℂ) (hℓL : ∀ m, ℓ m ∈ L)
    (hℓ : LinearIndependent k ℓ) (ρ : ι → ℂ)
    (hρ : ∀ m, ρ m ∈ IntermediateField.adjoin k (Set.range u))
    (hsum : ∑ m, ρ m * ℓ m = 0) : ∀ m, ρ m = 0 := by
  classical
  letI := algebraKL L hkL
  haveI : IsScalarTower k L ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have huk : AlgebraicIndependent k u := hu.restrictScalars (algebraMap k L).injective
  have hkinj := (algebraicIndependent_iff_injective_aeval).mp huk
  -- fractions with nonzero denominators
  have hfrac : ∀ m, ∃ A B : MvPolynomial (Fin d) k, B ≠ 0 ∧ ρ m * aeval u B = aeval u A := by
    intro m
    obtain ⟨A, B, hAB⟩ := (IntermediateField.mem_adjoin_range_iff k u (ρ m)).mp (hρ m)
    by_cases hB : aeval u B = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      rw [hAB, hB, div_zero, zero_mul, map_zero]
    · refine ⟨A, B, fun h => hB (by rw [h, map_zero]), ?_⟩
      rw [hAB, div_mul_cancel₀ _ hB]
  choose A B hB hAB using hfrac
  let R : ι → MvPolynomial (Fin d) k := fun m => A m * ∏ m' ∈ Finset.univ.erase m, B m'
  have hprod0 : ∏ m', B m' ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m' _ => hB m'
  have hR : ∀ m, aeval u (R m) = ρ m * aeval u (∏ m', B m') := by
    intro m
    simp only [R, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun m' => aeval u (B m')) (Finset.mem_univ m),
      ← hAB m]
    ring
  -- the polynomial `Σ ℓ_m R_m` over `L` vanishes at `u`
  let Φ : MvPolynomial (Fin d) L := ∑ m, C (⟨ℓ m, hℓL m⟩ : L) * map (algebraMap k L) (R m)
  have hΦ : Φ = 0 := by
    apply (algebraicIndependent_iff_injective_aeval).mp hu
    rw [map_zero]
    simp only [Φ, map_sum, map_mul, aeval_C, MvPolynomial.aeval_map_algebraMap, hR]
    have : ∑ m, (algebraMap L ℂ ⟨ℓ m, hℓL m⟩) * (ρ m * aeval u (∏ m', B m')) =
        aeval u (∏ m', B m') * ∑ m, ρ m * ℓ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      show ℓ m * _ = _
      ring
    rw [this, hsum, mul_zero]
  have hRcoeff : ∀ m e, (R m).coeff e = 0 := by
    intro m e
    have h0 : Φ.coeff e = 0 := by rw [hΦ]; rfl
    have h1 := congrArg Subtype.val h0
    simp only [Φ, coeff_sum, coeff_C_mul, coeff_map, ZeroMemClass.coe_zero] at h1
    have h2 : ∑ m, ((R m).coeff e) • ℓ m = 0 := by
      rw [← h1]
      push_cast
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Algebra.smul_def, mul_comm]
      rfl
    exact Fintype.linearIndependent_iff.mp hℓ _ h2 m
  intro m
  have hRm : R m = 0 := MvPolynomial.ext _ _ (fun e => by rw [hRcoeff]; rfl)
  have hAm : A m = 0 := by
    have hne : ∏ m' ∈ Finset.univ.erase m, B m' ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m' _ => hB m'
    exact (mul_eq_zero.mp hRm).resolve_right hne
  have hBu : aeval u (B m) ≠ 0 := fun h => hB m (hkinj (by rw [h, map_zero]))
  have := hAB m
  rw [hAm, map_zero] at this
  exact (mul_eq_zero.mp this).resolve_right hBu

/-- Step 3: powers of `θ` stay independent over a field in which `F` is relatively
algebraically closed. -/
theorem powers_linIndep (F M : IntermediateField ℚ ℂ) (hFM : F ≤ M)
    (hstar : ∀ x ∈ M, IsAlgebraic F x → x ∈ F) {θ : ℂ} (hθ : IsIntegral F θ)
    (c : Fin (minpoly F θ).natDegree → ℂ) (hc : ∀ i, c i ∈ M)
    (hsum : ∑ i, c i * θ ^ (i : ℕ) = 0) : ∀ i, c i = 0 := by
  classical
  letI : Algebra F M := (IntermediateField.inclusion hFM).toAlgebra
  haveI : IsScalarTower F M ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  let g : Polynomial M := ∑ i : Fin (minpoly F θ).natDegree, Polynomial.monomial (i : ℕ) (⟨c i, hc i⟩ : M)
  have hgcoeff : ∀ i : Fin (minpoly F θ).natDegree, g.coeff i = ⟨c i, hc i⟩ := by
    intro i
    simp only [g, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [if_neg (fun h => hji (Fin.ext h))]
    · simp
  have hg0 : g ≠ 0 := by
    intro h
    apply hi₀
    have := hgcoeff i₀
    rw [h, Polynomial.coeff_zero] at this
    exact (congrArg Subtype.val this).symm
  have hgdeg : g.natDegree < (minpoly F θ).natDegree := by
    have hN0 : 0 < (minpoly F θ).natDegree := lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := (minpoly F θ).natDegree - 1)
      fun i _ => (Polynomial.natDegree_monomial_le _).trans (by omega)) (by omega)
  have hgθ : Polynomial.aeval θ g = 0 := by
    simp only [g, map_sum, Polynomial.aeval_monomial]
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  have hθM : IsIntegral M θ := hθ.tower_top
  have hmindvd : minpoly M θ ∣ g := minpoly.dvd M θ hgθ
  have hmindeg : (minpoly M θ).natDegree < (minpoly F θ).natDegree :=
    lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd hmindvd hg0) hgdeg
  -- the minimal polynomial over `M`, viewed in `ℂ[X]`
  let h := (minpoly M θ).map (algebraMap M ℂ)
  have hmon : h.Monic := (minpoly.monic hθM).map _
  have hdvdF : minpoly M θ ∣ (minpoly F θ).map (algebraMap F M) :=
    minpoly.dvd_map_of_isScalarTower F M θ
  have hroots : ∀ r ∈ h.roots, r ∈ (algebraMap (relClosure F) ℂ).range := by
    intro r hr
    have hr' : Polynomial.aeval r (minpoly F θ) = 0 := by
      obtain ⟨q, hq⟩ := hdvdF
      have h1 : h.eval r = 0 := (Polynomial.mem_roots hmon.ne_zero).mp hr
      have h2 := congrArg (fun p => (p.map (algebraMap M ℂ)).eval r) hq
      simp only [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_mul,
        Polynomial.eval_mul] at h2
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, h2]
      simp [h, h1]
    have hrF : r ∈ relClosure F :=
      mem_relClosure_iff.mpr ⟨minpoly F θ, minpoly.ne_zero hθ, hr'⟩
    exact ⟨⟨r, hrF⟩, rfl⟩
  have hlift := (IsAlgClosed.splits h).mem_lift_of_roots_mem_range hmon _ hroots
  have hcoeffF : ∀ j, h.coeff j ∈ F := by
    intro j
    rw [Polynomial.lifts_iff_coeff_lifts] at hlift
    obtain ⟨x, hx⟩ := hlift j
    have hM : h.coeff j ∈ M := by
      simp only [h, Polynomial.coeff_map]
      exact ((minpoly M θ).coeff j).2
    refine hstar _ hM ?_
    rw [← hx]
    exact mem_relClosure_iff.mp x.2
  have hliftF : h ∈ Polynomial.lifts (algebraMap F ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    exact ⟨⟨h.coeff j, hcoeffF j⟩, rfl⟩
  obtain ⟨h', hh', hh'deg, hh'mon⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hliftF hmon
  have hh'θ : Polynomial.aeval θ h' = 0 := by
    rw [← Polynomial.aeval_map_algebraMap ℂ θ h', hh']
    simp only [h, Polynomial.aeval_map_algebraMap]
    exact minpoly.aeval M θ
  have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd F θ hh'θ) hh'mon.ne_zero
  rw [hh'deg] at hle
  have : h.natDegree = (minpoly M θ).natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap M ℂ).injective _
  omega

end LambertSchanuel

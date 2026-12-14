import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # Polynomial Lüroth generators

If an intermediate field `K ⊆ E ⊆ K(X)` contains a nonconstant polynomial, then `E = K(g)` for
a **polynomial** `g`. This is the step of Proposition 4.5 that the paper does with a Möbius
transformation; here it goes through Gauss's lemma.

Let `E = K(r)` (Lüroth, `RatFunc.Luroth.eq_adjoin_generator`) and let
`M(T) = num_r(T) - r · den_r(T)` be the minimal polynomial of `X` over `E`, up to a scalar.
If `P ∈ E` is a nonconstant polynomial, then `M` divides `P(T) - P(X)`, which is monic up to a
unit with coefficients in `K[X]`. Since `K[X]` is integrally closed, Gauss's lemma gives
`M = lc(M) · Σ t_i T^i` with every `t_i ∈ K[X]`. Comparing coefficients,
`t_i = (a_i - r b_i) / (a_n - r b_n)`, a Möbius transform of `r`. Some index has nonzero
determinant `a_i b_n - b_i a_n` (otherwise `r` would be constant), and that `t_i` generates
`E`. -/
namespace LambertSchanuel

open Polynomial IntermediateField IntermediateField.algebraAdjoinAdjoin

variable {K : Type*} [Field K]

theorem natDegree_eq_zero_of_mem_bot {P : K[X]}
    (h : algebraMap K[X] (RatFunc K) P ∈ (⊥ : IntermediateField K (RatFunc K))) :
    P.natDegree = 0 := by
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp h
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C] at hc
  rw [← IsFractionRing.injective K[X] (RatFunc K) hc, natDegree_C]

theorem minpolyX_coeff (f : RatFunc K) (i : ℕ) :
    (f.minpolyX (RatFunc K)).coeff i =
      algebraMap K (RatFunc K) (f.num.coeff i) -
        f * algebraMap K (RatFunc K) (f.denom.coeff i) := by
  simp [RatFunc.minpolyX, coeff_sub, coeff_map, coeff_C_mul]

/-- **Polynomial Lüroth generator.** -/
theorem exists_poly_generator {E : IntermediateField K (RatFunc K)} {P : K[X]}
    (hP : 0 < P.natDegree) (hPE : algebraMap K[X] (RatFunc K) P ∈ E) :
    ∃ g : K[X], E = K⟮algebraMap K[X] (RatFunc K) g⟯ := by
  set r := RatFunc.Luroth.generator E with hr_def
  have hEr : E = K⟮r⟯ := RatFunc.Luroth.eq_adjoin_generator
  have hr : ¬ ∃ c, r = RatFunc.C c := by
    rintro ⟨c, hc⟩
    have hbot : K⟮r⟯ = ⊥ := by
      rw [IntermediateField.adjoin_simple_eq_bot_iff, hc, ← RatFunc.algebraMap_eq_C]
      exact IntermediateField.algebraMap_mem _ c
    rw [hEr, hbot] at hPE
    exact absurd (natDegree_eq_zero_of_mem_bot hPE) hP.ne'
  have hPF : algebraMap K[X] (RatFunc K) P ∈ K⟮r⟯ := hEr ▸ hPE
  -- `P(T) - P(X)` over `K(r)`
  let hF : (K⟮r⟯)[X] := P.map (algebraMap K K⟮r⟯) - Polynomial.C ⟨_, hPF⟩
  have hFeval : aeval (RatFunc.X : RatFunc K) hF = 0 := by
    simp [hF, aeval_map_algebraMap, RatFunc.aeval_X_left_eq_algebraMap]
  have hmin := minpoly.eq_of_irreducible (RatFunc.irreducible_minpolyX r hr)
    (RatFunc.minpolyX_aeval_X r)
  have hdvdF : r.minpolyX K⟮r⟯ ∣ hF := by
    have h1 : minpoly K⟮r⟯ (RatFunc.X : RatFunc K) ∣ hF := minpoly.dvd _ _ hFeval
    rw [← hmin] at h1
    exact dvd_trans (Dvd.intro _ rfl) h1
  -- map to `K(X)[T]`
  set M := r.minpolyX (RatFunc K) with hM_def
  have hMmap : (r.minpolyX K⟮r⟯).map (algebraMap K⟮r⟯ (RatFunc K)) = M :=
    RatFunc.minpolyX_map r _ _
  have hM0 : M ≠ 0 := by
    rw [← hMmap]
    exact (Polynomial.map_ne_zero_iff (algebraMap K⟮r⟯ (RatFunc K)).injective).mpr
      (RatFunc.irreducible_minpolyX r hr).ne_zero
  let h : (K[X])[X] := P.map (algebraMap K K[X]) - Polynomial.C P
  have hdeg : (Polynomial.C P).degree < (P.map (algebraMap K K[X])).degree := by
    rw [degree_map_eq_of_injective (algebraMap K K[X]).injective]
    exact lt_of_le_of_lt degree_C_le (by
      rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hP)]
      exact_mod_cast hP)
  have hlc : h.leadingCoeff = Polynomial.C P.leadingCoeff := by
    simp only [h]
    rw [leadingCoeff_sub_of_degree_lt hdeg,
      leadingCoeff_map_of_injective (algebraMap K K[X]).injective]
    rfl
  let hm : (K[X])[X] := h * Polynomial.C (Polynomial.C P.leadingCoeff⁻¹)
  have hmon : hm.Monic := by
    have hl : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hP)
    simp only [hm, Monic, leadingCoeff_mul, leadingCoeff_C, hlc, ← Polynomial.C_mul,
      mul_inv_cancel₀ hl, map_one]
  have hdvd : M ∣ hm.map (algebraMap K[X] (RatFunc K)) := by
    have h1 := Polynomial.map_dvd (algebraMap K⟮r⟯ (RatFunc K)) hdvdF
    rw [hMmap] at h1
    refine dvd_trans h1 ⟨Polynomial.C (algebraMap K[X] (RatFunc K)
      (Polynomial.C P.leadingCoeff⁻¹)), ?_⟩
    simp only [hm, h, hF, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_map,
      Polynomial.map_C]
    congr 2
  obtain ⟨g', hg'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (RatFunc K) hmon hdvd
  have hcoeff : ∀ i, M.coeff i =
      algebraMap K[X] (RatFunc K) (g'.coeff i) * M.leadingCoeff := by
    intro i
    conv_lhs => rw [← hg']
    rw [coeff_mul_C, coeff_map]
  -- notation for the coefficients of `num r` and `denom r`
  set n := M.natDegree
  set ι := algebraMap K (RatFunc K)
  have hL : M.leadingCoeff = ι (r.num.coeff n) - r * ι (r.denom.coeff n) := minpolyX_coeff r n
  have hL0 : M.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hM0
  -- an index with nonzero determinant
  obtain ⟨i, hi⟩ : ∃ i, r.num.coeff i * r.denom.coeff n ≠ r.denom.coeff i * r.num.coeff n := by
    by_contra hall
    push Not at hall
    by_cases hbn : r.denom.coeff n = 0
    · have han : r.num.coeff n ≠ 0 := by
        intro han
        apply hL0
        rw [hL, han, hbn, map_zero, mul_zero, sub_zero]
      apply RatFunc.denom_ne_zero r
      ext i
      have := hall i
      rw [hbn, mul_zero] at this
      simpa [han] using this.symm
    · apply hr
      refine ⟨r.num.coeff n / r.denom.coeff n, ?_⟩
      have hpoly : r.num = r.denom * Polynomial.C (r.num.coeff n / r.denom.coeff n) := by
        ext i
        rw [coeff_mul_C, mul_div_assoc', eq_div_iff hbn, hall i]
      conv_lhs => rw [← RatFunc.num_div_denom r, hpoly]
      rw [map_mul, RatFunc.algebraMap_C, mul_div_cancel_left₀]
      exact (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr
        (RatFunc.denom_ne_zero r)
  refine ⟨g'.coeff i, ?_⟩
  set t := algebraMap K[X] (RatFunc K) (g'.coeff i)
  have heq : ι (r.num.coeff i) - r * ι (r.denom.coeff i) =
      t * (ι (r.num.coeff n) - r * ι (r.denom.coeff n)) := by
    rw [← minpolyX_coeff, ← hL, hcoeff]
  set D := t * ι (r.denom.coeff n) - ι (r.denom.coeff i)
  have hD : D ≠ 0 := by
    intro hD
    apply hi
    have h2 : t * ι (r.denom.coeff n) = ι (r.denom.coeff i) := sub_eq_zero.mp hD
    have h3 : ι (r.num.coeff i) = t * ι (r.num.coeff n) := by
      linear_combination heq - r * h2
    apply ι.injective
    rw [map_mul, map_mul, h3, ← h2]
    ring
  have hrt : r = (t * ι (r.num.coeff n) - ι (r.num.coeff i)) / D := by
    rw [eq_div_iff hD]
    simp only [D]
    linear_combination heq
  have htr : t ∈ K⟮r⟯ := by
    have ht : t = M.coeff i / M.leadingCoeff := by
      rw [hcoeff, mul_div_cancel_right₀ _ hL0]
    have hr_mem : r ∈ K⟮r⟯ := IntermediateField.mem_adjoin_simple_self K r
    rw [ht, minpolyX_coeff, hL]
    exact div_mem (sub_mem (IntermediateField.algebraMap_mem _ _) (mul_mem hr_mem (IntermediateField.algebraMap_mem _ _)))
      (sub_mem (IntermediateField.algebraMap_mem _ _) (mul_mem hr_mem (IntermediateField.algebraMap_mem _ _)))
  have hrt' : r ∈ K⟮t⟯ := by
    have ht_mem : t ∈ K⟮t⟯ := IntermediateField.mem_adjoin_simple_self K t
    rw [hrt]
    exact div_mem (sub_mem (mul_mem ht_mem (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _))
      (sub_mem (mul_mem ht_mem (IntermediateField.algebraMap_mem _ _)) (IntermediateField.algebraMap_mem _ _))
  rw [hEr]
  exact le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr hrt')
    (IntermediateField.adjoin_simple_le_iff.mpr htr)

/-- The degree of a polynomial generator is the degree of `K(X)` over the field. -/
theorem natDegree_eq_finrank_of_generator {E : IntermediateField K (RatFunc K)} {g : K[X]}
    (hg : E = K⟮algebraMap K[X] (RatFunc K) g⟯) :
    g.natDegree = Module.finrank E (RatFunc K) := by
  subst hg
  rw [RatFunc.finrank_eq_max_natDegree, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
  simp

end LambertSchanuel

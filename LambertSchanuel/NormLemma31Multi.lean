import LambertSchanuel.NormLemma31

/-! # Lemma 3.1, several variables

`F = K(T₁, …, T_m)` with `T` algebraically independent over `K`, and
`𝒯 = Σ_i q_i T_i + c` with rational `q ≠ 0` and `c ∈ K`. The article's proof begins:
"after an affine change of variables we may take `𝒯` to be one of the variables". Here that
step is proved: with `K' = K(T_i : i ≠ i₀)` for some `q_{i₀} ≠ 0`, one has `F = K'(𝒯)` as
subfields of `ℂ` and `𝒯` transcendental over `K'`. The one-parameter Lemma 3.1
(`simple_extension_norm_of_polynomial_value`) then gives the irreducibility of `Q(X) - 𝒯`
over `F = K'(𝒯)`, the degree `[F(ζ) : F] = deg Q`, and the norm formula. -/
namespace LambertSchanuel

open Polynomial

section
variable {K : Type*} [Field K] [CharZero K] [Algebra K ℂ]

/-- **Lemma 3.1, affine change of variables.** -/
theorem affine_change_of_variables {m : ℕ} (T : Fin m → ℂ) (hT : AlgebraicIndependent K T)
    (q : Fin m → ℚ) (hq : q ≠ 0) (c : K) :
    ∃ K' : IntermediateField K ℂ,
      (IntermediateField.adjoin K' {∑ i, (q i : ℂ) * T i + algebraMap K ℂ c}).restrictScalars K =
        IntermediateField.adjoin K (Set.range T) ∧
      Transcendental K' (∑ i, (q i : ℂ) * T i + algebraMap K ℂ c) := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, q i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hq (funext h)
  set S : Set (Fin m) := {i | i ≠ i₀}
  set K' := IntermediateField.adjoin K (T '' S)
  set 𝒯 := ∑ i, (q i : ℂ) * T i + algebraMap K ℂ c
  set rest := ∑ i ∈ Finset.univ.erase i₀, (q i : ℂ) * T i + algebraMap K ℂ c
  have hsplit : 𝒯 = (q i₀ : ℂ) * T i₀ + rest := by
    simp only [𝒯, rest, ← add_assoc]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hTK' : ∀ i, i ≠ i₀ → T i ∈ K' := fun i hi =>
    IntermediateField.subset_adjoin K _ ⟨i, hi, rfl⟩
  have hrest : rest ∈ K' := by
    refine K'.add_mem (K'.sum_mem fun i hi => K'.mul_mem (SubfieldClass.ratCast_mem K' _) ?_)
      (K'.algebraMap_mem c)
    exact hTK' i (Finset.ne_of_mem_erase hi)
  have hq0 : (q i₀ : ℂ) ≠ 0 := by exact_mod_cast hi₀
  -- `T_{i₀}` is transcendental over `K'`
  have htr0 : Transcendental K' (T i₀) := by
    have h := hT.transcendental_adjoin (s := S) (i := i₀) (by simp [S])
    exact IntermediateField.transcendental_adjoin_iff.mpr h
  refine ⟨K', ?_, ?_⟩
  · rw [IntermediateField.restrictScalars_adjoin]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro x (hx | hx)
      · exact (IntermediateField.adjoin.mono K _ _ (Set.image_subset_range T S)) hx
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        refine IntermediateField.add_mem _ (IntermediateField.sum_mem _ fun i _ =>
          IntermediateField.mul_mem _ (SubfieldClass.ratCast_mem _ _)
            (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩))
          (IntermediateField.algebraMap_mem _ c)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = i₀
      · subst hi
        have hT0 : T i = (𝒯 - rest) * ((q i : ℂ))⁻¹ := by
          rw [hsplit]; field_simp; ring
        rw [hT0]
        refine IntermediateField.mul_mem _ (IntermediateField.sub_mem _
          (IntermediateField.subset_adjoin K _ (Or.inr rfl))
          (IntermediateField.subset_adjoin K _ (Or.inl hrest)))
          (IntermediateField.inv_mem _ (SubfieldClass.ratCast_mem _ _))
      · exact IntermediateField.subset_adjoin K _ (Or.inl (hTK' i hi))
  · rw [hsplit]
    have h := transcendental_affine_coordinate (K := K') (T i₀) htr0 ((q i₀ : ℚ) : K')
      ⟨rest, hrest⟩ (by exact_mod_cast hi₀)
    have e1 : algebraMap K' ℂ ((q i₀ : ℚ) : K') = (q i₀ : ℂ) := map_ratCast _ _
    have e2 : algebraMap K' ℂ ⟨rest, hrest⟩ = rest := rfl
    rw [e1, e2] at h
    exact h

/-- **Lemma 3.1 (several variables).** With `F = K(T)`, `𝒯 = Σ q_i T_i + c` and `Q(ζ) = 𝒯`:
there is a subfield `K'` with `K'(𝒯) = F`, over which `Q(X) - 𝒯` is irreducible, `F(ζ)` has
degree `deg Q`, and the norm of `P(ζ)` is the explicit multiple of `R(𝒯)`. -/
theorem lemma31_multivariable {m : ℕ} (T : Fin m → ℂ) (hT : AlgebraicIndependent K T)
    (q : Fin m → ℚ) (hq : q ≠ 0) (c : K) (P Q : Polynomial K) (hQ : 0 < Q.natDegree) (ζ : ℂ)
    (hζ : aeval ζ Q = ∑ i, (q i : ℂ) * T i + algebraMap K ℂ c) :
    ∃ K' : IntermediateField K ℂ,
      (IntermediateField.adjoin K' {∑ i, (q i : ℂ) * T i + algebraMap K ℂ c}).restrictScalars K =
        IntermediateField.adjoin K (Set.range T) ∧
      let t := aeval ζ (Q.map (algebraMap K K'))
      let H := IntermediateField.adjoin K' {t}
      let J := IntermediateField.adjoin H {ζ}
      let qH := (Q.map (algebraMap K K')).map (algebraMap K' H) -
        C (IntermediateField.AdjoinSimple.gen K' t)
      let p := (P.map (algebraMap K K')).map (algebraMap K' H)
      let P' := (P.map (algebraMap K K')).map (algebraMap K' ℂ)
      let Q' := (Q.map (algebraMap K K')).map (algebraMap K' ℂ)
      t = ∑ i, (q i : ℂ) * T i + algebraMap K ℂ c ∧
      Irreducible qH ∧ Module.finrank H J = Q.natDegree ∧
      algebraMap H ℂ (Algebra.norm H (aeval (IntermediateField.AdjoinSimple.gen H ζ) p)) =
        (((-1 : ℂ) ^ (Q'.natDegree * P'.natDegree) *
          (P'.leadingCoeff ^ Q'.natDegree * (-1 : ℂ) ^ P'.natDegree)) /
          Q'.leadingCoeff ^ P'.natDegree) *
          (exponentRootPolynomial P' Q').eval t := by
  obtain ⟨K', hF, htr⟩ := affine_change_of_variables T hT q hq c
  have ht : aeval ζ (Q.map (algebraMap K K')) = ∑ i, (q i : ℂ) * T i + algebraMap K ℂ c := by
    rw [aeval_map_algebraMap, hζ]
  have hQ' : 0 < (Q.map (algebraMap K K')).natDegree := by
    rwa [natDegree_map_eq_of_injective (algebraMap K K').injective]
  have h := simple_extension_norm_of_polynomial_value (K := K') (P.map (algebraMap K K'))
    (Q.map (algebraMap K K')) hQ' ζ (by rw [ht]; exact htr)
  refine ⟨K', hF, ?_⟩
  dsimp only at h ⊢
  rw [natDegree_map_eq_of_injective (algebraMap K K').injective] at h
  exact ⟨ht, h⟩

end

end LambertSchanuel

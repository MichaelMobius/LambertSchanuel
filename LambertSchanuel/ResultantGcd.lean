import LambertSchanuel.LindemannBridge

/-! # Theorem 1.7 (D) with the article's hypothesis `gcd(H₁, H₂) = 1`

Over a GCD domain `R`, relatively prime polynomials (not both zero) have a nonzero resultant:
a common factor of positive degree over `Frac R` lifts, by Gauss's lemma, to a primitive common
factor over `R`. With `R = k[V]` this turns the hypothesis `Res_Y(H₁, H₂) ≠ 0` of
`theoremD_coprime` into the article's `gcd(H₁, H₂) = 1`. -/
namespace LambertSchanuel

open Polynomial

theorem resultant_ne_zero_of_isRelPrime {R : Type*} [CommRing R] [IsDomain R]
    [NormalizedGCDMonoid R] {f g : R[X]} (hne : f ≠ 0 ∨ g ≠ 0) (hrel : IsRelPrime f g) :
    resultant f g ≠ 0 := by
  classical
  intro h0
  let K := FractionRing R
  let φ := algebraMap R K
  have hinj : Function.Injective φ := IsFractionRing.injective R K
  have hK : resultant (f.map φ) (g.map φ) = 0 := by
    have e := resultant_map_map f g f.natDegree g.natDegree φ
    calc resultant (f.map φ) (g.map φ)
        = resultant (f.map φ) (g.map φ) f.natDegree g.natDegree := by
          rw [natDegree_map_eq_of_injective hinj f, natDegree_map_eq_of_injective hinj g]
      _ = 0 := by rw [e, h0, map_zero]
  have hne' : f.map φ ≠ 0 ∨ g.map φ ≠ 0 := by
    rcases hne with h | h
    · exact Or.inl ((Polynomial.map_ne_zero_iff hinj).mpr h)
    · exact Or.inr ((Polynomial.map_ne_zero_iff hinj).mpr h)
  have hnc : ¬ IsCoprime (f.map φ) (g.map φ) := (resultant_eq_zero_iff.mp hK).2
  rw [← isRelPrime_iff_isCoprime] at hnc
  simp only [IsRelPrime, not_forall] at hnc
  obtain ⟨d, hdf, hdg, hdu⟩ := hnc
  have hd0 : d ≠ 0 := by
    rintro rfl
    rcases hne' with h | h
    · exact h (zero_dvd_iff.mp hdf)
    · exact h (zero_dvd_iff.mp hdg)
  -- clear denominators and take the primitive part
  let N := IsLocalization.integerNormalization (nonZeroDivisors R) d
  obtain ⟨b, hb, hbN⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) d
  have hb0 : φ b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hN0 : N ≠ 0 := (IsFractionRing.integerNormalization_eq_zero_iff).not.mpr hd0
  let p := N.primPart
  have hc0 : φ N.content ≠ 0 := by
    rw [Ne, map_eq_zero_iff φ hinj]
    exact (content_eq_zero_iff).not.mpr hN0
  have hmapN : N.map φ = C (φ N.content) * p.map φ := by
    conv_lhs => rw [N.eq_C_content_mul_primPart]
    rw [Polynomial.map_mul, map_C]
  -- `p.map φ` and `d` are associated
  have hpd : p.map φ = C (φ b / φ N.content) * d := by
    have h1 : C (φ N.content) * p.map φ = C (φ b) * d := by
      rw [← hmapN]
      change N.map (algebraMap R K) = _
      rw [hbN, Algebra.smul_def, Polynomial.algebraMap_apply]
    have hCu : (C (φ N.content)) * C (φ N.content)⁻¹ = 1 := by
      rw [← C_mul, mul_inv_cancel₀ hc0, C_1]
    calc p.map φ = C (φ N.content)⁻¹ * (C (φ N.content) * p.map φ) := by
          rw [← mul_assoc, mul_comm (C _⁻¹), hCu, one_mul]
      _ = C (φ b / φ N.content) * d := by
          rw [h1, ← mul_assoc, ← C_mul, div_eq_mul_inv, mul_comm (φ b)]
  have hpd' : p.map φ ∣ d := by
    rw [hpd]
    refine ⟨C (φ b / φ N.content)⁻¹, ?_⟩
    rw [mul_comm (C _) d, mul_assoc, ← C_mul, mul_inv_cancel₀ (div_ne_zero hb0 hc0), C_1,
      mul_one]
  have hpf : p ∣ f := (isPrimitive_primPart N).dvd_of_fraction_map_dvd_fraction_map
    (K := K) (hpd'.trans hdf)
  have hpg : p ∣ g := (isPrimitive_primPart N).dvd_of_fraction_map_dvd_fraction_map
    (K := K) (hpd'.trans hdg)
  have hpu : IsUnit p := hrel hpf hpg
  apply hdu
  -- `p` is a unit, hence so is its image, hence so is `d`
  have hmu : IsUnit (p.map φ) := hpu.map (mapRingHom φ)
  rw [hpd] at hmu
  exact isUnit_of_mul_isUnit_right hmu

/-- **Theorem 1.7 (D), coprime case, with the article's hypothesis** `gcd(H₁, H₂) = 1`
(relative primality in `k[V][Y]`). Unconditional. -/
theorem theoremD_gcd
    {P₁ Q₁ P₂ Q₂ : (k : Type)[X]} {a₁ a₂ : k}
    {m₁ m₂ : ℕ} (ha₁ : a₁ ≠ 0) (hm₁ : 0 < m₁) (hQ₁ : 0 < Q₁.natDegree)
    (hQ₂ : 0 < Q₂.natDegree)
    (hdeg : (Hres P₁ Q₁ a₁ m₁).natDegree ≠ 0 ∨ (Hres P₂ Q₂ a₂ m₂).natDegree ≠ 0)
    (hgcd : IsRelPrime (Hres P₁ Q₁ a₁ m₁) (Hres P₂ Q₂ a₂ m₂))
    {v z₁ z₂ : ℂ} (hv : v ≠ 0)
    (h₁ : (Q₁.map (algebraMap k ℂ)).eval z₁ = m₁ * v)
    (h₁' : (P₁.map (algebraMap k ℂ)).eval z₁ * Complex.exp (m₁ * v) = a₁)
    (h₂ : (Q₂.map (algebraMap k ℂ)).eval z₂ = m₂ * v)
    (h₂' : (P₂.map (algebraMap k ℂ)).eval z₂ * Complex.exp (m₂ * v) = a₂) : False := by
  have hne : Hres P₁ Q₁ a₁ m₁ ≠ 0 ∨ Hres P₂ Q₂ a₂ m₂ ≠ 0 := by
    rcases hdeg with h | h
    · exact Or.inl (fun h0 => h (by rw [h0, natDegree_zero]))
    · exact Or.inr (fun h0 => h (by rw [h0, natDegree_zero]))
  exact theoremD_coprime ha₁ hm₁ hQ₁ hQ₂ hdeg (resultant_ne_zero_of_isRelPrime hne hgcd) hv
    h₁ h₁' h₂ h₂'

end LambertSchanuel

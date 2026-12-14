import LambertSchanuel.TheoremB
import LambertSchanuel.ClassificationIndependence
import LambertSchanuel.ClassificationLinear

/-! # Theorem F, core lemma: common monic factors and pointwise common roots

Let `x⁰ ∈ ℂ^σ` be algebraically independent over `L`, and let `f, h ∈ L[X_σ][Y]`, with the
leading coefficient of `f` a nonzero constant, have a common zero `(x⁰, y⁰)`. Then `f` and
`h` have a common **monic** factor of positive degree in `L[X_σ][Y]` (the minimal polynomial
of `y⁰` over `L(X_σ)`, descended by Gauss's lemma). Consequently, for **every** `x ∈ ℂ^σ`,
`f(x, ·)` and `h(x, ·)` have a common root.

This replaces the norm computations of the paper: evaluating at a root of some `P_l` or at
a generic point gives the root data, the sign of `v`, and the algebraicity of the constant. -/
namespace LambertSchanuel

open Polynomial

variable {σ : Type*}

/-- Evaluation `L[X_σ] → ℂ` at a point. -/
noncomputable def evPt (x : σ → ℂ) : MvPolynomial σ L →+* ℂ :=
  MvPolynomial.eval₂Hom (algebraMap L ℂ) x

theorem common_monic_factor {x0 : σ → ℂ} (hx0 : AlgebraicIndependent L x0)
    (f h : Polynomial (MvPolynomial σ L)) {c : L} (hc : c ≠ 0)
    (hlc : f.leadingCoeff = MvPolynomial.C c) {y0 : ℂ}
    (hf : (f.map (evPt x0)).eval y0 = 0) (hh : (h.map (evPt x0)).eval y0 = 0) :
    ∃ g : Polynomial (MvPolynomial σ L), g.Monic ∧ 0 < g.natDegree ∧ g ∣ f ∧ g ∣ h := by
  classical
  let R := MvPolynomial σ L
  let K := FractionRing R
  have hinj : Function.Injective (MvPolynomial.aeval x0 : R →ₐ[L] ℂ) :=
    (algebraicIndependent_iff_injective_aeval).mp hx0
  let φ : K →+* ℂ := IsFractionRing.lift hinj
  letI : Algebra K ℂ := φ.toAlgebra
  have hφ : ∀ r : R, φ (algebraMap R K r) = evPt x0 r := by
    intro r
    rw [IsFractionRing.lift_algebraMap]
    rfl
  have hcomp : (algebraMap K ℂ).comp (algebraMap R K) = evPt x0 := by
    ext r <;> simp [hφ, RingHom.algebraMap_toAlgebra]
  -- `f` up to a unit is monic
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, leadingCoeff_zero] at hlc
    exact hc (MvPolynomial.C_injective σ L (hlc.symm.trans (map_zero _).symm))
  let fm : Polynomial R := f * C (MvPolynomial.C c⁻¹)
  have hfm : fm.Monic := by
    simp only [fm, Monic, leadingCoeff_mul, leadingCoeff_C, hlc, ← map_mul, mul_inv_cancel₀ hc,
      map_one]
  have hf_eq : f = fm * C (MvPolynomial.C c) := by
    simp only [fm, mul_assoc, ← C_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, C_1, mul_one]
  -- `y0` is a root of `fm` over `K`
  have hroot : ∀ p : Polynomial R, (p.map (evPt x0)).eval y0 = 0 →
      aeval y0 (p.map (algebraMap R K)) = 0 := by
    intro p hp
    rw [aeval_def, eval₂_map, hcomp, eval₂_eq_eval_map]
    exact hp
  have hfmroot : (fm.map (evPt x0)).eval y0 = 0 := by
    simp [fm, Polynomial.map_mul, hf]
  have hfmK0 : fm.map (algebraMap R K) ≠ 0 :=
    (hfm.map (algebraMap R K)).ne_zero
  have hint : IsIntegral K y0 := ⟨_, hfm.map _, hroot fm hfmroot⟩
  let μ := minpoly K y0
  have hμf : μ ∣ fm.map (algebraMap R K) := minpoly.dvd K y0 (hroot fm hfmroot)
  have hμh : μ ∣ h.map (algebraMap R K) := minpoly.dvd K y0 (hroot h hh)
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hfm hμf
  have hμmon : μ.Monic := minpoly.monic hint
  rw [hμmon.leadingCoeff, C_1, mul_one] at hg
  have hRKinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hgdeg : g.natDegree = μ.natDegree := by
    rw [← hg, natDegree_map_eq_of_injective hRKinj]
  have hgmon : g.Monic := by
    have h1 : (g.map (algebraMap R K)).leadingCoeff = 1 := by rw [hg]; exact hμmon.leadingCoeff
    rw [leadingCoeff_map_of_injective hRKinj] at h1
    exact hRKinj (by rw [h1, map_one])
  refine ⟨g, hgmon, ?_, ?_, ?_⟩
  · rw [hgdeg]; exact minpoly.natDegree_pos hint
  · have h1 : g ∣ fm := (map_dvd_map (algebraMap R K) hRKinj hgmon).mp (hg ▸ hμf)
    rw [hf_eq]
    exact dvd_mul_of_dvd_left h1 _
  · exact (map_dvd_map (algebraMap R K) hRKinj hgmon).mp (hg ▸ hμh)

/-- Pointwise common roots. -/
theorem pointwise_common_root {x0 : σ → ℂ} (hx0 : AlgebraicIndependent L x0)
    (f h : Polynomial (MvPolynomial σ L)) {c : L} (hc : c ≠ 0)
    (hlc : f.leadingCoeff = MvPolynomial.C c) {y0 : ℂ}
    (hf : (f.map (evPt x0)).eval y0 = 0) (hh : (h.map (evPt x0)).eval y0 = 0)
    (x : σ → ℂ) : ∃ η : ℂ, (f.map (evPt x)).eval η = 0 ∧ (h.map (evPt x)).eval η = 0 := by
  obtain ⟨g, hgmon, hgdeg, ⟨qf, hqf⟩, ⟨qh, hqh⟩⟩ := common_monic_factor hx0 f h hc hlc hf hh
  have hgx : (g.map (evPt x)).degree ≠ 0 := by
    rw [degree_map_eq_of_leadingCoeff_ne_zero _ (by rw [hgmon.leadingCoeff, map_one]; exact one_ne_zero)]
    rw [degree_eq_natDegree hgmon.ne_zero]
    exact_mod_cast hgdeg.ne'
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_root _ hgx
  refine ⟨η, ?_, ?_⟩
  · rw [hqf, Polynomial.map_mul, eval_mul, hη, zero_mul]
  · rw [hqh, Polynomial.map_mul, eval_mul, hη, zero_mul]

end LambertSchanuel

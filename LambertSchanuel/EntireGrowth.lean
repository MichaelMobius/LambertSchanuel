import Mathlib
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville

/-! Polynomial growth of the real part of an entire function forces
its Taylor series to terminate. The estimate uses the disk of radius 2r
to control the circle of radius r. -/
namespace LambertSchanuel
open Polynomial
open scoped BigOperators

/-- Borel–Carathéodory converts an upper bound on the real part into
a norm estimate on circles of radius at least one. -/
theorem entire_norm_sphere_of_re_growth (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) (C : ℝ) (hC : 0 < C) (m : ℕ)
    (hb : ∀ z, (f z).re ≤ C * (1 + ‖z‖ ^ m))
    (r : ℝ) (hr : 1 ≤ r) (z : ℂ) (hz : z ∈ Metric.sphere 0 r) :
    ‖f z‖ ≤ (2 * C * (1 + (2 : ℝ) ^ m) + 3 * ‖f 0‖) * r ^ m := by
  have hr0 : 0 < r := by linarith
  have hz' : ‖z‖ = r := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hz
  let M := C * (1 + (2 * r) ^ m)
  have hM : 0 < M := by dsimp [M]; positivity
  have hmap : Set.MapsTo f (Metric.ball 0 (2 * r)) {w : ℂ | w.re ≤ M} := by
    intro w hw
    have hw' : ‖w‖ < 2 * r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    change (f w).re ≤ M
    apply (hb w).trans
    dsimp [M]
    gcongr
  have hzball : z ∈ Metric.ball 0 (2 * r) := by
    rw [Metric.mem_ball, dist_eq_norm, sub_zero, hz']
    linarith
  have he := Complex.borelCaratheodory hM hf.differentiableOn hmap
    (by linarith : 0 < 2 * r) hzball
  rw [hz'] at he
  have hsimple : 2 * M * r / (2 * r - r) +
      ‖f 0‖ * (2 * r + r) / (2 * r - r) = 2 * M + 3 * ‖f 0‖ := by
    field_simp
    <;> ring
  rw [hsimple] at he
  have hpow : 1 ≤ r ^ m := one_le_pow₀ hr
  apply he.trans
  dsimp [M]
  rw [mul_pow]
  nlinarith [mul_nonneg (sub_nonneg.mpr hpow) hC.le,
    mul_nonneg (sub_nonneg.mpr hpow) (norm_nonneg (f 0))]

/-- Every derivative at the origin of order greater than the growth
exponent vanishes, by Cauchy's estimate at arbitrarily large radii. -/
theorem entire_high_derivative_zero_of_re_growth (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) (C : ℝ) (hC : 0 < C) (m n : ℕ)
    (hb : ∀ z, (f z).re ≤ C * (1 + ‖z‖ ^ m))
    (hmn : m < n) :
    iteratedDeriv n f 0 = 0 := by
  let K := 2 * C * (1 + (2 : ℝ) ^ m) + 3 * ‖f 0‖
  let d := ‖iteratedDeriv n f 0‖
  by_contra hn
  have hd : 0 < d := norm_pos_iff.mpr hn
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let r : ℝ := 1 + (n.factorial : ℝ) * K / d
  have hr : 1 ≤ r := by
    dsimp [r]
    exact le_add_of_nonneg_right (by positivity)
  have hr0 : 0 < r := by linarith
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (f := f) (c := 0) n hr0 hf.diffContOnCl
    (fun z hz => entire_norm_sphere_of_re_growth f hf C hC m hb r hr z hz)
  change d ≤ (n.factorial : ℝ) * (K * r ^ m) / r ^ n at he
  have he' := (le_div_iff₀ (pow_pos hr0 n)).mp he
  have hpow : r ^ (m + 1) ≤ r ^ n := pow_le_pow_right₀ hr (by omega)
  have hh : d * r ^ (m + 1) ≤ (n.factorial : ℝ) * (K * r ^ m) :=
    (mul_le_mul_of_nonneg_left hpow hd.le).trans he'
  rw [pow_succ] at hh
  have hh' : (d * r) * r ^ m ≤ ((n.factorial : ℝ) * K) * r ^ m := by
    convert hh using 1 <;> ring
  have hle : d * r ≤ (n.factorial : ℝ) * K := by
    by_contra! hbad
    have hhbad := mul_lt_mul_of_pos_right hbad (pow_pos hr0 m)
    exact (not_lt_of_ge hh') hhbad
  have hrEq : d * r = d + (n.factorial : ℝ) * K := by
    dsimp [r]
    field_simp
    <;> ring
  linarith

/-- Entire functions whose real part has polynomial upper growth are
polynomials (represented by their finite Taylor series). -/
theorem entire_eq_polynomial_of_re_growth (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) (C : ℝ) (hC : 0 < C) (m : ℕ)
    (hb : ∀ z, (f z).re ≤ C * (1 + ‖z‖ ^ m)) :
    ∃ p : ℂ[X], ∀ z, p.eval z = f z := by
  let p : ℂ[X] := ∑ n ∈ Finset.range (m+1),
    Polynomial.monomial n ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0)
  refine ⟨p, fun z => ?_⟩
  have ht := Complex.taylorSeries_eq_of_entire' (c := 0) (z := z) hf
  simp only [sub_zero] at ht
  rw [tsum_eq_sum (s := Finset.range (m+1))] at ht
  · dsimp [p]
    rw [Polynomial.eval_finset_sum]
    simpa only [Polynomial.eval_monomial] using ht
  · intro n hn
    have hmn : m < n := by
      simp only [Finset.mem_range] at hn
      omega
    rw [entire_high_derivative_zero_of_re_growth f hf C hC m n hb hmn]
    simp

end LambertSchanuel

import LambertSchanuel.EntireFiniteZeros
import LambertSchanuel.EntireLogarithm
import LambertSchanuel.EntireGrowth
import LambertSchanuel.ExpPolynomialObstruction

/-! Assemble finite-zero extraction, entire logarithms and growth estimates.
All statements here are unconditional; certification requires the full CI audit. -/
namespace LambertSchanuel
open Polynomial Filter Set
open scoped Topology BigOperators

theorem polynomial_norm_growth (p : ℂ[X]) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖p.eval z‖ ≤ C * (1 + ‖z‖ ^ p.natDegree) := by
  classical
  let C : ℝ := 1 + ∑ i ∈ p.support, ‖p.coeff i‖
  have hs : 0 ≤ ∑ i ∈ p.support, ‖p.coeff i‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨C, by dsimp [C]; linarith, fun z => ?_⟩
  have hpow (i : ℕ) (hi : i ∈ p.support) :
      ‖z‖ ^ i ≤ 1 + ‖z‖ ^ p.natDegree := by
    have hid : i ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero
      (Polynomial.mem_support_iff.mp hi)
    by_cases hz : 1 ≤ ‖z‖
    · have h := pow_le_pow_right₀ hz hid
      linarith
    · have h := pow_le_pow_left₀ (norm_nonneg z) (le_of_not_ge hz) i
      rw [one_pow] at h
      linarith [pow_nonneg (norm_nonneg z) p.natDegree]
  calc
    ‖p.eval z‖ = ‖∑ i ∈ p.support, p.coeff i * z ^ i‖ := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    _ ≤ ∑ i ∈ p.support, ‖p.coeff i * z ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ p.support, ‖p.coeff i‖ * (1 + ‖z‖ ^ p.natDegree) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (hpow i hi) (norm_nonneg _)
    _ ≤ C * (1 + ‖z‖ ^ p.natDegree) := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [C]
      linarith

theorem polynomial_norm_lower_outside (p : ℂ[X]) (hp : p ≠ 0) :
    ∃ c R : ℝ, 0 < c ∧ ∀ z : ℂ, R ≤ ‖z‖ → c ≤ ‖p.eval z‖ := by
  by_cases hd : p.natDegree = 0
  · have he : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hc : p.coeff 0 ≠ 0 := by
      intro h
      apply hp
      rw [he, h, Polynomial.C_0]
    refine ⟨‖p.coeff 0‖, 0, norm_pos_iff.mpr hc, fun z _ => ?_⟩
    have heval : p.eval z = p.coeff 0 := by
      conv_lhs => rw [he, Polynomial.eval_C]
    rw [heval]
  · have hdeg : 0 < p.degree := by
      rw [Polynomial.degree_eq_natDegree hp]
      exact_mod_cast Nat.pos_of_ne_zero hd
    have ht : Tendsto (fun z : ℂ => ‖p.eval z‖) (comap norm atTop) atTop :=
      p.tendsto_norm_atTop hdeg (tendsto_comap : Tendsto (norm : ℂ → ℝ) (comap norm atTop) atTop)
    have he : ∀ᶠ z : ℂ in comap norm atTop, (1 : ℝ) ≤ ‖p.eval z‖ :=
      (tendsto_atTop.1 ht) 1
    rw [eventually_comap] at he
    obtain ⟨R, hR⟩ := eventually_atTop.1 he
    exact ⟨1, R, by norm_num, fun z hz => hR ‖z‖ hz z rfl⟩

/-- An entire logarithm of the zero-free residual factor has polynomial
upper growth of its real part. -/
theorem residual_log_re_growth (P Q R : ℂ[X]) (a : ℂ) (hR : R ≠ 0)
    (h : ℂ → ℂ) (hh : Differentiable ℂ h)
    (he : ∀ z, P.eval z * Complex.exp (Q.eval z) - a =
      R.eval z * Complex.exp (h z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, (h z).re ≤ C * (1 + ‖z‖ ^ max P.natDegree Q.natDegree) := by
  obtain ⟨CP, hCP, hp⟩ := polynomial_norm_growth P
  obtain ⟨CQ, hCQ, hq⟩ := polynomial_norm_growth Q
  obtain ⟨c, r, hc, hr⟩ := polynomial_norm_lower_outside R hR
  let m := max P.natDegree Q.natDegree
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).bddAbove_image
    (f := fun z : ℂ => (h z).re) (Complex.continuous_re.comp hh.continuous).continuousOn
  let C := 2 * CP + 2 * CQ + ‖a‖ + |Real.log c| + |M| + 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun z => ?_⟩
  let T : ℝ := 1 + ‖z‖ ^ m
  have hT : 1 ≤ T := by dsimp [T]; exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg z) m)
  have hpow (n : ℕ) (hn : n ≤ m) : 1 + ‖z‖ ^ n ≤ 2 * T := by
    by_cases hz : 1 ≤ ‖z‖
    · have hk := pow_le_pow_right₀ hz hn
      dsimp [T]
      linarith [pow_nonneg (norm_nonneg z) m]
    · have hk := pow_le_pow_left₀ (norm_nonneg z) (le_of_not_ge hz) n
      rw [one_pow] at hk
      linarith
  -- For small norms, each polynomial bound is at most twice its coefficient
  -- constant times T; absorb this uniformly in the final constant.
  have hp' : ‖P.eval z‖ ≤ 2 * CP * T := by
    calc
      _ ≤ CP * (1 + ‖z‖ ^ P.natDegree) := hp z
      _ ≤ CP * (2 * T) := mul_le_mul_of_nonneg_left (hpow _ (le_max_left _ _)) hCP.le
      _ = _ := by ring
  have hq' : ‖Q.eval z‖ ≤ 2 * CQ * T := by
    calc
      _ ≤ CQ * (1 + ‖z‖ ^ Q.natDegree) := hq z
      _ ≤ CQ * (2 * T) := mul_le_mul_of_nonneg_left (hpow _ (le_max_right _ _)) hCQ.le
      _ = _ := by ring
  by_cases hz : r ≤ ‖z‖
  · have hRz := hr z hz
    have hnorm : ‖R.eval z‖ * Real.exp (h z).re ≤
        (‖P.eval z‖ + ‖a‖ + 1) * Real.exp ‖Q.eval z‖ := by
      rw [← Complex.norm_exp, ← norm_mul, ← he z]
      calc
        _ ≤ ‖P.eval z * Complex.exp (Q.eval z)‖ + ‖a‖ := norm_sub_le _ _
        _ = ‖P.eval z‖ * Real.exp (Q.eval z).re + ‖a‖ := by rw [norm_mul, Complex.norm_exp]
        _ ≤ _ := by
          have hE := Real.exp_le_exp.mpr (Complex.re_le_norm (Q.eval z))
          have hE1 : 1 ≤ Real.exp ‖Q.eval z‖ := by
            rw [← Real.exp_zero]
            exact Real.exp_le_exp.mpr (norm_nonneg _)
          nlinarith [mul_le_mul_of_nonneg_left hE (norm_nonneg (P.eval z)),
            mul_nonneg (norm_nonneg a) (sub_nonneg.mpr hE1)]
    have hmul := (mul_le_mul_of_nonneg_right hRz (Real.exp_pos _).le).trans hnorm
    have hlog := Real.log_le_log (mul_pos hc (Real.exp_pos _)) hmul
    rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp,
      Real.log_mul (by positivity : ‖P.eval z‖ + ‖a‖ + 1 ≠ 0) (Real.exp_ne_zero _),
      Real.log_exp] at hlog
    have hlog' := Real.log_le_sub_one_of_pos (by positivity : 0 < ‖P.eval z‖ + ‖a‖ + 1)
    have hab := neg_abs_le (Real.log c)
    have hpos : 0 ≤ T := by linarith
    change (h z).re ≤ C * T
    dsimp [C] at *
    nlinarith [mul_nonneg (norm_nonneg a) (sub_nonneg.mpr hT),
      mul_nonneg (abs_nonneg (Real.log c)) (sub_nonneg.mpr hT),
      mul_nonneg (abs_nonneg M) hpos]
  · have hzball : z ∈ Metric.closedBall (0 : ℂ) r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using (le_of_not_ge hz)
    have hm : (h z).re ≤ M := hM ⟨z, hzball, rfl⟩
    change (h z).re ≤ C * T
    have hMC : M ≤ C := by dsimp [C]; linarith [le_abs_self M, norm_nonneg a, abs_nonneg (Real.log c)]
    exact hm.trans (hMC.trans (by nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hT)]))

theorem finite_zero_exp_polynomial_factorization : FiniteZeroExpPolynomialFactorization := by
  intro P Q a hP hQ ha hfin
  let f : ℂ → ℂ := fun z => P.eval z * Complex.exp (Q.eval z) - a
  have hf : Differentiable ℂ f := fun z =>
    ((hasDerivAt_poly_exp P Q z).sub_const a).differentiableAt
  have hn : ∃ w, f w ≠ 0 := by
    by_contra! hz
    have he : ∀ z : ℂ, P.eval z * Complex.exp (Q.eval z) = (Polynomial.C a).eval z := by
      intro z
      simpa [f, sub_eq_zero] using hz z
    exact hP (no_rational_polynomial_exponential P (Polynomial.C a) Q hQ he).1
  have hf' : Set.Finite {z : ℂ | f z = 0} := by
    simpa [f, sub_eq_zero] using hfin
  obtain ⟨R, hR, g, hg, hg0, he⟩ := entire_extract_finite_zeros f hf hn hf'
  obtain ⟨h, hh, hexp⟩ := exists_entire_logarithm g hg hg0
  have hrel : ∀ z, P.eval z * Complex.exp (Q.eval z) - a =
      R.eval z * Complex.exp (h z) := by
    intro z
    rw [hexp z]
    exact he z
  obtain ⟨C, hC, hb⟩ := residual_log_re_growth P Q R a hR h hh hrel
  obtain ⟨S, hS⟩ := entire_eq_polynomial_of_re_growth h hh C hC _ hb
  exact ⟨R, S, hR, fun z => by rw [hS z]; exact hrel z⟩

theorem infinite_exp_poly_solutions (P Q : ℂ[X]) (a : ℂ)
    (hP : P ≠ 0) (hQ : 0 < Q.natDegree) (ha : a ≠ 0) :
    {z : ℂ | P.eval z * Complex.exp (Q.eval z) = a}.Infinite :=
  infinite_exp_poly_solutions_of_factorization finite_zero_exp_polynomial_factorization P Q a hP hQ ha

theorem infinite_E_collisions (A B g : ℂ[X]) (a : ℂ)
    (hA : A ≠ 0) (hB : 0 < B.natDegree) (hg : 2 ≤ g.natDegree) (ha : a ≠ 0) :
    {p : ℂ × ℂ | p.1 ≠ p.2 ∧
      (A.comp g).eval p.1 * Complex.exp ((B.comp g).eval p.1) = a ∧
      (A.comp g).eval p.2 * Complex.exp ((B.comp g).eval p.2) = a ∧
      (B.comp g).eval p.1 = (B.comp g).eval p.2 ∧ (B.comp g).eval p.1 ≠ 0}.Infinite :=
  infinite_E_collisions_of_factorization finite_zero_exp_polynomial_factorization A B g a hA hB hg ha

/-- Infinitude survives removal of the degenerate zero-exponent solutions. -/
theorem infinite_nondegenerate_exp_poly_solutions (P Q : ℂ[X]) (a : ℂ)
    (hP : P ≠ 0) (hQ : 0 < Q.natDegree) (ha : a ≠ 0) :
    {z : ℂ | P.eval z * Complex.exp (Q.eval z) = a ∧ Q.eval z ≠ 0}.Infinite := by
  classical
  have hQ0 : Q ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hQ
    omega
  have hfin : Set.Finite {z : ℂ | Q.eval z = 0} := by
    refine Q.roots.toFinset.finite_toSet.subset ?_
    intro z hz
    change z ∈ Q.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0]
    exact hz
  exact ((infinite_exp_poly_solutions P Q a hP hQ ha).sdiff hfin).mono
    (by intro z hz; exact ⟨hz.1, hz.2⟩)

end LambertSchanuel

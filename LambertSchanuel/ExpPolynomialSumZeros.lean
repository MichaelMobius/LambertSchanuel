import LambertSchanuel.ExpPolynomialInfinitude
import LambertSchanuel.ExpPolynomialIndependence

/-! General finite exponential-polynomial sums with at least two distinct
exponent classes have infinitely many zeros. No Schanuel hypothesis. -/
namespace LambertSchanuel
open Polynomial Set
open scoped BigOperators

/-- Uniform finite-order bound for a finite sum. -/
theorem exp_poly_sum_norm_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A Q : ι → ℂ[X]) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ z : ℂ,
      ‖∑ i ∈ s, (A i).eval z * Complex.exp ((Q i).eval z)‖ ≤
        Real.exp (C * (1 + ‖z‖ ^ m)) := by
  classical
  choose CA hCA hA using fun i : ι => polynomial_norm_growth (A i)
  choose CQ hCQ hQ using fun i : ι => polynomial_norm_growth (Q i)
  let m := s.sup (fun i => max (A i).natDegree (Q i).natDegree)
  let K := 1 + ∑ i ∈ s, (CA i + CQ i)
  have hK : 0 < K := by
    dsimp [K]
    have hs : 0 ≤ ∑ i ∈ s, (CA i + CQ i) :=
      Finset.sum_nonneg fun i _ => add_nonneg (hCA i).le (hCQ i).le
    linarith
  refine ⟨4 * K + (s.card : ℝ), by positivity, m, fun z => ?_⟩
  let T : ℝ := 1 + ‖z‖ ^ m
  have hT : 1 ≤ T := by dsimp [T]; exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg z) _)
  have hT0 : 0 ≤ T := by linarith
  have hpow (n : ℕ) (hn : n ≤ m) : 1 + ‖z‖ ^ n ≤ 2 * T := by
    by_cases hz : 1 ≤ ‖z‖
    · have hp := pow_le_pow_right₀ hz hn
      dsimp [T]
      linarith [pow_nonneg (norm_nonneg z) m]
    · have hp := pow_le_pow_left₀ (norm_nonneg z) (le_of_not_ge hz) n
      rw [one_pow] at hp
      linarith
  have hterm (i : ι) (hi : i ∈ s) :
      ‖(A i).eval z * Complex.exp ((Q i).eval z)‖ ≤ Real.exp (4 * K * T) := by
    have hm : max (A i).natDegree (Q i).natDegree ≤ m := by
      dsimp [m]
      exact Finset.le_sup (f := fun j : ι => max (A j).natDegree (Q j).natDegree) hi
    have hsum : CA i + CQ i ≤ ∑ j ∈ s, (CA j + CQ j) :=
      Finset.single_le_sum (f := fun j => CA j + CQ j)
        (fun j _ => add_nonneg (hCA j).le (hCQ j).le) hi
    have haK : CA i ≤ K := by dsimp [K]; linarith [hCQ i]
    have hqK : CQ i ≤ K := by dsimp [K]; linarith [hCA i]
    have ha : ‖(A i).eval z‖ ≤ 2 * K * T := by
      calc
        _ ≤ CA i * (1 + ‖z‖ ^ (A i).natDegree) := hA i z
        _ ≤ CA i * (2 * T) := mul_le_mul_of_nonneg_left
          (hpow _ ((le_max_left _ _).trans hm)) (hCA i).le
        _ ≤ K * (2 * T) := mul_le_mul_of_nonneg_right haK (by positivity)
        _ = _ := by ring
    have hq : ‖(Q i).eval z‖ ≤ 2 * K * T := by
      calc
        _ ≤ CQ i * (1 + ‖z‖ ^ (Q i).natDegree) := hQ i z
        _ ≤ CQ i * (2 * T) := mul_le_mul_of_nonneg_left
          (hpow _ ((le_max_right _ _).trans hm)) (hCQ i).le
        _ ≤ K * (2 * T) := mul_le_mul_of_nonneg_right hqK (by positivity)
        _ = _ := by ring
    rw [norm_mul, Complex.norm_exp]
    have hAe : ‖(A i).eval z‖ ≤ Real.exp (2 * K * T) :=
      ha.trans (by linarith [Real.add_one_le_exp (2 * K * T)])
    have hQe : Real.exp ((Q i).eval z).re ≤ Real.exp (2 * K * T) :=
      Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hq)
    calc
      _ ≤ Real.exp (2 * K * T) * Real.exp (2 * K * T) :=
        mul_le_mul hAe hQe (Real.exp_pos _).le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  change ‖∑ i ∈ s, (A i).eval z * Complex.exp ((Q i).eval z)‖ ≤
    Real.exp ((4 * K + (s.card : ℝ)) * T)
  calc
    _ ≤ ∑ i ∈ s, ‖(A i).eval z * Complex.exp ((Q i).eval z)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, Real.exp (4 * K * T) := Finset.sum_le_sum hterm
    _ = (s.card : ℝ) * Real.exp (4 * K * T) := by simp
    _ ≤ Real.exp ((s.card : ℝ) * T) * Real.exp (4 * K * T) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have hc : (s.card : ℝ) ≤ (s.card : ℝ) * T := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) (sub_nonneg.mpr hT)]
      linarith [Real.add_one_le_exp ((s.card : ℝ) * T)]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Any finite-order entire function with finitely many zeros has a
polynomial times polynomial-exponential factorization. -/
theorem entire_finite_order_factorization
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hn : ∃ z, f z ≠ 0)
    (hfin : Set.Finite {z : ℂ | f z = 0})
    (C : ℝ) (hC : 0 < C) (m : ℕ)
    (hb : ∀ z, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖ ^ m))) :
    ∃ R S : ℂ[X], R ≠ 0 ∧ ∀ z, f z = R.eval z * Complex.exp (S.eval z) := by
  obtain ⟨R, hR, g, hg, hg0, he⟩ := entire_extract_finite_zeros f hf hn hfin
  obtain ⟨h, hh, hexp⟩ := exists_entire_logarithm g hg hg0
  have he' (z : ℂ) : f z = R.eval z * Complex.exp (h z) := by rw [hexp]; exact he z
  obtain ⟨c, r, hc, hr⟩ := polynomial_norm_lower_outside R hR
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).bddAbove_image
    (f := fun z : ℂ => (h z).re) (Complex.continuous_re.comp hh.continuous).continuousOn
  let K := C + |Real.log c| + |M| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hbound (z : ℂ) : (h z).re ≤ K * (1 + ‖z‖ ^ m) := by
    let T : ℝ := 1 + ‖z‖ ^ m
    have hT : 1 ≤ T := by dsimp [T]; exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg z) _)
    change (h z).re ≤ K * T
    by_cases hz : r ≤ ‖z‖
    · have hn' : c * Real.exp (h z).re ≤ Real.exp (C * T) := by
        calc
          _ ≤ ‖R.eval z‖ * Real.exp (h z).re :=
            mul_le_mul_of_nonneg_right (hr z hz) (Real.exp_pos _).le
          _ = ‖f z‖ := by rw [he' z, norm_mul, Complex.norm_exp]
          _ ≤ _ := hb z
      have hl := Real.log_le_log (mul_pos hc (Real.exp_pos _)) hn'
      rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp] at hl
      dsimp [K]
      nlinarith [neg_abs_le (Real.log c), abs_nonneg M,
        mul_nonneg (abs_nonneg (Real.log c)) (sub_nonneg.mpr hT),
        mul_nonneg (abs_nonneg M) (sub_nonneg.mpr hT)]
    · have hzball : z ∈ Metric.closedBall (0 : ℂ) r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using (le_of_not_ge hz)
      have hm : (h z).re ≤ M := hM ⟨z, hzball, rfl⟩
      have hmK : M ≤ K := by dsimp [K]; linarith [le_abs_self M, abs_nonneg (Real.log c)]
      exact hm.trans (hmK.trans (by nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hT)]))
  obtain ⟨S, hS⟩ := entire_eq_polynomial_of_re_growth h hh K hK m hbound
  exact ⟨R, S, hR, fun z => by rw [hS z]; exact he' z⟩

theorem infinite_exp_poly_sum_zeros {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A Q : ι → ℂ[X])
    (hA : ∀ i ∈ s, A i ≠ 0)
    (hQ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 < (Q i - Q j).natDegree)
    (htwo : ∃ i ∈ s, ∃ j ∈ s, i ≠ j) :
    {z : ℂ | (∑ i ∈ s, (A i).eval z * Complex.exp ((Q i).eval z)) = 0}.Infinite := by
  let f : ℂ → ℂ := fun z => ∑ i ∈ s, (A i).eval z * Complex.exp ((Q i).eval z)
  have hf : Differentiable ℂ f := by
    intro z
    exact (HasDerivAt.fun_sum (fun i (_ : i ∈ s) => hasDerivAt_poly_exp (A i) (Q i) z)).differentiableAt
  have hs : s.Nonempty := by obtain ⟨i, hi, _, _, _⟩ := htwo; exact ⟨i, hi⟩
  have hn : ∃ z, f z ≠ 0 := by
    by_contra! hz
    exact exp_poly_sum_not_identically_zero s A Q hs hA hQ hz
  obtain ⟨C, hC, m, hb⟩ := exp_poly_sum_norm_bound s A Q
  intro hfin
  obtain ⟨R, S, hR, he⟩ := entire_finite_order_factorization f hf hn hfin C hC m hb
  exact exp_poly_sum_no_single_factor s A Q R S hR hA hQ htwo he

end LambertSchanuel

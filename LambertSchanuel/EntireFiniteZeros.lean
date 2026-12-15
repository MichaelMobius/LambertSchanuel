import Mathlib
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Extract all zeros, counted with their orders, from an entire
function with finite zero set. The residual factor is entire and
nowhere zero. No Hadamard growth theorem is assumed. -/
namespace LambertSchanuel
open Polynomial Filter Set
open scoped Topology BigOperators

/-- An entire function which is nonzero somewhere has finite
meromorphic order at every point. -/
theorem entire_meromorphicOrder_ne_top (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) (hn : ∃ w, f w ≠ 0) :
    ∀ z, meromorphicOrderAt f z ≠ ⊤ := by
  have ha : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  obtain ⟨w, hw⟩ := hn
  have ho : meromorphicOrderAt f w = 0 := by
    rw [(hf.analyticAt w).meromorphicOrderAt_eq,
      (hf.analyticAt w).analyticOrderAt_eq_zero.mpr hw]
    simp
  intro z
  exact ha.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ w) (Set.mem_univ z) (by rw [ho]; simp)

/-- The divisor of an entire function with finitely many zeros has
finite support, because a point with nonzero value has order zero. -/
theorem entire_divisor_finite (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hfin : Set.Finite {z : ℂ | f z = 0}) :
    (MeromorphicOn.divisor f Set.univ).support.Finite := by
  have ha : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  apply hfin.subset
  intro z hz
  change f z = 0
  by_contra hn
  have ho : analyticOrderAt f z = 0 :=
    (hf.analyticAt z).analyticOrderAt_eq_zero.mpr hn
  change MeromorphicOn.divisor f Set.univ z ≠ 0 at hz
  apply hz
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ha (Set.mem_univ z), ho]
  simp

/-- For a finitely supported nonnegative integer divisor, its
factorized rational function is the evaluation of a nonzero polynomial. -/
theorem nonnegative_divisor_polynomial (D : ℂ → ℤ)
    (hD : D.HasFiniteSupport) (hn : ∀ z, 0 ≤ D z) :
    ∃ p : ℂ[X], p ≠ 0 ∧
      (∏ᶠ u, (· - u) ^ D u) = fun z => p.eval z := by
  classical
  let s := hD.toFinset
  let p : ℂ[X] := ∏ u ∈ s, (X - C u) ^ (D u).toNat
  have hp : p ≠ 0 := by
    dsimp [p]
    apply Finset.prod_ne_zero_iff.mpr
    intro u hu
    exact pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  refine ⟨p, hp, ?_⟩
  rw [Function.FactorizedRational.finprod_eq_fun hD]
  funext z
  rw [finprod_eq_prod_of_mulSupport_subset (s := s)]
  · simp only [p, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    apply Finset.prod_congr rfl
    intro u hu
    rw [← zpow_natCast, Int.toNat_of_nonneg (hn u)]
  · intro u hu
    change u ∈ s
    by_contra h
    have hu' : D u = 0 := by
      by_contra hne
      apply h
      exact hD.mem_toFinset.mpr (by exact hne)
    exact hu (by simp [hu'])

/-- Finite-zero factor extraction for entire functions, with a
global equality (including the zeros themselves). -/
theorem entire_extract_finite_zeros (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) (hn : ∃ w, f w ≠ 0)
    (hfin : Set.Finite {z : ℂ | f z = 0}) :
    ∃ p : ℂ[X], p ≠ 0 ∧ ∃ g : ℂ → ℂ,
      Differentiable ℂ g ∧ (∀ z, g z ≠ 0) ∧
      ∀ z, f z = p.eval z * g z := by
  have ha : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  let D := MeromorphicOn.divisor f Set.univ
  have hD : D.support.Finite := entire_divisor_finite f hf hfin
  have hnD (z : ℂ) : 0 ≤ D z := MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha z
  obtain ⟨p, hp, he⟩ := nonnegative_divisor_polynomial (D : ℂ → ℤ) hD hnD
  obtain ⟨g, hg, hg0, hfg⟩ := ha.meromorphicOn.extract_zeros_poles
    (fun z => entire_meromorphicOrder_ne_top f hf hn z) hD
  change f =ᶠ[codiscreteWithin Set.univ] (∏ᶠ u, (· - u) ^ D u) • g at hfg
  rw [he] at hfg
  have hg' : Differentiable ℂ g :=
    fun z => (hg z (Set.mem_univ z)).differentiableAt
  have hpd : Differentiable ℂ (fun w => p.eval w * g w) :=
    fun w => (p.hasDerivAt w).differentiableAt.mul (hg' w)
  have hpa : AnalyticOnNhd ℂ (fun z => p.eval z * g z) Set.univ :=
    fun z _ => hpd.analyticAt z
  have hf0 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z = p.eval z * g z := by
    have hh := (eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hfg)
      0 (Set.mem_univ 0)
    filter_upwards [hh] with z hz
    simpa [Pi.smul_apply, smul_eq_mul] using hz (Set.mem_univ z)
  have heq := ha.eqOn_of_preconnected_of_frequently_eq hpa isPreconnected_univ
    (Set.mem_univ 0) hf0.frequently
  exact ⟨p, hp, g, hg', fun z => hg0 ⟨z, Set.mem_univ z⟩,
    fun z => heq (Set.mem_univ z)⟩

end LambertSchanuel

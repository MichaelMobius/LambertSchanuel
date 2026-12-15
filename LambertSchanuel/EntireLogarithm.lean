import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Liouville

/-! A zero-free entire function has an entire logarithm. This uses the
primitive of the logarithmic derivative on the whole complex plane,
not a globally continuous choice of the principal logarithm. -/
namespace LambertSchanuel

/-- Entire logarithm with a prescribed initial value compatible with
the exponential. The proof does not use any factorization theorem. -/
theorem exists_entire_logarithm_at (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) (hn : ∀ z, f z ≠ 0)
    (z₀ c : ℂ) (hc : Complex.exp c = f z₀) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g z₀ = c ∧
      ∀ z, Complex.exp (g z) = f z := by
  have hd : Differentiable ℂ (fun z => deriv f z / f z) :=
    hf.deriv.div hf hn
  obtain ⟨g, hg₀, hg⟩ := hd.isExactOn_univ.with_val_at z₀ c
  have hg' (z : ℂ) : HasDerivAt g (deriv f z / f z) z :=
    hg z (Set.mem_univ z)
  have hgd : Differentiable ℂ g := fun z => (hg' z).differentiableAt
  let H : ℂ → ℂ := fun z => f z * Complex.exp (-g z)
  have hH (z : ℂ) : HasDerivAt H 0 z := by
    have hh := (hf z).hasDerivAt.mul
      ((Complex.hasDerivAt_exp (-g z)).comp z (hg' z).neg)
    change HasDerivAt H (deriv f z * Complex.exp (-g z) +
      f z * (Complex.exp (-g z) * -(deriv f z / f z))) z at hh
    convert hh using 1 <;> field_simp [hn z] <;> ring
  have hHd : Differentiable ℂ H := fun z => (hH z).differentiableAt
  have hconst (z : ℂ) : H z = H z₀ :=
    is_const_of_deriv_eq_zero hHd (fun w => (hH w).deriv) z z₀
  have h₀ : H z₀ = 1 := by
    dsimp [H]
    rw [hg₀, ← hc, Complex.exp_neg, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
  refine ⟨g, hgd, hg₀, fun z => ?_⟩
  have he : f z * Complex.exp (-(g z)) = 1 := (hconst z).trans h₀
  rw [Complex.exp_neg] at he
  have hh : f z = Complex.exp (g z) := by
    have hh' := (eq_div_iff (inv_ne_zero (Complex.exp_ne_zero (g z)))).mpr he
    simpa only [one_div, inv_inv] using hh'
  exact hh.symm

/-- A zero-free entire function admits an entire logarithm. -/
theorem exists_entire_logarithm (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) (hn : ∀ z, f z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, Complex.exp (g z) = f z := by
  obtain ⟨g, hg, _, he⟩ := exists_entire_logarithm_at f hf hn 0
    (Complex.log (f 0)) (Complex.exp_log (hn 0))
  exact ⟨g, hg, he⟩

/-- The real part of an entire logarithm is the logarithm of the norm.
This identifies the quantity controlled by finite-order growth. -/
theorem real_part_entire_logarithm {f g : ℂ → ℂ}
    (he : ∀ z, Complex.exp (g z) = f z) (z : ℂ) :
    (g z).re = Real.log ‖f z‖ := by
  rw [← he z, Complex.norm_exp, Real.log_exp]

end LambertSchanuel

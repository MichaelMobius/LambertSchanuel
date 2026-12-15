import LambertSchanuel.DescentSC

/-! # Theorem 1.6(i) with the principal branch

Mathlib has no Lambert `W`. For real `x ≥ -1/e`, the principal value `W₀(x)` is characterized as
the unique real `w ≥ -1` with `w e^w = x`; `IsPrincipalLambert` encodes this, and
`IsPrincipalLambert.unique` proves the uniqueness. Theorem 1.6(i) then reads: a solution of
`w e^w = log N` is Liouvillian iff `N = m^m` and the solution is the principal one, `W₀(log N)`. -/
namespace LambertSchanuel

/-- `w` is the principal Lambert value at `x`: `w` real, `w ≥ -1`, `w e^w = x`. -/
def IsPrincipalLambert (w x : ℂ) : Prop :=
  w.im = 0 ∧ -1 ≤ w.re ∧ w * Complex.exp w = x

theorem real_lambert_strictMonoOn : StrictMonoOn (fun x : ℝ => x * Real.exp x) (Set.Ici (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop) ?_
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  have hd : deriv (fun x : ℝ => x * Real.exp x) x = (1 + x) * Real.exp x := by
    have := ((hasDerivAt_id x).mul (Real.hasDerivAt_exp x)).deriv
    simp only [id, one_mul] at this
    rw [show (fun x : ℝ => x * Real.exp x) = (id * Real.exp) from rfl, this]
    ring
  rw [hd]
  exact mul_pos (by linarith) (Real.exp_pos x)

theorem eq_ofReal_re_of_im_eq_zero {w : ℂ} (h : w.im = 0) : w = (w.re : ℂ) :=
  Complex.ext (by simp) (by simp [h])

/-- The principal Lambert value is unique, so it is `W₀(x)`. -/
theorem IsPrincipalLambert.unique {w w' x : ℂ} (h : IsPrincipalLambert w x)
    (h' : IsPrincipalLambert w' x) : w = w' := by
  obtain ⟨him, hre, hx⟩ := h
  obtain ⟨him', hre', hx'⟩ := h'
  have e : (((w.re * Real.exp w.re : ℝ)) : ℂ) = ((w'.re * Real.exp w'.re : ℝ) : ℂ) := by
    push_cast
    rw [← eq_ofReal_re_of_im_eq_zero him, ← eq_ofReal_re_of_im_eq_zero him', hx, hx']
  have hr := real_lambert_strictMonoOn.injOn hre hre' (Complex.ofReal_injective e)
  rw [eq_ofReal_re_of_im_eq_zero him, eq_ofReal_re_of_im_eq_zero him', hr]

theorem complex_log_natCast (n : ℕ) : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
  rw [Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast]

/-- `log m` is the principal Lambert value at `log(m^m)`. -/
theorem isPrincipalLambert_log (m : ℕ) (hm : 1 ≤ m) :
    IsPrincipalLambert (Complex.log (m : ℂ)) (Complex.log ((m ^ m : ℕ) : ℂ)) := by
  rw [complex_log_natCast, complex_log_natCast]
  refine ⟨Complex.ofReal_im _, ?_, ?_⟩
  · rw [Complex.ofReal_re]
    have : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
    linarith
  · rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast hm), ← Complex.ofReal_mul]
    congr 1
    push_cast
    rw [Real.log_pow]
    ring

/-- **Theorem 1.6(i)**: a solution of `w e^w = log N` lies in `𝕃` iff `N = m^m` for some
`m ≥ 2` and `w = W₀(log N)`; then `W₀(log N) = log m`. -/
theorem lambert_logNat_principal (hSC : SchanuelConjecture) (N : ℕ) (hN : 2 ≤ N) (w : ℂ)
    (hw : w * Complex.exp w = Complex.log (N : ℂ)) :
    w ∈ L ↔ (∃ m : ℕ, 2 ≤ m ∧ N = m ^ m) ∧ IsPrincipalLambert w (Complex.log (N : ℂ)) := by
  have H := lambert_logNat_of_schanuel hSC N hN w hw
  constructor
  · intro hwL
    obtain ⟨m, hm, hNm, rfl⟩ := H.mp hwL
    refine ⟨⟨m, hm, hNm⟩, ?_⟩
    have := isPrincipalLambert_log m (by omega)
    rwa [← hNm] at this
  · rintro ⟨⟨m, hm, hNm⟩, hp⟩
    have hlog := isPrincipalLambert_log m (by omega)
    rw [← hNm] at hlog
    exact H.mpr ⟨m, hm, hNm, hp.unique hlog⟩

/-- In particular, for `N = m^m` the Liouvillian solution is `W₀(log N) = log m`. -/
theorem principal_value_logNat (m : ℕ) (hm : 1 ≤ m) {w : ℂ}
    (hw : IsPrincipalLambert w (Complex.log ((m ^ m : ℕ) : ℂ))) :
    w = Complex.log (m : ℂ) :=
  hw.unique (isPrincipalLambert_log m hm)

end LambertSchanuel

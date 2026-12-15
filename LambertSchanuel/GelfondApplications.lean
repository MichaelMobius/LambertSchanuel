import LambertSchanuel.GelfondSchneider.Statement
import LambertSchanuel.DescentApplications

/-!
# Unconditional consequences of the Gelfond–Schneider theorem

Remark 4.3 of the article: without Schanuel's conjecture, the real solution `x > 1` of
`x ^ x = N` is algebraic if and only if it is a natural number (equivalently, `N = m ^ m`).
We also record the transcendence of Gelfond's constant `e ^ π`, used in §4 to see that
`log N ≠ π`.

The Gelfond–Schneider theorem is the Karatarakis–Wiedijk formalization, vendored in
`LambertSchanuel/GelfondSchneider/`.
-/

open Complex

namespace LambertSchanuel

/-- The rational part of Remark 4.3: a positive rational solution of `x ^ x = N` is an
integer. If `x = a / b` in lowest terms, then `(a / b) ^ a = N ^ b`, so `b ^ a ∣ a ^ a`,
which forces `b = 1`. -/
theorem self_power_rational (x : ℚ) (hx : 0 < x) (N : ℕ)
    (h : Real.rpow (x : ℝ) (x : ℝ) = N) : ∃ m : ℕ, x = m := by
  set A := x.num.natAbs with hAdef
  set B := x.den with hBdef
  have hnum : x.num = (A : ℤ) := (Int.natAbs_of_nonneg (Rat.num_pos.mpr hx).le).symm
  have hB : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  have hxAB : (x : ℝ) = (A : ℝ) / (B : ℝ) := by
    rw [Rat.cast_def, hnum]
    push_cast
    rfl
  have hxpos : (0 : ℝ) ≤ x := by exact_mod_cast hx.le
  have key : (x : ℝ) ^ A = (N : ℝ) ^ B := by
    have h1 : ((x : ℝ) ^ (x : ℝ)) ^ B = (N : ℝ) ^ B := by
      rw [show (x : ℝ) ^ (x : ℝ) = Real.rpow (x : ℝ) (x : ℝ) from rfl, h]
    rw [← Real.rpow_mul_natCast hxpos] at h1
    have hxB : (x : ℝ) * (B : ℝ) = (A : ℝ) := by
      rw [hxAB]
      field_simp
    rw [hxB, Real.rpow_natCast] at h1
    exact h1
  rw [hxAB, div_pow, div_eq_iff (pow_ne_zero _ hB)] at key
  have hnat : A ^ A = N ^ B * B ^ A := by exact_mod_cast key
  have hdvd : B ^ A ∣ A ^ A := ⟨N ^ B, by rw [hnat, mul_comm]⟩
  have hcop : Nat.Coprime (B ^ A) (A ^ A) := Nat.Coprime.pow _ _ x.reduced.symm
  have hBA : B ^ A = 1 := Nat.Coprime.eq_one_of_dvd hcop hdvd
  have hA : A ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx.ne')
  have hB1 : B = 1 := by
    rcases Nat.pow_eq_one.mp hBA with h1 | h1
    · exact h1
    · exact absurd h1 hA
  refine ⟨A, ?_⟩
  have hx' : (x.num : ℚ) = x := (Rat.den_eq_one_iff x).mp hB1
  rw [← hx', hnum]
  push_cast
  rfl

/-- For real `x > 0`, the complex power `(x : ℂ) ^ (x : ℂ)` is the real power. -/
theorem ofReal_self_cpow {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) ^ (x : ℂ) = ((Real.rpow x x : ℝ) : ℂ) :=
  (Complex.ofReal_cpow hx x).symm

/-- Remark 4.3 (unconditional, via Gelfond–Schneider): the real solution `x > 1` of
`x ^ x = N` is algebraic if and only if it is a natural number. -/
theorem self_power_isAlgebraic_iff (N : ℕ) (x : ℝ) (hx : 1 < x)
    (hxx : Real.rpow x x = N) : IsAlgebraic ℚ (x : ℂ) ↔ ∃ m : ℕ, x = m := by
  constructor
  · intro halg
    by_cases hrat : ∃ i j : ℤ, (x : ℂ) = (i : ℂ) / (j : ℂ)
    · obtain ⟨i, j, hij⟩ := hrat
      have hxq : x = ((i / j : ℚ) : ℝ) := by
        apply Complex.ofReal_injective
        rw [hij]
        push_cast
        rfl
      have hqpos : (0 : ℚ) < i / j := by
        have : (0 : ℝ) < ((i / j : ℚ) : ℝ) := by rw [← hxq]; linarith
        exact_mod_cast this
      obtain ⟨m, hm⟩ := self_power_rational (i / j) hqpos N (by rw [← hxq]; exact hxx)
      exact ⟨m, by rw [hxq, hm]; push_cast; rfl⟩
    · push Not at hrat
      have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith : x ≠ 0)
      have hx1 : (x : ℂ) ≠ 1 := by exact_mod_cast (by linarith : x ≠ 1)
      have hT := GelfondSchneider.transcendental_cpow_of_isAlgebraic_of_irrational
        (x : ℂ) (x : ℂ) halg halg ⟨hx0, hx1⟩ hrat
      apply absurd _ hT
      rw [ofReal_self_cpow (by linarith), hxx]
      push_cast
      exact isAlgebraic_algebraMap (N : ℚ)
  · rintro ⟨m, rfl⟩
    push_cast
    exact isAlgebraic_algebraMap (m : ℚ)

/-- Remark 4.3, in the form of `SelfPowerGoal` with `k` in place of `𝕃`:
unconditionally, `x_N ∈ k ↔ x_N ∈ ℕ ↔ N = m ^ m`. -/
def UnconditionalSelfPowerGoal : Prop := ∀ (N : ℕ), 2 ≤ N → ∀ x : ℝ, 1 < x →
  Real.rpow x x = (N : ℝ) →
  (((x : ℂ) ∈ k ↔ ∃ m : ℕ, x = (m : ℝ)) ∧
   ((x : ℂ) ∈ k ↔ ∃ m : ℕ, 2 ≤ m ∧ N = m ^ m))

theorem unconditional_self_power : UnconditionalSelfPowerGoal := by
  intro N _ x hx hxx
  have hk : (x : ℂ) ∈ k ↔ ∃ m : ℕ, x = m := by
    rw [k, mem_algebraicClosure_iff]
    exact self_power_isAlgebraic_iff N x hx hxx
  have hxpos : 0 < x := by linarith
  have hlogN : Real.log N = x * Real.log x := by
    rw [← hxx]
    exact Real.log_rpow hxpos x
  refine ⟨hk, hk.trans ⟨?_, ?_⟩⟩
  · rintro ⟨m, rfl⟩
    have hm1 : (1 : ℝ) < m := hx
    refine ⟨m, by exact_mod_cast hm1, ?_⟩
    have : ((m ^ m : ℕ) : ℝ) = (N : ℝ) := by
      rw [← hxx]
      push_cast
      exact (Real.rpow_natCast (m : ℝ) m).symm
    exact_mod_cast this.symm
  · rintro ⟨m, hm, hNm⟩
    refine ⟨m, ?_⟩
    have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    apply mul_log_injOn hx hm1
    rw [← hlogN, hNm]
    push_cast
    rw [Real.log_pow]

/-- `e ^ π = (-1) ^ (-i)`. -/
theorem exp_pi_eq_cpow : Complex.exp (Real.pi : ℂ) = (-1 : ℂ) ^ (-I) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one]
  congr 1
  ring_nf
  rw [I_sq]
  ring

/-- Gelfond's constant `e ^ π` is transcendental (Gelfond–Schneider with `α = -1`,
`β = -i`). -/
theorem transcendental_exp_pi : Transcendental ℚ (Complex.exp (Real.pi : ℂ)) := by
  rw [exp_pi_eq_cpow]
  apply GelfondSchneider.transcendental_cpow_of_isAlgebraic_of_irrational
  · simpa using (isAlgebraic_algebraMap (A := ℂ) (-1 : ℚ))
  · have hI : IsAlgebraic ℚ I := by
      refine ⟨Polynomial.X ^ 2 + Polynomial.C 1, Polynomial.X_pow_add_C_ne_zero two_pos 1, ?_⟩
      simp
    exact hI.neg
  · exact ⟨by norm_num, by norm_num⟩
  · intro i j h
    have := congrArg Complex.im h
    simp at this

/-- Unconditionally, `log N ≠ π` for every natural `N ≥ 1`. -/
theorem log_nat_ne_pi (N : ℕ) (hN : 1 ≤ N) : Real.log N ≠ Real.pi := by
  intro h
  apply transcendental_exp_pi
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← h, ← Complex.ofReal_exp, Real.exp_log hN0]
  push_cast
  exact isAlgebraic_algebraMap (N : ℚ)

end LambertSchanuel

import LambertSchanuel.FiniteTowers

/-! Theorems G (π case) and H from Schanuel's conjecture alone, through finite towers.
No tower-existence hypothesis is needed. -/
namespace LambertSchanuel

open Complex

theorem reduced_one {x : ℂ} (hx0 : x ≠ 0) (hexp : IsAlgebraic ℚ (Complex.exp x)) :
    IsReducedUpTo (fun _ => x) 1 := by
  intro i hi
  obtain rfl : i = 0 := by omega
  refine ⟨Or.inr (algebraic_mem_towerField hexp), ?_⟩
  rw [towerSpan_zero, Submodule.mem_bot]
  exact hx0

/-- Theorem G (π case): no branch of `W(π)` is Liouvillian. -/
theorem lambert_pi_of_schanuel (hSC : SchanuelConjecture) : LambertPiGoal := by
  intro w hw hwL
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hx0 : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero hπ I_ne_zero
  have hexp : IsAlgebraic ℚ (Complex.exp ((Real.pi : ℂ) * I)) := by
    rw [Complex.exp_pi_mul_I]
    exact isAlgebraic_one.neg
  let u : ℕ → ℂ := fun _ => (Real.pi : ℂ) * I
  have hπmem : (Real.pi : ℂ) ∈ towerField u 1 := by
    have hg : u 0 ∈ towerField u 1 := gen_mem_towerField (u := u) (i := 0) (by norm_num)
    have hI : -I ∈ towerField u 1 :=
      algebraic_mem_towerField ((isIntegral_I ℚ).isAlgebraic.neg)
    have hm := (towerField u 1).mul_mem hg hI
    have he : (Real.pi : ℂ) * I * -I = (Real.pi : ℂ) := by
      linear_combination (-(Real.pi : ℂ)) * Complex.I_sq
    rwa [he] at hm
  have hspan := lambert_mem_span hSC (reduced_one hx0 hexp) hπmem hπ hw hwL
  obtain ⟨q, hq⟩ := exists_rat_of_mem_towerSpan_one hspan
  subst hq
  exact rat_mul_piI_ne q hw

/-- Theorem H(i) from Schanuel. -/
theorem lambert_logNat_of_schanuel (hSC : SchanuelConjecture) : LambertLogNatGoal := by
  intro N hN w hw
  constructor
  · intro hwL
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hlogpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    rw [complex_log_nat] at hw
    have hl0 : ((Real.log N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlogpos.ne'
    have hexp : IsAlgebraic ℚ (Complex.exp ((Real.log N : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_exp, Real.exp_log hNpos, Complex.ofReal_natCast]
      exact isAlgebraic_natCast N
    let u : ℕ → ℂ := fun _ => ((Real.log N : ℝ) : ℂ)
    have hamem : ((Real.log N : ℝ) : ℂ) ∈ towerField u 1 :=
      gen_mem_towerField (u := u) (i := 0) (by norm_num)
    have hspan := lambert_mem_span hSC (reduced_one hl0 hexp) hamem hl0 hw hwL
    obtain ⟨q, hq⟩ := exists_rat_of_mem_towerSpan_one hspan
    rw [hq] at hw
    have hw' : (q : ℝ) * Real.log N * Real.exp ((q : ℝ) * Real.log N) = Real.log N := by
      exact_mod_cast hw
    have hcancel : Real.log N * ((q : ℝ) * Real.exp ((q : ℝ) * Real.log N)) =
        Real.log N * 1 := by
      linear_combination hw'
    have hq1 : (q : ℝ) * Real.exp ((q : ℝ) * Real.log N) = 1 :=
      mul_left_cancel₀ hlogpos.ne' hcancel
    have hrp : (q : ℝ) * (N : ℝ) ^ (q : ℝ) = 1 := by
      rw [Real.rpow_def_of_pos hNpos, mul_comm (Real.log N)]
      exact hq1
    obtain ⟨b, hb2, hNb, hqb⟩ := rat_rpow_eq_one hN hrp
    refine ⟨b, hb2, hNb, ?_⟩
    have hreal : (q : ℝ) * Real.log N = Real.log b := by
      rw [hqb, hNb]
      push_cast
      rw [Real.log_pow]
      field_simp
    rw [hq, complex_log_nat b, ← hreal]
    push_cast
    ring
  · rintro ⟨m, hm, -, rfl⟩
    exact log_nat_mem_L m (by omega)

/-- Theorem H(ii) from Schanuel. -/
theorem self_power_of_schanuel (hSC : SchanuelConjecture) : SelfPowerGoal := by
  intro N hN x hx hxx
  have hxpos : 0 < x := by linarith
  have hlogN : Real.log N = x * Real.log x := by
    rw [← hxx]
    exact Real.log_rpow hxpos x
  have hw : ((Real.log x : ℝ) : ℂ) * Complex.exp ((Real.log x : ℝ) : ℂ) =
      Complex.log (N : ℂ) := by
    rw [complex_log_nat, ← Complex.ofReal_exp, Real.exp_log hxpos, hlogN]
    push_cast
    ring
  have hH := lambert_logNat_of_schanuel hSC N hN _ hw
  have hexpx : Complex.exp ((Real.log x : ℝ) : ℂ) = (x : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hxpos]
  have hxL : (x : ℂ) ∈ L ↔ ((Real.log x : ℝ) : ℂ) ∈ L := by
    constructor
    · intro h
      apply L_isExpLogClosed.log_mem
      rwa [hexpx]
    · intro h
      rw [← hexpx]
      exact L_isExpLogClosed.exp_mem _ h
  have hsol : ∀ m : ℕ, 2 ≤ m → N = m ^ m → x = m := by
    intro m hm hNm
    have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    apply mul_log_injOn hx hm1
    rw [← hlogN, hNm]
    push_cast
    rw [Real.log_pow]
  constructor
  · constructor
    · intro h
      obtain ⟨m, hm, hNm, -⟩ := hH.mp (hxL.mp h)
      exact ⟨m, hsol m hm hNm⟩
    · rintro ⟨m, rfl⟩
      exact_mod_cast L.natCast_mem m
  · constructor
    · intro h
      obtain ⟨m, hm, hNm, -⟩ := hH.mp (hxL.mp h)
      exact ⟨m, hm, hNm⟩
    · rintro ⟨m, hm, hNm⟩
      rw [hsol m hm hNm]
      exact_mod_cast L.natCast_mem m

end LambertSchanuel

import LambertSchanuel.Arith
import LambertSchanuel.Targets

/-! Theorems G (π case) and H of the paper, derived from the tower lemmas.

`TowerExtensionGoal` (Lemma 2.1) and `LambertDescentGoal` (Theorem G, general form)
enter as explicit hypotheses; no axiom is added. Once those two goals are proved,
the theorems below become unconditional consequences of them. -/
namespace LambertSchanuel

open Complex

/-! ### Tower bookkeeping -/

theorem mem_towerField_iff {u : ℕ → ℂ} {n : ℕ} {x : ℂ} :
    x ∈ towerField u n ↔ IsAlgebraic (towerGenerated u n) x := by
  unfold towerField
  rw [IntermediateField.mem_restrictScalars]
  exact mem_algebraicClosure_iff

theorem gen_mem_towerField {u : ℕ → ℂ} {n i : ℕ} (hi : i < n) : u i ∈ towerField u n := by
  rw [mem_towerField_iff]
  have hmem : u i ∈ towerGenerated u n :=
    IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨⟨i, hi⟩, rfl⟩)
  exact isAlgebraic_algebraMap (⟨u i, hmem⟩ : towerGenerated u n)

theorem algebraic_mem_towerField {u : ℕ → ℂ} {n : ℕ} {x : ℂ} (hx : IsAlgebraic ℚ x) :
    x ∈ towerField u n := by
  rw [mem_towerField_iff]
  exact hx.extendScalars (algebraMap ℚ (towerGenerated u n)).injective

theorem towerSpan_zero (u : ℕ → ℂ) : towerSpan u 0 = ⊥ := by
  simp [towerSpan]

theorem towerSpan_one (u : ℕ → ℂ) : towerSpan u 1 = Submodule.span ℚ {u 0} := by
  simp [towerSpan, Set.range_unique]

theorem exists_rat_of_mem_towerSpan_one {u : ℕ → ℂ} {w : ℂ} (h : w ∈ towerSpan u 1) :
    ∃ q : ℚ, w = (q : ℂ) * u 0 := by
  rw [towerSpan_one, Submodule.mem_span_singleton] at h
  obtain ⟨q, rfl⟩ := h
  exact ⟨q, Rat.smul_def q (u 0)⟩

/-- A reduced exhaustive tower whose first generator is a prescribed nonzero `x`
with algebraic exponential (an L-step). -/
theorem exists_tower_start (hext : TowerExtensionGoal) {x : ℂ} (hx0 : x ≠ 0)
    (hexp : IsAlgebraic ℚ (Complex.exp x)) :
    ∃ v : ℕ → ℂ, IsReducedTower v ∧ ExhaustsL v ∧ v 0 = x := by
  obtain ⟨v, hv, hL, h0⟩ := hext (fun _ => x) 1 (by
    intro i hi
    obtain rfl : i = 0 := by omega
    refine ⟨Or.inr (algebraic_mem_towerField hexp), ?_⟩
    rw [towerSpan_zero, Submodule.mem_bot]
    exact hx0)
  exact ⟨v, hv, hL, h0 0 (by norm_num)⟩

/-! ### Theorem G: no branch of `W(π)` is Liouvillian -/

/-- The arithmetic heart of the `W(π)` case. -/
theorem rat_mul_piI_ne (q : ℚ) :
    (q : ℂ) * ((Real.pi : ℂ) * I) * Complex.exp ((q : ℂ) * ((Real.pi : ℂ) * I)) ≠
      (Real.pi : ℂ) := by
  intro h
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hreal : (q : ℂ) * ((Real.pi : ℂ) * I) = (((q : ℝ) * Real.pi : ℝ) : ℂ) * I := by
    push_cast
    ring
  have h1 : (q : ℂ) * I * Complex.exp ((((q : ℝ) * Real.pi : ℝ) : ℂ) * I) = 1 := by
    have h2 : (Real.pi : ℂ) * ((q : ℂ) * I * Complex.exp ((((q : ℝ) * Real.pi : ℝ) : ℂ) * I)) =
        (Real.pi : ℂ) * 1 := by
      rw [← hreal, mul_one]
      calc (Real.pi : ℂ) * ((q : ℂ) * I * Complex.exp ((q : ℂ) * ((Real.pi : ℂ) * I)))
          = (q : ℂ) * ((Real.pi : ℂ) * I) * Complex.exp ((q : ℂ) * ((Real.pi : ℂ) * I)) := by
            ring
        _ = (Real.pi : ℂ) := h
    exact mul_left_cancel₀ hπ h2
  have hn := congrArg (fun z : ℂ => ‖z‖) h1
  simp only [norm_mul, Complex.norm_ratCast, Complex.norm_I, Complex.norm_exp_ofReal_mul_I,
    mul_one, norm_one] at hn
  have hq : q = 1 ∨ q = -1 := by
    rcases (abs_eq zero_le_one).mp hn with h | h
    · left
      exact_mod_cast h
    · right
      exact_mod_cast h
  rcases hq with rfl | rfl
  · have him := congrArg Complex.im h1
    simp [Complex.exp_pi_mul_I] at him
  · have him := congrArg Complex.im h1
    simp [Complex.exp_neg_pi_mul_I] at him

/-- Theorem G (π case), from the tower lemmas. -/
theorem lambert_pi (hext : TowerExtensionGoal) (hdesc : LambertDescentGoal) :
    LambertPiGoal := by
  intro w hw hwL
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hx0 : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero hπ I_ne_zero
  have hexp : IsAlgebraic ℚ (Complex.exp ((Real.pi : ℂ) * I)) := by
    rw [Complex.exp_pi_mul_I]
    exact isAlgebraic_one.neg
  obtain ⟨v, hv, hL, h0⟩ := exists_tower_start hext hx0 hexp
  have hπmem : (Real.pi : ℂ) ∈ towerField v 1 := by
    have hg : v 0 ∈ towerField v 1 := gen_mem_towerField (by norm_num)
    rw [h0] at hg
    have hI : -I ∈ towerField v 1 :=
      algebraic_mem_towerField ((isIntegral_I ℚ).isAlgebraic.neg)
    have hm := (towerField v 1).mul_mem hg hI
    have he : (Real.pi : ℂ) * I * -I = (Real.pi : ℂ) := by
      linear_combination (-(Real.pi : ℂ)) * Complex.I_sq
    rwa [he] at hm
  have hspan := (hdesc v hv hL 1 (Real.pi : ℂ) w hπmem hπ hw).mp hwL
  obtain ⟨q, hq⟩ := exists_rat_of_mem_towerSpan_one hspan
  rw [h0] at hq
  subst hq
  exact rat_mul_piI_ne q hw

/-! ### Theorem H: Lambert values of `log N` and the equation `x^x = N` -/

/-- Real arithmetic core: `q * N^q = 1` forces `N = b^b` and `q = 1/b`. -/
theorem rat_rpow_eq_one {N : ℕ} (hN : 2 ≤ N) {q : ℚ}
    (h : (q : ℝ) * (N : ℝ) ^ (q : ℝ) = 1) :
    ∃ b : ℕ, 2 ≤ b ∧ N = b ^ b ∧ (q : ℝ) = 1 / b := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpow : 0 < (N : ℝ) ^ (q : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hqpos : 0 < q := by
    have hq' : (0 : ℝ) < q := by
      by_contra hle'
      have hle : (q : ℝ) ≤ 0 := not_lt.mp hle'
      have : (q : ℝ) * (N : ℝ) ^ (q : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hpow.le
      linarith
    exact_mod_cast hq'
  have hnum : q.num = (q.num.natAbs : ℤ) :=
    (Int.natAbs_of_nonneg (Rat.num_pos.mpr hqpos).le).symm
  have hapos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hqpos).ne'
  have hbpos : 0 < q.den := q.den_pos
  have ha0 : (q.num.natAbs : ℝ) ≠ 0 := by exact_mod_cast hapos.ne'
  have hb0 : (q.den : ℝ) ≠ 0 := by exact_mod_cast hbpos.ne'
  have hqab : (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    have hn : (q.num : ℝ) = ((q.num.natAbs : ℤ) : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) hnum
    rw [Rat.cast_def, hn, Int.cast_natCast]
  have h1 : (N : ℝ) ^ (q : ℝ) = (q.den : ℝ) / (q.num.natAbs : ℝ) := by
    rw [eq_one_div_of_mul_eq_one_right h, hqab, one_div_div]
  have hqb : (q : ℝ) * (q.den : ℝ) = (q.num.natAbs : ℝ) := by
    rw [hqab]
    field_simp
  have hkey : (N : ℝ) ^ q.num.natAbs = ((q.den : ℝ) / (q.num.natAbs : ℝ)) ^ q.den := by
    calc (N : ℝ) ^ q.num.natAbs = (N : ℝ) ^ ((q.num.natAbs : ℕ) : ℝ) :=
          (Real.rpow_natCast _ _).symm
      _ = (N : ℝ) ^ ((q : ℝ) * (q.den : ℝ)) := by rw [hqb]
      _ = ((N : ℝ) ^ (q : ℝ)) ^ ((q.den : ℕ) : ℝ) := Real.rpow_mul hNpos.le _ _
      _ = ((N : ℝ) ^ (q : ℝ)) ^ q.den := Real.rpow_natCast _ _
      _ = ((q.den : ℝ) / (q.num.natAbs : ℝ)) ^ q.den := by rw [h1]
  have hnat : N ^ q.num.natAbs * q.num.natAbs ^ q.den = q.den ^ q.den := by
    have hr : (N : ℝ) ^ q.num.natAbs * (q.num.natAbs : ℝ) ^ q.den = (q.den : ℝ) ^ q.den := by
      rw [hkey, div_pow]
      field_simp
    exact_mod_cast hr
  obtain ⟨ha1, hNb⟩ := H_arith hbpos q.reduced hnat
  have hb1 : q.den ≠ 1 := by
    intro hb1
    rw [hb1] at hNb
    norm_num at hNb
    omega
  refine ⟨q.den, by omega, hNb, ?_⟩
  rw [hqab, ha1, Nat.cast_one]

theorem complex_log_nat (N : ℕ) : Complex.log (N : ℂ) = ((Real.log N : ℝ) : ℂ) := by
  rw [Complex.ofReal_log (Nat.cast_nonneg N), Complex.ofReal_natCast]

/-- Theorem H(i): a Lambert value of `log N` (`N ≥ 2`) is Liouvillian iff `N = m^m`,
and then it equals `log m`. -/
theorem lambert_logNat (hext : TowerExtensionGoal) (hdesc : LambertDescentGoal) :
    LambertLogNatGoal := by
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
    obtain ⟨v, hv, hL, h0⟩ := exists_tower_start hext hl0 hexp
    have hamem : ((Real.log N : ℝ) : ℂ) ∈ towerField v 1 := by
      have hg : v 0 ∈ towerField v 1 := gen_mem_towerField (by norm_num)
      rwa [h0] at hg
    have hspan := (hdesc v hv hL 1 _ w hamem hl0 hw).mp hwL
    obtain ⟨q, hq⟩ := exists_rat_of_mem_towerSpan_one hspan
    rw [h0] at hq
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
    have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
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

/-- `t ↦ t log t` is injective on `(1, ∞)`. -/
theorem mul_log_injOn {x y : ℝ} (hx : 1 < x) (hy : 1 < y)
    (h : x * Real.log x = y * Real.log y) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have h1 : Real.log x < Real.log y := Real.log_lt_log (by linarith) hxy
    have h2 := mul_lt_mul'' hxy h1 (by linarith) (Real.log_pos hx).le
    linarith
  · exact hxy
  · have h1 : Real.log y < Real.log x := Real.log_lt_log (by linarith) hxy
    have h2 := mul_lt_mul'' hxy h1 (by linarith) (Real.log_pos hy).le
    linarith

/-- Theorem H(ii): the real solution `x > 1` of `x^x = N` is Liouvillian iff it is an
integer, iff `N = m^m`. -/
theorem self_power (hext : TowerExtensionGoal) (hdesc : LambertDescentGoal) :
    SelfPowerGoal := by
  intro N hN x hx hxx
  have hxpos : 0 < x := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  -- `y = log x` is a Lambert value of `log N`.
  have hlogN : Real.log N = x * Real.log x := by
    rw [← hxx]
    exact Real.log_rpow hxpos x
  have hw : ((Real.log x : ℝ) : ℂ) * Complex.exp ((Real.log x : ℝ) : ℂ) =
      Complex.log (N : ℂ) := by
    rw [complex_log_nat, ← Complex.ofReal_exp, Real.exp_log hxpos, hlogN]
    push_cast
    ring
  have hH := lambert_logNat hext hdesc N hN _ hw
  -- `x ∈ L ↔ log x ∈ L`.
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
  -- From `N = m^m`, the solution is `m`.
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

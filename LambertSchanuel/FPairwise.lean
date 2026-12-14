import LambertSchanuel.FWeights

/-! # Theorem F(i) (`PairwiseGoal`)

Let `t_j - v t_l = c ∈ L` with `v = m/D`. Then `z_j` is a common root (over `L(z_l)`, `z_l`
transcendental) of `f = D Q_j(Y) - m Q_l(X) - D c` and of `h = P_j(Y)^D - A P_l(X)^m`
(or `P_j(Y)^D P_l(X)^{|m|} - A` if `m < 0`). By `common_monic_factor`:

* `m ≤ 0` is impossible (evaluate at a root of `P_l`);
* `m / D = δ_j / δ_l` (`weight_balance`);
* at a root `σ` of `P_l` there is a root `ρ` of `P_j` with `c = Q_j(ρ) - v Q_l(σ)`;
* at a rational point that is not a root of `P_l`, `A` is algebraic. -/
namespace LambertSchanuel

open Polynomial

local notation "B" => Polynomial (MvPolynomial Unit L)

theorem evPt_C (x : Unit → ℂ) (a : L) : evPt x (MvPolynomial.C a) = (a : ℂ) := by
  simp [evPt]

theorem map_inY (x : Unit → ℂ) (P : Polynomial L) :
    (inY P).map (evPt x) = P.map (algebraMap L ℂ) := by
  simp only [inY, Polynomial.map_map]
  congr 1
  ext a
  simp [evPt]

theorem evPt_inX_coeff (x : Unit → ℂ) (P : Polynomial L) :
    evPt x (P.eval₂ MvPolynomial.C (MvPolynomial.X ())) = (P.map (algebraMap L ℂ)).eval (x ()) := by
  rw [Polynomial.hom_eval₂, eval_map]
  congr 1
  · ext a; simp [evPt]
  · simp [evPt]

theorem map_inX (x : Unit → ℂ) (P : Polynomial L) :
    (inX P).map (evPt x) = C ((P.map (algebraMap L ℂ)).eval (x ())) := by
  rw [inX, Polynomial.map_C, evPt_inX_coeff]

theorem map_ιB (x : Unit → ℂ) (a : L) : (ιB a).map (evPt x) = C (a : ℂ) := by
  simp [ιB, evPt]

theorem transcendental_unit {z : ℂ} (hz : z ∉ L) : AlgebraicIndependent L (fun _ : Unit => z) := by
  rw [algebraicIndependent_unique_type_iff]
  intro halg
  exact hz (L_isExpLogClosed.alg_closed z halg)

theorem exists_root_of_pos {p : Polynomial ℂ} (hp : 0 < p.natDegree) : ∃ σ, p.eval σ = 0 := by
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_root p (by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hp)]; exact_mod_cast hp.ne')
  exact ⟨σ, hσ⟩

theorem exists_rat_nonroot {p : Polynomial ℂ} (hp : p ≠ 0) : ∃ q : ℚ, p.eval (q : ℂ) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hinf : Set.Infinite (Set.range (fun q : ℚ => (q : ℂ))) :=
    Set.infinite_range_of_injective (fun a b h => by exact_mod_cast h)
  apply hinf
  refine (p.roots.toFinset.finite_toSet).subset ?_
  rintro _ ⟨q, rfl⟩
  simp [hp, hall q]

namespace EqFamily

variable {n : ℕ} (E : EqFamily n)

theorem coeff_P_mem_L (j : Fin n) (i : ℕ) : (E.P j).coeff i ∈ L := algebraic_mem_L (E.P_alg j i)
theorem coeff_Q_mem_L (j : Fin n) (i : ℕ) : (E.Q j).coeff i ∈ L := algebraic_mem_L (E.Q_alg j i)

theorem exp_t_eq (j : Fin n) : Complex.exp (E.t j) = E.a j / (E.P j).eval (E.z j) := by
  rw [eq_div_iff (E.eval_P_ne j), mul_comm]
  exact E.eqn j

theorem lc_f_shape (Qj : Polynomial L) (hQ : 0 < Qj.natDegree) {a : L} (ha : a ≠ 0) (r : MvPolynomial Unit L) :
    (ιB a * inY Qj - C r).leadingCoeff = MvPolynomial.C (a * Qj.leadingCoeff) := by
  have hinj : Function.Injective (MvPolynomial.C : L →+* MvPolynomial Unit L) :=
    MvPolynomial.C_injective _ _
  have hdeg : (ιB a * inY Qj).natDegree = Qj.natDegree := by
    rw [show ιB a * inY Qj = C (MvPolynomial.C a) * inY Qj from rfl,
      natDegree_C_mul (by simpa using ha), inY, natDegree_map_eq_of_injective hinj]
  have hlt : (C r).degree < (ιB a * inY Qj).degree := by
    rw [degree_eq_natDegree (p := ιB a * inY Qj) (by
      intro h0; rw [h0, natDegree_zero] at hdeg; omega), hdeg]
    exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hQ)
  rw [leadingCoeff_sub_of_degree_lt hlt, show ιB a * inY Qj = C (MvPolynomial.C a) * inY Qj from rfl,
    leadingCoeff_mul, leadingCoeff_C, inY, leadingCoeff_map_of_injective hinj, map_mul]

/-- The pairwise polynomial data. -/
theorem pair_pointwise (ha : ∀ j, E.a j ∈ L) (ht : ∀ j, E.t j ∉ L) (j l : Fin n)
    {D : ℕ} (hD : 0 < D) {mm : ℤ} {c : ℂ} (hcL : c ∈ L)
    (hrel : (D : ℂ) * E.t j - (mm : ℂ) * E.t l = (D : ℂ) * c) :
    0 < mm ∧
    D * (E.P j).natDegree * (E.Q l).natDegree = mm.toNat * (E.P l).natDegree * (E.Q j).natDegree ∧
    ∀ x : ℂ, ∃ η : ℂ, (D : ℂ) * (E.Q j).eval η - (mm : ℂ) * (E.Q l).eval x - (D : ℂ) * c = 0 ∧
      (E.P j).eval η ^ D =
        E.a j ^ D * E.a l ^ (-mm) * Complex.exp (-(D : ℂ) * c) * (E.P l).eval x ^ mm.toNat := by
  classical
  obtain ⟨Qj, hQj, hQjd⟩ := lift_polynomial_of_mem L (E.Q j) (E.coeff_Q_mem_L j)
  obtain ⟨Ql, hQl, hQld⟩ := lift_polynomial_of_mem L (E.Q l) (E.coeff_Q_mem_L l)
  obtain ⟨Pj, hPj, hPjd⟩ := lift_polynomial_of_mem L (E.P j) (E.coeff_P_mem_L j)
  obtain ⟨Pl, hPl, hPld⟩ := lift_polynomial_of_mem L (E.P l) (E.coeff_P_mem_L l)
  have hzl : E.z l ∉ L := fun h => ht l ((E.solution_mem_L_iff_exponent_mem_L l).mp h)
  have hx0 := transcendental_unit hzl
  have hDL : (D : L) ≠ 0 := by exact_mod_cast hD.ne'
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hPj0 := E.eval_P_ne j
  have hPl0 := E.eval_P_ne l
  have haj0 := E.a_ne j
  have hal0 := E.a_ne l
  have hexp : Complex.exp ((D : ℂ) * E.t j) = Complex.exp ((mm : ℂ) * E.t l) *
      Complex.exp ((D : ℂ) * c) := by
    rw [← Complex.exp_add]; congr 1; linear_combination hrel
  rw [Complex.exp_nat_mul, Complex.exp_int_mul, E.exp_t_eq j, E.exp_t_eq l] at hexp
  have hcLs : (D : ℂ) * c ∈ L := L.mul_mem (L.algebraMap_mem _) hcL
  have hexpcL : Complex.exp (-(D : ℂ) * c) ∈ L :=
    L_isExpLogClosed.exp_mem _ (by rw [neg_mul]; exact L.neg_mem hcLs)
  let c0 : L := ⟨(D : ℂ) * c, hcLs⟩
  have hQjpos : 0 < Qj.natDegree := hQjd ▸ E.Q_deg j
  have hlcQj : Qj.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hQjpos)
  have hcne : (D : L) * Qj.leadingCoeff ≠ 0 := mul_ne_zero hDL hlcQj
  have hevf : ∀ (x y : ℂ), ((ιB (D : L) * inY Qj - (ιB (mm : L) * inX Ql + ιB c0)).map
      (evPt (fun _ => x))).eval y = (D : ℂ) * (E.Q j).eval y - (mm : ℂ) * (E.Q l).eval x -
        (D : ℂ) * c := by
    intro x y
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, map_inY, map_inX,
      map_ιB, eval_sub, eval_add, eval_mul, eval_C, hQj, hQl]
    push_cast [c0]
    ring
  have hflc : (ιB (D : L) * inY Qj - (ιB (mm : L) * inX Ql + ιB c0)).leadingCoeff =
      MvPolynomial.C ((D : L) * Qj.leadingCoeff) := by
    rw [show ιB (mm : L) * inX Ql + ιB c0 =
      C (MvPolynomial.C (mm : L) * (Ql.eval₂ MvPolynomial.C (MvPolynomial.X ())) +
        MvPolynomial.C c0) by simp [ιB, inX]]
    exact lc_f_shape Qj hQjpos hDL _
  have hfz : ((ιB (D : L) * inY Qj - (ιB (mm : L) * inX Ql + ιB c0)).map
      (evPt (fun _ => E.z l))).eval (E.z j) = 0 := by
    rw [hevf]; simp only [EqFamily.t] at hrel ⊢; linear_combination hrel
  -- sign of `mm`
  have hmpos : 0 < mm := by
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hneg | hzero
    · set m' := (-mm).toNat with hm'def
      have hm' : (m' : ℤ) = -mm := Int.toNat_of_nonneg (by omega)
      have hm'pos : 0 < m' := by omega
      let A' : ℂ := E.a j ^ D * E.a l ^ m' * Complex.exp (-(D : ℂ) * c)
      have hA'L : A' ∈ L :=
        L.mul_mem (L.mul_mem (pow_mem (ha j) _) (pow_mem (ha l) _)) hexpcL
      have hA'0 : A' ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ haj0) (pow_ne_zero _ hal0))
        (Complex.exp_ne_zero _)
      let h : B := inY Pj ^ D * inX Pl ^ m' - ιB ⟨A', hA'L⟩
      have hhz : (h.map (evPt (fun _ => E.z l))).eval (E.z j) = 0 := by
        simp only [h, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_inY,
          map_inX, map_ιB, eval_sub, eval_mul, eval_pow, eval_C, hPj, hPl]
        have hmm : mm = -(m' : ℤ) := by omega
        rw [hmm, zpow_neg, zpow_natCast] at hexp
        simp only [A']
        rw [sub_eq_zero]
        rw [div_pow, div_pow, inv_div, div_eq_iff (pow_ne_zero _ hPj0)] at hexp
        rw [hexp, neg_mul, Complex.exp_neg]
        field_simp [Complex.exp_ne_zero, pow_ne_zero _ hal0, pow_ne_zero _ hPl0]
      obtain ⟨σ, hσ⟩ := exists_root_of_pos (E.P_deg l)
      obtain ⟨η, -, hη⟩ := pointwise_common_root hx0 _ h hcne hflc hfz hhz (fun _ => σ)
      simp only [h, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_inY,
        map_inX, map_ιB, eval_sub, eval_mul, eval_pow, eval_C, hPl, hσ,
        zero_pow hm'pos.ne', mul_zero, zero_sub, neg_eq_zero] at hη
      exact hA'0 hη
    · subst hzero
      apply ht j
      have h1 : (D : ℂ) * E.t j = (D : ℂ) * c := by simpa using hrel
      rw [mul_left_cancel₀ hDC h1]
      exact hcL
  -- `mm > 0`
  set m := mm.toNat with hmdef
  have hm : (m : ℤ) = mm := Int.toNat_of_nonneg hmpos.le
  have hmpos' : 0 < m := by omega
  let A : ℂ := E.a j ^ D * E.a l ^ (-mm) * Complex.exp (-(D : ℂ) * c)
  have hAL : A ∈ L := L.mul_mem (L.mul_mem (pow_mem (ha j) _) (zpow_mem (ha l) _)) hexpcL
  have hA0 : A ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ haj0) (zpow_ne_zero _ hal0))
    (Complex.exp_ne_zero _)
  let h : B := inY Pj ^ D - ιB ⟨A, hAL⟩ * inX Pl ^ m
  have hevh : ∀ x y : ℂ, (h.map (evPt (fun _ => x))).eval y =
      (E.P j).eval y ^ D - A * (E.P l).eval x ^ m := by
    intro x y
    simp only [h, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_inY, map_inX,
      map_ιB, eval_sub, eval_mul, eval_pow, eval_C, hPj, hPl]
  have hhz : (h.map (evPt (fun _ => E.z l))).eval (E.z j) = 0 := by
    rw [hevh, sub_eq_zero]
    rw [← hm, zpow_natCast] at hexp
    simp only [A]
    rw [← hm, zpow_neg, zpow_natCast, neg_mul, Complex.exp_neg]
    rw [div_pow, div_pow, div_eq_iff (pow_ne_zero _ hPj0)] at hexp
    rw [hexp]
    field_simp [Complex.exp_ne_zero, pow_ne_zero _ hal0, pow_ne_zero _ hPl0]
  refine ⟨hmpos, ?_, ?_⟩
  · obtain ⟨g, -, hgpos, hgf, hgh⟩ := common_monic_factor hx0 _ h hcne hflc hfz hhz
    have hPjpos : 0 < Pj.natDegree := hPjd ▸ E.P_deg j
    have hPlpos : 0 < Pl.natDegree := hPld ▸ E.P_deg l
    have hQlpos : 0 < Ql.natDegree := hQld ▸ E.Q_deg l
    have hgf' : g ∣ ιB (D : L) * inY Qj - ιB (m : L) * inX Ql - ιB c0 := by
      rw [sub_sub]
      have : ((m : ℕ) : L) = ((mm : ℤ) : L) := by rw [← hm]; push_cast; rfl
      rw [this]; exact hgf
    have := weight_balance Qj Ql Pj Pl hQjpos hQlpos hPjpos hPlpos hD hmpos' c0 ⟨A, hAL⟩
      (fun h0 => hA0 (congrArg Subtype.val h0)) hgpos hgf' hgh
    rw [← hPjd, ← hQld, ← hPld, ← hQjd]
    exact this
  · intro x
    obtain ⟨η, h1, h2⟩ := pointwise_common_root hx0 _ h hcne hflc hfz hhz (fun _ => x)
    refine ⟨η, by rwa [hevf] at h1, ?_⟩
    rw [hevh, sub_eq_zero] at h2
    rw [h2]

theorem algebraic_root {p : Polynomial ℂ} (hp : p ≠ 0) (hcoef : ∀ i, IsAlgebraic ℚ (p.coeff i))
    {r : ℂ} (hr : p.eval r = 0) : IsAlgebraic ℚ r := by
  obtain ⟨q, hq, -⟩ := lift_polynomial_of_mem k p (fun i => mem_algebraicClosure_iff.mpr (hcoef i))
  have hk : IsAlgebraic k r := by
    refine ⟨q, fun h0 => hp (by rw [← hq, h0, Polynomial.map_zero]), ?_⟩
    rw [← Polynomial.eval_map_algebraMap, hq, hr]
  exact hk.restrictScalars ℚ

theorem algebraic_eval {p : Polynomial ℂ} (hcoef : ∀ i, IsAlgebraic ℚ (p.coeff i)) {r : ℂ}
    (hr : IsAlgebraic ℚ r) : IsAlgebraic ℚ (p.eval r) :=
  mem_algebraicClosure_iff.mp (polynomial_eval_mem k p
    (fun i => mem_algebraicClosure_iff.mpr (hcoef i)) (mem_algebraicClosure_iff.mpr hr))

/-- **Theorem F(i)**. -/
theorem pairwiseGoal (ha : ∀ j, E.a j ∈ L) (ht : ∀ j, E.t j ∉ L) : E.PairwiseGoal := by
  intro j l v hv0 hcL
  intro c
  have hcdef : c = E.t j - (v : ℂ) * E.t l := rfl
  have hcL' : c ∈ L := hcL
  clear_value c
  set D := v.den with hDdef
  set mm := v.num with hmmdef
  have hDpos : 0 < D := v.den_pos
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have hvD : (v : ℂ) * D = mm := by exact_mod_cast Rat.mul_den_eq_num v
  have hrel : (D : ℂ) * E.t j - (mm : ℂ) * E.t l = (D : ℂ) * c := by
    rw [hcdef, ← hvD]; ring
  obtain ⟨hmpos, hweight, hpt⟩ := E.pair_pointwise ha ht j l hDpos hcL' hrel
  -- roots
  obtain ⟨σ, hσ⟩ := exists_root_of_pos (E.P_deg l)
  obtain ⟨ρ, hρ1, hρ2⟩ := hpt σ
  have hm0 : mm.toNat ≠ 0 := by omega
  rw [hσ, zero_pow hm0, mul_zero] at hρ2
  have hρ : (E.P j).eval ρ = 0 := pow_eq_zero_iff hDpos.ne' |>.mp hρ2
  have hcform : c = (E.Q j).eval ρ - (v : ℂ) * (E.Q l).eval σ := by
    apply mul_left_cancel₀ hDC
    linear_combination (-1 : ℂ) * hρ1 + (E.Q l).eval σ * hvD
  have hPj0 : E.P j ≠ 0 := ne_zero_of_natDegree_gt (E.P_deg j)
  have hPl0 : E.P l ≠ 0 := ne_zero_of_natDegree_gt (E.P_deg l)
  have hρalg := algebraic_root hPj0 (E.P_alg j) hρ
  have hσalg := algebraic_root hPl0 (E.P_alg l) hσ
  have hcalg : IsAlgebraic ℚ c := by
    rw [hcform]
    exact mem_algebraicClosure_iff.mp (k.sub_mem
      (mem_algebraicClosure_iff.mpr (algebraic_eval (E.Q_alg j) hρalg))
      (k.mul_mem (k.algebraMap_mem v)
        (mem_algebraicClosure_iff.mpr (algebraic_eval (E.Q_alg l) hσalg))))
  refine ⟨?_, hcalg, ⟨ρ, σ, hρ, hσ, hcform⟩, ?_⟩
  · -- the degree ratio
    have hm : ((mm.toNat : ℕ) : ℚ) = (mm : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hmpos.le
    have hv : v = (mm : ℚ) / D := (Rat.num_div_den v).symm
    have hw : (D : ℚ) * (E.P j).natDegree * (E.Q l).natDegree =
        (mm.toNat : ℚ) * (E.P l).natDegree * (E.Q j).natDegree := by exact_mod_cast hweight
    rw [hm] at hw
    have hd1 : ((E.Q j).natDegree : ℚ) ≠ 0 := by exact_mod_cast (E.Q_deg j).ne'
    have hd2 : ((E.Q l).natDegree : ℚ) ≠ 0 := by exact_mod_cast (E.Q_deg l).ne'
    have hp2 : ((E.P l).natDegree : ℚ) ≠ 0 := by exact_mod_cast (E.P_deg l).ne'
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
    rw [hv, EqFamily.δ, EqFamily.δ]
    field_simp
    linear_combination (-1 : ℚ) * hw
  · intro D' m' hD' hm'
    have hrel' : (D' : ℂ) * E.t j - (m' : ℂ) * E.t l = (D' : ℂ) * c := by
      have : (m' : ℂ) = (D' : ℂ) * v := by exact_mod_cast hm'
      rw [hcdef, this]; ring
    obtain ⟨hm'pos, -, hpt'⟩ := E.pair_pointwise ha ht j l hD' hcL' hrel'
    obtain ⟨q, hq⟩ := exists_rat_nonroot hPl0
    obtain ⟨η, hη1, hη2⟩ := hpt' (q : ℂ)
    have hqalg : IsAlgebraic ℚ ((E.Q l).eval (q : ℂ)) := algebraic_eval (E.Q_alg l) (isAlgebraic_algebraMap q)
    -- `η` is algebraic
    have hηalg : IsAlgebraic ℚ η := by
      let p : Polynomial ℂ := Polynomial.C (D' : ℂ) * E.Q j -
        Polynomial.C ((m' : ℂ) * (E.Q l).eval (q : ℂ) + (D' : ℂ) * c)
      have hp0 : p ≠ 0 := by
        intro h0
        have h1 : (Polynomial.C (D' : ℂ) * E.Q j).natDegree = (E.Q j).natDegree :=
          natDegree_C_mul (by exact_mod_cast hD'.ne')
        have h2 : Polynomial.C (D' : ℂ) * E.Q j = Polynomial.C ((m' : ℂ) * (E.Q l).eval (q : ℂ) +
          (D' : ℂ) * c) := sub_eq_zero.mp h0
        rw [h2, natDegree_C] at h1
        exact (E.Q_deg j).ne' h1.symm
      refine algebraic_root hp0 (fun i => ?_) (by
        simp only [p, eval_sub, eval_mul, eval_C]; linear_combination hη1)
      simp only [p, coeff_sub, coeff_C_mul, coeff_C]
      refine mem_algebraicClosure_iff.mp (k.sub_mem (k.mul_mem (k.algebraMap_mem (D' : ℚ))
        (mem_algebraicClosure_iff.mpr (E.Q_alg j i))) ?_)
      split_ifs
      · exact k.add_mem (k.mul_mem (k.algebraMap_mem (m' : ℚ)) (mem_algebraicClosure_iff.mpr hqalg))
          (k.mul_mem (k.algebraMap_mem (D' : ℚ)) (mem_algebraicClosure_iff.mpr hcalg))
      · exact k.zero_mem
    have hPq : (E.P l).eval (q : ℂ) ^ m'.toNat ≠ 0 := pow_ne_zero _ hq
    refine ⟨?_, mul_ne_zero (mul_ne_zero (pow_ne_zero _ (E.a_ne j)) (zpow_ne_zero _ (E.a_ne l)))
      (Complex.exp_ne_zero _)⟩
    have hA : E.a j ^ D' * E.a l ^ (-m') * Complex.exp (-(D' : ℂ) * c) =
        (E.P j).eval η ^ D' / (E.P l).eval (q : ℂ) ^ m'.toNat := by
      rw [hη2, mul_div_cancel_right₀ _ hPq]
    rw [hA]
    exact mem_algebraicClosure_iff.mp (k.div_mem
      (pow_mem (mem_algebraicClosure_iff.mpr (algebraic_eval (E.P_alg j) hηalg)) _)
      (pow_mem (mem_algebraicClosure_iff.mpr (algebraic_eval (E.P_alg l) (isAlgebraic_algebraMap q))) _))

end EqFamily
end LambertSchanuel

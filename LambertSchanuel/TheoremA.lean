import LambertSchanuel.FiniteTowers

/-! Theorem A(a): with algebraic data and `t ≠ 0`, neither `t = Q(z)` nor `z` is
Liouvillian. This is the general-curve form of Lemma 2.4 with `n = 0`. -/
namespace LambertSchanuel

open Complex Polynomial

/-- Evaluation of a polynomial with coefficients in a field `F` at a point of `F`. -/
theorem eval_mem_of_coeff_mem {F : IntermediateField ℚ ℂ} {p : ℂ[X]}
    (hp : ∀ i, p.coeff i ∈ F) {x : ℂ} (hx : x ∈ F) : p.eval x ∈ F := by
  rw [Polynomial.eval_eq_sum_range]
  exact sum_mem fun i _ => F.mul_mem (hp i) (pow_mem hx i)

/-- A root of a nonzero polynomial with coefficients in a tower field lies in it. -/
theorem mem_towerField_of_root {u : ℕ → ℂ} {k : ℕ} {p : ℂ[X]} (hp0 : p ≠ 0)
    (hcoef : ∀ i, p.coeff i ∈ towerField u k) {z : ℂ} (hz : p.eval z = 0) :
    z ∈ towerField u k := by
  apply mem_towerField_of_isAlgebraic
  let A := algebraicClosure (towerGenerated u k) ℂ
  have hlift : p ∈ Polynomial.lifts (algebraMap A ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨p.coeff i, hcoef i⟩, rfl⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).mp hlift
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    exact hp0 (by rw [← hq, Polynomial.map_zero])
  · rw [← Polynomial.aeval_map_algebraMap ℂ z q, hq]
    simpa using hz

theorem sub_C_ne_zero {p : ℂ[X]} (hp : 0 < p.natDegree) (c : ℂ) : p - Polynomial.C c ≠ 0 := by
  intro h
  have : p = Polynomial.C c := sub_eq_zero.mp h
  rw [this, Polynomial.natDegree_C] at hp
  exact lt_irrefl 0 hp

theorem coeff_sub_C_mem {F : IntermediateField ℚ ℂ} {p : ℂ[X]} (hp : ∀ i, p.coeff i ∈ F)
    {c : ℂ} (hc : c ∈ F) (i : ℕ) : (p - Polynomial.C c).coeff i ∈ F := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_C]
  refine F.sub_mem (hp i) ?_
  split_ifs
  · exact hc
  · exact F.zero_mem

/-- One descent step for the curve `P(z) e^{Q(z)} = a`. -/
theorem curve_step (hSC : SchanuelConjecture) {v : ℕ → ℂ} {k : ℕ}
    (hv : IsReducedUpTo v (k + 1)) {P Q : ℂ[X]} (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree)
    (hPc : ∀ i, P.coeff i ∈ towerField v k) (hQc : ∀ i, Q.coeff i ∈ towerField v k)
    {a z : ℂ} (ha : a ∈ towerField v k) (ha0 : a ≠ 0)
    (heq : P.eval z * Complex.exp (Q.eval z) = a)
    (hws : Q.eval z ∈ towerSpan v (k + 1)) : Q.eval z ∈ towerSpan v k := by
  have hvk : IsReducedUpTo v k := fun i hi => hv i (by omega)
  have hexp0 : Complex.exp (Q.eval z) ≠ 0 := Complex.exp_ne_zero _
  have hPz0 : P.eval z ≠ 0 := by
    intro h
    rw [h, zero_mul] at heq
    exact ha0 heq.symm
  unfold towerSpan at hws
  have hboth : Q.eval z ∈ towerField v k ∧ Complex.exp (Q.eval z) ∈ towerField v k := by
    rcases (hv k (by omega)).1 with hE | hL
    · have htF : Q.eval z ∈ towerField v k := by
        refine mem_field_of_mem_span ?_ hws
        rintro _ ⟨i, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with hi | hi
        · exact gen_mem_towerField hi
        · show v i.val ∈ towerField v k
          rw [hi]
          exact hE
      have hzF : z ∈ towerField v k :=
        mem_towerField_of_root (sub_C_ne_zero hQ _) (coeff_sub_C_mem hQc htF)
          (by simp)
      have hPF : P.eval z ∈ towerField v k := eval_mem_of_coeff_mem hPc hzF
      refine ⟨htF, ?_⟩
      have he : Complex.exp (Q.eval z) = a / P.eval z := by
        rw [eq_div_iff hPz0, mul_comm]
        exact heq
      rw [he]
      exact (towerField v k).div_mem ha hPF
    · have heF : Complex.exp (Q.eval z) ∈ towerField v k := by
        refine exp_mem_of_mem_span ?_ hws
        rintro _ ⟨i, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with hi | hi
        · exact exp_gen_mem_towerField hi
        · show Complex.exp (v i.val) ∈ towerField v k
          rw [hi]
          exact hL
      have hPF : P.eval z ∈ towerField v k := by
        have he : P.eval z = a / Complex.exp (Q.eval z) := by
          rw [eq_div_iff hexp0]
          exact heq
        rw [he]
        exact (towerField v k).div_mem ha heF
      have hzF : z ∈ towerField v k :=
        mem_towerField_of_root (sub_C_ne_zero hP _) (coeff_sub_C_mem hPc hPF) (by simp)
      exact ⟨eval_mem_of_coeff_mem hQc hzF, heF⟩
  exact mem_towerSpan_of_exp_mem hSC hvk hboth.1 hboth.2

/-- Theorem A(a) for one equation. -/
theorem not_mem_L_of_algebraic_data (hSC : SchanuelConjecture) {P Q : ℂ[X]}
    (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree)
    (hPa : ∀ i, IsAlgebraic ℚ (P.coeff i)) (hQa : ∀ i, IsAlgebraic ℚ (Q.coeff i))
    {a z : ℂ} (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0)
    (heq : P.eval z * Complex.exp (Q.eval z) = a) (ht : Q.eval z ≠ 0) :
    Q.eval z ∉ L ∧ z ∉ L := by
  have htL : Q.eval z ∉ L := by
    intro htL
    have hexL : Complex.exp (Q.eval z) ∈ L := L_isExpLogClosed.exp_mem _ htL
    let u0 : ℕ → ℂ := fun _ => 0
    have hu0 : IsReducedUpTo u0 0 := fun i hi => absurd hi (Nat.not_lt_zero i)
    obtain ⟨v, m, h, htv, hev⟩ :=
      reachable_two (reachable_of_mem_L htL) (reachable_of_mem_L hexL) hu0
    have hspan := mem_towerSpan_of_exp_mem hSC h.2.2 htv hev
    have key : ∀ k, IsReducedUpTo v k → Q.eval z ∈ towerSpan v k →
        Q.eval z ∈ towerSpan v 0 := by
      intro k
      induction k with
      | zero => exact fun _ h => h
      | succ k ih =>
        intro hvk hws
        exact ih (fun i hi => hvk i (by omega))
          (curve_step hSC hvk hP hQ (fun i => algebraic_mem_towerField (hPa i))
            (fun i => algebraic_mem_towerField (hQa i)) (algebraic_mem_towerField ha) ha0
            heq hws)
    have h0 := key m h.2.2 hspan
    rw [towerSpan_zero, Submodule.mem_bot] at h0
    exact ht h0
  refine ⟨htL, fun hzL => htL ?_⟩
  exact eval_mem_of_coeff_mem (fun i => algebraic_mem_L (hQa i)) hzL

/-- Theorem A(a) in the form of the first conjunct of `AlgebraicDataGoal`. -/
theorem algebraicData_not_mem_L (hSC : SchanuelConjecture) {n : ℕ} (E : EqFamily n)
    (ha : ∀ j, IsAlgebraic ℚ (E.a j)) (ht : ∀ j, E.t j ≠ 0) :
    ∀ j, E.t j ∉ L ∧ E.z j ∉ L := fun j =>
  not_mem_L_of_algebraic_data hSC (E.P_deg j) (E.Q_deg j) (E.P_alg j) (E.Q_alg j) (ha j)
    (E.a_ne j) (E.eqn j) (ht j)

end LambertSchanuel

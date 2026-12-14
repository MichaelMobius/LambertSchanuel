import LambertSchanuel.TheoremA

/-! # Lemma 2.4 in full generality (`RelativeDescentGoal`), from Schanuel

Let `u` be a reduced exhaustive tower, `p ∈ K_n[X, Y]` and `t ∈ L` with `p(t, e^t) = 0`.
If neither specialization `p(t, Y)` nor `p(X, e^t)` vanishes identically, then `t` lies in
the rational span of `u_0, …, u_{n-1}`.

Proof. Exhaustiveness and Proposition 2.2 put `t` in some span `span(u_0, …, u_{N-1})`.
One descent step `N = k + 1 → k` (for `k ≥ n`): if `u_k ∈ K_k`, then `t ∈ K_k` and `e^t` is a
root of the nonzero polynomial `p(t, Y) ∈ K_k[Y]`, hence `e^t ∈ K_k` (towers are relatively
algebraically closed); if `e^{u_k} ∈ K_k`, then `e^t ∈ K_k` and `t` is a root of
`p(X, e^t) ∈ K_k[X]`. In both cases `t, e^t ∈ K_k`, and Proposition 2.2 gives
`t ∈ span(u_0, …, u_{k-1})`. -/
namespace LambertSchanuel

open Polynomial

/-- Specializing a bivariate polynomial over `E ≤ F` at polynomials with coefficients in `F`
gives a polynomial with coefficients in `F`. -/
theorem eval₂_mem_range {E F : IntermediateField ℚ ℂ} (hEF : E ≤ F)
    (p : MvPolynomial (Fin 2) E) {g : Fin 2 → ℂ[X]}
    (hg : ∀ i, g i ∈ (Polynomial.mapRingHom (algebraMap F ℂ)).range) :
    MvPolynomial.eval₂ ((Polynomial.C : ℂ →+* ℂ[X]).comp (algebraMap E ℂ)) g p ∈
      (Polynomial.mapRingHom (algebraMap F ℂ)).range := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C]
    exact ⟨Polynomial.C ⟨(a : ℂ), hEF a.2⟩, by simp⟩
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact mul_mem hp (hg i)

theorem coeff_mem_of_mem_range {F : IntermediateField ℚ ℂ} {q : ℂ[X]}
    (hq : q ∈ (Polynomial.mapRingHom (algebraMap F ℂ)).range) (i : ℕ) : q.coeff i ∈ F := by
  obtain ⟨r, rfl⟩ := hq
  rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  exact (r.coeff i).2

/-- Evaluating a specialization recovers the evaluation of the bivariate polynomial. -/
theorem eval_eval₂_spec {E : IntermediateField ℚ ℂ} (p : MvPolynomial (Fin 2) E)
    (g : Fin 2 → ℂ[X]) (y : ℂ) :
    (MvPolynomial.eval₂ ((Polynomial.C : ℂ →+* ℂ[X]).comp (algebraMap E ℂ)) g p).eval y =
      MvPolynomial.eval₂ (algebraMap E ℂ) (fun i => (g i).eval y) p := by
  have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom y)
    ((Polynomial.C : ℂ →+* ℂ[X]).comp (algebraMap E ℂ)) g p
  rw [Polynomial.coe_evalRingHom] at h
  rw [h]
  congr 1
  ext c
  simp

/-- The specialization `p(t, Y)`. -/
noncomputable def specY {E : IntermediateField ℚ ℂ} (p : MvPolynomial (Fin 2) E) (t : ℂ) : ℂ[X] :=
  MvPolynomial.eval₂ ((Polynomial.C : ℂ →+* ℂ[X]).comp (algebraMap E ℂ))
    (fun i => if i = 0 then Polynomial.C t else Polynomial.X) p

/-- The specialization `p(X, e^t)`. -/
noncomputable def specX {E : IntermediateField ℚ ℂ} (p : MvPolynomial (Fin 2) E) (t : ℂ) : ℂ[X] :=
  MvPolynomial.eval₂ ((Polynomial.C : ℂ →+* ℂ[X]).comp (algebraMap E ℂ))
    (fun i => if i = 0 then Polynomial.X else Polynomial.C (Complex.exp t)) p

/-- The value `p(t, e^t)`. -/
noncomputable def evalTE {E : IntermediateField ℚ ℂ} (p : MvPolynomial (Fin 2) E) (t : ℂ) : ℂ :=
  MvPolynomial.eval₂ (algebraMap E ℂ) (fun i => if i = 0 then t else Complex.exp t) p

theorem specY_eval {E : IntermediateField ℚ ℂ} (p : MvPolynomial (Fin 2) E) (t : ℂ) :
    (specY p t).eval (Complex.exp t) = evalTE p t := by
  rw [specY, eval_eval₂_spec, evalTE]
  congr 1
  funext i
  split_ifs <;> simp

theorem specX_eval {E : IntermediateField ℚ ℂ} (p : MvPolynomial (Fin 2) E) (t : ℂ) :
    (specX p t).eval t = evalTE p t := by
  rw [specX, eval_eval₂_spec, evalTE]
  congr 1
  funext i
  split_ifs <;> simp

theorem C_mem_range {F : IntermediateField ℚ ℂ} {c : ℂ} (hc : c ∈ F) :
    Polynomial.C c ∈ (Polynomial.mapRingHom (algebraMap F ℂ)).range :=
  ⟨Polynomial.C ⟨c, hc⟩, by simp⟩

theorem X_mem_range (F : IntermediateField ℚ ℂ) :
    (Polynomial.X : ℂ[X]) ∈ (Polynomial.mapRingHom (algebraMap F ℂ)).range :=
  ⟨Polynomial.X, by simp⟩

/-- One descent step of Lemma 2.4. -/
theorem relative_step (hSC : SchanuelConjecture) {u : ℕ → ℂ} {n k : ℕ} (hnk : n ≤ k)
    (hu : IsReducedUpTo u (k + 1)) (p : MvPolynomial (Fin 2) (towerField u n)) {t : ℂ}
    (hp : evalTE p t = 0) (hY : specY p t ≠ 0) (hX : specX p t ≠ 0)
    (ht : t ∈ towerSpan u (k + 1)) : t ∈ towerSpan u k := by
  have huk : IsReducedUpTo u k := fun i hi => hu i (by omega)
  have hle : towerField u n ≤ towerField u k := towerField_mono u hnk
  unfold towerSpan at ht
  have hboth : t ∈ towerField u k ∧ Complex.exp t ∈ towerField u k := by
    rcases (hu k (by omega)).1 with hE | hL
    · have htF : t ∈ towerField u k := by
        refine mem_field_of_mem_span ?_ ht
        rintro _ ⟨i, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with hi | hi
        · exact gen_mem_towerField hi
        · show u i.val ∈ towerField u k
          rw [hi]
          exact hE
      refine ⟨htF, mem_towerField_of_root hY ?_ (by rw [specY_eval]; exact hp)⟩
      refine coeff_mem_of_mem_range (eval₂_mem_range hle p ?_)
      intro i
      split_ifs
      · exact C_mem_range htF
      · exact X_mem_range _
    · have heF : Complex.exp t ∈ towerField u k := by
        refine exp_mem_of_mem_span ?_ ht
        rintro _ ⟨i, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with hi | hi
        · exact exp_gen_mem_towerField hi
        · show Complex.exp (u i.val) ∈ towerField u k
          rw [hi]
          exact hL
      refine ⟨mem_towerField_of_root hX ?_ (by rw [specX_eval]; exact hp), heF⟩
      refine coeff_mem_of_mem_range (eval₂_mem_range hle p ?_)
      intro i
      split_ifs
      · exact X_mem_range _
      · exact C_mem_range heF
  exact mem_towerSpan_of_exp_mem hSC huk hboth.1 hboth.2

/-- Iterated descent from `span_m` down to `span_n`. -/
theorem relative_descend (hSC : SchanuelConjecture) {u : ℕ → ℂ} {n : ℕ}
    (p : MvPolynomial (Fin 2) (towerField u n)) {t : ℂ}
    (hp : evalTE p t = 0) (hY : specY p t ≠ 0) (hX : specX p t ≠ 0) :
    ∀ m, n ≤ m → IsReducedUpTo u m → t ∈ towerSpan u m → t ∈ towerSpan u n := by
  intro m
  induction m with
  | zero =>
    intro h _ ht
    obtain rfl : n = 0 := by omega
    exact ht
  | succ k ih =>
    intro h huk ht
    rcases Nat.lt_or_ge k n with hk | hk
    · obtain rfl : n = k + 1 := by omega
      exact ht
    · exact ih hk (fun i hi => huk i (by omega)) (relative_step hSC hk huk p hp hY hX ht)

/-- Lemma 2.4 (`RelativeDescentGoal`) from the repository's Schanuel statement. -/
theorem relativeDescentGoal_of_schanuel (hSC : SchanuelConjecture) : RelativeDescentGoal := by
  intro u hu hex n p t htL hp
  by_cases hY : specY p t = 0
  · exact Or.inr (Or.inl hY)
  by_cases hX : specX p t = 0
  · exact Or.inr (Or.inr hX)
  left
  have hred : ∀ m, IsReducedUpTo u m := fun m i _ => hu i
  obtain ⟨n₁, h₁⟩ := (hex t).mp htL
  obtain ⟨n₂, h₂⟩ := (hex (Complex.exp t)).mp (L_isExpLogClosed.exp_mem t htL)
  let N := max (max n₁ n₂) n
  have htN : t ∈ towerField u N :=
    towerField_mono u (le_trans (le_max_left _ _) (le_max_left _ _)) h₁
  have heN : Complex.exp t ∈ towerField u N :=
    towerField_mono u (le_trans (le_max_right _ _) (le_max_left _ _)) h₂
  exact relative_descend hSC p hp hY hX N (le_max_right _ _) (hred N)
    (mem_towerSpan_of_exp_mem hSC (hred N) htN heN)

end LambertSchanuel

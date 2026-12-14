import LambertSchanuel.TowerRank
import LambertSchanuel.TheoremD

/-! Elementary statement gaps in manuscript v6: the exact step
dichotomy of Proposition 2.2(1), and the degenerate case of Theorem 1.7. -/
namespace LambertSchanuel
open Polynomial

/-- An algebraic element over a tower field already belongs to that
field, since the latter is relatively algebraically closed in ℂ. -/
theorem algebraic_mem_towerField_self {u : ℕ → ℂ} {n : ℕ} {x : ℂ}
    (hx : IsAlgebraic (towerField u n) x) : x ∈ towerField u n := by
  apply mem_towerField_of_isAlgebraic
  exact hx

/-- The missing exact step assertion of Proposition 2.2(1).
The index n is zero-based; the field before adjoining u n is K_n. -/
theorem tower_step_exactly_one (hSC : SchanuelConjecture)
    {u : ℕ → ℂ} {n : ℕ} (hu : IsReducedUpTo u (n+1)) :
    (u n ∈ towerField u n ∧ Transcendental (towerField u n) (Complex.exp (u n))) ∨
    (Complex.exp (u n) ∈ towerField u n ∧ Transcendental (towerField u n) (u n)) := by
  have hn := hu n (Nat.lt_succ_self n)
  have hprev : IsReducedUpTo u n := fun i hi => hu i (by omega)
  rcases hn.1 with hx | he
  · left
    refine ⟨hx, ?_⟩
    intro halg
    exact hn.2 (mem_towerSpan_of_exp_mem hSC hprev hx (algebraic_mem_towerField_self halg))
  · right
    refine ⟨he, ?_⟩
    intro halg
    exact hn.2 (mem_towerSpan_of_exp_mem hSC hprev (algebraic_mem_towerField_self halg) he)

/-- A zero-exponent solution is precisely a simultaneous solution of
the two polynomial equations. This is unconditional. -/
theorem degenerate_solution_iff (P Q : Polynomial ℂ) (a z : ℂ) :
    (P.eval z * Complex.exp (Q.eval z) = a ∧ Q.eval z = 0) ↔
      (Q.eval z = 0 ∧ P.eval z = a) := by
  constructor
  · rintro ⟨h, hQ⟩
    exact ⟨hQ, by simpa [hQ] using h⟩
  · rintro ⟨hQ, hP⟩
    exact ⟨by simp [hQ, hP], hQ⟩

/-- Each zero-exponent solution set is finite for a nonzero Q. -/
theorem degenerate_solution_finite (P Q : Polynomial ℂ) (a : ℂ)
    (hQ : Q ≠ 0) :
    Set.Finite {z : ℂ | Q.eval z = 0 ∧ P.eval z = a} := by
  classical
  refine Q.roots.toFinset.finite_toSet.subset ?_
  intro z hz
  change z ∈ Q.roots.toFinset
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
  exact hz.1

/-- The set of degenerate collision pairs in Theorem 1.7 is finite. -/
theorem degenerate_collision_pairs_finite
    (P₁ Q₁ P₂ Q₂ : Polynomial ℂ) (a₁ a₂ : ℂ)
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) :
    Set.Finite {z : ℂ × ℂ |
      (P₁.eval z.1 * Complex.exp (Q₁.eval z.1) = a₁ ∧ Q₁.eval z.1 = 0) ∧
      (P₂.eval z.2 * Complex.exp (Q₂.eval z.2) = a₂ ∧ Q₂.eval z.2 = 0)} := by
  have h := (degenerate_solution_finite P₁ Q₁ a₁ hQ₁).prod
    (degenerate_solution_finite P₂ Q₂ a₂ hQ₂)
  apply h.subset
  intro z hz
  exact ⟨(degenerate_solution_iff _ _ _ _).mp hz.1,
    (degenerate_solution_iff _ _ _ _).mp hz.2⟩

/-- The coordinates of each degenerate pair are algebraic when Q has
algebraic coefficients. No Schanuel or Hermite–Lindemann is used. -/
theorem degenerate_solution_algebraic (Q : Polynomial k) (hQ : Q ≠ 0)
    (z : ℂ) (hz : (Q.map (algebraMap k ℂ)).eval z = 0) :
    IsAlgebraic ℚ z := by
  have h : IsAlgebraic k z := ⟨Q, hQ, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hz⟩
  exact h.restrictScalars ℚ

end LambertSchanuel

import LambertSchanuel.Liouvillian

namespace LambertSchanuel

/-- The equation family as in §1.2. Coefficients in the embedded algebraic closure
    are encoded by algebraicity over ℚ, rather than by a separate embedding. -/
structure EqFamily (n : ℕ) where
  P : Fin n → Polynomial ℂ
  Q : Fin n → Polynomial ℂ
  a : Fin n → ℂ
  z : Fin n → ℂ
  P_deg : ∀ j, 0 < (P j).natDegree
  Q_deg : ∀ j, 0 < (Q j).natDegree
  P_alg : ∀ j i, IsAlgebraic ℚ ((P j).coeff i)
  Q_alg : ∀ j i, IsAlgebraic ℚ ((Q j).coeff i)
  a_ne : ∀ j, a j ≠ 0
  eqn : ∀ j, (P j).eval (z j) * Complex.exp ((Q j).eval (z j)) = a j

namespace EqFamily

variable {n : ℕ} (E : EqFamily n)

noncomputable def t (j : Fin n) : ℂ := (E.Q j).eval (E.z j)
noncomputable def δ (j : Fin n) : ℚ := ((E.P j).natDegree : ℚ) / (E.Q j).natDegree
noncomputable def s (j : Fin n) : ℂ := E.t j / (E.δ j : ℂ)

/-- Normalized form of the paper's equivalence relation. -/
def approx (j l : Fin n) : Prop := E.s j - E.s l ∈ k

theorem delta_pos (j : Fin n) : 0 < E.δ j := by
  unfold δ
  exact div_pos (by exact_mod_cast E.P_deg j) (by exact_mod_cast E.Q_deg j)

theorem delta_ne (j : Fin n) : E.δ j ≠ 0 := ne_of_gt (E.delta_pos j)

theorem eval_P_ne (j : Fin n) : (E.P j).eval (E.z j) ≠ 0 := by
  intro h
  apply E.a_ne j
  simpa [h] using (E.eqn j).symm

theorem approx_refl (j : Fin n) : E.approx j j := by
  simp [approx]

theorem approx_symm {j l : Fin n} (h : E.approx j l) : E.approx l j := by
  change E.s j - E.s l ∈ k at h
  change E.s l - E.s j ∈ k
  have hn := k.neg_mem h
  convert hn using 1 <;> ring

theorem approx_trans {i j l : Fin n} (h₁ : E.approx i j) (h₂ : E.approx j l) :
    E.approx i l := by
  change E.s i - E.s j ∈ k at h₁
  change E.s j - E.s l ∈ k at h₂
  change E.s i - E.s l ∈ k
  have hs := k.add_mem h₁ h₂
  convert hs using 1 <;> ring

theorem approx_equivalence : Equivalence E.approx :=
  ⟨E.approx_refl, fun h => E.approx_symm h, fun h₁ h₂ => E.approx_trans h₁ h₂⟩

/-- A bijective enumeration of equivalence classes by Fin r, with a chosen representative.
    Both coverage and distinctness are explicit, unlike the initial ZIP. -/
structure Representatives (r : ℕ) where
  cls : Fin n → Fin r
  rep : Fin r → Fin n
  section_cls : ∀ c, cls (rep c) = c
  covers : ∀ j, E.approx j (rep (cls j))
  distinct : ∀ c d, c ≠ d → ¬ E.approx (rep c) (rep d)

end EqFamily
end LambertSchanuel

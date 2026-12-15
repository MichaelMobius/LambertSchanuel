import LambertSchanuel.CompositionFactor
import LambertSchanuel.ExpPolynomialInfinitude
import LambertSchanuel.LindemannBridge

/-! # Proposition 1.8, infinitude, in the article's form

If the polynomial generator `g` of `k(P, Q)` has degree at least two, the equation
`P(z)e^{Q(z)} = a` has infinitely many pairs of distinct transcendental solutions with the same
exponent `Q(z)`. Unconditional.

The analytic input is `infinite_E_collisions` (ChatGPT's `ExpPolynomialInfinitude`); this file
supplies the passage from `k(P, Q) = k(g)` to `P = A ∘ g`, `Q = B ∘ g`, and transcendence of the
solutions via Hermite–Lindemann. -/
namespace LambertSchanuel

open Polynomial

theorem isAlgebraic_of_mem_k (x : k) : IsAlgebraic ℚ (x : ℂ) :=
  mem_algebraicClosure_iff.mp x.2

theorem isAlgebraic_coeff_map_k (P : Polynomial k) (i : ℕ) :
    IsAlgebraic ℚ ((P.map (algebraMap k ℂ)).coeff i) := by
  rw [coeff_map]
  exact isAlgebraic_of_mem_k _

/-- **Proposition 1.8, infinitude.** -/
theorem propositionE_infinite (P Q g : Polynomial k) (hP : 0 < P.natDegree)
    (hQ : 0 < Q.natDegree)
    (hgen : fieldPQ P Q = IntermediateField.adjoin k {algebraMap (Polynomial k) (RatFunc k) g})
    (hg : 2 ≤ g.natDegree) (a : k) (ha : a ≠ 0) :
    {p : ℂ × ℂ | p.1 ≠ p.2 ∧
      (P.map (algebraMap k ℂ)).eval p.1 * Complex.exp ((Q.map (algebraMap k ℂ)).eval p.1) = a ∧
      (P.map (algebraMap k ℂ)).eval p.2 * Complex.exp ((Q.map (algebraMap k ℂ)).eval p.2) = a ∧
      (Q.map (algebraMap k ℂ)).eval p.1 = (Q.map (algebraMap k ℂ)).eval p.2 ∧
      ¬ IsAlgebraic ℚ p.1 ∧ ¬ IsAlgebraic ℚ p.2}.Infinite := by
  obtain ⟨A, B, hA, hB⟩ := exists_comp_of_generator (by omega) hgen
  let φ := algebraMap k ℂ
  have hinj : Function.Injective φ := φ.injective
  have hPc : P.map φ = (A.map φ).comp (g.map φ) := by rw [hA, map_comp]
  have hQc : Q.map φ = (B.map φ).comp (g.map φ) := by rw [hB, map_comp]
  have hA0 : A.map φ ≠ 0 := by
    rw [Ne, Polynomial.map_eq_zero_iff hinj]
    rintro rfl
    rw [zero_comp] at hA
    rw [hA, natDegree_zero] at hP
    exact lt_irrefl 0 hP
  have hBdeg : 0 < (B.map φ).natDegree := by
    rw [natDegree_map_eq_of_injective hinj]
    rw [hB, natDegree_comp] at hQ
    exact Nat.pos_of_mul_pos_right hQ
  have hgdeg : 2 ≤ (g.map φ).natDegree := by rwa [natDegree_map_eq_of_injective hinj]
  have ha' : (φ a) ≠ 0 := (map_ne_zero_iff φ hinj).mpr ha
  have hinf := infinite_E_collisions (A.map φ) (B.map φ) (g.map φ) (φ a) hA0 hBdeg hgdeg ha'
  refine hinf.mono ?_
  rintro ⟨z₁, z₂⟩ ⟨hne, h₁, h₂, hQeq, hQ0⟩
  simp only at hne h₁ h₂ hQeq hQ0
  rw [← hPc, ← hQc] at h₁ h₂
  rw [← hQc] at hQeq hQ0
  have hQne : Q.map φ ≠ 0 := by
    rw [Ne, Polynomial.map_eq_zero_iff hinj]
    rintro rfl
    rw [natDegree_zero] at hQ
    exact lt_irrefl 0 hQ
  have haalg : IsAlgebraic ℚ (φ a) := isAlgebraic_of_mem_k a
  have htr : ∀ z, (P.map φ).eval z * Complex.exp ((Q.map φ).eval z) = φ a →
      (Q.map φ).eval z ≠ 0 → ¬ IsAlgebraic ℚ z := by
    intro z hz hz0 halg
    exact hz0 ((algebraic_solution_iff (isAlgebraic_coeff_map_k P) (isAlgebraic_coeff_map_k Q)
      hQne haalg ha' hz).mp halg)
  refine ⟨hne, h₁, h₂, hQeq, htr z₁ h₁ hQ0, htr z₂ h₂ (hQeq ▸ hQ0)⟩

end LambertSchanuel

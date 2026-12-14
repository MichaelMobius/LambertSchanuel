import LambertSchanuel.Lindemann.Basic
import LambertSchanuel.TheoremD

/-! # Hermite–Lindemann without Schanuel, and the unconditional parts it unlocks

`LambertSchanuel/Lindemann/*` is Yuyang Zhao's proof of the Lindemann–Weierstrass theorem
from current Mathlib, backported to the pinned Mathlib (`Backports.lean`). From it:

* `hermiteLindemann`: the repository's `HermiteLindemann` proposition, with no hypothesis;
* `theoremD_coprime`: the coprime case of Theorem 1.7 (D), unconditional as in the article;
* `algebraic_solution_iff`: a solution with algebraic data is algebraic iff its exponent
  vanishes, which completes the description of degenerate collisions in Theorem 1.7. -/
namespace LambertSchanuel

open Polynomial

theorem isAlgebraic_int_of_rat {x : ℂ} (hx : IsAlgebraic ℚ x) : IsAlgebraic ℤ x :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr hx

/-- **Hermite–Lindemann**, unconditionally. -/
theorem hermiteLindemann : HermiteLindemann := by
  intro a ha0 ha hea
  exact Complex.transcendental_exp ha0 (isAlgebraic_int_of_rat ha) (isAlgebraic_int_of_rat hea)

/-- **Theorem 1.7 (D), coprime case**, without Schanuel's conjecture. -/
theorem theoremD_coprime
    {P₁ Q₁ P₂ Q₂ : (k : Type)[X]} {a₁ a₂ : k}
    {m₁ m₂ : ℕ} (ha₁ : a₁ ≠ 0) (hm₁ : 0 < m₁) (hQ₁ : 0 < Q₁.natDegree)
    (hQ₂ : 0 < Q₂.natDegree)
    (hdeg : (Hres P₁ Q₁ a₁ m₁).natDegree ≠ 0 ∨ (Hres P₂ Q₂ a₂ m₂).natDegree ≠ 0)
    (hS : resultant (Hres P₁ Q₁ a₁ m₁) (Hres P₂ Q₂ a₂ m₂) ≠ 0)
    {v z₁ z₂ : ℂ} (hv : v ≠ 0)
    (h₁ : (Q₁.map (algebraMap k ℂ)).eval z₁ = m₁ * v)
    (h₁' : (P₁.map (algebraMap k ℂ)).eval z₁ * Complex.exp (m₁ * v) = a₁)
    (h₂ : (Q₂.map (algebraMap k ℂ)).eval z₂ = m₂ * v)
    (h₂' : (P₂.map (algebraMap k ℂ)).eval z₂ * Complex.exp (m₂ * v) = a₂) : False :=
  no_collision_of_resultant_ne_zero hermiteLindemann ha₁ hm₁ hQ₁ hQ₂ hdeg hS hv h₁ h₁' h₂ h₂'

/-- The exponent of a solution is transcendental unless it vanishes (Hermite–Lindemann). -/
theorem exponent_transcendental_or_zero {P Q : ℂ[X]}
    (hP : ∀ i, IsAlgebraic ℚ (P.coeff i)) (hQ : ∀ i, IsAlgebraic ℚ (Q.coeff i))
    {a z : ℂ} (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0) (hz : IsAlgebraic ℚ z)
    (h : P.eval z * Complex.exp (Q.eval z) = a) : Q.eval z = 0 := by
  have hk : ∀ {R : ℂ[X]}, (∀ i, IsAlgebraic ℚ (R.coeff i)) →
      R.eval z ∈ algebraicClosure ℚ ℂ := by
    intro R hR
    rw [Polynomial.eval_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (mem_algebraicClosure_iff.mpr (hR i))
      (pow_mem (mem_algebraicClosure_iff.mpr hz) i)
  by_contra hne
  have hPz : P.eval z ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact ha0 h.symm
  have hexp : Complex.exp (Q.eval z) = a / P.eval z := by
    field_simp
    rw [mul_comm]
    exact h
  have hq : a / P.eval z ∈ algebraicClosure ℚ ℂ :=
    div_mem (mem_algebraicClosure_iff.mpr ha) (hk hP)
  exact hermiteLindemann _ hne (mem_algebraicClosure_iff.mp (hk hQ))
    (hexp ▸ mem_algebraicClosure_iff.mp hq)

/-- Degenerate solutions are exactly the algebraic ones (Theorem 1.7, last sentence). -/
theorem algebraic_solution_iff {P Q : ℂ[X]}
    (hP : ∀ i, IsAlgebraic ℚ (P.coeff i)) (hQ : ∀ i, IsAlgebraic ℚ (Q.coeff i))
    (hQ0 : Q ≠ 0) {a z : ℂ} (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0)
    (h : P.eval z * Complex.exp (Q.eval z) = a) :
    IsAlgebraic ℚ z ↔ Q.eval z = 0 := by
  refine ⟨fun hz => exponent_transcendental_or_zero hP hQ ha ha0 hz h, fun hQz => ?_⟩
  -- `z` is a root of the nonzero polynomial `Q`, whose coefficients are algebraic.
  have hQalg : IsAlgebraic (algebraicClosure ℚ ℂ) z := by
    let Q' : (algebraicClosure ℚ ℂ)[X] :=
      ∑ i ∈ Q.support, Polynomial.monomial i ⟨Q.coeff i, mem_algebraicClosure_iff.mpr (hQ i)⟩
    have hmap : Q'.map (algebraMap _ ℂ) = Q := by
      ext i
      simp only [Q', Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hi : i ∈ Q.support
      · rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (fun h' => absurd hi h')]
        simp
      · rw [Finset.sum_eq_zero (fun b hb => by
          have : b ≠ i := fun e => hi (e ▸ hb)
          simp [this])]
        simp [Polynomial.notMem_support_iff.mp hi]
    refine ⟨Q', fun h0 => hQ0 ?_, ?_⟩
    · rw [← hmap, h0, Polynomial.map_zero]
    · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hmap, hQz]
  exact hQalg.restrictScalars ℚ

end LambertSchanuel

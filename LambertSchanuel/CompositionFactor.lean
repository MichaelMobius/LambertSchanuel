import LambertSchanuel.TheoremE

/-! # Polynomials in `k(g)` are polynomials in `g`

If `g ∈ K[X]` is nonconstant, `K` is algebraically closed, and a polynomial `P` lies in the
subfield `K(g)` of `K(X)`, then `P = A ∘ g` for a polynomial `A`. With the generator `g` of
`k(P, Q)` (Proposition 1.8) this gives the factorizations `P = A ∘ g`, `Q = B ∘ g` used by the
infinitude part of Proposition 1.8. -/
namespace LambertSchanuel

open Polynomial

section
variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Clearing a denominator: `P · B(g) = A(g)` with `B ≠ 0` forces `P = A₀(g)`. -/
theorem exists_comp_of_mul_comp {g P : K[X]} (hg : 0 < g.natDegree) :
    ∀ (n : ℕ) (A B : K[X]), B.natDegree = n → B ≠ 0 → P * B.comp g = A.comp g →
      ∃ A₀ : K[X], P = A₀.comp g := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A B hn hB h
    by_cases hB0 : B.natDegree = 0
    · -- constant denominator
      rw [natDegree_eq_zero] at hB0
      obtain ⟨c, rfl⟩ := hB0
      have hc : c ≠ 0 := by rintro rfl; exact hB (by simp)
      refine ⟨C c⁻¹ * A, ?_⟩
      rw [mul_comp, C_comp, ← h, C_comp, mul_comm P, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc,
        C_1, one_mul]
    · -- a root `β` of `B` is a root of `A`; cancel `g - β`
      obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root B (by
        rw [degree_eq_natDegree hB]; exact_mod_cast hB0)
      have hgβ : 0 < (g - C β).natDegree := by rwa [natDegree_sub_C]
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (g - C β) (by
        rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hgβ)]; exact_mod_cast hgβ.ne')
      have hgx : g.eval x = β := by
        have := hx; simp only [IsRoot, eval_sub, eval_C] at this; linear_combination this
      have hAβ : A.IsRoot β := by
        have := congrArg (eval x) h
        simp only [eval_mul, eval_comp, hgx] at this
        rw [IsRoot, ← this, hβ.eq_zero, mul_zero]
      set A' := A /ₘ (X - C β) with hA'def
      set B' := B /ₘ (X - C β) with hB'def
      have hA' : A = (X - C β) * A' := (mul_divByMonic_eq_iff_isRoot.mpr hAβ).symm
      have hB' : B = (X - C β) * B' := (mul_divByMonic_eq_iff_isRoot.mpr hβ).symm
      clear_value A' B'
      have hB'0 : B' ≠ 0 := by
        rintro rfl; rw [mul_zero] at hB'; exact hB hB'
      have hdeg : B'.natDegree < n := by
        rw [← hn, hB', natDegree_mul (X_sub_C_ne_zero β) hB'0, natDegree_X_sub_C]
        omega
      have hgne : g - C β ≠ 0 := ne_zero_of_natDegree_gt hgβ
      have h' : P * B'.comp g = A'.comp g := by
        rw [hA', hB', mul_comp, mul_comp, sub_comp, X_comp, C_comp] at h
        have : (g - C β) * (P * B'.comp g) = (g - C β) * A'.comp g := by
          linear_combination h
        exact mul_left_cancel₀ hgne this
      exact ih _ hdeg A' B' rfl hB'0 h'

/-- A polynomial lying in `K(g)` is a polynomial in `g`. -/
theorem exists_comp_of_mem_adjoin {g P : K[X]} (hg : 0 < g.natDegree)
    (hP : algebraMap K[X] (RatFunc K) P ∈
      IntermediateField.adjoin K {algebraMap K[X] (RatFunc K) g}) :
    ∃ A : K[X], P = A.comp g := by
  have hcomp : ∀ R : K[X], aeval (algebraMap K[X] (RatFunc K) g) R =
      algebraMap K[X] (RatFunc K) (R.comp g) := by
    intro R
    rw [comp_eq_aeval, aeval_algebraMap_apply]
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff (F := K) (algebraMap K[X] (RatFunc K) P)).mp hP
  rw [hcomp, hcomp] at hrs
  have hinj := IsFractionRing.injective K[X] (RatFunc K)
  by_cases hs : s.comp g = 0
  · rw [hs, map_zero, div_zero] at hrs
    exact ⟨0, by rw [zero_comp]; exact hinj (by rw [hrs, map_zero])⟩
  · have hs0 : s ≠ 0 := by rintro rfl; exact hs (zero_comp)
    have hsne : algebraMap K[X] (RatFunc K) (s.comp g) ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ hinj]
    have h : P * s.comp g = r.comp g := by
      apply hinj
      rw [map_mul, hrs, div_mul_cancel₀ _ hsne]
    exact exists_comp_of_mul_comp hg _ r s rfl hs0 h

end

/-- `k = ℚ̄ ⊂ ℂ` is algebraically closed. -/
instance isAlgClosed_k : IsAlgClosed k :=
  IsAlgClosure.isAlgClosed (R := ℚ) (K := algebraicClosure ℚ ℂ)

/-- **Proposition 1.8, composition form.** With `k(P, Q) = k(g)` and `g` nonconstant,
`P = A ∘ g` and `Q = B ∘ g`. -/
theorem exists_comp_of_generator {P Q g : Polynomial k} (hg : 0 < g.natDegree)
    (hgen : fieldPQ P Q = IntermediateField.adjoin k {algebraMap (Polynomial k) (RatFunc k) g}) :
    ∃ A B : Polynomial k, P = A.comp g ∧ Q = B.comp g := by
  have hPm : algebraMap (Polynomial k) (RatFunc k) P ∈ fieldPQ P Q :=
    IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have hQm : algebraMap (Polynomial k) (RatFunc k) Q ∈ fieldPQ P Q :=
    IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)
  rw [hgen] at hPm hQm
  obtain ⟨A, hA⟩ := exists_comp_of_mem_adjoin hg hPm
  obtain ⟨B, hB⟩ := exists_comp_of_mem_adjoin hg hQm
  exact ⟨A, B, hA, hB⟩

end LambertSchanuel

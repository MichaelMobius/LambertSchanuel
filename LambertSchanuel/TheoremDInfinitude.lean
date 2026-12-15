import LambertSchanuel.TheoremDNoDegree
import LambertSchanuel.ExpPolynomialSumZeros

/-! Converse resultant specialization and the common-factor direction of D.
The support condition is explicit until its automatic validity for common
nonunit factors of the article's resultants has been proved. -/
namespace LambertSchanuel
open Polynomial
open scoped BigOperators

/-- A padded resultant over the complex numbers vanishes only at a
common root if the first polynomial retains its positive degree. -/
theorem common_root_of_padded_resultant_zero (f g : ℂ[X]) (n : ℕ)
    (hf : 0 < f.natDegree) (hg : g.natDegree ≤ n)
    (he : resultant f g f.natDegree n = 0) :
    ∃ z : ℂ, f.eval z = 0 ∧ g.eval z = 0 := by
  have hf0 : f ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hf
    omega
  rw [Polynomial.resultant_eq_prod_eval f g n hg (IsAlgClosed.splits f)] at he
  have hp := (mul_eq_zero.mp he).resolve_left
    (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hf0))
  have hz0 : (0 : ℂ) ∈ f.roots.map g.eval := Multiset.prod_eq_zero_iff.mp hp
  obtain ⟨z, hz, hez⟩ := Multiset.mem_map.mp hz0
  exact ⟨z, Polynomial.isRoot_of_mem_roots hz, hez⟩

/-- The first polynomial keeps its degree after specializing V and Y. -/
theorem fPoly_specialization (Q : (k : Type)[X]) (m : ℕ) (v y : ℂ) :
    (fPoly Q m).map (evalVY v y) =
      Q.map (algebraMap k ℂ) - C ((m : ℂ) * v) := by
  have hc : (evalVY v y).comp (algebraMap k BiPoly) = algebraMap k ℂ := by
    ext c
    exact evalVY_algebraMap v y c
  simp only [fPoly, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_C]
  rw [hc]
  simp [evalVY, varV]

theorem gPoly_specialization (P : (k : Type)[X]) (a : k) (m : ℕ) (v : ℂ) :
    (gPoly P a m).map (evalVY v (Complex.exp v)) =
      P.map (algebraMap k ℂ) * C (Complex.exp ((m : ℂ) * v)) - C (a : ℂ) := by
  have hc : (evalVY v (Complex.exp v)).comp (algebraMap k BiPoly) = algebraMap k ℂ := by
    ext c
    exact evalVY_algebraMap v _ c
  simp only [gPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_map,
    Polynomial.map_C]
  rw [hc, evalVY_algebraMap]
  have hy : evalVY v (Complex.exp v) (varY ^ m) = Complex.exp ((m : ℂ) * v) := by
    simp [evalVY, varY, ← Complex.exp_nat_mul]
  rw [hy]

/-- Every zero of the specialized resultant lifts to an actual solution,
without a leading-coefficient exception for the second polynomial. -/
theorem solution_of_evalVY_Hres_eq_zero {P Q : (k : Type)[X]} {a : k} {m : ℕ}
    (hQ : 0 < Q.natDegree) {v : ℂ}
    (he : evalVY v (Complex.exp v) (Hres P Q a m) = 0) :
    ∃ z : ℂ, (Q.map (algebraMap k ℂ)).eval z = (m : ℂ) * v ∧
      (P.map (algebraMap k ℂ)).eval z * Complex.exp ((m : ℂ) * v) = (a : ℂ) := by
  let f := (fPoly Q m).map (evalVY v (Complex.exp v))
  let g := (gPoly P a m).map (evalVY v (Complex.exp v))
  have hf : f.natDegree = (fPoly Q m).natDegree := by
    dsimp [f]
    rw [fPoly_specialization, Polynomial.natDegree_sub_C,
      Polynomial.natDegree_map, fPoly_natDegree]
  have hfpos : 0 < f.natDegree := by rw [hf, fPoly_natDegree]; exact hQ
  have hg : g.natDegree ≤ (gPoly P a m).natDegree := Polynomial.natDegree_map_le
  have he' : resultant f g f.natDegree (gPoly P a m).natDegree = 0 := by
    rw [hf]
    change resultant ((fPoly Q m).map _) ((gPoly P a m).map _) _ _ = 0
    rw [Polynomial.resultant_map_map]
    exact he
  obtain ⟨z, hz, hz'⟩ := common_root_of_padded_resultant_zero f g _ hfpos hg he'
  dsimp [f] at hz
  dsimp [g] at hz'
  rw [fPoly_specialization, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hz
  rw [gPoly_specialization, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_C, sub_eq_zero] at hz'
  exact ⟨z, hz, hz'⟩

/-- A bivariate polynomial along the exponential curve is a finite
exponential-polynomial sum in its nonzero Y-coefficients. -/
theorem evalVY_exp_sum (H : BiPoly) (v : ℂ) :
    evalVY v (Complex.exp v) H =
      ∑ i ∈ H.support, ((H.coeff i).map (algebraMap k ℂ)).eval v *
        Complex.exp ((C (i : ℂ) * X : ℂ[X]).eval v) := by
  change H.eval₂ (eval₂RingHom (algebraMap k ℂ) v) (Complex.exp v) = _
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Polynomial.eval_map, ← Complex.exp_nat_mul]

theorem infinite_bipoly_exp_zeros (H : BiPoly)
    (htwo : ∃ i ∈ H.support, ∃ j ∈ H.support, i ≠ j) :
    {v : ℂ | evalVY v (Complex.exp v) H = 0}.Infinite := by
  classical
  let A : ℕ → ℂ[X] := fun i => (H.coeff i).map (algebraMap k ℂ)
  let Q : ℕ → ℂ[X] := fun i => C (i : ℂ) * X
  have ha (i : ℕ) (hi : i ∈ H.support) : A i ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap k ℂ).injective).mpr
      (Polynomial.mem_support_iff.mp hi)
  have hq (i : ℕ) (_ : i ∈ H.support) (j : ℕ) (_ : j ∈ H.support) (hij : i ≠ j) :
      0 < (Q i - Q j).natDegree := by
    have hc : (i : ℂ) - (j : ℂ) ≠ 0 := by
      intro h
      apply hij
      exact_mod_cast sub_eq_zero.mp h
    change 0 < (C (i : ℂ) * X - C (j : ℂ) * X).natDegree
    rw [← sub_mul, ← Polynomial.C_sub, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X]
    decide
  apply (infinite_exp_poly_sum_zeros H.support A Q ha hq htwo).mono
  intro v hv
  change evalVY v (Complex.exp v) H = 0
  rw [evalVY_exp_sum]
  exact hv

/-- Infinitely many nondegenerate collision parameters from a common
factor with at least two nonzero Y-coefficients. -/
theorem theoremD_infinite_parameters_of_common_factor
    {P₁ Q₁ P₂ Q₂ : (k : Type)[X]} {a₁ a₂ : k} {m₁ m₂ : ℕ}
    (hQ₁ : 0 < Q₁.natDegree) (hQ₂ : 0 < Q₂.natDegree)
    (H : BiPoly) (h₁ : H ∣ Hres P₁ Q₁ a₁ m₁) (h₂ : H ∣ Hres P₂ Q₂ a₂ m₂)
    (htwo : ∃ i ∈ H.support, ∃ j ∈ H.support, i ≠ j) :
    {v : ℂ | v ≠ 0 ∧ ∃ z₁ z₂ : ℂ,
      (Q₁.map (algebraMap k ℂ)).eval z₁ = (m₁ : ℂ) * v ∧
      (P₁.map (algebraMap k ℂ)).eval z₁ * Complex.exp ((m₁ : ℂ) * v) = (a₁ : ℂ) ∧
      (Q₂.map (algebraMap k ℂ)).eval z₂ = (m₂ : ℂ) * v ∧
      (P₂.map (algebraMap k ℂ)).eval z₂ * Complex.exp ((m₂ : ℂ) * v) = (a₂ : ℂ)}.Infinite := by
  obtain ⟨U, hU⟩ := h₁
  obtain ⟨V, hV⟩ := h₂
  apply ((infinite_bipoly_exp_zeros H htwo).sdiff (Set.finite_singleton (0 : ℂ))).mono
  intro v hv
  have he : evalVY v (Complex.exp v) H = 0 := hv.1
  have hv0 : v ≠ 0 := hv.2
  have e₁ : evalVY v (Complex.exp v) (Hres P₁ Q₁ a₁ m₁) = 0 := by
    rw [hU, map_mul, he, zero_mul]
  have e₂ : evalVY v (Complex.exp v) (Hres P₂ Q₂ a₂ m₂) = 0 := by
    rw [hV, map_mul, he, zero_mul]
  obtain ⟨z₁, hz₁, hz₁'⟩ := solution_of_evalVY_Hres_eq_zero hQ₁ e₁
  obtain ⟨z₂, hz₂, hz₂'⟩ := solution_of_evalVY_Hres_eq_zero hQ₂ e₂
  exact ⟨hv0, z₁, z₂, hz₁, hz₁', hz₂, hz₂'⟩

end LambertSchanuel

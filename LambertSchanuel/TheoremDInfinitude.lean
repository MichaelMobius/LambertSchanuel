import LambertSchanuel.TheoremDNoDegree
import LambertSchanuel.ExpPolynomialSumZeros

/-! Converse resultant specialization and the common-factor direction of D.
A unit constant coefficient rules out one-term nonunit common factors. -/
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

/-- A nonunit divisor of a polynomial with unit constant coefficient has
at least two nonzero coefficients. -/
theorem two_support_of_nonunit_dvd_unit_constant {H F : BiPoly}
    (hd : H ∣ F) (hF : IsUnit (F.coeff 0)) (hH : ¬ IsUnit H) :
    ∃ i ∈ H.support, ∃ j ∈ H.support, i ≠ j := by
  obtain ⟨G, hG⟩ := hd
  have hc : IsUnit (H.coeff 0) := by
    have hu : IsUnit (H.coeff 0 * G.coeff 0) := by
      simpa only [hG, Polynomial.mul_coeff_zero] using hF
    exact isUnit_of_mul_isUnit_left hu
  have h0 : 0 ∈ H.support := Polynomial.mem_support_iff.mpr hc.ne_zero
  by_contra! h
  have he : H = C (H.coeff 0) := by
    ext n
    by_cases hn : n = 0
    · subst n
      simp
    · have hnot : n ∉ H.support := fun hm => hn (h n hm 0 h0)
      rw [Polynomial.notMem_support_iff.mp hnot, Polynomial.coeff_C]
      simp [hn]
  exact hH (he.symm ▸ Polynomial.isUnit_C.mpr hc)

/-- At Y=0, the second resultant input is a nonzero constant and the
first retains its algebraic leading coefficient. Hence Hres has a unit
constant coefficient as a polynomial over k[V]. -/
theorem Hres_constantCoeff_isUnit (P Q : (k : Type)[X]) (a : k) (m : ℕ)
    (hQ : 0 < Q.natDegree) (ha : a ≠ 0) (hm : 0 < m) :
    IsUnit ((Hres P Q a m).coeff 0) := by
  let e : BiPoly →+* Polynomial k := Polynomial.constantCoeff
  have hc : e.comp (algebraMap k BiPoly) = Polynomial.C := by
    ext c
    simp [e, Polynomial.algebraMap_apply]
  have hf : (fPoly Q m).map e =
      Q.map Polynomial.C - C ((m : Polynomial k) * X) := by
    simp only [fPoly, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_C]
    rw [hc]
    simp [e, varV]
  have hg : (gPoly P a m).map e = C (Polynomial.C (-a)) := by
    simp only [gPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_map,
      Polynomial.map_C]
    rw [hc]
    have hY : e (varY ^ m) = 0 := by
      rw [map_pow]
      have hY' : e varY = 0 := by simp [e, varY]
      rw [hY', zero_pow hm.ne']
    rw [hY]
    simp [e, Polynomial.algebraMap_apply]
  have hcoeff : ((fPoly Q m).map e).coeff (fPoly Q m).natDegree =
      Polynomial.C Q.leadingCoeff := by
    rw [hf, fPoly_natDegree, Polynomial.coeff_sub, Polynomial.coeff_map,
      Polynomial.coeff_C]
    rw [if_neg hQ.ne', sub_zero]
    rfl
  have hres : (Hres P Q a m).coeff 0 =
      (Polynomial.C Q.leadingCoeff) ^ (gPoly P a m).natDegree *
        (Polynomial.C (-a)) ^ (fPoly Q m).natDegree := by
    calc
      _ = e (Hres P Q a m) := rfl
      _ = resultant ((fPoly Q m).map e) ((gPoly P a m).map e)
          (fPoly Q m).natDegree (gPoly P a m).natDegree := by
        rw [Polynomial.resultant_map_map]
        rfl
      _ = _ := by rw [hg, Polynomial.resultant_C_right, hcoeff]
  rw [hres]
  have hQ0 : Q ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hQ
    omega
  exact ((Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr
    (Polynomial.leadingCoeff_ne_zero.mpr hQ0))).pow _).mul
      ((Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr ha))).pow _)

/-- D's common nonunit factor direction without an extra support premise. -/
theorem theoremD_infinite_parameters
    {P₁ Q₁ P₂ Q₂ : (k : Type)[X]} {a₁ a₂ : k} {m₁ m₂ : ℕ}
    (hQ₁ : 0 < Q₁.natDegree) (hQ₂ : 0 < Q₂.natDegree)
    (ha₁ : a₁ ≠ 0) (hm₁ : 0 < m₁)
    (H : BiPoly) (hH : ¬ IsUnit H)
    (h₁ : H ∣ Hres P₁ Q₁ a₁ m₁) (h₂ : H ∣ Hres P₂ Q₂ a₂ m₂) :
    {v : ℂ | v ≠ 0 ∧ ∃ z₁ z₂ : ℂ,
      (Q₁.map (algebraMap k ℂ)).eval z₁ = (m₁ : ℂ) * v ∧
      (P₁.map (algebraMap k ℂ)).eval z₁ * Complex.exp ((m₁ : ℂ) * v) = (a₁ : ℂ) ∧
      (Q₂.map (algebraMap k ℂ)).eval z₂ = (m₂ : ℂ) * v ∧
      (P₂.map (algebraMap k ℂ)).eval z₂ * Complex.exp ((m₂ : ℂ) * v) = (a₂ : ℂ)}.Infinite :=
  theoremD_infinite_parameters_of_common_factor hQ₁ hQ₂ H h₁ h₂
    (two_support_of_nonunit_dvd_unit_constant h₁
      (Hres_constantCoeff_isUnit P₁ Q₁ a₁ m₁ hQ₁ ha₁ hm₁) hH)

/-- Infinitely many distinct pairs, rather than only infinitely many
parameters. The parameter is recovered uniquely from the first coordinate
because the first normalization integer is positive. -/
theorem theoremD_infinite_pairs
    {P₁ Q₁ P₂ Q₂ : (k : Type)[X]} {a₁ a₂ : k} {m₁ m₂ : ℕ}
    (hQ₁ : 0 < Q₁.natDegree) (hQ₂ : 0 < Q₂.natDegree)
    (ha₁ : a₁ ≠ 0) (hm₁ : 0 < m₁)
    (H : BiPoly) (hH : ¬ IsUnit H)
    (h₁ : H ∣ Hres P₁ Q₁ a₁ m₁) (h₂ : H ∣ Hres P₂ Q₂ a₂ m₂) :
    {p : ℂ × ℂ | ∃ v : ℂ, v ≠ 0 ∧
      (Q₁.map (algebraMap k ℂ)).eval p.1 = (m₁ : ℂ) * v ∧
      (P₁.map (algebraMap k ℂ)).eval p.1 * Complex.exp ((m₁ : ℂ) * v) = (a₁ : ℂ) ∧
      (Q₂.map (algebraMap k ℂ)).eval p.2 = (m₂ : ℂ) * v ∧
      (P₂.map (algebraMap k ℂ)).eval p.2 * Complex.exp ((m₂ : ℂ) * v) = (a₂ : ℂ)}.Infinite := by
  let T := {p : ℂ × ℂ | ∃ v : ℂ, v ≠ 0 ∧
      (Q₁.map (algebraMap k ℂ)).eval p.1 = (m₁ : ℂ) * v ∧
      (P₁.map (algebraMap k ℂ)).eval p.1 * Complex.exp ((m₁ : ℂ) * v) = (a₁ : ℂ) ∧
      (Q₂.map (algebraMap k ℂ)).eval p.2 = (m₂ : ℂ) * v ∧
      (P₂.map (algebraMap k ℂ)).eval p.2 * Complex.exp ((m₂ : ℂ) * v) = (a₂ : ℂ)}
  let recover : ℂ × ℂ → ℂ :=
    fun p => (Q₁.map (algebraMap k ℂ)).eval p.1 / (m₁ : ℂ)
  have hv := theoremD_infinite_parameters hQ₁ hQ₂ ha₁ hm₁ H hH h₁ h₂
  apply Set.Infinite.of_image recover
  apply hv.mono
  intro v hv'
  rcases hv' with ⟨hv0, z₁, z₂, hz₁, hz₁', hz₂, hz₂'⟩
  refine ⟨(z₁, z₂), ⟨v, hv0, hz₁, hz₁', hz₂, hz₂'⟩, ?_⟩
  change (Q₁.map (algebraMap k ℂ)).eval z₁ / (m₁ : ℂ) = v
  have hm : (m₁ : ℂ) ≠ 0 := by exact_mod_cast hm₁.ne'
  apply (div_eq_iff hm).mpr
  rw [hz₁, mul_comm]

/-- Nondegenerate collision pairs in the positive integer normalization
of Theorem D. No requirement that the two coordinates differ is imposed:
the two equations may be different, or may coincide. -/
def DCollisionPairs (P₁ Q₁ P₂ Q₂ : Polynomial k) (a₁ a₂ : k) (m₁ m₂ : ℕ) :
    Set (ℂ × ℂ) :=
  {p | ∃ v : ℂ, v ≠ 0 ∧
      (Q₁.map (algebraMap k ℂ)).eval p.1 = (m₁ : ℂ) * v ∧
      (P₁.map (algebraMap k ℂ)).eval p.1 * Complex.exp ((m₁ : ℂ) * v) = (a₁ : ℂ) ∧
      (Q₂.map (algebraMap k ℂ)).eval p.2 = (m₂ : ℂ) * v ∧
      (P₂.map (algebraMap k ℂ)).eval p.2 * Complex.exp ((m₂ : ℂ) * v) = (a₂ : ℂ)}

/-- Both coordinates of every nondegenerate collision are transcendental
for algebraic nonzero targets and positive normalizations. -/
theorem DCollisionPairs_transcendental
    {P₁ Q₁ P₂ Q₂ : Polynomial k} {a₁ a₂ : k} {m₁ m₂ : ℕ}
    (hQ₁ : 0 < Q₁.natDegree) (hQ₂ : 0 < Q₂.natDegree)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {p : ℂ × ℂ} (hp : p ∈ DCollisionPairs P₁ Q₁ P₂ Q₂ a₁ a₂ m₁ m₂) :
    ¬ IsAlgebraic ℚ p.1 ∧ ¬ IsAlgebraic ℚ p.2 := by
  obtain ⟨v, hv, h₁, h₁', h₂, h₂'⟩ := hp
  have ht := transcendental_of_collision hermiteLindemann ha₁ hm₁ hQ₁ hv h₁ h₁'
  have aux (Q : Polynomial k) (m : ℕ) (hm : 0 < m) (z : ℂ)
      (hz : (Q.map (algebraMap k ℂ)).eval z = (m : ℂ) * v) :
      ¬ IsAlgebraic ℚ z := by
    intro halg
    have hzmem : z ∈ k := mem_algebraicClosure_iff.mpr halg
    have hQmem : (Q.map (algebraMap k ℂ)).eval z ∈ k := by
      have he : (Q.map (algebraMap k ℂ)).eval z =
          algebraMap k ℂ (Polynomial.aeval (⟨z, hzmem⟩ : k) Q) := by
        rw [← Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def,
          Polynomial.eval₂_eq_eval_map]
        rfl
      rw [he]
      exact (Polynomial.aeval (⟨z, hzmem⟩ : k) Q).2
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hma : IsAlgebraic ℚ ((m : ℂ) * v) := by
      rw [← hz]
      exact mem_algebraicClosure_iff.mp hQmem
    apply ht
    have he : ((m : ℂ) * v) / (m : ℂ) = v := by
      apply (div_eq_iff hm0).mpr
      ring
    rw [← he]
    apply mem_algebraicClosure_iff.mp
    exact k.div_mem (mem_algebraicClosure_iff.mpr hma) (k.natCast_mem m)
  exact ⟨aux Q₁ m₁ hm₁ p.1 h₁, aux Q₂ m₂ hm₂ p.2 h₂⟩

/-- The two directions of Theorem D in one statement: relative primality
is equivalent to an empty nondegenerate collision set; failure of relative
primality is equivalent to an infinite collision set. -/
theorem theoremD_collision_dichotomy
    {P₁ Q₁ P₂ Q₂ : Polynomial k} {a₁ a₂ : k} {m₁ m₂ : ℕ}
    (hQ₁ : 0 < Q₁.natDegree) (hQ₂ : 0 < Q₂.natDegree)
    (ha₁ : a₁ ≠ 0) (hm₁ : 0 < m₁) :
    (IsRelPrime (Hres P₁ Q₁ a₁ m₁) (Hres P₂ Q₂ a₂ m₂) ↔
      DCollisionPairs P₁ Q₁ P₂ Q₂ a₁ a₂ m₁ m₂ = ∅) ∧
    (¬ IsRelPrime (Hres P₁ Q₁ a₁ m₁) (Hres P₂ Q₂ a₂ m₂) ↔
      (DCollisionPairs P₁ Q₁ P₂ Q₂ a₁ a₂ m₁ m₂).Infinite) := by
  classical
  have hempty (hr : IsRelPrime (Hres P₁ Q₁ a₁ m₁) (Hres P₂ Q₂ a₂ m₂)) :
      DCollisionPairs P₁ Q₁ P₂ Q₂ a₁ a₂ m₁ m₂ = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨v, hv, h₁, h₁', h₂, h₂'⟩ := hp
    exact theoremD_gcd_no_degree ha₁ hm₁ hQ₁ hQ₂ hr hv h₁ h₁' h₂ h₂'
  have hinfinite (hr : ¬ IsRelPrime (Hres P₁ Q₁ a₁ m₁) (Hres P₂ Q₂ a₂ m₂)) :
      (DCollisionPairs P₁ Q₁ P₂ Q₂ a₁ a₂ m₁ m₂).Infinite := by
    have hex : ∃ H : BiPoly, H ∣ Hres P₁ Q₁ a₁ m₁ ∧
        H ∣ Hres P₂ Q₂ a₂ m₂ ∧ ¬ IsUnit H := by
      by_contra hn
      apply hr
      intro H h₁ h₂
      by_contra hH
      exact hn ⟨H, h₁, h₂, hH⟩
    obtain ⟨H, h₁, h₂, hH⟩ := hex
    exact theoremD_infinite_pairs hQ₁ hQ₂ ha₁ hm₁ H hH h₁ h₂
  refine ⟨⟨hempty, ?_⟩, ⟨hinfinite, ?_⟩⟩
  · intro he
    by_contra hn
    have hi := hinfinite hn
    rw [he] at hi
    exact hi Set.finite_empty
  · intro hi hr
    rw [hempty hr] at hi
    exact hi Set.finite_empty


/-- With a unit constant coefficient, a nonzero resultant detects relative
primality even over the coefficient domain, not only its fraction field. -/
theorem isRelPrime_of_resultant_ne_zero_of_isUnit_coeff_zero
    {R : Type*} [CommRing R] [IsDomain R] {f g : R[X]}
    (hf : IsUnit (f.coeff 0)) (hr : resultant f g ≠ 0) :
    IsRelPrime f g := by
  classical
  let K := FractionRing R
  let φ := algebraMap R K
  have hinj : Function.Injective φ := IsFractionRing.injective R K
  have hf0 : f ≠ 0 := by
    intro h
    apply not_isUnit_zero (R := R)
    simpa only [h, Polynomial.coeff_zero] using hf
  have hfmap : f.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hf0
  have hrmap : resultant (f.map φ) (g.map φ) ≠ 0 := by
    intro hz
    have e : resultant (f.map φ) (g.map φ) = φ (resultant f g) := by
      calc
        _ = resultant (f.map φ) (g.map φ) f.natDegree g.natDegree := by
          rw [natDegree_map_eq_of_injective hinj f, natDegree_map_eq_of_injective hinj g]
        _ = _ := resultant_map_map f g f.natDegree g.natDegree φ
    rw [e] at hz
    exact hr (hinj (hz.trans (map_zero φ).symm))
  have hc : IsCoprime (f.map φ) (g.map φ) := by
    by_contra hn
    exact hrmap (resultant_eq_zero_iff.mpr ⟨Or.inl hfmap, hn⟩)
  have hrel : IsRelPrime (f.map φ) (g.map φ) :=
    isRelPrime_iff_isCoprime.mpr hc
  intro d hdf hdg
  have hdf' : d.map φ ∣ f.map φ := by
    obtain ⟨q, hq⟩ := hdf
    exact ⟨q.map φ, by rw [hq, Polynomial.map_mul]⟩
  have hdg' : d.map φ ∣ g.map φ := by
    obtain ⟨q, hq⟩ := hdg
    exact ⟨q.map φ, by rw [hq, Polynomial.map_mul]⟩
  have hd := Polynomial.natDegree_eq_zero_of_isUnit (hrel hdf' hdg')
  rw [natDegree_map_eq_of_injective hinj d] at hd
  obtain ⟨q, hq⟩ := hdf
  have hu : IsUnit (d.coeff 0 * q.coeff 0) := by
    rw [← Polynomial.mul_coeff_zero, ← hq]
    exact hf
  have hdu : IsUnit (Polynomial.C (d.coeff 0)) :=
    Polynomial.isUnit_C.mpr (isUnit_of_mul_isUnit_left hu)
  exact (Polynomial.eq_C_of_natDegree_eq_zero hd).symm ▸ hdu

/-- The computable resultant criterion of section 6, in both directions. -/
theorem Hres_isRelPrime_iff_resultant_ne_zero
    {P₁ Q₁ P₂ Q₂ : Polynomial k} {a₁ a₂ : k} {m₁ m₂ : ℕ}
    (hQ₁ : 0 < Q₁.natDegree) (ha₁ : a₁ ≠ 0) (hm₁ : 0 < m₁) :
    IsRelPrime (Hres P₁ Q₁ a₁ m₁) (Hres P₂ Q₂ a₂ m₂) ↔
      resultant (Hres P₁ Q₁ a₁ m₁) (Hres P₂ Q₂ a₂ m₂) ≠ 0 := by
  have hu := Hres_constantCoeff_isUnit (P := P₁) hQ₁ ha₁ hm₁
  refine ⟨fun h => resultant_ne_zero_of_isRelPrime (Or.inl ?_) h,
    isRelPrime_of_resultant_ne_zero_of_isUnit_coeff_zero hu⟩
  intro h
  exact not_isUnit_zero (by simpa only [h, Polynomial.coeff_zero] using hu)

end LambertSchanuel

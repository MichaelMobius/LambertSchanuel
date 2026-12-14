import LambertSchanuel.LangCore
import LambertSchanuel.TheoremD

/-! # `k(u)` is algebraically closed in `L(u)`

For `k = ℚ̄ ⊆ L ⊆ ℂ` and `u` algebraically independent over `L`: an element of `L(u)` that is
algebraic over `k(u)` lies in `k(u)`. This is the key step of Lang's theorem (a regular
extension that is free from `L` is linearly disjoint from it), via `specialization_core`. -/
namespace LambertSchanuel

open MvPolynomial IntermediateField.algebraAdjoinAdjoin

section
variable (L : IntermediateField ℚ ℂ) (hkL : k ≤ L)

/-- `k → L` as an algebra. -/
@[reducible] noncomputable def algebraKL : Algebra k L :=
  (IntermediateField.inclusion hkL).toRingHom.toAlgebra

end

theorem algebraic_over_k_mem (L : IntermediateField ℚ ℂ) (hkL : k ≤ L) :
    letI := algebraKL L hkL
    ∀ x : L, IsAlgebraic k x → ∃ c : k, algebraMap k L c = x := by
  letI := algebraKL L hkL
  haveI : IsScalarTower k L ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro x hx
  have hxC : IsAlgebraic k (x : ℂ) := hx.algHom (IsScalarTower.toAlgHom k L ℂ)
  have hxQ : IsAlgebraic ℚ (x : ℂ) := hxC.restrictScalars ℚ
  exact ⟨⟨x, mem_algebraicClosure_iff.mpr hxQ⟩, Subtype.ext rfl⟩

/-- **`k(u)` is algebraically closed in `L(u)`.** -/
theorem mem_adjoin_k_of_algebraic (L : IntermediateField ℚ ℂ) (hkL : k ≤ L) {d : ℕ}
    {u : Fin d → ℂ} (hu : AlgebraicIndependent L u) {c : ℂ}
    (hc : c ∈ IntermediateField.adjoin L (Set.range u))
    (halg : IsAlgebraic (IntermediateField.adjoin k (Set.range u)) c) :
    c ∈ IntermediateField.adjoin k (Set.range u) := by
  letI := algebraKL L hkL
  haveI : IsScalarTower k L ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Infinite k := CharZero.infinite _
  have hinj : Function.Injective (algebraMap k L) := (algebraMap k L).injective
  have huk : AlgebraicIndependent k u := hu.restrictScalars hinj
  obtain ⟨A, B, hAB⟩ := (IntermediateField.mem_adjoin_range_iff L u c).mp hc
  by_cases hB0 : aeval u B = 0
  · rw [hAB, hB0, div_zero]
    exact IntermediateField.zero_mem _
  have hB : B ≠ 0 := by rintro rfl; exact hB0 (map_zero _)
  -- a polynomial relation with coefficients in `k[u]`
  have halg' : IsAlgebraic (Algebra.adjoin k (Set.range u)) c :=
    halg.restrictScalars (Algebra.adjoin k (Set.range u))
  obtain ⟨μ0, hμ0, hμ0c⟩ := halg'
  let e := huk.aevalEquiv
  let μ : Polynomial (MvPolynomial (Fin d) k) := μ0.map e.symm.toRingHom
  have hμ : μ ≠ 0 := by
    intro h
    exact hμ0 ((Polynomial.map_eq_zero_iff (f := e.symm.toRingHom) e.symm.injective).mp h)
  have hcoeff : ∀ i, aeval u (μ.coeff i) = ((μ0.coeff i : Algebra.adjoin k (Set.range u)) : ℂ) := by
    intro i
    simp only [μ, Polynomial.coeff_map]
    rw [← AlgebraicIndependent.algebraMap_aevalEquiv huk]
    simp [e]
  have hdeg : μ.natDegree = μ0.natDegree := by
    simp only [μ]
    exact Polynomial.natDegree_map_eq_of_injective e.symm.injective _
  set N := μ.natDegree with hN
  have hΨ : ∑ i ∈ Finset.range (N + 1),
      map (algebraMap k L) (μ.coeff i) * A ^ i * B ^ (N - i) = 0 := by
    have hLinj := (algebraicIndependent_iff_injective_aeval).mp hu
    apply hLinj
    rw [map_zero, map_sum]
    have h1 : ∀ i ∈ Finset.range (N + 1),
        aeval u (map (algebraMap k L) (μ.coeff i) * A ^ i * B ^ (N - i)) =
          aeval u B ^ N * (((μ0.coeff i : Algebra.adjoin k (Set.range u)) : ℂ) * c ^ i) := by
      intro i hi
      have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [map_mul, map_mul, map_pow, map_pow, MvPolynomial.aeval_map_algebraMap, hcoeff, hAB,
        div_pow]
      rw [show aeval u B ^ N = aeval u B ^ i * aeval u B ^ (N - i) by
        rw [← pow_add, Nat.add_sub_cancel' hiN]]
      field_simp
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have h2 : ∑ i ∈ Finset.range (N + 1),
        ((μ0.coeff i : Algebra.adjoin k (Set.range u)) : ℂ) * c ^ i = 0 := by
      rw [Polynomial.aeval_eq_sum_range] at hμ0c
      rw [hdeg]
      simpa [Algebra.smul_def] using hμ0c
    rw [h2, mul_zero]
  obtain ⟨A', B', hB', hrel⟩ := specialization_core (algebraic_over_k_mem L hkL) A B hB μ hμ hΨ
  have hrel' := congrArg (aeval u) hrel
  simp only [map_mul, MvPolynomial.aeval_map_algebraMap] at hrel'
  have hB'0 : aeval u B' ≠ 0 := by
    intro h0
    exact hB' ((algebraicIndependent_iff_injective_aeval).mp huk (by rw [h0, map_zero]))
  rw [IntermediateField.mem_adjoin_range_iff]
  refine ⟨A', B', ?_⟩
  rw [hAB, div_eq_div_iff hB0 hB'0, hrel']
  ring

end LambertSchanuel

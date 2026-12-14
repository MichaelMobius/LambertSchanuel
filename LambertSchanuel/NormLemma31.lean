import LambertSchanuel.NormAssembly
import LambertSchanuel.GenericTransport

/-! Lemma 3.1 of manuscript v6, in actual field coordinates.
First work over the field of the other coordinates, with Q(z) as
the transcendental parameter. The simple-extension degree and its
norm are computed together, not assumed as extra hypotheses. -/
namespace LambertSchanuel
open Polynomial

section
variable {K : Type*} [Field K] [CharZero K] [Algebra K ℂ]

/-- If a polynomial value is transcendental, so is its argument. -/
theorem transcendental_of_polynomial_aeval (Q : Polynomial K) (z : ℂ)
    (ht : Transcendental K (aeval z Q)) : Transcendental K z := by
  intro hz
  apply ht
  clear ht
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact (isAlgebraic_algebraMap a).mul (hz.pow n)

/-- An affine change of a transcendental coordinate with nonzero
slope over the coefficient field preserves transcendence. -/
theorem transcendental_affine_coordinate (x : ℂ) (hx : Transcendental K x)
    (a b : K) (ha : a ≠ 0) :
    Transcendental K (algebraMap K ℂ a * x + algebraMap K ℂ b) := by
  intro h
  apply hx
  have hh := (h.sub (isAlgebraic_algebraMap b)).mul (isAlgebraic_algebraMap a⁻¹)
  have ha' : algebraMap K ℂ a ≠ 0 := (_root_.map_ne_zero _).mpr ha
  have he : (algebraMap K ℂ a * x + algebraMap K ℂ b - algebraMap K ℂ b) *
      algebraMap K ℂ a⁻¹ = x := by
    rw [map_inv₀]
    field_simp
    ring
  exact he ▸ hh

/-- The irreducible equation, extension degree, and exact norm of a
polynomial evaluated at the root over K(Q(z)). In particular, the
constant multiplying the monic exponent-root polynomial is explicit. -/
theorem simple_extension_norm_of_polynomial_value (P Q : Polynomial K)
    (hQ : 0 < Q.natDegree) (z : ℂ)
    (ht : Transcendental K (aeval z Q)) :
    let t := aeval z Q
    let H := IntermediateField.adjoin K {t}
    let J := IntermediateField.adjoin H {z}
    let q := Q.map (algebraMap K H) - C (IntermediateField.AdjoinSimple.gen K t)
    let p := P.map (algebraMap K H)
    let P' := P.map (algebraMap K ℂ)
    let Q' := Q.map (algebraMap K ℂ)
    Irreducible q ∧ Module.finrank H J = Q.natDegree ∧
      algebraMap H ℂ (Algebra.norm H (aeval (IntermediateField.AdjoinSimple.gen H z) p)) =
        (((-1 : ℂ) ^ (Q'.natDegree * P'.natDegree) *
          (P'.leadingCoeff ^ Q'.natDegree * (-1 : ℂ) ^ P'.natDegree)) /
          Q'.leadingCoeff ^ P'.natDegree) *
          (exponentRootPolynomial P' Q').eval t := by
  dsimp only
  let t := aeval z Q
  let H := IntermediateField.adjoin K {t}
  let J := IntermediateField.adjoin H {z}
  let q := Q.map (algebraMap K H) - C (IntermediateField.AdjoinSimple.gen K t)
  let p := P.map (algebraMap K H)
  let P' := P.map (algebraMap K ℂ)
  let Q' := Q.map (algebraMap K ℂ)
  have hi : Irreducible q :=
    polynomial_value_irreducible z (transcendental_of_polynomial_aeval Q z ht) Q hQ
  have hpmap : p.map (algebraMap H ℂ) = P' := by
    dsimp [p, P']
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hqmap : q.map (algebraMap H ℂ) = Q' - C t := by
    dsimp only [q, Q']
    rw [Polynomial.map_sub, Polynomial.map_map, ← IsScalarTower.algebraMap_eq,
      Polynomial.map_C, IntermediateField.AdjoinSimple.algebraMap_gen]
  have hz : aeval z q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hqmap,
      Polynomial.eval_sub, Polynomial.eval_C]
    change Q'.eval z - aeval z Q = 0
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact sub_self _
  have hza : IsAlgebraic H z := ⟨q, hi.ne_zero, hz⟩
  letI : FiniteDimensional H J := IntermediateField.adjoin.finiteDimensional hza.isIntegral
  let pb := IntermediateField.adjoin.powerBasis hza.isIntegral
  have hpb : aeval pb.gen q = 0 := by
    apply (algebraMap J ℂ).injective
    rw [map_zero]
    change (↑(aeval (IntermediateField.AdjoinSimple.gen H z) q) : ℂ) = 0
    rw [IntermediateField.AdjoinSimple.coe_aeval_gen_apply]
    exact hz
  have hdeg : q.natDegree = Q.natDegree := by
    dsimp only [q]
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_map]
  have hmin : q = C q.leadingCoeff * minpoly H z :=
    minpoly.Irreducible.eq_minpoly hi hz
  have hdegmin : (minpoly H z).natDegree = Q.natDegree := by
    have hh := congrArg Polynomial.natDegree hmin
    rw [Polynomial.natDegree_C_mul (Polynomial.leadingCoeff_ne_zero.mpr hi.ne_zero)] at hh
    exact hh.symm.trans hdeg
  have hQ'deg : Q'.natDegree = Q.natDegree := Polynomial.natDegree_map _
  have hlc : algebraMap H ℂ q.leadingCoeff = Q'.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_map_of_injective (algebraMap H ℂ).injective, hqmap]
    unfold Polynomial.leadingCoeff
    rw [Polynomial.natDegree_sub_C, Polynomial.coeff_sub, Polynomial.coeff_C]
    have hn : Q'.natDegree ≠ 0 := by omega
    simp [hn]
  refine ⟨hi, ?_, ?_⟩
  · rw [IntermediateField.adjoin.finrank hza.isIntegral, hdegmin]
  · have hn := specialized_norm_factor pb p q P' Q' t hpmap hqmap hi hpb
    rw [hlc] at hn
    exact hn

end
end LambertSchanuel

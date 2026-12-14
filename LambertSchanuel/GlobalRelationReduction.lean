import LambertSchanuel.RelationObstruction
import LambertSchanuel.NormAssembly

/-! Isolate two variable factors of a global norm relation. All the
remaining factors are evaluated in the field of the other coordinates.
The local norm formulas and their hypotheses remain explicit. -/
namespace LambertSchanuel
open Polynomial
open scoped BigOperators

/-- Absorb every factor except two into the coefficient field. -/
theorem two_factors_mem_of_prod_mem {n : ℕ}
    (K : IntermediateField ℚ ℂ) (f : Fin n → ℂ) (j l : Fin n)
    (hjl : j ≠ l) (hf : ∀ i, f i ≠ 0)
    (hother : ∀ i, i ≠ j → i ≠ l → f i ∈ K)
    (hprod : (∏ i, f i) ∈ K) :
    f j * f l ∈ K := by
  classical
  let s := (Finset.univ.erase j).erase l
  let B := ∏ i ∈ s, f i
  have hB : B ∈ K := by
    apply K.prod_mem
    intro i hi
    have hi' := Finset.mem_erase.mp hi
    exact hother i (Finset.mem_erase.mp hi'.2).1 hi'.1
  have hB0 : B ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hf i)
  have he : f j * f l * B = ∏ i, f i := by
    rw [mul_assoc]
    dsimp [B, s]
    rw [Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hjl, Finset.mem_univ l⟩),
      Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have he' : f j * f l = (∏ i, f i) / B := (eq_div_iff hB0).mpr he
  rw [he']
  exact K.div_mem hprod hB

/-- A nonzero affine expression in a transcendental coordinate cannot
be algebraic over the rationals if the coefficient field contains k. -/
theorem nonalg_affine_of_transcendental (K : IntermediateField ℚ ℂ)
    (hk : k ≤ K) (x a b : ℂ) (hx : Transcendental K x)
    (ha : a ∈ K) (ha0 : a ≠ 0) (hb : b ∈ K) :
    ¬ IsAlgebraic ℚ (a*x+b) := by
  intro h
  have hmem : a*x+b ∈ K := hk (mem_algebraicClosure_iff.mpr h)
  have hsub : a*x ∈ K := by
    have hh := K.sub_mem hmem hb
    convert hh using 1 <;> ring
  have hdiv := K.div_mem hsub ha
  have hxe : a*x/a = x := by field_simp
  rw [hxe] at hdiv
  exact hx (isAlgebraic_algebraMap (R := ↥K) (A := ℂ) ⟨x, hdiv⟩)

namespace EqFamily
variable {n : ℕ} (E : EqFamily n)

/-- A global resultant identity forces the shift to be algebraic
provided all but two exponent coordinates are in K. The exponents
include the actual integer powers and relative extension degrees. -/
theorem algebraic_shift_of_global_resultant_relation
    (K : IntermediateField ℚ ℂ) (hk : k ≤ K)
    (j l : Fin n) (hjl : j ≠ l) (v c : ℂ)
    (hv : IsAlgebraic ℚ v) (hc : c ∈ K)
    (hx : Transcendental K (E.t l))
    (hshift : E.t j = v * E.t l + c)
    (hother : ∀ i, i ≠ j → i ≠ l → E.t i ∈ K)
    (m : Fin n → ℤ) (hm : m l ≠ 0)
    (hR : ∀ i, (exponentRootPolynomial (E.P i) (E.Q i)).eval (E.t i) ≠ 0)
    (hprod : (∏ i, ((exponentRootPolynomial (E.P i) (E.Q i)).eval (E.t i)) ^ m i) ∈ K) :
    IsAlgebraic ℚ c := by
  let f : Fin n → ℂ := fun i =>
    ((exponentRootPolynomial (E.P i) (E.Q i)).eval (E.t i)) ^ m i
  have hf : ∀ i, f i ≠ 0 := fun i => zpow_ne_zero _ (hR i)
  have hcoeff : ∀ i, i ≠ j → i ≠ l → f i ∈ K := by
    intro i hij hil
    apply K.pow_mem
    apply polynomial_eval_mem K
    · intro a
      exact hk (E.exponentRootPolynomial_coeff_mem_k i a)
    · exact hother i hij hil
  have hmem := two_factors_mem_of_prod_mem K f j l hjl hf hcoeff hprod
  have hn : f j * f l ≠ 0 := mul_ne_zero (hf j) (hf l)
  have hp0 : (exponentRootPolynomial (E.P j) (E.Q j)).eval (v * E.t l + c) ≠ 0 := by
    rw [← hshift]
    exact hR j
  apply E.algebraic_shift_of_signed_evaluation K hk (E.t l) v c (f j * f l)
    hx hv hc hmem hn j l (m j) (m l) hm hp0 (hR l)
  dsimp only [f]
  rw [← hshift]

/-- Contradiction for a third independent coordinate appearing in the
shift. This is the norm-to-minimal-relation interface for F(ii). -/
theorem no_global_resultant_relation_of_nonalg_shift
    (K : IntermediateField ℚ ℂ) (hk : k ≤ K)
    (j l : Fin n) (hjl : j ≠ l) (v c : ℂ)
    (hv : IsAlgebraic ℚ v) (hc : c ∈ K)
    (hnc : ¬ IsAlgebraic ℚ c)
    (hx : Transcendental K (E.t l))
    (hshift : E.t j = v * E.t l + c)
    (hother : ∀ i, i ≠ j → i ≠ l → E.t i ∈ K)
    (m : Fin n → ℤ) (hm : m l ≠ 0)
    (hR : ∀ i, (exponentRootPolynomial (E.P i) (E.Q i)).eval (E.t i) ≠ 0) :
    (∏ i, ((exponentRootPolynomial (E.P i) (E.Q i)).eval (E.t i)) ^ m i) ∉ K := by
  intro hprod
  exact hnc (E.algebraic_shift_of_global_resultant_relation K hk j l hjl v c
    hv hc hx hshift hother m hm hR hprod)

end EqFamily
end LambertSchanuel

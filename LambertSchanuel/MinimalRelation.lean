import LambertSchanuel.PairwiseNormConsequences
import LambertSchanuel.ClassificationPrelim

/-! The one-coordinate obstruction for a minimal relation of length
at least three. In a field of the other coordinates, the shift is
transcendental over the algebraic numbers. The cleared norm equation
would force the shift to be algebraic. -/
namespace LambertSchanuel
open Polynomial

/-- Coefficients in a subfield are preserved by multiplication. -/
theorem polynomial_mul_coeff_mem (K : IntermediateField ℚ ℂ)
    (p q : Polynomial ℂ) (hp : ∀ i, p.coeff i ∈ K)
    (hq : ∀ i, q.coeff i ∈ K) (i : ℕ) :
    (p * q).coeff i ∈ K := by
  rw [Polynomial.coeff_mul]
  exact K.sum_mem (fun j _ => K.mul_mem (hp j.1) (hq j.2))

/-- The resultant root polynomial has algebraic coefficients, not only
algebraic roots. This allows its use over the field of other exponents. -/
theorem EqFamily.exponentRootPolynomial_coeff_mem_k {n : ℕ} (E : EqFamily n)
    (j : Fin n) (i : ℕ) :
    (exponentRootPolynomial (E.P j) (E.Q j)).coeff i ∈ k := by
  classical
  have hprod (s : Multiset ℂ) (hs : ∀ x ∈ s, x ∈ k) :
      ∀ i, ((s.map (fun x => X - C x)).prod : Polynomial ℂ).coeff i ∈ k := by
    induction s using Multiset.induction_on with
    | empty =>
      intro i
      simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
      split_ifs <;> first | exact k.one_mem | exact k.zero_mem
    | @cons a s ih =>
      intro i
      rw [Multiset.map_cons, Multiset.prod_cons]
      apply polynomial_mul_coeff_mem k
      · intro l
        rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
        apply k.sub_mem
        · split_ifs <;> first | exact k.one_mem | exact k.zero_mem
        · split_ifs <;> first | exact hs a (Multiset.mem_cons_self _ _) | exact k.zero_mem
      · exact ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
  unfold exponentRootPolynomial
  have he : ((E.P j).roots.map (fun x => X - C ((E.Q j).eval x))) =
      (((E.P j).roots.map (fun x => (E.Q j).eval x)).map (fun x => X - C x)) := by
    rw [Multiset.map_map] <;> rfl
  rw [he]
  apply hprod
  intro x hx
  obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hx
  exact mem_algebraicClosure_iff.mpr
    (E.image_of_root_algebraic j ρ (Polynomial.isRoot_of_mem_roots hρ))

/-- Evaluation at a transcendental coordinate is injective on
polynomials whose coefficients lie in its coefficient field. -/
theorem polynomial_eq_of_eval_eq_of_transcendental
    (K : IntermediateField ℚ ℂ) (x : ℂ) (hx : Transcendental K x)
    (p q : Polynomial ℂ) (hp : ∀ i, p.coeff i ∈ K)
    (hq : ∀ i, q.coeff i ∈ K) (h : p.eval x = q.eval x) : p = q := by
  obtain ⟨p', hp', _⟩ := lift_polynomial_of_mem K p hp
  obtain ⟨q', hq', _⟩ := lift_polynomial_of_mem K q hq
  have he : Polynomial.aeval x p' = Polynomial.aeval x q' := by
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hp', hq']
    exact h
  have hh := (transcendental_iff_injective.mp hx) he
  rw [← hp', ← hq', hh]

/-- A nonalgebraic affine shift cannot match the root sets of two
resultant polynomials in a cleared norm equation. -/
theorem EqFamily.no_two_factor_identity_of_nonalg_shift {n : ℕ} (E : EqFamily n)
    (j l : Fin n) (v c a : ℂ) (hv : IsAlgebraic ℚ v)
    (hc : ¬ IsAlgebraic ℚ c) (m d : ℕ) (hm : m ≠ 0) (hd : d ≠ 0) :
    ((exponentRootPolynomial (E.P j) (E.Q j)).comp (C v * X + C c)) ^ m ≠
      C a * (exponentRootPolynomial (E.P l) (E.Q l)) ^ d := by
  intro h
  have hpos : 0 < (E.P l).roots.card := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
    exact E.P_deg l
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∈ (E.P l).roots := by
    exact Multiset.card_pos_iff_exists_mem.mp hpos
  obtain ⟨ρ, hρ, hσ', hshift, halg⟩ :=
    E.algebraic_shift_of_two_factor_identity j l v c a hv m d hm hd h σ hσ
  exact hc halg

end LambertSchanuel

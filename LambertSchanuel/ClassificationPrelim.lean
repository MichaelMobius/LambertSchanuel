import LambertSchanuel.ProofSteps

/-! Algebraic preliminaries for Theorem F. These lemmas precede the norm
and resultant argument; they require neither Schanuel nor classification. -/
namespace LambertSchanuel
open scoped BigOperators

/-- A polynomial with coefficients in an intermediate field can be lifted
to that field, without changing its degree. -/
theorem lift_polynomial_of_mem {F : Type} [Field F] [Algebra F ℂ]
    (K : IntermediateField F ℂ) (p : Polynomial ℂ)
    (hp : ∀ i, p.coeff i ∈ K) :
    ∃ q : Polynomial K, q.map (algebraMap K ℂ) = p ∧ q.natDegree = p.natDegree := by
  apply Polynomial.exists_natDegree_eq_of_mem_lifts
  apply (Polynomial.lifts_iff_coeff_lifts p).mpr
  intro i
  exact ⟨⟨p.coeff i, hp i⟩, rfl⟩

/-- Evaluation preserves membership in an intermediate field. -/
theorem polynomial_eval_mem {F : Type} [Field F] [Algebra F ℂ]
    (K : IntermediateField F ℂ) (p : Polynomial ℂ)
    (hp : ∀ i, p.coeff i ∈ K) {x : ℂ} (hx : x ∈ K) :
    p.eval x ∈ K := by
  obtain ⟨q, hq, _⟩ := lift_polynomial_of_mem K p hp
  let y : K := ⟨x, hx⟩
  have he : p.eval x = (algebraMap K ℂ) (q.eval y) := by
    rw [← hq]
    exact Polynomial.eval_map_apply (algebraMap K ℂ) y
  rw [he]
  exact (q.eval y).property

/-- A nonconstant polynomial equation makes its root algebraic over
the field containing the coefficients and the polynomial value. -/
theorem algebraic_of_polynomial_value_mem {F : Type} [Field F] [Algebra F ℂ]
    (K : IntermediateField F ℂ) (p : Polynomial ℂ)
    (hp : ∀ i, p.coeff i ∈ K) (hdeg : 0 < p.natDegree)
    (x : ℂ) (hx : p.eval x ∈ K) : IsAlgebraic K x := by
  obtain ⟨q, hq, hd⟩ := lift_polynomial_of_mem K p hp
  let c : K := ⟨p.eval x, hx⟩
  have hqdeg : q.natDegree ≠ 0 := by omega
  have hne : (q - Polynomial.C c) ≠ 0 := by
    intro h
    have hh : q = Polynomial.C c := sub_eq_zero.mp h
    exact hqdeg (by rw [hh]; simp)
  refine ⟨q - Polynomial.C c, hne, ?_⟩
  rw [map_sub, Polynomial.aeval_C, sub_eq_zero]
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq]
  rfl

namespace EqFamily
variable {n : ℕ} (E : EqFamily n)

/-- The equation's coefficients belong to L. -/
theorem coefficients_mem_L (j : Fin n) (i : ℕ) :
    (E.P j).coeff i ∈ L ∧ (E.Q j).coeff i ∈ L :=
  ⟨algebraic_mem_L (E.P_alg j i), algebraic_mem_L (E.Q_alg j i)⟩

/-- Each solution is algebraic over L(t_j), because Q_j(z_j)=t_j. -/
theorem solution_algebraic_over_exponent (j : Fin n) :
    IsAlgebraic (IntermediateField.adjoin L {E.t j}) (E.z j) := by
  let K := IntermediateField.adjoin L {E.t j}
  apply algebraic_of_polynomial_value_mem K (E.Q j)
  · intro i
    exact K.algebraMap_mem ⟨(E.Q j).coeff i, (E.coefficients_mem_L j i).2⟩
  · exact E.Q_deg j
  · exact IntermediateField.subset_adjoin L _ (Set.mem_singleton _)

/-- Membership of the solution and its exponent in L is equivalent. -/
theorem solution_mem_L_iff_exponent_mem_L (j : Fin n) :
    E.z j ∈ L ↔ E.t j ∈ L := by
  constructor
  · intro h
    exact polynomial_eval_mem L (E.Q j) (fun i => (E.coefficients_mem_L j i).2) h
  · intro h
    exact L_isExpLogClosed.alg_closed _ (algebraic_of_polynomial_value_mem L
      (E.Q j) (fun i => (E.coefficients_mem_L j i).2) (E.Q_deg j) (E.z j) h)

/-- The exponential is algebraic over L(t_j) when the right-hand side is
in L. This supplies the equality-case hypothesis in Theorem B. -/
theorem exp_algebraic_over_exponent (j : Fin n) (ha : E.a j ∈ L) :
    IsAlgebraic (IntermediateField.adjoin L {E.t j}) (Complex.exp (E.t j)) := by
  let K := IntermediateField.adjoin L {E.t j}
  let A := algebraicClosure K ℂ
  have hz : E.z j ∈ A := mem_algebraicClosure_iff.mpr (E.solution_algebraic_over_exponent j)
  have hp : (E.P j).eval (E.z j) ∈ A := by
    apply polynomial_eval_mem A (E.P j) _ hz
    intro i
    exact A.algebraMap_mem ⟨(E.P j).coeff i,
      K.algebraMap_mem ⟨(E.P j).coeff i, (E.coefficients_mem_L j i).1⟩⟩
  have haA : E.a j ∈ A :=
    A.algebraMap_mem ⟨E.a j, K.algebraMap_mem ⟨E.a j, ha⟩⟩
  apply mem_algebraicClosure_iff.mp
  have he : Complex.exp (E.t j) = E.a j / (E.P j).eval (E.z j) := by
    apply (eq_div_iff (E.eval_P_ne j)).mpr
    rw [mul_comm]
    exact E.eqn j
  rw [he]
  exact A.div_mem haA hp

/-- Before taking field norms, an integer relation between exponents
gives the multiplicative identity of the paper. Negative powers are
allowed; all factors in the original equations are nonzero. -/
theorem exponent_product_identity (m : Fin n → ℤ) :
    (∏ j, (E.P j).eval (E.z j) ^ m j) *
      Complex.exp (∑ j, (m j : ℂ) * E.t j) = ∏ j, E.a j ^ m j := by
  rw [Complex.exp_sum]
  simp_rw [Complex.exp_int_mul]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [← mul_zpow]
  exact congrArg (fun x : ℂ => x ^ m j) (E.eqn j)

theorem exponent_product_of_relation (m : Fin n → ℤ) (u : ℂ)
    (hu : (∑ j, (m j : ℂ) * E.t j) = u) :
    (∏ j, (E.P j).eval (E.z j) ^ m j) =
      (∏ j, E.a j ^ m j) * Complex.exp (-u) := by
  have h := E.exponent_product_identity m
  rw [hu] at h
  rw [Complex.exp_neg, ← div_eq_mul_inv]
  exact (eq_div_iff (Complex.exp_ne_zero u)).mpr h

end EqFamily
end LambertSchanuel

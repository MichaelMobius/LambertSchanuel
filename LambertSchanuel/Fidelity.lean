import LambertSchanuel.MainTheorems

/-! # Fidelity lemmas: closing encoding gaps between `Targets.lean` and the article

Each lemma here restates a target in the article's own terms, or discharges a hypothesis
that the Lean statement carried but the article does not. -/
namespace LambertSchanuel

open EqFamily Polynomial

/-- The Lean relation `approx` (normalized form `s_j - s_l ∈ k`) is literally the article's
relation `t_j - (δ_j/δ_l) t_l ∈ k` of §1.2. -/
theorem EqFamily.approx_iff_paper {n : ℕ} (E : EqFamily n) (j l : Fin n) :
    E.approx j l ↔ E.t j - ((E.δ j / E.δ l : ℚ) : ℂ) * E.t l ∈ k := by
  have hj : (E.δ j : ℂ) ≠ 0 := by exact_mod_cast E.delta_ne j
  have hl : (E.δ l : ℂ) ≠ 0 := by exact_mod_cast E.delta_ne l
  have key : E.t j - ((E.δ j / E.δ l : ℚ) : ℂ) * E.t l = (E.δ j : ℂ) * (E.s j - E.s l) := by
    rw [t_eq_delta_mul_s E j, t_eq_delta_mul_s E l]
    push_cast
    field_simp
  rw [key]
  change E.s j - E.s l ∈ k ↔ _
  constructor
  · intro h
    exact k.mul_mem (SubfieldClass.ratCast_mem k (E.δ j)) h
  · intro h
    have h2 := k.mul_mem (SubfieldClass.ratCast_mem k (E.δ j)⁻¹) h
    have h3 : (((E.δ j)⁻¹ : ℚ) : ℂ) * ((E.δ j : ℂ) * (E.s j - E.s l)) = E.s j - E.s l := by
      push_cast
      field_simp
    rwa [h3] at h2

/-- **Theorem A(c)** with the article's count `#{s_j}` of distinct normalized exponents. -/
theorem trdeg_eq_card_s_of_schanuel (hSC : SchanuelConjecture) {n : ℕ} (E : EqFamily n)
    (ha : ∀ j, IsAlgebraic ℚ (E.a j)) (ht : ∀ j, E.t j ≠ 0) :
    Algebra.trdeg L (IntermediateField.adjoin L (Set.range E.z)) =
      ((Finset.univ.image E.s).card : Cardinal) := by
  obtain ⟨_, hb, hc⟩ := algebraicDataGoal_of_schanuel hSC n E ha ht
  obtain ⟨R⟩ := exists_representatives E E.s hb
  exact hc _ R

/-- **Theorem A(c)**, first clause: under algebraic data, Theorems F and C apply. -/
theorem theoremA_F_and_C_apply (hSC : SchanuelConjecture) {n : ℕ} (E : EqFamily n)
    (ha : ∀ j, IsAlgebraic ℚ (E.a j)) (ht : ∀ j, E.t j ≠ 0) :
    E.PairwiseGoal ∧ Equivalence E.approx ∧ E.RankGoal ∧ E.AllLinearGoal ∧
      relationIdeal L E.z = Ideal.map (MvPolynomial.map kToL) (relationIdeal k E.z) := by
  have hA := algebraicDataGoal_of_schanuel hSC n E ha ht
  have haL : ∀ j, E.a j ∈ L := fun j => algebraic_mem_L (ha j)
  have htL : ∀ j, E.t j ∉ L := fun j => (hA.1 j).1
  obtain ⟨h1, h2, h3, h4⟩ := classificationGoal_of_schanuel hSC n E haL htL
  exact ⟨h1, h2, h3, h4, algebraicRelationsGoal_of_schanuel hSC n E haL htL⟩

/-- **Corollary 4.1**, with Schanuel's conjecture as the only hypothesis. -/
theorem corollary41_of_schanuel (hSC : SchanuelConjecture) {p q n : ℕ}
    (α : Fin p → ℂ) (lam : Fin q → ℂ) (E : EqFamily n) (hα : ∀ i, IsAlgebraic ℚ (α i))
    (hαli : LinearIndependent ℚ α) (hlam : ∀ l, IsAlgebraic ℚ (Complex.exp (lam l)))
    (hlamli : LinearIndependent ℚ lam) (ha : ∀ j, IsAlgebraic ℚ (E.a j))
    (ht : ∀ j, E.t j ≠ 0) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        (Set.range (Complex.exp ∘ α) ∪ Set.range lam ∪ Set.range E.z)) =
      ((p + q + (Finset.univ.image E.s).card : ℕ) : Cardinal) :=
  corollary41 hSC (classificationGoal_of_schanuel hSC) α lam E hα hαli hlam hlamli ha ht

/-- **Corollary 4.1**, the special case `trdeg k(e, iπ, z) = 2 + #{s_j}`
    (equivalently `k(e, π, z)`, since `i ∈ k`). -/
theorem corollary41_e_pi (hSC : SchanuelConjecture) {n : ℕ} (E : EqFamily n)
    (ha : ∀ j, IsAlgebraic ℚ (E.a j)) (ht : ∀ j, E.t j ≠ 0) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        (Set.range (Complex.exp ∘ ![(1 : ℂ)]) ∪ Set.range ![(Real.pi : ℂ) * Complex.I] ∪
          Set.range E.z)) =
      ((1 + 1 + (Finset.univ.image E.s).card : ℕ) : Cardinal) := by
  refine corollary41_of_schanuel hSC _ _ E ?_ ?_ ?_ ?_ ha ht
  · intro i
    fin_cases i
    exact isAlgebraic_one
  · exact linearIndependent_unique_iff.mpr (by simp)
  · intro l
    fin_cases l
    have : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_fin_one]
    rw [this]
    exact isAlgebraic_one.neg
  · refine linearIndependent_unique_iff.mpr ?_
    simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- **Corollary 4.7** (Marker's curves), from Schanuel's conjecture alone. -/
theorem marker_independence_of_schanuel (hSC : SchanuelConjecture) {n : ℕ} (P : ℂ[X])
    (hP : 0 < P.natDegree) (hPalg : ∀ i, IsAlgebraic ℚ (P.coeff i)) {a : ℂ}
    (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0) (z : Fin n → ℂ) (hinj : Function.Injective z)
    (hz0 : ∀ j, z j ≠ 0) (hz : ∀ j, P.eval (z j) * Complex.exp (z j) = a) :
    AlgebraicIndependent L z :=
  marker_independence hSC (classificationGoal_of_schanuel hSC) P hP hPalg ha ha0 z hinj hz0 hz

/-- **Corollary 4.6**, first part, from Schanuel's conjecture alone. -/
theorem trdeg_eq_card_generator_values_of_schanuel (hSC : SchanuelConjecture)
    (P Q : Polynomial k) (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree) {g : Polynomial k}
    (hg : fieldPQ P Q = IntermediateField.adjoin k {algebraMap (Polynomial k) (RatFunc k) g})
    (a : k) (ha0 : a ≠ 0) {n : ℕ} (z : Fin n → ℂ) (htr : ∀ j, ¬ IsAlgebraic ℚ (z j))
    (hz : ∀ j, (P.map (algebraMap k ℂ)).eval (z j) *
      Complex.exp ((Q.map (algebraMap k ℂ)).eval (z j)) = a) :
    Algebra.trdeg L (IntermediateField.adjoin L (Set.range z)) =
      ((Finset.univ.image fun j => (g.map (algebraMap k ℂ)).eval (z j)).card : Cardinal) :=
  trdeg_eq_card_generator_values hSC (classificationGoal_of_schanuel hSC) P Q hP hQ hg a ha0 z
    htr hz

/-- **Corollary 4.6**, second part, from Schanuel's conjecture alone. -/
theorem independence_coprime_of_schanuel (hSC : SchanuelConjecture) (P Q : Polynomial k)
    (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree) (hcop : Nat.Coprime P.natDegree Q.natDegree)
    (a : k) (ha0 : a ≠ 0) {n : ℕ} (z : Fin n → ℂ) (hinj : Function.Injective z)
    (htr : ∀ j, ¬ IsAlgebraic ℚ (z j))
    (hz : ∀ j, (P.map (algebraMap k ℂ)).eval (z j) *
      Complex.exp ((Q.map (algebraMap k ℂ)).eval (z j)) = a) :
    AlgebraicIndependent L z :=
  independence_coprime hSC (classificationGoal_of_schanuel hSC) P Q hP hQ hcop a ha0 z hinj
    htr hz

end LambertSchanuel

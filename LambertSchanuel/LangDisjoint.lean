import LambertSchanuel.LangTheorem

/-! # Lang's theorem in linear-disjointness form

Same setting as `lang_relations`: `k ≤ L ⊆ ℂ`, `u` algebraically independent over `L`, `z`
algebraic over `k(u)`. If `ℓ_i ∈ L` are linearly independent over `k` and
`Σ_i ℓ_i G_i(z) = 0` with `G_i ∈ k[X]`, then every `G_i(z) = 0`. -/
namespace LambertSchanuel

open MvPolynomial

theorem lang_linear_disjoint (L : IntermediateField ℚ ℂ) (hkL : k ≤ L) {n d : ℕ} (z : Fin n → ℂ)
    (u : Fin d → ℂ) (hu : AlgebraicIndependent L u)
    (hzu : ∀ j, IsAlgebraic (IntermediateField.adjoin k (Set.range u)) (z j))
    {ι : Type*} [Fintype ι] (ℓ : ι → ℂ) (hℓL : ∀ i, ℓ i ∈ L) (hℓ : LinearIndependent k ℓ)
    (G : ι → MvPolynomial (Fin n) k) (hsum : ∑ i, ℓ i * aeval z (G i) = 0) :
    ∀ i, aeval z (G i) = 0 := by
  classical
  let F0 := (IntermediateField.adjoin k (Set.range u)).restrictScalars ℚ
  let M := (IntermediateField.adjoin L (Set.range u)).restrictScalars ℚ
  have hFM : F0 ≤ M := by
    show (IntermediateField.adjoin k (Set.range u)).restrictScalars ℚ ≤
      (IntermediateField.adjoin L (Set.range u)).restrictScalars ℚ
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_adjoin]
    exact IntermediateField.adjoin.mono _ _ _ (Set.union_subset_union_left _ hkL)
  have hstar : ∀ x ∈ M, IsAlgebraic F0 x → x ∈ F0 := fun x hx halg =>
    mem_adjoin_k_of_algebraic L hkL hu hx halg
  have hkF0 : ∀ c : k, (c : ℂ) ∈ F0 := fun c =>
    (IntermediateField.adjoin k (Set.range u)).algebraMap_mem c
  let E := IntermediateField.adjoin F0 (Set.range z)
  have hint : ∀ x ∈ Set.range z, IsIntegral F0 x := by
    rintro _ ⟨j, rfl⟩
    exact (hzu j).isIntegral
  haveI : FiniteDimensional F0 E := IntermediateField.finiteDimensional_adjoin hint
  let pb := Field.powerBasisOfFiniteOfSeparable F0 E
  set θ : ℂ := (pb.gen : ℂ)
  have hθint : IsIntegral F0 θ := (Algebra.IsIntegral.isIntegral pb.gen).map E.val
  have hdeg : (minpoly F0 θ).natDegree = pb.dim := by
    rw [show θ = algebraMap E ℂ pb.gen from rfl,
      minpoly.algebraMap_eq (algebraMap E ℂ).injective, pb.natDegree_minpoly]
  have hrepr : ∀ y : E, (y : ℂ) = ∑ i : Fin pb.dim, ((pb.basis.repr y i : F0) : ℂ) * θ ^ (i : ℕ) := by
    intro y
    conv_lhs => rw [← pb.basis.sum_repr y]
    simp only [pb.basis_eq_pow, IntermediateField.coe_sum, Algebra.smul_def]
    rfl
  have hκE : ∀ i, aeval z (G i) ∈ E := fun i => mem_adjoin_of_aeval hkF0 z (G i)
  let a : ι → Fin pb.dim → F0 := fun i j => pb.basis.repr ⟨aeval z (G i), hκE i⟩ j
  have hκ : ∀ i, aeval z (G i) = ∑ j, ((a i j : F0) : ℂ) * θ ^ (j : ℕ) := fun i =>
    hrepr ⟨aeval z (G i), hκE i⟩
  have hrel : ∑ j : Fin pb.dim, (∑ i, ((a i j : F0) : ℂ) * ℓ i) * θ ^ (j : ℕ) = 0 := by
    rw [← hsum]
    simp only [hκ, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hcM : ∀ j, (∑ i, ((a i j : F0) : ℂ) * ℓ i) ∈ M := by
    intro j
    refine M.sum_mem fun i _ => M.mul_mem (hFM (a i j).2) ?_
    exact (IntermediateField.adjoin L (Set.range u)).algebraMap_mem ⟨ℓ i, hℓL i⟩
  have hc0 : ∀ j : Fin pb.dim, (∑ i, ((a i j : F0) : ℂ) * ℓ i) = 0 := by
    intro j
    have := powers_linIndep F0 M hFM hstar hθint
      (fun j' => ∑ i, ((a i (Fin.cast hdeg j') : F0) : ℂ) * ℓ i)
      (fun j' => hcM _) (by
        rw [← hrel]
        exact Fintype.sum_equiv (finCongr hdeg) _ _ (fun j' => rfl))
      (Fin.cast hdeg.symm j)
    simpa using this
  have ha0 : ∀ i j, a i j = 0 := by
    intro i j
    have := linIndep_over_adjoin_k L hkL hu ℓ hℓL hℓ (fun i => ((a i j : F0) : ℂ))
      (fun i => (a i j).2) (hc0 j) i
    exact Subtype.ext this
  intro i
  rw [hκ i]
  simp [ha0 i]

end LambertSchanuel

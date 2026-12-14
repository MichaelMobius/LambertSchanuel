import LambertSchanuel.LangTheorem
import LambertSchanuel.ProofSteps

/-! # Theorem C (all algebraic relations), from Schanuel and Theorem F

`AlgebraicRelationsGoal`: under the hypotheses of Theorem F,
`I_L(z) = I_k(z) · L[X]`.

The representatives `u = (z_rep)` are algebraically independent over `L` (F(ii)), and every
`z_j` is algebraic over `k(u)`: within a class, `t_j - (δ_j/δ_rep) t_rep ∈ k`, and `z_j` is a
root of `Q_j(X) - t_j`. Lang's theorem (`lang_relations`) then gives the hard inclusion; the
easy one is `relationIdeal_map_le`. -/
namespace LambertSchanuel

/-- An equivalence relation on `Fin n` has an exhaustive system of representatives. -/
theorem exists_representatives_of_equivalence {n : ℕ} (E : EqFamily n) :
    ∃ r, Nonempty (E.Representatives r) := by
  classical
  let s : Setoid (Fin n) := ⟨E.approx, E.approx_equivalence⟩
  let φ : Fin n → Quotient s := fun j => Quotient.mk s j
  have h : ∀ i j, E.approx i j ↔ φ i = φ j := fun i j => (Quotient.eq (r := s)).symm
  set S := Finset.univ.image φ
  let e : S ≃ Fin S.card := S.equivFin
  have hmem : ∀ j, φ j ∈ S := fun j => Finset.mem_image_of_mem φ (Finset.mem_univ j)
  have hrep : ∀ c : Fin S.card, ∃ j, φ j = (e.symm c : Quotient s) := by
    intro c
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (e.symm c).2
    exact ⟨j, hj⟩
  choose rep hrep using hrep
  let cls : Fin n → Fin S.card := fun j => e ⟨φ j, hmem j⟩
  have hφcls : ∀ j, φ (rep (cls j)) = φ j := by
    intro j
    rw [hrep]
    simp [cls]
  refine ⟨S.card, ⟨{ cls := cls, rep := rep, section_cls := ?_, covers := ?_, distinct := ?_ }⟩⟩
  · intro c
    show e ⟨φ (rep c), hmem _⟩ = c
    have : (⟨φ (rep c), hmem _⟩ : S) = e.symm c := Subtype.ext (hrep c)
    rw [this, Equiv.apply_symm_apply]
  · intro j
    exact (h _ _).mpr (hφcls j).symm
  · intro c d hcd happ
    apply hcd
    have h1 := (h _ _).mp happ
    rw [hrep, hrep] at h1
    exact e.symm.injective (Subtype.ext h1)

/-- **Theorem C** from Schanuel's consequences packaged in Theorem F. -/
theorem algebraicRelations_of_classification
    (hclass : ∀ (n : ℕ) (E : EqFamily n), E.ClassificationGoal) : AlgebraicRelationsGoal := by
  intro n E haL htL
  have hF := hclass n E haL htL
  obtain ⟨r, ⟨R⟩⟩ := exists_representatives_of_equivalence E
  have hu : AlgebraicIndependent L (E.z ∘ R.rep) := (hF.2.2.1 r R).2.2.1
  set u := E.z ∘ R.rep
  let G := (IntermediateField.adjoin k (Set.range u)).restrictScalars ℚ
  have hrepG : ∀ c, E.z (R.rep c) ∈ G := fun c =>
    IntermediateField.subset_adjoin k _ ⟨c, rfl⟩
  have hkG : ∀ x, IsAlgebraic ℚ x → x ∈ relClosure G := fun x hx =>
    mem_relClosure_of_algebraic hx
  have htrep : ∀ c, E.t (R.rep c) ∈ relClosure G := fun c =>
    eval_mem_of_coeff_mem (fun i => hkG _ (E.Q_alg _ i)) (mem_relClosure_of_mem (hrepG c))
  have hzu : ∀ j, IsAlgebraic (IntermediateField.adjoin k (Set.range u)) (E.z j) := by
    intro j
    have happ : E.s j - E.s (R.rep (R.cls j)) ∈ k := R.covers j
    have htj : E.t j = (E.δ j : ℂ) * (E.t (R.rep (R.cls j)) / (E.δ (R.rep (R.cls j)) : ℂ)) +
        (E.δ j : ℂ) * (E.s j - E.s (R.rep (R.cls j))) := by
      have hδ : (E.δ (R.rep (R.cls j)) : ℂ) ≠ 0 := by exact_mod_cast E.delta_ne _
      rw [t_eq_delta_mul_s E j]
      simp only [EqFamily.s]
      field_simp
      ring
    have htjG : E.t j ∈ relClosure G := by
      rw [htj]
      refine (relClosure G).add_mem ((relClosure G).mul_mem ((relClosure G).algebraMap_mem _)
        ((relClosure G).div_mem (htrep _) ((relClosure G).algebraMap_mem _)))
        ((relClosure G).mul_mem ((relClosure G).algebraMap_mem _)
          (hkG _ (mem_algebraicClosure_iff.mp happ)))
    have hz : E.z j ∈ relClosure G := by
      refine mem_relClosure_of_root (sub_C_ne_zero (E.Q_deg j) (E.t j))
        (coeff_sub_C_mem (fun i => hkG _ (E.Q_alg j i)) htjG) ?_
      simp [EqFamily.t]
    exact mem_relClosure_iff.mp hz
  apply le_antisymm
  · intro P hP
    exact lang_relations L k_le_L E.z u hu hzu P hP
  · exact relationIdeal_map_le E.z

end LambertSchanuel

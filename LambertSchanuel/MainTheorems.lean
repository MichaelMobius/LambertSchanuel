import LambertSchanuel.FIndependence
import LambertSchanuel.TheoremC
import LambertSchanuel.JointIndependence
import LambertSchanuel.Corollary41
import LambertSchanuel.TowerExistence
import LambertSchanuel.RelativeDescent

/-! # The main theorems, from Schanuel's conjecture alone

Every result of the article whose proof uses Schanuel's conjecture is stated here with the
repository's `SchanuelConjecture` as its only hypothesis. -/
namespace LambertSchanuel

/-- **Theorem F** (classification). -/
theorem classificationGoal_of_schanuel (hSC : SchanuelConjecture) :
    ∀ (n : ℕ) (E : EqFamily n), E.ClassificationGoal := by
  intro n E ha ht
  have hB := strongFieldGoal_of_schanuel hSC
  have hi : ∀ (r : ℕ) (R : E.Representatives r),
      LinearIndependent ℚ (Lsub.mkQ ∘ E.t ∘ R.rep) :=
    fun r R => E.representatives_independent hB ha ht R
  exact ⟨E.pairwiseGoal ha ht, E.approx_equivalence,
    E.rankGoal_of_representatives_independent hB ha hi,
    E.allLinear_of_representatives_independent hi⟩

/-- **Theorem C** (all algebraic relations). -/
theorem algebraicRelationsGoal_of_schanuel (hSC : SchanuelConjecture) : AlgebraicRelationsGoal :=
  algebraicRelations_of_classification (classificationGoal_of_schanuel hSC)

/-- **Theorem A** (algebraic data). -/
theorem algebraicDataGoal_of_schanuel (hSC : SchanuelConjecture) : AlgebraicDataGoal :=
  algebraicDataGoal_of_schanuel_of_classification hSC (classificationGoal_of_schanuel hSC)

/-- **Corollary 4.2** (Lambert values). -/
theorem lambertIndependenceGoal_of_schanuel (hSC : SchanuelConjecture) :
    LambertIndependenceGoal :=
  lambert_from_classification (classificationGoal_of_schanuel hSC)

/-- **Theorem H(iii)** (joint independence). -/
theorem jointIndependenceGoal_of_schanuel (hSC : SchanuelConjecture) : JointIndependenceGoal :=
  jointIndependence_of_classification hSC (classificationGoal_of_schanuel hSC)

end LambertSchanuel

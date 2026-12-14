import LambertSchanuel.RelativeDescent

/-! # Proposition 2.2 in the repository's form (`TowerRankGoal`), from Schanuel

For a reduced exhaustive tower `u`:
* `trdeg_ℚ K_n = n` (upper bound: Steinitz over the `n` new elements; lower bound: Schanuel
  applied to the linearly independent `u_0, …, u_{n-1}`);
* `x, e^x ∈ K_n ⇒ x ∈ span_ℚ(u_0, …, u_{n-1})` (already `mem_towerSpan_of_exp_mem`);
* `L = ⋃_n span_ℚ(u_0, …, u_{n-1})`. -/
namespace LambertSchanuel

theorem trdeg_towerField_le {u : ℕ → ℂ} {n : ℕ} (hu : IsReducedUpTo u n) :
    Algebra.trdeg ℚ (towerField u n) ≤ (n : Cardinal) := by
  by_contra h
  have h' : ((n + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (towerField u n) := by
    rw [Nat.cast_succ, ← Cardinal.succ_natCast]
    exact Order.succ_le_of_lt (not_le.mp h)
  obtain ⟨y, hy, hyE⟩ := exists_algIndep_of_le_trdeg _ h'
  have hb := card_le_encard_of_algebraic y hy (Set.range fun i : Fin n => newElt u i.val)
    (fun i => algebraic_newField hu n le_rfl (y i) (hyE i))
  have hc : (Set.range fun i : Fin n => newElt u i.val).encard ≤ n := by
    rw [← Set.image_univ]
    refine (Set.encard_image_le _ _).trans ?_
    simp [Set.encard_univ]
  have := hb.trans hc
  norm_cast at this
  omega

theorem le_trdeg_of_algIndep {m : ℕ} {E : IntermediateField ℚ ℂ} (y : Fin m → ℂ)
    (hy : AlgebraicIndependent ℚ y) (hyE : ∀ i, y i ∈ E) :
    (m : Cardinal) ≤ Algebra.trdeg ℚ E := by
  let y' : Fin m → E := fun i => ⟨y i, hyE i⟩
  have hy' : AlgebraicIndependent ℚ y' := AlgebraicIndependent.of_comp E.val hy
  simpa using hy'.cardinalMk_le_trdeg

theorem le_trdeg_towerField (hSC : SchanuelConjecture) {u : ℕ → ℂ} {n : ℕ}
    (hu : IsReducedUpTo u n) : (n : Cardinal) ≤ Algebra.trdeg ℚ (towerField u n) := by
  have h := hSC n (fun i : Fin n => u i.val) (linearIndependent_of_reduced hu)
  have hG : (n : Cardinal) ≤ Algebra.trdeg ℚ (towerGenerated u n) := h
  obtain ⟨y, hy, hyE⟩ := exists_algIndep_of_le_trdeg _ hG
  refine le_trdeg_of_algIndep y hy fun i => ?_
  rw [mem_towerField_iff]
  exact isAlgebraic_algebraMap (⟨y i, hyE i⟩ : towerGenerated u n)

theorem trdeg_towerField (hSC : SchanuelConjecture) {u : ℕ → ℂ} {n : ℕ}
    (hu : IsReducedUpTo u n) : Algebra.trdeg ℚ (towerField u n) = (n : Cardinal) :=
  le_antisymm (trdeg_towerField_le hu) (le_trdeg_towerField hSC hu)

/-- `TowerRankGoal` (Proposition 2.2, all three assertions) from Schanuel. -/
theorem towerRankGoal_of_schanuel (hSC : SchanuelConjecture) : TowerRankGoal := by
  intro u hu hex
  have hred : ∀ m, IsReducedUpTo u m := fun m i _ => hu i
  refine ⟨fun n => trdeg_towerField hSC (hred n),
    fun n x hx hex' => mem_towerSpan_of_exp_mem hSC (hred n) hx hex', fun x => ⟨?_, ?_⟩⟩
  · intro hxL
    obtain ⟨n₁, h₁⟩ := (hex x).mp hxL
    obtain ⟨n₂, h₂⟩ := (hex (Complex.exp x)).mp (L_isExpLogClosed.exp_mem x hxL)
    refine ⟨max n₁ n₂, mem_towerSpan_of_exp_mem hSC (hred _) ?_ ?_⟩
    · exact towerField_mono u (le_max_left _ _) h₁
    · exact towerField_mono u (le_max_right _ _) h₂
  · rintro ⟨n, hn⟩
    exact (hex x).mpr ⟨n, towerSpan_le_towerField u n hn⟩

end LambertSchanuel

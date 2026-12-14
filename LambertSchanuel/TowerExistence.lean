import LambertSchanuel.TowerRank

/-! # Lemma 2.1 in the repository's form (`TowerExtensionGoal`, `TowerExistenceGoal`)

Unconditional. Every finite reduced tower extends to an infinite reduced tower whose fields
exhaust `L`.

1. `L` is countable: it lies in the countable field `C = ⋃ stage j`, where each stage adds
   the relative algebraic closure, the exponentials and the logarithms of the previous one.
2. A finite span `span_ℚ(u_0, …, u_{m-1})` misses some algebraic number: the powers
   `1, μ, …, μ^{p-2}` of a primitive `p`-th root of unity (`p > m + 1` prime) are linearly
   independent over `ℚ`. So a reduced tower can always grow by one step.
3. Dovetailing along an enumeration of `L`, using `reachable_of_mem_L` (finite Lemma 2.1),
   with one forced new step each time so the length tends to infinity. -/
namespace LambertSchanuel

open Complex

/-! ### 1. `L` is countable -/

/-- One closure stage: relative algebraic closure, exponentials and logarithms. -/
noncomputable def stageStep (S : Set ℂ) : Set ℂ :=
  (algebraicClosure (IntermediateField.adjoin ℚ S) ℂ : Set ℂ) ∪
    Complex.exp '' (IntermediateField.adjoin ℚ S : Set ℂ) ∪
    Complex.exp ⁻¹' (IntermediateField.adjoin ℚ S : Set ℂ)

noncomputable def stage : ℕ → Set ℂ
  | 0 => ∅
  | j + 1 => stageStep (stage j)

theorem mem_stageStep_of_mem_adjoin {S : Set ℂ} {x : ℂ}
    (hx : x ∈ IntermediateField.adjoin ℚ S) : x ∈ stageStep S := by
  left; left
  show x ∈ algebraicClosure (IntermediateField.adjoin ℚ S) ℂ
  exact mem_algebraicClosure_iff.mpr
    (isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin ℚ S))

theorem subset_stageStep (S : Set ℂ) : S ⊆ stageStep S := fun _ hx =>
  mem_stageStep_of_mem_adjoin (IntermediateField.subset_adjoin ℚ S hx)

theorem stage_mono : Monotone stage :=
  monotone_nat_of_le_succ fun j => subset_stageStep (stage j)

theorem countable_exp_preimage {T : Set ℂ} (hT : T.Countable) :
    (Complex.exp ⁻¹' T).Countable := by
  have hsub : Complex.exp ⁻¹' T ⊆
      ⋃ c ∈ T, Set.range (fun n : ℤ => Complex.log c + n * (2 * Real.pi * I)) := by
    intro y hy
    simp only [Set.mem_iUnion]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (Complex.exp_log (Complex.exp_ne_zero y)).symm
    exact ⟨Complex.exp y, hy, n, hn.symm⟩
  exact (hT.biUnion fun c _ => Set.countable_range _).mono hsub

theorem countable_adjoin {S : Set ℂ} (hS : S.Countable) :
    (IntermediateField.adjoin ℚ S : Set ℂ).Countable := by
  have h := IntermediateField.cardinalMk_adjoin_le (F := ℚ) S
  have hS' : Cardinal.mk S ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hS.to_subtype
  have hle : Cardinal.mk (IntermediateField.adjoin ℚ S) ≤ Cardinal.aleph0 := by
    refine h.trans ?_
    simp only [Cardinal.mkRat, max_le_iff, le_refl, true_and, and_true]
    exact hS'
  exact Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp hle)

theorem countable_algebraicClosure {F : IntermediateField ℚ ℂ} (hF : (F : Set ℂ).Countable) :
    (algebraicClosure F ℂ : Set ℂ).Countable := by
  have hF' : Countable F := hF.to_subtype
  have h := Algebraic.cardinalMk_le_max F ℂ
  have hle : Cardinal.mk {x : ℂ // IsAlgebraic F x} ≤ Cardinal.aleph0 :=
    h.trans (max_le (Cardinal.mk_le_aleph0_iff.mpr hF') le_rfl)
  have hc : ({x : ℂ | IsAlgebraic F x} : Set ℂ).Countable :=
    Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp hle)
  refine hc.mono ?_
  intro x hx
  exact mem_algebraicClosure_iff.mp hx

theorem countable_stageStep {S : Set ℂ} (hS : S.Countable) : (stageStep S).Countable := by
  have hF := countable_adjoin hS
  exact ((countable_algebraicClosure hF).union (hF.image _)).union (countable_exp_preimage hF)

theorem countable_stage (j : ℕ) : (stage j).Countable := by
  induction j with
  | zero => exact Set.countable_empty
  | succ j ih => exact countable_stageStep ih

theorem exists_stage_two {x y : ℂ} (hx : ∃ j, x ∈ stage j) (hy : ∃ j, y ∈ stage j) :
    ∃ j, x ∈ stage j ∧ y ∈ stage j := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  exact ⟨max i j, stage_mono (le_max_left i j) hi, stage_mono (le_max_right i j) hj⟩

theorem adjoin_stage {j : ℕ} {x : ℂ} (hx : x ∈ stage j) :
    x ∈ IntermediateField.adjoin ℚ (stage j) :=
  IntermediateField.subset_adjoin ℚ _ hx

/-- The countable exp-log closed field. -/
noncomputable def stageField : IntermediateField ℚ ℂ where
  carrier := {x | ∃ j, x ∈ stage j}
  zero_mem' := ⟨1, mem_stageStep_of_mem_adjoin (IntermediateField.zero_mem _)⟩
  one_mem' := ⟨1, mem_stageStep_of_mem_adjoin (IntermediateField.one_mem _)⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨j, hxj, hyj⟩ := exists_stage_two hx hy
    exact ⟨j + 1, mem_stageStep_of_mem_adjoin
      (IntermediateField.add_mem _ (adjoin_stage hxj) (adjoin_stage hyj))⟩
  mul_mem' := by
    intro x y hx hy
    obtain ⟨j, hxj, hyj⟩ := exists_stage_two hx hy
    exact ⟨j + 1, mem_stageStep_of_mem_adjoin
      (IntermediateField.mul_mem _ (adjoin_stage hxj) (adjoin_stage hyj))⟩
  algebraMap_mem' := fun q =>
    ⟨1, mem_stageStep_of_mem_adjoin (IntermediateField.algebraMap_mem _ q)⟩
  inv_mem' := by
    intro x hx
    obtain ⟨j, hxj⟩ := hx
    exact ⟨j + 1, mem_stageStep_of_mem_adjoin (IntermediateField.inv_mem _ (adjoin_stage hxj))⟩

theorem mem_stageField {x : ℂ} : x ∈ stageField ↔ ∃ j, x ∈ stage j := Iff.rfl

theorem exists_stage_finset (s : Finset ℂ) (hs : ∀ x ∈ s, x ∈ stageField) :
    ∃ j, ∀ x ∈ s, x ∈ stage j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨j, hj⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨i, hi⟩ := hs a (Finset.mem_insert_self a s)
    refine ⟨max i j, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact stage_mono (le_max_left i j) hi
    · exact stage_mono (le_max_right i j) (hj x hx)

theorem stageField_isExpLogClosed : IsExpLogClosed stageField := by
  constructor
  · intro x hx
    obtain ⟨p, hp0, hpx⟩ := hx
    let s : Finset ℂ := p.coeffs.image (fun c : stageField => (c : ℂ))
    obtain ⟨j, hj⟩ := exists_stage_finset s (by
      intro y hy
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hy
      exact c.2)
    let F := IntermediateField.adjoin ℚ (stage j)
    refine ⟨j + 1, ?_⟩
    left; left
    show x ∈ algebraicClosure F ℂ
    rw [mem_algebraicClosure_iff]
    let p' : Polynomial ℂ := p.map (algebraMap stageField ℂ)
    have hlift : p' ∈ Polynomial.lifts (algebraMap F ℂ) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      have hk : p'.coeff k ∈ F := by
        rw [Polynomial.coeff_map]
        by_cases hc : p.coeff k = 0
        · rw [hc, map_zero]
          exact F.zero_mem
        · exact adjoin_stage
            (hj _ (Finset.mem_image.mpr ⟨_, Polynomial.coeff_mem_coeffs hc, rfl⟩))
      exact ⟨⟨p'.coeff k, hk⟩, rfl⟩
    obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p').mp hlift
    refine ⟨q, ?_, ?_⟩
    · rintro rfl
      apply hp0
      have : p' = 0 := by rw [← hq, Polynomial.map_zero]
      exact (Polynomial.map_eq_zero_iff (algebraMap stageField ℂ).injective).mp this
    · rw [← Polynomial.aeval_map_algebraMap ℂ x q, hq, Polynomial.aeval_map_algebraMap]
      exact hpx
  · intro x hx
    obtain ⟨j, hj⟩ := hx
    exact ⟨j + 1, Or.inl (Or.inr ⟨x, adjoin_stage hj, rfl⟩)⟩
  · intro y hy
    obtain ⟨j, hj⟩ := hy
    exact ⟨j + 1, Or.inr (adjoin_stage hj)⟩

theorem countable_L : (L : Set ℂ).Countable := by
  refine (Set.countable_iUnion countable_stage).mono ?_
  intro x hx
  obtain ⟨j, hj⟩ := (L_le_of_closed stageField_isExpLogClosed) hx
  exact Set.mem_iUnion.mpr ⟨j, hj⟩

/-! ### 2. Finite spans miss algebraic numbers -/

theorem exists_algebraic_not_mem_span {m : ℕ} (w : Fin m → ℂ) :
    ∃ x : ℂ, IsAlgebraic ℚ x ∧ x ∉ Submodule.span ℚ (Set.range w) := by
  obtain ⟨p, hmp, hp⟩ := Nat.exists_infinite_primes (m + 2)
  have hp0 : 0 < p := hp.pos
  let μ : ℂ := Complex.exp (2 * Real.pi * I / p)
  have hμ : IsPrimitiveRoot μ p := Complex.isPrimitiveRoot_exp p hp0.ne'
  have hint : IsIntegral ℚ μ := (hμ.isIntegral hp0).tower_top
  have hdeg : (minpoly ℚ μ).natDegree = p - 1 := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hμ hp0, Polynomial.natDegree_cyclotomic,
      Nat.totient_prime hp]
  by_contra hall
  push Not at hall
  let W := Submodule.span ℚ (Set.range w)
  have hmem : ∀ i : Fin (minpoly ℚ μ).natDegree, μ ^ (i : ℕ) ∈ W := fun i =>
    hall _ (hint.pow _).isAlgebraic
  have hli := linearIndependent_pow (K := ℚ) μ
  let f : Fin (minpoly ℚ μ).natDegree → W := fun i => ⟨μ ^ (i : ℕ), hmem i⟩
  have hli' : LinearIndependent ℚ f := LinearIndependent.of_comp W.subtype hli
  have : FiniteDimensional ℚ W :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range w)
  have h1 := hli'.fintype_card_le_finrank
  have h2 : Module.finrank ℚ W ≤ m := by
    have h := finrank_range_le_card (R := ℚ) w
    rw [Fintype.card_fin] at h
    exact h
  rw [Fintype.card_fin, hdeg] at h1
  omega

/-! ### 3. Reduced towers live in `L`, and grow by one step -/

theorem towerField_le_L_of_gen {v : ℕ → ℂ} {m : ℕ}
    (h : ∀ i < m, v i ∈ L ∧ Complex.exp (v i) ∈ L) {x : ℂ} (hx : x ∈ towerField v m) :
    x ∈ L := by
  have hle : towerGenerated v m ≤ L := by
    rw [towerGenerated, IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (h i.val i.isLt).1
    · exact (h i.val i.isLt).2
  rw [mem_towerField_iff] at hx
  exact L_isExpLogClosed.alg_closed x (isAlgebraic_of_le hle hx)

theorem towerField_le_L {v : ℕ → ℂ} {m : ℕ} (hv : IsReducedUpTo v m) {x : ℂ}
    (hx : x ∈ towerField v m) : x ∈ L := by
  induction m generalizing x with
  | zero => exact towerField_le_L_of_gen (fun i hi => absurd hi (Nat.not_lt_zero i)) hx
  | succ m ih =>
    have ih' : ∀ {y : ℂ}, y ∈ towerField v m → y ∈ L := fun hy =>
      ih (fun i hi => hv i (by omega)) hy
    refine towerField_le_L_of_gen (fun i hi => ?_) hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ⟨ih' (gen_mem_towerField hi), ih' (exp_gen_mem_towerField hi)⟩
    · rcases (hv i (by omega)).1 with hE | hL
      · exact ⟨ih' hE, L_isExpLogClosed.exp_mem _ (ih' hE)⟩
      · exact ⟨L_isExpLogClosed.log_mem _ (ih' hL), ih' hL⟩

/-- Append one element that is new. -/
theorem extend_new {v : ℕ → ℂ} {m : ℕ} (hv : IsReducedUpTo v m) {x : ℂ}
    (hx : x ∈ towerField v m) (hxs : x ∉ towerSpan v m) :
    ∃ v', Extends v m v' (m + 1) := by
  classical
  let v' : ℕ → ℂ := fun i => if i < m then v i else x
  have hagree : ∀ i < m, v i = v' i := fun i hi => by simp [v', hi]
  have hlast : v' m = x := by simp [v']
  refine ⟨v', Nat.le_succ m, hagree, ?_⟩
  intro i hi
  have hag : ∀ j < i, v' j = v j := fun j hj => (hagree j (by omega)).symm
  rw [towerField_congr hag, towerSpan_congr hag]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · rw [(hagree i hi).symm]
    exact hv i hi
  · rw [hlast]
    exact ⟨Or.inl hx, hxs⟩

/-- A reduced tower reaches any Liouvillian number and grows strictly. -/
theorem exists_strict_extension {u : ℕ → ℂ} {n : ℕ} (hu : IsReducedUpTo u n) {x : ℂ}
    (hx : x ∈ L) : ∃ v m, Extends u n v m ∧ n < m ∧ x ∈ towerField v m := by
  obtain ⟨v, m, h1, hxv⟩ := reachable_of_mem_L hx u n hu
  obtain ⟨y, hy, hys⟩ := exists_algebraic_not_mem_span (fun i : Fin m => v i.val)
  obtain ⟨v', h2⟩ := extend_new h1.2.2 (algebraic_mem_towerField hy) hys
  exact ⟨v', m + 1, h1.trans h2, by have := h1.1; omega, h2.field_le hxv⟩

/-! ### 4. Dovetailing -/

/-- A finite reduced tower. -/
def TState := {p : (ℕ → ℂ) × ℕ // IsReducedUpTo p.1 p.2}

theorem towerExtensionGoal : TowerExtensionGoal := by
  intro u n hu
  obtain ⟨e, he⟩ := countable_L.exists_eq_range ⟨0, L.zero_mem⟩
  have heL : ∀ j, e j ∈ L := fun j => by
    have : e j ∈ Set.range e := ⟨j, rfl⟩
    rw [← he] at this
    exact this
  have step : ∀ (s : TState) (j : ℕ), ∃ s' : TState,
      Extends s.1.1 s.1.2 s'.1.1 s'.1.2 ∧ s.1.2 < s'.1.2 ∧ e j ∈ towerField s'.1.1 s'.1.2 := by
    intro s j
    obtain ⟨v, m, h, hlt, hx⟩ := exists_strict_extension s.2 (heL j)
    exact ⟨⟨(v, m), h.2.2⟩, h, hlt, hx⟩
  choose next hnext using step
  let seq : ℕ → TState := fun j => Nat.rec ⟨(u, n), hu⟩ (fun j s => next s j) j
  have hseq : ∀ j, seq (j + 1) = next (seq j) j := fun j => rfl
  let V : ℕ → ℕ → ℂ := fun j => (seq j).1.1
  let len : ℕ → ℕ := fun j => (seq j).1.2
  have hstep : ∀ j, Extends (V j) (len j) (V (j + 1)) (len (j + 1)) ∧ len j < len (j + 1) ∧
      e j ∈ towerField (V (j + 1)) (len (j + 1)) := fun j => by
    simp only [V, len, hseq]
    exact hnext (seq j) j
  have hlen : ∀ j, j ≤ len j := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => have := (hstep j).2.1; omega
  have hchain : ∀ j j', j ≤ j' → Extends (V j) (len j) (V j') (len j') := by
    intro j j' hjj'
    induction j', hjj' using Nat.le_induction with
    | base => exact Extends.refl (seq j).2
    | succ j' _ ih => exact ih.trans (hstep j').1
  let w : ℕ → ℂ := fun i => V (i + 1) i
  have hagree : ∀ j, ∀ i < len j, w i = V j i := by
    intro j i hi
    have h1 := hchain (i + 1) (max (i + 1) j) (le_max_left _ _)
    have h2 := hchain j (max (i + 1) j) (le_max_right _ _)
    have hi' : i < len (i + 1) := lt_of_lt_of_le (Nat.lt_succ_self i) (hlen (i + 1))
    exact (h1.2.1 i hi').trans (h2.2.1 i hi).symm
  have hred : IsReducedTower w := by
    intro i
    have hi : i < len (i + 1) := lt_of_lt_of_le (Nat.lt_succ_self i) (hlen (i + 1))
    have hag : ∀ k < i, w k = V (i + 1) k := fun k hk => hagree (i + 1) k (by omega)
    rw [towerField_congr hag, towerSpan_congr hag, hagree (i + 1) i hi]
    exact (seq (i + 1)).2 i hi
  refine ⟨w, hred, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      have hx' : x ∈ (L : Set ℂ) := hx
      rw [he] at hx'
      obtain ⟨j, rfl⟩ := hx'
      refine ⟨len (j + 1), ?_⟩
      rw [towerField_congr (hagree (j + 1))]
      exact (hstep j).2.2
    · rintro ⟨m, hm⟩
      exact towerField_le_L (fun i _ => hred i) hm
  · intro i hi
    have h0 := hchain 0 (i + 1) (Nat.zero_le _)
    exact (h0.2.1 i hi).symm

theorem towerExistenceGoal : TowerExistenceGoal := by
  obtain ⟨v, hv, hex, -⟩ := towerExtensionGoal (fun _ => 0) 0 (fun i hi => absurd hi (by omega))
  exact ⟨v, hv, hex⟩

end LambertSchanuel

import LambertSchanuel.TheoremB

/-! # Proposition 2.3(a): the relative Schanuel bound over a tower field

For a finite reduced tower `u_0, …, u_{n-1}` with field `K_n` and span `U_n`,
`trdeg_{K_n} K_n(b, e^b) ≥ ldim(b / U_n)`.

Only reducedness up to `n` is assumed; the tower need not exhaust `𝕃`. The proof is that of
the lower bound in Theorem B, with `K_n` in place of `𝕃`: `K_n` is algebraic over `n`
explicit elements, so no finite-support argument is needed. -/
namespace LambertSchanuel

open IntermediateField.algebraAdjoinAdjoin AlgebraicIndependent

/-- `ldim(b / A)`: the rank of `span(b)` modulo a `ℚ`-subspace `A`. -/
noncomputable def ldimMod (A : Submodule ℚ ℂ) {m : ℕ} (b : Fin m → ℂ) : Cardinal :=
  Module.rank ℚ (Submodule.span ℚ (Set.range (A.mkQ ∘ b)))

/-- The field `K(b, e^b)` over a base field `K`. -/
noncomputable def expFieldOver (K : IntermediateField ℚ ℂ) {m : ℕ} (b : Fin m → ℂ) :
    IntermediateField K ℂ :=
  IntermediateField.adjoin K (Set.range b ∪ Set.range (Complex.exp ∘ b))

/-- Target for Proposition 2.3(a). -/
def TowerRelativeRankGoal : Prop := ∀ (u : ℕ → ℂ) (n : ℕ), IsReducedUpTo u n →
  ∀ (m : ℕ) (b : Fin m → ℂ),
    ldimMod (towerSpan u n) b ≤ Algebra.trdeg (towerField u n) (expFieldOver (towerField u n) b)

/-- `isAlgebraic_adjoin_L_union` for an arbitrary base field. -/
theorem isAlgebraic_adjoin_union {K : IntermediateField ℚ ℂ} {I : Set ℂ} {z : ℂ}
    (h : IsAlgebraic (Algebra.adjoin K I) z) :
    IsAlgebraic (IntermediateField.adjoin ℚ ((K : Set ℂ) ∪ I)) z := by
  let F := IntermediateField.adjoin ℚ ((K : Set ℂ) ∪ I)
  obtain ⟨p, hp0, hpz⟩ := h
  have hsub : ∀ x ∈ Algebra.adjoin K I, x ∈ F := by
    intro x hx
    have h1 : x ∈ IntermediateField.adjoin K I :=
      IntermediateField.algebra_adjoin_le_adjoin K I hx
    have h2 : x ∈ (IntermediateField.adjoin K I).restrictScalars ℚ := h1
    rwa [IntermediateField.restrictScalars_adjoin] at h2
  have hcoef : ∀ i, (p.map (algebraMap (Algebra.adjoin K I) ℂ)).coeff i ∈ relClosure F := by
    intro i
    rw [Polynomial.coeff_map]
    exact mem_relClosure_of_mem (hsub _ (p.coeff i).2)
  have hne : p.map (algebraMap (Algebra.adjoin K I) ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := algebraMap (Algebra.adjoin K I) ℂ)
      Subtype.val_injective).mpr hp0
  have := mem_relClosure_of_root (z := z) hne hcoef (by
    rw [Polynomial.eval_map_algebraMap]
    exact hpz)
  exact mem_relClosure_iff.mp this

/-- **Proposition 2.3(a)**, basis form. -/
theorem le_trdeg_expFieldOver (hSC : SchanuelConjecture) {u : ℕ → ℂ} {n : ℕ}
    (hu : IsReducedUpTo u n) {m p : ℕ} (b : Fin m → ℂ) (t : Fin p → ℂ)
    (htb : ∀ j, t j ∈ Set.range b) (hli : LinearIndependent ℚ ((towerSpan u n).mkQ ∘ t)) :
    (p : Cardinal) ≤ Algebra.trdeg (towerField u n) (expFieldOver (towerField u n) b) := by
  classical
  set K := towerField u n with hKdef
  let Z : Set ℂ := Set.range t ∪ Set.range (Complex.exp ∘ t)
  have hZF : ∀ z ∈ Z, z ∈ expFieldOver K b := by
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨i, hi⟩ := htb j
      exact IntermediateField.subset_adjoin K _ (Or.inl ⟨i, hi⟩)
    · obtain ⟨i, hi⟩ := htb j
      exact IntermediateField.subset_adjoin K _ (Or.inr ⟨i, by simp [hi]⟩)
  obtain ⟨I, hI⟩ := (matroid K ℂ).exists_isBasis Z (by simp)
  have hIZ : I ⊆ Z := hI.subset
  have hZfin : Z.Finite := (Set.finite_range t).union (Set.finite_range _)
  have hIfin : I.Finite := hZfin.subset hIZ
  have hIind : AlgebraicIndependent K ((↑) : I → ℂ) := matroid_indep_iff.mp hI.indep
  have hpI : (p : ℕ∞) ≤ I.encard := by
    by_contra hlt
    push Not at hlt
    have hcl : ∀ z ∈ Z, IsAlgebraic (IntermediateField.adjoin ℚ ((K : Set ℂ) ∪ I)) z := by
      intro z hz
      have h1 := hI.subset_closure hz
      rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure] at h1
      exact isAlgebraic_adjoin_union h1
    let W : Set ℂ := Set.range (fun i : Fin n => newElt u i.val)
    let F := IntermediateField.adjoin ℚ (W ∪ I)
    have hf1 : ∀ y ∈ K, IsAlgebraic F y := by
      intro y hy
      refine isAlgebraic_of_le (IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_left) ?_
      exact algebraic_newField hu n le_rfl y hy
    have hf2 : ∀ z ∈ Z, IsAlgebraic F z := by
      intro z hz
      refine isAlgebraic_trans_of_le (fun g hg => ?_) (hcl z hz)
      refine isAlgebraic_of_mem_adjoin (fun x hx => ?_) hg
      rcases hx with hxK | hxI
      · exact hf1 x hxK
      · exact isAlgebraic_algebraMap (⟨x, IntermediateField.subset_adjoin ℚ _
          (Or.inr hxI)⟩ : F)
    -- Schanuel for `(u, t)`
    let w : Fin n ⊕ Fin p → ℂ := Sum.elim (fun i => u i.val) t
    have hwli : LinearIndependent ℚ w := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fintype.sum_sum_type] at hc
      simp only [w, Sum.elim_inl, Sum.elim_inr] at hc
      have hAU : ∑ i, c (Sum.inl i) • u i.val ∈ towerSpan u n :=
        Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hcr : ∀ j, c (Sum.inr j) = 0 := by
        have hzero : ∑ j, c (Sum.inr j) • ((towerSpan u n).mkQ ∘ t) j = 0 := by
          simp only [Function.comp_apply, ← map_smul, ← map_sum]
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          have : ∑ j, c (Sum.inr j) • t j = -(∑ i, c (Sum.inl i) • u i.val) := by
            linear_combination hc
          rw [this]
          exact Submodule.neg_mem _ hAU
        exact (Fintype.linearIndependent_iff.mp hli) _ hzero
      have hA0 : ∑ i, c (Sum.inl i) • u i.val = 0 := by
        simpa [hcr] using hc
      have hcl' : ∀ i, c (Sum.inl i) = 0 :=
        (Fintype.linearIndependent_iff.mp (linearIndependent_of_reduced hu)) _ hA0
      rintro (i | j)
      · exact hcl' i
      · exact hcr j
    let e := finSumFinEquiv (m := n) (n := p)
    have hSCm := hSC (n + p) (w ∘ e.symm) (hwli.comp _ e.symm.injective)
    obtain ⟨y, hy, hyE⟩ := exists_algIndep_of_le_trdeg _ hSCm
    have hyF : ∀ i, IsAlgebraic F (y i) := by
      intro i
      refine isAlgebraic_of_mem_adjoin (fun g hg => ?_) (hyE i)
      rcases hg with ⟨l, rfl⟩ | ⟨l, rfl⟩
      · rcases h : e.symm l with i' | j
        · simp only [Function.comp_apply, h, w, Sum.elim_inl]
          exact hf1 _ (gen_mem_towerField i'.isLt)
        · simp only [Function.comp_apply, h, w, Sum.elim_inr]
          exact hf2 _ (Or.inl ⟨j, rfl⟩)
      · rcases h : e.symm l with i' | j
        · simp only [Function.comp_apply, h, w, Sum.elim_inl]
          exact hf1 _ (exp_gen_mem_towerField i'.isLt)
        · simp only [Function.comp_apply, h, w, Sum.elim_inr]
          exact hf2 _ (Or.inr ⟨j, rfl⟩)
    have hb := card_le_encard_of_algebraic y hy (W ∪ I) hyF
    have hW : W.encard ≤ n := encard_range_le _
    have h3 := hb.trans ((Set.encard_union_le W I).trans (add_le_add hW le_rfl))
    obtain ⟨k', hk'⟩ : ∃ k' : ℕ, I.encard = k' := ⟨_, hIfin.encard_eq_coe_toFinset_card⟩
    rw [hk'] at h3 hlt
    norm_cast at h3 hlt
    omega
  letI : Fintype I := hIfin.fintype
  have hcard : p ≤ Fintype.card I := by
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at hpI
    exact_mod_cast hpI
  let emb : Fin p → I := fun j => (Fintype.equivFin I).symm (Fin.castLE hcard j)
  have hemb : Function.Injective emb := fun a b h =>
    Fin.castLE_injective hcard ((Fintype.equivFin I).symm.injective h)
  refine le_trdeg_of_algIndep_over K (fun j => (emb j : ℂ)) (hIind.comp emb hemb) ?_
  intro j
  exact hZF _ (hIZ (emb j).2)

/-- A basis of `span(b)` modulo any subspace `A`, chosen among the `b_i`. -/
theorem exists_basis_mod (A : Submodule ℚ ℂ) {m : ℕ} (b : Fin m → ℂ) :
    ∃ (p : ℕ) (t : Fin p → ℂ), (∀ j, t j ∈ Set.range b) ∧
      LinearIndependent ℚ (A.mkQ ∘ t) ∧ ldimMod A b = p := by
  classical
  let R : Set (ℂ ⧸ A) := Set.range (A.mkQ ∘ b)
  obtain ⟨s, hsR, hspan, hsli⟩ := exists_linearIndependent ℚ R
  have hsfin : s.Finite := (Set.finite_range _).subset hsR
  letI : Fintype s := hsfin.fintype
  set p := Fintype.card s
  let e : s ≃ Fin p := Fintype.equivFin s
  have hpre : ∀ x : s, ∃ i, A.mkQ (b i) = x := fun x => by
    obtain ⟨i, hi⟩ := hsR x.2
    exact ⟨i, hi⟩
  choose idx hidx using hpre
  let t : Fin p → ℂ := fun j => b (idx (e.symm j))
  have hmkt : A.mkQ ∘ t = (fun x : s => (x : ℂ ⧸ A)) ∘ e.symm := by
    funext j
    simp [t, hidx]
  have htli : LinearIndependent ℚ (A.mkQ ∘ t) := by
    rw [hmkt]
    exact hsli.comp _ e.symm.injective
  refine ⟨p, t, fun j => ⟨_, rfl⟩, htli, ?_⟩
  unfold ldimMod
  rw [show Submodule.span ℚ (Set.range (A.mkQ ∘ b)) = Submodule.span ℚ s from hspan.symm,
    rank_span_set hsli, Cardinal.mk_fintype]

/-- **Proposition 2.3(a)** from Schanuel's conjecture. -/
theorem towerRelativeRankGoal_of_schanuel (hSC : SchanuelConjecture) : TowerRelativeRankGoal := by
  intro u n hu m b
  obtain ⟨p, t, htb, hli, hrank⟩ := exists_basis_mod (towerSpan u n) b
  rw [hrank]
  exact le_trdeg_expFieldOver hSC hu b t htb hli

end LambertSchanuel

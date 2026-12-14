import LambertSchanuel.Corollaries
import LambertSchanuel.TowerRank

/-! # Corollary 4.1, from Schanuel and Theorem F

Let `α_1, …, α_p` be algebraic and `ℚ`-linearly independent, and `λ_1, …, λ_q`
`ℚ`-linearly independent with `e^{λ_l}` algebraic. Under the hypotheses of Theorem A
(algebraic `a_j`, `t_j ≠ 0`),

  `trdeg_ℚ ℚ(e^α, λ, z) = p + q + #{s_j}`

(equivalently over `k`, since `k / ℚ` is algebraic).

Proof. Pick representatives of the classes (`#{s_j}` of them, by Theorem A(b)). Theorem F(ii)
makes their exponents `t_rep` linearly independent modulo `L`; with Hermite–Lindemann this
makes `(α, λ, t_rep)` linearly independent over `ℚ`. Schanuel gives `p + q + r` algebraically
independent numbers, all algebraic over `ℚ(e^α, λ, z_rep)`, which therefore has transcendence
degree `p + q + r`. Every `z_j` is algebraic over it, because `t_j` is a rational multiple of
its representative's `t`. -/
namespace LambertSchanuel

open Polynomial

open IntermediateField.algebraAdjoinAdjoin AlgebraicIndependent in
/-- Change of variables over `ℚ` (same finite index set). -/
theorem algIndep_of_algebraic_over_rat {ι : Type} [Fintype ι] (f g : ι → ℂ)
    (hf : AlgebraicIndependent ℚ f)
    (hfg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range g)) (f i)) :
    AlgebraicIndependent ℚ g := by
  have hind : (matroid ℚ ℂ).Indep (Set.range f) := by
    rw [matroid_indep_iff]
    exact hf.to_subtype_range
  have hsub : Set.range f ⊆ (matroid ℚ ℂ).closure (Set.range g) := by
    rw [matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact (hfg i).restrictScalars (Algebra.adjoin ℚ (Set.range g))
  have h1 := hind.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq, hf.injective.encard_range] at h1
  have h2 := (matroid ℚ ℂ).eRk_le_encard (Set.range g)
  have h3 : (Set.range g).encard ≤ ENat.card ι := by
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans (by simp [Set.encard_univ])
  have heq : (matroid ℚ ℂ).eRk (Set.range g) = (Set.range g).encard :=
    le_antisymm h2 (h3.trans h1)
  have hcard : (g '' Set.univ).encard = (Set.univ : Set ι).encard := by
    rw [Set.image_univ, Set.encard_univ]
    exact le_antisymm h3 (h1.trans h2)
  have hinj : Function.Injective g :=
    Set.injOn_univ.mp (Set.finite_univ.injOn_of_encard_image_eq hcard)
  have hgind : (matroid ℚ ℂ).Indep (Set.range g) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range g)).mpr heq
  rw [matroid_indep_iff] at hgind
  exact (algebraicIndependent_subtype_range hinj).mp hgind

/-- The relative algebraic closure of `G` in `ℂ`, as a field over `ℚ`. -/
noncomputable def relClosure (G : IntermediateField ℚ ℂ) : IntermediateField ℚ ℂ :=
  (algebraicClosure G ℂ).restrictScalars ℚ

theorem mem_relClosure_iff {G : IntermediateField ℚ ℂ} {x : ℂ} :
    x ∈ relClosure G ↔ IsAlgebraic G x := by
  unfold relClosure
  rw [IntermediateField.mem_restrictScalars]
  exact mem_algebraicClosure_iff

theorem mem_relClosure_of_mem {G : IntermediateField ℚ ℂ} {x : ℂ} (hx : x ∈ G) :
    x ∈ relClosure G :=
  mem_relClosure_iff.mpr (isAlgebraic_algebraMap (⟨x, hx⟩ : G))

theorem mem_relClosure_of_algebraic {G : IntermediateField ℚ ℂ} {x : ℂ}
    (hx : IsAlgebraic ℚ x) : x ∈ relClosure G :=
  mem_relClosure_iff.mpr (hx.extendScalars (algebraMap ℚ G).injective)

theorem mem_relClosure_of_root {G : IntermediateField ℚ ℂ} {p : ℂ[X]} (hp0 : p ≠ 0)
    (hcoef : ∀ i, p.coeff i ∈ relClosure G) {z : ℂ} (hz : p.eval z = 0) :
    z ∈ relClosure G := by
  rw [mem_relClosure_iff]
  let A := algebraicClosure G ℂ
  have hlift : p ∈ Polynomial.lifts (algebraMap A ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨p.coeff i, hcoef i⟩, rfl⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).mp hlift
  have hA : IsAlgebraic A z := by
    refine ⟨q, ?_, ?_⟩
    · rintro rfl
      exact hp0 (by rw [← hq, Polynomial.map_zero])
    · rw [← Polynomial.aeval_map_algebraMap ℂ z q, hq]
      simpa using hz
  exact hA.restrictScalars G

/-- `e^{bλ}` is algebraic for rational `b` when `e^λ` is. -/
theorem exp_rat_mul_mem_k {lam : ℂ} (h : Complex.exp lam ∈ k) (b : ℚ) :
    Complex.exp ((b : ℂ) * lam) ∈ k := by
  rw [show k = algebraicClosure ℚ ℂ from rfl, mem_algebraicClosure_iff]
  apply IsAlgebraic.of_pow b.den_pos
  have hb : ((b.den : ℂ) * ((b : ℂ) * lam)) = (b.num : ℂ) * lam := by
    have h1 : (b * b.den : ℚ) = b.num := Rat.mul_den_eq_num b
    have h2 : ((b : ℂ) * (b.den : ℂ)) = (b.num : ℂ) := by exact_mod_cast h1
    rw [← mul_assoc, mul_comm (b.den : ℂ), h2]
  rw [← Complex.exp_nat_mul, hb, Complex.exp_int_mul]
  exact mem_algebraicClosure_iff.mp (zpow_mem h _)

/-- **Corollary 4.1** from Schanuel and Theorem F. -/
theorem corollary41 (hSC : SchanuelConjecture)
    (hclass : ∀ (n : ℕ) (E : EqFamily n), E.ClassificationGoal) {p q n : ℕ}
    (α : Fin p → ℂ) (lam : Fin q → ℂ) (E : EqFamily n) (hα : ∀ i, IsAlgebraic ℚ (α i))
    (hαli : LinearIndependent ℚ α) (hlam : ∀ l, IsAlgebraic ℚ (Complex.exp (lam l)))
    (hlamli : LinearIndependent ℚ lam) (ha : ∀ j, IsAlgebraic ℚ (E.a j))
    (ht : ∀ j, E.t j ≠ 0) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
        (Set.range (Complex.exp ∘ α) ∪ Set.range lam ∪ Set.range E.z)) =
      ((p + q + (Finset.univ.image E.s).card : ℕ) : Cardinal) := by
  classical
  have hHL := hermiteLindemann_of_schanuel hSC
  have hnot := algebraicData_not_mem_L hSC E ha ht
  have hF := hclass n E (fun j => algebraic_mem_L (ha j)) (fun j => (hnot j).1)
  have happ := approx_iff_s_eq hHL E ha hF.1
  set r := (Finset.univ.image E.s).card
  obtain ⟨R⟩ := exists_representatives E E.s happ
  have hlinmod := (hF.2.2.1 r R).1
  have hlamk : ∀ l, Complex.exp (lam l) ∈ k := fun l => mem_algebraicClosure_iff.mpr (hlam l)
  have hlamL : ∀ l, lam l ∈ L := fun l =>
    L_isExpLogClosed.log_mem _ (k_le_L (hlamk l))
  -- index set and families
  let ι := (Fin p ⊕ Fin q) ⊕ Fin r
  let g : ι → ℂ := Sum.elim (Sum.elim (Complex.exp ∘ α) lam) (E.z ∘ R.rep)
  let w : ι → ℂ := Sum.elim (Sum.elim α lam) (E.t ∘ R.rep)
  set m := p + q + r
  have hcardι : Fintype.card ι = m := by simp [ι, m]
  let e : ι ≃ Fin m := Fintype.equivFinOfCardEq hcardι
  let G := IntermediateField.adjoin ℚ (Set.range g)
  have hgG : ∀ i, g i ∈ G := fun i => IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩
  -- every `z_j` and every Schanuel generator is algebraic over `G`
  have hrepG : ∀ c, E.z (R.rep c) ∈ G := fun c => hgG (Sum.inr c)
  have hevalG : ∀ (c : Fin r) (P : ℂ[X]), (∀ i, IsAlgebraic ℚ (P.coeff i)) →
      P.eval (E.z (R.rep c)) ∈ relClosure G := fun c P hP =>
    eval_mem_of_coeff_mem (fun i => mem_relClosure_of_algebraic (hP i))
      (mem_relClosure_of_mem (hrepG c))
  have htrep : ∀ c, E.t (R.rep c) ∈ relClosure G := fun c =>
    hevalG c _ (E.Q_alg (R.rep c))
  have hzG : ∀ j, E.z j ∈ relClosure G := by
    intro j
    have hs : E.s j = E.s (R.rep (R.cls j)) := (happ _ _).mp (R.covers j)
    have htj : E.t j = (E.δ j : ℂ) * (E.t (R.rep (R.cls j)) / (E.δ (R.rep (R.cls j)) : ℂ)) := by
      rw [t_eq_delta_mul_s E j, hs, EqFamily.s]
    have htjG : E.t j ∈ relClosure G := by
      rw [htj]
      refine (relClosure G).mul_mem ((relClosure G).algebraMap_mem _)
        ((relClosure G).div_mem (htrep _) ((relClosure G).algebraMap_mem _))
    refine mem_relClosure_of_root (sub_C_ne_zero (E.Q_deg j) (E.t j))
      (coeff_sub_C_mem (fun i => mem_relClosure_of_algebraic (E.Q_alg j i)) htjG) ?_
    simp [EqFamily.t]
  have hwG : ∀ i, w i ∈ relClosure G ∧ Complex.exp (w i) ∈ relClosure G := by
    rintro ((i | l) | c)
    · exact ⟨mem_relClosure_of_algebraic (hα i), mem_relClosure_of_mem (hgG (Sum.inl (Sum.inl i)))⟩
    · exact ⟨mem_relClosure_of_mem (hgG (Sum.inl (Sum.inr l))),
        mem_relClosure_of_algebraic (hlam l)⟩
    · refine ⟨htrep c, ?_⟩
      have hP0 := E.eval_P_ne (R.rep c)
      have he : Complex.exp (w (Sum.inr c)) =
          E.a (R.rep c) / (E.P (R.rep c)).eval (E.z (R.rep c)) := by
        rw [eq_div_iff hP0, mul_comm]
        exact E.eqn (R.rep c)
      rw [he]
      exact (relClosure G).div_mem (mem_relClosure_of_algebraic (ha _))
        (hevalG c _ (E.P_alg (R.rep c)))
  -- linear independence of `(α, λ, t_rep)` over `ℚ`
  have hwli : LinearIndependent ℚ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hc
    simp only [w, Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at hc
    set A := ∑ i, c (Sum.inl (Sum.inl i)) • α i
    set B := ∑ l, c (Sum.inl (Sum.inr l)) • lam l
    set Ct := ∑ d, c (Sum.inr d) • E.t (R.rep d)
    have hAL : A ∈ L := L.toSubalgebra.toSubmodule.sum_mem fun i _ =>
      L.toSubalgebra.toSubmodule.smul_mem _ (algebraic_mem_L (hα i))
    have hBL : B ∈ L := L.toSubalgebra.toSubmodule.sum_mem fun l _ =>
      L.toSubalgebra.toSubmodule.smul_mem _ (hlamL l)
    have hCt : Ct = -(A + B) := by linear_combination hc
    have hcr : ∀ d, c (Sum.inr d) = 0 := by
      have hzero : ∑ d, c (Sum.inr d) • (Lsub.mkQ ∘ E.t ∘ R.rep) d = 0 := by
        simp only [Function.comp_apply, ← map_smul, ← map_sum]
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        show Ct ∈ L
        rw [hCt]
        exact L.neg_mem (L.add_mem hAL hBL)
      exact (Fintype.linearIndependent_iff.mp hlinmod) _ hzero
    have hCt0 : Ct = 0 := by simp [Ct, hcr]
    have hAB : A + B = 0 := by linear_combination hc - hCt0
    have hBk : B ∈ k := by
      have : B = -A := by linear_combination hAB
      rw [this]
      exact k.neg_mem (sum_mem fun i _ => by
        rw [Rat.smul_def]
        exact k.mul_mem (k.algebraMap_mem _) (mem_algebraicClosure_iff.mpr (hα i)))
    have hexpB : Complex.exp B ∈ k := by
      simp only [B, Complex.exp_sum]
      exact prod_mem fun l _ => by
        rw [Rat.smul_def]
        exact exp_rat_mul_mem_k (hlamk l) _
    have hB0 : B = 0 := by
      by_contra hB0
      exact hHL B hB0 (mem_algebraicClosure_iff.mp hBk) (mem_algebraicClosure_iff.mp hexpB)
    have hcl : ∀ l, c (Sum.inl (Sum.inr l)) = 0 :=
      (Fintype.linearIndependent_iff.mp hlamli) _ hB0
    have hA0 : A = 0 := by linear_combination hAB - hB0
    have hci : ∀ i, c (Sum.inl (Sum.inl i)) = 0 :=
      (Fintype.linearIndependent_iff.mp hαli) _ hA0
    rintro ((i | l) | d)
    · exact hci i
    · exact hcl l
    · exact hcr d
  let T := IntermediateField.adjoin ℚ
    (Set.range (Complex.exp ∘ α) ∪ Set.range lam ∪ Set.range E.z)
  have hTG : T ≤ relClosure G := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ((⟨i, rfl⟩ | ⟨l, rfl⟩) | ⟨j, rfl⟩)
    · exact mem_relClosure_of_mem (hgG (Sum.inl (Sum.inl i)))
    · exact mem_relClosure_of_mem (hgG (Sum.inl (Sum.inr l)))
    · exact hzG j
  have hgT : ∀ i, g i ∈ T := by
    rintro ((i | l) | c)
    · exact IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inl ⟨i, rfl⟩))
    · exact IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inr ⟨l, rfl⟩))
    · exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨R.rep c, rfl⟩)
  have hrange : Set.range (g ∘ e.symm) = Set.range g := e.symm.surjective.range_comp g
  -- lower bound
  have hlow : (m : Cardinal) ≤ Algebra.trdeg ℚ T := by
    have hSCm := hSC m (w ∘ e.symm) (hwli.comp _ e.symm.injective)
    obtain ⟨y, hy, hyE⟩ := exists_algIndep_of_le_trdeg _ hSCm
    have hFG : IntermediateField.adjoin ℚ
        (Set.range (w ∘ e.symm) ∪ Set.range (Complex.exp ∘ (w ∘ e.symm))) ≤ relClosure G := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact (hwG _).1
      · exact (hwG _).2
    have hgi := algIndep_of_algebraic_over_rat y (g ∘ e.symm) hy (fun i => by
      rw [hrange]
      exact mem_relClosure_iff.mp (hFG (hyE i)))
    exact le_trdeg_of_algIndep _ hgi (fun i => hgT _)
  -- upper bound
  have hup : Algebra.trdeg ℚ T ≤ (m : Cardinal) := by
    by_contra h
    have h' : ((m + 1 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ T := by
      rw [Nat.cast_succ, ← Cardinal.succ_natCast]
      exact Order.succ_le_of_lt (not_le.mp h)
    obtain ⟨y, hy, hyE⟩ := exists_algIndep_of_le_trdeg _ h'
    have hb := card_le_encard_of_algebraic y hy (Set.range g)
      (fun i => mem_relClosure_iff.mp (hTG (hyE i)))
    have hc : (Set.range g).encard ≤ m := by
      rw [← Set.image_univ]
      refine (Set.encard_image_le _ _).trans ?_
      simp [Set.encard_univ, ι, m]
    have := hb.trans hc
    norm_cast at this
    omega
  exact le_antisymm hup hlow

end LambertSchanuel

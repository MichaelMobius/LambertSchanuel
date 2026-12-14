import LambertSchanuel.DescentSC
import LambertSchanuel.TheoremD
import LambertSchanuel.LambertFromClassification
import Mathlib.Analysis.Complex.IsIntegral

/-! # Theorem H(iii): joint independence, from Schanuel and Corollary 4.2

`JointIndependenceGoal` follows from `SchanuelConjecture` and `LambertIndependenceGoal`
(Corollary 4.2, which `lambert_from_classification` derives from Theorem F).

The family `w_i` (Lambert values of nonzero algebraic numbers or of `π`) together with
`y_j = log x_N = W_0(log N)` consists of pairwise distinct Lambert values outside `L` with
nonzero Liouvillian arguments, so Corollary 4.2 makes it algebraically independent over `L`.
Replacing `y_j` by `x_j = log N_j / y_j` keeps independence (matroid rank argument).

Distinctness uses Hermite–Lindemann (`log N ∉ k`) and `e^π ∉ ℕ`; both are derived here from
Schanuel. -/
namespace LambertSchanuel

open Complex

/-! ### Changing variables preserves algebraic independence -/

open IntermediateField.algebraAdjoinAdjoin AlgebraicIndependent in
/-- If every `f i` is algebraic over `L(g)` and `f` is algebraically independent over `L`,
then so is `g` (same finite index set). -/
theorem algIndep_of_algebraic_over {ι : Type} [Fintype ι] (f g : ι → ℂ)
    (hf : AlgebraicIndependent L f)
    (hfg : ∀ i, IsAlgebraic (IntermediateField.adjoin L (Set.range g)) (f i)) :
    AlgebraicIndependent L g := by
  have hind : (matroid L ℂ).Indep (Set.range f) := by
    rw [matroid_indep_iff]
    exact hf.to_subtype_range
  have hsub : Set.range f ⊆ (matroid L ℂ).closure (Set.range g) := by
    rw [matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact (hfg i).restrictScalars (Algebra.adjoin L (Set.range g))
  have h1 := hind.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq, hf.injective.encard_range] at h1
  have h2 := (matroid L ℂ).eRk_le_encard (Set.range g)
  have h3 : (Set.range g).encard ≤ ENat.card ι := by
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans (by simp [Set.encard_univ])
  have heq : (matroid L ℂ).eRk (Set.range g) = (Set.range g).encard :=
    le_antisymm h2 (h3.trans h1)
  have hcard : (g '' Set.univ).encard = (Set.univ : Set ι).encard := by
    rw [Set.image_univ, Set.encard_univ]
    exact le_antisymm h3 (h1.trans h2)
  have hinj : Function.Injective g :=
    Set.injOn_univ.mp (Set.finite_univ.injOn_of_encard_image_eq hcard)
  have hgind : (matroid L ℂ).Indep (Set.range g) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range g)).mpr heq
  rw [matroid_indep_iff] at hgind
  exact (algebraicIndependent_subtype_range hinj).mp hgind

/-! ### `e^π` is not an integer (from Schanuel) -/

theorem exp_pi_ne_nat (hSC : SchanuelConjecture) (N : ℕ) :
    Complex.exp (Real.pi : ℂ) ≠ N := by
  intro hN
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  let z : Fin 2 → ℂ := ![(Real.pi : ℂ), (Real.pi : ℂ) * I]
  have hli : LinearIndependent ℚ z := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hre := congrArg Complex.re hst
    have him := congrArg Complex.im hst
    simp at hre him
    exact ⟨hre, him⟩
  have h := hSC 2 z hli
  obtain ⟨y, hy, hyE⟩ := exists_algIndep_of_le_trdeg _ h
  let K := IntermediateField.adjoin ℚ ({(Real.pi : ℂ)} : Set ℂ)
  have hπK : IsIntegral K (Real.pi : ℂ) :=
    isIntegral_algebraMap (x := (⟨_, IntermediateField.mem_adjoin_simple_self ℚ _⟩ : K))
  have hgen : ∀ s ∈ Set.range z ∪ Set.range (Complex.exp ∘ z), IsAlgebraic K s := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i
    · exact hπK.isAlgebraic
    · exact (hπK.mul (Complex.isIntegral_I K)).isAlgebraic
    · show IsAlgebraic K (Complex.exp (Real.pi : ℂ))
      rw [hN]
      have h := isAlgebraic_algebraMap (R := K) (A := ℂ) (N : K)
      simpa using h
    · show IsAlgebraic K (Complex.exp ((Real.pi : ℂ) * I))
      rw [Complex.exp_pi_mul_I]
      have h := isAlgebraic_algebraMap (R := K) (A := ℂ) (-1 : K)
      simpa using h
  have hb := card_le_encard_of_algebraic y hy {(Real.pi : ℂ)}
    (fun i => isAlgebraic_of_mem_adjoin hgen (hyE i))
  rw [Set.encard_singleton] at hb
  norm_num at hb

/-! ### Joint independence -/

theorem pi_mem_L : (Real.pi : ℂ) ∈ L := by
  have hiπ : (Real.pi : ℂ) * I ∈ L := by
    apply L_isExpLogClosed.log_mem
    rw [Complex.exp_pi_mul_I]
    exact L.neg_mem L.one_mem
  have hI : I ∈ L := algebraic_mem_L (Complex.isIntegral_I ℚ).isAlgebraic
  have : (Real.pi : ℂ) = (Real.pi : ℂ) * I / I := by field_simp
  rw [this]
  exact L.div_mem hiπ hI

theorem lambert_algebraic_not_mem_L (hSC : SchanuelConjecture) {w : ℂ}
    (ha : IsAlgebraic ℚ (w * Complex.exp w)) (ha0 : w * Complex.exp w ≠ 0) : w ∉ L := by
  intro hwL
  have hs := lambert_mem_span hSC (u := fun _ => 0) (n := 0) (fun i hi => absurd hi (by omega))
    (algebraic_mem_towerField ha) ha0 rfl hwL
  rw [towerSpan_zero, Submodule.mem_bot] at hs
  apply ha0
  rw [hs, zero_mul]

/-- **Theorem H(iii)** from Schanuel and Corollary 4.2. -/
theorem jointIndependence_of_lambert (hSC : SchanuelConjecture)
    (hLI : LambertIndependenceGoal) : JointIndependenceGoal := by
  intro p q w N x hw hN hwarg hx
  have hHL := hermiteLindemann_of_schanuel hSC
  -- `y_j = log x_j`, a Lambert value of `log N_j`
  let y : Fin q → ℂ := fun j => (Real.log (x j) : ℂ)
  have hxpos : ∀ j, 0 < x j := fun j => by linarith [(hx j).2.1]
  have hNpos : ∀ j, (0 : ℝ) < N j := fun j => by exact_mod_cast (by linarith [(hx j).1] : 0 < N j)
  have hlogN : ∀ j, x j * Real.log (x j) = Real.log (N j) := by
    intro j
    rw [← (hx j).2.2.1, show (x j).rpow (x j) = x j ^ x j from rfl, Real.log_rpow (hxpos j)]
  have hyarg : ∀ j, y j * Complex.exp (y j) = Complex.log (N j : ℂ) := by
    intro j
    simp only [y]
    rw [← ofReal_exp, Real.exp_log (hxpos j), ← ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg _), ← hlogN j]
    push_cast
    ring
  have hlogNne : ∀ j, Complex.log (N j : ℂ) ≠ 0 := by
    intro j h
    rw [← ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)] at h
    have : Real.log (N j) = 0 := by exact_mod_cast h
    have h2 : (1 : ℝ) < N j := by exact_mod_cast (by linarith [(hx j).1] : 1 < N j)
    exact (Real.log_pos h2).ne' this
  have hlogN_not_alg : ∀ j, ¬ IsAlgebraic ℚ (Complex.log (N j : ℂ)) := by
    intro j halg
    apply hHL _ (hlogNne j) halg
    rw [Complex.exp_log (by exact_mod_cast (by linarith [(hx j).1] : N j ≠ 0))]
    exact isAlgebraic_natCast _
  let z : Fin p ⊕ Fin q → ℂ := Sum.elim w y
  have hzarg : ∀ s, z s * Complex.exp (z s) ∈ L ∧ z s * Complex.exp (z s) ≠ 0 ∧ z s ∉ L := by
    rintro (i | j)
    · rcases hwarg i with ⟨ha, ha0⟩ | hπ
      · exact ⟨algebraic_mem_L ha, ha0, lambert_algebraic_not_mem_L hSC ha ha0⟩
      · refine ⟨?_, ?_, lambert_pi_of_schanuel hSC (w i) hπ⟩
        · show w i * Complex.exp (w i) ∈ L
          rw [hπ]; exact pi_mem_L
        · show w i * Complex.exp (w i) ≠ 0
          rw [hπ]; exact ofReal_ne_zero.mpr Real.pi_ne_zero
    · refine ⟨?_, ?_, ?_⟩
      · show y j * Complex.exp (y j) ∈ L
        rw [hyarg]
        exact log_nat_mem_L _ (by have := (hx j).1; omega)
      · show y j * Complex.exp (y j) ≠ 0
        rw [hyarg]; exact hlogNne j
      · show y j ∉ L
        intro hyL
        have hxL : ((x j : ℝ) : ℂ) ∈ L := by
          have := L_isExpLogClosed.exp_mem _ hyL
          simp only [y] at this
          rwa [← ofReal_exp, Real.exp_log (hxpos j)] at this
        obtain ⟨m, hm2, hm⟩ := ((self_power_of_schanuel hSC (N j) (hx j).1 (x j) (hx j).2.1
          (hx j).2.2.1).2).mp hxL
        exact (hx j).2.2.2 ⟨m, hm2, hm⟩
  have hzinj : Function.Injective z := by
    rintro (i | j) (i' | j') h
    · exact congrArg Sum.inl (hw h)
    · exfalso
      have harg : w i * Complex.exp (w i) = Complex.log (N j' : ℂ) := by
        have h' : w i = y j' := h
        rw [h', hyarg]
      rcases hwarg i with ⟨ha, -⟩ | hπ
      · exact hlogN_not_alg j' (harg ▸ ha)
      · apply exp_pi_ne_nat hSC (N j')
        rw [← hπ, harg, Complex.exp_log (by exact_mod_cast
          (by linarith [(hx j').1] : N j' ≠ 0))]
    · exfalso
      have harg : w i' * Complex.exp (w i') = Complex.log (N j : ℂ) := by
        have h' : y j = w i' := h
        rw [← h', hyarg]
      rcases hwarg i' with ⟨ha, -⟩ | hπ
      · exact hlogN_not_alg j (harg ▸ ha)
      · apply exp_pi_ne_nat hSC (N j)
        rw [← hπ, harg, Complex.exp_log (by exact_mod_cast
          (by linarith [(hx j).1] : N j ≠ 0))]
    · have h' : y j = y j' := h
      have hl : Complex.log (N j : ℂ) = Complex.log (N j' : ℂ) := by
        rw [← hyarg, ← hyarg, h']
      have he := congrArg Complex.exp hl
      rw [Complex.exp_log (by exact_mod_cast (by linarith [(hx j).1] : N j ≠ 0)),
        Complex.exp_log (by exact_mod_cast (by linarith [(hx j').1] : N j' ≠ 0))] at he
      exact congrArg Sum.inr (hN (by exact_mod_cast he))
  -- Corollary 4.2 for `z`, reindexed by `Fin (p + q)`
  let e := finSumFinEquiv (m := p) (n := q)
  have hzind : AlgebraicIndependent L z := by
    have h := hLI (p + q) (z ∘ e.symm) (hzinj.comp e.symm.injective)
      (fun s => (hzarg _).1) (fun s => (hzarg _).2.1) (fun s => (hzarg _).2.2)
    have h2 := h.comp e (e.injective)
    simpa [Function.comp_def] using h2
  -- change of variables `y_j ↦ x_j`
  refine algIndep_of_algebraic_over z _ hzind ?_
  rintro (i | j)
  · apply isAlgebraic_algebraMap (⟨w i, IntermediateField.subset_adjoin L _ ⟨Sum.inl i, rfl⟩⟩ :
      IntermediateField.adjoin L (Set.range (Sum.elim w fun j => ((x j : ℝ) : ℂ))))
  · have hxm : ((x j : ℝ) : ℂ) ∈
        IntermediateField.adjoin L (Set.range (Sum.elim w fun j => ((x j : ℝ) : ℂ))) :=
      IntermediateField.subset_adjoin L _ ⟨Sum.inr j, rfl⟩
    have hlm : Complex.log (N j : ℂ) ∈
        IntermediateField.adjoin L (Set.range (Sum.elim w fun j => ((x j : ℝ) : ℂ))) :=
      IntermediateField.algebraMap_mem _
        (⟨_, log_nat_mem_L _ (by have := (hx j).1; omega)⟩ : L)
    have hx0 : ((x j : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hxpos j).ne'
    have hyx : y j = Complex.log (N j : ℂ) / ((x j : ℝ) : ℂ) := by
      rw [eq_div_iff hx0, ← hyarg]
      simp only [y]
      rw [← ofReal_exp, Real.exp_log (hxpos j)]
    have hym := IntermediateField.div_mem _ hlm hxm
    rw [← hyx] at hym
    exact isAlgebraic_algebraMap (⟨_, hym⟩ :
      IntermediateField.adjoin L (Set.range (Sum.elim w fun j => ((x j : ℝ) : ℂ))))

/-- **Theorem H(iii)** from Schanuel and Theorem F. -/
theorem jointIndependence_of_classification (hSC : SchanuelConjecture)
    (hclass : ∀ (n : ℕ) (E : EqFamily n), E.ClassificationGoal) : JointIndependenceGoal :=
  jointIndependence_of_lambert hSC (lambert_from_classification hclass)

end LambertSchanuel

import LambertSchanuel.Section5
import LambertSchanuel.Product
import LambertSchanuel.MainTheorems
import LambertSchanuel.JointIndependence

/-! # Theorem 1.3, geometric form (§5)

Fix an enumeration of the classes. For each class `c` the article builds a point
`γ_c = ((z_j)_{j ∈ J_c}, v_c, w_c)` with `w_c = e^{v_c}/b_c` (`Section5`). Put all of them into one
point `γ` with coordinates `x_j` (`Sum.inl j`), `v_c` (`Sum.inr (c, 0)`), `y_c` (`Sum.inr (c, 1)`),
blocked by class. Under Schanuel's conjecture:

* each `γ_c` lies on a unique irreducible component `Z_c` of `Γ_c`, a curve over `k`;
* the `v_c` are algebraically independent over `𝕃`;
* `I_k(γ) = Σ_c I_k(γ_c)`: the locus of `γ` over `k` is `∏_c Z_c`;
* `I_𝕃(γ) = I_k(γ) · 𝕃[…]`: `γ` is generic over `𝕃` in `∏_c Z_c`;
* `I_k(z) = I_k(γ) ∩ k[x]`: `Loc_k(z)` is the Zariski closure of the projection of `∏_c Z_c`,
  and with Theorem 1.3 in ideal form, `Loc_𝕃(z) = W₀ ×_k 𝕃`. -/
namespace LambertSchanuel

open MvPolynomial

/-- Lang's theorem (`lang_relations`) for an arbitrary finite index type. -/
theorem lang_relations_fintype (F : IntermediateField ℚ ℂ) (hkF : k ≤ F) {σ : Type*} [Fintype σ]
    {d : ℕ} (z : σ → ℂ) (u : Fin d → ℂ) (hu : AlgebraicIndependent F u)
    (hzu : ∀ j, IsAlgebraic (IntermediateField.adjoin k (Set.range u)) (z j))
    (P : MvPolynomial σ F) (hP : aeval z P = 0) :
    letI := algebraKL F hkF
    P ∈ Ideal.map (MvPolynomial.map (algebraMap k F))
      (RingHom.ker (aeval z : MvPolynomial σ k →ₐ[k] ℂ).toRingHom) := by
  classical
  letI := algebraKL F hkF
  let e := Fintype.equivFin σ
  have h := lang_relations F hkF (z ∘ e.symm) u hu (fun j => hzu _) (rename e P) (by
    have hz : (z ∘ e.symm) ∘ e = z := by funext x; simp
    rw [aeval_rename, hz]; exact hP)
  have hPe : P = rename e.symm (rename e P) := by
    rw [rename_rename, e.symm_comp_self, rename_id_apply]
  rw [hPe]
  have hle : Ideal.map (MvPolynomial.map (algebraMap k F))
      (RingHom.ker (aeval (z ∘ e.symm) : MvPolynomial (Fin (Fintype.card σ)) k →ₐ[k] ℂ).toRingHom) ≤
      Ideal.comap (rename e.symm : MvPolynomial (Fin (Fintype.card σ)) F →ₐ[F] MvPolynomial σ F)
        (Ideal.map (MvPolynomial.map (algebraMap k F))
          (RingHom.ker (aeval z : MvPolynomial σ k →ₐ[k] ℂ).toRingHom)) := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    simp only [Ideal.mem_comap]
    rw [← map_rename]
    refine Ideal.mem_map_of_mem _ ?_
    rw [RingHom.mem_ker] at hq ⊢
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hq ⊢
    rw [aeval_rename]; exact hq
  exact hle h

/-- The combined point: `x_j ↦ z_j`, `v_c ↦ v c`, `y_c ↦ w c`. -/
def flatPoint {n r : ℕ} (z : Fin n → ℂ) (v w : Fin r → ℂ) : Fin n ⊕ (Fin r × Fin 2) → ℂ :=
  Sum.elim z (fun p => if p.2 = 0 then v p.1 else w p.1)

/-- The point `γ_c = ((z_j)_{j ∈ J_c}, v, w)` of one class. -/
def classPoint {ι : Type*} (z : ι → ℂ) (v w : ℂ) : Coord ι → ℂ :=
  Sum.elim z ![v, w]

/-- The block (class) of each coordinate. -/
def flatBlk {n r : ℕ} (cls : Fin n → Fin r) : Fin n ⊕ (Fin r × Fin 2) → Fin r :=
  Sum.elim cls Prod.fst

namespace EqFamily

variable {n : ℕ} (E : EqFamily n)

/-- **Theorem 1.3, geometric form.** -/
theorem section5_generic_normalized (hSC : SchanuelConjecture) (haL : ∀ j, E.a j ∈ L)
    (htL : ∀ j, E.t j ∉ L) {r : ℕ} (R : E.Representatives r) :
    ∃ v w : Fin r → ℂ,
      -- each `γ_c` lies on a unique component `Z_c` of `Γ_c`, a curve over `k`
      (∀ c, ∃ (Qk Pk : {j // E.approx j (R.rep c)} → Polynomial k)
          (cc β : {j // E.approx j (R.rep c)} → k),
        (∀ j, (Qk j).map (algebraMap k ℂ) = E.Q j) ∧ (∀ j, (Pk j).map (algebraMap k ℂ) = E.P j) ∧
        (∀ j, β j ≠ 0) ∧
        (∃ b : ℂ, b ∈ L ∧ b ≠ 0 ∧ b ^ E.mc (R.rep c) = E.a (R.rep c) ∧
          v c = E.t (R.rep c) / (E.mc (R.rep c) : ℂ) ∧
          w c = Complex.exp (v c) / b) ∧
        gammaIdeal Qk Pk (fun j => E.mc j) cc β ≤
          RingHom.ker (aeval (classPoint (fun j : {j // E.approx j (R.rep c)} => E.z j) (v c) (w c))) ∧
        (∀ 𝔮 : Ideal (MvPolynomial (Coord {j // E.approx j (R.rep c)}) k), 𝔮.IsPrime →
          gammaIdeal Qk Pk (fun j => E.mc j) cc β ≤ 𝔮 →
          𝔮 ≤ RingHom.ker (aeval (classPoint (fun j : {j // E.approx j (R.rep c)} => E.z j) (v c) (w c))) →
          𝔮 = RingHom.ker (aeval (classPoint (fun j : {j // E.approx j (R.rep c)} => E.z j) (v c) (w c)))) ∧
        ∀ i, IsAlgebraic (IntermediateField.adjoin k {v c})
          (classPoint (fun j : {j // E.approx j (R.rep c)} => E.z j) (v c) (w c) i)) ∧
      -- the `v_c` are algebraically independent over `𝕃`
      AlgebraicIndependent L v ∧
      -- `γ` is generic over `𝕃`: its relations over `𝕃` come from those over `k`
      (letI := algebraKL L k_le_L
        ∀ P : MvPolynomial (Fin n ⊕ (Fin r × Fin 2)) L, aeval (flatPoint E.z v w) P = 0 →
          P ∈ Ideal.map (MvPolynomial.map (algebraMap k L))
            (RingHom.ker (aeval (flatPoint E.z v w) :
              MvPolynomial (Fin n ⊕ (Fin r × Fin 2)) k →ₐ[k] ℂ).toRingHom)) ∧
      -- `Loc_k(γ) = ∏_c Z_c`
      RingHom.ker (aeval (flatPoint E.z v w) :
          MvPolynomial (Fin n ⊕ (Fin r × Fin 2)) k →ₐ[k] ℂ) =
        blockIdeal (flatBlk R.cls) (flatPoint E.z v w) Finset.univ ∧
      -- `Loc_k(z)` is the closure of the projection of `∏_c Z_c`
      RingHom.ker (aeval E.z : MvPolynomial (Fin n) k →ₐ[k] ℂ) =
        Ideal.comap (rename Sum.inl)
          (blockIdeal (flatBlk R.cls) (flatPoint E.z v w) Finset.univ) := by
  classical
  choose Qk Pk cc β γc hQ hP hβ hx hvL hnorm hJ huniq hcurve using
    fun c => E.section5_component_normalized haL htL (R.rep c)
  let v : Fin r → ℂ := fun c => γc c (Sum.inr 0)
  let w : Fin r → ℂ := fun c => γc c (Sum.inr 1)
  have hγc : ∀ c, γc c = classPoint (fun j : {j // E.approx j (R.rep c)} => E.z j) (v c) (w c) := by
    intro c; funext i
    rcases i with j | i
    · exact hx c j
    · fin_cases i <;> rfl
  -- independence of the `v_c` over `𝕃`
  have hF := classificationGoal_of_schanuel hSC n E haL htL
  have hzrep : AlgebraicIndependent L (E.z ∘ R.rep) := (hF.2.2.1 r R).2.2.1
  have hvind : AlgebraicIndependent L v := by
    refine algIndep_of_algebraic_over (E.z ∘ R.rep) v hzrep fun c => ?_
    have h := hcurve c (Sum.inl ⟨R.rep c, E.approx_equivalence.refl _⟩)
    rw [hx c] at h
    have hle : (IntermediateField.adjoin k {γc c (Sum.inr 0)}).restrictScalars ℚ ≤
        (IntermediateField.adjoin L (Set.range v)).restrictScalars ℚ := by
      rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_adjoin]
      exact IntermediateField.adjoin.mono _ _ _
        (Set.union_subset_union k_le_L (by rintro _ rfl; exact ⟨c, rfl⟩))
    exact isAlgebraic_of_le hle h
  -- independence over `k`
  letI := algebraKL L k_le_L
  haveI : IsScalarTower k L ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hvk : AlgebraicIndependent k v :=
    hvind.restrictScalars (IntermediateField.inclusion k_le_L).injective
  -- each coordinate is algebraic over `k(v_c)` of its block
  set γ := flatPoint E.z v w
  set blk := flatBlk R.cls
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin k {v (blk i)}) (γ i) := by
    rintro (j | ⟨c, i⟩)
    · have h := hcurve (R.cls j) (Sum.inl ⟨j, R.covers j⟩)
      rw [hx] at h
      exact h
    · fin_cases i
      · exact isAlgebraic_algebraMap (⟨v c, IntermediateField.subset_adjoin k _ rfl⟩ :
          IntermediateField.adjoin k {v c})
      · exact hcurve c (Sum.inr 1)
  -- the product statement
  have hprod : RingHom.ker (aeval γ : MvPolynomial (Fin n ⊕ (Fin r × Fin 2)) k →ₐ[k] ℂ) =
      blockIdeal blk γ Finset.univ := by
    apply le_antisymm
    · intro f hf
      rw [RingHom.mem_ker] at hf
      let e : Fin n ⊕ (Fin r × Fin 2) → {i // blk i ∈ (Finset.univ : Finset (Fin r))} :=
        fun i => ⟨i, Finset.mem_univ _⟩
      have h := product_relations v hvk halg Finset.univ (rename e f) (by
        rw [aeval_rename]; exact hf)
      rwa [rename_rename, show (Subtype.val ∘ e) = id from rfl, rename_id_apply] at h
    · unfold blockIdeal
      refine iSup₂_le fun c _ => ?_
      rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, RingHom.mem_ker, aeval_rename]
      exact hp
  have hgenL : ∀ P : MvPolynomial (Fin n ⊕ (Fin r × Fin 2)) L, aeval γ P = 0 →
      P ∈ Ideal.map (MvPolynomial.map (algebraMap k L))
        (RingHom.ker (aeval γ : MvPolynomial (Fin n ⊕ (Fin r × Fin 2)) k →ₐ[k] ℂ).toRingHom) := by
    intro P hP
    refine lang_relations_fintype L k_le_L γ v hvind (fun i => ?_) P hP
    have hle : (IntermediateField.adjoin k {v (blk i)}).restrictScalars ℚ ≤
        (IntermediateField.adjoin k (Set.range v)).restrictScalars ℚ := by
      intro x hx
      exact (IntermediateField.adjoin.mono k _ _ (by rintro _ rfl; exact ⟨blk i, rfl⟩)) hx
    exact isAlgebraic_of_le hle (halg i)
  refine ⟨v, w, fun c => ⟨Qk c, Pk c, cc c, β c, hQ c, hP c, hβ c, hnorm c, ?_, ?_, ?_⟩, hvind, hgenL,
    hprod, ?_⟩
  · rw [← hγc]; exact hJ c
  · rw [← hγc]; exact huniq c
  · rw [← hγc]; exact hcurve c
  · rw [← hprod]
    ext f
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, aeval_rename]
    rfl

/-- The geometric form with normalization witnesses omitted. -/
theorem section5_generic (hSC : SchanuelConjecture) (haL : ∀ j, E.a j ∈ L)
    (htL : ∀ j, E.t j ∉ L) {r : ℕ} (R : E.Representatives r) :
    ∃ v w : Fin r → ℂ,
      -- each `γ_c` lies on a unique component `Z_c` of `Γ_c`, a curve over `k`
      (∀ c, ∃ (Qk Pk : {j // E.approx j (R.rep c)} → Polynomial k)
          (cc β : {j // E.approx j (R.rep c)} → k),
        (∀ j, (Qk j).map (algebraMap k ℂ) = E.Q j) ∧ (∀ j, (Pk j).map (algebraMap k ℂ) = E.P j) ∧
        (∀ j, β j ≠ 0) ∧
        gammaIdeal Qk Pk (fun j => E.mc j) cc β ≤
          RingHom.ker (aeval (classPoint (fun j : {j // E.approx j (R.rep c)} => E.z j) (v c) (w c))) ∧
        (∀ 𝔮 : Ideal (MvPolynomial (Coord {j // E.approx j (R.rep c)}) k), 𝔮.IsPrime →
          gammaIdeal Qk Pk (fun j => E.mc j) cc β ≤ 𝔮 →
          𝔮 ≤ RingHom.ker (aeval (classPoint (fun j : {j // E.approx j (R.rep c)} => E.z j) (v c) (w c))) →
          𝔮 = RingHom.ker (aeval (classPoint (fun j : {j // E.approx j (R.rep c)} => E.z j) (v c) (w c)))) ∧
        ∀ i, IsAlgebraic (IntermediateField.adjoin k {v c})
          (classPoint (fun j : {j // E.approx j (R.rep c)} => E.z j) (v c) (w c) i)) ∧
      -- the `v_c` are algebraically independent over `𝕃`
      AlgebraicIndependent L v ∧
      -- `γ` is generic over `𝕃`: its relations over `𝕃` come from those over `k`
      (letI := algebraKL L k_le_L
        ∀ P : MvPolynomial (Fin n ⊕ (Fin r × Fin 2)) L, aeval (flatPoint E.z v w) P = 0 →
          P ∈ Ideal.map (MvPolynomial.map (algebraMap k L))
            (RingHom.ker (aeval (flatPoint E.z v w) :
              MvPolynomial (Fin n ⊕ (Fin r × Fin 2)) k →ₐ[k] ℂ).toRingHom)) ∧
      -- `Loc_k(γ) = ∏_c Z_c`
      RingHom.ker (aeval (flatPoint E.z v w) :
          MvPolynomial (Fin n ⊕ (Fin r × Fin 2)) k →ₐ[k] ℂ) =
        blockIdeal (flatBlk R.cls) (flatPoint E.z v w) Finset.univ ∧
      -- `Loc_k(z)` is the closure of the projection of `∏_c Z_c`
      RingHom.ker (aeval E.z : MvPolynomial (Fin n) k →ₐ[k] ℂ) =
        Ideal.comap (rename Sum.inl)
          (blockIdeal (flatBlk R.cls) (flatPoint E.z v w) Finset.univ) := by
  obtain ⟨v, w, hclasses, hi, hg, hp, hc⟩ := E.section5_generic_normalized hSC haL htL R
  refine ⟨v, w, fun c => ?_, hi, hg, hp, hc⟩
  obtain ⟨Qk, Pk, cc, β, hQ, hP, hβ, _, hJ, hu, ha⟩ := hclasses c
  exact ⟨Qk, Pk, cc, β, hQ, hP, hβ, hJ, hu, ha⟩


end EqFamily

end LambertSchanuel

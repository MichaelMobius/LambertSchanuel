import LambertSchanuel.TheoremAFull
import LambertSchanuel.TheoremE

/-! # Corollaries 4.6 and 4.7, from Schanuel and Theorem F

## Corollary 4.7 (Marker's curves `P(X) Y - a`)

For `P` nonconstant with algebraic coefficients and `a ∈ k^×`, the distinct nonzero solutions
of `P(z) e^z = a` are algebraically independent over `L`.

Here `Q = X`, so `t_j = z_j`. Theorem A(a) puts every nonzero solution outside `L`;
Theorem A(b) (F(i) plus Hermite–Lindemann) shows that `j ≈ l` forces `z_j = z_l`; so distinct
solutions are pairwise inequivalent, and F(ii) gives algebraic independence. -/
namespace LambertSchanuel

open Polynomial

/-- The family of solutions of `P(z) e^z = a`. -/
noncomputable def markerFamily {n : ℕ} (P : ℂ[X]) (hP : 0 < P.natDegree)
    (hPalg : ∀ i, IsAlgebraic ℚ (P.coeff i)) (a : ℂ) (ha0 : a ≠ 0) (z : Fin n → ℂ)
    (hz : ∀ j, P.eval (z j) * Complex.exp (z j) = a) : EqFamily n where
  P := fun _ => P
  Q := fun _ => X
  a := fun _ => a
  z := z
  P_deg := fun _ => hP
  Q_deg := fun _ => by simp
  P_alg := fun _ => hPalg
  Q_alg := fun _ i => by
    rw [coeff_X]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  a_ne := fun _ => ha0
  eqn := fun j => by simpa using hz j

/-- **Corollary 4.7** from Schanuel and Theorem F. -/
theorem marker_independence (hSC : SchanuelConjecture)
    (hclass : ∀ (n : ℕ) (E : EqFamily n), E.ClassificationGoal) {n : ℕ} (P : ℂ[X])
    (hP : 0 < P.natDegree) (hPalg : ∀ i, IsAlgebraic ℚ (P.coeff i)) {a : ℂ}
    (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0) (z : Fin n → ℂ) (hinj : Function.Injective z)
    (hz0 : ∀ j, z j ≠ 0) (hz : ∀ j, P.eval (z j) * Complex.exp (z j) = a) :
    AlgebraicIndependent L z := by
  let E := markerFamily P hP hPalg a ha0 z hz
  have ht : ∀ j, E.t j = z j := fun j => by simp [E, markerFamily, EqFamily.t]
  have hnot := algebraicData_not_mem_L hSC E (fun _ => ha) (fun j => by rw [ht]; exact hz0 j)
  have hF := hclass n E (fun _ => algebraic_mem_L ha) (fun j => (hnot j).1)
  have hd : ∀ i j : Fin n, i ≠ j → ¬ E.approx i j := by
    intro i j hij happ
    have hs := (approx_iff_s_eq (hermiteLindemann_of_schanuel hSC) E (fun _ => ha) hF.1 i j).mp
      happ
    have hδ : (E.δ i : ℂ) ≠ 0 := by exact_mod_cast E.delta_ne i
    have hδij : E.δ i = E.δ j := rfl
    have htij : E.t i = E.t j := by
      rw [t_eq_delta_mul_s E i, t_eq_delta_mul_s E j, hs, hδij]
    rw [ht, ht] at htij
    exact hij (hinj htij)
  let R : E.Representatives n :=
    { cls := id
      rep := id
      section_cls := fun _ => rfl
      covers := fun j => E.approx_refl j
      distinct := hd }
  have hAI := (hF.2.2.1 n R).2.2.1
  simpa [E, R, markerFamily, Function.comp_def] using hAI

/-! ## Corollary 4.6: one equation, `trdeg = #{g(z_j)}`

For transcendental solutions of one equation `P(z) e^{Q(z)} = a` with `a ∈ k^×`, Theorem A(b)
identifies `≈` with equality of `s`, Proposition E identifies equality of `s` with equality
of `g`, and F(ii) counts the classes. -/

/-- Classes given by the fibres of a function yield an exhaustive system of representatives. -/
theorem exists_representatives {n : ℕ} (E : EqFamily n) (φ : Fin n → ℂ)
    (h : ∀ i j, E.approx i j ↔ φ i = φ j) :
    Nonempty (E.Representatives (Finset.univ.image φ).card) := by
  classical
  set S := Finset.univ.image φ
  let e : S ≃ Fin S.card := S.equivFin
  have hmem : ∀ j, φ j ∈ S := fun j => Finset.mem_image_of_mem φ (Finset.mem_univ j)
  have hrep : ∀ c : Fin S.card, ∃ j, φ j = (e.symm c : ℂ) := by
    intro c
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (e.symm c).2
    exact ⟨j, hj⟩
  choose rep hrep using hrep
  let cls : Fin n → Fin S.card := fun j => e ⟨φ j, hmem j⟩
  have hφcls : ∀ j, φ (rep (cls j)) = φ j := by
    intro j
    rw [hrep]
    simp [cls]
  refine ⟨{ cls := cls, rep := rep, section_cls := ?_, covers := ?_, distinct := ?_ }⟩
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

/-- The equation `P(z) e^{Q(z)} = a` over `k`, as an `EqFamily`. -/
noncomputable def oneEquationFamily {n : ℕ} (P Q : Polynomial k) (hP : 0 < P.natDegree)
    (hQ : 0 < Q.natDegree) (a : k) (ha0 : a ≠ 0) (z : Fin n → ℂ)
    (hz : ∀ j, (P.map (algebraMap k ℂ)).eval (z j) *
      Complex.exp ((Q.map (algebraMap k ℂ)).eval (z j)) = a) : EqFamily n where
  P := fun _ => P.map (algebraMap k ℂ)
  Q := fun _ => Q.map (algebraMap k ℂ)
  a := fun _ => a
  z := z
  P_deg := fun _ => by rw [natDegree_map]; exact hP
  Q_deg := fun _ => by rw [natDegree_map]; exact hQ
  P_alg := fun _ i => by rw [coeff_map]; exact mem_algebraicClosure_iff.mp (P.coeff i).2
  Q_alg := fun _ i => by rw [coeff_map]; exact mem_algebraicClosure_iff.mp (Q.coeff i).2
  a_ne := fun _ => by exact_mod_cast ha0
  eqn := hz

/-- **Corollary 4.6** from Schanuel and Theorem F: for transcendental solutions of one
equation with `a ∈ k^×` and `k(P, Q) = k(g)`, `trdeg_L L(z) = #{g(z_j)}`. -/
theorem trdeg_eq_card_generator_values (hSC : SchanuelConjecture)
    (hclass : ∀ (n : ℕ) (E : EqFamily n), E.ClassificationGoal) (P Q : Polynomial k)
    (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree) {g : Polynomial k}
    (hg : fieldPQ P Q = IntermediateField.adjoin k {algebraMap (Polynomial k) (RatFunc k) g})
    (a : k) (ha0 : a ≠ 0) {n : ℕ} (z : Fin n → ℂ) (htr : ∀ j, ¬ IsAlgebraic ℚ (z j))
    (hz : ∀ j, (P.map (algebraMap k ℂ)).eval (z j) *
      Complex.exp ((Q.map (algebraMap k ℂ)).eval (z j)) = a) :
    Algebra.trdeg L (IntermediateField.adjoin L (Set.range z)) =
      ((Finset.univ.image fun j => (g.map (algebraMap k ℂ)).eval (z j)).card : Cardinal) := by
  let E := oneEquationFamily P Q hP hQ a ha0 z hz
  have ha : ∀ j, IsAlgebraic ℚ (E.a j) := fun _ => mem_algebraicClosure_iff.mp a.2
  have ht : ∀ j, E.t j ≠ 0 := by
    intro j h0
    apply htr j
    have hQ0 : Q ≠ 0 := ne_zero_of_natDegree_gt hQ
    have hk : IsAlgebraic k (z j) := ⟨Q, hQ0, by
      rw [aeval_eq_eval_map]
      exact h0⟩
    exact hk.restrictScalars ℚ
  have hnot := algebraicData_not_mem_L hSC E ha ht
  have hF := hclass n E (fun j => algebraic_mem_L (ha j)) (fun j => (hnot j).1)
  have hδ : ∀ j, (E.δ j : ℂ) = (P.natDegree : ℂ) / Q.natDegree := by
    intro j
    simp [E, oneEquationFamily, EqFamily.δ, natDegree_map]
  have happrox : ∀ i j, E.approx i j ↔
      (g.map (algebraMap k ℂ)).eval (z i) = (g.map (algebraMap k ℂ)).eval (z j) := by
    intro i j
    rw [approx_iff_s_eq (hermiteLindemann_of_schanuel hSC) E ha hF.1 i j,
      EqFamily.s, EqFamily.s, hδ, hδ]
    exact propositionE_poly P Q hP hQ hg a (htr i) (htr j) (hz i) (hz j)
  obtain ⟨R⟩ := exists_representatives E _ happrox
  exact (hF.2.2.1 _ R).2.1

/-- **Corollary 4.6, coprime case**: if `gcd(deg P, deg Q) = 1`, distinct transcendental
solutions are algebraically independent over `L`. -/
theorem independence_coprime (hSC : SchanuelConjecture)
    (hclass : ∀ (n : ℕ) (E : EqFamily n), E.ClassificationGoal) (P Q : Polynomial k)
    (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree) (hcop : Nat.Coprime P.natDegree Q.natDegree)
    (a : k) (ha0 : a ≠ 0) {n : ℕ} (z : Fin n → ℂ) (hinj : Function.Injective z)
    (htr : ∀ j, ¬ IsAlgebraic ℚ (z j))
    (hz : ∀ j, (P.map (algebraMap k ℂ)).eval (z j) *
      Complex.exp ((Q.map (algebraMap k ℂ)).eval (z j)) = a) :
    AlgebraicIndependent L z := by
  let E := oneEquationFamily P Q hP hQ a ha0 z hz
  have ha : ∀ j, IsAlgebraic ℚ (E.a j) := fun _ => mem_algebraicClosure_iff.mp a.2
  have ht : ∀ j, E.t j ≠ 0 := by
    intro j h0
    apply htr j
    have hQ0 : Q ≠ 0 := ne_zero_of_natDegree_gt hQ
    have hk : IsAlgebraic k (z j) := ⟨Q, hQ0, by
      rw [aeval_eq_eval_map]
      exact h0⟩
    exact hk.restrictScalars ℚ
  have hnot := algebraicData_not_mem_L hSC E ha ht
  have hF := hclass n E (fun j => algebraic_mem_L (ha j)) (fun j => (hnot j).1)
  have hδ : ∀ j, (E.δ j : ℂ) = (P.natDegree : ℂ) / Q.natDegree := by
    intro j
    simp [E, oneEquationFamily, EqFamily.δ, natDegree_map]
  have hd : ∀ i j : Fin n, i ≠ j → ¬ E.approx i j := by
    intro i j hij happ
    rw [approx_iff_s_eq (hermiteLindemann_of_schanuel hSC) E ha hF.1 i j,
      EqFamily.s, EqFamily.s, hδ, hδ] at happ
    exact hij (hinj (no_self_collision_coprime P Q hP hQ hcop a (htr i) (htr j) (hz i) (hz j)
      happ))
  let R : E.Representatives n :=
    { cls := id
      rep := id
      section_cls := fun _ => rfl
      covers := fun j => E.approx_refl j
      distinct := hd }
  have hAI := (hF.2.2.1 n R).2.2.1
  simpa [E, R, oneEquationFamily, Function.comp_def] using hAI

end LambertSchanuel

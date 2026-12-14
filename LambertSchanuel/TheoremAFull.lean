import LambertSchanuel.TheoremA
import LambertSchanuel.TheoremD
import LambertSchanuel.Targets

/-! # Theorem A in full, from Schanuel and Theorem F

`AlgebraicDataGoal` (all three parts of Theorem A) follows from `SchanuelConjecture` and
`EqFamily.ClassificationGoal` (Theorem F):

* (a) is `algebraicData_not_mem_L` (Lemma 2.4 with `n = 0`), already proved from Schanuel;
* (b) `j ≈ l ⇒ s_j = s_l`: F(i) gives `c = t_j - v t_l` algebraic and
  `a_j^D a_l^{-m} e^{-Dc}` algebraic, so `e^{-Dc}` is algebraic; Hermite–Lindemann (derived
  from Schanuel) forces `c = 0`;
* (c) the rank statement is F(ii).

When Theorem F is proved, `algebraicDataGoal_of_schanuel_of_classification` closes Theorem A. -/
namespace LambertSchanuel

open EqFamily

theorem t_eq_delta_mul_s {n : ℕ} (E : EqFamily n) (j : Fin n) :
    E.t j = (E.δ j : ℂ) * E.s j := by
  have h : (E.δ j : ℂ) ≠ 0 := by exact_mod_cast E.delta_ne j
  rw [EqFamily.s, mul_div_cancel₀ _ h]

/-- Theorem A(b), from F(i) and Hermite–Lindemann. -/
theorem approx_iff_s_eq (hHL : HermiteLindemann) {n : ℕ} (E : EqFamily n)
    (ha : ∀ j, IsAlgebraic ℚ (E.a j)) (hpair : E.PairwiseGoal) (j l : Fin n) :
    E.approx j l ↔ E.s j = E.s l := by
  constructor
  · intro happrox
    have hδj : (E.δ j : ℂ) ≠ 0 := by exact_mod_cast E.delta_ne j
    have hδl : (E.δ l : ℂ) ≠ 0 := by exact_mod_cast E.delta_ne l
    set v : ℚ := E.δ j / E.δ l with hv_def
    have hv0 : v ≠ 0 := div_ne_zero (E.delta_ne j) (E.delta_ne l)
    have hc : E.t j - (v : ℂ) * E.t l = (E.δ j : ℂ) * (E.s j - E.s l) := by
      rw [t_eq_delta_mul_s E j, t_eq_delta_mul_s E l, hv_def]
      push_cast
      field_simp
    have hck : E.t j - (v : ℂ) * E.t l ∈ k := by
      rw [hc]
      exact k.mul_mem (k.algebraMap_mem (E.δ j)) happrox
    obtain ⟨-, hcalg, -, hA⟩ := hpair j l v hv0 (k_le_L hck)
    -- exponents `D = deg Q_j deg P_l`, `m = deg P_j deg Q_l`
    have hPj := E.P_deg j
    have hQj := E.Q_deg j
    have hPl := E.P_deg l
    have hQl := E.Q_deg l
    set D : ℕ := (E.Q j).natDegree * (E.P l).natDegree
    set m : ℤ := (((E.P j).natDegree * (E.Q l).natDegree : ℕ) : ℤ)
    have hD : 0 < D := Nat.mul_pos hQj hPl
    have hm : (m : ℚ) = (D : ℚ) * v := by
      simp only [m, D, hv_def, EqFamily.δ]
      push_cast
      field_simp
    obtain ⟨hAalg, hA0⟩ := hA D m hD hm
    set c := E.t j - (v : ℂ) * E.t l
    have hak : ∀ i, E.a i ∈ k := fun i => mem_algebraicClosure_iff.mpr (ha i)
    have hden : E.a j ^ D * E.a l ^ (-m) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (E.a_ne j)) (zpow_ne_zero _ (E.a_ne l))
    have hexp : Complex.exp (-(D : ℂ) * c) ∈ k := by
      have he : Complex.exp (-(D : ℂ) * c) =
          (E.a j ^ D * E.a l ^ (-m) * Complex.exp (-(D : ℂ) * c)) /
            (E.a j ^ D * E.a l ^ (-m)) := by
        rw [mul_comm (E.a j ^ D * E.a l ^ (-m)), mul_div_assoc, div_self hden, mul_one]
      rw [he]
      exact k.div_mem (mem_algebraicClosure_iff.mpr hAalg)
        (k.mul_mem (pow_mem (hak j) _) (zpow_mem (hak l) _))
    by_cases hc0 : c = 0
    · have : (E.δ j : ℂ) * (E.s j - E.s l) = 0 := hc ▸ hc0
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hδj)
    · exfalso
      have hDc0 : -(D : ℂ) * c ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hD.ne')) hc0
      have hDcalg : IsAlgebraic ℚ (-(D : ℂ) * c) :=
        ((isAlgebraic_natCast D).neg).mul hcalg
      exact hHL _ hDc0 hDcalg (mem_algebraicClosure_iff.mp hexp)
  · intro h
    show E.s j - E.s l ∈ k
    rw [h, sub_self]
    exact k.zero_mem

/-- **Theorem A** (all three parts), from Schanuel and Theorem F. -/
theorem algebraicDataGoal_of_schanuel_of_classification (hSC : SchanuelConjecture)
    (hF : ∀ (n : ℕ) (E : EqFamily n), E.ClassificationGoal) : AlgebraicDataGoal := by
  intro n E ha ht
  have hnot := algebraicData_not_mem_L hSC E ha ht
  have hcls := hF n E (fun j => algebraic_mem_L (ha j)) (fun j => (hnot j).1)
  refine ⟨hnot, approx_iff_s_eq (hermiteLindemann_of_schanuel hSC) E ha hcls.1, ?_⟩
  intro r R
  exact (hcls.2.2.1 r R).2.1

end LambertSchanuel

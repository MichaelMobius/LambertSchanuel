import LambertSchanuel.ClassificationPrelim

/-! Theorem F(iii) follows from the independence assertion of F(ii).
The algebraic shifts are supplied by the defining equivalence relation,
rather than by assuming the pairwise classification theorem. -/
namespace LambertSchanuel
open scoped BigOperators
namespace EqFamily
variable {n : ℕ} (E : EqFamily n)

/-- An exhaustive system of representatives gives the algebraic shifts. -/
theorem exists_class_shifts {r : ℕ} (R : E.Representatives r) :
    ∃ c : Fin n → ℂ, (∀ j, IsAlgebraic ℚ (c j)) ∧
      ∀ j, E.t j = (E.δ j : ℂ) * E.s (R.rep (R.cls j)) + c j := by
  let c : Fin n → ℂ := fun j =>
    E.t j - (E.δ j : ℂ) * E.s (R.rep (R.cls j))
  refine ⟨c, ?_, ?_⟩
  · intro j
    have hc := (E.approx_iff_shift j (R.rep (R.cls j))).mp (R.covers j)
    change IsAlgebraic ℚ (E.t j - (E.δ j : ℂ) * E.s (R.rep (R.cls j)))
    simpa only [s, Rat.cast_div, mul_div_assoc, div_mul_eq_mul_div] using hc
  · intro j
    dsimp [c]
    ring

/-- Normalization by nonzero rational degrees preserves independence modulo L. -/
theorem normalized_representatives_independent {r : ℕ} (R : E.Representatives r)
    (ht : LinearIndependent ℚ (Lsub.mkQ ∘ E.t ∘ R.rep)) :
    LinearIndependent ℚ (Lsub.mkQ ∘ E.s ∘ R.rep) := by
  let w : Fin r → ℚˣ := fun i =>
    (Units.mk0 (E.δ (R.rep i)) (E.delta_ne (R.rep i)))⁻¹
  have hh := ht.units_smul w
  have he : w • (Lsub.mkQ ∘ E.t ∘ R.rep) =
      Lsub.mkQ ∘ E.s ∘ R.rep := by
    funext i
    change (w i : ℚ) • Lsub.mkQ (E.t (R.rep i)) =
      Lsub.mkQ (E.s (R.rep i))
    rw [← map_smul]
    congr 1
    simp [w, s, Algebra.smul_def, div_eq_mul_inv, mul_comm]
  rw [he] at hh
  exact hh

/-- Full F(iii) as stated in Targets, conditional only on the independence
of the representatives that is the substantive part of F(ii). -/
theorem allLinear_of_representatives_independent
    (hi : ∀ (r : ℕ) (R : E.Representatives r),
      LinearIndependent ℚ (Lsub.mkQ ∘ E.t ∘ R.rep)) :
    E.AllLinearGoal := by
  intro r R
  obtain ⟨c, hc, ht⟩ := E.exists_class_shifts R
  refine ⟨c, hc, ht, ?_⟩
  intro q
  let B : Fin r → ℚ := fun d =>
    ∑ j ∈ Finset.univ.filter (fun j => R.cls j = d), q j * E.δ j
  have hs := E.normalized_representatives_independent R (hi r R)
  have hcL : ∀ j, c j ∈ Lsub := fun j => algebraic_mem_L (hc j)
  have ht' : ∀ j, E.t j = E.δ j • (E.s ∘ R.rep) (R.cls j) + c j := by
    intro j
    simpa [Algebra.smul_def] using ht j
  have hiff := class_coefficients_iff R.cls E.t (E.s ∘ R.rep) c E.δ q
    hs hcL ht'
  have hiff' : (∑ j, (q j : ℂ) * E.t j) ∈ L ↔ ∀ d, B d = 0 := by
    change (∑ j, (algebraMap ℚ ℂ) (q j) * E.t j) ∈ Lsub ↔
      ∀ d, (∑ j ∈ Finset.univ.filter (fun j => R.cls j = d), q j * E.δ j) = 0
    simpa only [Algebra.smul_def] using hiff
  have hsum : (∑ j, (q j : ℂ) * E.t j) =
      (∑ d : Fin r, (B d : ℂ) * E.s (R.rep d)) +
        ∑ j, (q j : ℂ) * c j := by
    calc
      _ = (∑ j, ((q j * E.δ j : ℚ) : ℂ) * E.s (R.rep (R.cls j))) +
          ∑ j, (q j : ℂ) * c j := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [ht j, Rat.cast_mul]
        ring
      _ = _ := by
        congr 1
        rw [sum_by_class R.cls]
        apply Finset.sum_congr rfl
        intro d _
        simp only [B, Rat.cast_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        rw [(Finset.mem_filter.mp hj).2]
  have hshift (hq : (∑ j, (q j : ℂ) * E.t j) ∈ L) :
      (∑ j, (q j : ℂ) * E.t j) = ∑ j, (q j : ℂ) * c j := by
    have hz := hiff'.mp hq
    simpa [hz] using hsum
  refine ⟨hiff', hshift, ?_⟩
  intro hq
  rw [hshift hq]
  apply mem_algebraicClosure_iff.mp
  apply k.sum_mem
  intro j _
  exact k.mul_mem (k.algebraMap_mem (q j)) (mem_algebraicClosure_iff.mpr (hc j))

end EqFamily
end LambertSchanuel

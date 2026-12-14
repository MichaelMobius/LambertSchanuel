import LambertSchanuel.Targets

/-! Candidate proof scripts, written without proof placeholders. They must be
compiled against the pinned Mathlib before they can be called verified. -/
namespace LambertSchanuel
open scoped BigOperators

namespace EqFamily
variable {n : ℕ} (E : EqFamily n)

/-- The normalized relation is exactly the relation used in the paper. -/
theorem approx_iff_shift (j l : Fin n) :
    E.approx j l ↔ IsAlgebraic ℚ (E.t j - ((E.δ j / E.δ l : ℚ) : ℂ) * E.t l) := by
  have hj : (E.δ j : ℂ) ≠ 0 := by exact_mod_cast E.delta_ne j
  have hl : (E.δ l : ℂ) ≠ 0 := by exact_mod_cast E.delta_ne l
  have hmem : (E.δ j : ℂ) ∈ k := k.algebraMap_mem (E.δ j)
  have heq : (E.δ j : ℂ) * (E.s j - E.s l) =
      E.t j - ((E.δ j / E.δ l : ℚ) : ℂ) * E.t l := by
    simp only [s, Rat.cast_div]
    field_simp [hj, hl] <;> ring
  rw [← mem_algebraicClosure_iff, ← heq]
  change E.s j - E.s l ∈ k ↔ (E.δ j : ℂ) * (E.s j - E.s l) ∈ k
  constructor
  · intro h
    exact k.mul_mem hmem h
  · intro h
    have hh := k.div_mem h hmem
    have he : ((E.δ j : ℂ) * (E.s j - E.s l)) / (E.δ j : ℂ) = E.s j - E.s l := by
      field_simp [hj]
    rwa [he] at hh

end EqFamily

/-- The elementary inclusion in Theorem C holds for every tuple, without SC.
    The nontrivial direction is the reverse inclusion. -/
theorem relationIdeal_map_le {n : ℕ} (z : Fin n → ℂ) :
    Ideal.map (MvPolynomial.map kToL) (relationIdeal k z) ≤ relationIdeal L z := by
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  change MvPolynomial.eval₂Hom (algebraMap (↥L) ℂ) z
      (MvPolynomial.map kToL p) = 0
  rw [MvPolynomial.eval₂Hom_map_hom]
  have hc : (algebraMap (↥L) ℂ).comp kToL = algebraMap (↥k) ℂ := by
    ext x
    rfl
  rw [hc]
  exact hp

/-- The only combinatorial manipulation needed to group coefficients by classes. -/
theorem sum_by_class {n r : ℕ} {M : Type*} [AddCommMonoid M]
    (cls : Fin n → Fin r) (f : Fin n → M) :
    (∑ j, f j) = ∑ d : Fin r, ∑ j ∈ Finset.univ.filter (fun j => cls j = d), f j := by
  classical
  calc
    (∑ j, f j) = ∑ j : Fin n, ∑ d : Fin r, if d = cls j then f j else 0 := by
      simp
    _ = ∑ d : Fin r, ∑ j : Fin n, if d = cls j then f j else 0 := Finset.sum_comm
    _ = ∑ d : Fin r, ∑ j ∈ Finset.univ.filter (fun j => cls j = d), f j := by
      simp only [Finset.sum_filter, eq_comm]

/-- Linear-algebraic part of F(iii), after classification has supplied a
    decomposition into independent normalized representatives plus shifts.
    This proof does not assume the conclusion of F(iii). -/
theorem class_coefficients_iff {n r : ℕ} (cls : Fin n → Fin r)
    (t : Fin n → ℂ) (s : Fin r → ℂ) (c : Fin n → ℂ)
    (d q : Fin n → ℚ)
    (hs : LinearIndependent ℚ (Lsub.mkQ ∘ s))
    (hc : ∀ j, c j ∈ Lsub)
    (ht : ∀ j, t j = d j • s (cls j) + c j) :
    (∑ j, q j • t j) ∈ Lsub ↔
      ∀ a : Fin r, (∑ j ∈ Finset.univ.filter (fun j => cls j = a), q j * d j) = 0 := by
  classical
  let B : Fin r → ℚ := fun a => ∑ j ∈ Finset.univ.filter (fun j => cls j = a), q j * d j
  have hcz (j : Fin n) : Lsub.mkQ (c j) = 0 := by
    apply LinearMap.mem_ker.mp
    simpa only [Submodule.ker_mkQ] using hc j
  have hsum : Lsub.mkQ (∑ j, q j • t j) =
      ∑ a : Fin r, B a • Lsub.mkQ (s a) := by
    calc
      _ = ∑ j : Fin n, (q j * d j) • Lsub.mkQ (s (cls j)) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp [ht j, hcz j, smul_add, smul_smul]
      _ = ∑ a : Fin r, B a • Lsub.mkQ (s a) := by
        rw [sum_by_class cls]
        apply Finset.sum_congr rfl
        intro a _
        simp only [B, Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro j hj
        rw [(Finset.mem_filter.mp hj).2]
  have hmem : (∑ j, q j • t j) ∈ Lsub ↔ Lsub.mkQ (∑ j, q j • t j) = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  rw [hmem, hsum]
  change (∑ a : Fin r, B a • (Lsub.mkQ ∘ s) a) = 0 ↔ ∀ a, B a = 0
  constructor
  · exact (Fintype.linearIndependent_iff.mp hs) B
  · intro h
    simp [h]

end LambertSchanuel

import LambertSchanuel.Schanuel

namespace LambertSchanuel

/-- Relative algebraic closure, exponential closure and closure under all logarithms. -/
structure IsExpLogClosed (K : IntermediateField ℚ ℂ) : Prop where
  alg_closed : ∀ x : ℂ, IsAlgebraic K x → x ∈ K
  exp_mem : ∀ x ∈ K, Complex.exp x ∈ K
  log_mem : ∀ y : ℂ, Complex.exp y ∈ K → y ∈ K

noncomputable def L : IntermediateField ℚ ℂ := sInf {K | IsExpLogClosed K}
noncomputable def k : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ
noncomputable def Lsub : Submodule ℚ ℂ := L.toSubalgebra.toSubmodule

theorem mem_L_iff (x : ℂ) : x ∈ L ↔ ∀ K : IntermediateField ℚ ℂ,
    IsExpLogClosed K → x ∈ K := by
  change x ∈ sInf {K : IntermediateField ℚ ℂ | IsExpLogClosed K} ↔ _
  exact IntermediateField.mem_sInf

theorem L_le_of_closed {K : IntermediateField ℚ ℂ} (hK : IsExpLogClosed K) : L ≤ K := by
  intro x hx
  exact (mem_L_iff x).mp hx K hK

/-- Candidate proof of closure under intersection; no extra assumptions. -/
theorem L_isExpLogClosed : IsExpLogClosed L := by
  constructor
  · intro x hx
    apply (mem_L_iff x).mpr
    intro K hK
    have hle : L.toSubalgebra ≤ K.toSubalgebra := L_le_of_closed hK
    exact hK.alg_closed x (IsAlgebraic.tower_top_of_subalgebra_le hle hx)
  · intro x hx
    apply (mem_L_iff (Complex.exp x)).mpr
    intro K hK
    exact hK.exp_mem x ((mem_L_iff x).mp hx K hK)
  · intro y hy
    apply (mem_L_iff y).mpr
    intro K hK
    exact hK.log_mem y ((mem_L_iff (Complex.exp y)).mp hy K hK)

theorem algebraic_mem_L {x : ℂ} (hx : IsAlgebraic ℚ x) : x ∈ L := by
  apply L_isExpLogClosed.alg_closed x
  exact IsAlgebraic.extendScalars (algebraMap ℚ (↥L)).injective hx

theorem k_le_L : k ≤ L := by
  intro x hx
  exact algebraic_mem_L (mem_algebraicClosure_iff.mp hx)

theorem log_nat_mem_L (N : ℕ) (hN : N ≠ 0) : Complex.log (N : ℂ) ∈ L := by
  apply L_isExpLogClosed.log_mem
  rw [Complex.exp_log (by exact_mod_cast hN)]
  exact L.natCast_mem N

end LambertSchanuel

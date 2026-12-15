import LambertSchanuel.UniqueComponent
import LambertSchanuel.FPairwise
import LambertSchanuel.TheoremAFull

/-! # §5: the curves `Z_c` for the data of the article

For a class with representative `j₀`, the article normalizes the data:
`m_j = D δ_j ∈ ℤ_{>0}`, `v = t_{j₀}/m_{j₀}`, `t_j = m_j v + c_j` with `c_j ∈ k`,
`A_j = a_j e^{-c_j}`, `b ∈ 𝕃` with `b^{m_{j₀}} = A_{j₀}`, and `β_j = A_j / b^{m_j}`.
`class_data` proves that `c_j, β_j ∈ k` (the latter through Theorem 1.2(i)), and that
`γ_c = ((z_j), v, e^v / b)` is a point of
`Γ_c = {Q_j(x_j) = m_j v + c_j, P_j(x_j) y^{m_j} = β_j}`.
`section5_component` then applies `unique_component` and `curve_point`: `γ_c` lies on a unique
irreducible component `Z_c` of `Γ_c`, defined over `k`, and `Z_c` is a curve.

Only `a_j ∈ 𝕃` and `t_j ∉ 𝕃` are used; Theorem 1.2(i) holds under these hypotheses alone in the
formalization (`EqFamily.pairwiseGoal`). -/
namespace LambertSchanuel

open Polynomial

/-- A complex polynomial with algebraic coefficients comes from `k[X]`. -/
theorem exists_lift_k (p : ℂ[X]) (hp : ∀ i, IsAlgebraic ℚ (p.coeff i)) :
    ∃ q : Polynomial k, q.map (algebraMap k ℂ) = p := by
  have : p ∈ Polynomial.lifts (algebraMap k ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨p.coeff i, mem_algebraicClosure_iff.mpr (hp i)⟩, rfl⟩
  exact Polynomial.mem_lifts _ |>.mp this

theorem not_isAlgebraic_k_of_not_mem_L {x : ℂ} (hx : x ∉ L) : Transcendental k x := by
  intro h
  exact hx (k_le_L (mem_algebraicClosure_iff.mpr (h.restrictScalars ℚ)))

namespace EqFamily

variable {n : ℕ} (E : EqFamily n)

/-- A common denominator: `D = ∏_l deg Q_l`. -/
noncomputable def Dc : ℕ := ∏ l, (E.Q l).natDegree

/-- `m_j = D δ_j`. -/
noncomputable def mc (j : Fin n) : ℕ := (E.P j).natDegree * (E.Dc / (E.Q j).natDegree)

theorem mc_cast (j : Fin n) : (E.mc j : ℚ) = (E.Dc : ℚ) * E.δ j := by
  have hdvd : (E.Q j).natDegree ∣ E.Dc := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hq : ((E.Q j).natDegree : ℚ) ≠ 0 := by exact_mod_cast (E.Q_deg j).ne'
  rw [mc, Nat.cast_mul, Nat.cast_div hdvd hq, δ]
  field_simp

theorem Dc_pos : 0 < E.Dc := Finset.prod_pos fun l _ => E.Q_deg l

theorem mc_pos (j : Fin n) : 0 < E.mc j := by
  have h : (0 : ℚ) < E.mc j := by
    rw [mc_cast]
    exact mul_pos (by exact_mod_cast E.Dc_pos) (E.delta_pos j)
  exact_mod_cast h

/-- **§5, normalization of a class.** -/
theorem class_data_normalized (haL : ∀ j, E.a j ∈ L) (htL : ∀ j, E.t j ∉ L) (j₀ : Fin n) :
    ∃ v b : ℂ, v ∉ L ∧ b ∈ L ∧ b ≠ 0 ∧
      v = E.t j₀ / (E.mc j₀ : ℂ) ∧ b ^ E.mc j₀ = E.a j₀ ∧ ∀ j, E.approx j j₀ →
      (∃ c : k, E.t j = (E.mc j : ℂ) * v + c) ∧
      (∃ β : k, β ≠ 0 ∧
        (E.P j).eval (E.z j) * (Complex.exp v / b) ^ E.mc j = β) := by
  classical
  have hm0 : (E.mc j₀ : ℂ) ≠ 0 := by exact_mod_cast (E.mc_pos j₀).ne'
  set v := E.t j₀ / (E.mc j₀ : ℂ) with hvdef
  have hvL : v ∉ L := by
    intro h
    apply htL j₀
    have : E.t j₀ = (E.mc j₀ : ℂ) * v := by rw [hvdef]; field_simp
    rw [this]
    exact L.mul_mem (L.natCast_mem _) h
  -- `b` with `b^{m_{j₀}} = a_{j₀}`
  set b := E.a j₀ ^ ((E.mc j₀ : ℂ)⁻¹) with hbdef
  have hbpow : b ^ E.mc j₀ = E.a j₀ := Complex.cpow_nat_inv_pow _ (E.mc_pos j₀).ne'
  have hb0 : b ≠ 0 := by
    intro h; rw [h, zero_pow (E.mc_pos j₀).ne'] at hbpow; exact E.a_ne j₀ hbpow.symm
  have hbL : b ∈ L := by
    apply L_isExpLogClosed.alg_closed
    refine ⟨X ^ E.mc j₀ - C ⟨E.a j₀, haL j₀⟩, ?_, ?_⟩
    · exact X_pow_sub_C_ne_zero (E.mc_pos j₀) _
    · simp [hbpow]
  refine ⟨v, b, hvL, hbL, hb0, rfl, hbpow, fun j hj => ?_⟩
  -- the shift `c_j = δ_j (s_j - s_{j₀}) ∈ k`
  have hδj : (E.δ j : ℂ) ≠ 0 := by exact_mod_cast E.delta_ne j
  have hδ0 : (E.δ j₀ : ℂ) ≠ 0 := by exact_mod_cast E.delta_ne j₀
  have hDc : (E.Dc : ℂ) ≠ 0 := by exact_mod_cast E.Dc_pos.ne'
  have hmc : ∀ i, (E.mc i : ℂ) = (E.Dc : ℂ) * (E.δ i : ℂ) := fun i => by
    exact_mod_cast E.mc_cast i
  have hmv : (E.mc j : ℂ) * v = (E.δ j : ℂ) * E.s j₀ := by
    rw [hvdef, hmc, hmc, t_eq_delta_mul_s E j₀]
    field_simp
  set cj := E.t j - (E.mc j : ℂ) * v with hcjdef
  have hcj_eq : cj = (E.δ j : ℂ) * (E.s j - E.s j₀) := by
    rw [hcjdef, hmv, t_eq_delta_mul_s E j]; ring
  have hcjk : cj ∈ k := by
    rw [hcj_eq]
    exact k.mul_mem (SubfieldClass.ratCast_mem k _) hj
  refine ⟨⟨⟨cj, hcjk⟩, by simp [hcjdef]⟩, ?_⟩
  -- Theorem 1.2(i) for the pair `(j, j₀)` with `D' = m_{j₀}`
  set w : ℚ := E.δ j / E.δ j₀ with hwdef
  have hw0 : w ≠ 0 := div_ne_zero (E.delta_ne j) (E.delta_ne j₀)
  have hcw : E.t j - (w : ℂ) * E.t j₀ = cj := by
    rw [hcj_eq, t_eq_delta_mul_s E j, t_eq_delta_mul_s E j₀, hwdef]
    push_cast
    field_simp
  have hF := E.pairwiseGoal haL htL j j₀ w hw0 (by rw [hcw]; exact k_le_L hcjk)
  simp only at hF
  obtain ⟨_, _, _, hA⟩ := hF
  have hmw : ((E.mc j : ℤ) : ℚ) = ((E.mc j₀ : ℕ) : ℚ) * w := by
    push_cast
    rw [E.mc_cast, E.mc_cast, hwdef]
    field_simp [E.delta_ne j₀]
  obtain ⟨hAalg, _⟩ := hA (E.mc j₀) (E.mc j) (E.mc_pos j₀) hmw
  rw [hcw] at hAalg
  -- `β_j = a_j e^{-c_j} / b^{m_j}` and `β_j^{m_{j₀}} = A`
  set β := E.a j * Complex.exp (-cj) / b ^ E.mc j with hβdef
  have hβpow : β ^ E.mc j₀ =
      E.a j ^ E.mc j₀ * E.a j₀ ^ (-(E.mc j : ℤ)) * Complex.exp (-(E.mc j₀ : ℂ) * cj) := by
    rw [hβdef, div_pow, mul_pow, ← Complex.exp_nat_mul, ← pow_mul, mul_comm (E.mc j) (E.mc j₀),
      pow_mul, hbpow, zpow_neg, zpow_natCast,
      show (E.mc j₀ : ℂ) * -cj = -(E.mc j₀ : ℂ) * cj by ring]
    ring
  have hβ0 : β ≠ 0 := by
    rw [hβdef]
    exact div_ne_zero (mul_ne_zero (E.a_ne j) (Complex.exp_ne_zero _)) (pow_ne_zero _ hb0)
  have hβalg : IsAlgebraic ℚ β := by
    refine IsAlgebraic.of_pow (E.mc_pos j₀) ?_
    rw [hβpow]
    exact hAalg
  refine ⟨⟨β, mem_algebraicClosure_iff.mpr hβalg⟩, fun h => hβ0 (by
    simpa using congrArg Subtype.val h), ?_⟩
  -- the equation `P_j(z_j) (e^v/b)^{m_j} = β_j`
  have hP : (E.P j).eval (E.z j) = E.a j * Complex.exp (-E.t j) := by
    have := E.eqn j
    rw [Complex.exp_neg, ← this, t]
    field_simp
  show (E.P j).eval (E.z j) * (Complex.exp v / b) ^ E.mc j = β
  rw [hP, div_pow, ← Complex.exp_nat_mul, hβdef]
  have : -E.t j + (E.mc j : ℂ) * v = -cj := by rw [hcjdef]; ring
  rw [mul_div_assoc', mul_assoc, ← Complex.exp_add, this]

/-- Forget the explicit normalization witnesses. -/
theorem class_data (haL : ∀ j, E.a j ∈ L) (htL : ∀ j, E.t j ∉ L) (j₀ : Fin n) :
    ∃ v b : ℂ, v ∉ L ∧ b ∈ L ∧ b ≠ 0 ∧ ∀ j, E.approx j j₀ →
      (∃ c : k, E.t j = (E.mc j : ℂ) * v + c) ∧
      (∃ β : k, β ≠ 0 ∧
        (E.P j).eval (E.z j) * (Complex.exp v / b) ^ E.mc j = β) := by
  obtain ⟨v, b, hvL, hbL, hb0, _, _, hdata⟩ := E.class_data_normalized haL htL j₀
  exact ⟨v, b, hvL, hbL, hb0, hdata⟩


/-- **§5, the component `Z_c`.** For the class of `j₀` (indexed by `{j // j ≈ j₀}`), the point
`γ_c = ((z_j), v, e^v/b)` lies on `Γ_c`, defined over `k`; it lies on a unique irreducible
component (the only prime between the ideal of `Γ_c` and the vanishing ideal of `γ_c`); that
component is a curve; and `v ∉ 𝕃`. -/
theorem section5_component_normalized (haL : ∀ j, E.a j ∈ L) (htL : ∀ j, E.t j ∉ L) (j₀ : Fin n) :
    ∃ (Qk Pk : {j // E.approx j j₀} → Polynomial k) (c β : {j // E.approx j j₀} → k)
      (γ : Coord {j // E.approx j j₀} → ℂ),
      (∀ j, (Qk j).map (algebraMap k ℂ) = E.Q j) ∧ (∀ j, (Pk j).map (algebraMap k ℂ) = E.P j) ∧
      (∀ j, β j ≠ 0) ∧ (∀ j, γ (Sum.inl j) = E.z j) ∧ γ (Sum.inr 0) ∉ L ∧
      (∃ b : ℂ, b ∈ L ∧ b ≠ 0 ∧ b ^ E.mc j₀ = E.a j₀ ∧
        γ (Sum.inr 0) = E.t j₀ / (E.mc j₀ : ℂ) ∧
        γ (Sum.inr 1) = Complex.exp (γ (Sum.inr 0)) / b) ∧
      gammaIdeal Qk Pk (fun j => E.mc j) c β ≤ RingHom.ker (MvPolynomial.aeval γ) ∧
      (∀ 𝔮 : Ideal (MvPolynomial (Coord {j // E.approx j j₀}) k), 𝔮.IsPrime →
        gammaIdeal Qk Pk (fun j => E.mc j) c β ≤ 𝔮 →
        𝔮 ≤ RingHom.ker (MvPolynomial.aeval γ) → 𝔮 = RingHom.ker (MvPolynomial.aeval γ)) ∧
      (∀ i, IsAlgebraic (IntermediateField.adjoin k {γ (Sum.inr 0)}) (γ i)) := by
  classical
  obtain ⟨v, b, hvL, hbL, hb0, hvdef, hbpow, hdata⟩ := E.class_data_normalized haL htL j₀
  choose Qk hQk using fun j : {j // E.approx j j₀} => exists_lift_k (E.Q j) (E.Q_alg j)
  choose Pk hPk using fun j : {j // E.approx j j₀} => exists_lift_k (E.P j) (E.P_alg j)
  choose c hc using fun j : {j // E.approx j j₀} => (hdata j j.2).1
  choose β hβ0 hβ using fun j : {j // E.approx j j₀} => (hdata j j.2).2
  let γ : Coord {j // E.approx j j₀} → ℂ :=
    Sum.elim (fun j => E.z j) ![v, Complex.exp v / b]
  have hγx : ∀ j, γ (Sum.inl j) = E.z j := fun j => rfl
  have hγv : γ (Sum.inr 0) = v := rfl
  have hγy : γ (Sum.inr 1) = Complex.exp v / b := rfl
  have hevQ : ∀ j, Polynomial.aeval (γ (Sum.inl j)) (Qk j) = E.t j := fun j => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hQk, hγx]; rfl
  have hevP : ∀ j, Polynomial.aeval (γ (Sum.inl j)) (Pk j) = (E.P j).eval (E.z j) := fun j => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hPk, hγx]
  have hJ : gammaIdeal Qk Pk (fun j => E.mc j) c β ≤ RingHom.ker (MvPolynomial.aeval γ) := by
    rw [gammaIdeal, Ideal.span_le]
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> rw [SetLike.mem_coe, RingHom.mem_ker]
    · rw [aeval_qEq, hevQ, hγv]
      have := hc j
      simp only [IntermediateField.algebraMap_apply] at this ⊢
      linear_combination this
    · rw [aeval_pEq, hevP, hγy, hβ j]
      simp
  have hQdeg : ∀ j, 0 < (Qk j).natDegree := fun j => by
    rw [← natDegree_map_eq_of_injective (algebraMap k ℂ).injective, hQk]; exact E.Q_deg j
  have hm : ∀ j : {j // E.approx j j₀}, 0 < (fun j => E.mc j) j := fun j => E.mc_pos j
  haveI : Nonempty {j // E.approx j j₀} := ⟨⟨j₀, E.approx_equivalence.refl j₀⟩⟩
  have hv : Transcendental k (γ (Sum.inr 0)) := by
    rw [hγv]; exact not_isAlgebraic_k_of_not_mem_L hvL
  refine ⟨Qk, Pk, c, β, γ, hQk, hPk, hβ0, hγx, by rw [hγv]; exact hvL,
    ⟨b, hbL, hb0, hbpow, hγv.trans hvdef, by rw [hγv, hγy]⟩, hJ,
    fun 𝔮 h𝔮 hJ𝔮 hq => @unique_component _ _ _ Qk Pk (fun j => E.mc j) c β _ ℂ _ _ γ hQdeg hβ0 hm
      hv 𝔮 h𝔮 hJ𝔮 hq,
    fun i => curve_point γ hQdeg hβ0 hm hJ i⟩

/-- Forget the explicit normalization witnesses. -/
theorem section5_component (haL : ∀ j, E.a j ∈ L) (htL : ∀ j, E.t j ∉ L) (j₀ : Fin n) :
    ∃ (Qk Pk : {j // E.approx j j₀} → Polynomial k) (c β : {j // E.approx j j₀} → k)
      (γ : Coord {j // E.approx j j₀} → ℂ),
      (∀ j, (Qk j).map (algebraMap k ℂ) = E.Q j) ∧ (∀ j, (Pk j).map (algebraMap k ℂ) = E.P j) ∧
      (∀ j, β j ≠ 0) ∧ (∀ j, γ (Sum.inl j) = E.z j) ∧ γ (Sum.inr 0) ∉ L ∧
      gammaIdeal Qk Pk (fun j => E.mc j) c β ≤ RingHom.ker (MvPolynomial.aeval γ) ∧
      (∀ 𝔮 : Ideal (MvPolynomial (Coord {j // E.approx j j₀}) k), 𝔮.IsPrime →
        gammaIdeal Qk Pk (fun j => E.mc j) c β ≤ 𝔮 →
        𝔮 ≤ RingHom.ker (MvPolynomial.aeval γ) → 𝔮 = RingHom.ker (MvPolynomial.aeval γ)) ∧
      (∀ i, IsAlgebraic (IntermediateField.adjoin k {γ (Sum.inr 0)}) (γ i)) := by
  obtain ⟨Qk, Pk, c, β, γ, hQ, hP, hβ, hx, hv, _, hJ, hu, hc⟩ :=
    E.section5_component_normalized haL htL j₀
  exact ⟨Qk, Pk, c, β, γ, hQ, hP, hβ, hx, hv, hJ, hu, hc⟩


end EqFamily

end LambertSchanuel

import LambertSchanuel.Liouvillian
import LambertSchanuel.Schanuel

/-! # Theorem D, coprime direction (unconditional)

For two equations `P_j(z) e^{Q_j(z)} = a_j` with algebraic data, write the common
normalized exponent as `t_j = m_j v` (`m_j = D δ_j`). A nondegenerate collision gives a common
zero `(v, e^v)` of the bivariate resultants
`H_j(V, Y) = Res_X(Q_j(X) - m_j V, P_j(X) Y^{m_j} - a_j)`.
If `Res_Y(H_1, H_2) ≠ 0` (the computable form of `gcd(H_1, H_2) = 1`), no nondegenerate
collision exists. The proof uses only Hermite–Lindemann. The pinned Mathlib does not contain
Hermite–Lindemann (only the analytic part of Lindemann–Weierstrass), so it enters as the
hypothesis `HermiteLindemann`; `hermiteLindemann_of_schanuel` derives it from the repository's
`SchanuelConjecture`, and `no_collision_of_schanuel` is the resulting conditional statement.

Notation: `BiPoly = (k[V])[Y]`; the inner variable is `V`, the outer one is `Y`. -/
namespace LambertSchanuel

open Polynomial Complex

/-- Polynomials in `Y` over `k[V]`. -/
abbrev BiPoly := Polynomial (Polynomial k)

noncomputable instance : CommRing BiPoly := Polynomial.commRing

/-- Hermite–Lindemann: `e^a` is transcendental for algebraic `a ≠ 0`. It is not in the pinned
Mathlib, so it enters as a hypothesis; `hermiteLindemann_of_schanuel` derives it. -/
def HermiteLindemann : Prop :=
  ∀ a : ℂ, a ≠ 0 → IsAlgebraic ℚ a → ¬ IsAlgebraic ℚ (Complex.exp a)

theorem hermiteLindemann_of_schanuel (hSC : SchanuelConjecture) : HermiteLindemann := by
  intro a ha0 ha hea
  have hli : LinearIndependent ℚ ![a] :=
    linearIndependent_unique_iff.mpr (by simpa using ha0)
  have h := hSC 1 ![a] hli
  have halg : Algebra.IsAlgebraic ℚ
      (IntermediateField.adjoin ℚ (Set.range ![a] ∪ Set.range (Complex.exp ∘ ![a]))) := by
    apply IntermediateField.isAlgebraic_adjoin
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> fin_cases i
    · exact ha.isIntegral
    · exact hea.isIntegral
  rw [trdeg_eq_zero] at h
  norm_num at h

instance k_isAlgebraic : Algebra.IsAlgebraic ℚ k := by
  show Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ)
  infer_instance

/-- The variable `V`, as an element of `k[V][Y]`. -/
noncomputable def varV : BiPoly := Polynomial.C (Polynomial.X : Polynomial k)

/-- The variable `Y`, as an element of `k[V][Y]`. -/
noncomputable def varY : BiPoly := Polynomial.X

/-- `Q(X) - m V` as a polynomial in `X` over `k[V][Y]`. -/
noncomputable def fPoly (Q : (k : Type)[X]) (m : ℕ) : Polynomial BiPoly :=
  Q.map (algebraMap k BiPoly) - Polynomial.C ((m : BiPoly) * varV)

/-- `P(X) Y^m - a` as a polynomial in `X` over `k[V][Y]`. -/
noncomputable def gPoly (P : (k : Type)[X]) (a : k) (m : ℕ) : Polynomial BiPoly :=
  P.map (algebraMap k BiPoly) * Polynomial.C (varY ^ m) -
    Polynomial.C (algebraMap k BiPoly a)

/-- The bivariate resultant `H(V, Y)`. -/
noncomputable def Hres (P Q : (k : Type)[X]) (a : k) (m : ℕ) : BiPoly :=
  resultant (fPoly Q m) (gPoly P a m)

/-- Evaluation `V ↦ v`, `Y ↦ y`. -/
noncomputable def evalVY (v y : ℂ) : BiPoly →+* ℂ :=
  eval₂RingHom (eval₂RingHom (algebraMap k ℂ) v) y

theorem evalVY_algebraMap (v y : ℂ) (c : k) : evalVY v y (algebraMap k BiPoly c) = c := by
  simp [evalVY, Polynomial.algebraMap_apply]

/-- Over a field, a resultant (with admissible sizes) vanishes at a common root. -/
theorem resultant_eq_zero_of_common_root {f g : ℂ[X]} {m n : ℕ} (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ n) (hmn : m ≠ 0 ∨ n ≠ 0) {x : ℂ} (hfx : f.eval x = 0)
    (hgx : g.eval x = 0) : resultant f g m n = 0 := by
  obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant f g hf hg hmn
  have := congrArg (Polynomial.eval x) h
  simpa [hfx, hgx] using this.symm

theorem fPoly_natDegree (Q : (k : Type)[X]) (m : ℕ) :
    (fPoly Q m).natDegree = Q.natDegree := by
  rw [fPoly, natDegree_sub_C, natDegree_map]

/-- A collision point gives a common zero `(v, e^v)` of `H`. -/
theorem evalVY_Hres_eq_zero {P Q : (k : Type)[X]} {a : k} {m : ℕ} (hQ : 0 < Q.natDegree)
    {v z : ℂ} (hz : (Q.map (algebraMap k ℂ)).eval z = m * v)
    (hz' : (P.map (algebraMap k ℂ)).eval z * Complex.exp (m * v) = a) :
    evalVY v (Complex.exp v) (Hres P Q a m) = 0 := by
  have hmap := resultant_map_map (fPoly Q m) (gPoly P a m) (fPoly Q m).natDegree
    (gPoly P a m).natDegree (evalVY v (Complex.exp v))
  rw [Hres, ← hmap]
  refine resultant_eq_zero_of_common_root natDegree_map_le natDegree_map_le
    (Or.inl (by rw [fPoly_natDegree]; exact hQ.ne')) (x := z) ?_ ?_
  · simp only [fPoly, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_C, eval_sub,
      eval_C]
    have hc : (evalVY v (Complex.exp v)).comp (algebraMap k BiPoly) = algebraMap k ℂ := by
      ext c
      exact evalVY_algebraMap v _ c
    rw [hc, hz]
    simp [evalVY, varV]
  · simp only [gPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_map,
      Polynomial.map_C, eval_sub, eval_mul, eval_C]
    have hc : (evalVY v (Complex.exp v)).comp (algebraMap k BiPoly) = algebraMap k ℂ := by
      ext c
      exact evalVY_algebraMap v _ c
    rw [hc, evalVY_algebraMap]
    have hy : evalVY v (Complex.exp v) (varY ^ m) = Complex.exp (m * v) := by
      simp [evalVY, varY, ← Complex.exp_nat_mul]
    rw [hy, hz']
    simp

/-- The value at `v` of the `Y`-resultant vanishes at a common zero `(v, y)`. -/
theorem eval_resY_eq_zero {H₁ H₂ : BiPoly} (hdeg : H₁.natDegree ≠ 0 ∨ H₂.natDegree ≠ 0)
    {v y : ℂ} (h₁ : evalVY v y H₁ = 0) (h₂ : evalVY v y H₂ = 0) :
    (resultant H₁ H₂).eval₂ (algebraMap k ℂ) v = 0 := by
  obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant H₁ H₂ le_rfl le_rfl hdeg
  have := congrArg (evalVY v y) h
  simp only [map_add, map_mul, h₁, h₂, zero_mul, add_zero] at this
  simpa [evalVY] using this.symm

/-- Hermite–Lindemann for a collision: the parameter `v` is transcendental. -/
theorem transcendental_of_collision (hHL : HermiteLindemann) {P Q : (k : Type)[X]} {a : k}
    (ha : a ≠ 0) {m : ℕ}
    (hm : 0 < m) (hQ : 0 < Q.natDegree) {v z : ℂ} (hv : v ≠ 0)
    (hz : (Q.map (algebraMap k ℂ)).eval z = m * v)
    (hz' : (P.map (algebraMap k ℂ)).eval z * Complex.exp (m * v) = a) :
    ¬ IsAlgebraic ℚ v := by
  intro hva
  have ht0 : (m : ℂ) * v ≠ 0 := mul_ne_zero (by exact_mod_cast hm.ne') hv
  have hta : IsAlgebraic ℚ ((m : ℂ) * v) := (isAlgebraic_natCast m).mul hva
  have hk : ((m : ℂ) * v) ∈ k := mem_algebraicClosure_iff.mpr hta
  -- `z` is algebraic: a root of `Q - m v` with algebraic coefficients.
  have hzk : z ∈ k := by
    let q : (k : Type)[X] := Q - Polynomial.C ⟨(m : ℂ) * v, hk⟩
    have hq0 : q ≠ 0 := by
      intro h
      have : Q.natDegree = 0 := by
        rw [sub_eq_zero.mp h, natDegree_C]
      omega
    have hzk : IsAlgebraic k z := by
      refine ⟨q, hq0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      simp [q, hz]
    exact mem_algebraicClosure_iff.mpr (hzk.restrictScalars ℚ)
  -- `P(z)` is algebraic and nonzero.
  have hPk : (P.map (algebraMap k ℂ)).eval z ∈ k := by
    have he : (P.map (algebraMap k ℂ)).eval z =
        algebraMap k ℂ (Polynomial.aeval (⟨z, hzk⟩ : k) P) := by
      rw [← Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def,
        Polynomial.eval₂_eq_eval_map]
      rfl
    rw [he]
    exact (Polynomial.aeval (⟨z, hzk⟩ : k) P).2
  have hPz0 : (P.map (algebraMap k ℂ)).eval z ≠ 0 := by
    intro h
    rw [h, zero_mul] at hz'
    exact ha (Subtype.ext hz'.symm)
  -- then `e^{m v} = a / P(z)` is algebraic, contradicting Hermite–Lindemann.
  have hek : Complex.exp ((m : ℂ) * v) ∈ k := by
    have he : Complex.exp ((m : ℂ) * v) = (a : ℂ) / (P.map (algebraMap k ℂ)).eval z := by
      rw [eq_div_iff hPz0, mul_comm]
      exact hz'
    rw [he]
    exact k.div_mem a.2 hPk
  have hea : IsAlgebraic ℚ (Complex.exp ((m : ℂ) * v)) := mem_algebraicClosure_iff.mp hek
  exact hHL _ ht0 hta hea

/-- **Theorem D (coprime direction).** If `Res_Y(H₁, H₂) ≠ 0`, the two equations have no
nondegenerate collision: there are no `v ≠ 0`, `z₁`, `z₂` with `Q_j(z_j) = m_j v` and
`P_j(z_j) e^{m_j v} = a_j` for `j = 1, 2`. -/
theorem no_collision_of_resultant_ne_zero (hHL : HermiteLindemann)
    {P₁ Q₁ P₂ Q₂ : (k : Type)[X]} {a₁ a₂ : k}
    {m₁ m₂ : ℕ} (ha₁ : a₁ ≠ 0) (hm₁ : 0 < m₁) (hQ₁ : 0 < Q₁.natDegree)
    (hQ₂ : 0 < Q₂.natDegree)
    (hdeg : (Hres P₁ Q₁ a₁ m₁).natDegree ≠ 0 ∨ (Hres P₂ Q₂ a₂ m₂).natDegree ≠ 0)
    (hS : resultant (Hres P₁ Q₁ a₁ m₁) (Hres P₂ Q₂ a₂ m₂) ≠ 0)
    {v z₁ z₂ : ℂ} (hv : v ≠ 0)
    (h₁ : (Q₁.map (algebraMap k ℂ)).eval z₁ = m₁ * v)
    (h₁' : (P₁.map (algebraMap k ℂ)).eval z₁ * Complex.exp (m₁ * v) = a₁)
    (h₂ : (Q₂.map (algebraMap k ℂ)).eval z₂ = m₂ * v)
    (h₂' : (P₂.map (algebraMap k ℂ)).eval z₂ * Complex.exp (m₂ * v) = a₂) : False := by
  have e₁ := evalVY_Hres_eq_zero hQ₁ h₁ h₁'
  have e₂ := evalVY_Hres_eq_zero hQ₂ h₂ h₂'
  have hS0 := eval_resY_eq_zero hdeg e₁ e₂
  have hvk : IsAlgebraic k v := ⟨_, hS, by rw [Polynomial.aeval_def]; exact hS0⟩
  exact transcendental_of_collision hHL ha₁ hm₁ hQ₁ hv h₁ h₁' (hvk.restrictScalars ℚ)

/-- Theorem D (coprime direction), conditional on the repository's Schanuel statement. -/
theorem no_collision_of_schanuel (hSC : SchanuelConjecture)
    {P₁ Q₁ P₂ Q₂ : (k : Type)[X]} {a₁ a₂ : k}
    {m₁ m₂ : ℕ} (ha₁ : a₁ ≠ 0) (hm₁ : 0 < m₁) (hQ₁ : 0 < Q₁.natDegree)
    (hQ₂ : 0 < Q₂.natDegree)
    (hdeg : (Hres P₁ Q₁ a₁ m₁).natDegree ≠ 0 ∨ (Hres P₂ Q₂ a₂ m₂).natDegree ≠ 0)
    (hS : resultant (Hres P₁ Q₁ a₁ m₁) (Hres P₂ Q₂ a₂ m₂) ≠ 0)
    {v z₁ z₂ : ℂ} (hv : v ≠ 0)
    (h₁ : (Q₁.map (algebraMap k ℂ)).eval z₁ = m₁ * v)
    (h₁' : (P₁.map (algebraMap k ℂ)).eval z₁ * Complex.exp (m₁ * v) = a₁)
    (h₂ : (Q₂.map (algebraMap k ℂ)).eval z₂ = m₂ * v)
    (h₂' : (P₂.map (algebraMap k ℂ)).eval z₂ * Complex.exp (m₂ * v) = a₂) : False :=
  no_collision_of_resultant_ne_zero (hermiteLindemann_of_schanuel hSC) ha₁ hm₁ hQ₁ hQ₂ hdeg hS
    hv h₁ h₁' h₂ h₂'

end LambertSchanuel

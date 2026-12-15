import LambertSchanuel.GelfondApplications
import LambertSchanuel.MainTheorems
import LambertSchanuel.Fidelity
import LambertSchanuel.LinCurves
import LambertSchanuel.TheoremDInfinitude
import LambertSchanuel.RemainingElementary
import LambertSchanuel.Remaining
import LambertSchanuel.TheoremE
import LambertSchanuel.PropositionEInfinite
import LambertSchanuel.PrincipalBranch
import LambertSchanuel.NormLemma31Multi
import LambertSchanuel.Section5Final
import LambertSchanuel.Binomial
import LambertSchanuel.Prop23
import LambertSchanuel.TowerRank
import LambertSchanuel.TowerExistence
import LambertSchanuel.RelativeDescent

/-!
# The article, result by result

"Algebraic Independence and Algebraic Relations of Exponential-Polynomial Constants over the
Liouvillian Numbers, Assuming Schanuel's Conjecture", version 6.

This file restates every numbered result of the article in one place, **with the statement
written out in full** rather than through the `…Goal` abbreviations of `Targets.lean`. Each
statement is closed by the existing proof elsewhere in the repository, so the kernel checks
that the explicit statement below is exactly what was proved. The docstring of each
declaration quotes the article's claim and records every deliberate difference of encoding.

What this file does **not** check is that the Lean statements say what the article means. That
comparison is for the reader, and it should be done by someone who did not write the proofs.

Conventions (checked by `rfl` in the first section):

* `k = algebraicClosure ℚ ℂ`, the algebraic numbers; `𝕃 = L`, the smallest subfield of `ℂ`
  that is relatively algebraically closed, closed under `exp` and under every logarithm.
* "`x ∈ k`" is written `IsAlgebraic ℚ x` where convenient; the two agree
  (`mem_algebraicClosure_iff`).
* `SchanuelConjecture` is an ordinary proposition, used as a hypothesis `hSC`. Results
  marked (SC) in the article take `hSC`; results marked (U) do not.
* Finite tuples are functions `Fin n → ℂ`; transcendence degrees are `Algebra.trdeg` (a
  cardinal).
-/

namespace LambertSchanuel.Paper

open LambertSchanuel

/-! ## Definitions -/

/-- (SC), the complex Schanuel conjecture: `ℚ`-linearly independent `z₁,…,zₙ` give
`trdeg_ℚ ℚ(z, e^z) ≥ n`. -/
example : SchanuelConjecture = ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) := rfl

/-- `k`, the algebraic numbers inside `ℂ`. -/
example : k = algebraicClosure ℚ ℂ := rfl

/-- `𝕃`, the field of Liouvillian (exp–log) numbers: the intersection of all subfields of `ℂ`
that are relatively algebraically closed, closed under `exp`, and contain every logarithm of
each of their nonzero elements. -/
example : L = sInf {K : IntermediateField ℚ ℂ |
    (∀ x : ℂ, IsAlgebraic K x → x ∈ K) ∧ (∀ x ∈ K, Complex.exp x ∈ K) ∧
      (∀ y : ℂ, Complex.exp y ∈ K → y ∈ K)} := by
  rw [L]
  congr 1
  ext K
  exact ⟨fun h => ⟨h.alg_closed, h.exp_mem, h.log_mem⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- §1.2. An `EqFamily n` is the data `P_j, Q_j ∈ k[X]` nonconstant, `a_j ≠ 0`, and solutions
`z_j` of `P_j(z_j) e^{Q_j(z_j)} = a_j`. Polynomials over `k` are encoded as complex
polynomials with algebraic coefficients. The hypothesis `a_j ∈ 𝕃` (or `a_j ∈ k`) is stated in
each result, as in the article. -/
example {n : ℕ} (E : EqFamily n) (j : Fin n) :
    0 < (E.P j).natDegree ∧ 0 < (E.Q j).natDegree ∧
    (∀ i, IsAlgebraic ℚ ((E.P j).coeff i)) ∧ (∀ i, IsAlgebraic ℚ ((E.Q j).coeff i)) ∧
    E.a j ≠ 0 ∧ (E.P j).eval (E.z j) * Complex.exp ((E.Q j).eval (E.z j)) = E.a j :=
  ⟨E.P_deg j, E.Q_deg j, E.P_alg j, E.Q_alg j, E.a_ne j, E.eqn j⟩

/-- §1.2. `t_j = Q_j(z_j)`, `δ_j = d_j / h_j`, `s_j = t_j / δ_j`. -/
example {n : ℕ} (E : EqFamily n) (j : Fin n) :
    E.t j = (E.Q j).eval (E.z j) ∧
    E.δ j = ((E.P j).natDegree : ℚ) / (E.Q j).natDegree ∧
    E.s j = E.t j / (E.δ j : ℂ) := ⟨rfl, rfl, rfl⟩

/-- §1.2. `j ≈ l ⟺ t_j − (δ_j/δ_l) t_l ∈ k`. Lean defines `≈` as `s_j − s_l ∈ k`; the two
agree. -/
theorem approx_iff {n : ℕ} (E : EqFamily n) (j l : Fin n) :
    E.approx j l ↔ E.t j - ((E.δ j / E.δ l : ℚ) : ℂ) * E.t l ∈ k :=
  E.approx_iff_paper j l

/-- "Representatives of the classes": a bijective enumeration `cls : Fin n → Fin r` of the
classes of `≈`, with a chosen representative `rep c` in each class. -/
example {n r : ℕ} (E : EqFamily n) (R : E.Representatives r) :
    (∀ c, R.cls (R.rep c) = c) ∧ (∀ j, E.approx j (R.rep (R.cls j))) ∧
    (∀ c d, c ≠ d → ¬ E.approx (R.rep c) (R.rep d)) :=
  ⟨R.section_cls, R.covers, R.distinct⟩

/-- `ldim(b/𝕃)`: the `ℚ`-rank of `span(b)` modulo `𝕃`. -/
example {n : ℕ} (b : Fin n → ℂ) :
    relativeRank b = Module.rank ℚ (Submodule.span ℚ (Set.range (Lsub.mkQ ∘ b))) := rfl

/-- `I_K(z)`, the ideal of polynomial relations over `K` at `z`. -/
example {n : ℕ} (K : IntermediateField ℚ ℂ) (z : Fin n → ℂ) :
    relationIdeal K z = RingHom.ker (MvPolynomial.eval₂Hom (algebraMap K ℂ) z) := rfl

/-- §2. Exp–log towers. `towerField u n` is `K_n`, the relative algebraic closure in `ℂ` of
`ℚ(u_{<n}, e^{u_{<n}})` (equal to that of `k(u_{<n}, e^{u_{<n}})`); `towerSpan u n` is
`U_n = span_ℚ(u_{<n})`. Indices start at `0`. A reduced step is an E-step or an L-step with
`u_n ∉ U_n`. -/
example (u : ℕ → ℂ) :
    IsReducedTower u = ∀ n : ℕ,
      (u n ∈ towerField u n ∨ Complex.exp (u n) ∈ towerField u n) ∧ u n ∉ towerSpan u n := rfl

/-- "With union `𝕃`". -/
example (u : ℕ → ℂ) : ExhaustsL u = ∀ x : ℂ, x ∈ L ↔ ∃ n, x ∈ towerField u n := rfl

/-! ## §1.3 Main results -/

/-- **Theorem 1.1 (SC; `𝕃` is strong).** For every finite tuple `b`,
`trdeg_𝕃 𝕃(b, e^b) ≥ ldim(b/𝕃)`, with equality when each `e^{b_i}` is algebraic over
`𝕃(b_i)`. -/
theorem theorem_1_1 (hSC : SchanuelConjecture) : ∀ (n : ℕ) (b : Fin n → ℂ),
    relativeRank b ≤ Algebra.trdeg L (expField b) ∧
    ((∀ i, IsAlgebraic (IntermediateField.adjoin L {b i}) (Complex.exp (b i))) →
      Algebra.trdeg L (expField b) = relativeRank b) :=
  strongFieldGoal_of_schanuel hSC

/-- **Theorem 1.2 (SC; classification).** Assume `a_j ∈ 𝕃^×` and `t_j ∉ 𝕃`.

(i) If `c := t_j − v t_l ∈ 𝕃` with `v ∈ ℚ^×`, then `v = δ_j/δ_l`, `c ∈ k`,
`c = Q_j(ρ) − v Q_l(σ)` for roots `ρ` of `P_j` and `σ` of `P_l`, and
`a_j^D a_l^{−Dv} e^{−Dc} ∈ k^×` for every positive integer `D` with `Dv ∈ ℤ`.

(ii) `≈` is an equivalence relation; the `t_j` of representatives are `ℚ`-linearly
independent modulo `𝕃`; `trdeg_𝕃 𝕃(z)` is the number of classes; the representatives are
algebraically independent over `𝕃`. *Lean adds:* every `z_j` is algebraic over
`𝕃(z_rep)`.

(iii) With `t_j = δ_j s_c + c_j`, `c_j ∈ k`: `∑ q_j t_j ∈ 𝕃 ⟺ ∑_{j ∈ J_c} q_j δ_j = 0` for
every class `c`, and then `∑ q_j t_j = ∑ q_j c_j ∈ k`. -/
theorem theorem_1_2 (hSC : SchanuelConjecture) {n : ℕ} (E : EqFamily n)
    (haL : ∀ j, E.a j ∈ L) (htL : ∀ j, E.t j ∉ L) :
    -- (i)
    (∀ (j l : Fin n) (v : ℚ), v ≠ 0 → E.t j - (v : ℂ) * E.t l ∈ L →
      let c := E.t j - (v : ℂ) * E.t l
      v = E.δ j / E.δ l ∧ IsAlgebraic ℚ c ∧
      (∃ ρ σ : ℂ, (E.P j).eval ρ = 0 ∧ (E.P l).eval σ = 0 ∧
        c = (E.Q j).eval ρ - (v : ℂ) * (E.Q l).eval σ) ∧
      (∀ (D : ℕ) (m : ℤ), 0 < D → (m : ℚ) = (D : ℚ) * v →
        let A := E.a j ^ D * E.a l ^ (-m) * Complex.exp (-(D : ℂ) * c)
        IsAlgebraic ℚ A ∧ A ≠ 0)) ∧
    -- (ii)
    Equivalence E.approx ∧
    (∀ (r : ℕ) (R : E.Representatives r),
      LinearIndependent ℚ (Lsub.mkQ ∘ E.t ∘ R.rep) ∧
      Algebra.trdeg L (IntermediateField.adjoin L (Set.range E.z)) = (r : Cardinal) ∧
      AlgebraicIndependent L (E.z ∘ R.rep) ∧
      (∀ j, IsAlgebraic (IntermediateField.adjoin L (Set.range (E.z ∘ R.rep))) (E.z j))) ∧
    -- (iii)
    (∀ (r : ℕ) (R : E.Representatives r),
      ∃ c : Fin n → ℂ, (∀ j, IsAlgebraic ℚ (c j)) ∧
      (∀ j, E.t j = (E.δ j : ℂ) * E.s (R.rep (R.cls j)) + c j) ∧
      ∀ q : Fin n → ℚ,
        ((∑ j, (q j : ℂ) * E.t j) ∈ L ↔
          ∀ d : Fin r, (∑ j ∈ Finset.univ.filter (fun j => R.cls j = d), q j * E.δ j) = 0) ∧
        ((∑ j, (q j : ℂ) * E.t j) ∈ L →
          (∑ j, (q j : ℂ) * E.t j) = ∑ j, (q j : ℂ) * c j) ∧
        ((∑ j, (q j : ℂ) * E.t j) ∈ L → IsAlgebraic ℚ (∑ j, (q j : ℂ) * E.t j))) :=
  classificationGoal_of_schanuel hSC n E haL htL

/-- **Theorem 1.3 (SC; all algebraic relations), ideal form.** Under the hypotheses of
Theorem 1.2, `I_𝕃(z) = I_k(z) · 𝕃[X]`. -/
theorem theorem_1_3_ideal (hSC : SchanuelConjecture) {n : ℕ} (E : EqFamily n)
    (haL : ∀ j, E.a j ∈ L) (htL : ∀ j, E.t j ∉ L) :
    relationIdeal L E.z = Ideal.map (MvPolynomial.map kToL) (relationIdeal k E.z) :=
  algebraicRelationsGoal_of_schanuel hSC n E haL htL

/-- **Theorem 1.3 (SC), geometric form (§5).** For each class `c` there are `v_c, w_c` and data
`c_j, β_j ∈ k` (`β_j ≠ 0`) such that, with coordinates `(x_j)_{j ∈ J_c}, v, y`, the ideal
`Γ_c` generated by `Q_j(x_j) − m_j v − c_j` and `P_j(x_j) y^{m_j} − β_j` vanishes at
`γ_c = (z_j, v_c, w_c)`, and the vanishing ideal of `γ_c` is the **only prime** between `Γ_c`
and itself (this is how "the unique component `Z_c` of `V(Γ_c)` through `γ_c`" is encoded);
every coordinate of `γ_c` is algebraic over `k(v_c)` (`Z_c` is a curve). The `v_c` are
algebraically independent over `𝕃`; the point `(z, v, w)` is generic over `𝕃` for a
`k`-ideal (relations over `𝕃` come from relations over `k`); that ideal is the sum of the
class ideals, and `I(z)` is its contraction to the `x`-coordinates (the projection
`pr_x(∏ Z_c)`, whose Zariski closure is the locus of `z`). Here `m_j = D δ_j` with
`D = ∏_l deg Q_l` (`EqFamily.mc`). -/
theorem theorem_1_3_geometric (hSC : SchanuelConjecture) {n : ℕ} (E : EqFamily n)
    (haL : ∀ j, E.a j ∈ L) (htL : ∀ j, E.t j ∉ L) {r : ℕ} (R : E.Representatives r) :
    ∃ (v : Fin r → ℂ) (w : Fin r → ℂ),
      (∀ c : Fin r,
        ∃ (Qk : {j : Fin n // E.approx j (R.rep c)} → Polynomial k)
          (Pk : {j : Fin n // E.approx j (R.rep c)} → Polynomial k)
          (cc : {j : Fin n // E.approx j (R.rep c)} → k)
          (β : {j : Fin n // E.approx j (R.rep c)} → k),
          (∀ j, (Qk j).map (algebraMap k ℂ) = E.Q j) ∧
          (∀ j, (Pk j).map (algebraMap k ℂ) = E.P j) ∧
          (∀ j, β j ≠ 0) ∧
          gammaIdeal Qk Pk (fun j => E.mc j) cc β ≤
            RingHom.ker (MvPolynomial.aeval (classPoint (fun j : {j : Fin n // E.approx j (R.rep c)} => E.z j) (v c) (w c))) ∧
          (∀ 𝔮 : Ideal (MvPolynomial (Coord {j : Fin n // E.approx j (R.rep c)}) k),
            𝔮.IsPrime → gammaIdeal Qk Pk (fun j => E.mc j) cc β ≤ 𝔮 →
            𝔮 ≤ RingHom.ker (MvPolynomial.aeval (classPoint (fun j : {j : Fin n // E.approx j (R.rep c)} => E.z j) (v c) (w c))) →
            𝔮 = RingHom.ker (MvPolynomial.aeval (classPoint (fun j : {j : Fin n // E.approx j (R.rep c)} => E.z j) (v c) (w c)))) ∧
          (∀ i, IsAlgebraic (IntermediateField.adjoin k {v c})
            (classPoint (fun j : {j : Fin n // E.approx j (R.rep c)} => E.z j) (v c) (w c) i))) ∧
      AlgebraicIndependent L v ∧
      (letI := algebraKL L k_le_L
        ∀ P : MvPolynomial (Fin n ⊕ Fin r × Fin 2) L,
        MvPolynomial.aeval (flatPoint E.z v w) P = 0 →
        P ∈ Ideal.map (MvPolynomial.map (algebraMap k L))
          (RingHom.ker (MvPolynomial.aeval (flatPoint E.z v w) :
            MvPolynomial (Fin n ⊕ Fin r × Fin 2) k →ₐ[k] ℂ).toRingHom)) ∧
      RingHom.ker (MvPolynomial.aeval (flatPoint E.z v w) :
          MvPolynomial (Fin n ⊕ Fin r × Fin 2) k →ₐ[k] ℂ) =
        blockIdeal (flatBlk R.cls) (flatPoint E.z v w) Finset.univ ∧
      RingHom.ker (MvPolynomial.aeval E.z : MvPolynomial (Fin n) k →ₐ[k] ℂ) =
        Ideal.comap (MvPolynomial.rename Sum.inl)
          (blockIdeal (flatBlk R.cls) (flatPoint E.z v w) Finset.univ) :=
  E.section5_generic hSC haL htL R

/-- **Theorem 1.4 (SC; algebraic data).** Let `a_j ∈ k^×` and `t_j ≠ 0`. (a) `t_j ∉ 𝕃` and
`z_j ∉ 𝕃`; (b) `j ≈ l ⟺ s_j = s_l`; (c) Theorems 1.2 and 1.3 apply, and
`trdeg_𝕃 𝕃(z) = #{s_j}`. -/
theorem theorem_1_4 (hSC : SchanuelConjecture) {n : ℕ} (E : EqFamily n)
    (ha : ∀ j, IsAlgebraic ℚ (E.a j)) (ht : ∀ j, E.t j ≠ 0) :
    -- (a), (b)
    (∀ j, E.t j ∉ L ∧ E.z j ∉ L) ∧
    (∀ j l, E.approx j l ↔ E.s j = E.s l) ∧
    -- (c): Theorems 1.2 and 1.3 apply …
    (∀ j, E.a j ∈ L) ∧ (∀ j, E.t j ∉ L) ∧
    -- … and the transcendence degree is the number of distinct `s_j`
    Algebra.trdeg L (IntermediateField.adjoin L (Set.range E.z)) =
      ((Finset.univ.image E.s).card : Cardinal) := by
  have hA := algebraicDataGoal_of_schanuel hSC n E ha ht
  exact ⟨hA.1, hA.2.1, fun j => k_le_L (mem_algebraicClosure_iff.mpr (ha j)),
    fun j => (hA.1 j).1, trdeg_eq_card_s_of_schanuel hSC E ha ht⟩

/-- **Theorem 1.5 (SC; descent).** For a reduced exp–log tower with union `𝕃` and
`a ∈ K_n^×`, the Lambert values of `a` in `𝕃` are exactly the solutions of `we^w = a` in
`U_n`. Lambert values are encoded as all complex solutions of `we^w = a` (all branches). -/
theorem theorem_1_5 (hSC : SchanuelConjecture) : ∀ (u : ℕ → ℂ), IsReducedTower u → ExhaustsL u →
    ∀ (n : ℕ) (a w : ℂ), a ∈ towerField u n → a ≠ 0 →
      w * Complex.exp w = a → (w ∈ L ↔ w ∈ towerSpan u n) :=
  lambertDescentGoal_of_schanuel hSC

/-- **Theorem 1.5, last sentence.** `W_k(π) ∉ 𝕃` for every branch `k`. -/
theorem theorem_1_5_pi (hSC : SchanuelConjecture) :
    ∀ w : ℂ, w * Complex.exp w = (Real.pi : ℂ) → w ∉ L :=
  lambert_pi_of_schanuel hSC

/-- **Theorem 1.6(i) (SC).** `W_k(log N) ∈ 𝕃` iff `k = 0` and `N = m^m` (`m ≥ 2`); then
`W_0(log N) = log m`. Mathlib has no branches `W_k`; "`k = 0`" is encoded by
`IsPrincipalLambert` (real value `≥ −1`, the defining property of `W_0` on reals). -/
theorem theorem_1_6_i (hSC : SchanuelConjecture) (N : ℕ) (hN : 2 ≤ N) (w : ℂ)
    (hw : w * Complex.exp w = Complex.log (N : ℂ)) :
    (w ∈ L ↔ (∃ m : ℕ, 2 ≤ m ∧ N = m ^ m) ∧
      (w.im = 0 ∧ -1 ≤ w.re ∧ w * Complex.exp w = Complex.log (N : ℂ))) ∧
    (w ∈ L ↔ ∃ m : ℕ, 2 ≤ m ∧ N = m ^ m ∧ w = Complex.log (m : ℂ)) :=
  ⟨lambert_logNat_principal hSC N hN w hw, lambert_logNat_of_schanuel hSC N hN w hw⟩

/-- **Theorem 1.6(ii) (SC).** `x_N ∈ 𝕃 ⟺ x_N ∈ ℤ ⟺ N = m^m`, for every real `x > 1` with
`x^x = N`. -/
theorem theorem_1_6_ii (hSC : SchanuelConjecture) : ∀ (N : ℕ), 2 ≤ N → ∀ x : ℝ, 1 < x →
    Real.rpow x x = (N : ℝ) →
    (((x : ℂ) ∈ L ↔ ∃ m : ℕ, x = (m : ℝ)) ∧ ((x : ℂ) ∈ L ↔ ∃ m : ℕ, 2 ≤ m ∧ N = m ^ m)) :=
  self_power_of_schanuel hSC

/-- **Theorem 1.6(iii) (SC).** Any finite selection of: the `x_N` with `N ≠ m^m` (distinct
`N`), distinct Lambert values `w` with `we^w ∈ k^×`, and solutions of `we^w = π`, is
algebraically independent over `𝕃`. The three families need not be assumed disjoint; that is
part of the conclusion. -/
theorem theorem_1_6_iii (hSC : SchanuelConjecture) : ∀ (p q : ℕ) (w : Fin p → ℂ)
    (N : Fin q → ℕ) (x : Fin q → ℝ),
    Function.Injective w → Function.Injective N →
    (∀ i, (IsAlgebraic ℚ (w i * Complex.exp (w i)) ∧ w i * Complex.exp (w i) ≠ 0) ∨
      w i * Complex.exp (w i) = (Real.pi : ℂ)) →
    (∀ j, 2 ≤ N j ∧ 1 < x j ∧ Real.rpow (x j) (x j) = (N j : ℝ) ∧
      ¬ ∃ m : ℕ, 2 ≤ m ∧ N j = m ^ m) →
    AlgebraicIndependent L (Sum.elim w (fun j => (x j : ℂ))) :=
  jointIndependenceGoal_of_schanuel hSC

/-- **Theorem 1.7 (U; collisions between two equations).** Encoding (§6): a coincidence
`s₁ = s₂` is written with a common parameter `v`, `Q_j(z_j) = m_j v`, `e^{t_j} = (e^v)^{m_j}`,
where `m_j = D δ_j` for a positive integer `D` making both integers. `Hres P Q a m` is the
resultant `H(V,Y) = Res_X(Q(X) − mV, P(X) Y^m − a)`. The Lean statement allows any
`m₁ > 0`, `m₂`, so it covers the article's normalization. Dichotomy: no nondegenerate
coincidence iff `gcd(H₁, H₂) = 1`, otherwise infinitely many; `gcd = 1` is decidable as
`Res(H₁, H₂) ≠ 0`. -/
theorem theorem_1_7_dichotomy {P₁ Q₁ P₂ Q₂ : Polynomial k} {a₁ a₂ : k} {m₁ m₂ : ℕ}
    (hQ₁ : 0 < Q₁.natDegree) (hQ₂ : 0 < Q₂.natDegree) (ha₁ : a₁ ≠ 0) (hm₁ : 0 < m₁) :
    let C : Set (ℂ × ℂ) := {p | ∃ v : ℂ, v ≠ 0 ∧
      (Q₁.map (algebraMap k ℂ)).eval p.1 = (m₁ : ℂ) * v ∧
      (P₁.map (algebraMap k ℂ)).eval p.1 * Complex.exp ((m₁ : ℂ) * v) = (a₁ : ℂ) ∧
      (Q₂.map (algebraMap k ℂ)).eval p.2 = (m₂ : ℂ) * v ∧
      (P₂.map (algebraMap k ℂ)).eval p.2 * Complex.exp ((m₂ : ℂ) * v) = (a₂ : ℂ)}
    (IsRelPrime (Hres P₁ Q₁ a₁ m₁) (Hres P₂ Q₂ a₂ m₂) ↔ C = ∅) ∧
    (¬ IsRelPrime (Hres P₁ Q₁ a₁ m₁) (Hres P₂ Q₂ a₂ m₂) ↔ C.Infinite) ∧
    (IsRelPrime (Hres P₁ Q₁ a₁ m₁) (Hres P₂ Q₂ a₂ m₂) ↔
      Polynomial.resultant (Hres P₁ Q₁ a₁ m₁) (Hres P₂ Q₂ a₂ m₂) ≠ 0) :=
  ⟨(theoremD_collision_dichotomy hQ₁ hQ₂ ha₁ hm₁).1,
    (theoremD_collision_dichotomy hQ₁ hQ₂ ha₁ hm₁).2,
    Hres_isRelPrime_iff_resultant_ne_zero hQ₁ ha₁ hm₁⟩

/-- **Theorem 1.7, "pairwise distinct common normalized exponents".** If `H₁, H₂` share a
nonunit factor, the set of common parameters `v` (equivalently of common normalized exponents
`s = D v`) is infinite. -/
theorem theorem_1_7_distinct {P₁ Q₁ P₂ Q₂ : Polynomial k} {a₁ a₂ : k} {m₁ m₂ : ℕ}
    (hQ₁ : 0 < Q₁.natDegree) (hQ₂ : 0 < Q₂.natDegree) (ha₁ : a₁ ≠ 0) (hm₁ : 0 < m₁)
    (H : Polynomial (Polynomial k)) (hH : ¬ IsUnit H)
    (h₁ : H ∣ Hres P₁ Q₁ a₁ m₁) (h₂ : H ∣ Hres P₂ Q₂ a₂ m₂) :
    {v : ℂ | v ≠ 0 ∧ ∃ z₁ z₂ : ℂ,
      (Q₁.map (algebraMap k ℂ)).eval z₁ = (m₁ : ℂ) * v ∧
      (P₁.map (algebraMap k ℂ)).eval z₁ * Complex.exp ((m₁ : ℂ) * v) = (a₁ : ℂ) ∧
      (Q₂.map (algebraMap k ℂ)).eval z₂ = (m₂ : ℂ) * v ∧
      (P₂.map (algebraMap k ℂ)).eval z₂ * Complex.exp ((m₂ : ℂ) * v) = (a₂ : ℂ)}.Infinite :=
  theoremD_infinite_parameters hQ₁ hQ₂ ha₁ hm₁ H hH h₁ h₂

/-- **Theorem 1.7, degenerate coincidences.** Solutions with `t = 0` are exactly the
solutions of `Q(z) = 0`, `P(z) = a`; they are algebraic, and the degenerate pairs are
finitely many. -/
theorem theorem_1_7_degenerate :
    (∀ (P Q : Polynomial ℂ) (a z : ℂ),
      (P.eval z * Complex.exp (Q.eval z) = a ∧ Q.eval z = 0 ↔ Q.eval z = 0 ∧ P.eval z = a)) ∧
    (∀ (Q : Polynomial k), Q ≠ 0 → ∀ z : ℂ,
      (Q.map (algebraMap k ℂ)).eval z = 0 → IsAlgebraic ℚ z) ∧
    (∀ (P₁ Q₁ P₂ Q₂ : Polynomial ℂ) (a₁ a₂ : ℂ), Q₁ ≠ 0 → Q₂ ≠ 0 →
      {z : ℂ × ℂ | (P₁.eval z.1 * Complex.exp (Q₁.eval z.1) = a₁ ∧ Q₁.eval z.1 = 0) ∧
        P₂.eval z.2 * Complex.exp (Q₂.eval z.2) = a₂ ∧ Q₂.eval z.2 = 0}.Finite) :=
  ⟨degenerate_solution_iff, degenerate_solution_algebraic, degenerate_collision_pairs_finite⟩

/-- **Proposition 1.8 (U; collisions within one equation).** `k(P,Q) = k(g)` with
`g ∈ k[X]` (`fieldPQ P Q` is `k(P,Q) ⊆ k(X)`); for transcendental solutions,
`s(z) = s(z') ⟺ g(z) = g(z')`; if `deg g ≥ 2` there are infinitely many such pairs (of
distinct transcendental solutions). The Lean criterion allows any `a ∈ ℂ`; the article
assumes `a ∈ k^×`. -/
theorem proposition_1_8 (P Q : Polynomial k) (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree) :
    (∃ g : Polynomial k, fieldPQ P Q =
      IntermediateField.adjoin k {algebraMap (Polynomial k) (RatFunc k) g}) ∧
    (∀ {g : Polynomial k}, fieldPQ P Q =
        IntermediateField.adjoin k {algebraMap (Polynomial k) (RatFunc k) g} →
      (∀ (a : ℂ) {z z' : ℂ}, ¬ IsAlgebraic ℚ z → ¬ IsAlgebraic ℚ z' →
        (P.map (algebraMap k ℂ)).eval z * Complex.exp ((Q.map (algebraMap k ℂ)).eval z) = a →
        (P.map (algebraMap k ℂ)).eval z' * Complex.exp ((Q.map (algebraMap k ℂ)).eval z') = a →
        ((Q.map (algebraMap k ℂ)).eval z / ((P.natDegree : ℂ) / Q.natDegree) =
            (Q.map (algebraMap k ℂ)).eval z' / ((P.natDegree : ℂ) / Q.natDegree) ↔
          (g.map (algebraMap k ℂ)).eval z = (g.map (algebraMap k ℂ)).eval z')) ∧
      (2 ≤ g.natDegree → ∀ a : k, a ≠ 0 →
        {p : ℂ × ℂ | p.1 ≠ p.2 ∧
          (P.map (algebraMap k ℂ)).eval p.1 * Complex.exp ((Q.map (algebraMap k ℂ)).eval p.1) =
            (a : ℂ) ∧
          (P.map (algebraMap k ℂ)).eval p.2 * Complex.exp ((Q.map (algebraMap k ℂ)).eval p.2) =
            (a : ℂ) ∧
          (Q.map (algebraMap k ℂ)).eval p.1 = (Q.map (algebraMap k ℂ)).eval p.2 ∧
          ¬ IsAlgebraic ℚ p.1 ∧ ¬ IsAlgebraic ℚ p.2}.Infinite)) := by
  refine ⟨?_, fun {g} hg => ⟨fun a => propositionE_poly P Q hP hQ hg a,
    fun hg2 a ha => propositionE_infinite P Q g hP hQ hg hg2 a ha⟩⟩
  obtain ⟨g, hg, -⟩ := exists_poly_generator_PQ P Q hP
  exact ⟨g, hg⟩

/-- **Proposition 1.8, maximality of `g`.** Every common right factor `h` of `P` and `Q` has
`deg h ∣ deg g`. -/
theorem proposition_1_8_maximal {P Q h g : Polynomial k} (P' Q' : Polynomial k)
    (hP : P = P'.comp h) (hQ : Q = Q'.comp h)
    (hg : fieldPQ P Q = IntermediateField.adjoin k {algebraMap (Polynomial k) (RatFunc k) g}) :
    h.natDegree ∣ g.natDegree :=
  natDegree_dvd_generator P' Q' hP hQ hg

/-! ## §2 Exp–log towers -/

/-- **Lemma 2.1 (U).** Every finite reduced tower extends to a reduced tower with union
`𝕃`. -/
theorem lemma_2_1 : ∀ (u : ℕ → ℂ) (n : ℕ),
    (∀ i < n, (u i ∈ towerField u i ∨ Complex.exp (u i) ∈ towerField u i) ∧
      u i ∉ towerSpan u i) →
    ∃ v : ℕ → ℂ, IsReducedTower v ∧ ExhaustsL v ∧ (∀ i < n, v i = u i) :=
  towerExtensionGoal

/-- **Proposition 2.2 (SC).** For a reduced tower with union `𝕃`: (1) `trdeg_k K_n = n`;
(2) `x, e^x ∈ K_n ⟹ x ∈ U_n`, hence `⋃ U_n = 𝕃`. -/
theorem proposition_2_2 (hSC : SchanuelConjecture) : ∀ u : ℕ → ℂ, IsReducedTower u →
    ExhaustsL u →
    (∀ n : ℕ, Algebra.trdeg ℚ (towerField u n) = (n : Cardinal)) ∧
    (∀ (n : ℕ) (x : ℂ), x ∈ towerField u n → Complex.exp x ∈ towerField u n →
      x ∈ towerSpan u n) ∧
    (∀ x : ℂ, x ∈ L ↔ ∃ n, x ∈ towerSpan u n) :=
  towerRankGoal_of_schanuel hSC

/-- **Proposition 2.2(1), second sentence (SC).** At each step exactly one of `u_n, e^{u_n}`
lies in `K_{n}` (Lean indexing), and the other is transcendental over it. Only reducedness up
to `n + 1` is needed. -/
theorem proposition_2_2_step (hSC : SchanuelConjecture) {u : ℕ → ℂ} {n : ℕ}
    (hu : IsReducedUpTo u (n + 1)) :
    (u n ∈ towerField u n ∧ Transcendental (towerField u n) (Complex.exp (u n))) ∨
    (Complex.exp (u n) ∈ towerField u n ∧ Transcendental (towerField u n) (u n)) :=
  tower_step_exactly_one hSC hu

/-- **Proposition 2.3(a) (SC).** `trdeg_{K_n} K_n(b, e^b) ≥ ldim(b/U_n)`, for any finite
reduced tower. (b) is Theorem 1.1. -/
theorem proposition_2_3_a (hSC : SchanuelConjecture) : ∀ (u : ℕ → ℂ) (n : ℕ),
    IsReducedUpTo u n → ∀ (m : ℕ) (b : Fin m → ℂ),
    ldimMod (towerSpan u n) b ≤
      Algebra.trdeg (towerField u n) (expFieldOver (towerField u n) b) :=
  towerRelativeRankGoal_of_schanuel hSC

/-- **Lemma 2.4 (SC; relative descent).** Let `p ∈ K_n[X,Y]`, `t ∈ 𝕃`, `p(t, e^t) = 0`. Then
`t ∈ U_n`, or `p(t, Y) ≡ 0`, or `p(X, e^t) ≡ 0`. Variables `0, 1` are `X, Y`. -/
theorem lemma_2_4 (hSC : SchanuelConjecture) : ∀ (u : ℕ → ℂ), IsReducedTower u →
    ExhaustsL u →
    ∀ (n : ℕ) (p : MvPolynomial (Fin 2) (towerField u n)) (t : ℂ), t ∈ L →
      MvPolynomial.eval₂ (algebraMap (towerField u n) ℂ)
        (fun i => if i = 0 then t else Complex.exp t) p = 0 →
      t ∈ towerSpan u n ∨
      MvPolynomial.eval₂ ((Polynomial.C : ℂ →+* Polynomial ℂ).comp
        (algebraMap (towerField u n) ℂ))
        (fun i => if i = 0 then Polynomial.C t else Polynomial.X) p = 0 ∨
      MvPolynomial.eval₂ ((Polynomial.C : ℂ →+* Polynomial ℂ).comp
        (algebraMap (towerField u n) ℂ))
        (fun i => if i = 0 then Polynomial.X else Polynomial.C (Complex.exp t)) p = 0 :=
  relativeDescentGoal_of_schanuel hSC

/-- **Corollary 2.5 (SC; Lin for `k`-curves).** If `f ∈ k[X,Y]` is irreducible and involves
both variables, and `f(α, e^α) = 0` with `α ≠ 0`, then `α ∉ 𝕃`. -/
theorem corollary_2_5 (hSC : SchanuelConjecture) (f : MvPolynomial (Fin 2) k)
    (hf : Irreducible f) (hX : 0 < MvPolynomial.degreeOf 0 f)
    (hY : 0 < MvPolynomial.degreeOf 1 f) (α : ℂ) (hα : α ≠ 0)
    (h : MvPolynomial.eval₂ (algebraMap k ℂ)
      (fun i => if i = 0 then α else Complex.exp α) f = 0) : α ∉ L :=
  lin_curve_not_mem_L hSC f hf hX hY α hα h

/-! ## §3 Linear relations modulo `𝕃` -/

/-- **Lemma 3.1 (U; norms)**, one linear form at a time. Let `T` be algebraically independent
over `K` (char 0), `𝒯 = ∑ q_i T_i + c` with `q ≠ 0` rational and `c ∈ K`, and let `ζ` be a root
of `Q(X) − 𝒯`. Then there is `K' ⊇ K` with `K'(𝒯) = K(T)`, and over `H = K'(𝒯)`:
`Q(X) − 𝒯` is irreducible, `[H(ζ) : H] = deg Q`, and
`N_{H(ζ)/H}(P(ζ)) = κ · R(𝒯)`, with `R(T) = ∏_{P(ρ)=0} (T − Q(ρ))` (`exponentRootPolynomial`)
and the explicit constant `κ` below. The article's field `F = K(T₁,…,T_m)` is `H` here. -/
theorem lemma_3_1 {K : Type*} [Field K] [CharZero K] [Algebra K ℂ] {m : ℕ} (T : Fin m → ℂ)
    (hT : AlgebraicIndependent K T) (q : Fin m → ℚ) (hq : q ≠ 0) (c : K)
    (P Q : Polynomial K) (hQ : 0 < Q.natDegree) (ζ : ℂ)
    (hζ : Polynomial.aeval ζ Q = ∑ i, (q i : ℂ) * T i + algebraMap K ℂ c) :
    ∃ K' : IntermediateField K ℂ,
      IntermediateField.restrictScalars K
          (IntermediateField.adjoin K' {∑ i, (q i : ℂ) * T i + algebraMap K ℂ c}) =
        IntermediateField.adjoin K (Set.range T) ∧
      let t := Polynomial.aeval ζ (Q.map (algebraMap K K'))
      let H := IntermediateField.adjoin K' {t}
      let J := IntermediateField.adjoin H {ζ}
      let qH := (Q.map (algebraMap K K')).map (algebraMap K' H) -
        Polynomial.C (IntermediateField.AdjoinSimple.gen K' t)
      let p := (P.map (algebraMap K K')).map (algebraMap K' H)
      let P' := (P.map (algebraMap K K')).map (algebraMap K' ℂ)
      let Q' := (Q.map (algebraMap K K')).map (algebraMap K' ℂ)
      t = ∑ i, (q i : ℂ) * T i + algebraMap K ℂ c ∧
      Irreducible qH ∧ Module.finrank H J = Q.natDegree ∧
      algebraMap H ℂ (Algebra.norm H
          (Polynomial.aeval (IntermediateField.AdjoinSimple.gen H ζ) p)) =
        (-1) ^ (Q'.natDegree * P'.natDegree) *
            (P'.leadingCoeff ^ Q'.natDegree * (-1) ^ P'.natDegree) /
            Q'.leadingCoeff ^ P'.natDegree *
          (exponentRootPolynomial P' Q').eval t :=
  lemma31_multivariable T hT q hq c P Q hQ ζ hζ

/-- **Example 3.2 (SC; algebraic shifts).** For `(z+1)e^z = a`, `a ∈ k^×`, `z ≠ 0`:
`w = z + 1` solves `we^w = ea ∈ 𝕃^×`, `z, w ∉ 𝕃`, and `w − z = 1`. -/
theorem example_3_2_shifts (hSC : SchanuelConjecture) {a z : ℂ} (ha : IsAlgebraic ℚ a)
    (ha0 : a ≠ 0) (hz : z ≠ 0) (h : (z + 1) * Complex.exp z = a) :
    (z + 1) * Complex.exp (z + 1) = Complex.exp 1 * a ∧ Complex.exp 1 * a ∈ L ∧
      z ∉ L ∧ z + 1 ∉ L ∧ (z + 1) - z = 1 :=
  example_3_2 hSC ha ha0 hz h

/-! ## §4 Consequences -/

/-- **Corollary 4.1 (SC).** `α ∈ k^p` and `λ ∈ ℂ^q` each `ℚ`-linearly independent, with
`e^{λ_l}` algebraic; under the hypotheses of Theorem 1.4,
`trdeg_k k(e^α, λ, z) = p + q + #{s_j}`. Written over `ℚ`, which has the same transcendence
degree since `k/ℚ` is algebraic. `e^{λ_l} ≠ 0` is automatic. -/
theorem corollary_4_1 (hSC : SchanuelConjecture) {p q n : ℕ} (α : Fin p → ℂ)
    (lam : Fin q → ℂ) (E : EqFamily n) (hα : ∀ i, IsAlgebraic ℚ (α i))
    (hαli : LinearIndependent ℚ α) (hlam : ∀ l, IsAlgebraic ℚ (Complex.exp (lam l)))
    (hlamli : LinearIndependent ℚ lam) (ha : ∀ j, IsAlgebraic ℚ (E.a j))
    (ht : ∀ j, E.t j ≠ 0) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      (Set.range (Complex.exp ∘ α) ∪ Set.range lam ∪ Set.range E.z)) =
      ((p + q + (Finset.univ.image E.s).card : ℕ) : Cardinal) :=
  corollary41_of_schanuel hSC α lam E hα hαli hlam hlamli ha ht

/-- **Corollary 4.1, last sentence.** `trdeg_k k(e, π, z) = 2 + #{s_j}` (with `α = 1`,
`λ = iπ`). -/
theorem corollary_4_1_e_pi (hSC : SchanuelConjecture) {n : ℕ} (E : EqFamily n)
    (ha : ∀ j, IsAlgebraic ℚ (E.a j)) (ht : ∀ j, E.t j ≠ 0) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      (Set.range (Complex.exp ∘ ![(1 : ℂ)]) ∪ Set.range ![(Real.pi : ℂ) * Complex.I] ∪
        Set.range E.z)) =
      ((1 + 1 + (Finset.univ.image E.s).card : ℕ) : Cardinal) :=
  corollary41_e_pi hSC E ha ht

/-- **Corollary 4.2 (SC; Lambert).** Distinct `w_j ∉ 𝕃` with `w_j e^{w_j} ∈ 𝕃^×` are
algebraically independent over `𝕃`. (The second sentence is Theorem 1.4(a) with `P = Q = X`.) -/
theorem corollary_4_2 (hSC : SchanuelConjecture) : ∀ (n : ℕ) (w : Fin n → ℂ),
    Function.Injective w → (∀ j, w j * Complex.exp (w j) ∈ L) →
    (∀ j, w j * Complex.exp (w j) ≠ 0) → (∀ j, w j ∉ L) → AlgebraicIndependent L w :=
  lambertIndependenceGoal_of_schanuel hSC

/-- **Remark 4.3 (U; Gelfond–Schneider).** Without (SC): `x_N ∈ k ⟺ x_N ∈ ℕ ⟺ N = m^m`. -/
theorem remark_4_3 : ∀ (N : ℕ), 2 ≤ N → ∀ x : ℝ, 1 < x → Real.rpow x x = (N : ℝ) →
    (((x : ℂ) ∈ k ↔ ∃ m : ℕ, x = (m : ℝ)) ∧ ((x : ℂ) ∈ k ↔ ∃ m : ℕ, 2 ≤ m ∧ N = m ^ m)) :=
  unconditional_self_power

/-- **§4, proof of Theorem 1.6 (U).** `log N ≠ π`, since `e^π` is transcendental
(Gelfond–Schneider). -/
theorem section_4_exp_pi : Transcendental ℚ (Complex.exp (Real.pi : ℂ)) ∧
    ∀ N : ℕ, 1 ≤ N → Real.log N ≠ Real.pi :=
  ⟨transcendental_exp_pi, log_nat_ne_pi⟩

/-- **Corollary 4.4 (SC).** For transcendental solutions of one equation with `a ∈ k^×`,
`trdeg_𝕃 𝕃(z) = #{g(z_j)}`; if `gcd(deg P, deg Q) = 1` then `deg g = 1` and distinct
transcendental solutions are algebraically independent over `𝕃`. -/
theorem corollary_4_4 (hSC : SchanuelConjecture) (P Q : Polynomial k)
    (hP : 0 < P.natDegree) (hQ : 0 < Q.natDegree) (a : k) (ha : a ≠ 0) {n : ℕ}
    (z : Fin n → ℂ) (hz : ∀ j, ¬ IsAlgebraic ℚ (z j))
    (heq : ∀ j, (P.map (algebraMap k ℂ)).eval (z j) *
      Complex.exp ((Q.map (algebraMap k ℂ)).eval (z j)) = (a : ℂ)) :
    (∀ {g : Polynomial k}, fieldPQ P Q =
        IntermediateField.adjoin k {algebraMap (Polynomial k) (RatFunc k) g} →
      Algebra.trdeg L (IntermediateField.adjoin L (Set.range z)) =
        ((Finset.univ.image (fun j => (g.map (algebraMap k ℂ)).eval (z j))).card : Cardinal) ∧
      (P.natDegree.Coprime Q.natDegree → g.natDegree = 1)) ∧
    (P.natDegree.Coprime Q.natDegree → Function.Injective z → AlgebraicIndependent L z) :=
  ⟨fun hg => ⟨trdeg_eq_card_generator_values_of_schanuel hSC P Q hP hQ hg a ha z hz heq,
      fun hc => natDegree_generator_coprime hc hg⟩,
    fun hc hinj => independence_coprime_of_schanuel hSC P Q hP hQ hc a ha z hinj hz heq⟩

/-- **Corollary 4.5 (SC; Marker's curves `P(X)Y − a`).** For `P ∈ k[X]` nonconstant and
`a ∈ k^×`, distinct nonzero solutions of `P(z)e^z = a` are algebraically independent over
`𝕃`. -/
theorem corollary_4_5 (hSC : SchanuelConjecture) {n : ℕ} (P : Polynomial ℂ)
    (hP : 0 < P.natDegree) (hPalg : ∀ i, IsAlgebraic ℚ (P.coeff i)) {a : ℂ}
    (ha : IsAlgebraic ℚ a) (ha0 : a ≠ 0) (z : Fin n → ℂ) (hinj : Function.Injective z)
    (hz : ∀ j, z j ≠ 0) (heq : ∀ j, P.eval (z j) * Complex.exp (z j) = a) :
    AlgebraicIndependent L z :=
  marker_independence_of_schanuel hSC P hP hPalg ha ha0 z hinj hz heq

/-- **§1, binomial criterion (U).** For `P ∈ k[X]` nonconstant and `a ∈ k^×`, the curve
`P(X)Y − a` is imprimitive (some `P(mX)Y^m − a`, `m ≠ 0`, is reducible) iff `P = c R^ℓ`
with `ℓ ≥ 2`. `MarkerPrimitive P a` says that all these curves are irreducible, for `m > 0`
and, after inverting `Y`, for `m < 0`. -/
theorem binomial_criterion_section_1 (P : Polynomial k) (hP : 0 < P.natDegree) (a : k) (ha : a ≠ 0) :
    ¬ MarkerPrimitive P a ↔ ∃ (c : k) (R : Polynomial k) (ℓ : ℕ), 2 ≤ ℓ ∧ P = Polynomial.C c * R ^ ℓ :=
  binomial_criterion P hP a ha

/-- §6: the normalized-exponent definition and the common-parameter definition of
a nondegenerate collision agree whenever `m_j = D δ_j`. -/
theorem normalized_collision_iff {t₁ t₂ δ₁ δ₂ D m₁ m₂ : ℂ}
    (hδ₁ : δ₁ ≠ 0) (hδ₂ : δ₂ ≠ 0) (hD : D ≠ 0)
    (hm₁ : m₁ = D * δ₁) (hm₂ : m₂ = D * δ₂) :
    (t₁ / δ₁ = t₂ / δ₂ ∧ t₁ ≠ 0 ∧ t₂ ≠ 0) ↔
      ∃ v : ℂ, v ≠ 0 ∧ t₁ = m₁ * v ∧ t₂ = m₂ * v := by
  subst m₁
  subst m₂
  constructor
  · rintro ⟨hs, ht₁, ht₂⟩
    refine ⟨t₁ / δ₁ / D, div_ne_zero (div_ne_zero ht₁ hδ₁) hD, ?_, ?_⟩
    · field_simp <;> ring
    · rw [hs]
      field_simp <;> ring
  · rintro ⟨v, hv, rfl, rfl⟩
    refine ⟨?_, mul_ne_zero (mul_ne_zero hD hδ₁) hv,
      mul_ne_zero (mul_ne_zero hD hδ₂) hv⟩
    field_simp <;> ring

/-- §6: the common normalized exponent is `s = D v`. -/
theorem normalized_collision_value {t δ D m v : ℂ} (hδ : δ ≠ 0)
    (hm : m = D * δ) (ht : t = m * v) : t / δ = D * v := by
  rw [ht, hm]
  field_simp <;> ring

end LambertSchanuel.Paper

import Mathlib

/-! # Specialization core for Lang's linear disjointness theorem

Pure algebra, no `ℂ`. Let `K ⊆ L` be fields with `K` infinite and algebraically closed in `L`.
Let `A, B ∈ L[U]` with `B ≠ 0`, and suppose `y = A / B` is a root of a nonzero
`μ ∈ K[U][Y]`, in the cleared form `Σ μ_i A^i B^{N-i} = 0`. Then `A / B ∈ K(U)`:
there are `A', B' ∈ K[U]`, `B' ≠ 0`, with `A B' = B A'`.

Proof. Decompose the coefficients of `A, B` along a `K`-linearly independent family
`(e_β) ⊆ L`: `A = Σ e_β A_β`, `B = Σ e_β B_β` with `A_β, B_β ∈ K[U]`. At every point
`a ∈ K^U` where `B_{β₀}(a) ≠ 0` and the leading coefficient of `μ` does not vanish,
`A(a) / B(a)` is algebraic over `K`, hence lies in `K`, and comparing coordinates gives
`A_β(a) B_γ(a) = A_γ(a) B_β(a)`. Since `K` is infinite, these identities hold in `K[U]`, so
`A B_{β₀} = B A_{β₀}`. -/
namespace LambertSchanuel

open MvPolynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Infinite K] {σ : Type*}

theorem eval_map_algebraMap (a : σ → K) (P : MvPolynomial σ K) :
    eval (algebraMap K L ∘ a) (map (algebraMap K L) P) = algebraMap K L (eval a P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem specialization_core
    (hclosed : ∀ x : L, IsAlgebraic K x → ∃ c : K, algebraMap K L c = x)
    (A B : MvPolynomial σ L) (hB : B ≠ 0) (μ : Polynomial (MvPolynomial σ K)) (hμ : μ ≠ 0)
    (hΨ : ∑ i ∈ Finset.range (μ.natDegree + 1),
      map (algebraMap K L) (μ.coeff i) * A ^ i * B ^ (μ.natDegree - i) = 0) :
    ∃ A' B' : MvPolynomial σ K, B' ≠ 0 ∧
      A * map (algebraMap K L) B' = B * map (algebraMap K L) A' := by
  classical
  set f := algebraMap K L with hf
  -- a linearly independent family spanning the coefficients
  let S : Set L := ↑(A.support.image A.coeff ∪ B.support.image B.coeff)
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent K S
  have hbfin : b.Finite := (Finset.finite_toSet _).subset hbS
  let _ : Fintype b := hbfin.fintype
  let V := Submodule.span K (Set.range ((↑) : b → L))
  have hV : V = Submodule.span K S := by
    simp only [V, Subtype.range_coe]
    exact hspan
  let bs := Module.Basis.span hli
  let coord : L → b → K := fun x β => if h : x ∈ V then bs.repr ⟨x, h⟩ β else 0
  have hcoord0 : ∀ β, coord 0 β = 0 := by
    intro β
    simp only [coord, dite_cond_eq_true (eq_true V.zero_mem)]
    have : (⟨0, V.zero_mem⟩ : V) = 0 := rfl
    rw [this, map_zero]
    rfl
  have hdecomp : ∀ x ∈ V, x = ∑ β : b, (β : L) * f (coord x β) := by
    intro x hx
    have h1 := congrArg Subtype.val (bs.sum_repr ⟨x, hx⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Module.Basis.span_apply] at h1
    conv_lhs => rw [← h1]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [coord, dif_pos hx, Algebra.smul_def, hf]
    rw [Module.Basis.span_apply]
    ring
  have hmemA : ∀ m, A.coeff m ∈ V := by
    intro m
    by_cases hm : m ∈ A.support
    · rw [hV]
      apply Submodule.subset_span
      simp only [S, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.mem_coe]
      exact Or.inl ⟨m, hm, rfl⟩
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact V.zero_mem
  have hmemB : ∀ m, B.coeff m ∈ V := by
    intro m
    by_cases hm : m ∈ B.support
    · rw [hV]
      apply Submodule.subset_span
      simp only [S, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.mem_coe]
      exact Or.inr ⟨m, hm, rfl⟩
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact V.zero_mem
  -- coordinate polynomials
  let Aβ : b → MvPolynomial σ K := fun β =>
    ∑ m ∈ A.support, monomial m (coord (A.coeff m) β)
  let Bβ : b → MvPolynomial σ K := fun β =>
    ∑ m ∈ B.support, monomial m (coord (B.coeff m) β)
  have hAβcoeff : ∀ β m, (Aβ β).coeff m = coord (A.coeff m) β := by
    intro β m
    simp only [Aβ, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq' A.support m]
    split_ifs with hm
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hm, hcoord0]
  have hBβcoeff : ∀ β m, (Bβ β).coeff m = coord (B.coeff m) β := by
    intro β m
    simp only [Bβ, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq' B.support m]
    split_ifs with hm
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hm, hcoord0]
  have hA : A = ∑ β : b, C (β : L) * map f (Aβ β) := by
    ext m
    rw [coeff_sum]
    simp only [coeff_C_mul, coeff_map, hAβcoeff]
    exact hdecomp _ (hmemA m)
  have hBdec : B = ∑ β : b, C (β : L) * map f (Bβ β) := by
    ext m
    rw [coeff_sum]
    simp only [coeff_C_mul, coeff_map, hBβcoeff]
    exact hdecomp _ (hmemB m)
  have hlin : ∀ g : b → K, ∑ β : b, (β : L) * f (g β) = 0 → ∀ β, g β = 0 := by
    intro g hg
    apply Fintype.linearIndependent_iff.mp hli g
    simpa [Algebra.smul_def, mul_comm] using hg
  have hevalDec : ∀ (a : σ → K) (P : b → MvPolynomial σ K),
      eval (f ∘ a) (∑ β : b, C (β : L) * map f (P β)) = ∑ β : b, (β : L) * f (eval a (P β)) := by
    intro a P
    simp only [map_sum, map_mul, eval_C, hf, eval_map_algebraMap]
  -- a nonzero coordinate of `B`
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀, Bβ β₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hB
    rw [hBdec]
    simp [hall]
  set N := μ.natDegree with hN
  have hlead : μ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hμ
  -- pointwise proportionality
  have hpoint : ∀ a : σ → K, eval a (Bβ β₀) ≠ 0 → eval a μ.leadingCoeff ≠ 0 →
      ∃ c : K, ∀ β, eval a (Aβ β) = c * eval a (Bβ β) := by
    intro a hBa hla
    have hBa' : eval (f ∘ a) B ≠ 0 := by
      intro h0
      rw [hBdec, hevalDec] at h0
      exact hBa (hlin _ h0 β₀)
    set x := eval (f ∘ a) A / eval (f ∘ a) B
    let q : Polynomial K := μ.map (eval a)
    have hq0 : q ≠ 0 := by
      intro h0
      apply hla
      have h1 : q.coeff N = eval a μ.leadingCoeff := by
        simp only [q, Polynomial.coeff_map]
        rfl
      rw [h0, Polynomial.coeff_zero] at h1
      exact h1.symm
    have hqdeg : q.natDegree ≤ N := Polynomial.natDegree_map_le
    have hqx : Polynomial.aeval x q = 0 := by
      have hsum : Polynomial.aeval x q * eval (f ∘ a) B ^ N =
          eval (f ∘ a) (∑ i ∈ Finset.range (μ.natDegree + 1),
            map (algebraMap K L) (μ.coeff i) * A ^ i * B ^ (μ.natDegree - i)) := by
        simp only [map_sum, map_mul, map_pow, eval_map_algebraMap]
        rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hqdeg), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp only [q, Polynomial.coeff_map, Algebra.smul_def, x, div_pow]
        rw [show eval (f ∘ a) B ^ N = eval (f ∘ a) B ^ i * eval (f ∘ a) B ^ (N - i) by
          rw [← pow_add, Nat.add_sub_cancel' hiN]]
        field_simp
        simp only [hf, eval_map_algebraMap, ← hN]
        ring
      rw [hΨ, map_zero] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right (pow_ne_zero _ hBa')
    obtain ⟨c, hc⟩ := hclosed x ⟨q, hq0, hqx⟩
    refine ⟨c, ?_⟩
    have hAx : eval (f ∘ a) A = f c * eval (f ∘ a) B := by
      rw [hc]
      exact (div_mul_cancel₀ _ hBa').symm
    have h2 : ∑ β : b, (β : L) * f (eval a (Aβ β) - c * eval a (Bβ β)) = 0 := by
      have e1 := hevalDec a Aβ
      have e2 := hevalDec a Bβ
      rw [← hA] at e1
      rw [← hBdec] at e2
      simp only [map_sub, map_mul, mul_sub, Finset.sum_sub_distrib]
      rw [← e1, hAx, e2, Finset.mul_sum]
      rw [sub_eq_zero]
      refine Finset.sum_congr rfl fun β _ => by ring
    intro β
    exact sub_eq_zero.mp (hlin _ h2 β)
  -- polynomial identities
  have hident : ∀ β γ, Aβ β * Bβ γ = Aβ γ * Bβ β := by
    intro β γ
    have hP : (Aβ β * Bβ γ - Aβ γ * Bβ β) * Bβ β₀ * μ.leadingCoeff = 0 := by
      apply MvPolynomial.funext
      intro a
      simp only [map_mul, map_sub, map_zero]
      by_cases h1 : eval a (Bβ β₀) = 0
      · simp [h1]
      by_cases h2 : eval a μ.leadingCoeff = 0
      · simp [h2]
      obtain ⟨c, hc⟩ := hpoint a h1 h2
      rw [hc β, hc γ]
      ring
    have h3 := (mul_eq_zero.mp hP).resolve_right hlead
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hβ₀)
  refine ⟨Aβ β₀, Bβ β₀, hβ₀, ?_⟩
  rw [hA, hBdec, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [mul_assoc, mul_assoc, ← map_mul, ← map_mul, hident β β₀, mul_comm (Bβ β)]

end LambertSchanuel

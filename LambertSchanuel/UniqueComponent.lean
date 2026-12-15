import LambertSchanuel.CompositionFactor

/-! # §5: the point `γ_c` lies on a unique component of `Γ_c`

For a class `J` (indexed by a finite type `ι`), the variety `Γ_c ⊂ 𝔸^J × 𝔸¹ × 𝔾_m` is cut out
over a field `K` by
`Q_j(x_j) = m_j v + c_j`, `P_j(x_j) y^{m_j} = β_j` (`j ∈ J`).
In ideal terms: `Γ_c = V(gammaIdeal)` in the coordinates `x_j` (`Sum.inl j`), `v` (`Sum.inr 0`),
`y` (`Sum.inr 1`). A complex point `γ` of `Γ_c` with `v` transcendental over `K` has vanishing
ideal `𝔭 = ker(eval γ)`, and

* `𝔭` is the only prime between `gammaIdeal` and `𝔭` (`unique_component`); so `𝔭` is a minimal
  prime of `gammaIdeal` — an irreducible component `Z_c` of `Γ_c` — and it is the only component
  through `γ`;
* every coordinate of `γ` is algebraic over `K(v)`, so `Z_c` is a curve (`curve_point`).

The argument replaces the dimension count of the article by a direct one: in `K[Γ_c]/𝔮` every
element is algebraic over `K[v]`, and `v` stays transcendental, so evaluation at `γ` is injective
on `K[Γ_c]/𝔮`. Unconditional. -/
namespace LambertSchanuel

open MvPolynomial

section General

variable {K : Type*} [Field K]

/-- If every element of a domain `R` is algebraic over `K[w]` (`K[V]` acting through `V ↦ w`)
and `ε : R →ₐ[K] T` sends `w` to an element transcendental over `K`, then `ε` is injective. -/
theorem injective_of_isAlgebraic_polynomial {R T : Type*} [CommRing R] [IsDomain R] [Algebra K R]
    [CommRing T] [Algebra K T] [Algebra (Polynomial K) R] (w : R)
    (hB : ∀ b, algebraMap (Polynomial K) R b = Polynomial.aeval w b)
    (halg : ∀ r : R, IsAlgebraic (Polynomial K) r) (ε : R →ₐ[K] T)
    (hw : Transcendental K (ε w)) : Function.Injective ε := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  by_contra hr0
  obtain ⟨p, hp0, hpr⟩ := halg r
  set n := p.natTrailingDegree
  obtain ⟨q, hq⟩ : Polynomial.X ^ n ∣ p :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hq0 : q.coeff 0 ≠ 0 := by
    have h1 : p.coeff n = q.coeff 0 := by
      rw [hq, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
    rw [← h1]
    exact mt Polynomial.trailingCoeff_eq_zero.mp hp0
  have hqr : Polynomial.aeval r q = 0 := by
    rw [hq, map_mul, map_pow, Polynomial.aeval_X] at hpr
    exact (mul_eq_zero.mp hpr).resolve_left (pow_ne_zero _ hr0)
  have key : ε (Polynomial.aeval r q) = Polynomial.aeval (ε w) (q.coeff 0) := by
    rw [Polynomial.aeval_def,
      show ε (Polynomial.eval₂ (algebraMap (Polynomial K) R) r q) =
        (ε : R →+* T) (Polynomial.eval₂ (algebraMap (Polynomial K) R) r q) from rfl,
      Polynomial.hom_eval₂, show (ε : R →+* T) r = 0 from hr, Polynomial.eval₂_at_zero]
    simp only [RingHom.coe_comp, Function.comp_apply, hB]
    exact (Polynomial.aeval_algHom_apply ε w _).symm
  rw [hqr, map_zero] at key
  exact hw ⟨q.coeff 0, hq0, key.symm⟩

end General

section Gamma

variable {K : Type*} [Field K] {ι : Type*}

/-- Coordinates: `x_j = X (inl j)`, `v = X (inr 0)`, `y = X (inr 1)`. -/
abbrev Coord (ι : Type*) := ι ⊕ Fin 2

variable (Q P : ι → Polynomial K) (m : ι → ℕ) (c β : ι → K)

/-- `Q_j(x_j) - m_j v - c_j`. -/
noncomputable def qEq (j : ι) : MvPolynomial (Coord ι) K :=
  Polynomial.aeval (X (Sum.inl j)) (Q j) - C (m j : K) * X (Sum.inr 0) - C (c j)

/-- `P_j(x_j) y^{m_j} - β_j`. -/
noncomputable def pEq (j : ι) : MvPolynomial (Coord ι) K :=
  Polynomial.aeval (X (Sum.inl j)) (P j) * X (Sum.inr 1) ^ m j - C (β j)

/-- The ideal of `Γ_c`. -/
noncomputable def gammaIdeal : Ideal (MvPolynomial (Coord ι) K) :=
  Ideal.span (Set.range (qEq Q m c) ∪ Set.range (pEq P m β))

variable {Q P m c β}

/-- **§5, uniqueness of the component.** -/
theorem unique_component [Nonempty ι] {T : Type*} [CommRing T] [Algebra K T]
    (γ : Coord ι → T) (hQ : ∀ j, 0 < (Q j).natDegree) (hβ : ∀ j, β j ≠ 0)
    (hm : ∀ j, 0 < m j) (hv : Transcendental K (γ (Sum.inr 0)))
    (𝔮 : Ideal (MvPolynomial (Coord ι) K)) [h𝔮 : 𝔮.IsPrime]
    (hJ : gammaIdeal Q P m c β ≤ 𝔮) (hq : 𝔮 ≤ RingHom.ker (aeval γ)) :
    𝔮 = RingHom.ker (aeval γ) := by
  classical
  refine le_antisymm hq fun f hf => ?_
  let R := MvPolynomial (Coord ι) K ⧸ 𝔮
  let mk : MvPolynomial (Coord ι) K →ₐ[K] R := Ideal.Quotient.mkₐ K 𝔮
  let ε : R →ₐ[K] T := Ideal.Quotient.liftₐ 𝔮 (aeval γ) (fun a ha => hq ha)
  have hε : ∀ g, ε (mk g) = aeval γ g := fun g => rfl
  let w : R := mk (X (Sum.inr 0))
  letI : Algebra (Polynomial K) R := (Polynomial.aeval w).toRingHom.toAlgebra
  have hB : ∀ b, algebraMap (Polynomial K) R b = Polynomial.aeval w b := fun b => rfl
  have hK : ∀ a : K, algebraMap K R a = algebraMap (Polynomial K) R (Polynomial.C a) := by
    intro a; rw [hB, Polynomial.aeval_C]
  have eC : ∀ a : K, mk (C a) = algebraMap K R a := fun a => by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have eA : ∀ (i : Coord ι) (F : Polynomial K),
      mk (Polynomial.aeval (X i) F) = Polynomial.aeval (mk (X i)) F :=
    fun i F => (Polynomial.aeval_algHom_apply mk _ _).symm
  have hzero : ∀ g ∈ gammaIdeal Q P m c β, mk g = 0 := fun g hg =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hJ hg)
  have hqj : ∀ j, mk (qEq Q m c j) = 0 := fun j =>
    hzero _ (Ideal.subset_span (Or.inl ⟨j, rfl⟩))
  have hpj : ∀ j, mk (pEq P m β j) = 0 := fun j =>
    hzero _ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
  let A := Subalgebra.algebraicClosure (Polynomial K) R
  -- `v` is algebraic
  have hvA : w ∈ A := by
    show IsAlgebraic _ w
    have : algebraMap (Polynomial K) R Polynomial.X = w := by rw [hB, Polynomial.aeval_X]
    rw [← this]; exact isAlgebraic_algebraMap _
  -- each `x_j` is algebraic: it is a root of `Q_j(T) - (m_j V + c_j)`
  have hxA : ∀ j, mk (X (Sum.inl j)) ∈ A := by
    intro j
    show IsAlgebraic _ _
    let pj : Polynomial (Polynomial K) := (Q j).map Polynomial.C -
      Polynomial.C (Polynomial.C (m j : K) * Polynomial.X + Polynomial.C (c j))
    refine ⟨pj, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p => p.coeff (Q j).natDegree) h0
      simp only [pj, Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C,
        Polynomial.coeff_zero, if_neg (hQ j).ne', sub_zero] at hc
      exact (Polynomial.leadingCoeff_ne_zero.mpr
        (Polynomial.ne_zero_of_natDegree_gt (hQ j))) (Polynomial.C_injective (by simpa using hc))
    · have h := hqj j
      simp only [qEq, map_sub, map_mul, eA, eC] at h
      have hmap : Polynomial.aeval (mk (X (Sum.inl j))) ((Q j).map Polynomial.C) =
          Polynomial.aeval (mk (X (Sum.inl j))) (Q j) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
        congr 1
        exact RingHom.ext fun a => by
          rw [RingHom.coe_comp, Function.comp_apply, hB, Polynomial.aeval_C]
      rw [map_sub, hmap, Polynomial.aeval_C, hB]
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      linear_combination h
  -- polynomial expressions in `x_j` are algebraic
  have haeval : ∀ j (F : Polynomial K), Polynomial.aeval (mk (X (Sum.inl j))) F ∈ A := by
    intro j F
    rw [Polynomial.aeval_eq_sum_range]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def, hK]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.pow_mem _ (hxA j) _)
  -- `y` is algebraic: `P_j(x_j)` is invertible with inverse `β_j⁻¹ y^{m_j}`
  have hyA : mk (X (Sum.inr 1)) ∈ A := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    set Pb := Polynomial.aeval (mk (X (Sum.inl j))) (P j)
    set y := mk (X (Sum.inr 1))
    have hrel : Pb * y ^ m j = algebraMap K R (β j) := by
      have h := hpj j
      simp only [pEq, map_sub, map_mul, map_pow, eA, eC] at h
      linear_combination h
    letI : Invertible Pb :=
      { invOf := algebraMap K R (β j)⁻¹ * y ^ m j
        invOf_mul_self := by
          rw [mul_assoc, mul_comm (y ^ m j), hrel, ← map_mul, inv_mul_cancel₀ (hβ j), map_one]
        mul_invOf_self := by
          rw [mul_comm, mul_assoc, mul_comm (y ^ m j), hrel, ← map_mul,
            inv_mul_cancel₀ (hβ j), map_one] }
    have hinv : IsAlgebraic (Polynomial K) (⅟Pb) := (haeval j (P j)).invOf
    have hym : y ^ m j = algebraMap K R (β j) * ⅟Pb := by
      show y ^ m j = algebraMap K R (β j) * (algebraMap K R (β j)⁻¹ * y ^ m j)
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hβ j), map_one, one_mul]
    have : IsAlgebraic (Polynomial K) (y ^ m j) := by
      rw [hym, hK]
      exact (isAlgebraic_algebraMap _).mul hinv
    exact this.of_pow (hm j)
  -- hence every element of `R` is algebraic over `K[v]`
  have hall : ∀ r : R, IsAlgebraic (Polynomial K) r := by
    intro r
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
    show mk g ∈ A
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [eC, hK]; exact Subalgebra.algebraMap_mem _ _
    | add g₁ g₂ h₁ h₂ => rw [map_add]; exact Subalgebra.add_mem _ h₁ h₂
    | mul_X g i h =>
      rw [map_mul]
      refine Subalgebra.mul_mem _ h ?_
      rcases i with j | i
      · exact hxA j
      · fin_cases i
        · exact hvA
        · exact hyA
  have hinj := injective_of_isAlgebraic_polynomial w hB hall ε (by
    show Transcendental K (aeval γ (X (Sum.inr 0)))
    rwa [aeval_X])
  have : mk f = 0 := hinj (by rw [hε, map_zero]; exact hf)
  exact Ideal.Quotient.eq_zero_iff_mem.mp this

/-- Evaluating the defining polynomials of `Γ_c` at a point. -/
theorem aeval_qEq {T : Type*} [CommRing T] [Algebra K T] (γ : Coord ι → T) (j : ι) :
    aeval γ (qEq Q m c j) =
      Polynomial.aeval (γ (Sum.inl j)) (Q j) - (m j : T) * γ (Sum.inr 0) - algebraMap K T (c j) := by
  simp [qEq, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_C]

theorem aeval_pEq {T : Type*} [CommRing T] [Algebra K T] (γ : Coord ι → T) (j : ι) :
    aeval γ (pEq P m β j) =
      Polynomial.aeval (γ (Sum.inl j)) (P j) * γ (Sum.inr 1) ^ m j - algebraMap K T (β j) := by
  simp [pEq, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_C]

/-- **§5, `Z_c` is a curve.** Every coordinate of a point of `Γ_c` is algebraic over `K(v)`. -/
theorem curve_point [Nonempty ι] {T : Type*} [Field T] [Algebra K T] (γ : Coord ι → T)
    (hQ : ∀ j, 0 < (Q j).natDegree) (hβ : ∀ j, β j ≠ 0) (hm : ∀ j, 0 < m j)
    (hγ : gammaIdeal Q P m c β ≤ RingHom.ker (aeval γ)) (i : Coord ι) :
    IsAlgebraic (IntermediateField.adjoin K {γ (Sum.inr 0)}) (γ i) := by
  classical
  set F := IntermediateField.adjoin K {γ (Sum.inr 0)}
  set v := γ (Sum.inr 0)
  have hvF : v ∈ F := IntermediateField.subset_adjoin K _ rfl
  have hq : ∀ j, aeval γ (qEq Q m c j) = 0 := fun j =>
    hγ (Ideal.subset_span (Or.inl ⟨j, rfl⟩))
  have hp : ∀ j, aeval γ (pEq P m β j) = 0 := fun j =>
    hγ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
  let A := algebraicClosure F T
  have hx : ∀ j, γ (Sum.inl j) ∈ A := by
    intro j
    rw [mem_algebraicClosure_iff]
    let r : F := ⟨(m j : T) * v + algebraMap K T (c j),
      F.add_mem (F.mul_mem (F.natCast_mem _) hvF) (F.algebraMap_mem _)⟩
    refine ⟨(Q j).map (algebraMap K F) - Polynomial.C r, ?_, ?_⟩
    · intro h0
      have hc := congrArg (fun p => p.coeff (Q j).natDegree) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C,
        if_neg (hQ j).ne', sub_zero, Polynomial.coeff_zero] at hc
      exact (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt (hQ j)))
        ((algebraMap K F).injective (by simpa using hc))
    · have h := hq j
      rw [aeval_qEq] at h
      rw [map_sub, Polynomial.aeval_C, Polynomial.aeval_map_algebraMap]
      simp only [IntermediateField.algebraMap_apply, r]
      linear_combination h
  have hvA : v ∈ A := by
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (⟨v, hvF⟩ : F)
  have hyA : γ (Sum.inr 1) ∈ A := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    have h := hp j
    rw [aeval_pEq, sub_eq_zero] at h
    have hPA : Polynomial.aeval (γ (Sum.inl j)) (P j) ∈ A := by
      rw [Polynomial.aeval_eq_sum_range]
      refine IntermediateField.sum_mem _ fun i _ => ?_
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K F T]
      exact A.mul_mem (A.algebraMap_mem _) (pow_mem (hx j) i)
    have hP0 : Polynomial.aeval (γ (Sum.inl j)) (P j) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h
      exact hβ j ((algebraMap K T).injective (by rw [← h, map_zero]))
    have hym : γ (Sum.inr 1) ^ m j =
        algebraMap K T (β j) * (Polynomial.aeval (γ (Sum.inl j)) (P j))⁻¹ := by
      rw [← h, mul_comm (Polynomial.aeval _ _), mul_assoc, mul_inv_cancel₀ hP0, mul_one]
    have : γ (Sum.inr 1) ^ m j ∈ A := by
      rw [hym, IsScalarTower.algebraMap_apply K F T]
      exact A.mul_mem (A.algebraMap_mem _) (A.inv_mem hPA)
    rw [mem_algebraicClosure_iff] at this ⊢
    exact this.of_pow (hm j)
  rw [← mem_algebraicClosure_iff]
  rcases i with j | i
  · exact hx j
  · fin_cases i
    · exact hvA
    · exact hyA

end Gamma

end LambertSchanuel

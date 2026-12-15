import LambertSchanuel.CompositionFactor

/-! # The binomial criterion of §1 (Marker's primitivity for `P(X)Y - a`)

For `p = P(X)Y - a` with `P ∈ k[X]` nonconstant and `a ∈ k^×`, Marker calls `p` primitive when
`p(mX, Y^m)` is irreducible for every nonzero integer `m` (for `m < 0`, after clearing the
powers of `Y`). The article states: `p` is imprimitive exactly when `P = c R^ℓ` with `ℓ ≥ 2`.

The proof here follows the article: Gauss's lemma reduces irreducibility in `k[X][Y]` to
irreducibility of `Y^m - c` over `k(X)`, and since `k(X)` contains the `m`-th roots of unity,
`Y^m - c` is reducible only if `c` is an `ℓ`-th power with `ℓ ≥ 2`
(`exists_pow_of_not_irreducible`, a special case of Capelli's theorem, which Mathlib has only
for odd `m`). Finally an `ℓ`-th power in `k(X)` times a constant that is a polynomial is a
constant times an `ℓ`-th power of a polynomial. -/
namespace LambertSchanuel

open Polynomial

section Kummer

variable {F : Type*} [Field F]

/-- If `F` contains a primitive `m`-th root of unity and `X^m - c` (`c ≠ 0`) is reducible, then
`c` is an `ℓ`-th power in `F` for some `ℓ ≥ 2`. -/
theorem exists_pow_of_not_irreducible {m : ℕ} (hm : 0 < m) {ζ : F} (hζ : IsPrimitiveRoot ζ m)
    {c : F} (hc : c ≠ 0) (h : ¬ Irreducible (X ^ m - C c)) :
    ∃ ℓ, 2 ≤ ℓ ∧ ∃ b : F, b ^ ℓ = c := by
  classical
  have hmon : (X ^ m - C c).Monic := monic_X_pow_sub_C c hm.ne'
  have hdeg : (X ^ m - C c).natDegree = m := natDegree_X_pow_sub_C
  rw [hmon.irreducible_iff_natDegree] at h
  push Not at h
  obtain ⟨g, hh, hg, hhm, hgh, hg0, hh0⟩ := h (fun h1 => by
    have := congrArg natDegree h1; rw [hdeg, natDegree_one] at this; omega)
  set d := g.natDegree
  have hdm : d + hh.natDegree = m := by rw [← hdeg, ← hgh, hg.natDegree_mul hhm]
  -- the roots of `g` in an algebraic closure
  let Ω := AlgebraicClosure F
  let φ := algebraMap F Ω
  set G := g.map φ
  have hGm : G.Monic := hg.map φ
  have hGsplit : Splits G := IsAlgClosed.splits G
  have hGdeg : G.natDegree = d := natDegree_map_eq_of_injective φ.injective g
  have hroot : ∀ r ∈ G.roots, r ^ m = φ c := by
    intro r hr
    have hfne : (X ^ m - C c).map φ ≠ 0 := (hmon.map φ).ne_zero
    have hdvd : G ∣ (X ^ m - C c).map φ := by rw [← hgh, Polynomial.map_mul]; exact dvd_mul_right _ _
    have hr' := Polynomial.roots.le_of_dvd hfne hdvd
    have := Multiset.mem_of_le hr' hr
    rw [mem_roots hfne, IsRoot, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
      eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at this
    exact this
  have hcard : G.roots.card = d := by rw [IsAlgClosed.card_roots_eq_natDegree, hGdeg]
  have hprodpow : G.roots.prod ^ m = φ c ^ d := by
    have e1 : G.roots.prod ^ m = (G.roots.map (fun r => r ^ m)).prod := by
      rw [Multiset.prod_map_pow, Multiset.map_id']
    rw [e1, Multiset.map_congr rfl hroot, Multiset.map_const', Multiset.prod_replicate, hcard]
  set Pz := (-1) ^ d * g.coeff 0
  have hPz : φ Pz = G.roots.prod := by
    have h0 := hGsplit.coeff_zero_eq_prod_roots_of_monic hGm
    rw [coeff_map, hGdeg] at h0
    simp only [Pz, map_mul, map_pow, map_neg, map_one]
    rw [h0, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hPzm : Pz ^ m = c ^ d := φ.injective (by rw [map_pow, hPz, hprodpow, map_pow])
  have hPz : Pz ≠ 0 := by
    intro h0; rw [h0, zero_pow hm.ne'] at hPzm; exact hc (pow_eq_zero_iff (by omega) |>.mp hPzm.symm)
  -- Bezout
  set e := Nat.gcd d m
  have hepos : 0 < e := Nat.gcd_pos_of_pos_right _ hm
  have hedvd : e ∣ m := Nat.gcd_dvd_right d m
  have hele : e ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) (Nat.gcd_dvd_left d m)
  have hbez : (e : ℤ) = d * Nat.gcdA d m + m * Nat.gcdB d m := Nat.gcd_eq_gcd_ab d m
  set δ := Pz ^ Nat.gcdA d m * c ^ Nat.gcdB d m
  have hδm : δ ^ m = c ^ e := by
    have h1 : δ ^ (m : ℤ) = c ^ (e : ℤ) := by
      rw [hbez, zpow_add₀ hc, zpow_mul, zpow_mul, mul_zpow, ← zpow_mul, ← zpow_mul,
        mul_comm (Nat.gcdA d m : ℤ) (m : ℤ), zpow_mul, zpow_natCast Pz m, hPzm,
        mul_comm (Nat.gcdB d m : ℤ) (m : ℤ), ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    exact_mod_cast h1
  set ℓ := m / e
  have hmℓ : m = e * ℓ := (Nat.mul_div_cancel' hedvd).symm
  have hℓ : 2 ≤ ℓ := by
    by_contra hlt
    push Not at hlt
    interval_cases hℓv : ℓ
    · omega
    · omega
  have hδ0 : δ ≠ 0 := by
    intro h0; rw [h0, zero_pow hm.ne'] at hδm; exact hc (pow_eq_zero_iff hepos.ne' |>.mp hδm.symm)
  set ω := δ ^ ℓ / c
  have hω : ω ^ e = 1 := by
    rw [div_pow, ← pow_mul, mul_comm, ← hmℓ, hδm, div_self (pow_ne_zero _ hc)]
  have hζℓ : IsPrimitiveRoot (ζ ^ ℓ) e := by
    have := hζ.pow_of_dvd (by omega : ℓ ≠ 0) (Dvd.intro_left e hmℓ.symm)
    rwa [show m / ℓ = e by rw [hmℓ, Nat.mul_div_cancel _ (by omega)]] at this
  haveI : NeZero e := ⟨hepos.ne'⟩
  obtain ⟨i, _, hi⟩ := hζℓ.eq_pow_of_pow_eq_one hω
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  refine ⟨ℓ, hℓ, δ / ζ ^ i, ?_⟩
  rw [div_pow, ← pow_mul, mul_comm i ℓ, pow_mul, hi]
  simp only [ω]
  field_simp

end Kummer

section Criterion

/-- `p(mX, Y^m)` for `m > 0`, in `k[X][Y]` (`Y` outer): `P(mX) Y^m - a`. -/
noncomputable def curvePos (P : Polynomial k) (a : k) (m : ℕ) : Polynomial (Polynomial k) :=
  C (P.comp (C (m : k) * X)) * X ^ m - C (C a)

/-- `p(-mX, Y^{-m})` for `m > 0`, after clearing `Y^m`: `P(-mX) - a Y^m`. -/
noncomputable def curveNeg (P : Polynomial k) (a : k) (m : ℕ) : Polynomial (Polynomial k) :=
  C (P.comp (C (-(m : k)) * X)) - C (C a) * X ^ m

/-- Marker's primitivity of `P(X)Y - a`. -/
def MarkerPrimitive (P : Polynomial k) (a : k) : Prop :=
  (∀ m : ℕ, 0 < m → Irreducible (curvePos P a m)) ∧ (∀ m : ℕ, 0 < m → Irreducible (curveNeg P a m))

end Criterion

section Powers

variable {K : Type*} [Field K]

/-- A polynomial that is a nonzero constant times an `ℓ`-th power in `K(X)` is a constant times
an `ℓ`-th power in `K[X]`. -/
theorem exists_C_mul_pow_of_ratFunc {p : K[X]} {a : K} (ha : a ≠ 0) {ℓ : ℕ} (r : RatFunc K)
    (h : algebraMap K[X] (RatFunc K) p = algebraMap K (RatFunc K) a * r ^ ℓ) :
    ∃ c : K, ∃ R : K[X], p = C c * R ^ ℓ := by
  classical
  set φ := algebraMap K[X] (RatFunc K)
  have hinj : Function.Injective φ := IsFractionRing.injective K[X] (RatFunc K)
  have hden : φ r.denom ≠ 0 := by rw [Ne, map_eq_zero_iff φ hinj]; exact r.denom_ne_zero
  have hrd : r * φ r.denom = φ r.num := by
    nth_rw 1 [← RatFunc.num_div_denom r]; exact div_mul_cancel₀ _ hden
  have hKa : algebraMap K (RatFunc K) a = φ (C a) := by
    rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K)]; rfl
  have hpoly : p * r.denom ^ ℓ = C a * r.num ^ ℓ := by
    apply hinj
    rw [map_mul, map_pow, h, map_mul, map_pow, hKa, mul_assoc, ← mul_pow, hrd]
  have hcop : IsCoprime (r.denom ^ ℓ) (r.num ^ ℓ) := (RatFunc.isCoprime_num_denom r).symm.pow
  have hdvd : r.denom ^ ℓ ∣ C a :=
    hcop.dvd_of_dvd_mul_right ⟨p, by rw [← hpoly, mul_comm]⟩
  have hunit : IsUnit (r.denom ^ ℓ) :=
    isUnit_of_dvd_unit hdvd (Polynomial.isUnit_C.mpr (Ne.isUnit ha))
  obtain ⟨b, hb, hbeq⟩ := Polynomial.isUnit_iff.mp hunit
  refine ⟨a * b⁻¹, r.num, ?_⟩
  have hb0 : (b : K) ≠ 0 := hb.ne_zero
  rw [← hbeq] at hpoly
  have : p = C a * r.num ^ ℓ * C b⁻¹ := by
    rw [← hpoly, mul_assoc, ← C_mul, mul_inv_cancel₀ hb0, C_1, mul_one]
  rw [this, C_mul]; ring

end Powers

section CriterionProof

theorem comp_mul_X_comp_inv {K : Type*} [Field K] (P : K[X]) {μ : K} (hμ : μ ≠ 0) :
    (P.comp (C μ * X)).comp (C μ⁻¹ * X) = P := by
  rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hμ, C_1,
    one_mul, comp_X]

theorem natDegree_comp_C_mul_X {K : Type*} [Field K] (P : K[X]) {μ : K} (hμ : μ ≠ 0) :
    (P.comp (C μ * X)).natDegree = P.natDegree := by
  rw [natDegree_comp, natDegree_C_mul_X μ hμ, mul_one]

/-- From reducibility of `Y^m - c` over `k(X)` with `c = λ · Pμ^{±1}`, conclude that `P` is a
constant times an `ℓ`-th power, `ℓ ≥ 2`. -/
theorem power_form_of_kummer {P : Polynomial k} {μ : k} (hμ : μ ≠ 0) {ℓ : ℕ} {c : k}
    {R : Polynomial k} (h : P.comp (C μ * X) = C c * R ^ ℓ) :
    P = C c * (R.comp (C μ⁻¹ * X)) ^ ℓ := by
  rw [← comp_mul_X_comp_inv P hμ, h, mul_comp, C_comp, pow_comp]

theorem exists_primitiveRoot_ratFunc {m : ℕ} (hm : 0 < m) :
    ∃ ζ : RatFunc k, IsPrimitiveRoot ζ m := by
  haveI : NeZero (m : k) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k m
  exact ⟨algebraMap k (RatFunc k) ζ, hζ.map_of_injective (algebraMap k (RatFunc k)).injective⟩

/-- **The binomial criterion.** `P(X)Y - a` is imprimitive iff `P = c R^ℓ` with `ℓ ≥ 2`. -/
theorem binomial_criterion (P : Polynomial k) (hP : 0 < P.natDegree) (a : k) (ha : a ≠ 0) :
    ¬ MarkerPrimitive P a ↔ ∃ c : k, ∃ R : Polynomial k, ∃ ℓ : ℕ, 2 ≤ ℓ ∧ P = C c * R ^ ℓ := by
  classical
  set φ := algebraMap (Polynomial k) (RatFunc k)
  have hφinj : Function.Injective φ := IsFractionRing.injective (Polynomial k) (RatFunc k)
  have hKa : ∀ x : k, φ (C x) = algebraMap k (RatFunc k) x := fun x => by
    rw [IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k)]; rfl
  have haR : algebraMap k (RatFunc k) a ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap k (RatFunc k)).injective).mpr ha
  have hCa : IsUnit (C a : Polynomial k) := Polynomial.isUnit_C.mpr (Ne.isUnit ha)
  constructor
  · intro hnp
    unfold MarkerPrimitive at hnp
    rw [not_and_or] at hnp
    rcases hnp with hpos | hneg
    · -- `P(mX) Y^m - a` reducible
      push Not at hpos
      obtain ⟨m, hm, hred⟩ := hpos
      have hmk : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      set Pm := P.comp (C (m : k) * X)
      have hPm0 : Pm ≠ 0 := by
        intro h0; have := natDegree_comp_C_mul_X P hmk; rw [← this] at hP
        rw [show P.comp (C (m : k) * X) = Pm from rfl, h0, natDegree_zero] at hP; omega
      have hprim : (curvePos P a m).IsPrimitive := by
        intro r hr
        rw [C_dvd_iff_dvd_coeff] at hr
        have h0 : r ∣ C a := by
          have := hr 0
          simp only [curvePos, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C_zero] at this
          rw [if_neg hm.ne, mul_zero, zero_sub] at this
          exact dvd_neg.mp this
        exact isUnit_of_dvd_unit h0 hCa
      rw [hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)] at hred
      have hφPm : φ Pm ≠ 0 := by rw [Ne, map_eq_zero_iff φ hφinj]; exact hPm0
      set cc := algebraMap k (RatFunc k) a / φ Pm
      have hmap : (curvePos P a m).map φ = C (φ Pm) * (X ^ m - C cc) := by
        simp only [curvePos, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X,
          map_C, hKa, cc, mul_sub, ← C_mul]
        rw [mul_div_cancel₀ _ hφPm]
      rw [hmap, irreducible_isUnit_mul (Polynomial.isUnit_C.mpr (Ne.isUnit hφPm))] at hred
      obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_ratFunc hm
      have hcc : cc ≠ 0 := div_ne_zero haR hφPm
      obtain ⟨ℓ, hℓ, b, hb⟩ := exists_pow_of_not_irreducible hm hζ hcc hred
      have hb0 : b ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hb; exact hcc hb.symm
      have hrat : φ Pm = algebraMap k (RatFunc k) a * b⁻¹ ^ ℓ := by
        rw [inv_pow, hb]; simp only [cc]; field_simp
      obtain ⟨c, R, hcR⟩ := exists_C_mul_pow_of_ratFunc ha b⁻¹ hrat
      exact ⟨c, R.comp (C (m : k)⁻¹ * X), ℓ, hℓ, power_form_of_kummer hmk hcR⟩
    · -- `P(-mX) - a Y^m` reducible
      push Not at hneg
      obtain ⟨m, hm, hred⟩ := hneg
      have hmk : (-(m : k)) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne')
      set Pn := P.comp (C (-(m : k)) * X)
      have hPn0 : Pn ≠ 0 := by
        intro h0; have := natDegree_comp_C_mul_X P hmk; rw [← this] at hP
        rw [show P.comp (C (-(m : k)) * X) = Pn from rfl, h0, natDegree_zero] at hP; omega
      have hprim : (curveNeg P a m).IsPrimitive := by
        intro r hr
        rw [C_dvd_iff_dvd_coeff] at hr
        have h0 : r ∣ C a := by
          have := hr m
          simp only [curveNeg, coeff_sub, coeff_C, coeff_C_mul, coeff_X_pow] at this
          rw [if_neg hm.ne', ite_true, mul_one, zero_sub] at this
          exact dvd_neg.mp this
        exact isUnit_of_dvd_unit h0 hCa
      rw [hprim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)] at hred
      set cc := φ Pn / algebraMap k (RatFunc k) a
      have hmap : (curveNeg P a m).map φ =
          C (-(algebraMap k (RatFunc k) a)) * (X ^ m - C cc) := by
        have e1 : (curveNeg P a m).map φ = C (φ Pn) - C (algebraMap k (RatFunc k) a) * X ^ m := by
          simp only [curveNeg, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X,
            map_C, hKa]
          rfl
        rw [e1]
        have hcc_eq : C (algebraMap k (RatFunc k) a) * C cc = C (φ Pn) := by
          rw [← C_mul, mul_div_cancel₀ _ haR]
        rw [C_neg, neg_mul, mul_sub]
        linear_combination (-1 : Polynomial (RatFunc k)) * hcc_eq
      rw [hmap, irreducible_isUnit_mul (Polynomial.isUnit_C.mpr (Ne.isUnit (neg_ne_zero.mpr haR)))]
        at hred
      obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_ratFunc hm
      have hφPn : φ Pn ≠ 0 := by rw [Ne, map_eq_zero_iff φ hφinj]; exact hPn0
      have hcc : cc ≠ 0 := div_ne_zero hφPn haR
      obtain ⟨ℓ, hℓ, b, hb⟩ := exists_pow_of_not_irreducible hm hζ hcc hred
      have hrat : φ Pn = algebraMap k (RatFunc k) a * b ^ ℓ := by
        rw [hb]; simp only [cc]; field_simp
      obtain ⟨c, R, hcR⟩ := exists_C_mul_pow_of_ratFunc ha b hrat
      exact ⟨c, R.comp (C (-(m : k))⁻¹ * X), ℓ, hℓ, power_form_of_kummer hmk hcR⟩
  · rintro ⟨c, R, ℓ, hℓ, hPR⟩ ⟨hpos, _⟩
    have hR0 : 0 < R.natDegree := by
      by_contra h0; push Not at h0
      have : R.natDegree = 0 := by omega
      have h1 : P.natDegree ≤ ℓ * R.natDegree := by
        rw [hPR]; exact (natDegree_C_mul_le _ _).trans natDegree_pow_le
      rw [this, mul_zero] at h1; omega
    have hc : c ≠ 0 := by
      rintro rfl; rw [C_0, zero_mul] at hPR; rw [hPR, natDegree_zero] at hP; exact lt_irrefl 0 hP
    have hℓk : (ℓ : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c (by omega : 0 < ℓ)
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (by omega : 0 < ℓ)
    have hs0 : s ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hs; exact hc hs.symm
    set Rl := R.comp (C (ℓ : k) * X)
    have hRl : 0 < Rl.natDegree := by rw [natDegree_comp_C_mul_X R hℓk]; exact hR0
    set W : Polynomial (Polynomial k) := C (C s * Rl) * X
    have hcurve : curvePos P a ℓ = W ^ ℓ - (C (C b)) ^ ℓ := by
      simp only [curvePos, W, hPR, mul_comp, C_comp, pow_comp, mul_pow, ← C_pow, hs, hb]
      rfl
    have hfac : curvePos P a ℓ = (W - C (C b)) * ∑ i ∈ Finset.range ℓ,
        W ^ i * (C (C b)) ^ (ℓ - 1 - i) := by
      rw [hcurve, mul_comm, geom_sum₂_mul]
    have hirr := hpos ℓ (by omega)
    rw [hfac] at hirr
    have hW : (W - C (C b)).natDegree = 1 := by
      have hlc : C s * Rl ≠ 0 := mul_ne_zero (C_ne_zero.mpr hs0) (ne_zero_of_natDegree_gt hRl)
      rw [natDegree_sub_C, natDegree_C_mul_X _ hlc]
    have htot : (curvePos P a ℓ).natDegree = ℓ := by
      rw [hcurve]
      have hlc : C s * Rl ≠ 0 := mul_ne_zero (C_ne_zero.mpr hs0) (ne_zero_of_natDegree_gt hRl)
      have hWdeg : W.natDegree = 1 := natDegree_C_mul_X _ hlc
      rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_pow, hWdeg, mul_one]
      rw [← C_pow, natDegree_C, natDegree_pow, hWdeg]; omega
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · have := natDegree_eq_zero_of_isUnit hu; omega
    · have h0 := natDegree_eq_zero_of_isUnit hu
      have hne : (W - C (C b)) ≠ 0 := by intro h; rw [h, natDegree_zero] at hW; omega
      have hne2 : (∑ i ∈ Finset.range ℓ, W ^ i * (C (C b)) ^ (ℓ - 1 - i)) ≠ 0 := by
        intro h; rw [hfac, h, mul_zero, natDegree_zero] at htot; omega
      rw [hfac, natDegree_mul hne hne2, hW, h0] at htot
      omega

end CriterionProof

end LambertSchanuel

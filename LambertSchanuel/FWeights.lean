import LambertSchanuel.FCore

/-! # Theorem F: the degree ratio `v = δ_j / δ_l` by weighted leading forms

In `B = L[X][Y]` give `X` weight `d_j` and `Y` weight `d_l`, via the scaling
`S : X ↦ λ^{d_j} X, Y ↦ λ^{d_l} Y` into `B[λ]`. The top form of
`f = D·Q_j(Y) - m·Q_l(X) - D c` is the binomial `D lc(Q_j) Y^{d_j} - m lc(Q_l) X^{d_l}`.
If `D p_j d_l ≠ m p_l d_j`, the top form of `h = P_j(Y)^D - A P_l(X)^m` is a monomial in `Y`
or in `X`. A common monic factor `g` of positive degree would have a top form dividing both,
hence a unit (`Y`, `X` are prime and do not divide the binomial); but the top form of a
nonconstant polynomial is never a unit. -/
namespace LambertSchanuel

open Polynomial

local notation "R" => MvPolynomial Unit L
local notation "B" => Polynomial (MvPolynomial Unit L)

noncomputable instance instCommRingB : CommRing (Polynomial (MvPolynomial Unit L)) :=
  Polynomial.commRing
noncomputable instance instCommRingBl : CommRing (Polynomial (Polynomial (MvPolynomial Unit L))) :=
  Polynomial.commRing

/-- `X` in `B`. -/
noncomputable def Xb : B := C (MvPolynomial.X ())
/-- `Y` in `B`. -/
noncomputable def Yb : B := X

noncomputable def ιB : L →+* B := (C : R →+* B).comp MvPolynomial.C

/-- A polynomial in `Y` with constant coefficients. -/
noncomputable def inY (P : Polynomial L) : B := P.map (MvPolynomial.C : L →+* R)

/-- A polynomial in `X`. -/
noncomputable def inX (P : Polynomial L) : B := C (P.eval₂ MvPolynomial.C (MvPolynomial.X ()))

/-- The weighted scaling. -/
noncomputable def scaleHom (wX wY : ℕ) : B →+* Polynomial B :=
  eval₂RingHom
    (MvPolynomial.eval₂Hom ((C : B →+* Polynomial B).comp ιB) (fun _ => C Xb * X ^ wX))
    (C Yb * X ^ wY)

theorem scale_inY (wX wY : ℕ) (P : Polynomial L) :
    scaleHom wX wY (inY P) = (P.map ιB).comp (C Yb * X ^ wY) := by
  simp only [scaleHom, inY, coe_eval₂RingHom, eval₂_map, comp, ιB]
  congr 1
  ext a
  simp

theorem scale_inX (wX wY : ℕ) (P : Polynomial L) :
    scaleHom wX wY (inX P) = (P.map ιB).comp (C Xb * X ^ wX) := by
  simp only [scaleHom, inX, coe_eval₂RingHom, eval₂_C, comp]
  rw [Polynomial.hom_eval₂, eval₂_map]
  congr 1
  · ext a
    simp [ιB]
  · simp

theorem scale_ιB (wX wY : ℕ) (a : L) : scaleHom wX wY (ιB a) = C (ιB a) := by
  simp [scaleHom, ιB]

theorem Yb_ne_zero : (Yb : B) ≠ 0 := X_ne_zero

theorem Xb_ne_zero : (Xb : B) ≠ 0 := by
  simp [Xb, MvPolynomial.X_ne_zero]

theorem ιB_ne_zero {a : L} (ha : a ≠ 0) : ιB a ≠ 0 := by
  simp [ιB, ha]

theorem natDegree_CX_pow {b : B} (hb : b ≠ 0) (w : ℕ) : (C b * X ^ w : Polynomial B).natDegree = w := by
  rw [natDegree_C_mul_X_pow w b hb]

theorem leadingCoeff_CX_pow (b : B) (w : ℕ) : (C b * X ^ w : Polynomial B).leadingCoeff = b := by
  simp

/-- Degree and leading coefficient of a scaled one-variable polynomial. -/
theorem comp_degree_lc (P : Polynomial L) {b : B} (hb : b ≠ 0) {w : ℕ} (hw : w ≠ 0) :
    ((P.map ιB).comp (C b * X ^ w)).natDegree = P.natDegree * w ∧
      ((P.map ιB).comp (C b * X ^ w)).leadingCoeff = ιB P.leadingCoeff * b ^ P.natDegree := by
  have hinj : Function.Injective ιB := by
    intro x y h
    simpa [ιB] using h
  have h1 : (P.map ιB).natDegree = P.natDegree := natDegree_map_eq_of_injective hinj P
  refine ⟨?_, ?_⟩
  · rw [natDegree_comp, h1, natDegree_CX_pow hb]
  · rw [leadingCoeff_comp (by rw [natDegree_CX_pow hb]; exact hw), leadingCoeff_CX_pow,
      leadingCoeff_map_of_injective hinj, h1]

/-- Evaluation at `λ = 1` undoes the scaling. -/
theorem eval_one_scale (wX wY : ℕ) (F : B) : (scaleHom wX wY F).eval 1 = F := by
  have : (evalRingHom (1 : B)).comp (scaleHom wX wY) = RingHom.id B := by
    apply Polynomial.ringHom_ext
    · intro r
      induction r using MvPolynomial.induction_on with
      | C a => simp [scaleHom, ιB]
      | add p q hp hq => simp only [map_add, C_add] at hp hq ⊢; rw [hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, C_mul] at hp ⊢
        rw [hp]
        simp [scaleHom, Xb]
    · simp [scaleHom, Yb]
  exact congrArg (fun φ => φ F) this

/-- The constant-term evaluation `B → L` (at `X = Y = 0`). -/
noncomputable def E0 : B →+* L :=
  (MvPolynomial.eval (fun _ => (0 : L))).comp (evalRingHom (0 : R))

theorem map_E0_scale (wX wY : ℕ) (hwX : wX ≠ 0) (hwY : wY ≠ 0) (F : B) :
    (scaleHom wX wY F).map E0 = C (E0 F) := by
  have : (mapRingHom E0).comp (scaleHom wX wY) = (C : L →+* Polynomial L).comp E0 := by
    apply Polynomial.ringHom_ext
    · intro r
      induction r using MvPolynomial.induction_on with
      | C a => simp [scaleHom, ιB, E0]
      | add p q hp hq => simp only [RingHom.comp_apply, map_add] at hp hq ⊢; rw [hp, hq]
      | mul_X p i hp =>
        simp only [RingHom.comp_apply, map_mul] at hp ⊢
        rw [hp]
        simp [scaleHom, Xb, E0, zero_pow hwX]
    · simp [scaleHom, Yb, E0, zero_pow hwY]
  exact congrArg (fun φ => φ F) this

/-- The top form of a nonconstant polynomial is not a unit. -/
theorem lc_scale_not_unit (wX wY : ℕ) (hwX : wX ≠ 0) (hwY : wY ≠ 0) {g : B}
    (hg : 0 < g.natDegree) : ¬ IsUnit (scaleHom wX wY g).leadingCoeff := by
  intro hu
  by_cases hW : (scaleHom wX wY g).natDegree = 0
  · have h1 := eq_C_of_natDegree_eq_zero hW
    have h2 := eval_one_scale wX wY g
    rw [h1, eval_C] at h2
    have hu' : IsUnit ((scaleHom wX wY g).coeff 0) := by
      rwa [leadingCoeff, hW] at hu
    rw [← h2] at hg
    rw [natDegree_eq_zero_of_isUnit hu'] at hg
    exact lt_irrefl 0 hg
  · have h1 := map_E0_scale wX wY hwX hwY g
    have h2 := congrArg (fun p => Polynomial.coeff p (scaleHom wX wY g).natDegree) h1
    simp only [coeff_map, coeff_C, if_neg hW] at h2
    exact (hu.map E0).ne_zero h2

/-- A divisor of a monomial `c·Y^N` (with `c` a unit) and of the binomial is a unit. -/
theorem unit_of_dvd_Y_pow {u β : B} {N : ℕ} (hu : u ∣ Yb ^ N) (huβ : u ∣ β)
    (hβ0 : β.coeff 0 ≠ 0) : IsUnit u := by
  obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow prime_X N).mp hu
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [pow_zero] at hassoc
    exact associated_one_iff_isUnit.mp hassoc
  · exfalso
    have hX : (X : B) ∣ β := by
      have : (X : B) ∣ X ^ i := dvd_pow_self X hipos.ne'
      exact this.trans (hassoc.symm.dvd.trans huβ)
    exact hβ0 (X_dvd_iff.mp hX)

theorem unit_of_dvd_X_pow {u β : B} {N : ℕ} (hu : u ∣ Xb ^ N) (huβ : u ∣ β)
    (hβ : β.map (MvPolynomial.eval (fun _ => (0 : L))) ≠ 0) : IsUnit u := by
  have hprime : Prime (Xb : B) := Polynomial.prime_C_iff.mpr MvPolynomial.X_prime
  obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow hprime N).mp hu
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · rw [pow_zero] at hassoc
    exact associated_one_iff_isUnit.mp hassoc
  · exfalso
    have hX : (Xb : B) ∣ β :=
      (dvd_pow_self Xb hipos.ne').trans (hassoc.symm.dvd.trans huβ)
    obtain ⟨q, hq⟩ := hX
    apply hβ
    rw [hq, Polynomial.map_mul]
    simp [Xb]

theorem isUnit_ιB {a : L} (ha : a ≠ 0) : IsUnit (ιB a) := (Ne.isUnit ha).map ιB

/-- **Weight balance**: a common monic factor of positive degree of
`f = D Q_j(Y) - m Q_l(X) - c` and `h = P_j(Y)^D - A P_l(X)^m` forces
`D p_j d_l = m p_l d_j`, i.e. `m / D = δ_j / δ_l`. -/
theorem weight_balance (Qj Ql Pj Pl : Polynomial L) (hQj : 0 < Qj.natDegree)
    (hQl : 0 < Ql.natDegree) (hPj : 0 < Pj.natDegree) (hPl : 0 < Pl.natDegree) {D m : ℕ}
    (hD : 0 < D) (hm : 0 < m) (c0 A : L) (hA : A ≠ 0) {g : B} (hgpos : 0 < g.natDegree)
    (hgf : g ∣ ιB (D : L) * inY Qj - ιB (m : L) * inX Ql - ιB c0)
    (hgh : g ∣ inY Pj ^ D - ιB A * inX Pl ^ m) :
    D * Pj.natDegree * Ql.natDegree = m * Pl.natDegree * Qj.natDegree := by
  classical
  set dj := Qj.natDegree
  set dl := Ql.natDegree
  set pj := Pj.natDegree
  set pl := Pl.natDegree
  have hdj : dj ≠ 0 := hQj.ne'
  have hdl : dl ≠ 0 := hQl.ne'
  let S := scaleHom dj dl
  have hDL : (D : L) ≠ 0 := by exact_mod_cast hD.ne'
  have hmL : (m : L) ≠ 0 := by exact_mod_cast hm.ne'
  have hlQj : Qj.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hQj)
  have hlQl : Ql.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hQl)
  have hlPj : Pj.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hPj)
  have hlPl : Pl.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hPl)
  obtain ⟨a1d, a1l⟩ := comp_degree_lc Qj Yb_ne_zero hdl
  obtain ⟨a2d, a2l⟩ := comp_degree_lc Ql Xb_ne_zero hdj
  obtain ⟨b1d, b1l⟩ := comp_degree_lc Pj Yb_ne_zero hdl
  obtain ⟨b2d, b2l⟩ := comp_degree_lc Pl Xb_ne_zero hdj
  set a1 := (Qj.map ιB).comp (C Yb * X ^ dl)
  set a2 := (Ql.map ιB).comp (C Xb * X ^ dj)
  set b1 := (Pj.map ιB).comp (C Yb * X ^ dl)
  set b2 := (Pl.map ιB).comp (C Xb * X ^ dj)
  set W := dj * dl
  -- the scaled `f`
  have hSf : S (ιB (D : L) * inY Qj - ιB (m : L) * inX Ql - ιB c0) =
      C (ιB (D : L)) * a1 - C (ιB (m : L)) * a2 - C (ιB c0) := by
    simp only [S, map_sub, map_mul, scale_ιB, scale_inY, scale_inX, a1, a2]
  set β : B := ιB (D : L) * (ιB Qj.leadingCoeff * Yb ^ dj) -
    ιB (m : L) * (ιB Ql.leadingCoeff * Xb ^ dl)
  have hcoeffW : (C (ιB (D : L)) * a1 - C (ιB (m : L)) * a2 - C (ιB c0)).coeff W = β := by
    have e1 : a1.coeff W = a1.leadingCoeff := by rw [leadingCoeff, a1d]
    have e2 : a2.coeff W = a2.leadingCoeff := by rw [leadingCoeff, a2d, mul_comm]
    rw [coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, e1, e2, a1l, a2l, coeff_C,
      if_neg (Nat.mul_ne_zero hdj hdl), sub_zero]
  have hdegf : (C (ιB (D : L)) * a1 - C (ιB (m : L)) * a2 - C (ιB c0)).natDegree ≤ W := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    · exact (natDegree_C_mul_le _ _).trans a1d.le
    · exact (natDegree_C_mul_le _ _).trans (a2d.trans (mul_comm _ _)).le
    · simp
  have hβ0coeff : β.coeff 0 ≠ 0 := by
    have h1 : (ιB (D : L) * (ιB Qj.leadingCoeff * Yb ^ dj)).coeff 0 = 0 := by
      rw [show ιB (D : L) * (ιB Qj.leadingCoeff * Yb ^ dj) =
          C (MvPolynomial.C ((D : L) * Qj.leadingCoeff)) * X ^ dj by
        simp only [ιB, Yb, RingHom.coe_comp, Function.comp_apply, map_mul]; ring]
      rw [coeff_C_mul_X_pow, if_neg (Ne.symm hdj)]
    have h2 : (ιB (m : L) * (ιB Ql.leadingCoeff * Xb ^ dl)).coeff 0 =
        MvPolynomial.C ((m : L) * Ql.leadingCoeff) * MvPolynomial.X () ^ dl := by
      rw [show ιB (m : L) * (ιB Ql.leadingCoeff * Xb ^ dl) =
          C (MvPolynomial.C ((m : L) * Ql.leadingCoeff) * MvPolynomial.X () ^ dl) by
        simp only [ιB, Xb, RingHom.coe_comp, Function.comp_apply, map_mul, C_pow, C_mul]; ring]
      rw [coeff_C_zero]
    rw [coeff_sub, h1, h2, zero_sub, neg_ne_zero]
    exact mul_ne_zero (by simp [hlQl, hm.ne']) (pow_ne_zero _ (MvPolynomial.X_ne_zero _))
  have hβ0 : β ≠ 0 := fun h => hβ0coeff (by rw [h, coeff_zero])
  have hβmap : β.map (MvPolynomial.eval (fun _ => (0 : L))) ≠ 0 := by
    simp only [β, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, ιB, Xb, Yb,
      RingHom.coe_comp, Function.comp_apply, map_C, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Polynomial.map_X, zero_pow hdl, map_zero, mul_zero, sub_zero]
    simp [hDL, hlQj, hD.ne']
  have hlcf : (S (ιB (D : L) * inY Qj - ιB (m : L) * inX Ql - ιB c0)).leadingCoeff = β := by
    rw [hSf]
    have hdeg : (C (ιB (D : L)) * a1 - C (ιB (m : L)) * a2 - C (ιB c0)).natDegree = W :=
      le_antisymm hdegf (le_natDegree_of_ne_zero (by rw [hcoeffW]; exact hβ0))
    rw [leadingCoeff, hdeg, hcoeffW]
  -- the scaled `h`
  have hSh : S (inY Pj ^ D - ιB A * inX Pl ^ m) = b1 ^ D - C (ιB A) * b2 ^ m := by
    simp only [S, map_sub, map_mul, map_pow, scale_ιB, scale_inY, scale_inX, b1, b2]
  have hb1d : (b1 ^ D).natDegree = D * (pj * dl) := by rw [natDegree_pow, b1d]
  have hb2d : (C (ιB A) * b2 ^ m).natDegree = m * (pl * dj) := by
    rw [natDegree_C_mul (ιB_ne_zero hA), natDegree_pow, b2d]
  have hb1l : (b1 ^ D).leadingCoeff = ιB Pj.leadingCoeff ^ D * Yb ^ (pj * D) := by
    rw [leadingCoeff_pow, b1l, mul_pow, pow_mul]
  have hb2l : (C (ιB A) * b2 ^ m).leadingCoeff =
      (ιB A * ιB Pl.leadingCoeff ^ m) * Xb ^ (pl * m) := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow, b2l, mul_pow, pow_mul, mul_assoc]
  -- divisibility of top forms
  have hlcdvd : ∀ F : B, g ∣ F → (S g).leadingCoeff ∣ (S F).leadingCoeff := by
    rintro F ⟨q, rfl⟩
    rw [map_mul, leadingCoeff_mul]
    exact dvd_mul_right _ _
  have hnot := lc_scale_not_unit dj dl hdj hdl hgpos
  have hu1 := hlcdvd _ hgf
  rw [hlcf] at hu1
  have hu2 := hlcdvd _ hgh
  rw [hSh] at hu2
  by_contra hne
  rcases lt_or_gt_of_ne (show D * (pj * dl) ≠ m * (pl * dj) by
    intro h; apply hne; rw [mul_assoc, mul_assoc]; exact h) with hlt | hgt
  · -- the `X` monomial dominates
    have hlc : (b1 ^ D - C (ιB A) * b2 ^ m).leadingCoeff = -(C (ιB A) * b2 ^ m).leadingCoeff :=
      leadingCoeff_sub_of_degree_lt' (degree_lt_degree (by rw [hb1d, hb2d]; exact hlt))
    rw [hlc, hb2l, neg_mul_eq_neg_mul] at hu2
    have hunit : IsUnit (-(ιB A * ιB Pl.leadingCoeff ^ m)) :=
      ((isUnit_ιB hA).mul ((isUnit_ιB hlPl).pow m)).neg
    have hu3 : (S g).leadingCoeff ∣ Xb ^ (pl * m) := (hunit.dvd_mul_left).mp hu2
    exact hnot (unit_of_dvd_X_pow hu3 hu1 hβmap)
  · -- the `Y` monomial dominates
    have hlc : (b1 ^ D - C (ιB A) * b2 ^ m).leadingCoeff = (b1 ^ D).leadingCoeff :=
      leadingCoeff_sub_of_degree_lt (degree_lt_degree (by rw [hb1d, hb2d]; exact hgt))
    rw [hlc, hb1l] at hu2
    have hunit : IsUnit (ιB Pj.leadingCoeff ^ D) := (isUnit_ιB hlPj).pow D
    have hu3 : (S g).leadingCoeff ∣ Yb ^ (pj * D) := (hunit.dvd_mul_left).mp hu2
    exact hnot (unit_of_dvd_Y_pow hu3 hu1 hβ0coeff)

end LambertSchanuel

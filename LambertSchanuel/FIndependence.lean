import LambertSchanuel.FSign

/-! # Theorem F(ii): representatives of distinct classes are independent modulo `L`

Take a relation `Σ m_i t_{rep i} ∈ L` of minimal support `S`.
* `|S| = 1` contradicts `t ∉ L`;
* `|S| = 2` gives `t_{i₁} - v t_{i₀} ∈ L`, so by F(i) the two classes coincide;
* `|S| ≥ 3`: two indices have coefficients of the same sign; every proper subfamily is
  independent modulo `L`, hence (Theorem B) the corresponding `z` are algebraically
  independent over `L`, and the sign lemma gives a contradiction. -/
namespace LambertSchanuel
namespace EqFamily

open Polynomial

variable {n : ℕ} (E : EqFamily n)

/-- The exponentiated relation, cleared of denominators. -/
theorem product_identity {r : ℕ} (a : Fin r → Fin n) (mm : Fin r → ℤ) {u : ℂ}
    (hu : ∑ i, (mm i : ℂ) * E.t (a i) = u) :
    (∏ i, (E.P (a i)).eval (E.z (a i)) ^ (mm i).toNat) *
        (Complex.exp u * ∏ i, E.a (a i) ^ (-mm i).toNat) =
      (∏ i, (E.P (a i)).eval (E.z (a i)) ^ (-mm i).toNat) * ∏ i, E.a (a i) ^ (mm i).toNat := by
  have h1 : Complex.exp u = ∏ i, (E.a (a i) / (E.P (a i)).eval (E.z (a i))) ^ (mm i) := by
    rw [← hu, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.exp_int_mul, E.exp_t_eq]
  have hsplit : ∀ i, (E.a (a i) / (E.P (a i)).eval (E.z (a i))) ^ (mm i) =
      (E.a (a i) / (E.P (a i)).eval (E.z (a i))) ^ (mm i).toNat /
        (E.a (a i) / (E.P (a i)).eval (E.z (a i))) ^ (-mm i).toNat := by
    intro i
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (div_ne_zero (E.a_ne _) (E.eval_P_ne _))]
    congr 1
    omega
  rw [h1, Finset.prod_congr rfl (fun i _ => hsplit i), Finset.prod_div_distrib]
  simp only [div_pow, Finset.prod_div_distrib]
  have hP : ∀ e : Fin r → ℕ, ∏ i, (E.P (a i)).eval (E.z (a i)) ^ e i ≠ 0 := fun e =>
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (E.eval_P_ne _)
  have hA : ∀ e : Fin r → ℕ, ∏ i, E.a (a i) ^ e i ≠ 0 := fun e =>
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (E.a_ne _)
  field_simp [hP, hA]

section split
variable {r : ℕ} (mm : Fin r → ℤ) (j1 : Fin r)

/-- The indices of the support other than `j1`. -/
abbrev Supp' := {i : Fin r // mm i ≠ 0 ∧ i ≠ j1}

theorem prod_split {M : Type*} [CommMonoid M] (g : Fin r → M)
    (hg : ∀ i, mm i = 0 → g i = 1) :
    ∏ i, g i = g j1 * ∏ i : Supp' mm j1, g i := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ j1)]
  congr 1
  rw [← Finset.prod_subtype (Finset.univ.filter (fun i => mm i ≠ 0 ∧ i ≠ j1))
    (fun x => by simp)]
  refine (Finset.prod_subset (fun x hx => ?_) (fun x hx hnot => ?_)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_erase.mpr ⟨hx.2, Finset.mem_univ _⟩
  · have hxj : x ≠ j1 := (Finset.mem_erase.mp hx).1
    have : mm x = 0 := by
      by_contra h0
      exact hnot (by simp [h0, hxj])
    exact hg x this

theorem sum_split {M : Type*} [AddCommMonoid M] (g : Fin r → M)
    (hg : ∀ i, mm i = 0 → g i = 0) :
    ∑ i, g i = g j1 + ∑ i : Supp' mm j1, g i := by
  classical
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ j1)]
  congr 1
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i => mm i ≠ 0 ∧ i ≠ j1))
    (fun x => by simp)]
  refine (Finset.sum_subset (fun x hx => ?_) (fun x hx hnot => ?_)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_erase.mpr ⟨hx.2, Finset.mem_univ _⟩
  · have hxj : x ≠ j1 := (Finset.mem_erase.mp hx).1
    have : mm x = 0 := by
      by_contra h0
      exact hnot (by simp [h0, hxj])
    exact hg x this

end split

/-- Two indices with coefficients of the same sign in a relation whose other indices are
independent modulo `L` are impossible. -/
theorem same_sign_absurd (hB : StrongFieldGoal) (ha : ∀ j, E.a j ∈ L) {r : ℕ}
    (a : Fin r → Fin n) (mm : Fin r → ℤ) {u : ℂ} (huL : u ∈ L)
    (hu : ∑ i, (mm i : ℂ) * E.t (a i) = u) (j1 j0 : Fin r) (hne : j1 ≠ j0)
    (hpos1 : 0 < mm j1) (hpos0 : 0 < mm j0)
    (hind : LinearIndependent ℚ (fun i : Supp' mm j1 => Lsub.mkQ (E.t (a i)))) : False := by
  classical
  let σ := Supp' mm j1
  -- algebraic independence of the other solutions
  let e := Fintype.equivFin σ
  let N := Fintype.card σ
  let ts : Fin N → ℂ := fun k => E.t (a (e.symm k))
  let zs : Fin N → ℂ := fun k => E.z (a (e.symm k))
  have hb : LinearIndependent ℚ (Lsub.mkQ ∘ ts) := hind.comp e.symm e.symm.injective
  have htsalg := exponent_independent_of_strongField hB ts hb
    (fun k => E.exp_algebraic_over_exponent _ (ha _))
  have hzs : AlgebraicIndependent L zs := by
    refine algebraicIndependent_of_equal_card_auto zs ts htsalg (fun k => ?_)
    let K := IntermediateField.adjoin L (Set.range zs)
    have hmem : ts k ∈ K := polynomial_eval_mem K (E.Q (a (e.symm k)))
      (fun i => K.algebraMap_mem ⟨_, E.coeff_Q_mem_L _ i⟩)
      (IntermediateField.subset_adjoin L _ ⟨k, rfl⟩)
    exact isAlgebraic_algebraMap (⟨ts k, hmem⟩ : K)
  let x0 : σ → ℂ := fun i => E.z (a i)
  have hx0 : AlgebraicIndependent L x0 := by
    have := hzs.comp e e.injective
    convert this using 1
    funext i
    simp [zs, x0]
  -- lifts
  have hlift : ∀ j, ∃ Q P : Polynomial L, Q.map (algebraMap L ℂ) = E.Q j ∧
      P.map (algebraMap L ℂ) = E.P j ∧ Q.natDegree = (E.Q j).natDegree ∧
      P.natDegree = (E.P j).natDegree := by
    intro j
    obtain ⟨Q, hQ, hQd⟩ := lift_polynomial_of_mem L (E.Q j) (E.coeff_Q_mem_L j)
    obtain ⟨P, hP, hPd⟩ := lift_polynomial_of_mem L (E.P j) (E.coeff_P_mem_L j)
    exact ⟨Q, P, hQ, hP, hQd, hPd⟩
  choose Qt Pt hQt hPt hQtd hPtd using hlift
  have hPt0 : ∀ j, Pt j ≠ 0 := fun j h0 => by
    have := hPtd j; rw [h0, natDegree_zero] at this; exact (E.P_deg j).ne' this.symm
  have hmL : (mm j1 : L) ≠ 0 := by exact_mod_cast hpos1.ne'
  -- the constants
  let K1 : ℂ := ∏ i, E.a (a i) ^ (mm i).toNat
  let K2 : ℂ := Complex.exp u * ∏ i, E.a (a i) ^ (-mm i).toNat
  have hK1L : K1 ∈ L := L.prod_mem fun i _ => pow_mem (ha _) _
  have hK2L : K2 ∈ L := L.mul_mem (L_isExpLogClosed.exp_mem _ huL) (L.prod_mem fun i _ => pow_mem (ha _) _)
  have hK1C : K1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (E.a_ne _)
  have hK2C : K2 ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _)
    (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (E.a_ne _))
  have hK1 : (⟨K1, hK1L⟩ : L) ≠ 0 := fun h0 => hK1C (congrArg Subtype.val h0)
  have hK2 : (⟨K2, hK2L⟩ : L) ≠ 0 := fun h0 => hK2C (congrArg Subtype.val h0)
  have h1 : ((mm j1 : L) : ℂ) * ((Qt (a j1)).map (algebraMap L ℂ)).eval (E.z (a j1)) +
      ∑ i : σ, ((mm i : L) : ℂ) * ((Qt (a i)).map (algebraMap L ℂ)).eval (x0 i) =
        ((⟨u, huL⟩ : L) : ℂ) := by
    simp only [hQt, x0]
    push_cast
    rw [← hu, sum_split mm j1 (fun i => (mm i : ℂ) * E.t (a i)) (fun i h => by simp [h])]
    rfl
  have h2 : ((Pt (a j1)).map (algebraMap L ℂ)).eval (E.z (a j1)) ^ (mm j1).toNat *
      (∏ i : σ, (((Pt (a i)).map (algebraMap L ℂ)).eval (x0 i)) ^ (mm i).toNat) *
        ((⟨K2, hK2L⟩ : L) : ℂ) =
      (∏ i : σ, (((Pt (a i)).map (algebraMap L ℂ)).eval (x0 i)) ^ (-mm i).toNat) *
        ((⟨K1, hK1L⟩ : L) : ℂ) := by
    simp only [hPt, x0]
    have hid := E.product_identity a mm hu
    rw [prod_split mm j1 (fun i => (E.P (a i)).eval (E.z (a i)) ^ (mm i).toNat)
      (fun i h => by simp [h]),
      prod_split mm j1 (fun i => (E.P (a i)).eval (E.z (a i)) ^ (-mm i).toNat)
      (fun i h => by simp [h])] at hid
    have hj1 : (-mm j1).toNat = 0 := by omega
    simp only [hj1, pow_zero, one_mul] at hid
    exact hid
  exact sign_lemma hx0 (Qt (a j1)) (Pt (a j1)) (by rw [hQtd]; exact E.Q_deg _) (mm j1).toNat
    (fun i : σ => Qt (a i)) (fun i : σ => Pt (a i)) (fun i => hPt0 _)
    (fun i => by rw [hPtd]; exact E.P_deg _) hmL (fun i : σ => (mm i : L)) ⟨u, huL⟩
    (fun i : σ => (mm i).toNat) (fun i : σ => (-mm i).toNat) hK1 hK2 h1 h2
    ⟨j0, hpos0.ne', hne.symm⟩ (by simp; omega) (by simp; omega)

/-- **Theorem F(ii), independence**: representatives of distinct classes are linearly
independent modulo `L`. -/
theorem representatives_independent (hB : StrongFieldGoal) (ha : ∀ j, E.a j ∈ L)
    (ht : ∀ j, E.t j ∉ L) {r : ℕ} (R : E.Representatives r) :
    LinearIndependent ℚ (Lsub.mkQ ∘ E.t ∘ R.rep) := by
  classical
  set w := Lsub.mkQ ∘ E.t ∘ R.rep with hw
  by_contra hdep
  rw [Fintype.not_linearIndependent_iff] at hdep
  let Pk : ℕ → Prop := fun k => ∃ g : Fin r → ℚ, ∑ i, g i • w i = 0 ∧ (∃ i, g i ≠ 0) ∧
    (Finset.univ.filter (fun i => g i ≠ 0)).card = k
  have hP : ∃ k, Pk k := by
    obtain ⟨g, hg, hnz⟩ := hdep
    exact ⟨_, g, hg, hnz, rfl⟩
  obtain ⟨g, hrel, hnz, hcard⟩ := Nat.find_spec hP
  set k0 := Nat.find hP
  have hmin : ∀ g' : Fin r → ℚ, ∑ i, g' i • w i = 0 → (∃ i, g' i ≠ 0) →
      k0 ≤ (Finset.univ.filter (fun i => g' i ≠ 0)).card :=
    fun g' h1 h2 => Nat.find_min' hP ⟨g', h1, h2, rfl⟩
  -- integer coefficients
  let Dn : ℕ := ∏ i, (g i).den
  have hDn : 0 < Dn := Finset.prod_pos fun i _ => (g i).den_pos
  have hden : ∀ i, (g i).den ∣ Dn := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let mm : Fin r → ℤ := fun i => (g i).num * ((Dn / (g i).den : ℕ) : ℤ)
  have hmmq : ∀ i, (mm i : ℚ) = g i * Dn := by
    intro i
    set qd : ℕ := Dn / (g i).den with hqd
    have h1 : (qd : ℚ) * (g i).den = Dn := by
      rw [hqd]; exact_mod_cast Nat.div_mul_cancel (hden i)
    have h2 : ((g i).den : ℚ) ≠ 0 := by exact_mod_cast (g i).den_pos.ne'
    have hg : g i = ((g i).num : ℚ) / (g i).den := (Rat.num_div_den _).symm
    have hm : (mm i : ℚ) = ((g i).num : ℚ) * (qd : ℚ) := by
      simp only [mm, Int.cast_mul, Int.cast_natCast, qd]
    calc (mm i : ℚ) = ((g i).num : ℚ) * (qd : ℚ) := hm
      _ = ((g i).num : ℚ) / (g i).den * ((qd : ℚ) * (g i).den) := by field_simp
      _ = g i * Dn := by rw [← hg, h1]
  have hmm0 : ∀ i, mm i ≠ 0 ↔ g i ≠ 0 := by
    intro i
    have hD : (Dn : ℚ) ≠ 0 := by exact_mod_cast hDn.ne'
    constructor
    · intro h h'
      apply h
      have : (mm i : ℚ) = 0 := by rw [hmmq, h', zero_mul]
      exact_mod_cast this
    · intro h h'
      apply h
      have : g i * Dn = 0 := by rw [← hmmq, h']; simp
      exact (mul_eq_zero.mp this).resolve_right hD
  -- the relation in `ℂ`
  set u : ℂ := ∑ i, (mm i : ℂ) * E.t (R.rep i) with hudef
  have huL : u ∈ L := by
    have h1 : (∑ i, g i • E.t (R.rep i)) ∈ L := by
      have : Lsub.mkQ (∑ i, g i • E.t (R.rep i)) = 0 := by
        rw [map_sum]; simpa [hw] using hrel
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
    have h2 : u = (Dn : ℂ) * ∑ i, g i • E.t (R.rep i) := by
      rw [hudef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Rat.smul_def]
      have : (mm i : ℂ) = ((g i * Dn : ℚ) : ℂ) := by exact_mod_cast hmmq i
      rw [this]; push_cast; ring
    rw [h2]
    exact L.mul_mem (L.algebraMap_mem _) h1
  set S := Finset.univ.filter (fun i => g i ≠ 0)
  have hS : ∀ i, i ∈ S ↔ mm i ≠ 0 := fun i => by simp [S, hmm0]
  -- independence of the support minus one index
  have hind : ∀ (mm' : Fin r → ℤ), (∀ i, mm' i ≠ 0 ↔ mm i ≠ 0) → ∀ j1, j1 ∈ S →
      LinearIndependent ℚ (fun i : Supp' mm' j1 => Lsub.mkQ (E.t (R.rep i))) := by
    intro mm' hsame j1 hj1
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra hci
    let g' : Fin r → ℚ := fun x => if h : mm' x ≠ 0 ∧ x ≠ j1 then c ⟨x, h⟩ else 0
    have hg'rel : ∑ x, g' x • w x = 0 := by
      rw [sum_split mm' j1 (fun x => g' x • w x) (fun x hx => by simp [g', hx])]
      have hj : g' j1 = 0 := by simp [g']
      rw [hj, zero_smul, zero_add, ← hc]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [g', x.2, hw]
    have hnz' : ∃ x, g' x ≠ 0 := ⟨i, by simp [g', i.2, hci]⟩
    have hle := hmin g' hg'rel hnz'
    have hsub : Finset.univ.filter (fun x => g' x ≠ 0) ⊆ S.erase j1 := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_cases h : mm' x ≠ 0 ∧ x ≠ j1
      · exact Finset.mem_erase.mpr ⟨h.2, (hS x).mpr ((hsame x).mp h.1)⟩
      · exact absurd (by simp [g', h]) hx
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hj1] at h3
    have hk : S.card = k0 := hcard
    have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨j1, hj1⟩
    omega
  have hk0pos : 0 < k0 := by
    obtain ⟨i, hi⟩ := hnz
    rw [← hcard]
    exact Finset.card_pos.mpr ⟨i, by simp [S, hi]⟩
  have hsum0 : ∀ i, mm i = 0 → (mm i : ℂ) * E.t (R.rep i) = 0 := fun i h => by simp [h]
  rcases (show k0 = 1 ∨ k0 = 2 ∨ 3 ≤ k0 by omega) with h1 | h2 | h3
  · -- one index
    rw [h1] at hcard
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    have hmi : mm i ≠ 0 := (hS i).mp (by rw [hi]; exact Finset.mem_singleton_self i)
    have hu : u = (mm i : ℂ) * E.t (R.rep i) := by
      rw [hudef, Finset.sum_eq_single i (fun x _ hx => hsum0 x (by
        by_contra h; exact hx (Finset.mem_singleton.mp (hi ▸ (hS x).mpr h))))
        (fun h => absurd (Finset.mem_univ i) h)]
    apply ht (R.rep i)
    have hmC : (mm i : ℂ) ≠ 0 := by exact_mod_cast hmi
    have : E.t (R.rep i) = u / (mm i : ℂ) := by rw [hu]; field_simp
    rw [this]
    exact L.div_mem huL (L.algebraMap_mem _)
  · -- two indices: Theorem F(i)
    rw [h2] at hcard
    obtain ⟨i1, i0, hne, hpair⟩ := Finset.card_eq_two.mp hcard
    have hm1 : mm i1 ≠ 0 := (hS i1).mp (by rw [hpair]; simp)
    have hm0 : mm i0 ≠ 0 := (hS i0).mp (by rw [hpair]; simp)
    have hu : u = (mm i1 : ℂ) * E.t (R.rep i1) + (mm i0 : ℂ) * E.t (R.rep i0) := by
      rw [hudef, Fintype.sum_eq_add i1 i0 hne (fun x hx => hsum0 x (by
        by_contra h
        have := (hS x).mpr h
        rw [hpair] at this
        simp at this
        tauto))]
    set v : ℚ := -(mm i0 : ℚ) / (mm i1 : ℚ)
    have hv : v ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hm0)) (by exact_mod_cast hm1)
    have hm1C : (mm i1 : ℂ) ≠ 0 := by exact_mod_cast hm1
    have hcexpr : E.t (R.rep i1) - (v : ℂ) * E.t (R.rep i0) = u / (mm i1 : ℂ) := by
      rw [hu]; simp only [v]; push_cast; field_simp; ring
    have hcL : E.t (R.rep i1) - (v : ℂ) * E.t (R.rep i0) ∈ L := by
      rw [hcexpr]; exact L.div_mem huL (L.algebraMap_mem _)
    obtain ⟨hvδ, hcalg, -, -⟩ := E.pairwiseGoal ha ht (R.rep i1) (R.rep i0) v hv hcL
    apply R.distinct i1 i0 hne
    show E.s (R.rep i1) - E.s (R.rep i0) ∈ k
    have hδ1 : (E.δ (R.rep i1) : ℂ) ≠ 0 := by exact_mod_cast E.delta_ne _
    have hδ0 : (E.δ (R.rep i0) : ℂ) ≠ 0 := by exact_mod_cast E.delta_ne _
    have hs : E.s (R.rep i1) - E.s (R.rep i0) =
        (E.t (R.rep i1) - (v : ℂ) * E.t (R.rep i0)) / (E.δ (R.rep i1) : ℂ) := by
      rw [hvδ]
      simp only [EqFamily.s]
      push_cast
      field_simp
    rw [hs]
    exact k.div_mem (mem_algebraicClosure_iff.mpr hcalg) (k.algebraMap_mem _)
  · -- at least three indices: two coefficients of the same sign
    have hS3 : 3 ≤ S.card := by rw [hcard]; exact h3
    let Pos := S.filter (fun i => 0 < mm i)
    let Neg := S.filter (fun i => mm i < 0)
    have hsplit : Pos.card + Neg.card = S.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun i _ h1 h2 => by omega)]
      congr 1
      ext i
      simp only [Pos, Neg, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
      · intro h
        have := (hS i).mp h
        rcases lt_or_gt_of_ne this with hlt | hgt
        · exact Or.inr ⟨h, hlt⟩
        · exact Or.inl ⟨h, hgt⟩
    by_cases hPos : 2 ≤ Pos.card
    · obtain ⟨j1, hj1, j0, hj0, hne⟩ := Finset.one_lt_card.mp hPos
      have hj1' := Finset.mem_filter.mp hj1
      have hj0' := Finset.mem_filter.mp hj0
      exact E.same_sign_absurd hB ha R.rep mm huL hudef.symm j1 j0 hne hj1'.2 hj0'.2
        (hind mm (fun _ => Iff.rfl) j1 hj1'.1)
    · have hNeg : 2 ≤ Neg.card := by omega
      obtain ⟨j1, hj1, j0, hj0, hne⟩ := Finset.one_lt_card.mp hNeg
      have hj1' := Finset.mem_filter.mp hj1
      have hj0' := Finset.mem_filter.mp hj0
      have hu' : ∑ i, ((-mm i : ℤ) : ℂ) * E.t (R.rep i) = -u := by
        rw [hudef, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; ring
      exact E.same_sign_absurd hB ha R.rep (fun i => -mm i) (L.neg_mem huL) hu' j1 j0 hne
        (by simp; exact hj1'.2) (by simp; exact hj0'.2)
        (hind (fun i => -mm i) (fun i => by simp) j1 hj1'.1)

end EqFamily
end LambertSchanuel

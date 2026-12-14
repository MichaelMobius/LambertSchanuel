import LambertSchanuel.Liouvillian

namespace LambertSchanuel

/-- The first n entries of a sequence, together with their exponentials. -/
noncomputable def towerGenerated (u : ℕ → ℂ) (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    (Set.range (fun i : Fin n => u i.val) ∪
      Set.range (fun i : Fin n => Complex.exp (u i.val)))

/-- Relative algebraic closure inside ℂ, regarded as a field over ℚ. -/
noncomputable def towerField (u : ℕ → ℂ) (n : ℕ) : IntermediateField ℚ ℂ :=
  (algebraicClosure (towerGenerated u n) ℂ).restrictScalars ℚ

noncomputable def towerSpan (u : ℕ → ℂ) (n : ℕ) : Submodule ℚ ℂ :=
  Submodule.span ℚ (Set.range (fun i : Fin n => u i.val))

/-- A reduced tower: at step n, either u_n or exp(u_n) is already present,
    and u_n is independent of the preceding generators. Indexing begins at 0. -/
def IsReducedTower (u : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, (u n ∈ towerField u n ∨ Complex.exp (u n) ∈ towerField u n) ∧
    u n ∉ towerSpan u n

def ExhaustsL (u : ℕ → ℂ) : Prop := ∀ x : ℂ, x ∈ L ↔ ∃ n, x ∈ towerField u n

/-- The extension form of Lemma 2.1, needed to prescribe the first generator
    for the π and log(N) applications. -/
def TowerExtensionGoal : Prop := ∀ (u : ℕ → ℂ) (n : ℕ),
  (∀ i < n, (u i ∈ towerField u i ∨ Complex.exp (u i) ∈ towerField u i) ∧
    u i ∉ towerSpan u i) →
  ∃ v : ℕ → ℂ, IsReducedTower v ∧ ExhaustsL v ∧ (∀ i < n, v i = u i)

/-- Target for Lemma 2.1 (existence of a reduced exhaustive tower). -/
def TowerExistenceGoal : Prop := ∃ u : ℕ → ℂ, IsReducedTower u ∧ ExhaustsL u

/-- Target for Proposition 2.2, including both assertions used downstream. -/
def TowerRankGoal : Prop := ∀ u : ℕ → ℂ, IsReducedTower u → ExhaustsL u →
  (∀ n : ℕ, Algebra.trdeg ℚ (towerField u n) = (n : Cardinal)) ∧
  (∀ (n : ℕ) (x : ℂ), x ∈ towerField u n → Complex.exp x ∈ towerField u n →
    x ∈ towerSpan u n) ∧
  (∀ x : ℂ, x ∈ L ↔ ∃ n, x ∈ towerSpan u n)

/-- Lemma 2.4, stated without a restriction at t=0. Coordinates 0 and 1
    stand for X and Y. Specializations are polynomial identities in ℂ[X]. -/
def RelativeDescentGoal : Prop := ∀ (u : ℕ → ℂ), IsReducedTower u → ExhaustsL u →
  ∀ (n : ℕ) (p : MvPolynomial (Fin 2) (towerField u n)) (t : ℂ),
    t ∈ L →
    MvPolynomial.eval₂ (algebraMap (towerField u n) ℂ)
      (fun i => if i = 0 then t else Complex.exp t) p = 0 →
    t ∈ towerSpan u n ∨
    MvPolynomial.eval₂ ((Polynomial.C : ℂ →+* Polynomial ℂ).comp
      (algebraMap (towerField u n) ℂ))
      (fun i => if i = 0 then Polynomial.C t else Polynomial.X) p = 0 ∨
    MvPolynomial.eval₂ ((Polynomial.C : ℂ →+* Polynomial ℂ).comp
      (algebraMap (towerField u n) ℂ))
      (fun i => if i = 0 then Polynomial.X else Polynomial.C (Complex.exp t)) p = 0

/-- The general descent conclusion for Lambert values, not just W(π). -/
def LambertDescentGoal : Prop := ∀ (u : ℕ → ℂ), IsReducedTower u → ExhaustsL u →
  ∀ (n : ℕ) (a w : ℂ), a ∈ towerField u n → a ≠ 0 →
    w * Complex.exp w = a → (w ∈ L ↔ w ∈ towerSpan u n)

end LambertSchanuel

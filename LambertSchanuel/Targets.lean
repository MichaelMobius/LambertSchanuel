import LambertSchanuel.EqFamily
import LambertSchanuel.Towers

/-! Proposition-valued specifications, not asserted theorems. A goal being well typed
is not a proof of it. The bridge only supplies Schanuel, not any of these goals. -/
namespace LambertSchanuel
open scoped BigOperators

noncomputable def relativeRank {n : ℕ} (b : Fin n → ℂ) : Cardinal :=
  Module.rank ℚ (Submodule.span ℚ (Set.range (Lsub.mkQ ∘ b)))

noncomputable def expField {n : ℕ} (b : Fin n → ℂ) : IntermediateField L ℂ :=
  IntermediateField.adjoin L (Set.range b ∪ Set.range (Complex.exp ∘ b))

/-- Theorem 1.1 (B), all finite tuples, and its equality case. -/
def StrongFieldGoal : Prop := ∀ (n : ℕ) (b : Fin n → ℂ),
  relativeRank b ≤ Algebra.trdeg L (expField b) ∧
  ((∀ i, IsAlgebraic (IntermediateField.adjoin L {b i}) (Complex.exp (b i))) →
    Algebra.trdeg L (expField b) = relativeRank b)

namespace EqFamily
variable {n : ℕ} (E : EqFamily n)

/-- Full pairwise statement of F(i), including both conclusions needed for C. -/
def PairwiseGoal : Prop := ∀ (j l : Fin n) (v : ℚ), v ≠ 0 →
  E.t j - (v : ℂ) * E.t l ∈ L →
  let c := E.t j - (v : ℂ) * E.t l
  v = E.δ j / E.δ l ∧ IsAlgebraic ℚ c ∧
  (∃ ρ σ : ℂ, (E.P j).eval ρ = 0 ∧ (E.P l).eval σ = 0 ∧
    c = (E.Q j).eval ρ - (v : ℂ) * (E.Q l).eval σ) ∧
  (∀ (D : ℕ) (m : ℤ), 0 < D → (m : ℚ) = (D : ℚ) * v →
    let A := E.a j ^ D * E.a l ^ (-m) * Complex.exp (-(D : ℂ) * c)
    IsAlgebraic ℚ A ∧ A ≠ 0)

/-- Full F(ii) using an exhaustive enumeration of classes. -/
def RankGoal : Prop := ∀ (r : ℕ) (R : E.Representatives r),
  LinearIndependent ℚ (Lsub.mkQ ∘ E.t ∘ R.rep) ∧
  Algebra.trdeg L (IntermediateField.adjoin L (Set.range E.z)) = (r : Cardinal) ∧
  AlgebraicIndependent L (E.z ∘ R.rep) ∧
  (∀ j, IsAlgebraic (IntermediateField.adjoin L (Set.range (E.z ∘ R.rep))) (E.z j))

/-- F(iii), with the original normalized coefficients and the algebraic shifts. -/
def AllLinearGoal : Prop := ∀ (r : ℕ) (R : E.Representatives r),
  ∃ c : Fin n → ℂ, (∀ j, IsAlgebraic ℚ (c j)) ∧
  (∀ j, E.t j = (E.δ j : ℂ) * E.s (R.rep (R.cls j)) + c j) ∧
  ∀ q : Fin n → ℚ,
    ((∑ j, (q j : ℂ) * E.t j) ∈ L ↔
      ∀ d : Fin r, (∑ j ∈ Finset.univ.filter (fun j => R.cls j = d), q j * E.δ j) = 0) ∧
    ((∑ j, (q j : ℂ) * E.t j) ∈ L →
      (∑ j, (q j : ℂ) * E.t j) = ∑ j, (q j : ℂ) * c j) ∧
    ((∑ j, (q j : ℂ) * E.t j) ∈ L → IsAlgebraic ℚ (∑ j, (q j : ℂ) * E.t j))

/-- Theorem F as one specification. The equivalence of approx is proved separately. -/
def ClassificationGoal : Prop := (∀ j, E.a j ∈ L) → (∀ j, E.t j ∉ L) →
  E.PairwiseGoal ∧ Equivalence E.approx ∧ E.RankGoal ∧ E.AllLinearGoal

end EqFamily

/-- The ideal of all polynomial relations at a finite tuple. -/
noncomputable def relationIdeal {n : ℕ} (K : IntermediateField ℚ ℂ) (z : Fin n → ℂ) :
    Ideal (MvPolynomial (Fin n) K) :=
  RingHom.ker (MvPolynomial.eval₂Hom (algebraMap K ℂ) z)

/-- Coefficient inclusion k → L. -/
noncomputable def kToL : (↥k) →+* (↥L) := (IntermediateField.inclusion k_le_L).toRingHom

/-- The ideal equality in Theorem 1.3 (C). The explicit geometric description
    by irreducible components is an additional target, not claimed here. -/
def AlgebraicRelationsGoal : Prop := ∀ (n : ℕ) (E : EqFamily n),
  (∀ j, E.a j ∈ L) → (∀ j, E.t j ∉ L) →
  relationIdeal L E.z = Ideal.map (MvPolynomial.map kToL) (relationIdeal k E.z)

/-- Theorem 1.4 (A): no membership, exact collisions, and exact rank. -/
def AlgebraicDataGoal : Prop := ∀ (n : ℕ) (E : EqFamily n),
  (∀ j, IsAlgebraic ℚ (E.a j)) → (∀ j, E.t j ≠ 0) →
  (∀ j, E.t j ∉ L ∧ E.z j ∉ L) ∧
  (∀ j l, E.approx j l ↔ E.s j = E.s l) ∧
  (∀ (r : ℕ) (R : E.Representatives r),
    Algebra.trdeg L (IntermediateField.adjoin L (Set.range E.z)) = (r : Cardinal))

/-- Corollary 4.2, all branches encoded as arbitrary complex solutions. -/
def LambertIndependenceGoal : Prop := ∀ (n : ℕ) (w : Fin n → ℂ),
  Function.Injective w → (∀ j, w j * Complex.exp (w j) ∈ L) →
  (∀ j, w j * Complex.exp (w j) ≠ 0) → (∀ j, w j ∉ L) → AlgebraicIndependent L w

def LambertPiGoal : Prop := ∀ w : ℂ, w * Complex.exp w = (Real.pi : ℂ) → w ∉ L

def LambertLogNatGoal : Prop := ∀ (N : ℕ), 2 ≤ N → ∀ w : ℂ,
  w * Complex.exp w = Complex.log (N : ℂ) →
  (w ∈ L ↔ ∃ m : ℕ, 2 ≤ m ∧ N = m ^ m ∧ w = Complex.log (m : ℂ))

def SelfPowerGoal : Prop := ∀ (N : ℕ), 2 ≤ N → ∀ x : ℝ, 1 < x →
  Real.rpow x x = (N : ℝ) →
  (((x : ℂ) ∈ L ↔ ∃ m : ℕ, x = (m : ℝ)) ∧
   ((x : ℂ) ∈ L ↔ ∃ m : ℕ, 2 ≤ m ∧ N = m ^ m))

/-- H(iii), as finite selections from the disjoint parameterized families.
    The Lambert inputs are distinct as values; self-power inputs are distinct N.
    The conclusion includes any mixed finite tuple, not just each family separately. -/
def JointIndependenceGoal : Prop := ∀ (p q : ℕ) (w : Fin p → ℂ)
    (N : Fin q → ℕ) (x : Fin q → ℝ),
  Function.Injective w → Function.Injective N →
  (∀ i, (IsAlgebraic ℚ (w i * Complex.exp (w i)) ∧ w i * Complex.exp (w i) ≠ 0) ∨
    w i * Complex.exp (w i) = (Real.pi : ℂ)) →
  (∀ j, 2 ≤ N j ∧ 1 < x j ∧ Real.rpow (x j) (x j) = (N j : ℝ) ∧
    ¬ ∃ m : ℕ, 2 ≤ m ∧ N j = m ^ m) →
  AlgebraicIndependent L (Sum.elim w (fun j => (x j : ℂ)))

end LambertSchanuel

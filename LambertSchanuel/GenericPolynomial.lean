import Mathlib
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! The one-variable generic polynomial step in Theorem F.
Mathlib already proves the degree and irreducibility for rational function
subfields. Here we specialize that result to polynomial functions.
The transport to a rational function field in several variables, and
the norm calculation, are subsequent steps. -/
namespace LambertSchanuel

open IntermediateField Polynomial

variable {K : Type*} [Field K]

/-- A nonconstant polynomial does not represent a constant rational function. -/
theorem polynomial_ratFunc_ne_const (p : Polynomial K) (hp : 0 < p.natDegree) :
    ¬ ∃ c : K, algebraMap (Polynomial K) (RatFunc K) p = RatFunc.C c := by
  rintro ⟨c, hc⟩
  have hn := congrArg RatFunc.num hc
  rw [RatFunc.num_algebraMap, RatFunc.num_C] at hn
  rw [hn, Polynomial.natDegree_C] at hp
  omega

/-- The extension K(X)/K(p(X)) has degree deg p. -/
theorem polynomial_ratFunc_finrank (p : Polynomial K) :
    Module.finrank
      (IntermediateField.adjoin K {algebraMap (Polynomial K) (RatFunc K) p})
      (RatFunc K) = p.natDegree := by
  simpa only [RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    Polynomial.natDegree_one, max_zero_right] using
    (RatFunc.finrank_eq_max_natDegree (algebraMap (Polynomial K) (RatFunc K) p))

/-- The generic equation over K(p(X)) is irreducible. The canonical
element of the subfield is kept as a subtype to avoid choice of coordinates. -/
theorem polynomial_ratFunc_irreducible (p : Polynomial K) (hp : 0 < p.natDegree) :
    let f := algebraMap (Polynomial K) (RatFunc K) p
    let J := IntermediateField.adjoin K {f}
    Irreducible (p.map (algebraMap K (↥J)) -
      Polynomial.C (⟨f, IntermediateField.subset_adjoin K _ (Set.mem_singleton f)⟩ : J)) := by
  dsimp only
  let f := algebraMap (Polynomial K) (RatFunc K) p
  let J := IntermediateField.adjoin K {f}
  have h := RatFunc.irreducible_minpolyX f (polynomial_ratFunc_ne_const p hp)
  have he : f.minpolyX (↥J) =
      p.map (algebraMap K (↥J)) -
        Polynomial.C (⟨f, IntermediateField.subset_adjoin K _ (Set.mem_singleton f)⟩ : J) := by
    unfold RatFunc.minpolyX
    dsimp only [f]
    rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, Polynomial.map_one, mul_one]
    rfl
  change Irreducible (p.map (algebraMap K (↥J)) -
    Polynomial.C (⟨f, IntermediateField.subset_adjoin K _ (Set.mem_singleton f)⟩ : J))
  rw [← he]
  exact h

end LambertSchanuel

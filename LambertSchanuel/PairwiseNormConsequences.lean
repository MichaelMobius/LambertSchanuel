import LambertSchanuel.RootSeparation
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators

/-! Consequences of the cleared two-factor norm identity in F(i).
The identity itself must still be derived over the actual exponent field;
its sign and extension-degree multiplicities are not silently assumed. -/
namespace LambertSchanuel
open Polynomial

/-- The resultant root polynomial has degree deg P, with multiplicities. -/
theorem exponentRootPolynomial_natDegree (P Q : Polynomial ℂ) :
    (exponentRootPolynomial P Q).natDegree = P.natDegree := by
  unfold exponentRootPolynomial
  have he : P.roots.map (fun x => X - C (Q.eval x)) =
      (P.roots.map (fun x => Q.eval x)).map (fun x => X - C x) := by
    rw [Multiset.map_map] <;> rfl
  rw [he, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card,
    Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree]

/-- Every zero of the resultant root polynomial is the image of a root of P. -/
theorem exponentRootPolynomial_eval_zero_iff (P Q : Polynomial ℂ) (x : ℂ) :
    (exponentRootPolynomial P Q).eval x = 0 ↔
      ∃ ρ ∈ P.roots, x = Q.eval ρ := by
  classical
  rw [eval_exponentRootPolynomial, Multiset.prod_eq_zero_iff]
  simp [Multiset.mem_map, sub_eq_zero, eq_comm]

/-- A nonzero affine change preserves polynomial degree. -/
theorem affine_comp_natDegree {K : Type*} [Field K] (p : Polynomial K)
    (v c : K) (hv : v ≠ 0) :
    (p.comp (C v * X + C c)).natDegree = p.natDegree := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_add_C,
    Polynomial.natDegree_C_mul hv, Polynomial.natDegree_X, mul_one]

/-- Comparing degrees in a cleared norm identity. -/
theorem degree_of_two_factor_identity {K : Type*} [Field K] (p q : Polynomial K)
    (v c a : K) (hv : v ≠ 0) (ha : a ≠ 0)
    (hp : 0 < p.natDegree) (hq : q ≠ 0) (m n : ℕ)
    (h : (p.comp (C v * X + C c)) ^ m = C a * q ^ n) :
    m * p.natDegree = n * q.natDegree := by
  have hd := affine_comp_natDegree p v c hv
  have hp' : p.comp (C v * X + C c) ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hd
    exact (Nat.ne_of_gt hp) hd.symm
  have he := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_pow' (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hp')),
    Polynomial.natDegree_C_mul ha,
    Polynomial.natDegree_pow' (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hq)), hd] at he
  exact he

namespace EqFamily
variable {n : ℕ} (E : EqFamily n)

/-- Root matching gives the algebraic translation required in F(i),
once the cleared norm identity is available. -/
theorem algebraic_shift_of_two_factor_identity (j l : Fin n) (v c a : ℂ) (hvAlg : IsAlgebraic ℚ v)
    (m d : ℕ) (hm : m ≠ 0) (hd : d ≠ 0)
    (h : ((exponentRootPolynomial (E.P j) (E.Q j)).comp (C v * X + C c)) ^ m =
      C a * (exponentRootPolynomial (E.P l) (E.Q l)) ^ d)
    (σ : ℂ) (hσ : σ ∈ (E.P l).roots) :
    ∃ ρ : ℂ, (E.P j).eval ρ = 0 ∧ (E.P l).eval σ = 0 ∧
      c = (E.Q j).eval ρ - v * (E.Q l).eval σ ∧ IsAlgebraic ℚ c := by
  let x := (E.Q l).eval σ
  have hroot : (exponentRootPolynomial (E.P l) (E.Q l)).eval x = 0 :=
    (exponentRootPolynomial_eval_zero_iff _ _ _).mpr ⟨σ, hσ, rfl⟩
  have he := congrArg (fun p : Polynomial ℂ => p.eval x) h
  simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, hroot,
    zero_pow hd, mul_zero] at he
  have hz : (exponentRootPolynomial (E.P j) (E.Q j)).eval (v * x + c) = 0 := by
    by_contra hn
    exact (pow_ne_zero m hn) he
  obtain ⟨ρ, hρ, hv⟩ := (exponentRootPolynomial_eval_zero_iff _ _ _).mp hz
  have hρ' : (E.P j).eval ρ = 0 := Polynomial.isRoot_of_mem_roots hρ
  have hσ' : (E.P l).eval σ = 0 := Polynomial.isRoot_of_mem_roots hσ
  have hc : c = (E.Q j).eval ρ - v * (E.Q l).eval σ := by
    dsimp [x] at hv
    rw [← hv]
    ring
  refine ⟨ρ, hρ', hσ', hc, ?_⟩
  rw [hc]
  exact (E.image_of_root_algebraic j ρ hρ').sub
    (hvAlg.mul (E.image_of_root_algebraic l σ hσ'))

end EqFamily
end LambertSchanuel

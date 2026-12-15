import LambertSchanuel.ResultantGcd

/-! Remove the residual Y-degree hypothesis from the coprime direction of D.
The zero-degree case follows directly from transcendence of the parameter. -/
namespace LambertSchanuel
open Polynomial

theorem constant_Y_resultant_eq_zero_of_transcendental
    (H : BiPoly) {v y : ℂ} (hv : ¬ IsAlgebraic ℚ v)
    (hd : H.natDegree = 0) (he : evalVY v y H = 0) : H = 0 := by
  have hc : H = Polynomial.C (H.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hroot : (H.coeff 0).eval₂ (algebraMap k ℂ) v = 0 := by
    have he' : evalVY v y (Polynomial.C (H.coeff 0) : BiPoly) = 0 :=
      (congrArg (fun p : BiPoly => evalVY v y p) hc).symm.trans he
    simpa [evalVY] using he'
  have hzero : H.coeff 0 = 0 := by
    by_contra hn
    have ha : IsAlgebraic k v := ⟨H.coeff 0, hn, by rw [Polynomial.aeval_def]; exact hroot⟩
    exact hv (ha.restrictScalars ℚ)
  rw [hc, hzero, Polynomial.C_0]

/-- The coprime direction of D, without a separate Y-degree assumption. -/
theorem theoremD_gcd_no_degree
    {P₁ Q₁ P₂ Q₂ : (k : Type)[X]} {a₁ a₂ : k}
    {m₁ m₂ : ℕ} (ha₁ : a₁ ≠ 0) (hm₁ : 0 < m₁) (hQ₁ : 0 < Q₁.natDegree)
    (hQ₂ : 0 < Q₂.natDegree)
    (hgcd : IsRelPrime (Hres P₁ Q₁ a₁ m₁) (Hres P₂ Q₂ a₂ m₂))
    {v z₁ z₂ : ℂ} (hv : v ≠ 0)
    (h₁ : (Q₁.map (algebraMap k ℂ)).eval z₁ = m₁ * v)
    (h₁' : (P₁.map (algebraMap k ℂ)).eval z₁ * Complex.exp (m₁ * v) = a₁)
    (h₂ : (Q₂.map (algebraMap k ℂ)).eval z₂ = m₂ * v)
    (h₂' : (P₂.map (algebraMap k ℂ)).eval z₂ * Complex.exp (m₂ * v) = a₂) : False := by
  by_cases hd : (Hres P₁ Q₁ a₁ m₁).natDegree ≠ 0 ∨ (Hres P₂ Q₂ a₂ m₂).natDegree ≠ 0
  · exact theoremD_gcd ha₁ hm₁ hQ₁ hQ₂ hd hgcd hv h₁ h₁' h₂ h₂'
  · push_neg at hd
    have ht := transcendental_of_collision hermiteLindemann ha₁ hm₁ hQ₁ hv h₁ h₁'
    have hz₁ := constant_Y_resultant_eq_zero_of_transcendental _ ht hd.1
      (evalVY_Hres_eq_zero hQ₁ h₁ h₁')
    have hz₂ := constant_Y_resultant_eq_zero_of_transcendental _ ht hd.2
      (evalVY_Hres_eq_zero hQ₂ h₂ h₂')
    rw [hz₁, hz₂] at hgcd
    exact not_isUnit_zero (hgcd (dvd_refl (0 : BiPoly)) (dvd_refl (0 : BiPoly)))

end LambertSchanuel

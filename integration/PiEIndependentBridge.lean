import LambertSchanuel.PiEIndependent
import OAI.NumberTheory.Transcendence.Exponential.EulerPi

namespace LambertSchanuel

/-- This conclusion uses the pinned external algebraic independence
theorem directly. The external closure must be built and audited. -/
theorem integrated_pi_add_e_direct :
    Transcendental ℚ (Real.pi + Real.exp 1) :=
  pi_add_e_of_independence
    OAI.NumberTheory.Transcendence.Exponential.algebraicIndependent_e_pi

end LambertSchanuel

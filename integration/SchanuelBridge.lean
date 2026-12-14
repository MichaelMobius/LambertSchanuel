import LambertSchanuel.Schanuel
import OAI.NumberTheory.Transcendence.Schanuel

/-! This module is built separately inside the pinned upstream Lake environment.
It does not import any local draft or assume any local mathematical theorem. -/
namespace LambertSchanuel

theorem schanuel_verified : SchanuelConjecture := by
  intro n z hz
  exact OAI.NumberTheory.Transcendence.schanuel n z hz

#print axioms LambertSchanuel.schanuel_verified

end LambertSchanuel

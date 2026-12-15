/-
Root of the library: `lake build` compiles every module of the development.

* `LambertSchanuel.Paper` states each numbered result of the article and imports, directly or
  indirectly, everything its proofs need.
* `LambertSchanuel.Targets` and `LambertSchanuel.Arith` hold the statement abbreviations.
* The remaining imports are certified auxiliary routes that the article's proofs do not use: the
  norm/resultant route to Theorem 1.2 (kept as audited algebra, not assembled into a second
  proof) and conditional consequences about `π + e`.
-/
import LambertSchanuel.Arith
import LambertSchanuel.Targets
import LambertSchanuel.Paper
-- auxiliary routes, not used by `Paper`
import LambertSchanuel.GlobalRelationReduction
import LambertSchanuel.NormClearing
import LambertSchanuel.PiE
import LambertSchanuel.PiEIndependent

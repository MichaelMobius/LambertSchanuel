# Statement coverage — 2026-12-14

Scope: Lean statements in the repository. This is a mapping of formal targets, not a completed adversarial comparison with the original manuscript. A declaration taking `hSC : SchanuelConjecture` proves an implication, not Schanuel's conjecture.

Evidence: [main 195-entry audit](https://github.com/MichaelMobius/LambertSchanuel/actions/runs/49371982315); [conditional main theorem branch audit](https://github.com/MichaelMobius/LambertSchanuel/actions/runs/49382129651). Integrated sources at `129da469`; combined audit [passed 233 entries](https://github.com/MichaelMobius/LambertSchanuel/actions/runs/49383469362).

| Paper | Formal declaration | Scope |
|---|---|---|
| SC | `SchanuelConjecture` | Native proposition; external bridge not certified here |
| Lemma 2.1 | `towerExistenceGoal`, `towerExtensionGoal` | Audited |
| Prop. 2.2 | `towerRankGoal_of_schanuel` | Audited conditional |
| B | `strongFieldGoal_of_schanuel` | Audited conditional, lower bound and equality |
| Lemma 2.4 | `relativeDescentGoal_of_schanuel` | Audited conditional |
| F(i) | `EqFamily.pairwiseGoal` | Audited; slope, algebraic shift, roots and algebraic nonzero ratio |
| F(ii) | `EqFamily.representatives_independent`, `rankGoal_of_representatives_independent` | Audited, conditional on B / representative independence respectively |
| F(iii) | `classificationGoal_of_schanuel` | Audited conditional, all three conjuncts assembled |
| C | `algebraicRelationsGoal_of_schanuel` | Audited conditional ideal equality; explicit geometric component description still to compare/formalize |
| A | `algebraicDataGoal_of_schanuel` | Audited conditional no-membership, collisions and rank |
| G | `lambertDescentGoal_of_schanuel`, `lambert_pi_of_schanuel` | Audited conditional |
| H | `lambert_logNat_of_schanuel`, `self_power_of_schanuel`, `jointIndependenceGoal_of_schanuel` | Audited conditional |
| D | `no_collision_of_schanuel` | Audited sufficient resultant obstruction under explicit hypotheses |
| E | `exists_poly_generator_PQ`, `propositionE_poly`, `natDegree_generator_coprime` | Generator and fibre results audited; infinitude of collision pairs for degree >1 not certified |
| Cor. 4.1 | `corollary41` | Audited with SC and classification hypotheses; classification now available from SC |
| Cor. 4.2 | `lambertIndependenceGoal_of_schanuel` | Audited conditional |
| Additional consequences | `marker_independence`, `trdeg_eq_card_generator_values`, `independence_coprime` | Audited with SC and classification |
| π+e | `pi_add_e_transcendental` | New conditional proof candidate; audit pending |
| π+e from independence | `pi_add_e_of_independence` | New Mathlib-only implication; audit pending |
| Direct external composition | `integrated_pi_add_e_direct` | Pinned EulerPi theorem; integrated audit pending |
| External composition | `integrated_classification`, `integrated_pi_add_e` | New bridge candidates; upstream closure and composition not certified |

## Fidelity audit

The eight additional declarations in `Fidelity.lean` passed the [Claude branch audit](https://github.com/MichaelMobius/LambertSchanuel/actions/runs/49390724953) and are now included in the main CI. These state the exact cardinality of normalized exponents, the combined consequences of A, and the corollaries with SC as their only mathematical hypothesis. See `AUDIT_TARGETS.md` for the statement comparison, including its historical v5 notes. The joint audit of this integration is pending.

## Additional v6 coverage

The exact tower step dichotomy and degenerate collisions in `RemainingElementary.lean` passed the [250-entry main audit](https://github.com/MichaelMobius/LambertSchanuel/actions/runs/49393417333). `Prop23.lean` now provides Proposition 2.3(a), `towerRelativeRankGoal_of_schanuel`, for finite reduced towers, with four declarations certified in [Claude's audit2 branch](https://github.com/MichaelMobius/LambertSchanuel/actions/runs/49400380373). The combined audit is pending. `LinCurves.lean` is a candidate for general Corollary 2.5; its initial audit failed and corrections are pending verification.

## Remaining obligations

- Joint audit after branch integration passed; reconcile actual theorem statements and manuscript hypotheses, including D/E degeneracies and C geometric scope.
- Formalize the infinitude assertion of E under the paper's exact assumptions.
- Verify the pinned external bridge and full dependency closure independently before any unconditional claim.
- The alternative norm-based F proof is not assembled into a second complete proof. The specialization proof already supplies the conditional F target.

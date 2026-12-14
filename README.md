# LambertSchanuel

Lean companion to *Algebraic Independence and Algebraic Relations of Exponential-Polynomial Constants over the Liouvillian Numbers, Assuming Schanuel's Conjecture*.

## Verification status (2026-12-14)

The Mathlib-only conditional development has passed a full CI audit of 195 named declarations at [ec7197fd](https://github.com/MichaelMobius/LambertSchanuel/actions/runs/49371982315). The separate [Claude branch audit](https://github.com/MichaelMobius/LambertSchanuel/actions/runs/49382129651) certifies the principal conditional theorems B, F, C, A, H(iii), and Corollary 4.2; its sources were integrated at `129da469`. The joint audit at [129da469](https://github.com/MichaelMobius/LambertSchanuel/actions/runs/49383469362) passed all 233 named audit entries (some repeated).

Schanuel's conjecture is an explicit argument of the conditional theorems, not a new local axiom. This does **not** certify Schanuel itself or an unconditional theorem about π+e. The external bridge remains a separate build and verification obligation. See [COVERAGE.md](COVERAGE.md) for precise scope.

## Pinned toolchain

- Lean: `leanprover/lean4:v4.34.1`
- Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612`
- External OpenAI math checkout: `0a7d702ba75db81ba09de7600adeefcd637588c1`

## Reproduction

Prerequisites: Bash, Git, Python 3, elan/Lean/Lake, network access and sufficient disk. On Windows use WSL.

```bash
bash scripts/build_conditional.sh --proof-steps
```

This compiles the local modules and runs explicit `#print axioms` checks, allowing only `propext`, `Classical.choice`, and `Quot.sound`. Check the actual run results and logs, not just the presence of a proposition in `Targets.lean`. Counts of audit entries may include duplicate declarations and are not percentages of the article.

## Main entry points

Import `LambertSchanuel.MainTheorems` for the integrated conditional classification and its consequences. `TheoremB.lean` proves the strong-field bound from finite reduced towers. `FCore.lean`, `FWeights.lean`, `FPairwise.lean`, `FSign.lean` and `FIndependence.lean` prove F by common monic factors, weighted degrees and specialization. `TheoremC.lean` and the Lang modules prove ideal descent. The parallel norm/resultant route is retained as certified auxiliary algebra, not asserted as a second complete proof of F.

`PiE.lean` and `PiEIndependent.lean` contain certified implications about π+e, not an unconditional theorem. The [full review-branch audit](https://github.com/MichaelMobius/LambertSchanuel/actions/runs/49406043472) passed 261 entries, including Lin's general corollary and the corrected simple-extension norm formula. The [remaining-branch audit](https://github.com/MichaelMobius/LambertSchanuel/actions/runs/49410738161) passed 20 additional entries in the new Lindemann, examples/remarks and resultant-gcd audit files. Those sources are integrated; combined CI pending. The coprime direction of D is now unconditional under its explicit hypotheses.

## Optional external integration

```bash
bash scripts/build_integrated.sh --schanuel-only
bash scripts/build_integrated.sh --main-theorems
bash scripts/build_integrated.sh --pi-e-independent
```

The first command targets the native Schanuel bridge; the second composes it with the local main theorems and π+e. The third uses the pinned EulerPi module and the external theorem of algebraic independence of e and π, avoiding the general Schanuel closure. See the [independent verification report](https://math.mit.edu/~drew/schanuel/) (updated 2026-12-12: individual checks pass; native whole-closure replay still running). These are experimental build targets, **not certified external results**. The pinned checkout can be supplied through `OAI_CHECKOUT`. The dependency closure may exceed hosted CI resources. No upstream source is modified. Inspect logs and actual axiom reports before making any unconditional claim.

The project still requires a statement-by-statement comparison with the manuscript, especially the geometric description in C and the infinitude assertion in E.

## Sources and attribution

`LambertSchanuel/Lindemann/` contains a backport of Yuyang Zhao's Lindemann–Weierstrass formalization from Mathlib, with original copyright headers and Apache 2.0 license retained. The backport header identifies the upstream master snapshot by date (2026-12-14); an exact upstream revision remains to be recorded. See the [Mathlib repository](https://github.com/leanprover-community/mathlib4).

External source: https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1 (not vendored). The optional bridge imports the pinned source; this repository does not independently establish its correctness or successful compilation.


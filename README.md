# LambertSchanuel

A Lean 4 formalization of the article *Algebraic Independence and Algebraic Relations of
Exponential-Polynomial Constants over the Liouvillian Numbers, Assuming Schanuel's
Conjecture* (Michael Hurtado, Pontificia Universidad Católica del Perú).

## What is proved

The numbered results of the article are stated in full in
[`LambertSchanuel/Paper.lean`](LambertSchanuel/Paper.lean), one declaration per result, each
closed by the proofs in the rest of the library.

- **Conditional results.** Schanuel's conjecture is the ordinary proposition
  `SchanuelConjecture`. The conditional results take it as an explicit hypothesis
  `hSC : SchanuelConjecture`, so they prove *implications*. The repository adds no axioms.
- **Unconditional results.** These use no hypothesis: Theorem 1.7, Proposition 1.8, Lemma 2.1,
  Lemma 3.1, the binomial criterion, and Remark 4.3 (via Gelfond–Schneider).
- **Not formalized.** The effective procedure of Remark 5.1 and the numerical Table 1.

Every audited declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
`scripts/check_axioms.py` fails if any other axiom appears, including `sorryAx`.

The kernel checks that each statement in `Paper.lean` is what was proved. It does not check
that these statements say what the article means. [`PAPER_REVIEW.md`](PAPER_REVIEW.md) lists
the encoding choices a reviewer should compare against the manuscript.

## Toolchain

- Lean `leanprover/lean4:v4.34.1`
- Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`
- All dependency revisions are pinned in `lake-manifest.json`.

## Reproduction

Prerequisites: Bash, Git, Python 3 and elan. On Windows, use WSL.

```bash
lake exe cache get
lake build                                   # every module of the library
lake env lean audit/PaperAudit.lean > paper.log
python3 scripts/check_axioms.py audit/PaperAudit.lean paper.log
```

The full audit compiles each module and checks the axioms of every named declaration in
`audit/`. GitHub Actions runs it on every push.

```bash
bash scripts/build_conditional.sh --proof-steps
```

## Independent kernel check

`scripts/kernel_check.sh` exports the full closure of the 37 audited statements, Mathlib
included, with lean4export. Five type checkers from the official Lean release then re-check
it: `con-leche`, `con-ron`, `nanoda`, `leanchecker` and `leanchecker-paranoid`. A sanity
check first makes each checker reject a tampered export. All five accept the closure; see
[`VERIFICATION.md`](VERIFICATION.md). The workflow *Lean CI - independent kernel check* runs
it on every change to the library.

## Layout

| Path | Contents |
|---|---|
| `LambertSchanuel/Paper.lean` | The article's results, stated in full |
| `LambertSchanuel/Targets.lean`, `Towers.lean` | Statement abbreviations (`…Goal`) used by the proofs |
| `LambertSchanuel/*.lean` | Proofs (98 modules; `lake build` compiles all of them) |
| `LambertSchanuel/Lindemann/` | Backport of Mathlib's Lindemann–Weierstrass theorem |
| `LambertSchanuel/GelfondSchneider/` | Karatarakis–Wiedijk proof of the Gelfond–Schneider theorem |
| `audit/` | `#print axioms` files, one per module or theme |
| `scripts/` | Build and audit scripts and the axiom checker |
| `integration/` | Experimental bridge to an external proof of Schanuel's conjecture (see below) |
| `docs/` | Earlier coverage notes, statement audits and design notes, kept for the record |

Some modules are certified auxiliary routes that `Paper.lean` does not use:
`GlobalRelationReduction` and its dependencies (a norm/resultant route to Theorem 1.2), and
`PiE` and `PiEIndependent` (conditional consequences about `π + e`). The root module imports
them, so `lake build` checks them too.

## External Schanuel bridge (experimental, not certified)

`integration/` and `scripts/build_integrated.sh` try to compose the conditional theorems with
the Lean proof of Schanuel's conjecture in the OpenAI `math` repository, pinned at
`0a7d702ba75db81ba09de7600adeefcd637588c1`. That source is not vendored. The workflow
`Lean CI - pinned OpenAI bridge` runs only on manual request, since the external closure takes
one to two hours. So far no bridge build has succeeded, so **no unconditional conclusion is
claimed** from it.

## Sources and attribution

- `LambertSchanuel/Lindemann/` is adapted from Mathlib's
  `Mathlib/NumberTheory/Transcendental/Lindemann/` at revision
  `7170c5959a4cb3b082b989384d39eb11aabb2708`, the last change to that directory before the
  2026-12-14 snapshot. The author is Yuyang Zhao, under the Apache 2.0 license, and the
  original headers are kept.
- `LambertSchanuel/GelfondSchneider/` is adapted from the Gelfond–Schneider formalization by
  Michail Karatarakis and Freek Wiedijk (arXiv:2603.24823), from branch `gs-statement` of
  `github.com/mkaratarakis/mathlib4` at commit `898bdfe`, under the Apache 2.0 license. Changes:
  - import paths;
  - the vendored `House.lean` is renamed to the namespace `GSNumberField` to avoid clashes with
    the pinned Mathlib;
  - one ambiguous name is qualified.
- Parts of the development were written with the assistance of AI systems (ChatGPT, Claude).
  All proofs are checked by the Lean kernel.

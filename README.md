# LambertSchanuel — integration candidate

Companion development for *Algebraic Independence and Algebraic Relations of Exponential-Polynomial Constants over the Liouvillian Numbers, Assuming Schanuel's Conjecture*.

**Status: NOT a complete or machine-verified formalization.** This package is a migration of the supplied initial ZIP to the environment used by the external Schanuel verification, with a direct bridge, definitions, fuller theorem specifications, and candidate proof scripts for foundational and downstream lemmas. No Lean executable or network access was available when this package was prepared. Neither the new source files nor the external dependency build have been compiled here. The original arithmetic file is byte-identical to the supplied ZIP; its earlier compilation is reported by the original README but has not been reproduced under the new toolchain. The previous draft with proof placeholders and the manuscript are retained in the original integration archive, not in this repository upload candidate.

## Pinned versions

- Lean: `leanprover/lean4:v4.34.1`
- Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612`
- OpenAI math: `0a7d702ba75db81ba09de7600adeefcd637588c1`

The Mathlib-only package uses its exact pinned Git revision rather than `master`.
No old lockfile is reused. Lake generates a new manifest from the pinned revision on the first run; retain it and the resulting logs for reproducibility. A separately generated integrated workspace reuses the same pin. The upstream code is not vendored in the ZIP and is fetched from the original repository with its own license and attribution intact.

## 1. Conditional development (no upstream OpenAI checkout)

Prerequisites: Linux/macOS or Windows with WSL, Bash, Git, Python 3, and elan/Lean/Lake. The integrated script specifically uses Linux `readlink -f`; on macOS use a GNU coreutils equivalent or WSL/Linux. You need network access for the first dependency resolution and cache download, and sufficient disk space for Mathlib. Use a shell in the directory containing `lakefile.toml`:

```bash
bash scripts/build_conditional.sh
```

The script installs no system software, checks the toolchain and the Mathlib commit, builds the local root module, and runs an axiom audit on the foundational proof candidates and preserved arithmetic. To attempt the additional candidate lemmas and the conditional Lambert reduction:

```bash
bash scripts/build_conditional.sh --proof-steps
```

If either fails, inspect `logs/`. Fix any elaboration/API errors before claiming the corresponding lemma has been checked. The `Targets.lean` file contains proposition-valued specifications, not proofs; successful compilation does not prove any of those propositions.

## 2. Integrated development (external Schanuel theorem)

```bash
bash scripts/build_integrated.sh --schanuel-only
```

Or, to also use the verified upstream discrepancy theorem:

```bash
bash scripts/build_integrated.sh
```

The script fetches the pinned OpenAI checkout into `.work/openai-math`, or accepts a clean existing checkout at that exact commit through `OAI_CHECKOUT=/path/to/openai-math`. It creates a separate minimal Lake workspace in `.work/integrated`, symlinks the upstream OAI sources, and builds only the requested bridge module's dependency closure. The pinned upstream Lake project itself contains many unrelated dependencies; the integration uses a minimal Mathlib-only project because the independent report describes this theorem's dependency closure as requiring Mathlib and the OAI sources. This minimal workspace design is a build candidate and has not been validated locally. If imports outside that layout or Lake options prove necessary, reconcile against the original upstream Lake configuration before using the bridge. Do not alter the upstream theorem to make a local build pass.

The external closure is very large (the MIT report lists 5,984 OAI modules for Schanuel alone). Prefer a machine with substantial CPU/RAM/disk or compatible prebuilt artifacts from a trusted source; the script does not claim that a Mathlib cache contains the OAI binaries. Run external code in an isolated build environment and follow the upstream licensing terms. A clean checkout is checked before and after the build. No credentials, uploads or remote repository changes are performed by the scripts.

The audit checks actual `#print axioms` output, requiring an explicit report for each named theorem and rejecting any axioms beyond `propext`, `Classical.choice`, and `Quot.sound`. It fails on `sorryAx` or missing reports. This is an axiom-dependency check, not a fresh independent kernel replay of the entire external closure. External code and the paper statements require separate review. The log parser itself is tested only with synthetic output in this environment.

## 3. Mathematical workflow

- `LambertSchanuel/Schanuel.lean`: exact native transcendence-degree formulation.
- `Liouvillian.lean`: intersection defining L, algebraic closure k, quotient subspace, and proof candidates for closure and membership.
- `Towers.lean`: exp-log fields, rational spans, and tower/descent specifications.
- `EqFamily.lean`: original equation data, positive degree ratios, normalized exponents, equivalence relation, and exhaustive representatives.
- `Targets.lean`: full central statements as propositions, including rank, rational linear relations, ideal descent, Lambert and self-power applications.
- `ProofSteps.lean`: candidate elementary proofs of shift equivalence, ideal inclusion, and coefficient grouping modulo L.
- `LambertFromClassification.lean`: candidate derivation of the Lambert corollary from explicit full classification hypotheses.
- `integration/`: native Schanuel bridge, optional discrepancy bridge, and audit sources. Neither bridge proves any local paper theorem by itself.
- `DERIVATION_ROUTE.md`: a mathematical proof of the relative Schanuel inequality using the upstream discrepancy theorem, with a Lean implementation plan. This may simplify the integrated proof of B but does not replace the tower proof of G or the norm proof of F.
- `COVERAGE.md`: exact statement coverage and open proof obligations.
- Historical statements, configuration and the unpublished manuscript are omitted from this repository upload candidate; retain the original archive separately.

The main implementation priority is to prove B, then F, then C, followed by the remaining results. The alternative integrated proof of B must be distinguished from the conditional route that assumes only the Schanuel inequality. The archive is a development package, not a certificate and not suitable for labeling the entire article as formally verified.

## Sources and attribution

- OpenAI: https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1 (external source, not included).
- Schanuel theorem: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean
- Discrepancy theorem: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/Discrepancy.lean
- Andrew Sutherland, MIT: https://math.mit.edu/~drew/schanuel/ (report dated 2026-12-12, theorem-level checks and lean4lean replay pass; native whole-closure replay still running in that report).

## GitHub Actions

The repository has two workflows. `Lean CI - local proof candidates` runs on pushes, pull requests and manual dispatch, builds the candidate modules and audits the named proofs. `Lean CI - pinned OpenAI bridge` is manual only, defaults to Schanuel alone, and has an optional discrepancy bridge. The latter is an experimental resource-intensive build; a standard hosted runner may run out of disk, RAM or time. A successful bridge build is not a proof of the article. Both jobs preserve logs and the resolved dependency manifest as artifacts when possible. The manifest is not yet resolved; commit the generated lockfile after verifying the first run. Action version tags should be replaced with reviewed immutable commit SHAs before treating CI as a long-term archival configuration.

The workflows have been checked for YAML syntax, but have not been executed on GitHub. Start with a private repository if the work is not yet ready for public release; check Actions spending limits and included minutes before invoking the heavy manual job. No remote repository has been created or updated by preparing this archive.

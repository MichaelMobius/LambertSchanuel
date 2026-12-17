# Independent kernel check

The usual audit (`scripts/build_conditional.sh`) compiles the library with Lean and checks the
axioms of every audited declaration with `#print axioms`. Both rely on Lean's own kernel.
This check removes that dependence for the article's statements.

It follows the method of A. Sutherland's verification report on the OpenAI Lean proof of
Schanuel's conjecture (https://math.mit.edu/~drew/schanuel/).

## What is checked

1. `lake build LambertSchanuel.Paper`.
2. [lean4export](https://github.com/leanprover/lean4export) (tag `v4.34.0`, built with this
   project's toolchain) writes the **full closure** of the 37 declarations of
   `audit/PaperAudit.lean` to an NDJSON export:
   - the 32 manuscript-level statements of `Paper.lean`;
   - the 5 normalization statements of §§5–6;
   - every declaration they depend on, including Mathlib, Lindemann–Weierstrass and
     Gelfond–Schneider.
3. Five type checkers bundled with the official Lean release `v4.37.0-rc2`, installed with
   `elan`, re-check every declaration of the export from scratch:

   | Checker | What it is |
   |---|---|
   | `con-leche` | Independent kernel (leanprover/con-leche), `--verified` mode |
   | `con-ron` | Independent kernel, `--verified` mode |
   | `nanoda` | Independent kernel in Rust (ammkrn/nanoda_lib); only `propext`, `Classical.choice` and `Quot.sound` are permitted as axioms |
   | `leanchecker` | Lean's kernel, replaying the export |
   | `leanchecker-paranoid` | Lean's kernel built with extra internal checks |

4. **Sanity check.** Every checker must:
   - accept a small correct export;
   - reject the same export after one literal is changed, so that it claims `2 + 2 = 5`.

   `con-leche`, `con-ron` and `nanoda` must also reject a `sorry`. Lean's two kernels accept
   `sorry`, because it enters as an axiom. Axioms are policed by `nanoda`'s whitelist and by
   the `#print axioms` audit.

## Result

All five checkers accept the full closure of all 37 statements.

The reference run is at commit `88c2ca4` (GitHub Actions run `50056450789`, workflow
*Lean CI - independent kernel check*):

| | |
|---|---|
| Export | 537,471,478 bytes, 10,031,768 lines |
| SHA-256 of the export | `1f4c450137bc3d34c2255f1acb1b8fe8735cf61c95b8691d5ff73e952d12d83d` |
| Sanity check | every checker accepts the correct export and rejects the tampered one; `con-leche`, `con-ron` and `nanoda` reject `sorry` |
| `con-leche` | 67,564 declarations accepted (17 s) |
| `con-ron` | 67,564 declarations accepted (12 s) |
| `nanoda` | 69,814 declarations, no type errors, only the three permitted axioms (23 s) |
| `leanchecker` | accepted (89 s) |
| `leanchecker-paranoid` | accepted (105 s) |

A local run at the same commit, on a different machine, produced an export with the same
SHA-256, and the same results.

The declaration counts differ between `nanoda` (69,814) and `con-leche`/`con-ron` (67,564).
The checkers count declarations differently, and the difference has not been traced.

## What this does not check

- **Correspondence.** Whether the Lean statements express the article's claims. See
  `PAPER_REVIEW.md`.
- **The prose proofs.** The proofs written in the manuscript.
- **lean4lean.** It was not run, because no release of lean4lean reads Lean v4.34 exports;
  Sutherland's report records the same limitation.
- **Declarations outside the closure.** Anything the 37 statements do not depend on, such
  as the auxiliary routes, is covered only by the usual audit.

## Reproduce

```bash
lake exe cache get
bash scripts/kernel_check.sh   # writes logs/kernels.md
```

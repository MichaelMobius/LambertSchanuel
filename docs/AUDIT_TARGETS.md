# Statement audit: `Targets.lean` (and companions) against manuscript v5

Date: 2026-12-14. Branch `claude/audit`. This checks *statements* only: does each Lean
declaration say what the article says? Proof correctness is the kernel's job (all audits PASS,
standard axioms only). Verdicts:

- **exact**: same mathematical content, up to harmless encoding;
- **stronger**: the Lean statement implies the article's;
- **weaker**: the article's statement is not fully covered (gap stated);
- **absent**: not formalized.

## Update: arXiv source `main.tex` (14 Dec 2026)

The arXiv source already fixes manuscript issues 1 and 2 below.

- Theorem G (1.5) is now stated for a reduced tower with union 𝕃, so it is **exact**.
- F(i) now reads "for every positive integer D", which is **exact**.

The re-audit against `main.tex` found these points, all fixed in the proposed `main_v6.tex`:

- **A(a) proof.** A broken escape (`\ne0` turned into a newline) makes the PDF print "e^{t_j} e0".
- **D, coprime case.** The proof says Hermite–Lindemann "shows that v is transcendental". It does not. The correct argument: the common zeros have coordinates in k, and Hermite–Lindemann excludes algebraic v ≠ 0 with e^v algebraic.
- **Example 3.2** needs z ≠ 0. For a = 1, z = 0 is a solution with t_1 ∈ 𝕃.
- **Proofs of W_k(π) and H(i).** They start a tower but must also extend it by Lemma 2.1 to match the new statement of G.
- **Formalization claims.** §9 and the AI declaration still say that no formalization is claimed.

Numbering in `main.tex`: B 1.1, F 1.2, C 1.3, A 1.4, G 1.5, H 1.6, D 1.7, E 1.8. Corollaries: 4.1 (e, π), 4.2 (Lambert), 4.4 (one equation), 4.5 (Marker).

## Foundations

| Article | Lean | Verdict | Notes |
|---|---|---|---|
| (SC) | `SchanuelConjecture` | exact | trdeg over ℚ equals trdeg over k = ℚ̄. |
| 𝕃 | `L := sInf {K \| IsExpLogClosed K}` | exact | Algebraically closed in ℂ, closed under exp, and `exp y ∈ K → y ∈ K` (every branch of log). |
| §1.2 data | `EqFamily` | exact | `P,Q ∈ ℂ[X]` with algebraic coefficients = `k[X]`; nonconstant; `a ≠ 0`. `a ∈ 𝕃` is a hypothesis of each theorem, as in the article. |
| `j ≈ k` | `EqFamily.approx` (`s_j − s_l ∈ k`) | exact | `EqFamily.approx_iff_paper` proves it equals `t_j − (δ_j/δ_l) t_l ∈ k`. |
| "the classes" | `Representatives r` | exact | Bijective enumeration of classes; existence is `exists_representatives`. |

## §1.3 main results

| Article | Lean | Verdict | Notes |
|---|---|---|---|
| B | `StrongFieldGoal`, `strongFieldGoal_of_schanuel` | exact | `relativeRank b` = ldim(b/𝕃); equality case hypothesis per coordinate, as in the article. |
| F(i) | `PairwiseGoal`, `EqFamily.pairwiseGoal` | exact | `D` ranges over positive integers. `D < 0` gives the inverse and `D = 0` gives 1, so nothing is lost. Lean also allows `j = l`. |
| F(ii) | `RankGoal`, `Equivalence E.approx` | stronger | Adds: every `z_j` is algebraic over `𝕃(z_rep)`. |
| F(iii) | `AllLinearGoal` | exact | Holds for every choice of representatives. Includes "no ℚ-combination is transcendental Liouvillian". |
| C, ideal form | `AlgebraicRelationsGoal` | exact | `I_𝕃(z) = I_k(z)·𝕃[X]`, the article's "equivalently" form. |
| C, geometric form | — | **absent** | `Loc = closure of pr_x(∏ Z_c)` and §5 (genericity of γ_c in ∏ Z_c) are not formalized. |
| A(a), A(b) | `AlgebraicDataGoal` | exact | |
| A(c) | `trdeg_eq_card_s_of_schanuel`, `theoremA_F_and_C_apply` | exact | New in this branch. Before it, the count was via `Representatives r`, not `#{s_j}`, and "F and C apply" was left implicit. |
| G | `LambertDescentGoal` | **weaker** | Lean assumes the tower is reduced and exhausts 𝕃. The article says "an exp–log tower". See paper issue 1. |
| G, W_k(π) | `LambertPiGoal` | exact | All branches are encoded as all solutions of `w e^w = π`. |
| H(i) | `LambertLogNatGoal` | exact up to branch labels | Mathlib has no `W_k`. Lean says the only Liouvillian solution is `log m`. That `log m = W_0(log N)` (real and positive) is not formal. |
| H(ii) | `SelfPowerGoal` | exact | ℕ instead of ℤ is harmless since `x > 1`. Holds for every real `x > 1` with `x^x = N`. |
| H(iii) | `JointIndependenceGoal` | stronger | Distinctness between the three families is *concluded*, not assumed. |
| D, coprime case | `no_collision_of_schanuel` | **weaker** | See below. |
| D, common factor ⇒ infinitely many | — | **absent** | Needs Hadamard–Borel / Henson–Rubel. |
| D, degenerate collisions | — | **absent** | Elementary, but not stated. |
| E, `s(z)=s(z') ⇔ g(z)=g(z')` | `exists_poly_generator_PQ`, `propositionE_poly` | stronger | Unconditional. Allows any `a ∈ ℂ`; the article requires `a ∈ k^×`. |
| E, infinitely many pairs | — | **absent** | Needs Hadamard–Borel. |

**Theorem D in detail.** The article labels D unconditional (U).

- The Lean proof assumes `SchanuelConjecture`, but uses it only for Hermite–Lindemann. The pinned Mathlib has only the analytic part of Lindemann–Weierstrass.
- The hypothesis is `Res_Y(H₁,H₂) ≠ 0` in `k[V]`, not `gcd(H₁,H₂) = 1` in `k[V,Y]`. The article's hypothesis implies Lean's: a common factor of positive Y-degree makes the resultant vanish (Gauss), and the article shows every factor involves Y.
- The extra hypothesis `hdeg` holds automatically, since `deg_Y H_j ≥ 1`.
- `m_j` need not equal `Dδ_j`, which makes the Lean statement more general.

## §2 and §4

| Article | Lean | Verdict | Notes |
|---|---|---|---|
| Lemma 2.1 (U) | `towerExtensionGoal`, `towerExistenceGoal` | exact | Unconditional, extension form. |
| Prop. 2.2(1) | `TowerRankGoal`, first clause | weaker | `trdeg K_n = n` is stated. "Exactly one of `u_n, e^{u_n}` lies in `K_{n−1}`, the other transcendental" is not stated separately. It follows from the rank. |
| Prop. 2.2(2) | `TowerRankGoal`, clauses 2–3 | exact | |
| Prop. 2.3(a) | — | absent | Intermediate step. Its conclusion (b) is Theorem B. |
| Lemma 2.4 | `RelativeDescentGoal` | exact | |
| Cor. 2.5 (Lin for k-curves) | — | **absent** | Only the curves `P(X)e^{Q(X)} = a` are covered, by A(a). The general irreducible `f ∈ k[X,Y]` is not stated. |
| Lemma 3.1 (norms) | — | absent | The Lean proof of F takes another route (common monic factor, weights, sign lemma). |
| Cor. 4.1 | `corollary41_of_schanuel`, `corollary41_e_pi` | exact | The special case is stated with `k(e, iπ, z)`, which is the same field as `k(e, π, z)` because `i ∈ k`. |
| Cor. 4.2 | `LambertIndependenceGoal` | exact | |
| Remark 4.4′ | — | absent | Gelfond–Schneider is not in Mathlib. |
| Cor. 4.6 | `trdeg_eq_card_generator_values_of_schanuel`, `independence_coprime_of_schanuel` | exact | |
| Cor. 4.7 | `marker_independence_of_schanuel` | exact | |
| Remark 5.1 | — | absent | Example only. |

## Issues for the manuscript (v6)

1. **Theorem G** is stated for an arbitrary exp–log tower, but its proof uses Lemma 2.4, which presupposes a reduced tower with union 𝕃. Add one sentence: delete the steps with `u_i ∈ U_{i−1}`, which changes neither `K_n` nor `U_n` up to reindexing, then extend by Lemma 2.1. Alternatively, state G for reduced towers.
2. **F(i)**: say "for every nonzero integer `D` with `Dv ∈ ℤ`".
3. **Theorem D**: note that the coprime case is equivalent to `Res_Y(H₁,H₂) ≠ 0`, because every factor involves both variables. That is the checkable form, and it is the formalized one.
4. **Proof routes differ.** The Lean proofs of F (and so of C) do not use the norms of Lemma 3.1. They use a common monic factor, weighted top forms and a sign lemma. The article may keep its proof, but it should not claim that the formalization follows it.

## Remaining formal gaps, in order of cost

1. Corollary 2.5 in general (elementary: Lemma 2.4 with `n = 0` plus divisibility in `k[X,Y]`).
2. Degenerate collisions in D; Proposition 2.2(1) "exactly one" clause.
3. G for arbitrary finite towers (reduction lemma).
4. Geometric form of C (§5).
5. Hermite–Lindemann, to make D unconditional as in the article.
6. The infinitude parts of D and E (Hadamard–Borel / Henson–Rubel).

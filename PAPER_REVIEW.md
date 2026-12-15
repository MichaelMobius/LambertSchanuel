# Reviewing `LambertSchanuel/Paper.lean` against manuscript v6

`Paper.lean` restates each numbered result of v6 with its full statement written out, and
closes it with the existing proof. The kernel checks that each explicit statement is what was
proved (`audit/PaperAudit.lean`: 37 declarations, standard axioms only). Nothing checks that the
statements mean what the article says. That is the reviewer's job, and the reviewer should
not be one of the authors of the proofs (Claude, ChatGPT).

## Coverage

| v6 | `Paper.lean` |
|---|---|
| Thm 1.1 | `theorem_1_1` |
| Thm 1.2 (i)–(iii) | `theorem_1_2` |
| Thm 1.3 | `theorem_1_3_ideal`, `theorem_1_3_geometric` |
| Thm 1.4 | `theorem_1_4` |
| Thm 1.5 | `theorem_1_5`, `theorem_1_5_pi` |
| Thm 1.6 (i), (ii), (iii) | `theorem_1_6_i`, `theorem_1_6_ii`, `theorem_1_6_iii` |
| Thm 1.7 | `theorem_1_7_dichotomy`, `theorem_1_7_distinct`, `theorem_1_7_degenerate` |
| Prop 1.8 | `proposition_1_8`, `proposition_1_8_maximal` |
| Lemma 2.1 | `lemma_2_1` |
| Prop 2.2 | `proposition_2_2`, `proposition_2_2_step` |
| Prop 2.3 | `proposition_2_3_a` ((b) is Thm 1.1) |
| Lemma 2.4 | `lemma_2_4` |
| Cor 2.5 | `corollary_2_5` |
| Lemma 3.1 | `lemma_3_1` |
| Example 3.2 | `example_3_2_shifts` |
| Cor 4.1 | `corollary_4_1`, `corollary_4_1_e_pi` |
| Cor 4.2 | `corollary_4_2` |
| Remark 4.3 | `remark_4_3`; also `section_4_exp_pi` (`e^π` transcendental, `log N ≠ π`) |
| Cor 4.4 | `corollary_4_4` |
| Cor 4.5 | `corollary_4_5` |
| §1 binomial criterion | `binomial_criterion_section_1` |
| §5, explicit `v_c = t_c/m_c`, `w_c = e^{v_c}/b`, `b^{m_c} = a_c` | `EqFamily.section5_generic_normalized` |
| §6, normalized exponents vs. common parameter | `normalized_collision_iff`, `normalized_collision_value` |
| Remark 5.1 (effectivity), Table 1 | not formalized |

## Encoding choices to check

Each is also stated in the docstring of the declaration concerned.

1. **Data.** `k[X]` is `ℂ[X]` with algebraic coefficients (`EqFamily`); in D, E and 4.4 it is
   `Polynomial k` mapped to `ℂ`. "`x ∈ k`" is often `IsAlgebraic ℚ x`.
2. **`≈`** is defined as `s_j − s_l ∈ k`; `approx_iff` proves it equals the article's
   `t_j − (δ_j/δ_l) t_l ∈ k`.
3. **Thm 1.2(ii)** is stronger than stated: every `z_j` is algebraic over `𝕃(z_rep)`.
4. **Thm 1.3, geometric form.** "The unique component `Z_c` of `V(Γ_c)` through `γ_c`" is
   encoded as: the vanishing ideal of `γ_c` is the only prime between `Γ_c` and itself.
   `Loc_k(z)` is encoded by its ideal, the contraction of the product ideal to the
   `x`-coordinates. `m_j = D δ_j` with `D = ∏ deg Q_l`.
5. **Thm 1.4(c).** "Theorems 1.2 and 1.3 apply" is stated as: their hypotheses hold.
6. **Thms 1.5, 1.6.** Lambert values `W_k(a)` are all complex solutions of `we^w = a`. In
   1.6(i), "`k = 0`" is `IsPrincipalLambert`: real, `≥ −1`, which is the definition of
   `W_0` on the reals.
7. **Thm 1.6(iii).** The three families need not be assumed disjoint; that is concluded.
8. **Thm 1.7.** A coincidence `s₁ = s₂` is encoded by a common `v` with `Q_j(z_j) = m_j v`;
   the article's case is `m_j = D δ_j`, and `normalized_collision_iff` proves that for these
   `m_j` the two definitions of a nondegenerate collision agree, with `s = D v`. The Lean statement holds for all `m₁ > 0, m₂`, and
   does not need `a₂ ≠ 0`. "Pairwise distinct common normalized exponents" is the
   infiniteness of the set of `v`.
9. **Prop 1.8.** The criterion allows any `a ∈ ℂ` (the article has `a ∈ k^×`).
10. **Towers.** Indices start at `0`. `K_n` is the relative algebraic closure of
    `ℚ(u_{<n}, e^{u_{<n}})`, the same field as for `k(…)`. Lemma 2.1 is the extension form.
11. **Lemma 3.1** is proved one linear form at a time, over any field `K` of characteristic
    `0` (not necessarily algebraically closed), with `F` realized as `K'(𝒯) = K(T)`; the
    constant `κ` is explicit.
12. **Cor 4.1** is written over `ℚ` instead of `k`; transcendence degrees agree because `k/ℚ`
    is algebraic.

## How to check

```
lake build +LambertSchanuel.Paper
lake env lean audit/PaperAudit.lean > paper.log
python3 scripts/check_axioms.py audit/PaperAudit.lean paper.log
```

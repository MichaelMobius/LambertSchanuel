# Alternative proof of Theorem 1.1 using the upstream discrepancy theorem

Status: mathematical proof design, not a Lean-checked proof. This route uses a second
external theorem in addition to the upstream Schanuel inequality; it does not replace
Schanuel by an undocumented axiom in the Mathlib-only conditional development.

## External input

At commit `0a7d702ba75db81ba09de7600adeefcd637588c1`, the module
`OAI.NumberTheory.Transcendence.Schanuel.Discrepancy` provides
`OAI.NumberTheory.Transcendence.Schanuel.exists_derivation_discrepancy_eq`.
For every additive map f: C → C, it gives a Q-derivation d: C → C such that

    d(z) - d(exp z)/exp z = f(z)       for every z ∈ C.

The module `integration/DiscrepancyBridge.lean` states this exact theorem with a direct proof
term calling the external theorem. The bridge has not been compiled locally.

## Relative rank bound (Theorem B)

Let L be the smallest relatively algebraically closed, exp-log closed subfield of C.
Let b be a finite tuple, choose t_1,...,t_r from b giving a Q-basis of its span modulo L,
and set F = L(b, exp b).

**1. Construct dual discrepancies.** For each i, choose a Q-linear map
f_i:C→C which vanishes on L and satisfies f_i(t_j)=1 if i=j and 0 otherwise.
Such a map exists by extending the coordinate functional from the finite-dimensional
subspace spanned by the images of the t_j in C/L to the whole quotient (basis extension).
Apply the discrepancy realization theorem to obtain d_i.

**2. Prove that d_i vanishes on L.** More generally, suppose f vanishes on L and d
realizes f. Define K={x∈L : d(x)=0}. This is a subfield containing Q, by the derivation
rules for sums, products and inverses.

* If x∈C is algebraic over K, then x∈L because L is relatively algebraically closed.
  Differentiate its minimal polynomial over K, whose coefficients have derivative zero.
  In characteristic zero the polynomial is separable, so p'(x)d(x)=0 and d(x)=0.
* If x∈K, exp(x)∈L and f(x)=0, so d(exp x)=exp(x)(d(x)-f(x))=0.
* If exp(y)∈K, then y∈L by log closure, hence f(y)=0 and d(y)=0.

Thus K is relatively algebraically closed, exp closed and log closed. Minimality of L
implies K=L. This supplies d_i|_L=0 without constructing an exhaustive tower.

**3. Use derivation rank.** The restrictions of the d_i to F are L-derivations into C.
They are C-linearly independent: evaluating the discrepancy at t_j is a C-linear functional
on these restricted derivations, and its values on d_i are the Kronecker deltas.
Let T be any transcendence basis of F/L. An L-derivation F→C is determined by its values
on T, since the difference of two with those same values vanishes on L(T), and then on its
algebraic separable extension F. Consequently r ≤ |T| = trdeg_L F.

**4. Equality case.** If every exp(b_i) is algebraic over L(b_i), then F is algebraic over
L(b). Each b_i is an L-linear affine combination of the t_j with rational coefficients,
so L(b)=L(t_1,...,t_r), giving trdeg_L F ≤ r.

This proves Theorem B using the discrepancy theorem, once the elementary derivation and
basis-extension lemmas are supplied. It does NOT prove the relative descent theorem (G),
which still needs control of finite exp-log stages. It also does NOT dispense with the
norm/resultant and unique-factorization work in F or the algebraic geometry in C.

## Suggested Lean decomposition

1. `dual_discrepancies`: use quotient C/Lsub and extension of linear maps from a finite span.
2. `derivation_constants_field`: construct the subfield of L on which d is zero.
3. `derivation_zero_of_algebraic`: minimal-polynomial/derivative argument in characteristic zero.
4. `derivation_zero_on_L`: close that subfield under exp/log and use `L_le_of_closed`.
5. `derivation_restriction_rank`: evaluation on a transcendence basis is injective;
   apply the finite-dimensional rank inequality to r derivations.
6. `strong_field_via_discrepancies`: combine the lower and upper bounds in `StrongFieldGoal`.

For the conditional route, the original proof in §§2–3 of the article still has to be
formalized from the stated Schanuel inequality alone. Do not silently use the stronger
discrepancy theorem in that route.

Sources:
- https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/Discrepancy.lean
- https://math.mit.edu/~drew/schanuel/ (SchanuelDiscrepancies)

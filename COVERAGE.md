# Correspondence with arxiv_main.tex (included under legacy/article.tex)

Status of this distribution: source migration and proof candidates; no new Lean
compilation was possible in the authoring environment. A `def ... : Prop` is only
a specification and never establishes the corresponding proposition.

| Paper | Formal artifact | Current status |
|---|---|---|
| SC | Schanuel.lean | exact upstream type; bridge proof term in integration/SchanuelBridge.lean, uncompiled |
| Lemma 2.1 | Towers.lean: TowerExistenceGoal, TowerExtensionGoal | specifications; proof pending |
| Prop. 2.2 | Towers.lean: TowerRankGoal | rank/span specifications, exact step-wise growth proof pending |
| Thm 1.1 (B) | Targets.lean: StrongFieldGoal | full inequality and equality specifications; proof pending; alternative mathematical derivation route in DERIVATION_ROUTE.md |
| Lemma 2.4 | Towers.lean: RelativeDescentGoal | specification; proof pending |
| Thm 1.2 F(i) | Targets.lean: EqFamily.PairwiseGoal | includes roots, algebraic shift, rational slope, algebraic nonzero coefficient ratio; proof pending |
| F(ii) | EqFamily.lean, Targets.lean: EqFamily.RankGoal | equivalence proof candidates; exhaustive representatives; exact rank and algebraic independence specifications; norm/UFD proof pending |
| F(iii) | Targets.lean: EqFamily.AllLinearGoal; ProofSteps.lean | full specification; coefficient grouping and equivalence lemma candidates from independent representatives; algebraic-shift and final sum steps pending |
| Thm 1.3 (C) | Targets.lean: AlgebraicRelationsGoal; ProofSteps.lean | ideal equality specification; easy inclusion candidate; reverse inclusion and explicit geometric description pending |
| Thm 1.4 (A) | Targets.lean: AlgebraicDataGoal | no-membership, exact collision and rank specifications; proof pending; full C follows only once C proved |
| Thm 1.5 (G) | Towers.lean: LambertDescentGoal; Targets.lean: LambertPiGoal | specifications; proofs pending |
| Thm 1.6 (H) | Targets.lean: LambertLogNatGoal, SelfPowerGoal, JointIndependenceGoal | specifications; original arithmetic proofs retained; analytic and independence bridges pending |
| Thm 1.7 (D) | legacy/article.tex §6 | not yet encoded |
| Prop. 1.8 (E) | legacy/article.tex §4 | not yet encoded |
| Cor. 4.2 (Lambert) | Targets.lean: LambertIndependenceGoal; LambertFromClassification.lean | candidate proof from explicit complete classification hypothesis; not a proof of classification |

## Proof obligations still open

- Establish reduced tower existence and extension, rank at each stage, exhaustiveness of rational spans, and the relative rank bound (or implement the discrepancy route for the integrated version).
- Formalize the norm identity, field-degree and resultant calculations, factor valuations, and classification of shifts for Theorem F. In F(i), D is a positive integer and the integer exponent m is constrained by m=Dv; no complex branch of a rational power is used.
- Prove existence of an exhaustive representative system for each finite family and the algebraic independence of its exponents. The system contains coverage, distinctness and a section.
- Prove all of F(iii), then both inclusions of the relation ideal in C and the explicit curve/component description. The initial candidate proof covers the elementary ideal inclusion only.
- Derive A, G, H and mixed Lambert/self-power independence from the established results. Complete D/E and the corollaries, and compare the entire final statement set with the paper.
- Compile without placeholders or extra axioms; audit every final theorem, not just the bridge or the helper lemmas. Successful helper audits are not certification of the article.

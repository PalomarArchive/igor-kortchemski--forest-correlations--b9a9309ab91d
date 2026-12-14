# Formalization report

The comparison scope is Theorems 1.1, 1.2, 1.3, 1.5, and 3.1 of the Hexagon
preprint [hexagon:2612.02026v1](https://hexagonmath.org/2612.02026v1), whose byline is Astra, Claude and
Carbon, directed by Igor Kortchemski. Its published source is the reviewed v1
draft, up to one line break. The [statement index](README.md#main-results) links each
result to its Lean proof.

Astra and Gemini Carbon independently reviewed and provisionally approved
the statements against internal draft V4 before the main proof campaign.
The Hexagon v1 source has the same text and numbering
for all 44 numbered statements and labelled displays. Gemini Carbon then
reviewed all five elaborated Lean statements directly against Hexagon v1
at commit `f3e595a460e7ec125fb90a04b7877bf189abc26e` and found no
substantive mismatches. On 14 December 2026, after proof completion and
Carbon’s v1 recheck, Igor Kortchemski ratified all five statements
(Theorems 1.1, 1.2, 1.3, 1.5, and 3.1).

The Lean statement of Theorem 1.2 includes the exact bracket
$1.0187805362 < 1+ε < 1.0187805363$ from the manuscript's proof. The Lean
statement of Theorem 1.5 explicitly asserts that both conditioning events
have positive mass.

## Statements in prose

Here τ(x,y) is the probability that x and y are connected. For a terminal set
T, W_π is the mass (sum of edge-weight products) of the forests whose
connectivity partition on T is exactly π. The named blocks are blocks and
every remaining terminal is a singleton (Lean `W`). A positive component
outside S is a connected component, possibly a single vertex, of the graph on
the vertices outside S with only its positive-weight edges (Lean `Witness`).

- **Theorem 1.1.** For all vertices a, b, c, τ(a,b)·τ(a,c) ≤ P(a↔b and a↔c),
  and τ(b,a)·τ(a,c) ≤ τ(b,c). For distinct a, b, c, the first inequality is
  strict iff b and c lie in one positive component outside {a} that is joined
  to a by a positive edge.
- **Theorem 1.3.** For distinct a, b, c and T = {a, b, c}, the all-singletons
  mass times the triple-block mass bounds from above the sum of the three
  pairwise products of single-pair masses:
  W_{a|b|c}·W_{abc} ≥ W_{ab|c}W_{ac|b} + W_{ab|c}W_{bc|a} + W_{ac|b}W_{bc|a}.
  The inequality is strict iff some positive component outside {a, b, c} is
  joined to each of a, b, c by a positive edge.
- **Theorem 1.5.** Let a, b, c, d be distinct. Both conditioning events below
  have positive mass.
  1. Given that d is connected to none of a, b, c, the events a↔b and a↔c have
     nonnegative covariance. It is strict iff b and c lie in one positive
     component outside {a, d} that is joined to a by a positive edge.
  2. Given that no cross-pair connection occurs (neither a nor b is connected
     to c or d), the events a↔b and c↔d have nonpositive covariance. It is
     strict iff some positive component outside {a, b, c, d} is joined to each
     of a, b, c, d by a positive edge.
- **Theorem 3.1.** Let T be any finite terminal set; in each mass, the
  terminals of T outside the named blocks are singletons.
  1. Triple inequality, for distinct a, b, c in T: the all-singletons mass
     times the triple-block mass bounds from above the sum of the three
     pairwise products of single-pair masses,
     W_∅·W_{abc} ≥ W_{ab}W_{ac} + W_{ab}W_{bc} + W_{ac}W_{bc}.
  2. Two-pair inequality, for distinct a, b, c, d in T: the product of the two
     single-pair masses bounds from above the all-singletons mass times the
     simultaneous two-pair mass, W_{ab}·W_{cd} ≥ W_∅·W_{ab,cd}.

  Each inequality is strict iff some positive component outside T is joined by
  a positive edge to every named terminal (a, b, c for the triple; a, b, c, d
  for the two-pair).

## Source correspondence

The model represents edges by labels with two unequal endpoints and defines
undirected connectivity even when parallel labels have different orientations.
Connectivity partitions are specified by their nonsingleton blocks, with every
remaining terminal required to be a singleton. Witnesses use positive-weight
interior components and one positive edge from each specified terminal into
the same component. In the probability statements, the empty forest guarantees
a positive partition function. It also guarantees positivity of both
conditioning masses in Theorem 1.5.

- **Theorems 1.1, 1.3, and 1.5.** The proof specializes Theorem 3.1 and expands
  the event masses into disjoint terminal sectors. It checks the degenerate
  vertex cases of Theorem 1.1 and both strictness equivalences of Theorem 1.5.
  [Association](ForestCorrelations/Terminal/PositiveMass.lean),
  [three-terminal excess](ForestCorrelations/Terminal/Consequences.lean),
  [conditional covariance](ForestCorrelations/Terminal/ConditionalConsequences.lean).
- **Theorem 1.2.** The proof splits into zero-weight, parallel, incident, and
  disjoint cases. The disjoint case uses Theorem 1.3, the determinant Rayleigh
  inequality, and the scalar optimization from Section 4. The constant is
  $1+ε$, where $ε>0$ satisfies $7ε^3+13ε^2+53ε=1$. Lean checks uniqueness
  and the rational decimal bounds appearing in the interface.
  [Edge bound](ForestCorrelations/Main/EdgeBoundProof.lean),
  [scalar optimization](ForestCorrelations/Edge/Scalar.lean).
- **Theorem 3.1.** The proof follows the paper's spoke-restoration induction
  for the two weak signs. A positive component gives a strictly signed
  correction when a positively weighted spoke is restored. The converse
  follows by gluing exact terminal sectors and summing the normalized excess
  over the interior components.
  [Induction](ForestCorrelations/Terminal/Induction.lean),
  [correction signs](ForestCorrelations/Terminal/SpokeNormalize.lean),
  [component additivity](ForestCorrelations/Terminal/GlueAdditivity.lean).

The supporting development includes the determinant-operator formula,
half-plane stability, Rayleigh inequality, positive-component kernel
criterion, exact contraction and gluing formulas, and the edge-pair
determinant calculation. The five numbered theorems delimit the comparison
scope.

## Verification

The Challenge and Solution are distinct build targets.
[Comparator configuration](comparator.json) selects exactly the five main
theorems. All five have explicit Challenge anchors. The implementation and
Solution contain zero proof holes. The Challenge contains the five deliberate
proof holes. The frozen statement types and their defining dependencies match
their reviewed versions. The axiom audit reports only `propext`,
`Quot.sound`, and `Classical.choice` for each public theorem.

A clean checkout of proof commit `ade259b9b8c08382026734e9bd457b3db9315145`
rebuilt the library and Solution with warnings treated as errors. Its Challenge
build reported exactly the five deliberate holes. The checkout reused the
cache of the exact pinned public dependencies. Its Challenge and Solution
exports were byte-identical to the exports accepted by `lake comparator
--paranoid` with Bubblewrap. Lean's default and paranoid kernels, Lean4Lean,
NanoDa, con-leche, and con-ron all accepted the Solution. GitHub CI and the
submitter’s full Palomar mechanical preflight both passed in December 2026
on commit `51af509b03b76c66c669dd1b39312a3dc8f1e03d`. The preflight had
zero errors or warnings. Lean’s kernel, con-ron, and NanoDa accepted all
five configured proofs. The changes from that commit to this report
are documentation and submission metadata. Palomar’s registry verification
is a separate run. [GitHub CI](https://github.com/igor-kortchemski/forest-correlations/actions/runs/49274048822) ·
[Mechanical preflight](https://github.com/igor-kortchemski/forest-correlations/actions/runs/49277039093).

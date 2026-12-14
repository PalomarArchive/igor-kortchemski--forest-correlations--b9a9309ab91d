# Connectivity inequalities and approximate negative correlation in random spanning forests

Lean 4 development for the manuscript by ChatGPT, directed by Igor Kortchemski. The model uses a finite loopless multigraph with distinct labels for parallel edges. A forest has probability proportional to the product of its nonnegative label weights.

## Main results

[Challenge.lean](Challenge.lean) gives the comparison interface. It states the following targets with deliberate proof holes. See the [formalization report](FORMALIZATION_REPORT.md) for proof status and the source-to-Lean correspondence.

| Source | Target | Statement |
| --- | --- | --- |
| Theorem 1.1 | `ForestCorrelations.association` | Connections sharing a vertex are positively associated, with a positive-component criterion for strictness when the three vertices are distinct, and the two-point inequality. |
| Theorem 1.2 | `ForestCorrelations.edgeBound` | For two distinct edge labels the joint inclusion probability is at most the product of the marginals times the constant fixed by the unique positive cubic root. |
| Theorem 1.3 | `ForestCorrelations.excess` | The three-terminal excess is nonnegative, with strictness equivalent to positive adjacency of all three terminals to a common component outside them. |
| Theorem 1.5 | `ForestCorrelations.conditional` | The two specified four-vertex conditioning events have positive mass, and give opposite covariance signs with explicit strictness criteria. |
| Theorem 3.1 | `ForestCorrelations.terminalBounds` | The triple and two-pair partition inequalities hold for any finite terminal set, with strictness controlled by components outside the full set. |

## Build

Use the Lean toolchain in `lean-toolchain` and the Mathlib revision in `lake-manifest.json`. From this directory run:

```sh
lake exe cache get
lake build
lake build Challenge
```

[Model.lean](ForestCorrelations/Model.lean) defines the weighted forest law, positive components, and exact terminal partitions. The implementation and the separate statement interface share no import of the Challenge.

## Provenance

The manuscript byline identifies ChatGPT as author and Igor Kortchemski as director. Kimi K3.1 Pro and Codex contribute Lean development. The manuscript is referenced by its numbering and is not included in the repository.

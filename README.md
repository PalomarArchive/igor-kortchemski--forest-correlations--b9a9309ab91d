# Connectivity inequalities and approximate negative correlation in random spanning forests

Lean 4 and Mathlib formalization of the five main results of the Hexagon
preprint [hexagon:2612.02026v1](https://hexagonmath.org/2612.02026v1). The paper's byline is Astra,
Claude and Carbon, directed by Igor Kortchemski. In a finite loopless multigraph with
distinct labels for parallel edges, a spanning forest has probability
proportional to the product of its nonnegative edge weights.

**The five main theorems are proved using only `propext`, `Quot.sound`, and
`Classical.choice`.** See the [formalization report](FORMALIZATION_REPORT.md) for
the source correspondence and local verification.

## Main results

| Source | Lean proof | Statement |
| --- | --- | --- |
| Theorem 1.1 | [`association`](ForestCorrelations/Statements.lean#L19) | For all vertices a, b, c, τ(a,b)·τ(a,c) ≤ P(a↔b and a↔c), and τ(b,a)·τ(a,c) ≤ τ(b,c). For distinct a, b, c, the first inequality is strict iff b and c lie in one positive component outside {a} that is joined to a by a positive edge. |
| Theorem 1.2 | [`edgeBound`](ForestCorrelations/Statements.lean#L23) | For distinct edge labels, the joint inclusion probability is at most the product of their marginals times a constant fixed by a unique positive cubic root. Exact rational bounds certify its decimal value. |
| Theorem 1.3 | [`excess`](ForestCorrelations/Statements.lean#L27) | For distinct a, b, c: W_{a\|b\|c}·W_{abc} ≥ W_{ab\|c}W_{ac\|b} + W_{ab\|c}W_{bc\|a} + W_{ac\|b}W_{bc\|a}, on the terminal set {a, b, c}. Strict iff some positive component outside {a, b, c} is joined to each of a, b, c by a positive edge. |
| Theorem 1.5 | [`conditional`](ForestCorrelations/Statements.lean#L31) | For distinct a, b, c, d, both conditioning events have positive mass. (i) Given that d is connected to none of a, b, c, the events a↔b and a↔c have nonnegative covariance, strict iff b and c lie in one positive component outside {a, d} that is joined to a by a positive edge. (ii) Given that neither a nor b is connected to c or d, the events a↔b and c↔d have nonpositive covariance, strict iff some positive component outside {a, b, c, d} is joined to each of a, b, c, d by a positive edge. |
| Theorem 3.1 | [`terminalBounds`](ForestCorrelations/Statements.lean#L35) | For any finite terminal set T. Triple, for distinct a, b, c in T: W_∅·W_{abc} ≥ W_{ab}W_{ac} + W_{ab}W_{bc} + W_{ac}W_{bc}. Two-pair, for distinct a, b, c, d in T: W_{ab}·W_{cd} ≥ W_∅·W_{ab,cd}. In each mass, the terminals outside the named blocks are singletons. Each inequality is strict iff some positive component outside T is joined by a positive edge to every named terminal (a, b, c for the triple; a, b, c, d for the two-pair). |

Notation in the table: τ(x,y) is the probability that x and y are connected.
W_π is the mass (sum of edge-weight products) of the forests whose connectivity
partition on the terminal set is exactly π: the named blocks are blocks, and
every other terminal is a singleton (Lean `W`, with `N` and `P` the triple and
two-pair differences). A positive component outside S is a connected component,
possibly a single vertex, of the graph on the vertices outside S with only its
positive-weight edges (Lean `Witness`).

[Model.lean](ForestCorrelations/Model.lean) defines the weighted forest law,
terminal partitions, and positive-component witnesses.
[Challenge.lean](Challenge.lean) restates the five theorems with deliberate
proof holes for [Comparator](comparator.json).
[Solution.lean](Solution.lean) exposes the checked proofs through
[Statements.lean](ForestCorrelations/Statements.lean). The
[terminal partition proof](ForestCorrelations/Main/TerminalBoundsProof.lean)
and the [edge-inclusion proof](ForestCorrelations/Main/EdgeBoundProof.lean)
are the two main implementation entry points.

## Verify

After installing [Lean and Elan](https://leanprover-community.github.io/install/project.html),
run the build commands from the repository root.

```sh
lake exe cache get
lake build --wfail ForestCorrelations Solution
lake build Challenge
```

The repository pins Lean `v4.35.0` and Mathlib at
`56a005855ea17e0b0958f73ec801ae140b0a1679`. On Linux with working Bubblewrap,
run `lake comparator` with the toolchain's `bin` directory on `PATH` to check
the theorem types, axiom closure, and proofs. The checked exports passed
Comparator with all bundled kernels. The
[GitHub workflow](.github/workflows/lean.yml) defines the build and comparison
checks. In December 2026, [GitHub CI](https://github.com/igor-kortchemski/forest-correlations/actions/runs/49274048822)
and the [full Palomar mechanical preflight](https://github.com/igor-kortchemski/forest-correlations/actions/runs/49277039093)
passed on commit `51af509b03b76c66c669dd1b39312a3dc8f1e03d`. The
[formalization report](FORMALIZATION_REPORT.md#verification) records the
checked commits and results.

## Provenance and citation

Cite the Hexagon preprint [hexagon:2612.02026v1](https://hexagonmath.org/2612.02026v1) for the
mathematics and the commit used for the Lean development.
[Citation metadata](CITATION.cff) records the paper's byline.
The Lean proofs were developed with Kimi K3.1 Pro and Codex. GPT Astra and
Gemini Carbon independently reviewed the Lean statements against the
manuscript. The Lean repository is licensed under [Apache-2.0](LICENSE).

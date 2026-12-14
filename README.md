# Connectivity inequalities and approximate negative correlation in random spanning forests

Lean 4 and Mathlib formalization of the five main results in manuscript v1,
prepared for Hexagon. The manuscript credits Astra, Claude, and Carbon,
directed by Igor Kortchemski. In a finite loopless multigraph with
distinct labels for parallel edges, a spanning forest has probability
proportional to the product of its nonnegative edge weights.

**The five main theorems are proved using only `propext`, `Quot.sound`, and
`Classical.choice`.** See the [formalization report](FORMALIZATION_REPORT.md) for
the source correspondence and local verification.

## Main results

| Source | Lean proof | Statement |
| --- | --- | --- |
| Theorem 1.1 | [`association`](ForestCorrelations/Statements.lean#L19) | Connections sharing a vertex are positively associated, with a positive-component criterion for strictness when the three vertices are distinct, and the two-point inequality. |
| Theorem 1.2 | [`edgeBound`](ForestCorrelations/Statements.lean#L23) | For distinct edge labels, the joint inclusion probability is at most the product of their marginals times a constant fixed by a unique positive cubic root. Exact rational bounds certify its decimal value. |
| Theorem 1.3 | [`excess`](ForestCorrelations/Statements.lean#L27) | The three-terminal excess is nonnegative, with strictness equivalent to positive adjacency of all three terminals to a common component outside them. |
| Theorem 1.5 | [`conditional`](ForestCorrelations/Statements.lean#L31) | For four distinct vertices, the two specified conditioning events have positive mass and give opposite covariance signs with explicit strictness criteria. |
| Theorem 3.1 | [`terminalBounds`](ForestCorrelations/Statements.lean#L35) | The triple and two-pair partition inequalities hold for any finite terminal set, with strictness controlled by components outside the full set. |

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

Cite manuscript v1 for the mathematics and the commit used for the Lean
development. [Citation metadata](CITATION.cff) records the draft byline.
The Lean proofs were developed with Kimi K3.1 Pro and Codex. GPT Astra and
Gemini Carbon independently reviewed the Lean statements against the
manuscript. The Lean repository is licensed under [Apache-2.0](LICENSE).

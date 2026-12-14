# Formalization report

The comparison interface identifies the five main theorem statements. Exact graph, weight, event and strictness hypotheses are recorded in [Challenge.lean](Challenge.lean). A Lean definition of a target is a specification. The corresponding Solution declaration is counted only when Lean checks a proof with the permitted axiom closure.

## Development

- The finite labelled forest model and both independent determinant and interpolation identities compile exactly at the project's Lean and Mathlib pins.
- Labelled insertion yields the forest criterion and the three-way description of connectivity. Every finite label set has a spanning forest with identical connectivity.
- The mass lemmas give nonnegativity, a lower bound from the empty forest, monotonicity and a positive-weight witness criterion.
- The three-terminal covariance and two-pair comparison follow algebraically from the corresponding sector excesses. The reductions are conditional on those excess estimates.
- Theorem 1.3 is a formal consequence of the triple clause of Theorem 3.1.

## Verification

The Challenge anchors for all five selected names pass. A local comparison of the five target specifications found matching types and reachable constants in the draft Challenge and the main model. A submission requires proofs and a separate comparison against the completed Solution.

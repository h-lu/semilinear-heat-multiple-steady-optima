# Lean formalization

The frozen 75-page preprint is the mathematical source. This project proves the four numbered principal theorems, including Theorem 1.3 on fixed-target selection and forced switching. The independently reviewed challenge statements are preserved verbatim. The candidate uses Lean 4.36.0 and the exact pinned Mathlib revision in the manifest; no external mathematical theorem is added as an axiom.

| Paper result | Lean declaration | Scope |
| --- | --- | --- |
| Theorem 1.1 | `HeatSelection.theorem_1_1` | Global selection and the long-horizon costs and correction |
| Theorem 1.2 | `HeatSelection.theorem_1_2` | Three equivalences for one-well, exponential-distance, and interior-distance properties |
| Theorem 1.3 | `HeatSelection.theorem_1_3` | Fixed-target family, two steady optima, exact switching regimes, residence fractions and limiting corrections |
| Theorem 1.4 | `HeatSelection.theorem_1_4` | Cubic reaction: strict periodic gain despite two strict steady optima |

The exact statements and proofs are in [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean), with modular proofs under `HeatProof/`. The challenge intentionally retains the four reviewed placeholders; the solution supplies complete proofs. Only the standard axioms `propext`, `Classical.choice` and `Quot.sound` occur in the solution's dependencies. All four statements passed local Lean type checking and a separate Lean4Lean replay. The hosted workflow provides the official verification verdict; no registry acceptance is claimed here. Auxiliary results are formalized as needed for these four results, not every statement or example of the paper.

```sh
lake build
sha256sum -c SHA256SUMS
```

The original Lean code is Apache-2.0; the paper is CC-BY-4.0. Dependencies retain their licenses.

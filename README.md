[![Lean CI](https://github.com/h-lu/semilinear-heat-multiple-steady-optima/actions/workflows/lean.yml/badge.svg)](https://github.com/h-lu/semilinear-heat-multiple-steady-optima/actions/workflows/lean.yml)

# Global selection and switching times for semilinear heat control with several steady optima

**Haibo Lu · Shanghai Institute of Technology**

[Read the preprint (75 pages)](Turnpike.pdf) · [LaTeX source](main.tex) · [Source and reproduction archive](artifacts/Turnpike-source.zip) · [License](PAPER-LICENSE.md)

[Zenodo DOI](https://doi.org/10.5281/zenodo.25776519) · [Hexagon preprint](https://hexagonmath.org/2612.11920v1)

## Problem and contributions

Long-horizon optimal control often spends most of its duration near an optimal steady state (the turnpike phenomenon). But when several steady pairs have **exactly equal** running cost, which one is selected? Can an optimal trajectory spend macroscopic portions of its horizon at different optima even when it starts at one of them?

For the internally controlled Dirichlet heat equation with monotone absorption, exterior observation and free terminal state, this paper relates the minimum long-horizon cost to periodic operation and directed transition costs. Its main results are:

- a two-term cost expansion and a characterization of when each long-horizon minimizer is uniformly exponentially attracted to one steady optimum, for finitely many optima;
- under the stated simple real leading-mode and nonvanishing-interaction assumptions, formulas for switching times and the optimization precision needed to recover them;
- a calculation of small second-variation eigenvalues for nondegenerate limiting trajectories;
- explicit concentric-ball examples in dimensions one to three: starting at one global steady optimum, the eventually unique minimizer uses another steady optimum for a positive fraction of the horizon;
- a cubic example where periodic operation is cheaper despite strict frequency tests at both steady optima.

## Scope and motivation

The work starts from Pighin's question in his semilinear heat optimal-control paper (JEMS, §5.2). The basic problem distinguishes the optimal long-run mean, the costs of reaching and leaving steady optima, and the very small interactions that select the residence times. The switching-time and Hessian formulas have extra spectral and nondegeneracy assumptions; arbitrary oscillatory or multiple leading modes, vanishing interactions in general and algorithmic comparison of all transition prices are not settled.

This is a proof-based research preprint. Finite algebra checks illustrate explicit identities; the four principal theorem proofs have been formalized in Lean. External journal review is separate.

## Lean formalization

All four numbered theorems are represented by exact frozen statements and complete Lean proofs: **1.1** global selection, **1.2** uniform characterization by three tests, **1.3** fixed-target forced switching with the exact residence regimes and limiting shares, and **1.4** the cubic example of cheaper periodic control. See [formalization scope, declarations and reproduction](formalization/README.md). The four proofs passed local Lean and Lean4Lean checks; the live CI badge reports hosted verification status. Auxiliary results are formalized as required by these theorems, not every result in the paper.

## Reproduction

```sh
python3 -m pip install -r requirements.txt
sha256sum -c SHA256SUMS
bash build.sh
python3 -B checks/algebra.py
```

The supplied algebra program gives finite exact identities for the constructions in the article. The full mathematical arguments and bibliography are in the editable LaTeX source.

## Citation

Haibo Lu, *Global selection and switching times for semilinear heat control with several steady optima*, preprint, December 2026. Shanghai Institute of Technology. See the [license](PAPER-LICENSE.md) and the AI-use statement in the [manuscript](Turnpike.pdf).

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.Probability.StochasticDomination.Indicator
public import ProbLib.Probability.StochasticDomination.Integral
public import ProbLib.Probability.StochasticDomination.Moment
public import ProbLib.Probability.StochasticDomination.Net

/-!
# Stochastic domination

The relation `X ≺ Y`: for all `ε, D > 0`, the bound `X ≤ N ^ ε * Y` fails with probability at most
`N ^ (-D)` if `N` is large, uniformly in all parameters.

Start with `Basic`, which defines `ProbabilityTheory.StochDominated` and
`ProbabilityTheory.OverwhelminglyLikely` and has the rules of calculation.

* `Moment`: domination and bounds for high moments.
* `Net`: from finitely many parameters to a continuum.
* `Indicator`, `Integral`: domination on an event, and of integrals over a parameter.
-/

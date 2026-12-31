/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Concentration.Bernstein
public import ProbLib.Probability.Concentration.BoundedDifferences
public import ProbLib.Probability.Concentration.EfronStein
public import ProbLib.Probability.Concentration.Freezing
public import ProbLib.Probability.Concentration.HansonWright
public import ProbLib.Probability.Concentration.LargeDeviation
public import ProbLib.Probability.Concentration.LinearMoment
public import ProbLib.Probability.Concentration.MatrixBernstein
public import ProbLib.Probability.Concentration.MatrixNet
public import ProbLib.Probability.Concentration.PartialSums
public import ProbLib.Probability.Concentration.QuadraticMoment
public import ProbLib.Probability.Concentration.SubExponential
public import ProbLib.Probability.Concentration.SubGaussianNorm
public import ProbLib.Probability.Concentration.TruncatedQuadratic

/-!
# Concentration and moments

Bounds for functions of independent random variables. The files are independent of each other for
the most part, and none of them mentions a random matrix model.

* `Bernstein`, `BoundedDifferences`, `EfronStein`: sums and functions of independent variables.
* `LinearMoment`, `QuadraticMoment`, `LargeDeviation`: linear and quadratic forms, as moment bounds
  and as stochastic domination.
* `SubExponential`, `HansonWright`, `SubGaussianNorm`: tails under exponential moments.
* `MatrixBernstein`, `MatrixNet`: operator norms of sums of random matrices and of matrices with
  sub-Gaussian bilinear forms.
* `PartialSums`: a maximal inequality for partial sums.
-/

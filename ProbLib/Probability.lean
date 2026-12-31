/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.ComparisonBounds
public import ProbLib.Probability.Concentration
public import ProbLib.Probability.ConvergenceInMeasure
public import ProbLib.Probability.Diffusion
public import ProbLib.Probability.FluctuationAveraging
public import ProbLib.Probability.Gaussian
public import ProbLib.Probability.IndependentBlocks
public import ProbLib.Probability.IntervalGrid
public import ProbLib.Probability.Kernel
public import ProbLib.Probability.MatrixBorelSpace
public import ProbLib.Probability.MomentConvergence
public import ProbLib.Probability.MomentInequality
public import ProbLib.Probability.Quantile
public import ProbLib.Probability.QuantileExpansion
public import ProbLib.Probability.QuantileTransport
public import ProbLib.Probability.Semicircle
public import ProbLib.Probability.SmoothTestFunction
public import ProbLib.Probability.StochasticDomination
public import ProbLib.Probability.UniformIntegrability
public import ProbLib.Probability.VanishInProbability
public import ProbLib.Probability.WeaklyAsymptotic

/-!
# Probability

Probability theory without random matrices as a topic: modes of convergence with quantifiers that
suit a growing dimension, concentration, Gaussian vectors, kernels and diffusions.

* `ProbLib.Probability.StochasticDomination`: bounds up to small powers of `N` with high
  probability.
* `ProbLib.Probability.WeaklyAsymptotic`: random measures that become equal in the limit.
* `ProbLib.Probability.Concentration`: moments and tails for independent variables.
* `ProbLib.Probability.Gaussian`: Gaussian vectors and Gaussian Hermitian matrices.
* `ProbLib.Probability.Kernel`: kernels of matrices, reversibility, primitivity.
* `ProbLib.Probability.Diffusion`: differential equations with additive noise.

Single files: `Semicircle` for the semicircle distribution, `MomentConvergence` for the method of
moments, `FluctuationAveraging` for averages of weakly dependent variables, `ComparisonBounds` for
the step from smooth to Lipschitz test functions, `QuantileTransport` for the monotone map between
two laws on the real line, `UniformIntegrability` and `ConvergenceInMeasure` for general criteria,
`IntervalGrid` for bounds that hold at all points of an interval at once.
-/

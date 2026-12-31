/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Airy
public import ProbLib.Analysis.Average
public import ProbLib.Analysis.BoundedMeasurable
public import ProbLib.Analysis.CauchySchwarz
public import ProbLib.Analysis.CompactMoments
public import ProbLib.Analysis.ContinuityArgument
public import ProbLib.Analysis.Cubic
public import ProbLib.Analysis.DenseRange
public import ProbLib.Analysis.DifferenceQuotient
public import ProbLib.Analysis.FiberIntegral
public import ProbLib.Analysis.FiniteApproximation
public import ProbLib.Analysis.GridAverage
public import ProbLib.Analysis.HolomorphicIntegral
public import ProbLib.Analysis.HolomorphicRestriction
public import ProbLib.Analysis.HyperbolicGap
public import ProbLib.Analysis.ImplicitContinuation
public import ProbLib.Analysis.Jensen
public import ProbLib.Analysis.L2Norm
public import ProbLib.Analysis.LpNormBound
public import ProbLib.Analysis.Mollification
public import ProbLib.Analysis.PowerScales
public import ProbLib.Analysis.QuadraticDerivative
public import ProbLib.Analysis.ResolventFamily
public import ProbLib.Analysis.SmoothStep
public import ProbLib.Analysis.Stieltjes
public import ProbLib.Analysis.TaylorBound

/-!
# Analysis

Estimates from real and complex analysis that the rest of the library uses.

* `ProbLib.Analysis.Stieltjes`: Stieltjes transforms of measures on the real line.
* `ProbLib.Analysis.Cubic`: cubic equations with small coefficients and their shape functions.
* `ProbLib.Analysis.Airy`: the quadratic form whose levels give the Tracy–Widom laws.

The files of this folder are independent of each other for the most part. Import the one that you
need: `CauchySchwarz`, `Jensen`, `LpNormBound` for inequalities, `HolomorphicIntegral` and
`ImplicitContinuation` for holomorphic functions, `Mollification`, `SmoothStep` and `TaylorBound`
for smooth approximation.
-/

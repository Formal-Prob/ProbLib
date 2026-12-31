/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Analytic
public import ProbLib.QVE.ApproximateSolution
public import ProbLib.QVE.Basic
public import ProbLib.QVE.BoundedSolution
public import ProbLib.QVE.Boundedness
public import ProbLib.QVE.Bounds
public import ProbLib.QVE.BulkPoint
public import ProbLib.QVE.Comparison
public import ProbLib.QVE.Cubic
public import ProbLib.QVE.Defs
public import ProbLib.QVE.DiagonalError
public import ProbLib.QVE.Existence
public import ProbLib.QVE.Finite
public import ProbLib.QVE.LinearStability
public import ProbLib.QVE.LinearStabilityCriterion
public import ProbLib.QVE.MarchenkoPastur
public import ProbLib.QVE.MarchenkoPasturDensity
public import ProbLib.QVE.MatrixStability
public import ProbLib.QVE.Measure
public import ProbLib.QVE.MomentTrees
public import ProbLib.QVE.Moments
public import ProbLib.QVE.Profile
public import ProbLib.QVE.ProfileLimit
public import ProbLib.QVE.Regularity
public import ProbLib.QVE.RightEdge
public import ProbLib.QVE.SaturatedOperator
public import ProbLib.QVE.ScaledKernel
public import ProbLib.QVE.Semicircle
public import ProbLib.QVE.Shape
public import ProbLib.QVE.Silverstein
public import ProbLib.QVE.Stability
public import ProbLib.QVE.StabilityOutside
public import ProbLib.QVE.UniformStability
public import ProbLib.QVE.Uniqueness
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.QVE.VerticalGrid

/-!
# The quadratic vector equation

The equation `-1 / m x = z + a x + ∫ m y κ x dy` for a function `m` with values in the upper
half-plane, for a kernel `κ` and a shift `a`. Its solution describes the eigenvalues of a random
matrix whose variances are given by `κ`.

Start with `Defs` and `Existence`: there is exactly one solution, `QVE.existsUnique_isSolution`.
Then `Measure`: the solution is a family of Stieltjes transforms, and their average is the density
of states.

* `ProbLib.QVE.Boundedness`: conditions for a bounded solution. Most theorems of the next three
  folders assume `QVE.HasBoundedSolution`, defined in `BoundedSolution`.
* `ProbLib.QVE.Regularity`: Hölder continuity and analyticity up to the real line.
* `ProbLib.QVE.Cubic`: stability where the density is small.
* `ProbLib.QVE.Shape`: the shape of the density at edges and small minima.

For random matrices the entry points are `VarianceMatrix` and `Finite`, which translate a matrix of
variances into a kernel and a profile, and `LinearStability` for the bulk. Special cases:
`Semicircle`, `MarchenkoPastur`, and `QVE.solution_quadratic_of_const_mass` in `Basic` for kernels
with equal row sums.
-/

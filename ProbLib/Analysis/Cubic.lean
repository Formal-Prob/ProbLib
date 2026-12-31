/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.Branch
public import ProbLib.Analysis.Cubic.ConeBranch
public import ProbLib.Analysis.Cubic.CubeRoot
public import ProbLib.Analysis.Cubic.EdgeBranch
public import ProbLib.Analysis.Cubic.EdgeBranchShape
public import ProbLib.Analysis.Cubic.EdgeSize
public import ProbLib.Analysis.Cubic.ErrorBound
public import ProbLib.Analysis.Cubic.ErrorScale
public import ProbLib.Analysis.Cubic.LinearResponse
public import ProbLib.Analysis.Cubic.MinimumBranchShape
public import ProbLib.Analysis.Cubic.ModelRoot
public import ProbLib.Analysis.Cubic.Normalization
public import ProbLib.Analysis.Cubic.Shape
public import ProbLib.Analysis.Cubic.ShapeAsymptotics
public import ProbLib.Analysis.Cubic.SquareRootBranch
public import ProbLib.Analysis.Cubic.Stability

/-!
# Cubic equations with small coefficients

Where the density of states is small, the solution of the quadratic vector equation follows a scalar
cubic equation. This folder treats that equation alone, without operators or matrices.

* `Shape`: the two universal shape functions `CubicEquation.shapeEdge` and `CubicEquation.shapeMin`.
* `Branch`, `EdgeBranchShape`, `MinimumBranchShape`: a continuous solution of a perturbed cubic
  follows one of the two shapes.
* `Stability`, `ErrorBound`, `ErrorScale`: bounds for small solutions, used for stability and for
  the continuity argument of the local law.
-/

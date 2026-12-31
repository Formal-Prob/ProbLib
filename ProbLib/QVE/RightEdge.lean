/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.RightEdge.Comparison
public import ProbLib.QVE.RightEdge.ConstantAddition
public import ProbLib.QVE.RightEdge.ConstantRows
public import ProbLib.QVE.RightEdge.Defs
public import ProbLib.QVE.RightEdge.EdgeBound
public import ProbLib.QVE.RightEdge.Estimates
public import ProbLib.QVE.RightEdge.Expansion
public import ProbLib.QVE.RightEdge.Perturbation
public import ProbLib.QVE.RightEdge.ProfileBound
public import ProbLib.QVE.RightEdge.Quantiles
public import ProbLib.QVE.RightEdge.Shape
public import ProbLib.QVE.RightEdge.Transverse

/-!
# The right edge of the density of states

The largest point of the support of the density of states of a variance matrix. The solution of the
quadratic vector equation is assumed to be bounded at this point only. All constants are uniform in
the dimension.

* `Defs`, `Shape`: the edge, and the square root of the density there,
  `RandomMatrix.exists_forall_rightEdge`.
* `EdgeBound`: a bound for the solution at the edge alone, and conditions on the variances that
  imply it.
* `Transverse`, `Expansion`, `Estimates`: consequences of this bound in a neighbourhood of the edge.
* `Quantiles`: the positions of the largest quantiles.
* `ConstantRows`: the edge for constant row sums.
* `Comparison`, `ProfileBound`, `Perturbation`: the edge and its scale under small changes of the
  variances, `RandomMatrix.exists_forall_rightEdge_perturbation`.
* `ConstantAddition`: the edge after the same number has been added to all variances.
-/

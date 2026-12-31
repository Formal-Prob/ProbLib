/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Shape.ComponentExpansion
public import ProbLib.QVE.Shape.Data
public import ProbLib.QVE.Shape.Edge
public import ProbLib.QVE.Shape.EdgeExpansion
public import ProbLib.QVE.Shape.EdgeGap
public import ProbLib.QVE.Shape.Gap
public import ProbLib.QVE.Shape.GapAsymptotics
public import ProbLib.QVE.Shape.LinearResponse
public import ProbLib.QVE.Shape.MinimumDistance
public import ProbLib.QVE.Shape.MinimumExpansion
public import ProbLib.QVE.Shape.ShapeTheorem
public import ProbLib.QVE.Shape.SingleInterval
public import ProbLib.QVE.Shape.SmallValues
public import ProbLib.QVE.Shape.SolutionBranch
public import ProbLib.QVE.Shape.Support
public import ProbLib.QVE.Shape.TwoSidedMass
public import ProbLib.QVE.Shape.Zeros

/-!
# The shape of the density of states

The main theorem is `QVE.exists_forall_density_shape` in `ShapeTheorem`: the support is a finite
union of intervals, and the density has square root edges, cubic root cusps, and an explicit profile
in between.

* `Support`, `Gap`, `EdgeGap`, `GapAsymptotics`: the support and the lengths of its gaps.
* `EdgeExpansion`: the density at an edge, and matching shapes at the two ends of a gap.
* `MinimumExpansion`, `MinimumDistance`: the density near a small minimum, and the distance between
  two.
* `SingleInterval`: a condition for a connected support.
-/

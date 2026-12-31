/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Cubic.Auxiliary
public import ProbLib.QVE.Cubic.Coefficients
public import ProbLib.QVE.Cubic.Data
public import ProbLib.QVE.Cubic.DualOperator
public import ProbLib.QVE.Cubic.Equation
public import ProbLib.QVE.Cubic.Expansion
public import ProbLib.QVE.Cubic.GlobalStability
public import ProbLib.QVE.Cubic.LinearRegime
public import ProbLib.QVE.Cubic.Perron
public import ProbLib.QVE.Cubic.PointwiseStability
public import ProbLib.QVE.Cubic.Reduction
public import ProbLib.QVE.Cubic.Regularity
public import ProbLib.QVE.Cubic.Stability
public import ProbLib.QVE.Cubic.SupportDistance
public import ProbLib.QVE.Cubic.UpperHalfPlane
public import ProbLib.QVE.Cubic.VerticalLine

/-!
# Stability where the density is small

At edges and small minima of the density the linearised equation has one bad direction. The
component of the error in this direction solves a cubic equation, whose scalar theory is in
`ProbLib.Analysis.Cubic`.

* `Perron`, `Coefficients`, `Auxiliary`, `Data`: the bad direction and the coefficients.
* `Equation`, `Reduction`, `Expansion`: the cubic equation.
* `LinearRegime`: stability in the bulk and away from the support,
  `QVE.exists_forall_norm_sub_le_div_sq`.
* `GlobalStability`: stability everywhere, `QVE.exists_forall_norm_sub_le_stabilityScale`.
-/

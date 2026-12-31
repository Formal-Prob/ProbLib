/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Boundedness.Criterion
public import ProbLib.QVE.Boundedness.Indecomposable
public import ProbLib.QVE.Boundedness.L2
public import ProbLib.QVE.Boundedness.NearZero
public import ProbLib.QVE.Boundedness.RowConcentration
public import ProbLib.QVE.Boundedness.Strip
public import ProbLib.QVE.Boundedness.Uniform
public import ProbLib.QVE.Boundedness.UnitInterval

/-!
# Bounded solutions of the quadratic vector equation

Conditions on the kernel and the shift under which the solution is bounded on the whole upper
half-plane.

* `Uniform`: the main criterion `QVE.exists_forall_norm_solution_le`.
* `UnitInterval`: the case of a piecewise regular profile on the unit interval, and matrices sampled
  from it.
* `Indecomposable`, `NearZero`, `Strip`: the behaviour near zero, by a variational principle.
* `L2`, `RowConcentration`, `Criterion`: from bounds in mean square to uniform bounds.
-/

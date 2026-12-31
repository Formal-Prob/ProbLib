/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Regularity.Bulk
public import ProbLib.QVE.Regularity.BulkDensity
public import ProbLib.QVE.Regularity.Continuation
public import ProbLib.QVE.Regularity.Density
public import ProbLib.QVE.Regularity.DensityMeasurable
public import ProbLib.QVE.Regularity.Dependence
public import ProbLib.QVE.Regularity.Extension
public import ProbLib.QVE.Regularity.Holder
public import ProbLib.QVE.Regularity.MeanDensity
public import ProbLib.QVE.Regularity.SemicircleDensity

/-!
# Regularity of the solution up to the real line

* `Holder`, `Extension`: Hölder continuity with exponent `1 / 3`, and the extension
  `QVE.extendedSolution` to the closed half-plane.
* `Continuation`, `Density`: the densities are analytic where they are positive.
* `MeanDensity`: the average, from a bound in mean square alone, with exponent `1 / 11`. This does
  not need a bounded solution, and neither does the decomposition of the density of states.
* `Dependence`: continuity in the profile.
* `Bulk`, `BulkDensity`, `SemicircleDensity`: points of positive density.
-/

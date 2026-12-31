/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.Spectral.CauchyEstimate
public import ProbLib.RandomMatrix.Spectral.Counting
public import ProbLib.RandomMatrix.Spectral.EmpiricalMeasure
public import ProbLib.RandomMatrix.Spectral.Measurable
public import ProbLib.RandomMatrix.Spectral.RegularizedCount
public import ProbLib.RandomMatrix.Spectral.RegularizedEigenvalue
public import ProbLib.RandomMatrix.Spectral.ResolventEnergy

/-!
# Spectral statistics of Hermitian matrices

* `EmpiricalMeasure`: `Matrix.IsHermitian.empiricalSpectralMeasure`; its Stieltjes transform is the
  normalised trace of the Green function.
* `Counting`: the number of eigenvalues in an interval in terms of the Green function.
* `RegularizedCount`, `RegularizedEigenvalue`: smooth versions of the counting function and of one
  eigenvalue.
* `CauchyEstimate`, `ResolventEnergy`: supporting estimates.
-/

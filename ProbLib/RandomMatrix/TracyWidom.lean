/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.TracyWidom.BlockNoise
public import ProbLib.RandomMatrix.TracyWidom.Coupling
public import ProbLib.RandomMatrix.TracyWidom.GaussianLimit
public import ProbLib.RandomMatrix.TracyWidom.LocalNoise
public import ProbLib.RandomMatrix.TracyWidom.NoiseMoments
public import ProbLib.RandomMatrix.TracyWidom.RowCoupling
public import ProbLib.RandomMatrix.TracyWidom.WignerLimit

/-!
# The Tracy–Widom limit

The rescaled largest eigenvalues of a Wigner-type matrix converge in distribution to the Tracy–Widom
law `ProbabilityTheory.tracyWidom` of its symmetry class, jointly for any fixed number of
eigenvalues.

* `GaussianLimit`: the limit for the GOE and the GUE,
  `RandomMatrix.tendstoInDistribution_gaussian_edge`.
* `WignerLimit`: the limit for Wigner-type matrices,
  `RandomMatrix.tendstoInDistribution_wigner_edge`, by comparison with the Gaussian case.

The Gaussian case has three steps. `ProbLib.RandomMatrix.Tridiagonal` replaces the matrix by a
tridiagonal one. `Coupling` constructs these matrices for all sizes from one Brownian motion, so
that their partial sums converge to it locally uniformly in probability. `ProbLib.Operator.Airy`
then gives the limit of the eigenvalues.

* `RowCoupling`, `BlockNoise`, `NoiseMoments`, `LocalNoise`: the construction and its error bounds.
-/

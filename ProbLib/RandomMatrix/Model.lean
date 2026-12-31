/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.Model.Comparison
public import ProbLib.RandomMatrix.Model.Concentration
public import ProbLib.RandomMatrix.Model.Covariance
public import ProbLib.RandomMatrix.Model.CovarianceRow
public import ProbLib.RandomMatrix.Model.CumulantExpansion
public import ProbLib.RandomMatrix.Model.EraseIndex
public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import ProbLib.RandomMatrix.Model.GaussianInterpolation
public import ProbLib.RandomMatrix.Model.GaussianSingularValues
public import ProbLib.RandomMatrix.Model.GaussianSplitting
public import ProbLib.RandomMatrix.Model.GaussianSubmatrix
public import ProbLib.RandomMatrix.Model.Independence
public import ProbLib.RandomMatrix.Model.Lindeberg
public import ProbLib.RandomMatrix.Model.MomentBounds
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType
public import ProbLib.RandomMatrix.Model.RowForms
public import ProbLib.RandomMatrix.Model.SecondMoments
public import ProbLib.RandomMatrix.Model.SingularValues
public import ProbLib.RandomMatrix.Model.SubGaussianCovariance
public import ProbLib.RandomMatrix.Model.SubGaussianRows
public import ProbLib.RandomMatrix.Model.SymmetryClass
public import ProbLib.RandomMatrix.Model.WignerSum
public import ProbLib.RandomMatrix.Model.WignerType

/-!
# Random matrix models

* `WignerType`: Hermitian matrices with centred entries that are independent up to symmetry,
  `RandomMatrix.IsWignerType`, and conditions on their moments.
* `PrimitiveWignerType`: the assumptions of the local laws in one structure.
* `GaussianEnsemble`: the Gaussian unitary and orthogonal ensembles.
* `Covariance`: samples and sample covariance matrices.
* `SubGaussianRows`, `SubGaussianCovariance`, `GaussianSingularValues`, `SingularValues`: bounds
  with explicit constants for matrices with independent rows.
* `Comparison`, `CumulantExpansion`, `GaussianInterpolation`: comparison with a Gaussian matrix.
-/

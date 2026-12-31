/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.Tridiagonal.Border
public import ProbLib.RandomMatrix.Tridiagonal.Coordinates
public import ProbLib.RandomMatrix.Tridiagonal.Defs
public import ProbLib.RandomMatrix.Tridiagonal.Spectrum

/-!
# Tridiagonal models of the Gaussian ensembles

The eigenvalues of a GOE or GUE matrix have the same joint law as those of a real tridiagonal matrix
with independent entries, normal on the diagonal and chi distributed beside it (Dumitriu and
Edelman). The main theorem is `RandomMatrix.IsGaussianEnsemble.hasLaw_sortedEigenvalues` in
`Spectrum`.

* `Defs`: the law of the entries of the tridiagonal matrix.
* `Coordinates`: in the first column of a Gaussian matrix, the diagonal entry, the length of the
  rest and the remaining minor are independent.
* `Border`: one step of the reduction. The column is rotated to a coordinate axis, which does not
  change the law of the minor.
-/

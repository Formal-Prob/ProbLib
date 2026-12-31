/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Operator.Airy.CellIntegrals
public import ProbLib.Operator.Airy.Comparison
public import ProbLib.Operator.Airy.Convergence
public import ProbLib.Operator.Airy.Defs
public import ProbLib.Operator.Airy.Form
public import ProbLib.Operator.Airy.Interpolation
public import ProbLib.Operator.Airy.Localization
public import ProbLib.Operator.Airy.Sampling

/-!
# From Jacobi matrices to the Airy form

The largest eigenvalues of a large Jacobi matrix, centred at two and rescaled, converge to the
negatives of the levels of the Airy form. The statement is deterministic: it assumes that the
partial sums of the matrix entries converge to a path. The main theorem is
`Airy.tendsto_scaledLeadingEigenvalues_jacobi` in `Convergence`.

* `Defs`: the rescaled eigenvalues and the partial sums.
* `Interpolation`, `CellIntegrals`, `Form`: a vector as a piecewise linear function, and the
  quadratic form of the matrix as a sum over cells.
* `Comparison`, `Localization`: lower bounds for the levels of the matrix. Eigenvectors are cut off
  at a large distance, where the linear potential dominates.
* `Sampling`: upper bounds, by restricting functions on the half-line to the grid.
-/

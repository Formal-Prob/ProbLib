/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.LinearAlgebra.Resolvent.Eigenvector
public import ProbLib.LinearAlgebra.Resolvent.Form
public import ProbLib.LinearAlgebra.Resolvent.Measurable
public import ProbLib.LinearAlgebra.Resolvent.Minor
public import ProbLib.LinearAlgebra.Resolvent.MixedDifference
public import ProbLib.LinearAlgebra.Resolvent.NearDiagonal
public import ProbLib.LinearAlgebra.Resolvent.Perturbation
public import ProbLib.LinearAlgebra.Resolvent.PosSemidef
public import ProbLib.LinearAlgebra.Resolvent.Schur
public import ProbLib.LinearAlgebra.Resolvent.Smooth
public import ProbLib.LinearAlgebra.Resolvent.Ward

/-!
# The Green function of a matrix

The resolvent `(A - z)⁻¹` of a matrix, for Hermitian `A` and `z` off the real line.

Start with `Basic`, which defines `Matrix.greenFunction`.

* `Schur`: the entries in terms of minors.
* `Ward`: the sum of `|G i k|²` over `k` is `Im (G i i) / Im z`.
* `Minor`, `MixedDifference`: Green functions of minors and their dependence on the removed indices.
* `Perturbation`, `Smooth`: dependence on the matrix.
* `Eigenvector`: bounds for eigenvectors from the diagonal of the Green function.
-/

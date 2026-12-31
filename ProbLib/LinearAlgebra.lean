/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.AffineSpectrum
public import ProbLib.LinearAlgebra.ColumnRotation
public import ProbLib.LinearAlgebra.CourantFischer
public import ProbLib.LinearAlgebra.DavisKahan
public import ProbLib.LinearAlgebra.DiagonalPerturbation
public import ProbLib.LinearAlgebra.EigenvalueCount
public import ProbLib.LinearAlgebra.EigenvaluePath
public import ProbLib.LinearAlgebra.EpsilonNet
public import ProbLib.LinearAlgebra.FlatMatrix
public import ProbLib.LinearAlgebra.FullyIndecomposable
public import ProbLib.LinearAlgebra.HellmannFeynman
public import ProbLib.LinearAlgebra.HermitianSingle
public import ProbLib.LinearAlgebra.HilbertSchmidt
public import ProbLib.LinearAlgebra.Inertia
public import ProbLib.LinearAlgebra.Jacobi
public import ProbLib.LinearAlgebra.LargeDiagonal
public import ProbLib.LinearAlgebra.Lieb
public import ProbLib.LinearAlgebra.MixedDifference
public import ProbLib.LinearAlgebra.NormTracePower
public import ProbLib.LinearAlgebra.OperatorNorm
public import ProbLib.LinearAlgebra.PosDefInverse
public import ProbLib.LinearAlgebra.PowerDecomposition
public import ProbLib.LinearAlgebra.PowerSum
public import ProbLib.LinearAlgebra.PowerWalks
public import ProbLib.LinearAlgebra.Resolvent
public import ProbLib.LinearAlgebra.Scaling
public import ProbLib.LinearAlgebra.SingularValues
public import ProbLib.LinearAlgebra.SpectrumDiagonal
public import ProbLib.LinearAlgebra.ToComplex
public import ProbLib.LinearAlgebra.Trace
public import ProbLib.LinearAlgebra.TraceNorm
public import ProbLib.LinearAlgebra.Weyl

/-!
# Linear algebra

Finite matrices, mostly Hermitian: eigenvalues, singular values, norms and traces. All statements
are deterministic.

* `ProbLib.LinearAlgebra.Resolvent`: the Green function of a matrix.
* `CourantFischer`, `Weyl`, `Inertia`: ordered eigenvalues,
  `Matrix.lipschitzWith_sortedEigenvalues`.
* `DavisKahan`: perturbation of eigenvectors.
* `SingularValues`: variational formula and perturbation of singular values.
* `Lieb`: concavity of `A ↦ tr exp (H + log A)`,
  `Matrix.IsHermitian.concaveOn_re_trace_exp_add_log`.
* `FullyIndecomposable`, `Scaling`: Sinkhorn's theorem.
* `EpsilonNet`: operator norms from finitely many vectors.
* `Jacobi`, `ColumnRotation`: tridiagonal matrices, and unitary matrices that move a vector to a
  coordinate axis.
-/

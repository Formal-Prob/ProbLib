/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Operator.Airy
public import ProbLib.Operator.Basic
public import ProbLib.Operator.BoundedMeasurable
public import ProbLib.Operator.ContractiveGap
public import ProbLib.Operator.HilbertSchmidt
public import ProbLib.Operator.Inverse
public import ProbLib.Operator.Perron
public import ProbLib.Operator.SchurTest
public import ProbLib.Operator.SpectralGap
public import ProbLib.Operator.Symmetric
public import ProbLib.Operator.Transfer

/-!
# Integral operators

Operators on `L²` given by a kernel function with square integrable rows, and on bounded measurable
functions. This is the functional analysis behind the stability of the quadratic vector equation.

Start with `Basic`.

* `SchurTest`: a bound for the operator norm.
* `Perron`, `SpectralGap`: the top eigenfunction of a positive operator, and the gap below its
  eigenvalue for uniformly primitive kernels.
* `Inverse`, `ContractiveGap`: the inverse of a unitary multiplication operator minus a symmetric
  operator.
* `Transfer`: from bounds in `L²` to bounds in the supremum norm.
* `ProbLib.Operator.Airy`: convergence of Jacobi matrices at the edge of their spectrum.
-/

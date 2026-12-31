/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.DysonBrownian.EigenvalueKernel
public import ProbLib.RandomMatrix.DysonBrownian.EigenvalueLaw
public import ProbLib.RandomMatrix.DysonBrownian.Energy
public import ProbLib.RandomMatrix.DysonBrownian.Existence
public import ProbLib.RandomMatrix.DysonBrownian.MultiTime
public import ProbLib.RandomMatrix.DysonBrownian.Path
public import ProbLib.RandomMatrix.DysonBrownian.RadialPart
public import ProbLib.RandomMatrix.DysonBrownian.Regularization

/-!
# Dyson Brownian motion

The eigenvalues of a Hermitian matrix with Brownian entries, and the system of stochastic
differential equations that they solve.

* `Path`, `Existence`: the equation, `RandomMatrix.IsDysonPath`, and a solution without collisions.
* `EigenvalueKernel`, `RadialPart`, `EigenvalueLaw`, `MultiTime`: Dyson's theorem, equality of the
  laws at finitely many times.
* `Energy`, `Regularization`: supporting estimates.
-/

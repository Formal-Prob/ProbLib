/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Kernel.Bound
public import ProbLib.Probability.Kernel.Doeblin
public import ProbLib.Probability.Kernel.Integrable
public import ProbLib.Probability.Kernel.MarkovChain
public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.Probability.Kernel.MatrixReversible
public import ProbLib.Probability.Kernel.Reversible
public import ProbLib.Probability.Kernel.SubMarkov
public import ProbLib.Probability.Kernel.UniformlyPrimitive

/-!
# Kernels

Finite and Markov kernels, and the kernel `Matrix.toKernel` of a non-negative matrix, which lets
results on kernels apply to matrices.

* `UniformlyPrimitive`: a power of the kernel dominates a multiple of the reference measure.
* `Doeblin`: contraction of the oscillation.
* `Reversible`, `MatrixReversible`: symmetric kernels.
* `MarkovChain`: the joint law of a chain at finitely many times.
-/

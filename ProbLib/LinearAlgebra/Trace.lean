/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

import Architect

/-!
# The trace of a function of a Hermitian matrix

## Main statements

* `Matrix.IsHermitian.trace_cfc`: the trace of `f(A)`, defined by the continuous functional
  calculus, is the sum of `f` over the eigenvalues.

## Tags

matrix, trace, functional calculus
-/

public section

namespace Matrix.IsHermitian

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜}

/-- The trace of `f(A)`, defined by the continuous functional calculus, is the sum of `f` over the
eigenvalues. No continuity of `f` is needed, as the spectrum is finite. -/
@[blueprint "lem:trace-cfc"
  (title := /-- Trace of a function of a matrix -/)
  (statement := /-- If $A$ is Hermitian with eigenvalues $\lambda_i$ and $f\colon\mathbb R\to\mathbb R$, then $\operatorname{tr}f(A)=\sum_if(\lambda_i)$. -/)
  (proof := /-- $f(A)=U\operatorname{diag}(f(\lambda_i))U^*$, and the trace is invariant under conjugation. -/)
  (latexEnv := "lemma")]
theorem trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (_root_.cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : 𝕜) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  rfl

end Matrix.IsHermitian

end

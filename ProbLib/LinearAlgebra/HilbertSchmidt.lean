/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix

import Architect

/-!
# The Hilbert–Schmidt norm of a product

The sum of the squared entries of `A * B` is at most `‖A‖ ^ 2` times that of `B`, and the same holds
with the two factors exchanged. Here `‖A‖` is the operator norm of `Matrix.Norms.L2Operator`. We
write the square of the Hilbert–Schmidt norm as a sum, because Mathlib's Frobenius norm, whose
formula is `Matrix.frobenius_norm_def`, is a second norm on the same type.

## Main statements

* `Matrix.sum_sum_norm_sq_mul_le_left`, `Matrix.sum_sum_norm_sq_mul_le_right`: the two bounds.
* `Matrix.sum_sum_norm_mul_norm_le`, `Matrix.norm_trace_mul_le`: the Cauchy–Schwarz inequality, for
  entries and for the trace.

## Tags

matrix, Hilbert–Schmidt norm, operator norm
-/

public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {l m n 𝕜 : Type*} [Fintype l] [Fintype m] [Fintype n] [RCLike 𝕜]

/-- The Hilbert–Schmidt norm of `A * B` is at most `‖A‖` times that of `B`. -/
-- leanbrowse: supporting = hilbert-schmidt norm of a product, left factor
@[blueprint "lem:hs-mul-left"
  (title := /-- Hilbert--Schmidt norm of a product, left factor -/)
  (statement := /-- For rectangular real or complex matrices $A,B$, $\sum_{ij}|(AB)_{ij}|^2\le\|A\|^2\sum_{ij}|B_{ij}|^2$, with the operator norm of $A$. -/)
  (proof := /-- Apply $A$ to the columns of $B$. -/)
  (latexEnv := "lemma")]
theorem sum_sum_norm_sq_mul_le_left [DecidableEq m] (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    ∑ i, ∑ j, ‖(A * B) i j‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j ↦ ‖B i j‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec A (WithLp.toLp 2 fun i ↦ B i j)) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  exact h

/-- The Hilbert–Schmidt norm of `B * A` is at most `‖A‖` times that of `B`. -/
-- leanbrowse: supporting = hilbert-schmidt norm of a product, right factor
@[blueprint "lem:hs-mul-right"
  (title := /-- Hilbert--Schmidt norm of a product, right factor -/)
  (statement := /-- For rectangular real or complex matrices $A,B$, $\sum_{ij}|(BA)_{ij}|^2\le\|A\|^2\sum_{ij}|B_{ij}|^2$, with the operator norm of $A$. -/)
  (proof := /-- Take adjoints in \cref{lem:hs-mul-left}. -/)
  (latexEnv := "lemma")]
theorem sum_sum_norm_sq_mul_le_right [DecidableEq m] (A : Matrix l m 𝕜)
    (B : Matrix n l 𝕜) :
    ∑ i, ∑ j, ‖(B * A) i j‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
  classical
  have h := sum_sum_norm_sq_mul_le_left Aᴴ Bᴴ
  rw [← conjTranspose_mul, l2_opNorm_conjTranspose, Finset.sum_comm,
    Finset.sum_comm (f := fun i j ↦ ‖Bᴴ i j‖ ^ 2)] at h
  simpa only [conjTranspose_apply, norm_star] using h

omit [Fintype l] in
/-- The Cauchy–Schwarz inequality for the absolute values of the entries. -/
-- leanbrowse: supporting = cauchy-schwarz inequality for entries
@[blueprint "lem:hs-cauchy-schwarz"
  (title := /-- Cauchy--Schwarz inequality for entries -/)
  (statement := /-- $\sum_{ij}|A_{ij}||B_{ij}|\le(\sum_{ij}|A_{ij}|^2)^{1/2}(\sum_{ij}|B_{ij}|^2)^{1/2}$. -/)
  (proof := /-- The Cauchy--Schwarz inequality on the set of index pairs. -/)
  (latexEnv := "lemma")]
theorem sum_sum_norm_mul_norm_le [Fintype l] (A B : Matrix l m 𝕜) :
    ∑ i, ∑ j, ‖A i j‖ * ‖B i j‖ ≤
      √(∑ i, ∑ j, ‖A i j‖ ^ 2) * √(∑ i, ∑ j, ‖B i j‖ ^ 2) := by
  simp only [← Fintype.sum_prod_type']
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The Cauchy–Schwarz inequality for the trace of a product. -/
-- leanbrowse: supporting = cauchy-schwarz inequality for the trace
@[blueprint "lem:hs-trace"
  (title := /-- Cauchy--Schwarz inequality for the trace -/)
  (statement := /-- $|\operatorname{tr}(AB)|\le(\sum_{ij}|A_{ij}|^2)^{1/2}(\sum_{ij}|B_{ij}|^2)^{1/2}$. -/)
  (proof := /-- \cref{lem:hs-cauchy-schwarz} for $A$ and the transpose of $B$. -/)
  (latexEnv := "lemma")]
theorem norm_trace_mul_le (A : Matrix l m 𝕜) (B : Matrix m l 𝕜) :
    ‖trace (A * B)‖ ≤ √(∑ i, ∑ j, ‖A i j‖ ^ 2) * √(∑ i, ∑ j, ‖B i j‖ ^ 2) := by
  refine (norm_sum_le_of_le _ fun i _ ↦ ?_).trans ((sum_sum_norm_mul_norm_le A Bᵀ).trans_eq ?_)
  · rw [diag_apply, Matrix.mul_apply]
    exact norm_sum_le_of_le _ fun j _ ↦ (norm_mul _ _).le
  · rw [Finset.sum_comm (f := fun i j ↦ ‖B i j‖ ^ 2)]
    rfl

end Matrix

end

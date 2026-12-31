/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix

import Architect
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Columns, submatrices and the operator norm of a matrix

The columns, the submatrices and the real eigenvalues of a real or complex matrix are bounded
by its operator norm, the one of `Matrix.Norms.L2Operator`.

## Main statements

* `Matrix.sum_norm_sq_col_le_l2_opNorm_sq`: the bound for columns.
* `Matrix.abs_le_l2_opNorm_of_mem_spectrum`: the bound for real eigenvalues.
* `Matrix.l2_opNorm_submatrix_le`: the bound for submatrices.

## Tags

matrix, operator norm
-/

public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The sum of the squared entries of a column is at most the squared operator norm. -/
@[blueprint "lem:column-le-opnorm"
  (title := /-- Columns and operator norm -/)
  (statement := /-- Every column of a rectangular real or complex matrix $A$ satisfies $\sum_i|a_{ij}|^2\le\|A\|^2$, with the operator norm between Euclidean spaces. -/)
  (proof := /-- Apply $A$ to the $j$th basis vector. -/)
  (latexEnv := "lemma")]
theorem sum_norm_sq_col_le_l2_opNorm_sq (A : Matrix m n 𝕜) (j : n) :
    ∑ i, ‖A i j‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec A (EuclideanSpace.single j 1)) 2
  rw [EuclideanSpace.norm_sq_eq] at h
  simpa using h

/-- Real points of the spectrum of a square matrix are bounded by its operator norm. -/
@[blueprint "lem:eigenvalue-le-opnorm"
  (title := /-- Real eigenvalues and the operator norm -/)
  (statement := /-- Every real eigenvalue $x$ of a square real or complex matrix $A$ satisfies $|x|\le\|A\|$. The matrix need not be Hermitian. -/)
  (proof := /-- The norm of a point of the spectrum of an element of a Banach algebra is at most the norm of the element. -/)
  (latexEnv := "lemma")]
theorem abs_le_l2_opNorm_of_mem_spectrum {A : Matrix n n 𝕜} {x : ℝ} (hx : x ∈ spectrum ℝ A) :
    |x| ≤ ‖A‖ := by
  rcases isEmpty_or_nonempty n
  · simp [spectrum.of_subsingleton] at hx
  · simpa using spectrum.norm_le_norm_of_mem ((spectrum.algebraMap_mem_iff 𝕜).2 hx)

/-- A matrix of distinct rows of the identity matrix is a contraction. -/
private lemma l2_opNorm_one_submatrix_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {e : n → m} (he : e.Injective) : ‖(1 : Matrix m m 𝕜).submatrix e id‖ ≤ 1 := by
  classical
  set Q := (1 : Matrix m m 𝕜).submatrix e id with hQ
  have h2 : Q * Qᴴ = 1 := by
    ext i j
    by_cases h : i = j
    · simp [hQ, Matrix.mul_apply, Matrix.one_apply, h]
    · simp [hQ, Matrix.mul_apply, Matrix.one_apply, h, he.eq_iff]
  have h3 := l2_opNorm_conjTranspose_mul_self Qᴴ
  have h4 : ‖(1 : Matrix n n 𝕜)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by simp
  rw [conjTranspose_conjTranspose, h2, l2_opNorm_conjTranspose] at h3
  nlinarith [norm_nonneg Q]

/-- A submatrix without repeated rows or columns has at most the operator norm of the matrix. -/
@[blueprint "lem:opnorm-submatrix"
  (title := /-- Operator norm of a submatrix -/)
  (statement := /-- Let $A$ be a rectangular real or complex matrix and let $f$ and $g$ be injective maps into the sets of row and column indices. Then $\|(a_{f(i)g(j)})_{i,j}\|\le\|A\|$, with the operator norm between Euclidean spaces. -/)
  (proof := /-- The submatrix is $PAQ^*$, where $P$ and $Q$ consist of rows of the identity matrix and have norm at most $1$. -/)
  (latexEnv := "lemma")]
theorem l2_opNorm_submatrix_le {m' n' : Type*} [Fintype m'] [Fintype n'] [DecidableEq n']
    (A : Matrix m n 𝕜) {f : m' → m} {g : n' → n} (hf : f.Injective) (hg : g.Injective) :
    ‖A.submatrix f g‖ ≤ ‖A‖ := by
  classical
  have h2 : A.submatrix f g = (1 : Matrix m m 𝕜).submatrix f id * A *
      ((1 : Matrix n n 𝕜).submatrix g id)ᴴ := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have h3 := l2_opNorm_one_submatrix_le (𝕜 := 𝕜) hf
  have h4 := (l2_opNorm_conjTranspose ((1 : Matrix n n 𝕜).submatrix g id)).trans_le
    (l2_opNorm_one_submatrix_le hg)
  rw [h2]
  calc _ ≤ ‖(1 : Matrix m m 𝕜).submatrix f id * A‖ * 1 :=
        (l2_opNorm_mul _ _).trans (by gcongr)
    _ ≤ 1 * ‖A‖ := by
        rw [mul_one]
        exact (l2_opNorm_mul _ _).trans (by gcongr)
    _ = ‖A‖ := one_mul _

end Matrix

end

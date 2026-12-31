/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

import Architect
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Flat matrices

The entries of a flat `N × N` matrix are at most `C / N`. This is the upper bound that the local laws assume
for the variances of a random matrix, assumption (A) of Ajanki, Erdős and Krüger.

## Main definitions

* `Matrix.IsFlat`: every entry is at most `C / N`.

## Main statements

* `Matrix.IsFlat.sum_le`: the row sums are at most `C`.
* `Matrix.IsFlat.norm_sum_mul_le`: the matrix as an operator for the supremum norm.

## Tags

variance matrix, flat matrix
-/

@[expose] public section

open Finset

namespace Matrix

variable {n : Type*} [Fintype n] {s : Matrix n n ℝ} {C : ℝ}

/-- Every entry of the matrix is at most `C / N`, where `N` is the dimension. This is meant for
variance matrices; a negative entry always satisfies it when `0 ≤ C`. -/
@[blueprint "def:flat"
  (title := /-- Flat variance matrix -/)
  (statement := /-- An $N\times N$ matrix $s$ is flat with constant $C$ if $s_{ij}\le C/N$ for all $i,j$. -/)]
def IsFlat (s : Matrix n n ℝ) (C : ℝ) : Prop :=
  ∀ i j, s i j ≤ C / Fintype.card n

/-- A row of a flat matrix has sum at most `C`. -/
@[blueprint "lem:flat-row-sum"
  (title := /-- Row sums of a flat matrix -/)
  (statement := /-- If an $N\times N$ matrix $s$ is flat with constant $C$, \cref{def:flat}, then $\sum_js_{ij}\le C$ for every $i$. -/)
  (proof := /-- There are $N$ terms, each at most $C/N$. -/)
  (latexEnv := "lemma")]
theorem IsFlat.sum_le (hC : IsFlat s C) (i : n) :
    ∑ j, s i j ≤ C := by
  have : Nonempty n := ⟨i⟩
  refine (sum_le_sum fun j _ ↦ hC i j).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (by simp)]

/-- A flat matrix with non-negative entries is bounded by `|C|` as an operator for the supremum norm. -/
-- leanbrowse: supporting = triangle inequality
@[blueprint "lem:flat-sup-norm"
  (title := /-- Flat matrices and the supremum norm -/)
  (statement := /-- Let $s$ be flat with constant $C$, \cref{def:flat}, with $s_{ij}\ge0$, and let $u$ be a complex vector with $|u_j|\le U$ for all $j$. Then $|\sum_js_{ij}u_j|\le|C|U$ for every $i$. -/)
  (proof := /-- Triangle inequality and \cref{lem:flat-row-sum}. -/)
  (latexEnv := "lemma")]
theorem IsFlat.norm_sum_mul_le (hC : IsFlat s C) (hs : ∀ i j, 0 ≤ s i j) {u : n → ℂ} {U : ℝ}
    (hu : ∀ j, ‖u j‖ ≤ U) (i : n) : ‖∑ j, (s i j : ℂ) * u j‖ ≤ |C| * U := by
  have hU : 0 ≤ U := (norm_nonneg _).trans (hu i)
  calc _ ≤ ∑ j, s i j * U := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs i j)]
        exact mul_le_mul_of_nonneg_left (hu j) (hs i j)
    _ = (∑ j, s i j) * U := by rw [sum_mul]
    _ ≤ _ := by gcongr; exact (hC.sum_le i).trans (le_abs_self C)

end Matrix

end

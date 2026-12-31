/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.Comp

import Architect

/-!
# The kernel of a non-negative matrix

A real matrix `s` with non-negative entries defines the kernel `i ↦ ∑ j, s i j • δ_j`. This is the
bridge between statements about finite matrices and statements about kernels.

## Main definitions

* `Matrix.toKernel`: the kernel of a matrix.

## Main statements

* `Matrix.integral_toKernel`: integration against the kernel is the action of the matrix.
* `Matrix.measureReal_toKernel_univ`, `Matrix.isMarkovKernel_toKernel`: the total masses are the row
  sums, and a stochastic matrix gives a Markov kernel.
* `Matrix.toKernel_pow_singleton`: powers of the kernel are powers of the matrix.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Matrix

variable {m n : Type*} [Fintype n] [MeasurableSpace m] [DiscreteMeasurableSpace m]
  [MeasurableSpace n]

/-- The kernel `i ↦ ∑ j, s i j • δ_j` of a real matrix. Negative entries are read as `0`. -/
@[blueprint "def:matrix-kernel"
  (title := /-- Kernel of a matrix -/)
  (statement := /-- For a real matrix $s$ let $\kappa_i=\sum_j\max(s_{ij},0)\,\delta_j$. -/)]
noncomputable def toKernel [Countable m] (s : Matrix m n ℝ) : Kernel m n :=
  Kernel.ofFunOfCountable fun i ↦ ∑ j, ENNReal.ofReal (s i j) • Measure.dirac j

/-- The kernel of a matrix, evaluated at a row. -/
-- leanbrowse: supporting = rows
@[blueprint "lem:matrix-kernel-apply"
  (title := /-- Rows of the kernel of a matrix -/)
  (statement := /-- The kernel $\kappa$ of \cref{def:matrix-kernel} satisfies $\kappa_i=\sum_j\max(s_{ij},0)\,\delta_j$. -/)
  (proof := /-- This is \cref{def:matrix-kernel}. -/)
  (latexEnv := "lemma")]
theorem toKernel_apply [Countable m] (s : Matrix m n ℝ) (i : m) :
    s.toKernel i = ∑ j, ENNReal.ofReal (s i j) • Measure.dirac j := rfl

/-- The kernel of a finite matrix is finite. -/
-- leanbrowse: supporting = finiteness
@[blueprint "inst:matrix-kernel-finite"
  (title := /-- The kernel of a matrix is finite -/)
  (statement := /-- If the index sets are finite, the kernel of \cref{def:matrix-kernel} is finite. -/)
  (proof := /-- The mass of a row is a finite sum, bounded by the sum of all rows. -/)
  (latexEnv := "lemma")]
instance isFiniteKernel_toKernel [Finite m] (s : Matrix m n ℝ) : IsFiniteKernel s.toKernel := by
  have := Fintype.ofFinite m
  refine ⟨⟨∑ i, ∑ j, ENNReal.ofReal (s i j), by simp [ENNReal.sum_lt_top], fun i ↦ ?_⟩⟩
  have : s.toKernel i Set.univ = ∑ j, ENNReal.ofReal (s i j) := by simp [toKernel_apply]
  rw [this]
  exact Finset.single_le_sum (f := fun i ↦ ∑ j, ENNReal.ofReal (s i j)) (fun _ _ ↦ bot_le)
    (Finset.mem_univ i)

/-- Integration against the kernel of a non-negative matrix is the action of the matrix. -/
@[blueprint "lem:matrix-kernel-integral"
  (title := /-- Integration against the kernel of a matrix -/)
  (statement := /-- If $s_{ij}\ge0$ for all $i,j$, then $\int f\,d\kappa_i=\sum_js_{ij}f_j$ for the kernel $\kappa$ of \cref{def:matrix-kernel} and every $f$ with values in a real Banach space. -/)
  (proof := /-- The row $\kappa_i$ is a finite sum of multiples of point masses. Integrate against each of them. -/)
  (latexEnv := "lemma")]
theorem integral_toKernel [Countable m] [DiscreteMeasurableSpace n] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {s : Matrix m n ℝ}
    (hs : ∀ i j, 0 ≤ s i j) (f : n → E) (i : m) :
    ∫ j, f j ∂s.toKernel i = ∑ j, s i j • f j := by
  rw [toKernel_apply, integral_finsetSum_measure fun j _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  simp [integral_smul_measure, hs]

/-- The total masses of the kernel of a non-negative matrix are the row sums. -/
@[blueprint "lem:matrix-kernel-mass"
  (title := /-- Row sums and total masses -/)
  (statement := /-- If $s_{ij}\ge0$ for all $i,j$, then the kernel of \cref{def:matrix-kernel} has the total masses $\kappa_i(n)=\sum_js_{ij}$. -/)
  (proof := /-- Every point mass has mass one. -/)
  (latexEnv := "lemma")]
theorem measureReal_toKernel_univ [Countable m] {s : Matrix m n ℝ} (hs : ∀ i j, 0 ≤ s i j) (i : m) :
    (s.toKernel i).real Set.univ = ∑ j, s i j := by
  have h : s.toKernel i Set.univ = ENNReal.ofReal (∑ j, s i j) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hs i j]
    simp [toKernel_apply]
  rw [measureReal_def, h, ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ hs i j)]

/-- The kernel of a non-negative matrix whose row sums are `1` is a Markov kernel. -/
@[blueprint "lem:matrix-kernel-markov"
  (title := /-- Stochastic matrices give Markov kernels -/)
  (statement := /-- If $s_{ij}\ge0$ and $\sum_js_{ij}=1$ for all $i$, then the kernel of \cref{def:matrix-kernel} is a Markov kernel. -/)
  (proof := /-- The total masses are the row sums, \cref{lem:matrix-kernel-mass}. -/)
  (latexEnv := "lemma")]
theorem isMarkovKernel_toKernel [Countable m] {s : Matrix m n ℝ} (hs : ∀ i j, 0 ≤ s i j)
    (h1 : ∀ i, ∑ j, s i j = 1) :
    IsMarkovKernel s.toKernel := by
  refine ⟨fun i ↦ ⟨?_⟩⟩
  have h := measureReal_toKernel_univ hs i
  rwa [h1, measureReal_def, ENNReal.toReal_eq_one_iff] at h

/-- The powers of the kernel of a non-negative matrix are given by the powers of the matrix. -/
@[blueprint "lem:matrix-kernel-pow"
  (title := /-- Powers of the kernel of a matrix -/)
  (statement := /-- If $s_{ij}\ge0$ for all $i,j$, then $\kappa^L_i(\{j\})=(s^L)_{ij}$ for the kernel $\kappa$ of \cref{def:matrix-kernel} and every $L\in\mathbb N$. -/)
  (proof := /-- Induction on $L$, with \cref{lem:matrix-kernel-apply} for one step. -/)
  (latexEnv := "lemma")]
theorem toKernel_pow_singleton [DecidableEq n] [DiscreteMeasurableSpace n] {s : Matrix n n ℝ}
    (hs : ∀ i j, 0 ≤ s i j) (L : ℕ) (i j : n) :
    (s.toKernel ^ L) i {j} = ENNReal.ofReal ((s ^ L) i j) := by
  induction L generalizing i with
  | zero =>
    change (Kernel.id i) {j} = _
    rw [Kernel.id_apply, Measure.dirac_apply]
    by_cases h : i = j <;> simp [h]
  | succ L ih =>
    have hL : ∀ i j, 0 ≤ (s ^ L) i j := Matrix.pow_apply_nonneg hs L
    rw [add_comm, Kernel.pow_add_apply_eq_lintegral _ _ _ _ (measurableSet_singleton j), pow_one,
      Matrix.toKernel_apply, lintegral_finsetSum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, ih, smul_eq_mul]
    rw [_root_.pow_add, pow_one, Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg
      fun k _ ↦ mul_nonneg (hs i k) (hL k j)]
    simp [ENNReal.ofReal_mul, hs]

end Matrix

end

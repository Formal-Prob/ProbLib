/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.UniformOn
public import ProbLib.Probability.Kernel.Matrix

import Architect
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Symmetric matrices and the uniform measure

The uniform probability measure on a finite set is `uniformOn Set.univ`. The kernel of a symmetric
matrix is reversible with respect to it.

## Main statements

* `ProbabilityTheory.integral_uniformOn_univ`: integrals are averages.
* `Matrix.isReversible_toKernel`: reversibility.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {n : Type*} [Fintype n] [MeasurableSpace n] [DiscreteMeasurableSpace n]

/-- The integral with respect to the uniform probability measure on a finite set is the average. For
the empty set both sides are `0`. -/
@[blueprint "lem:integral-uniform"
  (title := /-- Averages as integrals -/)
  (statement := /-- For the uniform probability measure $\pi$ on a finite set $X$ with $N$ elements, $\int f\,d\pi=\frac1N\sum_{x\in X}f(x)$. -/)
  (proof := /-- The measure is the counting measure divided by $N$. -/)
  (latexEnv := "lemma")]
theorem ProbabilityTheory.integral_uniformOn_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : n → E) :
    ∫ i, f i ∂(uniformOn Set.univ) = (Fintype.card n : ℝ)⁻¹ • ∑ i, f i := by
  rw [uniformOn, ProbabilityTheory.cond, Measure.restrict_univ, integral_smul_measure,
    integral_count]
  simp

/-- The kernel of a symmetric matrix is reversible with respect to the uniform probability
measure. -/
@[blueprint "lem:matrix-kernel-reversible"
  (title := /-- Symmetric matrices are reversible -/)
  (statement := /-- The kernel of a finite symmetric matrix, \cref{def:matrix-kernel}, is reversible with respect to the uniform probability measure. -/)
  (proof := /-- Both sides of the definition are $\frac1N\sum_{i\in A,\,j\in B}\max(s_{ij},0)$ by \cref{def:matrix-kernel}. -/)
  (latexEnv := "lemma")]
theorem Matrix.isReversible_toKernel {s : Matrix n n ℝ} (hs : ∀ i j, s i j = s j i) :
    s.toKernel.IsReversible (uniformOn Set.univ) := by
  classical
  intro A B hA hB
  have h (A B : Set n) : ∫⁻ x in A, s.toKernel x B ∂uniformOn Set.univ =
      (Measure.count (Set.univ : Set n))⁻¹ *
        ∑ i, ∑ j, if i ∈ A ∧ j ∈ B then ENNReal.ofReal (s i j) else 0 := by
    rw [uniformOn, ProbabilityTheory.cond, Measure.restrict_univ, Measure.restrict_smul,
      lintegral_smul_measure, ← lintegral_indicator .of_discrete, lintegral_count, tsum_fintype,
      smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ A <;> simp [hi, toKernel_apply, Set.indicator_apply]
  rw [h, h, Finset.sum_comm]
  simp_rw [hs, and_comm]

end

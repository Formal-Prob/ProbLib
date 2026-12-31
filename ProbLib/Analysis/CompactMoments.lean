/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Architect
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Moments of a measure with bounded support

All moments of a finite measure on the line that is carried by `[-S, S]` exist, and the moment of
order `k` is at most `S ^ k` times the total mass.

## Main statements

* `MeasureTheory.integrable_pow_of_compl_Icc`: the moments exist.
* `MeasureTheory.abs_integral_pow_le_of_compl_Icc`: the bound.
-/

public section

open Set

namespace MeasureTheory

variable {μ : Measure ℝ} {S : ℝ}

/-- The moments of a finite measure carried by `[-S, S]` grow at most geometrically. -/
@[blueprint "lem:moment-compact-bound"
  (title := /-- Moments of a measure with bounded support -/)
  (statement := /-- If $\mu$ is a finite measure with $\mu(\mathbb R\setminus[-S,S])=0$, then $\bigl|\int t^k\,\mu(dt)\bigr|\le S^k\mu(\mathbb R)$. -/)
  (proof := /-- $|t^k|\le S^k$ almost everywhere. -/)
  (latexEnv := "lemma")]
theorem abs_integral_pow_le_of_compl_Icc [IsFiniteMeasure μ] (hS : μ (Icc (-S) S)ᶜ = 0) (k : ℕ) :
    |∫ t, t ^ k ∂μ| ≤ S ^ k * μ.real univ := by
  refine norm_integral_le_of_norm_le_const (μ := μ) (f := fun t ↦ t ^ k) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS] with t ht
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg t) (abs_le.2 (not_not.1 ht)) k

/-- Every power is integrable for a finite measure carried by a bounded interval. -/
@[blueprint "lem:moment-compact-integrable"
  (title := /-- Existence of the moments -/)
  (statement := /-- If $\mu$ is a finite measure with $\mu(\mathbb R\setminus[-S,S])=0$, then $t\mapsto t^k$ is $\mu$-integrable for every $k$. -/)
  (proof := /-- The function is bounded almost everywhere. -/)
  (latexEnv := "lemma")]
theorem integrable_pow_of_compl_Icc [IsFiniteMeasure μ] (hS : μ (Icc (-S) S)ᶜ = 0) (k : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ k) μ := by
  refine .of_bound (by fun_prop) (S ^ k) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS] with t ht
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg t) (abs_le.2 (not_not.1 ht)) k

end MeasureTheory

end

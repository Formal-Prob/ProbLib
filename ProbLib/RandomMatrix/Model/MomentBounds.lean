/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.Analysis.LpNormBound

/-!
# Norms of the entries of a Wigner-type matrix

Relative moment bounds say that the `Lᵐ` norm of every entry is at most a constant times the
standard deviation. For a flat variance matrix of dimension `N` it is therefore at most a constant
times `N ^ (-1 / 2)`.

## Main statements

* `RandomMatrix.HasRelativeMomentBounds.eLpNorm_le`: bound by the standard deviation.
* `RandomMatrix.HasRelativeMomentBounds.eLpNorm_le_of_isFlat`: flat variance matrices.
* `Matrix.IsFlat.eLpNorm_sum_mul_le`: averages with the variances as weights.
-/

public section

open Finset MeasureTheory
open Matrix (IsFlat)
open scoped ENNReal

namespace RandomMatrix

variable {n Ω : Type*} [MeasurableSpace Ω] {H : Ω → Matrix n n ℂ} {P : Measure Ω} {μ : ℕ → ℝ}

/-- Relative moment bounds in terms of norms. The constant is `max (μ m) 1`, so that no root has to be
taken. -/
@[blueprint "lem:relative-moment-norm"
  (title := /-- Norms of the entries -/)
  (statement := /-- Let $H$ have measurable entries and relative moment bounds $(\mu_k)$, \cref{def:relative-moment-bounds}. For every integer $m\ge1$, $\|h_{ij}\|_m\le\max(\mu_m,1)\,s_{ij}^{1/2}$. -/)
  (proof := /-- Apply \cref{lem:elpnorm-of-moment} with the scale $s_{ij}^{1/2}$. -/)
  (latexEnv := "lemma")]
theorem HasRelativeMomentBounds.eLpNorm_le (h : HasRelativeMomentBounds H P μ)
    (hm : ∀ i j, Measurable fun ω ↦ H ω i j) {m : ℕ} (hm0 : m ≠ 0) (i j : n) :
    eLpNorm (fun ω ↦ H ω i j) m P ≤ ENNReal.ofReal (max (μ m) 1 * √(varianceMatrix H P i j)) :=
  eLpNorm_natCast_le_of_integral_norm_pow_le (hm i j).aestronglyMeasurable hm0 (h m i j).1
    (Real.sqrt_nonneg _) (h m i j).2

/-- The norms of the entries of a matrix with relative moment bounds and a flat variance matrix are
of order `N ^ (-1 / 2)`. -/
@[blueprint "lem:flat-moment-norm"
  (title := /-- Norms of the entries of a flat matrix -/)
  (statement := /-- In \cref{lem:relative-moment-norm} let the variance matrix be flat with constant $C$, \cref{def:flat}. Then $\|h_{ij}\|_m\le(|\mu_m|+1)(C/N)^{1/2}$. -/)
  (proof := /-- Insert $s_{ij}\le C/N$ and $\max(\mu_m,1)\le|\mu_m|+1$. -/)
  (latexEnv := "lemma")]
theorem HasRelativeMomentBounds.eLpNorm_le_of_isFlat [Fintype n] {C : ℝ}
    (h : HasRelativeMomentBounds H P μ) (hC : IsFlat (varianceMatrix H P) C)
    (hm : ∀ i j, Measurable fun ω ↦ H ω i j) {m : ℕ} (hm0 : m ≠ 0) (i j : n) :
    eLpNorm (fun ω ↦ H ω i j) m P ≤ ENNReal.ofReal ((|μ m| + 1) * √(C / Fintype.card n)) := by
  refine (h.eLpNorm_le hm hm0 i j).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
  · exact max_le ((le_abs_self _).trans (by linarith)) (by linarith [abs_nonneg (μ m)])
  · exact hC i j

/-- The bound for the entries with the factor `N ^ (-1 / 2)` in front. -/
-- leanbrowse: supporting = norms of the entries
@[blueprint "lem:flat-moment-norm-sqrt"
  (title := /-- Norms of the entries of a flat matrix, second form -/)
  (statement := /-- In \cref{lem:flat-moment-norm} one has $\|h_{ij}\|_m\le(|\mu_m|+1)|C|^{1/2}N^{-1/2}$. -/)
  (proof := /-- $C\ge0$ by \cref{lem:flat-nonneg}. -/)
  (latexEnv := "lemma")]
theorem HasRelativeMomentBounds.eLpNorm_le_div_sqrt [Fintype n] {C : ℝ}
    (h : HasRelativeMomentBounds H P μ) (hC : IsFlat (varianceMatrix H P) C)
    (hm : ∀ i j, Measurable fun ω ↦ H ω i j) {m : ℕ} (hm0 : m ≠ 0) (i j : n) :
    eLpNorm (fun ω ↦ H ω i j) m P ≤
      ENNReal.ofReal ((|μ m| + 1) * √|C| / √(Fintype.card n)) := by
  refine (h.eLpNorm_le_of_isFlat hC hm hm0 i j).trans_eq ?_
  rw [abs_of_nonneg (hC.nonneg i), Real.sqrt_div (hC.nonneg i), mul_div_assoc]

/-- Averages with the variances of one row as weights. -/
@[blueprint "lem:flat-average-norm"
  (title := /-- Averages with the variances as weights -/)
  (statement := /-- Let the variance matrix $s$ be flat with constant $C$, \cref{def:flat}, $r\ge1$ and $\|f_c\|_r\le\delta$ for all $c$. Then $\bigl\|\sum_cs_{ic}f_c\bigr\|_r\le C\delta$. -/)
  (proof := /-- Triangle inequality and \cref{lem:flat-row-sum}. The weights are non-negative by \cref{lem:variance-nonneg}. -/)
  (latexEnv := "lemma")]
theorem _root_.Matrix.IsFlat.eLpNorm_sum_mul_le [Fintype n] {C δ : ℝ}
    (hC : IsFlat (varianceMatrix H P) C)
    (i : n) {r : ℝ≥0∞} (hr : 1 ≤ r) (hδ : 0 ≤ δ) {f : n → Ω → ℂ}
    (hf : ∀ c, eLpNorm (f c) r P ≤ ENNReal.ofReal δ) :
    eLpNorm (fun ω ↦ ∑ c, varianceMatrix H P i c * f c ω) r P ≤ ENNReal.ofReal (C * δ) := by
  have h0 := varianceMatrix_nonneg H P i
  refine (eLpNorm_sum_le_ofReal hr (a := fun c ↦ varianceMatrix H P i c * δ)
    (fun c _ ↦ mul_nonneg (h0 c) hδ) fun c _ ↦ ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have h1 := eLpNorm_const_smul (varianceMatrix H P i c : ℂ) (f c) r P
    rw [ENNReal.ofReal_mul (h0 c)]
    refine h1.trans_le (mul_le_mul' ?_ (hf c))
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (h0 c)]
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hC.sum_le i) hδ

end RandomMatrix

end

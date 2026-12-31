/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Stieltjes.Basic

import Architect
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A lower bound for the mass of an interval

The imaginary part of the Stieltjes transform at `a + i η` bounds the mass of `[a - η, a + η]` from
above, see `measureReal_closedBall_le_mul_im_resolventTransform`. For a lower bound two heights are
needed: the mass outside `[a - R η, a + R η]` contributes at height `η` at most `2 / R` times the
imaginary part at height `R η`.

## Main statements

* `im_resolventTransform_le_measureReal_closedBall_add`: the bound with two heights.

## Tags

Stieltjes transform, mass of an interval
-/

public section

open Complex MeasureTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The kernel at height `η`, split at the distance `R η`. -/
@[blueprint "lem:poisson-two-heights"
  (title := /-- The Poisson kernel at two heights -/)
  (statement := /-- For $\eta>0$, $R\ge1$ and real $x$, $\frac\eta{x^2+\eta^2}\le\frac1\eta\mathbf 1(|x|\le R\eta)+\frac2R\frac{R\eta}{x^2+(R\eta)^2}$. -/)
  (proof := /-- If $|x|\le R\eta$, the left side is at most $1/\eta$. Otherwise $x^2+R^2\eta^2\le2x^2$. -/)
  (latexEnv := "lemma")]
private theorem div_sq_add_sq_le {a η R x : ℝ} (hη : 0 < η) (hR : 1 ≤ R) :
    η / ((x - a) ^ 2 + η ^ 2) ≤ (Metric.closedBall a (R * η)).indicator (fun _ ↦ η⁻¹) x +
      2 / R * (R * η / ((x - a) ^ 2 + (R * η) ^ 2)) := by
  have hR0 : 0 < R := by linarith
  by_cases h : x ∈ Metric.closedBall a (R * η)
  · rw [Set.indicator_of_mem h]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hη]
    nlinarith [sq_nonneg (x - a)]
  · rw [Set.indicator_of_notMem h, zero_add]
    have h' : R * η < |x - a| := by simpa [Real.dist_eq] using h
    have h₁ : (R * η) ^ 2 ≤ (x - a) ^ 2 := by
      rw [← sq_abs (x - a)]; exact pow_le_pow_left₀ (by positivity) h'.le 2
    rw [show 2 / R * (R * η / ((x - a) ^ 2 + (R * η) ^ 2)) = 2 * η / ((x - a) ^ 2 + (R * η) ^ 2) by
      field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg η]

/-- A lower bound for the mass of an interval of radius `R η` in terms of the imaginary part of the
Stieltjes transform at the heights `η` and `R η`. -/
@[blueprint "prop:stieltjes-mass-interval-lower"
  (title := /-- Mass of an interval, lower bound -/)
  (statement := /-- Let $\mu$ be finite, $\eta>0$ and $R\ge1$. Then $\operatorname{Im}m_\mu(a+\mathrm i\eta)\le\frac1\eta\mu([a-R\eta,a+R\eta])+\frac2R\operatorname{Im}m_\mu(a+\mathrm iR\eta)$. -/)
  (proof := /-- Integrate \cref{lem:poisson-two-heights}, with \cref{lem:stieltjes-im}. -/)
  (latexEnv := "proposition")]
theorem MeasureTheory.im_resolventTransform_le_measureReal_closedBall_add (a : ℝ) {η R : ℝ}
    (hη : 0 < η) (hR : 1 ≤ R) :
    (resolventTransform μ (⟨a, η⟩ : ℂ)).im ≤ μ.real (Metric.closedBall a (R * η)) / η +
      2 / R * (resolventTransform μ (⟨a, R * η⟩ : ℂ)).im := by
  have hi {u : ℝ} (hu : 0 < u) : Integrable (fun x ↦ u / ((x - a) ^ 2 + u ^ 2)) μ := by
    have h := (integrable_resolvent_of_im_ne_zero (μ := μ) (z := ⟨a, u⟩) hu.ne').im
    simpa only [RCLike.im_eq_complex_im, im_resolvent_real] using h
  have hind : Integrable ((Metric.closedBall a (R * η)).indicator fun _ ↦ η⁻¹) μ :=
    (integrable_const _).indicator Metric.isClosed_closedBall.measurableSet
  have hR0 : 0 < R := by linarith
  rw [im_resolventTransform, im_resolventTransform]
  refine (integral_mono (hi hη) (hind.add ((hi (by positivity : 0 < R * η)).const_mul (2 / R)))
    fun x ↦ div_sq_add_sq_le hη hR).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hind ((hi (by positivity)).const_mul _), integral_const_mul,
    integral_indicator_const _ Metric.isClosed_closedBall.measurableSet, smul_eq_mul,
    div_eq_mul_inv (μ.real _)]

end

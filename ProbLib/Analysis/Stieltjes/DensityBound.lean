/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import ProbLib.Analysis.Stieltjes.Basic

import Architect

/-!
# Lower bounds for the density and for the Stieltjes transform

If a measure on the line has density at least `ρ` on an interval, then the imaginary part of its
Stieltjes transform is at least `ρ / 2` above every point of the interval, near the real axis. The
end points of the interval are included.

## Main statements

* `MeasureTheory.half_le_im_resolventTransform`: the lower bound.

## Tags

Stieltjes transform, density, lower bound
-/

public section

open Complex Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {a b x ρ η : ℝ}

/-- **A lower bound for the density bounds the Stieltjes transform from below.** Suppose that `μ`
has density at least `ρ` on `[a, b]`, in the sense that it is at least `ρ` times Lebesgue measure
there. Above every point `x` of the interval the imaginary part of the transform is at least
`ρ / 2`, as long as the height is at most half the length of the interval. The best constant for
small heights is `π ρ` inside the interval and `π ρ / 2` at its end points. -/
@[blueprint "lem:stieltjes-density-lower"
  (title := /-- Lower bounds for the density and for the transform -/)
  (statement := /-- Let $\mu$ be a finite measure on $\mathbb R$ with $\mu\ge\rho\,dt$ on $[a,b]$, let $x\in[a,b]$ and $0<\eta\le\frac{b-a}2$. Then $\operatorname{Im}\int\frac{\mu(dt)}{t-x-i\eta}\ge\frac\rho2$. -/)
  (proof := /-- The intersection of $[x-\eta,x+\eta]$ with $[a,b]$ has length at least $\eta$. On the first interval $\operatorname{Im}(t-x-i\eta)^{-1}\ge\frac1{2\eta}$. -/)
  (latexEnv := "lemma")]
theorem half_le_im_resolventTransform (h : ENNReal.ofReal ρ • volume.restrict (Icc a b) ≤ μ)
    (hx : x ∈ Icc a b) (hη : 0 < η) (hηab : η ≤ (b - a) / 2) :
    ρ / 2 ≤ (resolventTransform μ (x + η * I)).im := by
  have h1 := measureReal_closedBall_le_mul_im_resolventTransform (μ := μ) x hη
  have key (c : ℝ) (hc : Icc c (c + η) ⊆ Icc a b) (hc' : Icc c (c + η) ⊆ Metric.closedBall x η) :
      ρ * η ≤ μ.real (Metric.closedBall x η) := by
    have h2 : ENNReal.ofReal (ρ * η) ≤ μ (Metric.closedBall x η) := by
      calc ENNReal.ofReal (ρ * η) = ENNReal.ofReal ρ * volume (Icc c (c + η)) := by
            rw [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_mul' hη.le]
        _ = (ENNReal.ofReal ρ • volume.restrict (Icc a b)) (Icc c (c + η)) := by
            rw [smul_apply, Measure.restrict_apply measurableSet_Icc,
              inter_eq_left.2 hc, smul_eq_mul]
        _ ≤ _ := (h _).trans (measure_mono hc')
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h2
  have h3 : ρ * η ≤ μ.real (Metric.closedBall x η) := by
    rcases le_total x ((a + b) / 2) with hxm | hxm
    · refine key x (Icc_subset_Icc hx.1 (by linarith)) ?_
      rw [Real.closedBall_eq_Icc]
      exact Icc_subset_Icc (by linarith) le_rfl
    · refine key (x - η) (Icc_subset_Icc (by linarith) (by linarith [hx.2])) ?_
      rw [Real.closedBall_eq_Icc]
      exact Icc_subset_Icc le_rfl (by linarith)
  nlinarith

end MeasureTheory

end

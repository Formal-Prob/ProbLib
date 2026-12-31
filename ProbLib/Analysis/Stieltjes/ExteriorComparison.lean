/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Architect
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Exterior Stieltjes transforms

The transform `∫ 1 / (x - y) dμ(y)` at a point `x` to the right of the support is a smooth convex
function of `x`. This file computes its derivative and compares its values.

## Main statements

* `MeasureTheory.hasDerivAt_integral_one_div_sub` is the derivative of the transform.
* `MeasureTheory.add_mul_integral_one_div_sub_le`: a critical point of `w ↦ w + t ∫ 1 / (w - y)` is a
  minimum.

## Tags

Stieltjes transform
-/

public section

open Filter Set Topology

namespace MeasureTheory

/-! ### Calculus outside the support -/

section Exterior

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {b x t : ℝ}

/-- To the right of the support, `y ↦ 1 / (x - y)` is integrable. -/
-- leanbrowse: supporting = exterior calculus
@[blueprint "lem:exterior-integrable"
  (title := /-- Exterior reciprocal -/)
  (statement := /-- For a finite measure carried by $(-\infty,b]$ and $x>b$, $(x-y)^{-1}$ is integrable. -/)
  (proof := /-- Bound the reciprocal by $(x-b)^{-1}$. -/)
  (latexEnv := "lemma")]
theorem integrable_one_div_sub (hb : ∀ᵐ y ∂μ, y ≤ b) (hx : b < x) :
    Integrable (fun y ↦ 1 / (x - y)) μ := by
  refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (1 / (x - b)) ?_
  filter_upwards [hb] with y hy
  rw [Real.norm_of_nonneg (one_div_nonneg.2 (sub_nonneg.2 (hy.trans hx.le)))]
  exact one_div_le_one_div_of_le (sub_pos.2 hx) (sub_le_sub_left hy x)

/-- A bound for `1 / (w - y) ^ 2`, uniform for `w` near `x`. -/
@[blueprint "lem:exterior-domination"
  (title := /-- Local domination -/)
  (statement := /-- If $y\le b<x$ and $w>(x+b)/2$, then $(w-y)^{-2}\le((x-b)/2)^{-2}$. -/)
  (proof := /-- Compare the two positive denominators. -/)
  (latexEnv := "lemma")]
private theorem norm_one_div_sub_sq_le {w y : ℝ} (hy : y ≤ b) (hx : b < x) (hw : (x + b) / 2 < w) :
    ‖1 / (w - y) ^ 2‖ ≤ 1 / ((x - b) / 2) ^ 2 := by
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (pow_pos (half_pos (sub_pos.2 hx)) 2)
    (pow_le_pow_left₀ (half_pos (sub_pos.2 hx)).le (by linarith) 2)

/-- The derivative of the transform to the right of the support. The integral in it is finite. -/
-- leanbrowse: supporting = exterior calculus
@[blueprint "lem:exterior-deriv"
  (title := /-- Derivative of the exterior integral -/)
  (statement := /-- For a finite measure carried by $(-\infty,b]$ and $x>b$, $I_2(x)$ is finite and $I_1'(x)=-I_2(x)$ where $I_j(x)=\int(x-y)^{-j}\,d\mu(y)$. -/)
  (proof := /-- Differentiate under the integral using \cref{lem:exterior-integrable,lem:exterior-domination}. -/)
  (latexEnv := "lemma")]
theorem hasDerivAt_integral_one_div_sub (hb : ∀ᵐ y ∂μ, y ≤ b) (hx : b < x) :
    Integrable (fun y ↦ 1 / (x - y) ^ 2) μ ∧
    HasDerivAt (fun w ↦ ∫ y, 1 / (w - y) ∂μ) (-(∫ y, 1 / (x - y) ^ 2 ∂μ)) x := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun w y ↦ 1 / (w - y)) (F' := fun w y ↦ -(1 / (w - y) ^ 2))
    (bound := fun _ ↦ 1 / ((x - b) / 2) ^ 2)
    (lt_mem_nhds (by linarith : (x + b) / 2 < x))
    (.of_forall fun w ↦ Measurable.aestronglyMeasurable (by fun_prop))
    (integrable_one_div_sub hb hx) (Measurable.aestronglyMeasurable (by fun_prop))
    (hb.mono fun y hy w hw ↦ by rw [norm_neg]; exact norm_one_div_sub_sq_le hy hx hw)
    (integrable_const _) (hb.mono fun y hy w (hw : (x + b) / 2 < w) ↦ by
      simpa only [one_div, neg_div, Pi.inv_def] using
        ((hasDerivAt_id' w).sub_const y).inv (by dsimp; linarith))
  exact ⟨h.1.neg.congr (.of_forall fun _ ↦ neg_neg _),
    by simpa only [integral_neg] using h.2⟩

/-- The integral of `1 / (w - y) ^ 2` is continuous in `w` to the right of the support. -/
-- leanbrowse: supporting = exterior calculus
@[blueprint "lem:exterior-continuous"
  (title := /-- Continuity of the second moment -/)
  (statement := /-- For a finite measure carried by $(-\infty,b]$, $I_2$ is continuous on $(b,\infty)$. -/)
  (proof := /-- Use dominated convergence with \cref{lem:exterior-domination}. -/)
  (latexEnv := "lemma")]
theorem continuousOn_integral_one_div_sub_sq (hb : ∀ᵐ y ∂μ, y ≤ b) :
    ContinuousOn (fun w ↦ ∫ y, 1 / (w - y) ^ 2 ∂μ) (Ioi b) := by
  intro x hx
  have hx' : b < x := hx
  apply ContinuousAt.continuousWithinAt
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1 / ((x - b) / 2) ^ 2)
    (.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop)) ?_ (integrable_const _) ?_
  · filter_upwards [lt_mem_nhds (by linarith : (x + b) / 2 < x)] with w hw
    exact hb.mono fun y hy ↦ norm_one_div_sub_sq_le hy hx hw
  · filter_upwards [hb] with y hy
    exact (continuousAt_const.div ((continuousAt_id.sub continuousAt_const).pow 2)
      (pow_ne_zero 2 (sub_pos.2 (hy.trans_lt hx')).ne'))

/-- The integral of an almost everywhere positive function is positive. -/
-- leanbrowse: supporting = exterior calculus
@[blueprint "lem:exterior-positive"
  (title := /-- Strict positivity -/)
  (statement := /-- An integrable real function positive almost everywhere under a nonzero measure has positive integral. -/)
  (proof := /-- The support has positive measure. -/)
  (latexEnv := "lemma")]
theorem integral_pos_of_ae_pos {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [NeZero ν] {f : α → ℝ} (hi : Integrable f ν)
    (hp : ∀ᵐ y ∂ν, 0 < f y) : 0 < ∫ y, f y ∂ν := by
  refine (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h ↦ h.le) hi).2
    (pos_iff_ne_zero.2 fun h ↦ ?_)
  obtain ⟨y, hy, hy'⟩ := (hp.and (measure_eq_zero_iff_ae_notMem.mp h)).exists
  exact hy' hy.ne'

/-- The integral of `1 / (w - y) ^ 2` is strictly decreasing in `w` to the right of the support. -/
-- leanbrowse: supporting = exterior calculus
@[blueprint "lem:exterior-decreasing"
  (title := /-- Strict decrease -/)
  (statement := /-- For a nonzero finite measure carried by $(-\infty,b]$, $I_2$ is strictly decreasing on $(b,\infty)$. -/)
  (proof := /-- Apply \cref{lem:exterior-positive} to the difference of two integrands from \cref{lem:exterior-deriv}. -/)
  (latexEnv := "lemma")]
theorem strictAntiOn_integral_one_div_sub_sq [NeZero μ] (hb : ∀ᵐ y ∂μ, y ≤ b) :
    StrictAntiOn (fun w ↦ ∫ y, 1 / (w - y) ^ 2 ∂μ) (Ioi b) := by
  intro x hx w hw hxw
  have hi := (hasDerivAt_integral_one_div_sub hb hx).1
  have hj := (hasDerivAt_integral_one_div_sub hb hw).1
  rw [← sub_pos, ← integral_sub hi hj]
  refine integral_pos_of_ae_pos (hi.sub hj) ?_
  filter_upwards [hb] with y hy
  have hxy := sub_pos.2 (hy.trans_lt (show b < x from hx))
  exact sub_pos.2 (one_div_lt_one_div_of_lt (pow_pos hxy 2)
    (pow_lt_pow_left₀ (sub_lt_sub_right hxw y) hxy.le two_ne_zero))

/-- A critical point of `w ↦ w + t ∫ 1 / (w - y)` to the right of the support is a minimum. -/
-- leanbrowse: supporting = exterior calculus
@[blueprint "lem:exterior-minimum"
  (title := /-- Minimum property -/)
  (statement := /-- For a finite measure carried by $(-\infty,b]$, $x>b$, $t>0$ and $tI_2(x)=1$, the function $w+tI_1(w)$ is minimised at $x$ on $(b,\infty)$. -/)
  (proof := /-- Integrate $1/(x-y)-(w-x)/(x-y)^2\le1/(w-y)$ using \cref{lem:exterior-integrable,lem:exterior-deriv}. -/)
  (latexEnv := "lemma")]
theorem add_mul_integral_one_div_sub_le (hb : ∀ᵐ y ∂μ, y ≤ b) (hx : b < x) (ht : 0 < t)
    (hcrit : t * (∫ y, 1 / (x - y) ^ 2 ∂μ) = 1) (w : ℝ) (hw : b < w) :
    x + t * (∫ y, 1 / (x - y) ∂μ) ≤ w + t * (∫ y, 1 / (w - y) ∂μ) := by
  have hi := integrable_one_div_sub hb hx
  have hj := (hasDerivAt_integral_one_div_sub hb hx).1.const_mul (w - x)
  have h : (∫ y, 1 / (x - y) - (w - x) * (1 / (x - y) ^ 2) ∂μ) ≤
      ∫ y, 1 / (w - y) ∂μ := by
    refine integral_mono_ae (hi.sub hj) (integrable_one_div_sub hb hw) ?_
    filter_upwards [hb] with y hy
    have := sub_pos.2 (hy.trans_lt hx)
    have := sub_pos.2 (hy.trans_lt hw)
    field_simp
    nlinarith [sq_nonneg (w - x)]
  rw [integral_sub hi hj, integral_const_mul] at h
  linarith [mul_le_mul_of_nonneg_left h ht.le, congrArg (fun a ↦ (w - x) * a) hcrit]

end Exterior

end MeasureTheory

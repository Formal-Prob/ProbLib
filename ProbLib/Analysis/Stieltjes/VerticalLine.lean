/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import ProbLib.Analysis.Stieltjes.Basic

import Architect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The distribution function from the Stieltjes transform on a vertical line

Let `μ` be a finite measure on `ℝ` with Stieltjes transform `m(z) = ∫ (x - z)⁻¹ dμ(x)`, and let `E`
be a real number. The function `y ↦ Re m(E + iy)` is integrable on `[0, R]`, although it need not be
bounded near `0`, and

`μ(-∞, E) + μ{E} / 2 = μ(ℝ) / 2 - π⁻¹ lim_{R → ∞} ∫₀ᴿ Re m(E + iy) dy`.

So the distribution function at `E` is determined by the transform on the line `Re z = E`. The
integral over `[0, ∞)` need not converge absolutely, hence the limit.

## Main statements

* `MeasureTheory.intervalIntegrable_re_resolventTransform_vertical`: integrability up to the axis.
* `MeasureTheory.intervalIntegral_re_resolventTransform_vertical`: the integral over `[0, R]`.
* `MeasureTheory.tendsto_intervalIntegral_re_resolventTransform_vertical`: its limit as `R → ∞`.
* `MeasureTheory.tendsto_sub_intervalIntegral_re_resolventTransform_vertical`: the formula for the
  distribution function.

## Tags

Stieltjes transform, distribution function, counting function
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace MeasureTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- The real part of the kernel on a vertical line. For `y = 0` and `t = E` both sides are zero. -/
@[blueprint "lem:stieltjes-kernel-re-vertical"
  (title := /-- Real part of the kernel on a vertical line -/)
  (statement := /-- For $E,t,y\in\mathbb R$, $\operatorname{Re}(t-E-iy)^{-1}=\frac{t-E}{(t-E)^2+y^2}$, with $0^{-1}=0$. -/)
  (proof := /-- Take the real part in \cref{lem:stieltjes-kernel}. -/)
  (latexEnv := "lemma")]
private theorem re_resolvent_vertical (E t y : ℝ) :
    (resolvent (R := ℝ) ((E : ℂ) + y * I) t).re = (t - E) / ((t - E) ^ 2 + y ^ 2) := by
  rw [resolvent_real_eq_inv, inv_re, normSq_apply]
  simp [sq]

/-- The integral of the real part of the kernel over a vertical segment. -/
@[blueprint "lem:conjugate-poisson-interval"
  (title := /-- Vertical integral of the kernel -/)
  (statement := /-- For $s,R\in\mathbb R$ the function $y\mapsto\frac s{s^2+y^2}$ is integrable on $[0,R]$ with integral $\arctan(R/s)$, where $R/0=0$. -/)
  (proof := /-- For $s=0$ both sides are zero. For $s\ne0$ the function is continuous with primitive $\arctan(y/s)$. -/)
  (latexEnv := "lemma")]
private theorem intervalIntegral_div_sq_add_sq (s R : ℝ) :
    IntervalIntegrable (fun y ↦ s / (s ^ 2 + y ^ 2)) volume 0 R ∧
      ∫ y in 0..R, s / (s ^ 2 + y ^ 2) = Real.arctan (R / s) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have hc : Continuous fun y : ℝ ↦ s / (s ^ 2 + y ^ 2) :=
    continuous_const.div (by fun_prop) fun y ↦ by positivity
  refine ⟨hc.intervalIntegrable _ _, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ Real.arctan (y / s))
    (fun y _ ↦ ?_) (hc.intervalIntegrable _ _)]
  · simp
  · refine ((hasDerivAt_id y).div_const s).arctan.congr_deriv ?_
    simp only [id]
    field_simp

/-- The real part of the kernel is integrable for the product of `μ` with Lebesgue measure on
`[0, R]`. -/
@[blueprint "lem:stieltjes-vertical-integrable"
  (title := /-- Integrability in both variables -/)
  (statement := /-- For a finite measure $\mu$ on $\mathbb R$, $E\in\mathbb R$ and $R\ge0$ the function $(t,y)\mapsto\frac{t-E}{(t-E)^2+y^2}$ is integrable on $\mathbb R\times(0,R]$ for $\mu\otimes dy$. -/)
  (proof := /-- For fixed $t$ the function has constant sign, so by \cref{lem:conjugate-poisson-interval} the integral of its absolute value over $y$ is $|\arctan\frac R{t-E}|\le\frac\pi2$. -/)
  (latexEnv := "lemma")]
private theorem integrable_prod_vertical (E : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Integrable (fun p : ℝ × ℝ ↦ (p.1 - E) / ((p.1 - E) ^ 2 + p.2 ^ 2))
      (μ.prod (volume.restrict (Ioc 0 R))) := by
  have hm : Measurable fun p : ℝ × ℝ ↦ (p.1 - E) / ((p.1 - E) ^ 2 + p.2 ^ 2) := by fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨.of_forall fun t ↦ ?_, ?_⟩
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).1
      (intervalIntegral_div_sq_add_sq (t - E) R).1
  · refine .of_bound hm.norm.aestronglyMeasurable.integral_prod_right' (π / 2)
      (.of_forall fun t ↦ ?_)
    have h (y : ℝ) : ‖(t - E) / ((t - E) ^ 2 + y ^ 2)‖ = |t - E| / (|t - E| ^ 2 + y ^ 2) := by
      rw [Real.norm_eq_abs, abs_div, sq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (t - E) ^ 2 + y ^ 2)]
    simp only [h]
    rw [← intervalIntegral.integral_of_le hR, (intervalIntegral_div_sq_add_sq _ R).2,
      Real.norm_eq_abs]
    exact abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩

/-- The real part of the transform is the integral of the real part of the kernel. -/
@[blueprint "lem:stieltjes-re-vertical"
  (title := /-- Real part on a vertical line -/)
  (statement := /-- For a finite measure $\mu$ on $\mathbb R$, $E\in\mathbb R$ and $y\ne0$, $\operatorname{Re}m_\mu(E+iy)=\int\frac{t-E}{(t-E)^2+y^2}\,\mu(dt)$. -/)
  (proof := /-- The kernel is integrable by \cref{lem:stieltjes-integrable}. Take real parts and use \cref{lem:stieltjes-kernel-re-vertical}. -/)
  (latexEnv := "lemma")]
private theorem re_resolventTransform_vertical (E : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (resolventTransform μ (E + y * I)).re = ∫ t, (t - E) / ((t - E) ^ 2 + y ^ 2) ∂μ := by
  rw [resolventTransform_apply, ← reCLM_apply, ← reCLM.integral_comp_comm
    (integrable_resolvent_of_im_ne_zero (by simpa using hy))]
  exact integral_congr_ae (.of_forall fun t ↦ re_resolvent_vertical E t y)

/-- The real part of the transform of a finite measure is integrable on vertical segments that end
on the real axis. -/
@[blueprint "lem:stieltjes-re-vertical-integrable"
  (title := /-- Integrability up to the real axis -/)
  (statement := /-- For a finite measure $\mu$ on $\mathbb R$, $E\in\mathbb R$ and $R\ge0$ the function $y\mapsto\operatorname{Re}m_\mu(E+iy)$ is integrable on $[0,R]$. -/)
  (proof := /-- Combine \cref{lem:stieltjes-vertical-integrable,lem:stieltjes-re-vertical} with Fubini's theorem. -/)
  (latexEnv := "lemma")]
theorem intervalIntegrable_re_resolventTransform_vertical (E : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun y : ℝ ↦ (resolventTransform μ (E + y * I)).re) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  refine (integrable_prod_vertical (μ := μ) E hR).integral_prod_right.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact (re_resolventTransform_vertical E hy.1.ne').symm

/-- Integrating the real part of the transform over a vertical segment gives an integral of
arctangents. For `t = E` the integrand on the right is zero. -/
@[blueprint "lem:stieltjes-vertical"
  (title := /-- Vertical segments -/)
  (statement := /-- For a finite measure $\mu$ on $\mathbb R$, $E\in\mathbb R$ and $R\ge0$, $\int_0^R\operatorname{Re}m_\mu(E+iy)\,dy=\int\arctan\frac R{t-E}\,\mu(dt)$, where the integrand on the right is $0$ for $t=E$. -/)
  (proof := /-- Insert \cref{lem:stieltjes-re-vertical}, exchange the integrals by \cref{lem:stieltjes-vertical-integrable}, and use \cref{lem:conjugate-poisson-interval}. -/)
  (latexEnv := "lemma")]
theorem intervalIntegral_re_resolventTransform_vertical (E : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ y in 0..R, (resolventTransform μ (E + y * I)).re = ∫ t, Real.arctan (R / (t - E)) ∂μ := by
  rw [intervalIntegral.integral_of_le hR,
    setIntegral_congr_fun measurableSet_Ioc fun y (hy : y ∈ Ioc 0 R) ↦
      re_resolventTransform_vertical (μ := μ) E hy.1.ne',
    ← integral_integral_swap (f := fun t y ↦ (t - E) / ((t - E) ^ 2 + y ^ 2))
      (integrable_prod_vertical E hR)]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [← intervalIntegral.integral_of_le hR, (intervalIntegral_div_sq_add_sq _ R).2]

/-- **The integral of `Re m` over a vertical half-line** compares the masses on the two sides. -/
@[blueprint "prop:stieltjes-vertical-limit"
  (title := /-- Integral over a vertical half-line -/)
  (statement := /-- For a finite measure $\mu$ on $\mathbb R$ and $E\in\mathbb R$, $\int_0^R\operatorname{Re}m_\mu(E+iy)\,dy\to\frac\pi2\bigl(\mu((E,\infty))-\mu((-\infty,E))\bigr)$ as $R\to\infty$. -/)
  (proof := /-- By \cref{lem:stieltjes-vertical} the left side is $\int\arctan\frac R{t-E}\,\mu(dt)$. The integrand is bounded by $\frac\pi2$ and tends to $\frac\pi2$ for $t>E$, to $-\frac\pi2$ for $t<E$, and is $0$ for $t=E$. Apply dominated convergence. -/)
  (latexEnv := "proposition")]
theorem tendsto_intervalIntegral_re_resolventTransform_vertical (E : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ y in 0..R, (resolventTransform μ (E + y * I)).re) atTop
      (𝓝 (π / 2 * (μ.real (Ioi E) - μ.real (Iio E)))) := by
  let φ : ℝ → ℝ := fun t ↦ (Ioi E).indicator (fun _ ↦ π / 2) t - (Iio E).indicator (fun _ ↦ π / 2) t
  have hφ : ∫ t, φ t ∂μ = π / 2 * (μ.real (Ioi E) - μ.real (Iio E)) := by
    simp only [φ]
    rw [integral_sub ((integrable_const _).indicator measurableSet_Ioi)
      ((integrable_const _).indicator measurableSet_Iio),
      integral_indicator_const _ measurableSet_Ioi, integral_indicator_const _ measurableSet_Iio,
      smul_eq_mul, smul_eq_mul]
    ring
  rw [← hφ]
  have h : Tendsto (fun R : ℝ ↦ ∫ t, Real.arctan (R / (t - E)) ∂μ) atTop (𝓝 (∫ t, φ t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ π / 2)
      (.of_forall fun R ↦ (Measurable.aestronglyMeasurable (by fun_prop)))
      (.of_forall fun R ↦ .of_forall fun t ↦
        abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
      (integrable_const _) (.of_forall fun t ↦ ?_)
    rcases lt_trichotomy t E with ht | rfl | ht
    · simpa [φ, ht, ht.le, Function.comp_def] using (tendsto_nhds_of_tendsto_nhdsWithin
        Real.tendsto_arctan_atBot).comp (tendsto_id.atTop_div_const_of_neg (sub_neg.2 ht))
    · simp [φ]
    · simpa [φ, ht, ht.le, Function.comp_def] using (tendsto_nhds_of_tendsto_nhdsWithin
        Real.tendsto_arctan_atTop).comp (tendsto_id.atTop_div_const (sub_pos.2 ht))
  exact h.congr' ((eventually_ge_atTop 0).mono fun R hR ↦
    (intervalIntegral_re_resolventTransform_vertical E hR).symm)

/-- **The distribution function from the transform on a vertical line.** An atom at `E` counts with
weight one half. -/
@[blueprint "thm:stieltjes-distribution-function"
  (title := /-- Distribution function from one vertical line -/)
  (statement := /-- Let $\mu$ be a finite measure on $\mathbb R$ and $E\in\mathbb R$. Then $\mu((-\infty,E))+\frac12\mu(\{E\})=\frac12\mu(\mathbb R)-\frac1\pi\lim_{R\to\infty}\int_0^R\operatorname{Re}m_\mu(E+iy)\,dy$. -/)
  (proof := /-- Insert $\mu((E,\infty))=\mu(\mathbb R)-\mu((-\infty,E))-\mu(\{E\})$ in \cref{prop:stieltjes-vertical-limit}. -/)
  (latexEnv := "theorem")]
theorem tendsto_sub_intervalIntegral_re_resolventTransform_vertical (E : ℝ) :
    Tendsto (fun R : ℝ ↦ μ.real univ / 2 -
      π⁻¹ * ∫ y in 0..R, (resolventTransform μ (E + y * I)).re) atTop
      (𝓝 (μ.real (Iio E) + μ.real {E} / 2)) := by
  have h1 : μ.real univ = μ.real (Iio E) + μ.real {E} + μ.real (Ioi E) := by
    rw [← measureReal_union (by simp) (measurableSet_singleton E), Iio_union_right,
      ← measureReal_union (by simp [disjoint_left]) measurableSet_Ioi, Iic_union_Ioi]
  convert ((tendsto_intervalIntegral_re_resolventTransform_vertical (μ := μ) E).const_mul
    π⁻¹).const_sub (μ.real univ / 2) using 2
  rw [h1]
  field_simp
  ring

end MeasureTheory

end

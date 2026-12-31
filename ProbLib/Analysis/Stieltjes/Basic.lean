/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ResolventTransform

import Architect
import Mathlib.Analysis.Analytic.Within
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The Stieltjes transform of a measure on the real line

The Stieltjes transform of a measure `μ` on `ℝ` is Mathlib's `MeasureTheory.resolventTransform`,

`resolventTransform μ z = ∫ x, (x - z)⁻¹ ∂μ`, for `z : ℂ`.

For a finite measure this sign gives `Im m(z) ≥ 0` in the upper half-plane and
`iη m(iη) → -μ(ℝ)` along the imaginary axis as `η → +∞`.

If `(x - z)⁻¹` is not integrable then `resolventTransform μ z = 0`. For a finite measure and
`z` off the real axis this does not happen.

## Main statements

* `MeasureTheory.norm_resolventTransform_le`: the bound `μ(ℝ) / |Im z|`.
* `MeasureTheory.im_resolventTransform`: the imaginary part is a Poisson integral.
* `MeasureTheory.im_resolventTransform_pos`: it is positive on the upper half-plane.
* `MeasureTheory.monotoneOn_mul_im_resolventTransform`: `η ↦ η Im m(E + iη)` is monotone.
* `MeasureTheory.measureReal_closedBall_le_mul_im_resolventTransform`: mass at scale `η` is bounded
  by the imaginary part at height `η`.
* `MeasureTheory.tendsto_mul_I_mul_resolventTransform`: `iη m(iη) → -μ(ℝ)` as `η → ∞`.
* `MeasureTheory.resolventTransform_map_affine`: affine changes of variable.

## References

* [G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*]
  [anderson_guionnet_zeitouni2010], section 2.4.1

## Sources

Adapted from TauCeti, commit 5d07c80, files `Basic.lean`, `Atoms.lean` and
`WeakConvergence.lean` in `TauCeti/MeasureTheory/Measure/ResolventTransform/`;
modified by the ProbLib contributors. Large parts come from the first two files, the tail bound from
the third.

## Tags

Stieltjes transform, resolvent transform, Poisson kernel
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal

namespace Complex

/-- The kernel of the Stieltjes transform is `(x - z)⁻¹`. -/
-- leanbrowse: supporting = kernel
@[blueprint "lem:stieltjes-kernel"
  (title := /-- Kernel of the Stieltjes transform -/)
  (statement := /-- For $z\in\mathbb C$ and $x\in\mathbb R$ the resolvent of $x$ at $z$ is $(x-z)^{-1}$. -/)
  (proof := /-- This is the definition of the resolvent in a field. -/)
  (latexEnv := "lemma")]
theorem resolvent_real_eq_inv (z : ℂ) (x : ℝ) : resolvent (R := ℝ) z x = ((x : ℂ) - z)⁻¹ := by
  rw [resolvent, Ring.inverse_eq_inv', coe_algebraMap]

/-- The imaginary part of the kernel is the Poisson kernel up to the factor `π`. -/
-- leanbrowse: supporting = kernel
@[blueprint "lem:stieltjes-kernel-im"
  (title := /-- Imaginary part of the kernel -/)
  (statement := /-- For $x\in\mathbb R$, $\operatorname{Im}(x-z)^{-1}=\operatorname{Im}z/((x-\operatorname{Re}z)^2+(\operatorname{Im}z)^2)$. -/)
  (proof := /-- Compute the imaginary part of the inverse in \cref{lem:stieltjes-kernel}. -/)
  (latexEnv := "lemma")]
theorem im_resolvent_real (z : ℂ) (x : ℝ) :
    (resolvent z x).im = z.im / ((x - z.re) ^ 2 + z.im ^ 2) := by
  simp [resolvent_real_eq_inv, Complex.inv_im, Complex.normSq_apply, sq]

/-- The kernel is bounded by the inverse distance to the real axis. -/
-- leanbrowse: supporting = kernel
@[blueprint "lem:stieltjes-kernel-bound"
  (title := /-- Bound for the kernel -/)
  (statement := /-- If $\operatorname{Im}z\ne0$ then $|x-z|^{-1}\le|\operatorname{Im}z|^{-1}$ for every $x\in\mathbb R$. -/)
  (proof := /-- The imaginary part of $x-z$ is at most its modulus; use \cref{lem:stieltjes-kernel}. -/)
  (latexEnv := "lemma")]
theorem norm_resolvent_real_le {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) :
    ‖resolvent z x‖ ≤ |z.im|⁻¹ := by
  rw [resolvent_real_eq_inv, norm_inv]
  apply inv_anti₀ (abs_pos.mpr hz)
  simpa using abs_im_le_norm ((x : ℂ) - z)

/-- Real numbers differ from numbers off the real axis. -/
-- leanbrowse: supporting = kernel
@[blueprint "lem:real-sub-ne-zero"
  (title := /-- Non-vanishing denominator -/)
  (statement := /-- If $\operatorname{Im}z\ne0$ then $x-z\ne0$ for every $x\in\mathbb R$. -/)
  (proof := /-- Compare imaginary parts. -/)
  (latexEnv := "lemma")]
theorem ofReal_sub_ne_zero {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) : (x : ℂ) - z ≠ 0 :=
  fun h ↦ hz (by simpa using congrArg Complex.im h)

/-- Off the real axis the kernel is continuous in the real variable. -/
-- leanbrowse: supporting = kernel
@[blueprint "lem:stieltjes-kernel-continuous"
  (title := /-- Continuity of the kernel -/)
  (statement := /-- If $\operatorname{Im}z\ne0$ then $x\mapsto(x-z)^{-1}$ is continuous on $\mathbb R$. -/)
  (proof := /-- The denominator does not vanish by \cref{lem:real-sub-ne-zero}; use \cref{lem:stieltjes-kernel}. -/)
  (latexEnv := "lemma")]
theorem continuous_resolvent_real {z : ℂ} (hz : z.im ≠ 0) :
    Continuous (resolvent (R := ℝ) z) := by
  rw [show resolvent (R := ℝ) z = fun x : ℝ ↦ ((x : ℂ) - z)⁻¹ from
    funext (resolvent_real_eq_inv z)]
  exact Continuous.inv₀ (by fun_prop) (ofReal_sub_ne_zero hz)

end Complex

namespace MeasureTheory

variable {μ ν : Measure ℝ}

/-- The Stieltjes transform is the integral of `(x - z)⁻¹`. -/
@[blueprint "lem:stieltjes-apply"
  (title := /-- Stieltjes transform -/)
  (statement := /-- The Stieltjes transform of a measure $\mu$ on $\mathbb R$ is $m_\mu(z)=\int(x-z)^{-1}\,\mu(dx)$. -/)
  (proof := /-- Insert \cref{lem:stieltjes-kernel} in the definition. -/)
  (latexEnv := "lemma")]
theorem resolventTransform_eq_integral_inv (μ : Measure ℝ) (z : ℂ) :
    resolventTransform μ z = ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂μ := by
  simp only [resolventTransform_apply, resolvent_real_eq_inv]

/-- Conjugating the spectral parameter conjugates the Stieltjes transform. -/
@[blueprint "lem:stieltjes-conj"
  (title := /-- Conjugation -/)
  (statement := /-- For every measure $\mu$ on $\mathbb R$ and $z\in\mathbb C$, $m_\mu(\bar z)=\overline{m_\mu(z)}$. -/)
  (proof := /-- The integral in \cref{lem:stieltjes-apply} commutes with conjugation. -/)
  (latexEnv := "lemma"), simp]
theorem resolventTransform_conj (μ : Measure ℝ) (z : ℂ) :
    resolventTransform μ (conj z) = conj (resolventTransform μ z) := by
  simp only [resolventTransform_eq_integral_inv, ← integral_conj]
  simp

/-- The Stieltjes transform is homogeneous in the measure. -/
@[blueprint "lem:stieltjes-smul"
  (title := /-- Scaling of the measure -/)
  (statement := /-- For $c\in[0,\infty]$, $m_{c\mu}(z)=c\,m_\mu(z)$, where $\infty$ is read as $0$ on the right. -/)
  (proof := /-- The integral is homogeneous in the measure. -/)
  (latexEnv := "lemma"), simp]
theorem resolventTransform_smul_measure (c : ℝ≥0∞) (μ : Measure ℝ) (z : ℂ) :
    resolventTransform (c • μ) z = c.toReal * resolventTransform μ z := by
  simp [resolventTransform_apply, integral_smul_measure]

section Affine

/-- The Stieltjes transform of the image of a measure under a real affine map. -/
@[blueprint "lem:stieltjes-affine"
  (title := /-- Affine change of variable -/)
  (statement := /-- Let $b\ne0$ and let $\mu'$ be the image of a measure $\mu$ under $x\mapsto a+bx$. Then $m_{\mu'}(z)=b^{-1}m_\mu((z-a)/b)$ for every $z\in\mathbb C$. -/)
  (proof := /-- Change variables in \cref{lem:stieltjes-apply} and use $a+bx-z=b(x-(z-a)/b)$. -/)
  (latexEnv := "lemma")]
theorem resolventTransform_map_affine (μ : Measure ℝ) (a : ℝ) {b : ℝ} (hb : b ≠ 0) (z : ℂ) :
    resolventTransform (μ.map fun x ↦ a + b * x) z =
      (b : ℂ)⁻¹ * resolventTransform μ ((z - a) / b) := by
  let e : ℝ ≃ᵐ ℝ :=
    ((Homeomorph.mulLeft₀ b hb).trans (Homeomorph.addRight a)).toMeasurableEquiv
  have he : (fun x : ℝ ↦ a + b * x) = e := by
    ext x
    simp [e, Homeomorph.coe_mulLeft₀, add_comm]
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  rw [resolventTransform_eq_integral_inv, he, integral_map_equiv, ← he,
    resolventTransform_eq_integral_inv, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← mul_inv]
  congr 1
  push_cast
  field_simp
  ring

/-- Reflecting the measure reflects the transform. -/
-- leanbrowse: supporting = reflection of a measure
@[blueprint "lem:stieltjes-reflection"
  (title := /-- The transform of a reflected measure -/)
  (statement := /-- Let $\mu'$ be the image of $\mu$ under $x\mapsto-x$. Then $m_{\mu'}(z)=-m_\mu(-z)$. -/)
  (proof := /-- This is \cref{lem:stieltjes-affine} with $a=0$ and $b=-1$. -/)
  (latexEnv := "lemma")]
theorem resolventTransform_map_neg (μ : Measure ℝ) (z : ℂ) :
    resolventTransform (μ.map fun x ↦ -x) z = -resolventTransform μ (-z) := by
  simpa [div_neg, neg_inv] using resolventTransform_map_affine μ 0 (b := -1) (by simp) z

end Affine

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [IsFiniteMeasure μ] in
/-- A point off the real axis is not in the support of a measure on the line. -/
@[blueprint "lem:stieltjes-off-support"
  (title := /-- Nonreal points lie outside the support -/)
  (statement := /-- For a measure on $\mathbb R$, the image of its support in $\mathbb C$ contains no nonreal point. -/)
  (proof := /-- The inclusion has zero imaginary part. -/)
  (latexEnv := "lemma")]
private theorem notMem_algebraMap_image_support {z : ℂ} (hz : z.im ≠ 0) :
    z ∉ algebraMap ℝ ℂ '' μ.support := by
  rintro ⟨x, -, rfl⟩
  exact hz (ofReal_im x)

/-- For a finite measure the kernel is integrable off the real axis. -/
@[blueprint "lem:stieltjes-integrable"
  (title := /-- Integrability of the kernel -/)
  (statement := /-- If $\mu$ is finite and $\operatorname{Im}z\ne0$ then $x\mapsto(x-z)^{-1}$ is $\mu$-integrable. -/)
  (proof := /-- The kernel is continuous and bounded on the support of $\mu$, which excludes $z$ by \cref{lem:stieltjes-off-support}. -/)
  (latexEnv := "lemma")]
theorem integrable_resolvent_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (resolvent (R := ℝ) z) μ :=
  integrable_resolvent (notMem_algebraMap_image_support hz)

/-- The Stieltjes transform is additive in the measure. -/
@[blueprint "lem:stieltjes-add"
  (title := /-- Additivity of the transform in the measure -/)
  (statement := /-- For finite measures $\mu,\nu$ and $\operatorname{Im}z\ne0$, $m_{\mu+\nu}(z)=m_\mu(z)+m_\nu(z)$. -/)
  (proof := /-- Both kernels are integrable by \cref{lem:stieltjes-integrable}. -/)
  (latexEnv := "lemma")]
theorem resolventTransform_add_measure {z : ℂ} (hz : z.im ≠ 0) :
    resolventTransform (μ + ν) z = resolventTransform μ z + resolventTransform ν z := by
  simpa only [resolventTransform_apply] using
    integral_add_measure (integrable_resolvent_of_im_ne_zero hz)
      (integrable_resolvent_of_im_ne_zero hz)

/-- The Stieltjes transform of a finite measure is bounded by `μ(ℝ) / |Im z|`. -/
@[blueprint "lem:stieltjes-bound"
  (title := /-- Trivial bound for the Stieltjes transform -/)
  (statement := /-- If $\mu$ is finite and $\operatorname{Im}z\ne0$ then $|m_\mu(z)|\le\mu(\mathbb R)/|\operatorname{Im}z|$. -/)
  (proof := /-- Integrate \cref{lem:stieltjes-kernel-bound}. -/)
  (latexEnv := "lemma")]
theorem norm_resolventTransform_le {z : ℂ} (hz : z.im ≠ 0) :
    ‖resolventTransform μ z‖ ≤ |z.im|⁻¹ * μ.real univ := by
  rw [resolventTransform_apply]
  exact norm_integral_le_of_norm_le_const (.of_forall (norm_resolvent_real_le hz))

/-- The Stieltjes transform is Lipschitz away from the real axis. -/
@[blueprint "lem:stieltjes-lipschitz"
  (title := /-- Lipschitz bound -/)
  (statement := /-- If $\mu$ is finite and $\operatorname{Im}z,\operatorname{Im}w\ne0$ then $|m_\mu(z)-m_\mu(w)|\le\frac{|z-w|}{|\operatorname{Im}z||\operatorname{Im}w|}\mu(\mathbb R)$. -/)
  (proof := /-- Integrate $(x-z)^{-1}-(x-w)^{-1}=(z-w)(x-z)^{-1}(x-w)^{-1}$, using \cref{lem:stieltjes-integrable,lem:stieltjes-kernel-bound,lem:stieltjes-kernel,lem:real-sub-ne-zero}. -/)
  (latexEnv := "lemma")]
theorem norm_resolventTransform_sub_le {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    ‖resolventTransform μ z - resolventTransform μ w‖ ≤
      ‖z - w‖ / (|z.im| * |w.im|) * μ.real univ := by
  rw [resolventTransform_apply, resolventTransform_apply, ← integral_sub
    (integrable_resolvent_of_im_ne_zero hz) (integrable_resolvent_of_im_ne_zero hw)]
  refine norm_integral_le_of_norm_le_const (.of_forall fun x ↦ ?_)
  have h : resolvent z x - resolvent w x = (z - w) * (resolvent z x * resolvent w x) := by
    have h₁ := ofReal_sub_ne_zero hz x
    have h₂ := ofReal_sub_ne_zero hw x
    simp only [resolvent_real_eq_inv]
    field_simp
    ring
  rw [h, norm_mul, norm_mul, div_eq_mul_inv, mul_inv]
  gcongr
  · exact norm_resolvent_real_le hz x
  · exact norm_resolvent_real_le hw x

/-- Off the real axis the Stieltjes transform of a finite measure is analytic. -/
@[blueprint "lem:stieltjes-analytic"
  (title := /-- Analyticity -/)
  (statement := /-- The Stieltjes transform of a finite measure is analytic on $\{\operatorname{Im}z\ne0\}$. -/)
  (proof := /-- Apply analyticity off the support using \cref{lem:stieltjes-off-support}. -/)
  (latexEnv := "lemma")]
theorem analyticOnNhd_resolventTransform :
    AnalyticOnNhd ℂ (resolventTransform μ) {z : ℂ | z.im ≠ 0} := by
  have ho : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
  exact ho.analyticOn_iff_analyticOnNhd.1
    (analyticOn_resolventTransform.mono fun z hz ↦ notMem_algebraMap_image_support hz)

/-- The Stieltjes transform of a finite measure is continuous at points at positive distance from the
measure, also at real points. -/
@[blueprint "lem:transform-continuous-outside"
  (title := /-- Continuity of the transform outside the support -/)
  (statement := /-- Let $\mu$ be a finite measure on $\mathbb R$ and $\delta>0$ with $|t-z|\ge\delta$ for $\mu$-almost every $t$. Then $w\mapsto\int\frac{\mu(dt)}{t-w}$ is continuous at $z$. -/)
  (proof := /-- The transform is differentiable off the support of $\mu$, and $z$ is not in the support, since the ball of radius $\delta$ around $z$ has mass zero. -/)
  (latexEnv := "lemma")]
theorem continuousAt_resolventTransform_of_ae_le {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᵐ t : ℝ ∂μ, δ ≤ ‖(t : ℂ) - z‖) : ContinuousAt (resolventTransform μ) z := by
  have hz : z ∉ algebraMap ℝ ℂ '' μ.support := by
    rintro ⟨t, ht, rfl⟩
    refine ((Measure.mem_support_iff_forall t).1 ht _ (Metric.ball_mem_nhds t hδ)).ne' ?_
    refine measure_mono_null (fun s hs ↦ ?_) (ae_iff.1 h)
    rw [Metric.mem_ball, Real.dist_eq, ← Real.norm_eq_abs, ← norm_real, ofReal_sub] at hs
    exact not_le.2 hs
  exact (hasDerivAt_resolventTransform z hz).continuousAt

/-- Off the real axis the Stieltjes transform of a finite measure is continuous. -/
@[blueprint "lem:stieltjes-continuous"
  (title := /-- Continuity of the transform off the real axis -/)
  (statement := /-- The Stieltjes transform of a finite measure is continuous at every $z$ with $\operatorname{Im}z\ne0$. -/)
  (proof := /-- Every real number has distance at least $|\operatorname{Im}z|>0$ to $z$. Use \cref{lem:transform-continuous-outside}. -/)
  (latexEnv := "lemma")]
theorem continuousAt_resolventTransform {z : ℂ} (hz : z.im ≠ 0) :
    ContinuousAt (resolventTransform μ) z :=
  continuousAt_resolventTransform_of_ae_le (abs_pos.2 hz) (.of_forall fun t ↦ by
    simpa using abs_im_le_norm ((t : ℂ) - z))

/-- On a horizontal line off the real axis the transform is continuous. -/
-- leanbrowse: supporting = continuity on lines
@[blueprint "lem:stieltjes-continuous-horizontal"
  (title := /-- Continuity on horizontal lines -/)
  (statement := /-- For $\eta\ne0$ the map $x\mapsto m_\mu(x+i\eta)$ is continuous on $\mathbb R$. -/)
  (proof := /-- Compose \cref{lem:stieltjes-continuous} with $x\mapsto x+i\eta$. -/)
  (latexEnv := "lemma")]
theorem continuous_resolventTransform_horizontal {η : ℝ} (hη : η ≠ 0) :
    Continuous fun x : ℝ ↦ resolventTransform μ (x + η * I) :=
  continuous_iff_continuousAt.2 fun x ↦
    (continuousAt_resolventTransform (μ := μ) (z := x + η * I) (by simpa using hη)).comp
      (f := fun x : ℝ ↦ (x : ℂ) + η * I) (by fun_prop)

/-- On a horizontal line off the real axis the imaginary part of the transform is continuous. -/
-- leanbrowse: supporting = continuity on lines
@[blueprint "lem:stieltjes-im-continuous-horizontal"
  (title := /-- Continuity of the imaginary part on horizontal lines -/)
  (statement := /-- For $\eta\ne0$ the map $x\mapsto\operatorname{Im}m_\mu(x+i\eta)$ is continuous on $\mathbb R$. -/)
  (proof := /-- Take imaginary parts in \cref{lem:stieltjes-continuous-horizontal}. -/)
  (latexEnv := "lemma")]
theorem continuous_im_resolventTransform_horizontal {η : ℝ} (hη : η ≠ 0) :
    Continuous fun x : ℝ ↦ (resolventTransform μ (x + η * I)).im :=
  Complex.continuous_im.comp (continuous_resolventTransform_horizontal hη)

section ImaginaryPart

/-- The imaginary part of the Stieltjes transform is a Poisson integral. The identity also holds on
the real axis, where both sides vanish. -/
@[blueprint "lem:stieltjes-im"
  (title := /-- Imaginary part as a Poisson integral -/)
  (statement := /-- If $\mu$ is finite then $\operatorname{Im}m_\mu(z)=\int\frac{\operatorname{Im}z}{(x-\operatorname{Re}z)^2+(\operatorname{Im}z)^2}\,\mu(dx)$ for every $z\in\mathbb C$. -/)
  (proof := /-- Off the axis integrate \cref{lem:stieltjes-kernel-im}, using \cref{lem:stieltjes-integrable}. On the axis the transform is real, by \cref{lem:stieltjes-conj}. -/)
  (latexEnv := "lemma")]
theorem im_resolventTransform (z : ℂ) :
    (resolventTransform μ z).im = ∫ x, z.im / ((x - z.re) ^ 2 + z.im ^ 2) ∂μ := by
  by_cases hz : z.im = 0
  · have h := resolventTransform_conj μ z
    rw [conj_eq_iff_im.2 hz] at h
    simp [hz, conj_eq_iff_im.1 h.symm]
  · simpa only [resolventTransform_apply, RCLike.im_eq_complex_im, im_resolvent_real] using
      (integral_im (integrable_resolvent_of_im_ne_zero (μ := μ) hz)).symm

/-- The rescaled Poisson kernel is integrable for a finite measure. -/
-- leanbrowse: supporting = rescaled Poisson kernel
@[blueprint "lem:poisson-rescaled-integrable"
  (title := /-- Rescaled Poisson kernel -/)
  (statement := /-- If $\mu$ is finite then $x\mapsto\eta^2/((x-a)^2+\eta^2)$ is $\mu$-integrable. -/)
  (proof := /-- It is measurable with values in $[0,1]$. -/)
  (latexEnv := "lemma")]
theorem integrable_sq_div_sq_add_sq (a η : ℝ) :
    Integrable (fun x ↦ η ^ 2 / ((x - a) ^ 2 + η ^ 2)) μ :=
  .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))

/-- Dividing the imaginary part by the height gives an integral of the inverse squared distance. -/
@[blueprint "lem:stieltjes-im-div"
  (title := /-- Imaginary part divided by height -/)
  (statement := /-- For finite $\mu$ and $\eta>0$, $((x-a)^2+\eta^2)^{-1}$ is integrable with integral $\operatorname{Im}m_\mu(a+i\eta)/\eta$. -/)
  (proof := /-- Divide \cref{lem:stieltjes-im} by $\eta$ and the kernel of \cref{lem:poisson-rescaled-integrable} by $\eta^2$. -/)
  (latexEnv := "lemma")]
private theorem im_resolventTransform_div (a : ℝ) {η : ℝ} (hη : 0 < η) :
    (resolventTransform μ (a + η * I)).im / η = ∫ x, ((x - a) ^ 2 + η ^ 2)⁻¹ ∂μ ∧
    Integrable (fun x ↦ ((x - a) ^ 2 + η ^ 2)⁻¹) μ := by
  constructor
  · rw [im_resolventTransform, ← integral_div]
    simp [div_right_comm _ _ η, hη.ne']
  · refine ((integrable_sq_div_sq_add_sq a η).div_const (η ^ 2)).congr (.of_forall fun x ↦ ?_)
    dsimp only
    field_simp

/-- If `μ` has no mass within `Δ` of `a`, then `Im m(a + iη) / η` is at most twice its value at `η = Δ`. -/
@[blueprint "lem:stieltjes-im-div-gap"
  (title := /-- The transform above a gap -/)
  (statement := /-- Let $\mu$ be a finite measure on $\mathbb R$ with $|x-a|\ge\Delta$ for $\mu$-almost every $x$, where $\Delta>0$. Then $\eta^{-1}\operatorname{Im}m_\mu(a+i\eta)\le2\Delta^{-1}\operatorname{Im}m_\mu(a+i\Delta)$ for $\eta>0$. -/)
  (proof := /-- By \cref{lem:stieltjes-im-div} the left side is the integral of $((x-a)^2+\eta^2)^{-1}\le2((x-a)^2+\Delta^2)^{-1}$. -/)
  (latexEnv := "lemma")]
theorem im_resolventTransform_div_le_of_le_abs_sub {a Δ η : ℝ}
    (hΔ : 0 < Δ) (h : ∀ᵐ x ∂μ, Δ ≤ |x - a|) (hη : 0 < η) :
    (resolventTransform μ (a + η * I)).im / η ≤
      2 * ((resolventTransform μ (a + Δ * I)).im / Δ) := by
  obtain ⟨eη, iη⟩ := im_resolventTransform_div (μ := μ) a hη
  obtain ⟨eΔ, iΔ⟩ := im_resolventTransform_div (μ := μ) a hΔ
  rw [eη, eΔ, ← integral_const_mul]
  refine integral_mono_ae iη (iΔ.const_mul 2) (h.mono fun x hx ↦ ?_)
  dsimp only
  have h₁ : Δ ^ 2 ≤ (x - a) ^ 2 := by rw [← sq_abs (x - a)]; gcongr
  have h₂ : 0 < (x - a) ^ 2 := lt_of_lt_of_le (by positivity) h₁
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg η]

/-- In the closed upper half-plane the Stieltjes transform has non-negative imaginary part. -/
@[blueprint "lem:stieltjes-im-nonneg"
  (title := /-- The imaginary part of the transform is non-negative -/)
  (statement := /-- If $\mu$ is finite and $\operatorname{Im}z\ge0$ then $\operatorname{Im}m_\mu(z)\ge0$. -/)
  (proof := /-- The integrand in \cref{lem:stieltjes-im} is non-negative. -/)
  (latexEnv := "lemma")]
theorem im_resolventTransform_nonneg {z : ℂ} (hz : 0 ≤ z.im) :
    0 ≤ (resolventTransform μ z).im := by
  rw [im_resolventTransform]
  exact integral_nonneg fun x ↦ by positivity

/-- The Stieltjes transform of a non-zero finite measure maps the upper half-plane into itself. -/
@[blueprint "prop:stieltjes-im-pos"
  (title := /-- Positivity of the imaginary part of the transform -/)
  (statement := /-- If $\mu\ne0$ is finite and $\operatorname{Im}z>0$ then $\operatorname{Im}m_\mu(z)>0$. -/)
  (proof := /-- The integrand in \cref{lem:stieltjes-im} is positive everywhere, and integrable by \cref{lem:stieltjes-kernel-im,lem:stieltjes-integrable}. -/)
  (latexEnv := "proposition")]
theorem im_resolventTransform_pos (hμ : μ ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    0 < (resolventTransform μ z).im := by
  have hp (x : ℝ) : 0 < z.im / ((x - z.re) ^ 2 + z.im ^ 2) := by positivity
  rw [im_resolventTransform]
  apply (integral_pos_iff_support_of_nonneg (fun x ↦ (hp x).le) ?_).2
  · simpa [Function.support, (hp _).ne'] using Measure.measure_univ_pos.mpr hμ
  · simpa only [RCLike.im_eq_complex_im, im_resolvent_real] using
      (integrable_resolvent_of_im_ne_zero (μ := μ) hz.ne').im

/-- `η Im m(a + iη)` is the integral of a kernel with values in `[0, 1]`. -/
-- leanbrowse: supporting = rescaled Poisson kernel
@[blueprint "lem:stieltjes-mul-im"
  (title := /-- Rescaled imaginary part -/)
  (statement := /-- If $\mu$ is finite then $\eta\operatorname{Im}m_\mu(a+i\eta)=\int\frac{\eta^2}{(x-a)^2+\eta^2}\,\mu(dx)$. -/)
  (proof := /-- Multiply \cref{lem:stieltjes-im} by $\eta$. -/)
  (latexEnv := "lemma")]
theorem mul_im_resolventTransform (a η : ℝ) :
    η * (resolventTransform μ (a + η * I)).im = ∫ x, η ^ 2 / ((x - a) ^ 2 + η ^ 2) ∂μ := by
  rw [im_resolventTransform, ← integral_const_mul]
  simp [sq, mul_div_assoc]

/-- `η Im m(a + iη)` increases with the height `η`. -/
@[blueprint "lem:stieltjes-mul-im-monotone"
  (title := /-- Monotonicity in the height -/)
  (statement := /-- If $\mu$ is finite then $\eta\mapsto\eta\operatorname{Im}m_\mu(a+i\eta)$ is non-decreasing on $[0,\infty)$. -/)
  (proof := /-- For every $x$ the integrand in \cref{lem:stieltjes-mul-im} is non-decreasing in $\eta$, and it is integrable by \cref{lem:poisson-rescaled-integrable}. -/)
  (latexEnv := "lemma")]
theorem monotoneOn_mul_im_resolventTransform (a : ℝ) :
    MonotoneOn (fun η : ℝ ↦ η * (resolventTransform μ (a + η * I)).im) (Ici 0) := by
  intro η hη θ hθ h
  simp only [mul_im_resolventTransform]
  refine integral_mono (integrable_sq_div_sq_add_sq a η) (integrable_sq_div_sq_add_sq a θ)
    fun x ↦ ?_
  rcases (mem_Ici.1 hη).eq_or_lt with rfl | hη
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    positivity
  have hθ : 0 < θ := hη.trans_le h
  have h2 : η ^ 2 ≤ θ ^ 2 := by gcongr
  dsimp only
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (x - a))]

/-- `Im m(a + iη) / η` decreases with the height `η`. -/
@[blueprint "lem:stieltjes-im-div-antitone"
  (title := /-- Reverse monotonicity in the height -/)
  (statement := /-- If $\mu$ is finite then $\eta\mapsto\eta^{-1}\operatorname{Im}m_\mu(a+i\eta)$ is non-increasing on $(0,\infty)$. -/)
  (proof := /-- The integrable kernel in \cref{lem:stieltjes-im-div} decreases pointwise. -/)
  (latexEnv := "lemma")]
theorem antitoneOn_im_resolventTransform_div (a : ℝ) :
    AntitoneOn (fun η : ℝ ↦ (resolventTransform μ (a + η * I)).im / η) (Ioi 0) := by
  intro η hη θ hθ h
  rw [mem_Ioi] at hη hθ
  obtain ⟨eη, iη⟩ := im_resolventTransform_div (μ := μ) a hη
  obtain ⟨eθ, iθ⟩ := im_resolventTransform_div (μ := μ) a hθ
  dsimp only
  rw [eη, eθ]
  refine integral_mono iθ iη fun x ↦ ?_
  dsimp only
  gcongr

/-- The mass of an interval of radius `η` is bounded by the imaginary part at height `η`. -/
@[blueprint "prop:stieltjes-mass-interval"
  (title := /-- Mass of an interval -/)
  (statement := /-- If $\mu$ is finite and $\eta>0$ then $\mu([a-\eta,a+\eta])\le2\eta\operatorname{Im}m_\mu(a+i\eta)$. -/)
  (proof := /-- On the interval the integrand in \cref{lem:stieltjes-mul-im} is at least $\frac12$. Apply Markov's inequality, with \cref{lem:poisson-rescaled-integrable}. -/)
  (latexEnv := "proposition")]
theorem measureReal_closedBall_le_mul_im_resolventTransform (a : ℝ) {η : ℝ} (hη : 0 < η) :
    μ.real (Metric.closedBall a η) ≤ 2 * η * (resolventTransform μ (a + η * I)).im := by
  have hsub : Metric.closedBall a η ⊆ {x | 1 / 2 ≤ η ^ 2 / ((x - a) ^ 2 + η ^ 2)} := by
    intro x hx
    have hx' : |x - a| ≤ η := by simpa [Real.dist_eq] using hx
    rw [mem_ofPred_eq, le_div_iff₀ (by positivity)]
    nlinarith [sq_abs (x - a), pow_le_pow_left₀ (abs_nonneg _) hx' 2]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun x ↦ by positivity)
    (integrable_sq_div_sq_add_sq (μ := μ) a η) (1 / 2)
  rw [← mul_im_resolventTransform] at hmarkov
  linarith [measureReal_mono (μ := μ) hsub]

/-- The mass outside `(-η, η)` is controlled by the transform at `iη`. -/
@[blueprint "lem:stieltjes-tail"
  (title := /-- Tail bound -/)
  (statement := /-- If $\mu$ is finite and $\eta\ge0$ then $\mu(\{|x|\ge\eta\})\le2(\mu(\mathbb R)-\eta\operatorname{Im}m_\mu(i\eta))$. -/)
  (proof := /-- By \cref{lem:stieltjes-mul-im} the bracket is the integral of $1-\eta^2/(x^2+\eta^2)$, which is at least $\frac12$ for $|x|\ge\eta$. Apply Markov's inequality, with \cref{lem:poisson-rescaled-integrable}. -/)
  (latexEnv := "lemma")]
theorem measureReal_le_abs_le_sub_mul_im_resolventTransform {η : ℝ} (hη : 0 ≤ η) :
    μ.real {x | η ≤ |x|} ≤ 2 * (μ.real univ - η * (resolventTransform μ (η * I)).im) := by
  rcases hη.eq_or_lt with rfl | hη
  · simp [two_mul]
  have hi := integrable_sq_div_sq_add_sq (μ := μ) 0 η
  have hle (x : ℝ) : 0 ≤ 1 - η ^ 2 / ((x - 0) ^ 2 + η ^ 2) :=
    sub_nonneg.2 (div_le_one_of_le₀ (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))
  have hsub : {x : ℝ | η ≤ |x|} ⊆ {x | 1 / 2 ≤ 1 - η ^ 2 / ((x - 0) ^ 2 + η ^ 2)} := by
    intro x hx
    have hx' : η ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ hη.le hx 2
    have : η ^ 2 / ((x - 0) ^ 2 + η ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos, sub_zero]
      linarith
    rw [mem_ofPred_eq]
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall hle)
    ((integrable_const (1 : ℝ)).sub hi) (1 / 2)
  have h := mul_im_resolventTransform (μ := μ) 0 η
  rw [integral_sub (integrable_const _) hi, ← h] at hmarkov
  simp only [integral_const, smul_eq_mul, mul_one, ofReal_zero, zero_add] at hmarkov
  linarith [measureReal_mono (μ := μ) hsub]

end ImaginaryPart

section Asymptotics

/-- Vertical limits of the rescaled transform, given pointwise limits of the rescaled kernel. -/
@[blueprint "lem:stieltjes-vertical-limit"
  (title := /-- Vertical limits -/)
  (statement := /-- Let $\mu$ be finite, let $\eta$ run along a filter of positive numbers, and suppose that $i\eta(x-a-i\eta)^{-1}\to\phi(x)$ for every $x$. Then $i\eta\,m_\mu(a+i\eta)\to\int\phi\,d\mu$. -/)
  (proof := /-- By \cref{lem:stieltjes-apply}, $m_\mu$ is the integral of the kernels in \cref{lem:stieltjes-kernel}. These, multiplied by $i\eta$, are bounded by $1$ by \cref{lem:stieltjes-kernel-bound}. Apply dominated convergence. -/)
  (latexEnv := "lemma")]
private theorem tendsto_mul_I_mul_resolventTransform_aux {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl : ∀ᶠ η in l, 0 < η) (a : ℝ) {φ : ℝ → ℂ}
    (h : ∀ x : ℝ, Tendsto (fun η : ℝ ↦ (η * I) * ((x : ℂ) - (a + η * I))⁻¹) l (𝓝 (φ x))) :
    Tendsto (fun η : ℝ ↦ (η * I) * resolventTransform μ (a + η * I)) l (𝓝 (∫ x, φ x ∂μ)) := by
  simp only [resolventTransform_eq_integral_inv, ← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    (.of_forall fun η ↦ Measurable.aestronglyMeasurable (by fun_prop)) ?_ (integrable_const 1)
    (.of_forall h)
  filter_upwards [hl] with η hη
  refine .of_forall fun x ↦ ?_
  have hz : ((a : ℂ) + η * I).im = η := by simp
  have hb := norm_resolvent_real_le (z := a + η * I) (by simpa using hη.ne') x
  rw [resolvent_real_eq_inv, hz, abs_of_pos hη] at hb
  rw [norm_mul]
  calc _ ≤ η * η⁻¹ := by
        gcongr
        simp [abs_of_pos hη]
    _ = 1 := mul_inv_cancel₀ hη.ne'

/-- For finite `μ`, along the imaginary axis `iη m(iη) → -μ(ℝ)` as `η → +∞`. -/
@[blueprint "prop:stieltjes-infinity"
  (title := /-- Total mass from the imaginary axis -/)
  (statement := /-- If $\mu$ is finite then $i\eta\,m_\mu(i\eta)\to-\mu(\mathbb R)$ as $\eta\to\infty$. -/)
  (proof := /-- For fixed $x$, $i\eta(x-i\eta)^{-1}\to-1$. Apply \cref{lem:stieltjes-vertical-limit}. -/)
  (latexEnv := "proposition")]
theorem tendsto_mul_I_mul_resolventTransform :
    Tendsto (fun η : ℝ ↦ (η * I) * resolventTransform μ (η * I)) atTop
      (𝓝 (-(μ.real univ : ℂ))) := by
  have h (x : ℝ) : Tendsto (fun η : ℝ ↦ (η * I) * ((x : ℂ) - ((0 : ℝ) + η * I))⁻¹) atTop
      (𝓝 (-1)) := by
    have h0 : Tendsto (fun η : ℝ ↦ ((x * η⁻¹ : ℝ) : ℂ) - I) atTop (𝓝 (((x * 0 : ℝ) : ℂ) - I)) :=
      ((continuous_ofReal.tendsto _).comp (tendsto_inv_atTop_zero.const_mul x)).sub_const I
    have h1 := (h0.inv₀ (by simp)).const_mul I
    have h2 : I * (((x * 0 : ℝ) : ℂ) - I)⁻¹ = -1 := by simp
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with η hη
    have hη' : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
    have h3 : ((x * η⁻¹ : ℝ) : ℂ) - I = (η : ℂ)⁻¹ * ((x : ℂ) - ((0 : ℝ) + η * I)) := by
      push_cast
      field_simp
      ring
    rw [h3, mul_inv, inv_inv]
    ring
  simpa using tendsto_mul_I_mul_resolventTransform_aux (μ := μ) (eventually_gt_atTop 0) 0 h

/-- Near the real axis the rescaled transform recovers the atoms: `iη m(a + iη) → -μ {a}`. -/
@[blueprint "prop:stieltjes-atom"
  (title := /-- Recovery of atoms -/)
  (statement := /-- If $\mu$ is finite then $i\eta\,m_\mu(a+i\eta)\to-\mu(\{a\})$ as $\eta\to0^+$. -/)
  (proof := /-- The kernel $i\eta(x-a-i\eta)^{-1}$ equals $-1$ for $x=a$ and tends to $0$ otherwise. Apply \cref{lem:stieltjes-vertical-limit}. -/)
  (latexEnv := "proposition")]
theorem tendsto_mul_I_mul_resolventTransform_nhdsGT (a : ℝ) :
    Tendsto (fun η : ℝ ↦ (η * I) * resolventTransform μ (a + η * I)) (𝓝[>] 0)
      (𝓝 (-(μ.real {a} : ℂ))) := by
  have h (x : ℝ) : Tendsto (fun η : ℝ ↦ (η * I) * ((x : ℂ) - (a + η * I))⁻¹) (𝓝[>] 0)
      (𝓝 (({a} : Set ℝ).indicator (fun _ ↦ (-1 : ℂ)) x)) := by
    by_cases hx : x = a
    · subst hx
      rw [indicator_of_mem (mem_singleton x)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      have hη' : (η : ℂ) ≠ 0 := by exact_mod_cast (mem_Ioi.1 hη).ne'
      rw [sub_add_cancel_left, inv_neg, mul_neg, mul_inv_cancel₀ (mul_ne_zero hη' I_ne_zero)]
    · rw [indicator_of_notMem (by simpa using hx)]
      have hxa : (x : ℂ) - (a + ((0 : ℝ) : ℂ) * I) ≠ 0 := by
        simpa [sub_eq_zero] using hx
      have hc : ContinuousAt (fun η : ℝ ↦ (η * I) * ((x : ℂ) - (a + η * I))⁻¹) 0 :=
        ContinuousAt.mul (by fun_prop) (ContinuousAt.inv₀ (by fun_prop) hxa)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := tendsto_mul_I_mul_resolventTransform_aux (μ := μ) self_mem_nhdsWithin a h
  rwa [integral_indicator_const _ (measurableSet_singleton a), real_smul, mul_neg_one] at hlim

end Asymptotics

section Support

/-- If the measure lives at distance at least `δ` from `z`, the transform at `z` is at most
`μ(ℝ) / δ`. The point `z` may be real. -/
@[blueprint "lem:stieltjes-bound-support"
  (title := /-- Bound away from the support -/)
  (statement := /-- Let $\mu$ be finite, $\delta>0$, and $|x-z|\ge\delta$ for $\mu$-almost every $x$. Then $|m_\mu(z)|\le\delta^{-1}\mu(\mathbb R)$. -/)
  (proof := /-- Integrate the bound $|x-z|^{-1}\le\delta^{-1}$ in \cref{lem:stieltjes-apply}. -/)
  (latexEnv := "lemma")]
theorem norm_resolventTransform_le_of_ae_le {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᵐ x : ℝ ∂μ, δ ≤ ‖(x : ℂ) - z‖) :
    ‖resolventTransform μ z‖ ≤ δ⁻¹ * μ.real univ := by
  rw [resolventTransform_eq_integral_inv]
  refine norm_integral_le_of_norm_le_const (h.mono fun x hx ↦ ?_)
  rw [norm_inv]
  exact inv_anti₀ hδ hx

/-- If the measure lives at distance at least `δ` from `z`, the imaginary part of the transform is
at most `|Im z| μ(ℝ) / δ²`. -/
@[blueprint "lem:stieltjes-im-support"
  (title := /-- Imaginary part away from the support -/)
  (statement := /-- Let $\mu$ be finite, $\delta>0$, and $|x-z|\ge\delta$ for $\mu$-almost every $x$. Then $|\operatorname{Im}m_\mu(z)|\le|\operatorname{Im}z|\,\delta^{-2}\mu(\mathbb R)$. -/)
  (proof := /-- The integrand in \cref{lem:stieltjes-im} is $\operatorname{Im}z\,|x-z|^{-2}$. -/)
  (latexEnv := "lemma")]
theorem abs_im_resolventTransform_le_of_ae_le {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᵐ x : ℝ ∂μ, δ ≤ ‖(x : ℂ) - z‖) :
    |(resolventTransform μ z).im| ≤ |z.im| * (δ ^ 2)⁻¹ * μ.real univ := by
  rw [im_resolventTransform, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (h.mono fun x hx ↦ ?_)
  have h2 : δ ^ 2 ≤ (x - z.re) ^ 2 + z.im ^ 2 := by
    have := pow_le_pow_left₀ hδ.le hx 2
    rw [Complex.sq_norm, normSq_apply] at this
    simpa [sq] using this
  rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
  gcongr

end Support

end MeasureTheory

end

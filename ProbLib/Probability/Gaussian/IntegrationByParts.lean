/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance

import Architect
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Gaussian integration by parts

If `X` is a Gaussian random vector, `L` a continuous linear functional and `f` a differentiable
function with values in a Banach space, then `𝔼[(L X - 𝔼[L X]) • f X] = 𝔼[f' X c]`, where `c` is the
covariance vector of `L`: the vector with `L' c = cov[L' X, L X]` for every continuous linear
functional `L'`. In coordinates this is
`𝔼[(X i - 𝔼[X i]) • f X] = ∑ j, cov[X i, X j] • 𝔼[∂ⱼ f X]`.

The covariance may be singular. The hypotheses are that `f X` and the derivative that occurs on the
right are integrable; the integrability of the left side is proved. They hold for polynomials and,
more generally, for functions of exponential growth
(`ProbabilityTheory.HasGaussianLaw.integrable_comp_of_norm_le_exp`).

## Main statements

* `ProbabilityTheory.integral_sub_smul_gaussianReal`: the scalar case.
* `ProbabilityTheory.HasGaussianLaw.integral_dual_sub_smul`: integration by parts along a
  continuous linear functional, in a separable Banach space.
* `ProbabilityTheory.HasGaussianLaw.integral_eval_sub_smul`: the coordinate form.
* `ProbabilityTheory.HasGaussianLaw.integral_eval_smul_of_norm_le_exp`: the coordinate form for a
  centred vector and a function of at most exponential growth.

## Sources

Adapted from TauCeti, commit 5d07c80, files `Basic.lean`, `Independence.lean`,
`IntegrationByParts/Basic.lean` and `IntegrationByParts/Multivariate.lean` of
`Probability/Distributions/Gaussian` in `TauCeti/`; modified by the ProbLib contributors. The
hypothesis there that `(L X - 𝔼[L X]) • f X` is integrable is replaced here by the integrability of
`f X`.

## References

* [G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Lemma 2.4.5]

## Tags

Gaussian measure, integration by parts, Stein's identity
-/

public section

open MeasureTheory Real Set
open scoped NNReal ENNReal

namespace ProbabilityTheory

section Scalar

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of the Gaussian density. For `v = 0` both sides are `0`. -/
-- leanbrowse: supporting = gaussian density
@[blueprint "lem:gaussian-pdf-deriv"
  (title := /-- Derivative of the Gaussian density -/)
  (statement := /-- The density $p$ of $N(a,v)$ satisfies $p'(x)=-\frac{x-a}{v}\,p(x)$. -/)
  (proof := /-- Differentiate the exponential. -/)
  (latexEnv := "lemma")]
theorem hasDerivAt_gaussianPDFReal (a : ℝ) (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal a v) (-(x - a) / (v : ℝ) * gaussianPDFReal a v x) x := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianPDFReal_zero_var]
  rw [gaussianPDFReal_def]
  have hq := (((hasDerivAt_id' x).sub_const a).fun_pow 2).fun_neg.div_const (2 * (v : ℝ))
  convert hq.exp.const_mul (√(2 * π * (v : ℝ)))⁻¹ using 1
  field_simp
  ring

/-- Integrability against a Gaussian law in terms of its density. -/
-- leanbrowse: supporting = gaussian density
@[blueprint "lem:gaussian-integrable-density"
  (title := /-- Integrability against the Gaussian density -/)
  (statement := /-- For $v>0$, a function $g$ is integrable for $N(a,v)$ if and only if $p\,g$ is Lebesgue integrable, where $p$ is the density. -/)
  (proof := /-- This is the definition of a measure with density. -/)
  (latexEnv := "lemma")]
theorem integrable_gaussianReal_iff {a : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {g : ℝ → F} :
    Integrable g (gaussianReal a v) ↔ Integrable fun x ↦ gaussianPDFReal a v x • g x := by
  rw [gaussianReal_of_var_ne_zero a hv, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF a v) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF]

variable [CompleteSpace F]

/-- The increment of a differentiable function is at most the integral of its derivative. -/
@[blueprint "lem:enorm-sub-le-lintegral-deriv"
  (title := /-- Increments and derivatives -/)
  (statement := /-- If $f$ is differentiable and $a\le x$, then $\|f(x)-f(a)\|\le\int_a^x\|f'\|$. -/)
  (proof := /-- If the integral is finite, use the fundamental theorem of calculus. Otherwise there is nothing to prove. -/)
  (latexEnv := "lemma")]
private theorem eNorm_sub_le_lintegral_deriv {f : ℝ → F} (hf : Differentiable ℝ f) {a x : ℝ}
    (hax : a ≤ x) : ‖f x - f a‖ₑ ≤ ∫⁻ y in Ioc a x, ‖deriv f y‖ₑ := by
  by_cases h : ∫⁻ y in Ioc a x, ‖deriv f y‖ₑ = ∞
  · simp [h]
  have hm : AEStronglyMeasurable (deriv f) (volume.restrict (Ioc a x)) :=
    (stronglyMeasurable_deriv f).aestronglyMeasurable
  have hi : IntervalIntegrable (deriv f) volume a x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hax).2 ⟨hm, lt_top_iff_ne_top.2 h⟩
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ (hf y).hasDerivAt) hi
  rw [intervalIntegral.integral_of_le hax] at this
  rw [← this]
  exact eNorm_integral_le_lintegral_eNorm _

/-- The first moment of the Gaussian density over a half-line. -/
@[blueprint "lem:gaussian-tail-first-moment"
  (title := /-- First moment over a half-line -/)
  (statement := /-- If $p$ is the density of $N(a,v)$ with $v>0$ and $y\ge a$, then $\int_y^\infty (x-a)p(x)\,dx=v\,p(y)$. -/)
  (proof := /-- By \cref{lem:gaussian-pdf-deriv}, $-v\,p$ is a primitive of the integrand, and it tends to zero at infinity. -/)
  (latexEnv := "lemma")]
private theorem lintegral_Ioi_sub_mul_gaussianPDFReal {a : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {y : ℝ}
    (hy : a ≤ y) : ∫⁻ x in Ioi y, ENNReal.ofReal ((x - a) * gaussianPDFReal a v x) =
      ENNReal.ofReal (v * gaussianPDFReal a v y) := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  have hd (x : ℝ) : HasDerivAt (fun x ↦ -(v * gaussianPDFReal a v x))
      ((x - a) * gaussianPDFReal a v x) x := by
    convert ((hasDerivAt_gaussianPDFReal a v x).const_mul (v : ℝ)).fun_neg using 1
    field_simp
  have hint : Integrable fun x ↦ (x - a) * gaussianPDFReal a v x := by
    have h : Integrable (fun x : ℝ ↦ x - a) (gaussianReal a v) :=
      ((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const a)
    simpa [mul_comm] using (integrable_gaussianReal_iff hv).1 h
  have hlim : Filter.Tendsto (fun x ↦ -(v * gaussianPDFReal a v x)) Filter.atTop (nhds 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := y) (fun x _ ↦ hd x) hint.integrableOn
      ((integrable_gaussianPDFReal a v).const_mul _).neg.integrableOn
  have h0 : 0 ≤ᵐ[volume.restrict (Ioi y)] fun x ↦ (x - a) * gaussianPDFReal a v x := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦ ?_)
    exact mul_nonneg (sub_nonneg.2 (hy.trans (le_of_lt hx))) (gaussianPDFReal_nonneg _ _ _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn h0,
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hd x) hint.integrableOn hlim]
  simp

/-- The right half of the first moment of `f` is controlled by `f` at the mean and by its
derivative. -/
@[blueprint "lem:gaussian-first-moment-half"
  (title := /-- First moment on the right of the mean -/)
  (statement := /-- Let $p$ be the density of $N(a,v)$, $v>0$, and $f$ differentiable. Then $\int_a^\infty(x-a)p(x)\|f(x)\|\,dx\le v\,p(a)\|f(a)\|+v\int_a^\infty p\,\|f'\|$. -/)
  (proof := /-- Insert \cref{lem:enorm-sub-le-lintegral-deriv}, exchange the two integrals and use \cref{lem:gaussian-tail-first-moment}. -/)
  (latexEnv := "lemma")]
private theorem lintegral_Ioi_sub_mul_eNorm_le {a : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {f : ℝ → F}
    (hf : Differentiable ℝ f) :
    ∫⁻ x in Ioi a, ENNReal.ofReal ((x - a) * gaussianPDFReal a v x) * ‖f x‖ₑ ≤
      ENNReal.ofReal (v * gaussianPDFReal a v a) * ‖f a‖ₑ +
        v * ∫⁻ x in Ioi a, gaussianPDF a v x * ‖deriv f x‖ₑ := by
  set w : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((x - a) * gaussianPDFReal a v x)
  have hw : Measurable w :=
    ((measurable_id.sub_const a).mul (measurable_gaussianPDFReal a v)).ennreal_ofReal
  have hg : Measurable fun y ↦ ‖deriv f y‖ₑ := (stronglyMeasurable_deriv f).eNorm
  set T : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hT : MeasurableSet T := measurableSet_le measurable_snd measurable_fst
  have hJ : Measurable fun p : ℝ × ℝ ↦ w p.1 * T.indicator (fun p ↦ ‖deriv f p.2‖ₑ) p :=
    (hw.comp measurable_fst).mul ((hg.comp measurable_snd).indicator hT)
  calc ∫⁻ x in Ioi a, w x * ‖f x‖ₑ
      ≤ ∫⁻ x in Ioi a, (w x * ‖f a‖ₑ +
          ∫⁻ y in Ioi a, w x * T.indicator (fun p ↦ ‖deriv f p.2‖ₑ) (x, y)) := by
        refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
        have hm : Measurable fun y ↦ T.indicator (fun p : ℝ × ℝ ↦ ‖deriv f p.2‖ₑ) (x, y) :=
          ((hg.comp measurable_snd).indicator hT).comp measurable_prodMk_left
        rw [lintegral_const_mul _ hm, ← mul_add]
        gcongr
        calc ‖f x‖ₑ = ‖f a + (f x - f a)‖ₑ := by rw [add_sub_cancel]
          _ ≤ ‖f a‖ₑ + ‖f x - f a‖ₑ := eNorm_add_le _ _
          _ ≤ ‖f a‖ₑ + ∫⁻ y in Ioc a x, ‖deriv f y‖ₑ := by
            gcongr; exact eNorm_sub_le_lintegral_deriv hf (le_of_lt hx)
          _ = _ := ?_
        congr 1
        rw [← Ioi_inter_Iic, inter_comm, ← Measure.restrict_restrict measurableSet_Iic,
          ← lintegral_indicator measurableSet_Iic]
        rfl
    _ = (∫⁻ x in Ioi a, w x) * ‖f a‖ₑ +
          ∫⁻ y in Ioi a, ∫⁻ x in Ioi a, w x * T.indicator (fun p ↦ ‖deriv f p.2‖ₑ) (x, y) := by
        rw [lintegral_add_left (hw.mul_const _), lintegral_mul_const _ hw,
          lintegral_lintegral_swap hJ.aemeasurable]
    _ = ENNReal.ofReal (v * gaussianPDFReal a v a) * ‖f a‖ₑ +
          ∫⁻ y in Ioi a, v * (gaussianPDF a v y * ‖deriv f y‖ₑ) := by
        rw [lintegral_Ioi_sub_mul_gaussianPDFReal hv le_rfl]
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
        have h (x : ℝ) : w x * T.indicator (fun p ↦ ‖deriv f p.2‖ₑ) (x, y) =
            (Ici y).indicator w x * ‖deriv f y‖ₑ := by
          by_cases hxy : y ≤ x <;> simp [T, hxy]
        simp only [h]
        rw [lintegral_mul_const _ (hw.indicator measurableSet_Ici),
          lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
          inter_eq_left.2 (Ici_subset_Ioi.2 hy), setLIntegral_congr Ioi_ae_eq_Ici.symm,
          lintegral_Ioi_sub_mul_gaussianPDFReal hv (le_of_lt hy), gaussianPDF_def,
          ENNReal.ofReal_mul v.coe_nonneg, ENNReal.ofReal_coe_nnreal, mul_assoc]
    _ = _ := by
        have hm : Measurable fun y ↦ gaussianPDF a v y * ‖deriv f y‖ₑ :=
          (measurable_gaussianPDF a v).mul hg
        rw [lintegral_const_mul _ hm]

/-- The value of `f` at the mean is controlled by the Gaussian averages of `f` and `f'`. -/
@[blueprint "lem:gaussian-value-at-mean"
  (title := /-- Value at the mean -/)
  (statement := /-- For every $a$ and $v>0$ there is $C<\infty$ with $\|f(a)\|\le C\,(\mathbb E\|f(\xi)\|+\mathbb E\|f'(\xi)\|)$ for all differentiable $f$, where $\xi\sim N(a,v)$. -/)
  (proof := /-- By \cref{lem:enorm-sub-le-lintegral-deriv}, $\|f(a)\|\le\|f(y)\|+\int_a^{a+1}\|f'\|$ for $y\in(a,a+1]$. Average over $y$ and use that the density is at least $p(a+1)$ there. -/)
  (latexEnv := "lemma")]
private theorem exists_eNorm_apply_mean_le (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : ℝ → F, Differentiable ℝ f →
      ‖f a‖ₑ ≤ C * (∫⁻ x, ‖f x‖ₑ ∂gaussianReal a v + ∫⁻ x, ‖deriv f x‖ₑ ∂gaussianReal a v) := by
  have hm0 : gaussianPDF a v (a + 1) ≠ 0 := (gaussianPDF_pos a hv _).ne'
  refine ⟨(gaussianPDF a v (a + 1))⁻¹, ENNReal.inv_ne_top.2 hm0, fun f hf ↦ ?_⟩
  have key {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
      ∫⁻ y in Ioc a (a + 1), g y ≤ (gaussianPDF a v (a + 1))⁻¹ * ∫⁻ y, g y ∂gaussianReal a v := by
    rw [← ENNReal.mul_le_iff_le_inv hm0 gaussianPDF_ne_top, ← lintegral_const_mul _ hg,
      gaussianReal_of_var_ne_zero a hv,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF a v) hg]
    refine (setLIntegral_mono' measurableSet_Ioc fun y hy ↦ ?_).trans
      (setLIntegral_le_lintegral _ _)
    refine mul_le_mul_left ?_ _
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Real.exp_le_exp.2 ?_
    have : (y - a) ^ 2 ≤ (a + 1 - a) ^ 2 := by nlinarith [hy.1, hy.2]
    simp only [neg_div]
    gcongr
  calc ‖f a‖ₑ = ∫⁻ _ in Ioc a (a + 1), ‖f a‖ₑ := by simp
    _ ≤ ∫⁻ y in Ioc a (a + 1), (‖f y‖ₑ + ∫⁻ z in Ioc a (a + 1), ‖deriv f z‖ₑ) := by
      refine setLIntegral_mono' measurableSet_Ioc fun y hy ↦ ?_
      calc ‖f a‖ₑ = ‖f y - (f y - f a)‖ₑ := by rw [sub_sub_cancel]
        _ ≤ ‖f y‖ₑ + ‖f y - f a‖ₑ := eNorm_sub_le
        _ ≤ _ := by
          gcongr
          exact (eNorm_sub_le_lintegral_deriv hf hy.1.le).trans
            (lintegral_mono_set (Ioc_subset_Ioc_right hy.2))
    _ = (∫⁻ y in Ioc a (a + 1), ‖f y‖ₑ) + ∫⁻ z in Ioc a (a + 1), ‖deriv f z‖ₑ := by
      rw [lintegral_add_right _ measurable_const]; simp
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (key hf.continuous.eNorm.measurable) (key (stronglyMeasurable_deriv f).eNorm)

/-- The first moment of `f` under a Gaussian law is controlled by the averages of `f` and `f'`. -/
@[blueprint "lem:gaussian-first-moment"
  (title := /-- First moment under a Gaussian law -/)
  (statement := /-- For every $a$ and $v>0$ there is $C<\infty$ with $\mathbb E\|(\xi-a)f(\xi)\|\le C\,(\mathbb E\|f(\xi)\|+\mathbb E\|f'(\xi)\|)$ for all differentiable $f$, where $\xi\sim N(a,v)$. -/)
  (proof := /-- On the right of $a$ combine \cref{lem:gaussian-first-moment-half,lem:gaussian-value-at-mean}. On the left apply the same bound to $x\mapsto f(2a-x)$. -/)
  (latexEnv := "lemma")]
private theorem exists_lintegral_sub_smul_le (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : ℝ → F, Differentiable ℝ f →
      ∫⁻ x, ‖(x - a) • f x‖ₑ ∂gaussianReal a v ≤
        C * (∫⁻ x, ‖f x‖ₑ ∂gaussianReal a v + ∫⁻ x, ‖deriv f x‖ₑ ∂gaussianReal a v) := by
  obtain ⟨C, hC, h⟩ := exists_eNorm_apply_mean_le (F := F) a hv
  set c := ENNReal.ofReal (v * gaussianPDFReal a v a)
  have hm {f : ℝ → F} (hf : Differentiable ℝ f) : Measurable fun x ↦ ‖(x - a) • f x‖ₑ :=
    ((continuous_id.sub continuous_const).smul hf.continuous).eNorm.measurable
  -- The bound on the right of the mean.
  have hR (f : ℝ → F) (hf : Differentiable ℝ f) :
      ∫⁻ x in Ioi a, ‖(x - a) • f x‖ₑ ∂gaussianReal a v ≤
        (c * C + v) * (∫⁻ x, ‖f x‖ₑ ∂gaussianReal a v + ∫⁻ x, ‖deriv f x‖ₑ ∂gaussianReal a v) := by
    have h₁ : ∫⁻ x in Ioi a, ‖(x - a) • f x‖ₑ ∂gaussianReal a v =
        ∫⁻ x in Ioi a, ENNReal.ofReal ((x - a) * gaussianPDFReal a v x) * ‖f x‖ₑ := by
      rw [gaussianReal_of_var_ne_zero a hv, setLIntegral_withDensity_eq_setLIntegral_mul _
        (measurable_gaussianPDF a v) (hm hf) measurableSet_Ioi]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx' : 0 ≤ x - a := sub_nonneg.2 (le_of_lt hx)
      simp only [Pi.mul_apply]
      rw [eNorm_smul, Real.eNorm_of_nonneg hx', gaussianPDF_def, ENNReal.ofReal_mul hx']
      ring
    have h₂ : ∫⁻ x in Ioi a, gaussianPDF a v x * ‖deriv f x‖ₑ ≤
        ∫⁻ x, ‖deriv f x‖ₑ ∂gaussianReal a v := by
      rw [gaussianReal_of_var_ne_zero a hv, lintegral_withDensity_eq_lintegral_mul _
        (measurable_gaussianPDF a v) (stronglyMeasurable_deriv f).eNorm]
      exact setLIntegral_le_lintegral _ _
    rw [h₁, add_mul, mul_assoc]
    refine (lintegral_Ioi_sub_mul_eNorm_le hv hf).trans ?_
    gcongr
    · exact h f hf
    · exact h₂.trans le_add_self
  refine ⟨2 * (c * C + v), by finiteness, fun f hf ↦ ?_⟩
  -- Reflection at the mean.
  have hmp : MeasurePreserving (fun x ↦ 2 * a - x) (gaussianReal a v) (gaussianReal a v) :=
    ⟨by fun_prop, by rw [gaussianReal_map_const_sub]; congr 1; ring⟩
  set f' : ℝ → F := fun x ↦ f (2 * a - x)
  have hf' : Differentiable ℝ f' := hf.comp (by fun_prop)
  have hL : ∫⁻ x in Iio a, ‖(x - a) • f x‖ₑ ∂gaussianReal a v =
      ∫⁻ x in Ioi a, ‖(x - a) • f' x‖ₑ ∂gaussianReal a v := by
    rw [← hmp.setLIntegral_comp_preimage measurableSet_Iio (hm hf)]
    have : (fun x ↦ 2 * a - x) ⁻¹' Iio a = Ioi a := by
      ext x; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro <;> linarith
    rw [this]
    refine lintegral_congr fun x ↦ ?_
    rw [eNorm_smul, eNorm_smul, show 2 * a - x - a = -(x - a) by ring, eNorm_neg]
  have h₃ : ∫⁻ x, ‖f' x‖ₑ ∂gaussianReal a v = ∫⁻ x, ‖f x‖ₑ ∂gaussianReal a v :=
    hmp.lintegral_comp hf.continuous.eNorm.measurable
  have h₄ : ∫⁻ x, ‖deriv f' x‖ₑ ∂gaussianReal a v = ∫⁻ x, ‖deriv f x‖ₑ ∂gaussianReal a v := by
    rw [← hmp.lintegral_comp (stronglyMeasurable_deriv f).eNorm]
    refine lintegral_congr fun x ↦ ?_
    rw [show deriv f' x = -deriv f (2 * a - x) from deriv_comp_const_sub f (2 * a) x, eNorm_neg]
  -- The Gaussian gives no mass to the common endpoint.
  have := nullSingletonClass_gaussianReal (μ := a) hv
  rw [← lintegral_add_compl _ measurableSet_Ioi, compl_Ioi,
    ← restrict_Iio_eq_restrict_Iic, hL, two_mul, add_mul]
  refine add_le_add (hR f hf) ((hR f' hf').trans_eq ?_)
  rw [h₃, h₄]

/-- **Gaussian integration by parts** for a function of one real Gaussian variable with values in a
Banach space. If `f` is differentiable and `f`, `f'` are integrable for `N(a, v)`, then
`𝔼[(ξ - a) f(ξ)] = v 𝔼[f'(ξ)]`. For `v = 0` both sides vanish. -/
@[blueprint "thm:gaussian-ibp-scalar"
  (title := /-- Gaussian integration by parts, scalar case -/)
  (statement := /-- Let $\xi\sim N(a,v)$ with $v\ge0$ and let $f$ be a differentiable function on $\mathbb R$ with values in a Banach space such that $f(\xi)$ and $f'(\xi)$ are integrable. Then $\mathbb E[(\xi-a)f(\xi)]=v\,\mathbb E[f'(\xi)]$. -/)
  (proof := /-- By \cref{lem:gaussian-first-moment} the left side is integrable. Integrate by parts against the density, using \cref{lem:gaussian-pdf-deriv,lem:gaussian-integrable-density}. -/)
  (latexEnv := "theorem")]
theorem integral_sub_smul_gaussianReal (a : ℝ) (v : ℝ≥0) {f : ℝ → F} (hf : Differentiable ℝ f)
    (hfi : Integrable f (gaussianReal a v)) (hdf : Integrable (deriv f) (gaussianReal a v)) :
    ∫ x, (x - a) • f x ∂gaussianReal a v = (v : ℝ) • ∫ x, deriv f x ∂gaussianReal a v := by
  rcases eq_or_ne v 0 with rfl | hv
  · have hm : StronglyMeasurable fun x : ℝ ↦ (x - a) • f x :=
      ((continuous_id.sub continuous_const).smul hf.continuous).stronglyMeasurable
    rw [gaussianReal_zero_var, integral_dirac' _ _ hm]
    simp
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hv
  obtain ⟨C, hC, h⟩ := exists_lintegral_sub_smul_le (F := F) a hv
  have hxf : Integrable (fun x ↦ (x - a) • f x) (gaussianReal a v) :=
    ⟨((continuous_id.sub continuous_const).smul hf.continuous).aestronglyMeasurable,
      (h f hf).trans_lt (ENNReal.mul_lt_top hC.lt_top (ENNReal.add_lt_top.2 ⟨hfi.2, hdf.2⟩))⟩
  set p := gaussianPDFReal a v
  have hfp : Integrable (fun x ↦ (-(x - a) / (v : ℝ) * p x) • f x) := by
    refine (((integrable_gaussianReal_iff hv).1 hxf).smul (-(v : ℝ)⁻¹)).congr
      (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.smul_apply, smul_smul]
    congr 1
    ring
  have hparts : ∫ x, p x • deriv f x = -∫ x, (-(x - a) / (v : ℝ) * p x) • f x := by
    simpa only [ContinuousLinearMap.lsmul_apply] using
      integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (u := p) (v := f)
      (u' := fun x ↦ -(x - a) / (v : ℝ) * p x) (v' := deriv f)
      (fun x _ ↦ hasDerivAt_gaussianPDFReal a v x) (fun x _ ↦ (hf x).hasDerivAt)
      (by simpa only [ContinuousLinearMap.lsmul_apply] using (integrable_gaussianReal_iff hv).1 hdf)
      (by simpa only [ContinuousLinearMap.lsmul_apply] using hfp)
      (by simpa only [ContinuousLinearMap.lsmul_apply] using (integrable_gaussianReal_iff hv).1 hfi)
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv, hparts,
    smul_neg, ← neg_smul, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_smul, p]
  congr 1
  field_simp

/-- Scalar integration by parts in the second variable of a product. -/
@[blueprint "lem:gaussian-ibp-product"
  (title := /-- Integration by parts in one variable of a product -/)
  (statement := /-- Let $v>0$, let $\nu$ be an s-finite measure and $g(y,\cdot)$ differentiable for every $y$. If $g$ and $\partial_xg$ are integrable for $\nu\otimes N(a,v)$, then so is $(x-a)g(y,x)$, and its integral is $v$ times that of $\partial_xg$. -/)
  (proof := /-- Integrate the bound of \cref{lem:gaussian-first-moment} and the identity of \cref{thm:gaussian-ibp-scalar} over $y$. -/)
  (latexEnv := "lemma")]
private theorem integral_prod_sub_smul_gaussianReal {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [SFinite ν] (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {g : α → ℝ → F}
    (hg : ∀ y, Differentiable ℝ (g y))
    (h₁ : Integrable (fun p ↦ g p.1 p.2) (ν.prod (gaussianReal a v)))
    (h₂ : Integrable (fun p ↦ deriv (g p.1) p.2) (ν.prod (gaussianReal a v))) :
    Integrable (fun p ↦ (p.2 - a) • g p.1 p.2) (ν.prod (gaussianReal a v)) ∧
      ∫ p, (p.2 - a) • g p.1 p.2 ∂ν.prod (gaussianReal a v) =
        (v : ℝ) • ∫ p, deriv (g p.1) p.2 ∂ν.prod (gaussianReal a v) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_sub_smul_le (F := F) a hv
  have hm : AEStronglyMeasurable (fun p : α × ℝ ↦ (p.2 - a) • g p.1 p.2)
      (ν.prod (gaussianReal a v)) :=
    (measurable_snd.sub_const a).aestronglyMeasurable.smul h₁.1
  have h₃ : Integrable (fun p ↦ (p.2 - a) • g p.1 p.2) (ν.prod (gaussianReal a v)) := by
    refine ⟨hm, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm]
    calc ∫⁻ y, ∫⁻ x, ‖(x - a) • g y x‖ₑ ∂gaussianReal a v ∂ν
        ≤ ∫⁻ y, C * (∫⁻ x, ‖g y x‖ₑ ∂gaussianReal a v +
            ∫⁻ x, ‖deriv (g y) x‖ₑ ∂gaussianReal a v) ∂ν := lintegral_mono fun y ↦ h _ (hg y)
      _ = C * (∫⁻ p, ‖g p.1 p.2‖ₑ ∂ν.prod (gaussianReal a v) +
            ∫⁻ p, ‖deriv (g p.1) p.2‖ₑ ∂ν.prod (gaussianReal a v)) := by
          rw [lintegral_const_mul' _ _ hC, lintegral_add_left' h₁.1.eNorm.lintegral_prod_right',
            lintegral_prod _ h₁.1.eNorm, lintegral_prod _ h₂.1.eNorm]
      _ < ∞ := ENNReal.mul_lt_top hC.lt_top (ENNReal.add_lt_top.2 ⟨h₁.2, h₂.2⟩)
  refine ⟨h₃, ?_⟩
  rw [integral_prod _ h₃, integral_prod _ h₂, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [h₁.prod_right_ae, h₂.prod_right_ae] with y hy₁ hy₂
  exact integral_sub_smul_gaussianReal a v (hg y) hy₁ hy₂

end Scalar

namespace HasGaussianLaw

variable {Ω E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {X : Ω → E}

section Vector

variable [CompleteSpace E] [SecondCountableTopology E]

-- leanbrowse: supporting = covariance vector
/-- The covariance vector of a linear functional is a Bochner integral. -/
@[blueprint "lem:gaussian-covariance-vector"
  (title := /-- Covariance vector -/)
  (statement := /-- Let $X$ be a Gaussian vector in a separable Banach space $E$ and $L\in E^*$. The vector $c=\mathbb E[(L(X)-\mathbb E L(X))\,X]$ satisfies $L'(c)=\operatorname{Cov}(L'(X),L(X))$ for every $L'\in E^*$. -/)
  (proof := /-- Continuous linear functionals commute with the Bochner integral, and $L(X)-\mathbb EL(X)$ is centred. -/)
  (latexEnv := "lemma")]
theorem dual_integral_sub_smul (hX : HasGaussianLaw X P) (L L' : StrongDual ℝ E) :
    L' (∫ ω, (L (X ω) - ∫ ω', L (X ω') ∂P) • X ω ∂P) =
      cov[fun ω ↦ L' (X ω), fun ω ↦ L (X ω); P] := by
  have := hX.isProbabilityMeasure
  have hL (L : StrongDual ℝ E) : MemLp (fun ω ↦ L (X ω)) 2 P := (hX.map_fun L).memLp_two
  have hL₀ : MemLp (fun ω ↦ L (X ω) - ∫ ω', L (X ω') ∂P) 2 P := (hL L).sub (memLp_const _)
  have hi : Integrable (fun ω ↦ (L (X ω) - ∫ ω', L (X ω') ∂P) • X ω) P :=
    (MemLp.smul (r := 1) hL₀ hX.memLp_two).integrable le_rfl
  rw [← L'.integral_comp_comm hi,
    covariance_eq_sub (hL L') (hL L)]
  simp only [map_smul, smul_eq_mul, sub_mul]
  have hi' : Integrable (fun ω ↦ L (X ω) * L' (X ω)) P := (hL L).integrable_mul (hL L')
  rw [integral_sub hi' ((hL L').integrable one_le_two |>.const_mul _), integral_const_mul]
  simp only [Pi.mul_apply, mul_comm]

/-- Subtracting from a Gaussian vector its component along the covariance vector of `L` gives a
vector independent of `L X`. -/
@[blueprint "lem:gaussian-independent-remainder"
  (title := /-- Independent remainder -/)
  (statement := /-- Let $X$ be a Gaussian vector, $L\in E^*$ with covariance vector $c$, and $L(c)\ne0$. Then $X-L(X)L(c)^{-1}c$ and $L(X)$ are independent. -/)
  (proof := /-- The two are jointly Gaussian and uncorrelated. -/)
  (latexEnv := "lemma")]
private theorem indepFun_sub_smul (hX : HasGaussianLaw X P) (L : StrongDual ℝ E)
    {c : E} (hc : ∀ L' : StrongDual ℝ E, L' c = cov[fun ω ↦ L' (X ω), fun ω ↦ L (X ω); P])
    (hLc : L c ≠ 0) :
    IndepFun (fun ω ↦ X ω - L (X ω) • (L c)⁻¹ • c) (fun ω ↦ L (X ω)) P := by
  have := hX.isProbabilityMeasure
  have hXY : HasGaussianLaw (fun ω ↦ (X ω - L (X ω) • (L c)⁻¹ • c, L (X ω))) P := by
    simpa using hX.map_fun ((ContinuousLinearMap.id ℝ E - L.smulRight ((L c)⁻¹ • c)).prod L)
  refine hXY.indepFun_of_covariance_strongDual fun L₂ L₁ ↦ ?_
  have h₁ (t : ℝ) : L₁ t = t * L₁ 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h₂ : (L₂ ∘ fun ω ↦ X ω - L (X ω) • (L c)⁻¹ • c) =
      (fun ω ↦ L₂ (X ω)) - fun ω ↦ ((L c)⁻¹ * L₂ c) * L (X ω) := by
    ext ω
    simp only [Function.comp_apply, Pi.sub_apply, map_sub, map_smul, smul_eq_mul]
    ring
  have hmem (L' : StrongDual ℝ E) : MemLp (fun ω ↦ L' (X ω)) 2 P := (hX.map_fun L').memLp_two
  have h₃ : (L₁ ∘ fun ω ↦ L (X ω)) = fun ω ↦ L (X ω) * L₁ 1 := funext fun ω ↦ h₁ _
  rw [h₂, h₃, covariance_mul_const_right, covariance_sub_left (hmem L₂)
    ((hmem L).const_mul _) (hmem L), covariance_const_mul_left, ← hc, ← hc]
  field_simp
  ring

variable [CompleteSpace F]

/-- The nondegenerate case of `integral_dual_sub_smul`. -/
@[blueprint "lem:gaussian-ibp-nondegenerate"
  (title := /-- Integration by parts along a non-constant functional -/)
  (statement := /-- Let $X$ be a Gaussian vector, $L\in E^*$ with covariance vector $c$ and $L(c)\ne0$, and $f$ differentiable with $f(X)$ and $f'(X)c$ integrable. Then $(L(X)-\mathbb EL(X))f(X)$ is integrable with integral $\mathbb E[f'(X)c]$. -/)
  (proof := /-- Put $u=L(c)^{-1}c$ and write $X=(X-L(X)u)+L(X)u$. By \cref{lem:gaussian-independent-remainder} the two summands are independent, so \cref{lem:gaussian-ibp-product} applies to $g(y,s)=f(y+su)$. -/)
  (latexEnv := "lemma")]
private theorem integral_dual_sub_smul_of_ne_zero (hX : HasGaussianLaw X P) (L : StrongDual ℝ E)
    {c : E} (hc : ∀ L' : StrongDual ℝ E, L' c = cov[fun ω ↦ L' (X ω), fun ω ↦ L (X ω); P])
    (hLc : L c ≠ 0) {f : E → F} (hf : Differentiable ℝ f)
    (hfi : Integrable (fun ω ↦ f (X ω)) P) (hdf : Integrable (fun ω ↦ fderiv ℝ f (X ω) c) P) :
    Integrable (fun ω ↦ (L (X ω) - ∫ ω', L (X ω') ∂P) • f (X ω)) P ∧
      ∫ ω, (L (X ω) - ∫ ω', L (X ω') ∂P) • f (X ω) ∂P = ∫ ω, fderiv ℝ f (X ω) c ∂P := by
  have := hX.isProbabilityMeasure
  set a := ∫ ω, L (X ω) ∂P
  set u : E := (L c)⁻¹ • c with hu
  have hcu : c = L c • u := by rw [hu, smul_smul, mul_inv_cancel₀ hLc, one_smul]
  set v : ℝ≥0 := Var[fun ω ↦ L (X ω); P].toNNReal
  have hv : (v : ℝ) = L c := by
    rw [Real.coe_toNNReal _ (variance_nonneg _ _), ← covariance_self (by fun_prop), ← hc]
  have hlaw : P.map (fun ω ↦ L (X ω)) = gaussianReal a v := (hX.map_fun L).map_eq_gaussianReal
  set φ : Ω → E × ℝ := fun ω ↦ (X ω - L (X ω) • u, L (X ω))
  have hφ : AEMeasurable φ P := by fun_prop
  have hprod : P.map φ = (P.map fun ω ↦ X ω - L (X ω) • u).prod (gaussianReal a v) := by
    rw [← hlaw]
    exact (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1
      (hX.indepFun_sub_smul L hc hLc)
  set g : E → ℝ → F := fun y s ↦ f (y + s • u)
  have hg : Continuous (Function.uncurry g) := hf.continuous.comp (by fun_prop)
  have hderiv (y : E) (s : ℝ) : deriv (g y) s = fderiv ℝ f (y + s • u) u := by
    have h := ((hasDerivAt_id s).smul_const u).const_add y
    simpa [g, Function.comp_def] using ((hf _).hasFDerivAt.comp_hasDerivAt s h).deriv
  have hm₁ : StronglyMeasurable fun p : E × ℝ ↦ g p.1 p.2 := hg.stronglyMeasurable
  have hm₂ : StronglyMeasurable fun p : E × ℝ ↦ deriv (g p.1) p.2 :=
    stronglyMeasurable_deriv_with_param hg
  have hφ₁ (ω : Ω) : g (φ ω).1 (φ ω).2 = f (X ω) := by simp [g, φ]
  have hφ₂ (ω : Ω) : fderiv ℝ f (X ω) c = L c • deriv (g (φ ω).1) (φ ω).2 := by
    simp only [φ, hderiv, sub_add_cancel]
    rw [← map_smul, ← hcu]
  have hi₁ : Integrable (fun p : E × ℝ ↦ g p.1 p.2) (P.map φ) := by
    rw [integrable_map_measure hm₁.aestronglyMeasurable hφ]
    simpa only [Function.comp_def, hφ₁] using hfi
  have hi₂ : Integrable (fun p : E × ℝ ↦ deriv (g p.1) p.2) (P.map φ) := by
    rw [integrable_map_measure hm₂.aestronglyMeasurable hφ]
    simp only [hφ₂] at hdf
    exact (integrable_smul_iff hLc _).1 hdf
  rw [hprod] at hi₁ hi₂
  obtain ⟨h₃, h₄⟩ := integral_prod_sub_smul_gaussianReal a
    (NNReal.coe_ne_zero.1 (hv.trans_ne hLc)) (g := g)
    (fun y s ↦ (hf _).comp s ((differentiableAt_id.smul_const u).const_add y)) hi₁ hi₂
  rw [← hprod] at h₃ h₄
  constructor
  · simpa only [Function.comp_def, hφ₁] using h₃.comp_aemeasurable hφ
  · rw [integral_map hφ h₃.1, integral_map hφ hm₂.aestronglyMeasurable, hv, ← integral_smul] at h₄
    simpa only [hφ₁, ← hφ₂] using h₄

omit [CompleteSpace E] [SecondCountableTopology E] [CompleteSpace F] in
/-- The case of `integral_dual_sub_smul` in which `L X` is almost surely constant. -/
@[blueprint "lem:gaussian-degenerate-functional"
  (title := /-- A functional of variance zero -/)
  (statement := /-- If $L\in E^*$ has covariance vector $c$ under a Gaussian vector $X$ and $L(c)=0$, then $L(X)=\mathbb EL(X)$ almost surely and $c=0$. -/)
  (proof := /-- $L(c)$ is the variance of $L(X)$. Hence every covariance with $L(X)$ vanishes, and functionals separate points. -/)
  (latexEnv := "lemma")]
private theorem ae_eq_integral_and_eq_zero (hX : HasGaussianLaw X P) (L : StrongDual ℝ E)
    {c : E} (hc : ∀ L' : StrongDual ℝ E, L' c = cov[fun ω ↦ L' (X ω), fun ω ↦ L (X ω); P])
    (hLc : L c = 0) : (∀ᵐ ω ∂P, L (X ω) = ∫ ω', L (X ω') ∂P) ∧ c = 0 := by
  have := hX.isProbabilityMeasure
  have hvar : Var[fun ω ↦ L (X ω); P] = 0 := by
    rw [← covariance_self (by fun_prop), ← hc, hLc]
  have hae := ae_eq_integral_of_variance_eq_zero (hX.map_fun L).memLp_two hvar
  refine ⟨hae, SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun L' ↦ ?_⟩
  rw [hc, covariance]
  exact integral_eq_zero_of_ae (hae.mono fun ω hω ↦ by simp [hω])

/-- If `f X` and `f' X c` are integrable, then so is `(L X - 𝔼[L X]) • f X`. Here `c` is the
covariance vector of `L`. -/
@[blueprint "lem:gaussian-ibp-integrable"
  (title := /-- Integrability in Gaussian integration by parts -/)
  (statement := /-- Let $X$ be a Gaussian vector, $L\in E^*$ with covariance vector $c$, and $f$ differentiable with $f(X)$ and $f'(X)c$ integrable. Then $(L(X)-\mathbb EL(X))f(X)$ is integrable. -/)
  (proof := /-- Combine \cref{lem:gaussian-ibp-nondegenerate,lem:gaussian-degenerate-functional}. -/)
  (latexEnv := "lemma")]
theorem integrable_dual_sub_smul (hX : HasGaussianLaw X P) (L : StrongDual ℝ E) {c : E}
    (hc : ∀ L' : StrongDual ℝ E, L' c = cov[fun ω ↦ L' (X ω), fun ω ↦ L (X ω); P])
    {f : E → F} (hf : Differentiable ℝ f) (hfi : Integrable (fun ω ↦ f (X ω)) P)
    (hdf : Integrable (fun ω ↦ fderiv ℝ f (X ω) c) P) :
    Integrable (fun ω ↦ (L (X ω) - ∫ ω', L (X ω') ∂P) • f (X ω)) P := by
  rcases ne_or_eq (L c) 0 with hLc | hLc
  · exact (integral_dual_sub_smul_of_ne_zero hX L hc hLc hf hfi hdf).1
  · refine (integrable_zero Ω F P).congr ?_
    filter_upwards [(ae_eq_integral_and_eq_zero hX L hc hLc).1] with ω hω
    simp [hω]

/-- **Gaussian integration by parts.** Let `X` be a Gaussian random vector, `L` a continuous linear
functional and `c` its covariance vector, characterized by `L' c = cov[L' X, L X]` for every
continuous linear functional `L'`. If `f` is differentiable and `f X`, `f' X c` are integrable, then
`𝔼[(L X - 𝔼[L X]) • f X] = 𝔼[f' X c]`. The covariance of `X` may be singular. -/
@[blueprint "thm:gaussian-ibp"
  (title := /-- Gaussian integration by parts -/)
  (statement := /-- Let $X$ be a Gaussian vector in a separable Banach space $E$, let $L\in E^*$, and let $c\in E$ satisfy $L'(c)=\operatorname{Cov}(L'(X),L(X))$ for all $L'\in E^*$. Let $f$ be a differentiable map from $E$ to a Banach space such that $f(X)$ and $f'(X)c$ are integrable. Then $\mathbb E[(L(X)-\mathbb EL(X))\,f(X)]=\mathbb E[f'(X)c]$. -/)
  (proof := /-- If $L(c)\ne0$ this is \cref{lem:gaussian-ibp-nondegenerate}. If $L(c)=0$, both sides vanish by \cref{lem:gaussian-degenerate-functional}. -/)
  (latexEnv := "theorem")]
theorem integral_dual_sub_smul (hX : HasGaussianLaw X P) (L : StrongDual ℝ E) {c : E}
    (hc : ∀ L' : StrongDual ℝ E, L' c = cov[fun ω ↦ L' (X ω), fun ω ↦ L (X ω); P])
    {f : E → F} (hf : Differentiable ℝ f) (hfi : Integrable (fun ω ↦ f (X ω)) P)
    (hdf : Integrable (fun ω ↦ fderiv ℝ f (X ω) c) P) :
    ∫ ω, (L (X ω) - ∫ ω', L (X ω') ∂P) • f (X ω) ∂P = ∫ ω, fderiv ℝ f (X ω) c ∂P := by
  rcases ne_or_eq (L c) 0 with hLc | hLc
  · exact (integral_dual_sub_smul_of_ne_zero hX L hc hLc hf hfi hdf).2
  · obtain ⟨hae, rfl⟩ := ae_eq_integral_and_eq_zero hX L hc hLc
    rw [integral_eq_zero_of_ae (hae.mono fun ω hω ↦ by simp [hω])]
    simp

omit [CompleteSpace F] [NormedSpace ℝ F] in
/-- A function of at most exponential growth of a Gaussian vector is integrable. In particular this
holds for polynomials. -/
@[blueprint "lem:gaussian-exponential-growth"
  (title := /-- Functions of exponential growth are integrable -/)
  (statement := /-- Let $X$ be a Gaussian vector in a separable Banach space and $f$ measurable with $\|f(x)\|\le A e^{b\|x\|}$ for all $x$. Then $f(X)$ is integrable. -/)
  (proof := /-- By Fernique's theorem $e^{\delta\|X\|^2}$ is integrable for some $\delta>0$, and $b r\le\delta r^2+b^2/(4\delta)$. -/)
  (latexEnv := "lemma")]
theorem integrable_comp_of_norm_le_exp (hX : HasGaussianLaw X P) {f : E → F}
    (hf : AEStronglyMeasurable f (P.map X)) {A b : ℝ} (h : ∀ x, ‖f x‖ ≤ A * exp (b * ‖x‖)) :
    Integrable (fun ω ↦ f (X ω)) P := by
  have := hX.isGaussian_map
  obtain ⟨δ, hδ, hi⟩ := IsGaussian.exists_integrable_exp_sq (P.map X)
  refine Integrable.comp_aemeasurable (g := f) ?_ hX.aemeasurable
  refine (hi.const_mul (|A| * exp (b ^ 2 / (4 * δ)))).mono' hf (ae_of_all _ fun x ↦ ?_)
  refine (h x).trans ?_
  rw [mul_assoc, ← exp_add]
  refine mul_le_mul (le_abs_self A) (exp_le_exp.2 ?_) (exp_pos _).le (abs_nonneg A)
  have : b ^ 2 / (4 * δ) + δ * ‖x‖ ^ 2 - b * ‖x‖ = (b - 2 * δ * ‖x‖) ^ 2 / (4 * δ) := by
    field_simp; ring
  linarith [show 0 ≤ (b - 2 * δ * ‖x‖) ^ 2 / (4 * δ) by positivity]

end Vector

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate expansion of a continuous linear map on `ι → ℝ`. -/
-- leanbrowse: supporting = coordinate expansion
@[blueprint "lem:clm-pi-expansion"
  (title := /-- Coordinate expansion -/)
  (statement := /-- For linear $T$ on $\mathbb R^n$, $Tx=\sum_jx_jTe_j$. -/)
  (proof := /-- Expand $x$ in the standard basis. -/)
  (latexEnv := "lemma")]
theorem _root_.ContinuousLinearMap.pi_apply_eq_sum_single (T : (ι → ℝ) →L[ℝ] F) (x : ι → ℝ) :
    T x = ∑ j, x j • T (Pi.single j 1) := by
  conv_lhs => rw [← (Pi.basisFun ℝ ι).sum_repr x]
  simp

variable [CompleteSpace F] {X : Ω → ι → ℝ}

/-- **Gaussian integration by parts in coordinates.** Let `X i`, `i ∈ ι`, be a finite jointly
Gaussian family of real random variables. If `f` is differentiable and `f X`, `∂ⱼ f X` are
integrable, then `𝔼[(X i - 𝔼[X i]) • f X] = ∑ j, cov[X i, X j] • 𝔼[∂ⱼ f X]`. The covariance may be
singular. -/
@[blueprint "thm:gaussian-ibp-coordinates"
  (title := /-- Gaussian integration by parts in coordinates -/)
  (statement := /-- Let $X=(X_1,\dots,X_n)$ be a Gaussian vector and $f$ a differentiable map from $\mathbb R^n$ to a Banach space such that $f(X)$ and all $\partial_jf(X)$ are integrable. Then $\mathbb E[(X_i-\mathbb EX_i)f(X)]=\sum_j\operatorname{Cov}(X_i,X_j)\,\mathbb E[\partial_jf(X)]$. -/)
  (proof := /-- The covariance vector of the $i$-th coordinate is $\sum_j\operatorname{Cov}(X_j,X_i)e_j$. Apply \cref{thm:gaussian-ibp}. -/)
  (latexEnv := "theorem")]
theorem integral_eval_sub_smul (hX : HasGaussianLaw X P) {f : (ι → ℝ) → F}
    (hf : Differentiable ℝ f) (i : ι) (hfi : Integrable (fun ω ↦ f (X ω)) P)
    (hdf : ∀ j, Integrable (fun ω ↦ fderiv ℝ f (X ω) (Pi.single j 1)) P) :
    ∫ ω, (X ω i - ∫ ω', X ω' i ∂P) • f (X ω) ∂P =
      ∑ j, cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] • ∫ ω, fderiv ℝ f (X ω) (Pi.single j 1) ∂P := by
  have := hX.isProbabilityMeasure
  have hmem (j : ι) : MemLp (fun ω ↦ X ω j) 2 P := (hX.eval j).memLp_two
  set c : ι → ℝ := fun j ↦ cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P]
  have hc (L' : StrongDual ℝ (ι → ℝ)) :
      L' c = cov[fun ω ↦ L' (X ω),
        fun ω ↦ ContinuousLinearMap.proj (R := ℝ) i (X ω); P] := by
    have hL' : (fun ω ↦ L' (X ω)) = fun ω ↦ ∑ j, X ω j * L' (Pi.single j 1) :=
      funext fun ω ↦ L'.pi_apply_eq_sum_single (X ω)
    simp only [ContinuousLinearMap.proj_apply]
    rw [hL', L'.pi_apply_eq_sum_single c,
      covariance_fun_sum_left (fun j ↦ (hmem j).mul_const _) (hmem i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_mul_const_left, covariance_comm, smul_eq_mul]
  have h := hX.integral_dual_sub_smul (ContinuousLinearMap.proj (R := ℝ) i) hc hf hfi
    (by simp only [ContinuousLinearMap.pi_apply_eq_sum_single _ c]
        exact integrable_finsetSum _ fun j _ ↦ (hdf j).smul _)
  simp only [ContinuousLinearMap.proj_apply] at h
  rw [h]
  simp only [ContinuousLinearMap.pi_apply_eq_sum_single _ c]
  rw [integral_finsetSum _ fun j _ ↦ (hdf j).fun_smul (c j)]
  simp only [c, integral_smul]

/-- **Gaussian integration by parts** for a centred Gaussian vector and a continuously
differentiable function that grows, together with its derivative, at most exponentially:
`𝔼[X i • f X] = ∑ j, cov[X i, X j] • 𝔼[∂ⱼ f X]`. Polynomials are covered. -/
@[blueprint "cor:gaussian-ibp-growth"
  (title := /-- Integration by parts under exponential growth -/)
  (statement := /-- Let $X$ be a centred Gaussian vector in $\mathbb R^n$ and $f$ a $C^1$ map from $\mathbb R^n$ to a Banach space with $\|f(x)\|\le A e^{b\|x\|}$ and $\|f'(x)\|\le A e^{b\|x\|}$. Then $\mathbb E[X_if(X)]=\sum_j\operatorname{Cov}(X_i,X_j)\,\mathbb E[\partial_jf(X)]$. -/)
  (proof := /-- By \cref{lem:gaussian-exponential-growth} the hypotheses of \cref{thm:gaussian-ibp-coordinates} hold. -/)
  (latexEnv := "corollary")]
theorem integral_eval_smul_of_norm_le_exp (hX : HasGaussianLaw X P)
    (h0 : ∀ i, ∫ ω, X ω i ∂P = 0) {f : (ι → ℝ) → F} (hf : ContDiff ℝ 1 f) {A b : ℝ}
    (hA : ∀ x, ‖f x‖ ≤ A * exp (b * ‖x‖)) (hA' : ∀ x, ‖fderiv ℝ f x‖ ≤ A * exp (b * ‖x‖)) (i : ι) :
    ∫ ω, X ω i • f (X ω) ∂P =
      ∑ j, cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] • ∫ ω, fderiv ℝ f (X ω) (Pi.single j 1) ∂P := by
  have h := hX.integral_eval_sub_smul (hf.differentiable one_ne_zero) i
    (hX.integrable_comp_of_norm_le_exp hf.continuous.aestronglyMeasurable hA) fun j ↦ by
      refine hX.integrable_comp_of_norm_le_exp (f := fun x ↦ fderiv ℝ f x (Pi.single j 1))
        (A := A) (b := b) ?_ fun x ↦ ?_
      · exact ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
      · refine ((fderiv ℝ f x).le_opNorm _).trans ?_
        rw [Pi.norm_single, norm_one, mul_one]
        exact hA' x
  simpa [h0] using h

end Coordinates

end HasGaussianLaw

end ProbabilityTheory

end

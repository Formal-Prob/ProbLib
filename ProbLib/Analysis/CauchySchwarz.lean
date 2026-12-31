/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Architect
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The Cauchy–Schwarz inequality with a dominating product

If the square of a function is at most a product `p * q`, then the square of its integral is at most
the product of the integrals of `p` and `q`. This is the Cauchy–Schwarz inequality without square
roots in the hypothesis and the conclusion.

## Main statements

* `MeasureTheory.lintegral_sq_le_of_sq_le_mul`: functions with values in `[0, ∞]`.
* `MeasureTheory.norm_integral_sq_le_of_sq_le_mul`: Bochner integrals.

## Tags

Cauchy–Schwarz inequality
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The Cauchy–Schwarz inequality for lower integrals, for a function whose square is dominated by a
product. The function `h` need not be measurable. -/
@[blueprint "lem:lintegral-sq-le-mul"
  (title := /-- Cauchy–Schwarz for lower integrals with a dominating product -/)
  (statement := /-- Let $f,g,h$ have values in $[0,\infty]$, let $f,g$ be almost everywhere measurable and $h^2\le fg$ almost everywhere. Then $\left(\int h\,d\mu\right)^2\le\int f\,d\mu\int g\,d\mu$. -/)
  (proof := /-- Hölder's inequality for $f^{1/2}$ and $g^{1/2}$. -/)
  (latexEnv := "lemma")]
theorem lintegral_sq_le_of_sq_le_mul {f g h : X → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) (hle : ∀ᵐ x ∂μ, h x ^ 2 ≤ f x * g x) :
    (∫⁻ x, h x ∂μ) ^ 2 ≤ (∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ := by
  have key (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := by
    rw [← ENNReal.rpow_mul]; norm_num
  have key' (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    rw [← ENNReal.rpow_two, key]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (.two_two) (hf.pow_const (1 / 2 : ℝ))
    (hg.pow_const (1 / 2 : ℝ))
  simp only [key] at hH
  have hroot : ∫⁻ x, h x ∂μ ≤ (∫⁻ x, f x ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ∂μ) ^ (1 / 2 : ℝ) := by
    refine (lintegral_mono_ae (hle.mono fun x hx ↦ ?_)).trans hH
    rw [Pi.mul_apply, ← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, key', key']
    exact hx
  calc
    _ ≤ _ := pow_le_pow_left₀ zero_le hroot 2
    _ = _ := by rw [mul_pow, key', key']

/-- The Cauchy–Schwarz inequality for a function whose square is dominated by a product of two
non-negative integrable functions. The measure is not assumed to be finite. If `f` is not
integrable, for example not measurable, its integral is `0` and the statement is trivial. -/
@[blueprint "lem:integral-sq-le-mul"
  (title := /-- Cauchy–Schwarz with a dominating product -/)
  (statement := /-- Let $p,q\ge0$ be integrable real functions and let $f$ have values in a real normed space with $|f|^2\le pq$ almost everywhere. Then $\left|\int f\,d\mu\right|^2\le\int p\,d\mu\int q\,d\mu$. -/)
  (proof := /-- The norm of the integral is at most the lower integral of the norm. Apply \cref{lem:lintegral-sq-le-mul} to $|f|$, $p$ and $q$. -/)
  (latexEnv := "lemma")]
theorem norm_integral_sq_le_of_sq_le_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {p q : X → ℝ} (hp : Integrable p μ) (hq : Integrable q μ) (hp0 : 0 ≤ᵐ[μ] p)
    (hq0 : 0 ≤ᵐ[μ] q) (h : ∀ᵐ x ∂μ, ‖f x‖ ^ 2 ≤ p x * q x) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ (∫ x, p x ∂μ) * ∫ x, q x ∂μ := by
  have hP := integral_nonneg_of_ae hp0
  have hQ := integral_nonneg_of_ae hq0
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hP hQ), ENNReal.ofReal_mul hP,
    ofReal_integral_eq_lintegral_ofReal hp hp0, ofReal_integral_eq_lintegral_ofReal hq hq0,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine (pow_le_pow_left₀ zero_le (eNorm_integral_le_lintegral_eNorm f) 2).trans
    (lintegral_sq_le_of_sq_le_mul hp.aemeasurable.ennreal_ofReal hq.aemeasurable.ennreal_ofReal ?_)
  filter_upwards [h, hp0] with x hx hpx
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hpx]
  exact ENNReal.ofReal_le_ofReal hx

end MeasureTheory

end

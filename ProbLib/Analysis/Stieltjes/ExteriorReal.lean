/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Stieltjes.Basic

import Architect
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import ProbLib.Analysis.Stieltjes.ExteriorComparison

/-!
# The real part of a raised exterior transform

A gap bounds the change of the real part by the imaginary part times the ratio of height
to gap. This estimate also allows the real argument to move by a small grid step.
-/

public section

open Complex Filter

namespace MeasureTheory

/-! ### Comparing a real evaluation with a raised test -/

/-- At equal real parts the kernel error is exactly the Poisson kernel times a height ratio. -/
@[blueprint "lem:raised-kernel"
  (title := /-- Real part of the raised kernel -/)
  (statement := /-- For $\eta>0$, $w-y,x-y\ge g>0$ and $z=w+i\eta$, $|1/(x-y)+\Re(1/(y-z))|\le |x-w|/g^2+(\eta/g)\Im(1/(y-z))$. -/)
  (proof := /-- Subtract the reciprocal at $w$ and expand \cref{lem:stieltjes-kernel,lem:stieltjes-kernel-im}. -/)
  (latexEnv := "lemma")]
private theorem abs_reciprocal_add_re_le {x w η g y : ℝ} (hη : 0 < η) (hg : 0 < g)
    (hx : g ≤ x - y) (hw : g ≤ w - y) :
    let z : ℂ := w + η * I
    |1 / (x - y) + (resolvent z y).re| ≤
      |x - w| / g ^ 2 + η / g * (resolvent z y).im := by
  intro z
  have hx' := hg.trans_le hx
  have hw' := hg.trans_le hw
  have him : (resolvent z y).im = η / ((w - y) ^ 2 + η ^ 2) := by
    rw [im_resolvent_real]
    simp [z, sub_sq, mul_comm]
    ring
  have he : 1 / (w - y) + (resolvent z y).re = η / (w - y) * (resolvent z y).im := by
    rw [him, resolvent_real_eq_inv, inv_re, normSq_apply]
    simp only [z, sub_re, sub_im, add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re,
      ofReal_im, mul_zero, zero_add, add_zero, sub_zero, zero_sub, mul_one,
      ← sq, show y - w = -(w - y) by ring, neg_sq]
    field_simp
    ring
  have hdiff : |1 / (x - y) - 1 / (w - y)| ≤ |x - w| / g ^ 2 := by
    rw [div_sub_div _ _ hx'.ne' hw'.ne', one_mul, mul_one, sub_sub_sub_cancel_right,
      abs_div, abs_sub_comm, abs_of_pos (mul_pos hx' hw'), sq]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (mul_le_mul hx hw hg.le hx'.le)
  rw [show 1 / (x - y) + (resolvent z y).re =
    (1 / (x - y) - 1 / (w - y)) + (1 / (w - y) + (resolvent z y).re) by ring]
  refine (abs_add_le _ _).trans (add_le_add hdiff ?_)
  rw [he, him, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hη.le hg hw) (by positivity)

/-- The real part costs a factor of height over gap times the imaginary part. -/
@[blueprint "lem:raised-exterior-real"
  (title := /-- Lowering an exterior transform -/)
  (statement := /-- Let $\mu$ be a probability measure, $z=w+i\eta$ with $\eta>0$ and $x-y,w-y\ge g>0$ almost surely. Then $|\int(x-y)^{-1}d\mu(y)+\Re m_\mu(z)|\le|x-w|/g^2+(\eta/g)\Im m_\mu(z)$. -/)
  (proof := /-- Integrate \cref{lem:raised-kernel} using \cref{lem:exterior-integrable,lem:stieltjes-integrable}. -/)
  (latexEnv := "lemma")]
theorem abs_integral_one_div_add_re_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {x w η g : ℝ}
    (hη : 0 < η) (hg : 0 < g) (hx : ∀ᵐ y ∂μ, g ≤ x - y) (hw : ∀ᵐ y ∂μ, g ≤ w - y) :
    let m := resolventTransform μ (w + η * I)
    |(∫ y, 1 / (x - y) ∂μ) + m.re| ≤ |x - w| / g ^ 2 + η / g * m.im := by
  let z : ℂ := w + η * I
  have hz : z.im ≠ 0 := by simpa [z] using hη.ne'
  have hr := integrable_resolvent_of_im_ne_zero (μ := μ) hz
  have hf := integrable_one_div_sub (μ := μ) (b := x - g)
    (hx.mono fun y hy ↦ by linarith) (by linarith : x - g < x)
  have h := integral_mono_ae (hf.add hr.re).abs
    ((integrable_const (|x - w| / g ^ 2)).add (hr.im.const_mul (η / g)))
    (show ∀ᵐ y ∂μ, |1 / (x - y) + (resolvent z y).re| ≤
        |x - w| / g ^ 2 + η / g * (resolvent z y).im from
      (hx.and hw).mono fun _ hy ↦ abs_reciprocal_add_re_le hη hg hy.1 hy.2)
  have ht := (abs_integral_le_integral_abs (f := (fun y ↦ 1 / (x - y)) +
    fun y ↦ (resolvent z y).re)).trans h
  simp only [Pi.add_apply, ← RCLike.re_eq_complex_re] at ht
  rw [integral_add hf hr.re, integral_add (integrable_const _) (hr.im.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at ht
  simpa only [resolventTransform_apply, ← RCLike.re_eq_complex_re, ← RCLike.im_eq_complex_im,
    integral_re hr, integral_im hr] using ht

end MeasureTheory

end

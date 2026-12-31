/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ResolventTransform

import Architect
import ProbLib.Analysis.Stieltjes.Basic

/-!
# The image of a symmetric measure under squaring

Let `μ` be a finite measure on the line that is invariant under `x ↦ -x`. The Stieltjes transform of
its image under `x ↦ x ^ 2` at the point `w ^ 2` is the transform of `μ` at `w`, divided by `w`.
This relates the singular values of a matrix `X` to the eigenvalues of `Xᴴ X`.

## Main statements

* `MeasureTheory.mul_resolventTransform_map_sq`: the formula.
* `Complex.exists_sq_eq_of_neg_mem_slitPlane`: every point outside `[0, ∞)` is the square of a point
  in the upper half-plane.

## Tags

Stieltjes transform, symmetric measure, square
-/

public section

open MeasureTheory

namespace Complex

/-- Every complex number outside `[0, ∞)` is the square of a number in the upper half-plane. -/
@[blueprint "lem:square-root-upper"
  (title := /-- Square roots in the upper half-plane -/)
  (statement := /-- Every $z\in\mathbb C\setminus[0,\infty)$ is of the form $z=w^2$ with $\operatorname{Im}w>0$. -/)
  (proof := /-- Take $w=i\sqrt{-z}$ with the principal branch of the root, whose real part is positive. -/)
  (latexEnv := "lemma")]
theorem exists_sq_eq_of_neg_mem_slitPlane {z : ℂ} (hz : -z ∈ slitPlane) :
    ∃ w : ℂ, 0 < w.im ∧ w ^ 2 = z ∧ w.im ^ 2 = (‖z‖ - z.re) / 2 := by
  have h1 : 0 < (‖z‖ - z.re) / 2 := by
    rcases hz with h | h
    · simp only [neg_re, Left.neg_pos_iff] at h
      linarith [norm_nonneg z]
    · have := abs_re_lt_norm.2 (by simpa using h : z.im ≠ 0)
      linarith [le_abs_self z.re]
  have h2 : (I * (-z) ^ (2⁻¹ : ℂ)).im = √((‖z‖ - z.re) / 2) := by
    simp [cpow_inv_two_re, sub_eq_add_neg]
  refine ⟨I * (-z) ^ (2⁻¹ : ℂ), h2 ▸ Real.sqrt_pos.2 h1, ?_, by rw [h2, Real.sq_sqrt h1.le]⟩
  rw [mul_pow, I_sq, cpow_ofNat_inv_pow]
  simp

/-- Square roots of the points of a compact set outside `[0, ∞)`, with uniform bounds. -/
@[blueprint "lem:square-root-compact"
  (title := /-- Square roots on compact sets -/)
  (statement := /-- For every compact set $K\subset\mathbb C\setminus[0,\infty)$ there are $\eta>0$ and $R$ such that every $z\in K$ is of the form $z=w^2$ with $\operatorname{Im}w\ge\eta$ and $|w|\le R$. -/)
  (proof := /-- For the root in \cref{lem:square-root-upper} the number $(\operatorname{Im}w)^2=\frac12(|z|-\operatorname{Re}z)$ is a positive continuous function of $z$, and $|w|^2=|z|$. -/)
  (latexEnv := "lemma")]
theorem exists_forall_exists_sq_eq {K : Set ℂ} (hK : IsCompact K) (h : ∀ z ∈ K, -z ∈ slitPlane) :
    ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, ∀ z ∈ K, ∃ w : ℂ, η ≤ w.im ∧ ‖w‖ ≤ R ∧ w ^ 2 = z := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, 0, by simp⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne
    (f := fun z : ℂ ↦ (‖z‖ - z.re) / 2) (by fun_prop)
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (f := fun z : ℂ ↦ z) continuousOn_id
  obtain ⟨w₀, hw₀, -, h₀⟩ := exists_sq_eq_of_neg_mem_slitPlane (h z₀ hz₀)
  refine ⟨w₀.im, hw₀, √R, fun z hz ↦ ?_⟩
  obtain ⟨w, hw, hwz, h1⟩ := exists_sq_eq_of_neg_mem_slitPlane (h z hz)
  refine ⟨w, (sq_le_sq₀ hw₀.le hw.le).1 (by rw [h₀, h1]; exact hmin hz), ?_, hwz⟩
  exact Real.le_sqrt_of_sq_le (by rw [← norm_pow, hwz]; exact hR z hz)

end Complex

namespace MeasureTheory

/-- The Stieltjes transform of the image of a symmetric measure under `x ↦ x ^ 2`. -/
@[blueprint "lem:stieltjes-square"
  (title := /-- Squaring a symmetric measure -/)
  (statement := /-- Let $\mu$ be a finite measure on $\mathbb R$ that is invariant under $x\mapsto-x$, let $\mu^{(2)}$ be its image under $x\mapsto x^2$, and $\operatorname{Im}w>0$. Then $w\int\frac{\mu^{(2)}(dx)}{x-w^2}=\int\frac{\mu(dx)}{x-w}$. -/)
  (proof := /-- $\frac{2w}{x^2-w^2}=\frac1{x-w}+\frac1{-x-w}$, and both terms have the same integral. -/)
  (latexEnv := "lemma")]
theorem mul_resolventTransform_map_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ.map (fun x ↦ -x) = μ) {w : ℂ} (hw : 0 < w.im) :
    w * resolventTransform (μ.map fun x ↦ x ^ 2) (w ^ 2) = resolventTransform μ w := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have h1 : resolventTransform μ w = -resolventTransform μ (-w) := by
    conv_lhs => rw [← hμ]
    exact resolventTransform_map_neg μ w
  have h2 : 2 * resolventTransform μ w = ∫ x : ℝ, (resolvent w x - resolvent (-w) x) ∂μ := by
    rw [integral_sub (integrable_resolvent_of_im_ne_zero hw.ne')
      (integrable_resolvent_of_im_ne_zero (by simpa using hw.ne')), ← resolventTransform_apply,
      ← resolventTransform_apply, two_mul]
    nth_rw 2 [h1]
    ring
  refine mul_left_cancel₀ (two_ne_zero' ℂ) ?_
  rw [h2, resolventTransform_eq_integral_inv, integral_map (by fun_prop) (by
    have : Measurable fun x : ℝ ↦ ((x : ℂ) - w ^ 2)⁻¹ := by fun_prop
    exact this.aestronglyMeasurable), ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have h3 := Complex.ofReal_sub_ne_zero hw.ne' x
  have h4 : (x : ℂ) + w ≠ 0 := by
    simpa using Complex.ofReal_sub_ne_zero (z := -w) (by simpa using hw.ne') x
  have h5 : ((x ^ 2 : ℝ) : ℂ) - w ^ 2 = (x - w) * (x + w) := by push_cast; ring
  simp only [Complex.resolvent_real_eq_inv, sub_neg_eq_add]
  rw [h5]
  field_simp
  ring

end MeasureTheory

end

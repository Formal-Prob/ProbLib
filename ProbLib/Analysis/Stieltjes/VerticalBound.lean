/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ResolventTransform

import Architect
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import ProbLib.Analysis.Stieltjes.VerticalLine

/-!
# Comparison of distribution functions on one vertical line

Let `μ` and `ν` be probability measures on `ℝ` with Stieltjes transforms `m_μ` and `m_ν`. We bound
the difference of the distribution functions at a point `E` by the difference of the transforms on
the vertical line `Re z = E`, above a height `η`. The transforms at other real parts do not enter.
Below the height `η` only a bound for `Im m_ν` on the part `η ≤ Im z ≤ 1` of the line is used, and
beyond the height `T` only the first absolute moments.

## Main statements

* `MeasureTheory.abs_measureReal_Iic_sub_le_of_vertical`: the comparison.

## Tags

Stieltjes transform, distribution function, counting function
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace MeasureTheory

/-! ### The kernel -/

private theorem continuous_inv_sq_add_sq (u : ℝ) {η : ℝ} (hη : 0 < η) :
    ContinuousOn (fun y : ℝ ↦ (u ^ 2 + y ^ 2)⁻¹) (Ici η) := by
  refine ContinuousOn.inv₀ (by fun_prop) fun y (hy : η ≤ y) ↦ ?_
  have : 0 < y := hη.trans_le hy
  positivity

/-- The arctangent in terms of kernels at heights above `η`. -/
private theorem abs_arctan_div_le (u : ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    |Real.arctan (η / u)| ≤ 5 * (η ^ 2 / (u ^ 2 + η ^ 2) +
      η * ∫ y in η..1, (u ^ 2 + y ^ 2)⁻¹) + 5 * η := by
  have hc := continuous_inv_sq_add_sq u hη
  have h0 : 0 ≤ ∫ y in η..1, (u ^ 2 + y ^ 2)⁻¹ :=
    intervalIntegral.integral_nonneg hη1 fun y _ ↦ by positivity
  rcases le_or_gt |u| η with h1 | h1
  · have h2 : (1 : ℝ) / 2 ≤ η ^ 2 / (u ^ 2 + η ^ 2) := by
      rw [div_le_div_iff₀ two_pos (by positivity)]
      nlinarith [sq_abs u, abs_nonneg u]
    have h3 := (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan (η / u), Real.arctan_lt_pi_div_two _⟩).le
    nlinarith [Real.pi_lt_d2, mul_nonneg hη.le h0]
  have hu : 0 < |u| := hη.trans h1
  have h2 : |Real.arctan (η / u)| ≤ η / |u| := by
    simpa [abs_div, abs_of_pos hη] using Real.abs_arctan_le_abs (x := η / u)
  have h3 : 0 ≤ η ^ 2 / (u ^ 2 + η ^ 2) := by positivity
  rcases le_or_gt (2 * |u|) 1 with h4 | h4
  · have h5 : (5 * |u|)⁻¹ ≤ ∫ y in η..1, (u ^ 2 + y ^ 2)⁻¹ := by
      calc (5 * |u|)⁻¹ = ∫ _y in |u|..2 * |u|, (5 * |u| ^ 2)⁻¹ := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            field_simp
            ring
        _ ≤ ∫ y in |u|..2 * |u|, (u ^ 2 + y ^ 2)⁻¹ := by
            refine intervalIntegral.integral_mono_on (by linarith) (by simp)
              ((hc.mono ?_).intervalIntegrable) fun y hy ↦ ?_
            · rw [uIcc_of_le (by linarith)]
              exact fun y hy ↦ h1.le.trans hy.1
            · have : 0 < y := hu.trans_le hy.1
              gcongr
              nlinarith [sq_abs u, hy.2, pow_le_pow_left₀ this.le hy.2 2]
        _ ≤ _ := intervalIntegral.integral_mono_interval h1.le (by linarith) h4
            (.of_forall fun y ↦ by positivity)
            ((hc.mono (by rw [uIcc_of_le hη1]; exact fun y hy ↦ hy.1)).intervalIntegrable)
    have h6 : η / |u| = 5 * (η * (5 * |u|)⁻¹) := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h5 hη.le]
  · have h5 : η / |u| ≤ 2 * η := by
      rw [div_le_iff₀ hu]
      nlinarith
    nlinarith [mul_nonneg hη.le h0]

/-- The remainder of the arctangent integral at large heights. -/
private theorem abs_arctan_div_sub_le (u : ℝ) {T R : ℝ} (hT : 0 < T) (hR : T ≤ R) :
    |Real.arctan (R / u) - Real.arctan (T / u)| ≤ T⁻¹ * |u| := by
  have key {v : ℝ} (hv : 0 < v) : |Real.arctan (R / v) - Real.arctan (T / v)| ≤ T⁻¹ * v := by
    have h1 : Real.arctan (T / v) ≤ Real.arctan (R / v) :=
      Real.arctan_le_arctan_iff.2 (by gcongr)
    have h2 := Real.arctan_inv_of_pos (div_pos hT hv)
    have h3 := Real.arctan_le_self (div_pos hv hT).le
    rw [inv_div] at h2
    rw [abs_of_nonneg (sub_nonneg.2 h1), inv_mul_eq_div]
    linarith [Real.arctan_lt_pi_div_two (R / v)]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have h := key (neg_pos.2 hu)
    rw [div_neg, div_neg, Real.arctan_neg, Real.arctan_neg, neg_sub_neg, abs_sub_comm] at h
    rwa [abs_of_neg hu]
  · simp
  · rw [abs_of_pos hu]
    exact key hu

/-! ### One measure -/

variable {μ ν : Measure ℝ}

private theorem continuousOn_resolventTransform_vertical (μ : Measure ℝ) [IsFiniteMeasure μ]
    (E : ℝ) : ContinuousOn (fun y : ℝ ↦ resolventTransform μ (E + y * I)) (Ioi 0) := by
  intro y (hy : 0 < y)
  have h : ((E : ℂ) + y * I).im ≠ 0 := by simpa using hy.ne'
  exact ((continuousAt_resolventTransform h).comp (f := fun y : ℝ ↦ (E : ℂ) + y * I)
    (by fun_prop)).continuousWithinAt

/-- Exchange of the integrals over the measure and over the heights. -/
private theorem integral_integral_inv_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (E : ℝ) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) :
    Integrable (fun t ↦ ∫ y in η..1, ((t - E) ^ 2 + y ^ 2)⁻¹) μ ∧
    ∫ t, (∫ y in η..1, ((t - E) ^ 2 + y ^ 2)⁻¹) ∂μ =
      ∫ y in η..1, (resolventTransform μ (E + y * I)).im / y := by
  have hint : Integrable (fun p : ℝ × ℝ ↦ ((p.1 - E) ^ 2 + p.2 ^ 2)⁻¹)
      (μ.prod (volume.restrict (Ioc η 1))) := by
    refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (η ^ 2)⁻¹ ?_
    have h : ∀ᵐ p ∂μ.prod (volume.restrict (Ioc η 1)), p.2 ∈ Ioc η 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h] with p hp
    rw [Real.norm_of_nonneg (by positivity)]
    have := hη.trans hp.1
    gcongr
    nlinarith [sq_nonneg (p.1 - E), hp.1]
  simp only [intervalIntegral.integral_of_le hη1]
  refine ⟨hint.integral_prod_left, ?_⟩
  refine (integral_integral_swap (f := fun t y ↦ ((t - E) ^ 2 + y ^ 2)⁻¹) hint).trans ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
  have hy0 : y ≠ 0 := (hη.trans hy.1).ne'
  rw [im_resolventTransform, ← integral_div]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp
  field_simp

/-- The part of the vertical line below the height `η`. -/
private theorem abs_integral_re_vertical_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (E : ℝ) {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) :
    |∫ y in 0..η, (resolventTransform μ (E + y * I)).re| ≤
      5 * (η * (resolventTransform μ (E + η * I)).im +
        η * ∫ y in η..1, (resolventTransform μ (E + y * I)).im / y) + 5 * η := by
  obtain ⟨h1, h2⟩ := integral_integral_inv_eq μ E hη hη1
  have h3 : Integrable (fun t ↦ η ^ 2 / ((t - E) ^ 2 + η ^ 2)) μ := integrable_sq_div_sq_add_sq E η
  have h4 : Integrable (fun t ↦ 5 * (η ^ 2 / ((t - E) ^ 2 + η ^ 2) +
      η * ∫ y in η..1, ((t - E) ^ 2 + y ^ 2)⁻¹)) μ := (h3.add (h1.const_mul η)).const_mul 5
  rw [intervalIntegral_re_resolventTransform_vertical E hη.le, mul_im_resolventTransform, ← h2]
  refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
    (.of_forall fun t ↦ abs_nonneg _) (h4.add (integrable_const (5 * η)))
    (.of_forall fun t ↦ abs_arctan_div_le (t - E) hη hη1)).trans_eq ?_)
  refine (integral_add h4 (integrable_const (5 * η))).trans ?_
  rw [integral_const_mul]
  congr 1
  · congr 1
    exact (integral_add h3 (h1.const_mul η)).trans (by rw [integral_const_mul])
  · simp

/-- The part of the vertical line above the height `T`. -/
private theorem abs_integral_re_vertical_sub_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {E T R : ℝ}
    (hμ : Integrable (fun t ↦ |t - E|) μ) (hT : 0 < T) (hR : T ≤ R) :
    |(∫ y in 0..R, (resolventTransform μ (E + y * I)).re) -
      ∫ y in 0..T, (resolventTransform μ (E + y * I)).re| ≤ T⁻¹ * ∫ t, |t - E| ∂μ := by
  have hi (r : ℝ) : Integrable (fun t ↦ Real.arctan (r / (t - E))) μ :=
    .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (π / 2) (.of_forall fun t ↦
      abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)
  rw [intervalIntegral_re_resolventTransform_vertical E (hT.le.trans hR),
    intervalIntegral_re_resolventTransform_vertical E hT.le, ← integral_sub (hi R) (hi T),
    ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun t ↦ abs_nonneg _) (hμ.const_mul _)
    (.of_forall fun t ↦ abs_arctan_div_sub_le (t - E) hT hR))

/-- The integral of `Im m / y` when `Im m` is bounded up to an error. -/
private theorem mul_integral_im_div_le [IsProbabilityMeasure μ] {E η Φ : ℝ} {D : ℝ → ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hD0 : ∀ y, 0 ≤ D y) (hD : IntervalIntegrable D volume η 1)
    (h : ∀ y ∈ Icc η 1, (resolventTransform μ (E + y * I)).im ≤ Φ + D y) :
    η * ∫ y in η..1, (resolventTransform μ (E + y * I)).im / y ≤
      η * Φ * Real.log η⁻¹ + ∫ y in η..1, D y := by
  have hpos {y : ℝ} (hy : y ∈ uIcc η 1) : 0 < y := by
    rw [uIcc_of_le hη1] at hy
    exact hη.trans_le hy.1
  have hinv : IntervalIntegrable (fun y : ℝ ↦ y⁻¹) volume η 1 :=
    (continuousOn_id.inv₀ fun y hy ↦ (hpos hy).ne').intervalIntegrable
  have h1 : IntervalIntegrable (fun y ↦ (resolventTransform μ (E + y * I)).im / y) volume η 1 :=
    ((continuous_im.comp_continuousOn ((continuousOn_resolventTransform_vertical μ E).mono
      fun y hy ↦ hpos hy)).div continuousOn_id fun y hy ↦ (hpos hy).ne').intervalIntegrable
  calc η * ∫ y in η..1, (resolventTransform μ (E + y * I)).im / y
      = ∫ y in η..1, η * ((resolventTransform μ (E + y * I)).im / y) := by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ ∫ y in η..1, (η * Φ * y⁻¹ + D y) := by
        refine intervalIntegral.integral_mono_on hη1 (h1.const_mul η)
          ((hinv.const_mul _).add hD) fun y hy ↦ ?_
        have hy0 := hη.trans_le hy.1
        have h2 : η * y⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one₀ hy0]
          exact hy.1
        have h3 : η * y⁻¹ * (resolventTransform μ (E + y * I)).im ≤ η * y⁻¹ * (Φ + D y) := by
          gcongr
          exact h y hy
        rw [div_eq_mul_inv]
        nlinarith [mul_le_mul_of_nonneg_right h2 (hD0 y)]
    _ = _ := by
        rw [intervalIntegral.integral_add (hinv.const_mul _) hD,
          intervalIntegral.integral_const_mul, integral_inv_of_pos hη one_pos, one_div]

/-! ### Two measures -/

/-- The integrals of the real parts up to a large height. -/
private theorem abs_integral_re_sub_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E η T R Φ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hT : 1 ≤ T) (hR : T ≤ R)
    (hμ : Integrable (fun t ↦ |t - E|) μ) (hν : Integrable (fun t ↦ |t - E|) ν)
    (hΦ : ∀ y ∈ Icc η 1, (resolventTransform ν (E + y * I)).im ≤ Φ) :
    |(∫ y in 0..R, (resolventTransform μ (E + y * I)).re) -
      ∫ y in 0..R, (resolventTransform ν (E + y * I)).re| ≤
      10 * (η * (Φ * (1 + Real.log η⁻¹) + 1)) +
        5 * (η * ‖resolventTransform μ (E + η * I) - resolventTransform ν (E + η * I)‖) +
        6 * (∫ y in η..T, ‖resolventTransform μ (E + y * I) - resolventTransform ν (E + y * I)‖) +
        T⁻¹ * (∫ t, |t - E| ∂μ + ∫ t, |t - E| ∂ν) := by
  set D : ℝ → ℝ := fun y ↦ ‖resolventTransform μ (E + y * I) - resolventTransform ν (E + y * I)‖
  have hDc : ContinuousOn D (Ioi 0) := ((continuousOn_resolventTransform_vertical μ E).sub
    (continuousOn_resolventTransform_vertical ν E)).norm
  have hDi {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : IntervalIntegrable D volume a b := by
    refine (hDc.mono fun y hy ↦ ?_).intervalIntegrable
    rw [uIcc_of_le hab] at hy
    exact ha.trans_le hy.1
  have hηT := hη1.trans hT
  have hμi := intervalIntegrable_re_resolventTransform_vertical (μ := μ) E (R := T) (by linarith)
  have hνi := intervalIntegrable_re_resolventTransform_vertical (μ := ν) E (R := T) (by linarith)
  have hs1 : uIcc 0 η ⊆ uIcc 0 T := by
    rw [uIcc_of_le hη.le, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc_right hηT
  have hs2 : uIcc η T ⊆ uIcc 0 T := by
    rw [uIcc_of_le hηT, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc_left hη.le
  have hmid : |(∫ y in η..T, (resolventTransform μ (E + y * I)).re) -
      ∫ y in η..T, (resolventTransform ν (E + y * I)).re| ≤ ∫ y in η..T, D y := by
    rw [← intervalIntegral.integral_sub (hμi.mono_set hs2) (hνi.mono_set hs2), ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hηT (.of_forall fun y _ ↦ ?_) (hDi hη hηT)
    rw [← sub_re]
    exact abs_re_le_norm _
  have hD1 : ∫ y in η..1, D y ≤ ∫ y in η..T, D y :=
    intervalIntegral.integral_mono_interval le_rfl hη1 hT (.of_forall fun y ↦ norm_nonneg _)
      (hDi hη hηT)
  have hμΦ (y : ℝ) (hy : y ∈ Icc η 1) : (resolventTransform μ (E + y * I)).im ≤ Φ + D y := by
    have h1 := (le_abs_self _).trans
      (abs_im_le_norm (resolventTransform μ (E + y * I) - resolventTransform ν (E + y * I)))
    rw [sub_im] at h1
    linarith [hΦ y hy]
  have l1 := abs_integral_re_vertical_le μ E hη hη1
  have l2 := abs_integral_re_vertical_le ν E hη hη1
  have m1 := mul_integral_im_div_le hη hη1 (fun y ↦ norm_nonneg _) (hDi hη hη1) hμΦ
  have m2 := mul_integral_im_div_le (μ := ν) (D := fun _ ↦ 0) hη hη1 (fun y ↦ le_rfl) (by simp)
    (by simpa using hΦ)
  have t1 := abs_integral_re_vertical_sub_le μ hμ (by linarith) hR
  have t2 := abs_integral_re_vertical_sub_le ν hν (by linarith) hR
  have e1 := mul_le_mul_of_nonneg_left (hμΦ η ⟨le_rfl, hη1⟩) hη.le
  have e2 := mul_le_mul_of_nonneg_left (hΦ η ⟨le_rfl, hη1⟩) hη.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (hμi.mono_set hs1)
    (hμi.mono_set hs2)] at t1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hνi.mono_set hs1)
    (hνi.mono_set hs2)] at t2
  simp only [intervalIntegral.integral_zero, add_zero] at m2
  rw [abs_le] at *
  constructor <;> nlinarith

/-- **Comparison of distribution functions on one vertical line.** Let `μ` and `ν` be probability
measures with finite first moments. The difference of their distribution functions at `E` is bounded
by the difference of the Stieltjes transforms on the line `Re z = E` between the heights `η ≤ 1` and
`T ≥ 1`, up to an error of order `η log η⁻¹` if `Im m_ν` is bounded by `Φ` between the heights `η`
and `1`, and an error of order `1 / T`. -/
@[blueprint "thm:distribution-function-vertical"
  (title := /-- Comparison of distribution functions on one vertical line -/)
  (statement := /-- Let $\mu,\nu$ be probability measures on $\mathbb R$ with finite first moments and Stieltjes transforms $m_\mu,m_\nu$, let $E\in\mathbb R$ and $0<\eta\le1\le T$. Suppose that $\operatorname{Im}m_\nu(E+iy)\le\Phi$ for $\eta\le y\le1$, and put $D(y)=|m_\mu(E+iy)-m_\nu(E+iy)|$. Then $|\mu((-\infty,E])-\nu((-\infty,E])|\le10\Bigl(\eta\bigl(\Phi(1+\log\frac1\eta)+1\bigr)+\eta D(\eta)+\int_\eta^TD(y)\,dy+\frac1T\int|t-E|\,(\mu+\nu)(dt)\Bigr)$. -/)
  (proof := /-- Use the formula of \cref{thm:stieltjes-distribution-function} for both measures. By \cref{lem:stieltjes-vertical} the integral of $\operatorname{Re}m_\mu$ over $[0,\eta]$ is $\int\arctan\frac\eta{t-E}\mu(dt)$, and $|\arctan\frac\eta u|\le5\bigl(\frac{\eta^2}{u^2+\eta^2}+\eta\int_\eta^1\frac{dy}{u^2+y^2}+\eta\bigr)$. The right-hand side integrates to $5(\eta\operatorname{Im}m_\mu(E+i\eta)+\eta\int_\eta^1\operatorname{Im}m_\mu(E+iy)\frac{dy}y+\eta)$, where $\operatorname{Im}m_\mu\le\Phi+D$ and $\frac\eta y\le1$. The integral over $[T,R]$ is at most $\frac1T\int|t-E|\mu(dt)$, since $\frac\pi2-\arctan\frac Tu\le\frac uT$ for $u>0$. The masses of $\{E\}$ are at most $2\eta\operatorname{Im}m(E+i\eta)$ by \cref{prop:stieltjes-mass-interval}. -/)
  (latexEnv := "theorem")]
theorem abs_measureReal_Iic_sub_le_of_vertical [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E η T Φ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hT : 1 ≤ T)
    (hμ : Integrable (fun t ↦ |t - E|) μ) (hν : Integrable (fun t ↦ |t - E|) ν)
    (hΦ : ∀ y ∈ Icc η 1, (resolventTransform ν (E + y * I)).im ≤ Φ) :
    |μ.real (Iic E) - ν.real (Iic E)| ≤ 10 * (η * (Φ * (1 + Real.log η⁻¹) + 1) +
      η * ‖resolventTransform μ (E + η * I) - resolventTransform ν (E + η * I)‖ +
      (∫ y in η..T, ‖resolventTransform μ (E + y * I) - resolventTransform ν (E + y * I)‖) +
      T⁻¹ * (∫ t, |t - E| ∂μ + ∫ t, |t - E| ∂ν)) := by
  set B := 10 * (η * (Φ * (1 + Real.log η⁻¹) + 1)) +
    5 * (η * ‖resolventTransform μ (E + η * I) - resolventTransform ν (E + η * I)‖) +
    6 * (∫ y in η..T, ‖resolventTransform μ (E + y * I) - resolventTransform ν (E + y * I)‖) +
    T⁻¹ * (∫ t, |t - E| ∂μ + ∫ t, |t - E| ∂ν) with hB
  have h1 : |μ.real (Iio E) + μ.real {E} / 2 - (ν.real (Iio E) + ν.real {E} / 2)| ≤ π⁻¹ * B := by
    refine le_of_tendsto ((tendsto_sub_intervalIntegral_re_resolventTransform_vertical (μ := μ)
      E).sub (tendsto_sub_intervalIntegral_re_resolventTransform_vertical (μ := ν) E)).abs ?_
    filter_upwards [eventually_ge_atTop T] with R hR
    have h := abs_integral_re_sub_le hη hη1 hT hR hμ hν hΦ
    rw [probReal_univ, probReal_univ, sub_sub_sub_cancel_left, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.2 Real.pi_pos), abs_sub_comm]
    gcongr
  have hB0 : 0 ≤ B := by
    have := (abs_nonneg _).trans h1
    exact nonneg_of_mul_nonneg_right this (inv_pos.2 Real.pi_pos)
  have hπ : π⁻¹ ≤ 1 / 3 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) Real.pi_gt_three.le
  have hB1 := mul_le_mul_of_nonneg_right hπ hB0
  have hIic (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      ρ.real (Iic E) = ρ.real (Iio E) + ρ.real {E} := by
    rw [← measureReal_union (by simp) (measurableSet_singleton E), Iio_union_right]
  have hatom (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      ρ.real {E} ≤ 2 * η * (resolventTransform ρ (E + η * I)).im :=
    (measureReal_mono (by simp [hη.le])).trans
      (measureReal_closedBall_le_mul_im_resolventTransform E hη)
  have a1 := hatom μ
  have a2 := hatom ν
  have a3 := (le_abs_self _).trans
    (abs_im_le_norm (resolventTransform μ (E + η * I) - resolventTransform ν (E + η * I)))
  have a4 := mul_le_mul_of_nonneg_left (hΦ η ⟨le_rfl, hη1⟩) hη.le
  rw [sub_im] at a3
  have a5 := mul_le_mul_of_nonneg_left a3 hη.le
  have a6 : 0 ≤ ∫ y in η..T,
      ‖resolventTransform μ (E + y * I) - resolventTransform ν (E + y * I)‖ :=
    intervalIntegral.integral_nonneg (hη1.trans hT) fun y _ ↦ norm_nonneg _
  have a7 : 0 ≤ T⁻¹ * (∫ t, |t - E| ∂μ + ∫ t, |t - E| ∂ν) := by positivity
  have a8 : 0 ≤ η * (Φ * Real.log η⁻¹) := by
    have : 0 ≤ Φ := (im_resolventTransform_nonneg (by simpa using hη.le)).trans (hΦ η ⟨le_rfl, hη1⟩)
    have : 0 ≤ Real.log η⁻¹ := Real.log_nonneg ((one_le_inv₀ hη).2 hη1)
    positivity
  have n1 : 0 ≤ μ.real {E} := measureReal_nonneg
  have n2 : 0 ≤ ν.real {E} := measureReal_nonneg
  have n3 := mul_nonneg hη.le (norm_nonneg
    (resolventTransform μ (E + η * I) - resolventTransform ν (E + η * I)))
  rw [hIic μ, hIic ν]
  rw [abs_le] at h1 ⊢
  constructor <;> nlinarith

end MeasureTheory

end

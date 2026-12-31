/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Architect
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Pairing a holomorphic function with a test function on horizontal lines

For a function `F` on the upper half-plane and a real function `f` of compact support let
`G_f(y) = ∫ f(x) F(x + iy) dx`. If `F` is holomorphic then `G_f' = -i G_{f'}`. This is a form of the
Cauchy–Riemann equations. It replaces the Cauchy–Green formula in the comparison of two measures
through their Stieltjes transforms, `ProbLib.Analysis.Stieltjes.Comparison`. Everything in this file
supports that proof.

## Main statements

* `MeasureTheory.horizontalPairing`: the function `G_f`.
* `MeasureTheory.hasDerivAt_horizontalPairing`: the differential equation.
* `MeasureTheory.integral_norm_rectangle`: integrals of `|F|` over rectangles.

## Tags

Cauchy–Riemann equations, Helffer–Sjöstrand formula
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology

namespace MeasureTheory

/-- The integral of `f(x) F(x + iy)` over a horizontal line. -/
-- leanbrowse: supporting = horizontal pairing
@[blueprint "def:horizontal-pairing"
  (title := /-- Horizontal pairing -/)
  (statement := /-- For $F\colon\mathbb C\to\mathbb C$, $f\colon\mathbb R\to\mathbb R$ and $y\in\mathbb R$ let $G_f(y)=\int f(x)F(x+iy)\,dx$. -/)]
noncomputable def horizontalPairing (F : ℂ → ℂ) (f : ℝ → ℝ) (y : ℝ) : ℂ :=
  ∫ x : ℝ, (f x : ℂ) * F (x + y * I)

section Pairing

variable {F : ℂ → ℂ} {f f' : ℝ → ℝ} {c d : ℝ}

/-- An integral of a function that vanishes outside an interval. -/
-- leanbrowse: supporting = horizontal pairing
@[blueprint "lem:integral-bound-support"
  (title := /-- Bound for an integral over the support -/)
  (statement := /-- Let $c\le d$, let $g\colon\mathbb R\to E$ vanish outside $[c,d]$ and let $|g|\le h$ on $[c,d]$ with $h$ continuous. Then $|\int g|\le\int_c^dh$. -/)
  (proof := /-- Restrict the integral to $[c,d]$. -/)
  (latexEnv := "lemma")]
theorem norm_integral_le_intervalIntegral_of_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hcd : c ≤ d) {g : ℝ → E} {h : ℝ → ℝ} (hg : ∀ x ∉ Icc c d, g x = 0)
    (hgh : ∀ x ∈ Icc c d, ‖g x‖ ≤ h x) (hh : Continuous h) : ‖∫ x, g x‖ ≤ ∫ x in c..d, h x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hcd]
  exact intervalIntegral.norm_integral_le_of_norm_le hcd
    (.of_forall fun x hx ↦ hgh x (Ioc_subset_Icc_self hx)) (hh.intervalIntegrable _ _)

/-- The pairing is bounded by the size of the test function times an integral over its support. -/
-- leanbrowse: supporting = horizontal pairing
@[blueprint "lem:pairing-bound"
  (title := /-- Bound for the pairing -/)
  (statement := /-- Let $F$ be continuous on the upper half-plane, $c\le d$, $f=0$ outside $[c,d]$ and $|f|\le B$. Then $|G_f(y)|\le B\int_c^d|F(x+iy)|\,dx$ for $y>0$, with $G_f$ as in \cref{def:horizontal-pairing}. -/)
  (proof := /-- Apply \cref{lem:integral-bound-support}. -/)
  (latexEnv := "lemma")]
theorem norm_horizontalPairing_le (hF : ContinuousOn F {z | 0 < z.im}) (hcd : c ≤ d) {B : ℝ}
    (hf0 : ∀ x ∉ Icc c d, f x = 0) (hfB : ∀ x, |f x| ≤ B) {y : ℝ} (hy : 0 < y) :
    ‖horizontalPairing F f y‖ ≤ B * ∫ x in c..d, ‖F (x + y * I)‖ := by
  have hc : Continuous fun x : ℝ ↦ F (x + y * I) :=
    hF.comp_continuous (by fun_prop) fun x ↦ by simpa using hy
  rw [← intervalIntegral.integral_const_mul]
  refine norm_integral_le_intervalIntegral_of_eq_zero hcd
    (fun x hx ↦ by simp [hf0 x hx]) (fun x _ ↦ ?_) (continuous_const.mul hc.norm)
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  gcongr
  exact hfB x

/-- The integrand of the pairing is integrable. -/
-- leanbrowse: supporting = horizontal pairing
@[blueprint "lem:pairing-integrable"
  (title := /-- Integrability of the pairing -/)
  (statement := /-- Let $F$ be continuous on the upper half-plane and $f$ continuous and zero outside $[c,d]$. Then $x\mapsto f(x)F(x+iy)$ is integrable for $y>0$. -/)
  (proof := /-- It is continuous with compact support. -/)
  (latexEnv := "lemma")]
theorem integrable_mul_horizontal (hF : ContinuousOn F {z | 0 < z.im}) (hf : Continuous f)
    (hf0 : ∀ x ∉ Icc c d, f x = 0) {y : ℝ} (hy : 0 < y) :
    Integrable fun x : ℝ ↦ (f x : ℂ) * F (x + y * I) :=
  ((continuous_ofReal.comp hf).mul
    (hF.comp_continuous (by fun_prop) fun x ↦ by simpa using hy)).integrable_of_hasCompactSupport
    ((HasCompactSupport.intro isCompact_Icc hf0).comp_left ofReal_zero).mul_right

/-- The imaginary part of the pairing is the pairing with the imaginary part. -/
-- leanbrowse: supporting = horizontal pairing
@[blueprint "lem:pairing-im"
  (title := /-- Imaginary part of the pairing -/)
  (statement := /-- Let $F$ be continuous on the upper half-plane and $f$ continuous and zero outside $[c,d]$. Then $\operatorname{Im}G_f(y)=\int f(x)\operatorname{Im}F(x+iy)\,dx$ for $y>0$, with $G_f$ as in \cref{def:horizontal-pairing}. -/)
  (proof := /-- The integrand is integrable by \cref{lem:pairing-integrable}. -/)
  (latexEnv := "lemma")]
theorem im_horizontalPairing (hF : ContinuousOn F {z | 0 < z.im}) (hf : Continuous f)
    (hf0 : ∀ x ∉ Icc c d, f x = 0) {y : ℝ} (hy : 0 < y) :
    (horizontalPairing F f y).im = ∫ x : ℝ, f x * (F (x + y * I)).im := by
  rw [horizontalPairing, ← imCLM_apply,
    ← imCLM.integral_comp_comm (integrable_mul_horizontal hF hf hf0 hy)]
  simp

/-- The pairing depends continuously on the height. -/
-- leanbrowse: supporting = horizontal pairing
@[blueprint "lem:pairing-continuous"
  (title := /-- Continuity of the pairing -/)
  (statement := /-- Let $F$ be continuous on the upper half-plane and $f$ continuous and zero outside $[c,d]$. Then $G_f$ from \cref{def:horizontal-pairing} is continuous on $(0,\infty)$. -/)
  (proof := /-- Near $y_0>0$ replace $y$ by $\max(y,y_0/2)$. The integrand is then continuous in both variables and the integral is over a compact interval. -/)
  (latexEnv := "lemma")]
theorem continuousOn_horizontalPairing (hF : ContinuousOn F {z | 0 < z.im}) (hcd : c ≤ d)
    (hf : Continuous f) (hf0 : ∀ x ∉ Icc c d, f x = 0) :
    ContinuousOn (horizontalPairing F f) (Ioi 0) := by
  intro y₀ hy₀
  have hy₀' : 0 < y₀ / 2 := half_pos hy₀
  have h1 : Continuous fun y : ℝ ↦
      ∫ x in c..d, (f x : ℂ) * F (x + (max y (y₀ / 2) : ℝ) * I) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (y x : ℝ) ↦ (f x : ℂ) * F (x + (max y (y₀ / 2) : ℝ) * I)) ?_ _ _
    refine (continuous_ofReal.comp (hf.comp continuous_snd)).mul ?_
    exact hF.comp_continuous
      (f := fun p : ℝ × ℝ ↦ (p.2 : ℂ) + (max p.1 (y₀ / 2) : ℝ) * I) (by fun_prop)
      fun p ↦ by simp [hy₀']
  refine (h1.continuousAt.congr ?_).continuousWithinAt
  filter_upwards [lt_mem_nhds (half_lt_self (mem_Ioi.1 hy₀))] with y hy
  rw [horizontalPairing, max_eq_left hy.le, intervalIntegral.integral_of_le hcd,
    ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hf0 x hx]]

/-- Integration by parts on a horizontal line. -/
-- leanbrowse: supporting = horizontal pairing
@[blueprint "lem:pairing-by-parts"
  (title := /-- Integration by parts on a horizontal line -/)
  (statement := /-- Let $F$ be holomorphic on the upper half-plane and $f$ continuously differentiable and zero outside $[c,d]$. Then $\int f(x)F'(x+iy)\,dx=-G_{f'}(y)$ for $y>0$, with $G$ as in \cref{def:horizontal-pairing}. -/)
  (proof := /-- Integrate by parts. The products are integrable by \cref{lem:pairing-integrable}. -/)
  (latexEnv := "lemma")]
theorem integral_mul_deriv_horizontal (hF : DifferentiableOn ℂ F {z | 0 < z.im})
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') (hf0 : ∀ x ∉ Icc c d, f x = 0)
    {y : ℝ} (hy : 0 < y) :
    ∫ x : ℝ, (f x : ℂ) * deriv F (x + y * I) = -horizontalPairing F f' y := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt
  have hf'0 : ∀ x ∉ Icc c d, f' x = 0 := fun x hx ↦ by
    have h : f =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with t ht using hf0 t ht
    simpa [(hf x).deriv] using h.deriv_eq
  refine integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ ↦ (hf x).ofReal_comp)
    (fun x _ ↦ ?_) (integrable_mul_horizontal (hF.deriv ho).continuousOn hfc hf0 hy)
    (integrable_mul_horizontal hF.continuousOn hf' hf'0 hy)
    (integrable_mul_horizontal hF.continuousOn hfc hf0 hy)
  have h0 : 0 < ((x : ℂ) + y * I).im := by simpa using hy
  have h1 := (hF.differentiableAt (ho.mem_nhds h0)).hasDerivAt.comp (x : ℂ)
    ((hasDerivAt_id (x : ℂ)).add_const (y * I))
  simpa using! h1.comp_ofReal

/-- **The differential equation of the pairing**, a form of the Cauchy–Riemann equations. -/
-- leanbrowse: supporting = horizontal pairing
@[blueprint "lem:pairing-derivative"
  (title := /-- Differential equation of the pairing -/)
  (statement := /-- Let $F$ be holomorphic on the upper half-plane and $f$ continuously differentiable and zero outside $[c,d]$. Then $G_f'(y)=-i\,G_{f'}(y)$ for $y>0$, with $G$ as in \cref{def:horizontal-pairing}. -/)
  (proof := /-- Differentiate under the integral, which is allowed since $F'$ is bounded on compact sets. As $\partial_yF(x+iy)=i\partial_xF(x+iy)$, \cref{lem:pairing-by-parts} gives the claim. The integrands are integrable by \cref{lem:pairing-integrable}. -/)
  (latexEnv := "lemma")]
theorem hasDerivAt_horizontalPairing (hF : DifferentiableOn ℂ F {z | 0 < z.im})
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') (hf0 : ∀ x ∉ Icc c d, f x = 0)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (horizontalPairing F f) (-I * horizontalPairing F f' y) y := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt
  have hsupp : HasCompactSupport f := .intro isCompact_Icc hf0
  have hF'c : ContinuousOn (deriv F) {z | 0 < z.im} := (hF.deriv ho).continuousOn
  have hd {z : ℂ} (hz : 0 < z.im) : HasDerivAt F (deriv F z) z :=
    (hF.differentiableAt (ho.mem_nhds hz)).hasDerivAt
  have hline {t : ℝ} (ht : 0 < t) {H : ℂ → ℂ} (hH : ContinuousOn H {z | 0 < z.im}) :
      Continuous fun x : ℝ ↦ H (x + t * I) :=
    hH.comp_continuous (by fun_prop) fun x ↦ by simpa using ht
  -- A bound for `F'` on a compact rectangle.
  let K : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * I) '' (Icc c d ×ˢ Icc (y / 2) (3 * y / 2))
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hKU : K ⊆ {z | 0 < z.im} := by
    rintro _ ⟨p, hp, rfl⟩
    have := hp.2.1
    simpa using (half_pos hy).trans_le this
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hF'c.mono hKU)
  have hball {t : ℝ} (ht : t ∈ Metric.ball y (y / 2)) : y / 2 < t ∧ t < 3 * y / 2 := by
    rw [Real.ball_eq_Ioo] at ht
    constructor <;> linarith [ht.1, ht.2]
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (t x : ℝ) ↦ (f x : ℂ) * F (x + t * I))
    (F' := fun (t x : ℝ) ↦ (f x : ℂ) * (deriv F (x + t * I) * I)) (x₀ := y)
    (bound := fun x ↦ |f x| * B) (Metric.ball_mem_nhds y (half_pos hy)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · refine (show HasDerivAt (horizontalPairing F f) _ y from hder).congr_deriv ?_
    simp only [← mul_assoc]
    rw [integral_mul_const, integral_mul_deriv_horizontal hF hf hf' hf0 hy]
    ring
  · filter_upwards [lt_mem_nhds hy] with t ht
    exact ((continuous_ofReal.comp hfc).mul (hline ht hF.continuousOn)).aestronglyMeasurable
  · exact integrable_mul_horizontal hF.continuousOn hfc hf0 hy
  · exact ((continuous_ofReal.comp hfc).mul
      ((hline hy hF'c).mul continuous_const)).aestronglyMeasurable
  · refine .of_forall fun x t ht ↦ ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_mul, norm_I, mul_one]
    by_cases hx : x ∈ Icc c d
    · gcongr
      exact hB _ ⟨(x, t), ⟨hx, (hball ht).1.le, (hball ht).2.le⟩, rfl⟩
    · simp [hf0 x hx]
  · exact (hfc.abs.mul continuous_const).integrable_of_hasCompactSupport
      (hsupp.comp_left (g := fun t ↦ |t|) abs_zero).mul_right
  · refine .of_forall fun x t ht ↦ ?_
    have ht0 : 0 < t := (half_pos hy).trans (hball ht).1
    have h1 := (hd (z := x + t * I) (by simpa using ht0)).comp (t : ℂ)
      (((hasDerivAt_id (t : ℂ)).mul_const I).const_add (x : ℂ))
    simpa using! (h1.comp_ofReal).const_mul (f x : ℂ)

/-- Double integrals over rectangles in the upper half-plane. -/
-- leanbrowse: supporting = horizontal pairing
@[blueprint "lem:rectangle-integral"
  (title := /-- Integrals over rectangles -/)
  (statement := /-- Let $F$ be continuous on the upper half-plane and $0<s\le t$. Then $x\mapsto\int_s^t|F(x+iy)|\,dy$ is continuous and $\int_s^t\int_c^d|F(x+iy)|\,dx\,dy=\int_c^d\int_s^t|F(x+iy)|\,dy\,dx$. -/)
  (proof := /-- For $y\ge s$ replace $F(x+iy)$ by $F(x+i\max(y,s))$, which is continuous in $(x,y)\in\mathbb R^2$. -/)
  (latexEnv := "lemma")]
theorem integral_norm_rectangle (hF : ContinuousOn F {z | 0 < z.im}) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) (c d : ℝ) :
    (Continuous fun x : ℝ ↦ ∫ y in s..t, ‖F (x + y * I)‖) ∧
      (Continuous fun y : ℝ ↦ ∫ x in c..d, ‖F (x + (max y s : ℝ) * I)‖) ∧
      ∫ y in s..t, ∫ x in c..d, ‖F (x + y * I)‖ = ∫ x in c..d, ∫ y in s..t, ‖F (x + y * I)‖ := by
  let N : ℝ → ℝ → ℝ := fun x y ↦ ‖F (x + (max y s : ℝ) * I)‖
  have hN : Continuous N.uncurry :=
    (hF.comp_continuous (f := fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (max p.2 s : ℝ) * I)
      (by fun_prop) fun p ↦ by simp [hs]).norm
  have hNeq {y : ℝ} (hy : y ∈ uIcc s t) (x : ℝ) : ‖F (x + y * I)‖ = N x y := by
    rw [uIcc_of_le hst] at hy
    simp only [N, max_eq_left hy.1]
  have h1 (x : ℝ) : ∫ y in s..t, ‖F (x + y * I)‖ = ∫ y in s..t, N x y :=
    intervalIntegral.integral_congr fun y hy ↦ hNeq hy x
  refine ⟨?_, ?_, ?_⟩
  · simp only [h1]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hN _ _
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y x ↦ N x y) (hN.comp continuous_swap) _ _
  · simp only [h1]
    rw [intervalIntegral.integral_congr (g := fun y ↦ ∫ x in c..d, N x y) fun y hy ↦ by
      simp only [hNeq hy]]
    refine intervalIntegral_intervalIntegral_swap (F := fun y x ↦ N x y) ?_
    exact ((hN.comp continuous_swap).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

end Pairing

end MeasureTheory

end

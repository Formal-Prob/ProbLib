/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.Holder
public import ProbLib.Analysis.Stieltjes.Basic

import Architect
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Stieltjes transforms of Hölder continuous functions

Let `0 < γ < 1` and let `f` be an integrable function on `ℝ` with values in a complex Banach space
that is `γ`-Hölder with constant `C`. Then `F(z) = ∫ (x - z)⁻¹ f(x) dx` is `γ`-Hölder on the upper
half-plane with constant `12 C / (γ (1 - γ))`, and so has a `γ`-Hölder extension to the closed
half-plane. In particular the Stieltjes transform of a finite measure with a `γ`-Hölder density is
`γ`-Hölder up to the real axis. This holds for every bounded, compactly supported Hölder density,
since such a function is integrable. The statement is false for `γ = 1`.

The proof is the classical one: `∫ (x - z)⁻² dx = 0` gives `‖F'(z)‖ ≤ 4 C (Im z)^(γ - 1) / (1 - γ)`,
and this bound is integrated along a path through heights at least `|z - w|`.

A second argument works on any region closed under upward translation. A bound for the
smaller of the transform increment and the sum of the two imaginary parts controls
the full increment at distances below both heights. In fact, twice either imaginary part
bounds that increment, so estimates above a common level also suffice. Vertical steps
then give a Hölder estimate.

## Main statements

* `MeasureTheory.exists_forall_holderOnWith_resolventTransform_of_superlevel` uses estimates
  above a common level of the imaginary part.
* `MeasureTheory.holderOnWith_resolventTransform_of_min_le` uses a two-point alternative.
* `MeasureTheory.holderOnWith_integral_resolvent_smul`: Hölder continuity on the open half-plane.
* `MeasureTheory.holderOnWith_resolventTransform_withDensity`: the case of a density.
* `MeasureTheory.exists_holderOnWith_extension_upperHalfPlane`: a Hölder function on the open
  half-plane extends to the closed half-plane with the same constant.
* `MeasureTheory.exists_holderOnWith_eqOn_resolventTransform_withDensity`: the transform up to the
  real axis.

## Tags

Stieltjes transform, Cauchy transform, Hölder continuity, Plemelj–Privalov theorem
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A weighted Poisson integral. -/
@[blueprint "lem:poisson-power-integral"
  (title := /-- Integral of a power against the Poisson kernel -/)
  (statement := /-- For $0<\gamma<1$ and $y>0$ the function $u\mapsto\frac{|u|^\gamma}{u^2+y^2}$ is integrable on $\mathbb R$ and its integral is at most $\frac4{1-\gamma}y^{\gamma-1}$. -/)
  (proof := /-- On $(0,y]$ the function is at most $u^\gamma y^{-2}$, on $(y,\infty)$ at most $u^{\gamma-2}$. The integrals of these bounds are $\frac{y^{\gamma-1}}{1+\gamma}$ and $\frac{y^{\gamma-1}}{1-\gamma}$. -/)
  (latexEnv := "lemma")]
private theorem integral_abs_rpow_div_le {γ y : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hy : 0 < y) :
    Integrable (fun u : ℝ ↦ |u| ^ γ / (u ^ 2 + y ^ 2)) ∧
      ∫ u : ℝ, |u| ^ γ / (u ^ 2 + y ^ 2) ≤ 4 / (1 - γ) * y ^ (γ - 1) := by
  let g : ℝ → ℝ := fun u ↦ u ^ γ / (u ^ 2 + y ^ 2)
  have hgm : Measurable g := by fun_prop
  have hg0 {u : ℝ} (hu : 0 < u) : 0 ≤ g u := by positivity
  -- The two majorants.
  have hi1 : IntegrableOn (fun u ↦ u ^ γ * (y ^ 2)⁻¹) (Ioc 0 y) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mul_const _
  have hi2 : IntegrableOn (fun u ↦ u ^ (γ - 2)) (Ioi y) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hy
  have hb1 : ∀ u ∈ Ioc 0 y, g u ≤ u ^ γ * (y ^ 2)⁻¹ := fun u hu ↦ by
    have := Real.rpow_nonneg hu.1.le γ
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left this (by positivity) (by nlinarith)
  have hb2 : ∀ u ∈ Ioi y, g u ≤ u ^ (γ - 2) := fun u hu ↦ by
    have hu0 : 0 < u := hy.trans hu
    rw [Real.rpow_sub hu0, Real.rpow_two]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hg1 : IntegrableOn g (Ioc 0 y) := hi1.mono' hgm.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
      (Real.norm_of_nonneg (hg0 hu.1)).trans_le (hb1 u hu))
  have hg2 : IntegrableOn g (Ioi y) := hi2.mono' hgm.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦
      (Real.norm_of_nonneg (hg0 (hy.trans hu))).trans_le (hb2 u hu))
  have hg : IntegrableOn g (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hy.le]
    exact hg1.union hg2
  have heq : (fun u : ℝ ↦ |u| ^ γ / (u ^ 2 + y ^ 2)) = fun u ↦ g |u| := by
    ext u
    simp only [g, sq_abs]
  rw [heq]
  have hpos : IntegrableOn (fun u ↦ g |u|) (Ioi 0) :=
    hg.congr_fun (fun u hu ↦ by rw [abs_of_pos (mem_Ioi.1 hu)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun u ↦ g |u|) (Iic 0) := by
    have hm : MeasurableEmbedding fun u : ℝ ↦ -u := (Homeomorph.neg ℝ).measurableEmbedding
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    refine hm.integrableOn_map_iff.2 ?_
    simpa [Function.comp_def, integrableOn_Ici_iff_integrableOn_Ioi] using! hpos
  refine ⟨by simpa [integrableOn_univ] using hneg.union hpos, ?_⟩
  have hI1 : ∫ u in Ioc 0 y, g u ≤ y ^ (γ - 1) / (1 - γ) := by
    refine (setIntegral_mono_on hg1 hi1 measurableSet_Ioc hb1).trans ?_
    rw [integral_mul_const, ← intervalIntegral.integral_of_le hy.le,
      integral_rpow (.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
      show γ + 1 = (γ - 1) + 2 by ring, Real.rpow_add hy, Real.rpow_two]
    have hr : 0 < y ^ (γ - 1) := by positivity
    have hγ : 1 + γ ≠ 0 := by linarith
    calc _ = y ^ (γ - 1) / (1 + γ) := by
          rw [show γ - 1 + 2 = 1 + γ by ring]
          field_simp
      _ ≤ _ := div_le_div_of_nonneg_left hr.le (by linarith) (by linarith)
  have hI2 : ∫ u in Ioi y, g u ≤ y ^ (γ - 1) / (1 - γ) := by
    refine (setIntegral_mono_on hg2 hi2 measurableSet_Ioi hb2).trans_eq ?_
    rw [integral_Ioi_rpow_of_lt (by linarith) hy, show γ - 2 + 1 = -(1 - γ) by ring,
      neg_div_neg_eq, show -(1 - γ) = γ - 1 by ring]
  rw [integral_comp_abs, ← Ioc_union_Ioi_eq_Ioi hy.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hg1 hg2]
  calc _ ≤ 2 * (y ^ (γ - 1) / (1 - γ) + y ^ (γ - 1) / (1 - γ)) := by gcongr
    _ = _ := by ring

/-- The norm of the square of the kernel. -/
@[blueprint "lem:kernel-square-norm"
  (title := /-- Norm of the squared kernel -/)
  (statement := /-- For $z\in\mathbb C$ and $x\in\mathbb R$, $|(x-z)^{-2}|=((x-\operatorname{Re}z)^2+(\operatorname{Im}z)^2)^{-1}$. -/)
  (proof := /-- Compute. -/)
  (latexEnv := "lemma")]
private theorem norm_inv_sq (z : ℂ) (x : ℝ) :
    ‖(((x : ℂ) - z) ^ 2)⁻¹‖ = ((x - z.re) ^ 2 + z.im ^ 2)⁻¹ := by
  rw [norm_inv, norm_pow, Complex.sq_norm, normSq_apply]
  simp [sq]

/-- The square of the kernel has integral zero. -/
@[blueprint "lem:kernel-square-integral"
  (title := /-- Integral of the squared kernel -/)
  (statement := /-- For $\operatorname{Im}z>0$ the function $x\mapsto(x-z)^{-2}$ is integrable on $\mathbb R$ with integral zero. -/)
  (proof := /-- It is continuous by \cref{lem:real-sub-ne-zero}, its norm is given by \cref{lem:kernel-square-norm}, and $-(x-z)^{-1}$ is a primitive that vanishes at $\pm\infty$. -/)
  (latexEnv := "lemma")]
private theorem integral_inv_sq_eq_zero {z : ℂ} (hz : 0 < z.im) :
    Integrable (fun x : ℝ ↦ (((x : ℂ) - z) ^ 2)⁻¹) ∧ ∫ x : ℝ, (((x : ℂ) - z) ^ 2)⁻¹ = 0 := by
  have hne := ofReal_sub_ne_zero hz.ne'
  have hc : Continuous fun x : ℝ ↦ (((x : ℂ) - z) ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun x ↦ pow_ne_zero 2 (hne x)
  have hi : Integrable fun x : ℝ ↦ (((x : ℂ) - z) ^ 2)⁻¹ := by
    have h := (((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hz.ne')).comp_sub_right
      z.re).const_mul (z.im ^ 2)⁻¹)
    refine h.mono' hc.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [norm_inv_sq]
    apply le_of_eq
    field_simp
    ring
  refine ⟨hi, ?_⟩
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) - z)⁻¹) (((x : ℂ) - z) ^ 2)⁻¹ x := by
    have h := ((((hasDerivAt_id (x : ℂ)).sub_const z).inv (hne x)).neg).comp_ofReal
    refine h.congr_deriv ?_
    simp [neg_div]
  have hlim {l : Filter ℝ} (hl : Tendsto (fun x : ℝ ↦ |x|) l atTop) :
      Tendsto (fun x : ℝ ↦ -((x : ℂ) - z)⁻¹) l (𝓝 0) := by
    rw [← neg_zero]
    refine (tendsto_inv₀_cobounded.comp ?_).neg
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono (fun x : ℝ ↦ ?_)
      (tendsto_atTop_add_const_right l (-‖z‖) hl))
    simpa [← sub_eq_add_neg] using norm_sub_norm_le (x : ℂ) z
  simpa using integral_of_hasDerivAt_of_tendsto hd hi (hlim tendsto_abs_atBot_atTop)
    (hlim tendsto_abs_atTop_atTop)

/-- The derivative of the transform of an integrable function. -/
@[blueprint "lem:density-transform-derivative"
  (title := /-- Derivative of the transform of a function -/)
  (statement := /-- Let $f\colon\mathbb R\to E$ be integrable and $F(z)=\int\frac{f(x)}{x-z}\,dx$. Then $F'(z)=\int\frac{f(x)}{(x-z)^2}\,dx$ for $\operatorname{Im}z>0$. -/)
  (proof := /-- Differentiate under the integral. Near $z$ the derivative of the kernel is bounded by $4(\operatorname{Im}z)^{-2}$, by \cref{lem:kernel-square-norm}. The kernel itself is bounded by \cref{lem:stieltjes-kernel,lem:stieltjes-kernel-bound} and continuous by \cref{lem:real-sub-ne-zero}. -/)
  (latexEnv := "lemma")]
private theorem hasDerivAt_integral_inv_smul {f : ℝ → E} (hf : Integrable f) {z : ℂ}
    (hz : 0 < z.im) : HasDerivAt (fun z : ℂ ↦ ∫ x : ℝ, ((x : ℂ) - z)⁻¹ • f x)
      (∫ x : ℝ, (((x : ℂ) - z) ^ 2)⁻¹ • f x) z := by
  have hball {w : ℂ} (hw : w ∈ ball z (z.im / 2)) : z.im / 2 < w.im := by
    have h1 := (abs_im_le_norm (w - z)).trans_lt (mem_ball_iff_norm.1 hw)
    rw [sub_im] at h1
    linarith [(abs_lt.1 h1).1]
  have hm {w : ℂ} (hw : 0 < w.im) : Continuous fun x : ℝ ↦ ((x : ℂ) - w)⁻¹ :=
    Continuous.inv₀ (by fun_prop) (ofReal_sub_ne_zero hw.ne')
  have hb {w : ℂ} (hw : 0 < w.im) (x : ℝ) : ‖((x : ℂ) - w)⁻¹‖ ≤ w.im⁻¹ := by
    have := norm_resolvent_real_le hw.ne' x
    rwa [resolvent_real_eq_inv, abs_of_pos hw] at this
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (x : ℝ) ↦ ((x : ℂ) - w)⁻¹ • f x)
    (F' := fun (w : ℂ) (x : ℝ) ↦ (((x : ℂ) - w) ^ 2)⁻¹ • f x)
    (bound := fun x ↦ ((z.im / 2) ^ 2)⁻¹ * ‖f x‖) (ball_mem_nhds z (half_pos hz)) ?_ ?_ ?_ ?_
    (hf.norm.const_mul _) ?_).2
  · filter_upwards [ball_mem_nhds z (half_pos hz)] with w hw
    exact (hm ((half_pos hz).trans (hball hw))).aestronglyMeasurable.smul hf.aestronglyMeasurable
  · exact hf.bdd_smul z.im⁻¹ (hm hz).aestronglyMeasurable (.of_forall (hb hz))
  · simp only [← inv_pow]
    exact ((hm hz).pow 2).aestronglyMeasurable.smul hf.aestronglyMeasurable
  · refine .of_forall fun x w hw ↦ ?_
    have hw' := hball hw
    have hw0 : 0 < w.im := (half_pos hz).trans hw'
    rw [norm_smul]
    gcongr
    rw [norm_inv_sq]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [sq_nonneg (x - w.re)]
  · refine .of_forall fun x w hw ↦ ?_
    have hw0 : 0 < w.im := (half_pos hz).trans (hball hw)
    have h := ((hasDerivAt_id w).const_sub (x : ℂ)).inv (ofReal_sub_ne_zero hw0.ne' x)
    refine (h.congr_deriv ?_).smul_const (f x)
    simp

variable {C γ : ℝ≥0}

/-- The derivative of the transform of a Hölder function near the real axis. -/
@[blueprint "lem:density-transform-derivative-bound"
  (title := /-- Derivative bound for Hölder functions -/)
  (statement := /-- Let $0<\gamma<1$ and let $f\colon\mathbb R\to E$ be integrable and $\gamma$-Hölder with constant $C$. Then $\bigl\|\int\frac{f(x)}{(x-z)^2}\,dx\bigr\|\le\frac{4C}{1-\gamma}(\operatorname{Im}z)^{\gamma-1}$ for $\operatorname{Im}z>0$. -/)
  (proof := /-- By \cref{lem:kernel-square-integral} replace $f(x)$ by $f(x)-f(\operatorname{Re}z)$, whose norm is at most $C|x-\operatorname{Re}z|^\gamma$. Apply \cref{lem:kernel-square-norm,lem:poisson-power-integral}. -/)
  (latexEnv := "lemma")]
private theorem norm_integral_inv_sq_smul_le [CompleteSpace E] {f : ℝ → E} (hf : Integrable f)
    (hfC : HolderWith C γ f) (h0 : 0 < γ) (h1 : γ < 1) {z : ℂ} (hz : 0 < z.im) :
    ‖∫ x : ℝ, (((x : ℂ) - z) ^ 2)⁻¹ • f x‖ ≤ 4 * C / (1 - γ) * z.im ^ ((γ : ℝ) - 1) := by
  obtain ⟨hki, hk0⟩ := integral_inv_sq_eq_zero hz
  obtain ⟨hpi, hple⟩ := integral_abs_rpow_div_le (γ := γ) (by exact_mod_cast h0)
    (by exact_mod_cast h1) hz
  have hkf : Integrable fun x : ℝ ↦ (((x : ℂ) - z) ^ 2)⁻¹ • f x := by
    refine hf.bdd_smul (z.im ^ 2)⁻¹ hki.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [norm_inv_sq]
    exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (x - z.re)])
  have heq : ∫ x : ℝ, (((x : ℂ) - z) ^ 2)⁻¹ • f x =
      ∫ x : ℝ, (((x : ℂ) - z) ^ 2)⁻¹ • (f x - f z.re) := by
    simp only [smul_sub]
    rw [integral_sub hkf (hki.smul_const _), integral_smul_const, hk0, zero_smul, sub_zero]
  rw [heq]
  calc _ ≤ ∫ x : ℝ, C * (|x - z.re| ^ (γ : ℝ) / ((x - z.re) ^ 2 + z.im ^ 2)) := by
        refine norm_integral_le_of_norm_le ((hpi.comp_sub_right z.re).const_mul _)
          (.of_forall fun x ↦ ?_)
        have h := hfC.dist_le x z.re
        rw [dist_eq_norm, Real.dist_eq] at h
        rw [norm_smul, norm_inv_sq, mul_div_assoc', div_eq_inv_mul]
        gcongr
    _ = C * ∫ u : ℝ, |u| ^ (γ : ℝ) / (u ^ 2 + z.im ^ 2) := by
        rw [integral_const_mul, integral_sub_right_eq_self
          (fun u : ℝ ↦ |u| ^ (γ : ℝ) / (u ^ 2 + z.im ^ 2)) z.re]
    _ ≤ C * (4 / (1 - γ) * z.im ^ ((γ : ℝ) - 1)) := by gcongr
    _ = _ := by ring

/-- **The Hardy–Littlewood argument.** A bound for the derivative that grows slowly at the real axis
gives Hölder continuity. -/
@[blueprint "lem:hardy-littlewood-holder"
  (title := /-- Hölder continuity from a derivative bound -/)
  (statement := /-- Let $0<\gamma\le1$, $A\ge0$, and let $F$ be differentiable on the upper half-plane with $\|F'(z)\|\le A(\operatorname{Im}z)^{\gamma-1}$. Then $\|F(z)-F(w)\|\le\frac{3A}\gamma|z-w|^\gamma$ for $z,w$ in the upper half-plane. -/)
  (proof := /-- Let $h=|z-w|$. Integrating the bound upwards gives $\|F(z+ih)-F(z)\|\le\frac A\gamma((\operatorname{Im}z+h)^\gamma-(\operatorname{Im}z)^\gamma)\le\frac A\gamma h^\gamma$, and the same for $w$. On the segment from $z+ih$ to $w+ih$ the imaginary part is at least $h$, so $\|F(z+ih)-F(w+ih)\|\le Ah^{\gamma-1}h$. -/)
  (latexEnv := "lemma")]
private theorem norm_sub_le_of_norm_deriv_le {F F' : ℂ → E} {γ A : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1)
    (hA : 0 ≤ A) (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (F' z) z)
    (hF' : ∀ z : ℂ, 0 < z.im → ‖F' z‖ ≤ A * z.im ^ (γ - 1)) {z w : ℂ} (hz : 0 < z.im)
    (hw : 0 < w.im) : ‖F z - F w‖ ≤ 3 * A / γ * ‖z - w‖ ^ γ := by
  rcases eq_or_ne z w with rfl | hzw
  · simp [Real.zero_rpow h0.ne']
  set h := ‖z - w‖
  have hh : 0 < h := norm_pos_iff.2 (sub_ne_zero.2 hzw)
  have hvert {z : ℂ} (hz : 0 < z.im) : ‖F (z + h * I) - F z‖ ≤ A / γ * h ^ γ := by
    have him (s : ℝ) : (z + s * I).im = z.im + s := by simp
    have hd {s : ℝ} (hs : 0 ≤ s) :
        HasDerivAt (fun s : ℝ ↦ F (z + s * I) - F z) (I • F' (z + s * I)) s := by
      have h2 := ((ofRealCLM.hasDerivAt (x := s)).mul_const I).const_add z
      have h3 := (hF (z + s * I) (by rw [him]; linarith)).scomp s h2
      simpa using! h3.sub_const (F z)
    have hB {s : ℝ} (hs : 0 ≤ s) : HasDerivAt (fun s ↦ A / γ * ((z.im + s) ^ γ - z.im ^ γ))
        (A * (z.im + s) ^ (γ - 1)) s := by
      have h2 := ((((hasDerivAt_id s).const_add z.im).rpow_const (p := γ)
        (.inl (by simp only [id]; linarith))).sub_const (z.im ^ γ)).const_mul (A / γ)
      refine h2.congr_deriv ?_
      simp only [id]
      field_simp
    have h4 := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := h)
      (fun s hs ↦ (hd hs.1).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd hs.1).hasDerivWithinAt) (by simp)
      (fun s hs ↦ (hB hs.1).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hB hs.1).hasDerivWithinAt) (fun s hs ↦ by
        rw [norm_smul, norm_I, one_mul]
        have := hF' (z + s * I) (by rw [him]; linarith [hs.1])
        rwa [him] at this) (right_mem_Icc.2 hh.le)
    refine h4.trans ?_
    gcongr
    linarith [Real.rpow_add_le_add_rpow hz.le hh.le h0.le h1]
  have hhor : ‖F (z + h * I) - F (w + h * I)‖ ≤ A * h ^ γ := by
    have hconv : Convex ℝ {z : ℂ | h ≤ z.im} := convex_halfSpace_im_ge h
    have h2 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := F) (f' := F')
      (C := A * h ^ (γ - 1)) (fun u hu ↦ (hF u (hh.trans_le hu)).hasDerivWithinAt)
      (fun u hu ↦ (hF' u (hh.trans_le hu)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hh hu (by linarith)) hA))
      (x := w + h * I) (y := z + h * I) (by simpa using hw.le) (by simpa using hz.le)
    rw [add_sub_add_right_eq_sub] at h2
    refine h2.trans_eq ?_
    rw [mul_assoc, Real.rpow_sub_one hh.ne']
    change A * (h ^ γ / h * h) = _
    field_simp
  have hAγ : A * h ^ γ ≤ A / γ * h ^ γ := by
    gcongr
    exact le_div_self hA h0 h1
  calc ‖F z - F w‖ = ‖-(F (z + h * I) - F z) + (F (z + h * I) - F (w + h * I)) +
        (F (w + h * I) - F w)‖ := by congr 1; abel
    _ ≤ _ := norm_add₃_le
    _ ≤ A / γ * h ^ γ + A / γ * h ^ γ + A / γ * h ^ γ := by
        rw [norm_neg]
        exact add_le_add (add_le_add (hvert hz) (hhor.trans hAγ)) (hvert hw)
    _ = _ := by ring

/-- **The transform of a Hölder function is Hölder** on the upper half-plane, for exponents in
`(0, 1)`. The constant does not depend on the size or the support of the function. -/
@[blueprint "thm:density-transform-holder"
  (title := /-- Transform of a Hölder function -/)
  (statement := /-- Let $0<\gamma<1$ and let $f\colon\mathbb R\to E$ be integrable and $\gamma$-Hölder with constant $C$, with values in a complex Banach space. Then $z\mapsto\int\frac{f(x)}{x-z}\,dx$ is $\gamma$-Hölder on the upper half-plane with constant $\frac{12C}{\gamma(1-\gamma)}$. -/)
  (proof := /-- Combine \cref{lem:density-transform-derivative,lem:density-transform-derivative-bound,lem:hardy-littlewood-holder}. The kernel is $(x-z)^{-1}$ by \cref{lem:stieltjes-kernel}. -/)
  (latexEnv := "theorem")]
theorem holderOnWith_integral_resolvent_smul [CompleteSpace E] {f : ℝ → E} (hf : Integrable f)
    (hfC : HolderWith C γ f) (h0 : 0 < γ) (h1 : γ < 1) :
    HolderOnWith (12 * C / (γ * (1 - γ))) γ
      (fun z : ℂ ↦ ∫ x : ℝ, resolvent (R := ℝ) z x • f x) {z | 0 < z.im} := by
  have h0' : (0 : ℝ) < γ := by exact_mod_cast h0
  have h1' : (γ : ℝ) < 1 := by exact_mod_cast h1
  have h2 : (0 : ℝ) < 1 - γ := by linarith
  simp only [resolvent_real_eq_inv]
  intro z hz w hw
  rw [eDist_nnDist, eDist_nnDist, ← ENNReal.coe_rpow_of_nonneg _ γ.coe_nonneg, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast [NNReal.coe_sub h1.le]
  rw [dist_eq_norm, dist_eq_norm]
  refine (norm_sub_le_of_norm_deriv_le (A := 4 * C / (1 - γ)) h0' h1'.le (by positivity)
    (fun z hz ↦ hasDerivAt_integral_inv_smul hf hz)
    (fun z hz ↦ norm_integral_inv_sq_smul_le hf hfC h0 h1 hz) hz hw).trans_eq ?_
  field_simp
  ring

/-- **The transform of a measure with a Hölder density** is Hölder on the upper half-plane. -/
@[blueprint "cor:stieltjes-density-holder"
  (title := /-- Transform of a measure with a Hölder density -/)
  (statement := /-- Let $0<\gamma<1$ and let $\rho\colon\mathbb R\to[0,\infty)$ be integrable and $\gamma$-Hölder with constant $C$. Then the Stieltjes transform of $\rho(x)\,dx$ is $\gamma$-Hölder on the upper half-plane with constant $\frac{12C}{\gamma(1-\gamma)}$. -/)
  (proof := /-- Apply \cref{thm:density-transform-holder} to $\rho$. -/)
  (latexEnv := "corollary")]
theorem holderOnWith_resolventTransform_withDensity {ρ : ℝ → ℝ} (hρ : Integrable ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρC : HolderWith C γ ρ) (h0 : 0 < γ) (h1 : γ < 1) :
    HolderOnWith (12 * C / (γ * (1 - γ))) γ
      (resolventTransform (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)))
      {z : ℂ | 0 < z.im} := by
  have hC : HolderWith C γ fun x ↦ (ρ x : ℂ) := fun x y ↦ by
    rw [isometry_ofReal.edist_eq]
    exact hρC x y
  have h := holderOnWith_integral_resolvent_smul hρ.ofReal hC h0 h1
  have heq (z : ℂ) : resolventTransform (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) z =
      ∫ x : ℝ, resolvent (R := ℝ) z x • (ρ x : ℂ) := by
    rw [resolventTransform_apply, integral_withDensity_eq_integral_toReal_smul₀
      hρ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hρ0 x), real_smul, smul_eq_mul, mul_comm]
  rwa [funext heq]

/-- A Hölder function on the open upper half-plane has an extension to the closed half-plane that is
Hölder with the same constant. -/
@[blueprint "lem:holder-extension-half-plane"
  (title := /-- Extension to the closed half-plane -/)
  (statement := /-- Let $\gamma>0$ and let $F$ be $\gamma$-Hölder with constant $K$ on the open upper half-plane, with values in a complete metric space. There is a function $G$ that is $\gamma$-Hölder with constant $K$ on the closed upper half-plane and equals $F$ on the open one. -/)
  (proof := /-- Let $G(z)=\lim_{\eta\to0^+}F(z+i\eta)$, which exists by completeness. The bound for $F$ at $z+i\eta$ and $w+i\eta$ passes to the limit, and $G=F$ on the open half-plane by continuity. -/)
  (latexEnv := "lemma")]
theorem exists_holderOnWith_extension_upperHalfPlane {X : Type*} [MetricSpace X] [CompleteSpace X]
    {F : ℂ → X} {K : ℝ≥0} (hF : HolderOnWith K γ F {z | 0 < z.im}) (h0 : 0 < γ) :
    ∃ G : ℂ → X, HolderOnWith K γ G {z | 0 ≤ z.im} ∧ EqOn G F {z | 0 < z.im} := by
  have hmem {z : ℂ} (hz : 0 ≤ z.im) {η : ℝ} (hη : 0 < η) : 0 < (z + η * I).im := by
    simpa using add_pos_of_nonneg_of_pos hz hη
  have hlim {z : ℂ} (hz : 0 ≤ z.im) :
      ∃ a, Tendsto (fun η : ℝ ↦ F (z + η * I)) (𝓝[>] 0) (𝓝 a) := by
    have hu : UniformContinuousOn (fun η : ℝ ↦ F (z + η * I)) (Ioi 0) :=
      (hF.uniformContinuousOn h0).comp
        (((uniformContinuous_const.add (ofRealCLM.uniformContinuous.mul_const' I))
          ).uniformContinuousOn) fun η hη ↦ hmem hz hη
    refine CompleteSpace.complete (cauchy_map_iff'.2 ?_)
    exact hu.mono_left (le_inf ((Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds).trans
      (nhds_prod_eq.symm.le.trans (nhds_le_uniformity 0)))
      ((Filter.prod_mono inf_le_right inf_le_right).trans prod_principal_principal.le))
  have : Nonempty X := ⟨F 0⟩
  choose! G hG using fun (z : ℂ) (hz : 0 ≤ z.im) ↦ hlim hz
  refine ⟨G, fun z hz w hw ↦ ?_, fun z hz ↦ ?_⟩
  · refine le_of_tendsto ((hG z hz).edist (hG w hw)) ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    simpa only [edist_add_right] using hF.edist_le (hmem hz hη) (hmem hw hη)
  · refine tendsto_nhds_unique (hG z (le_of_lt hz)) ?_
    have hc : ContinuousAt F z := (hF.continuousOn h0).continuousAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds hz)
    have h1 : Tendsto (fun η : ℝ ↦ z + η * I) (𝓝[>] 0) (𝓝 z) :=
      ((Continuous.tendsto' (by fun_prop) 0 z (by simp)).mono_left nhdsWithin_le_nhds)
    exact hc.tendsto.comp h1

/-- **The transform of a measure with a Hölder density up to the real axis.** -/
@[blueprint "thm:stieltjes-density-holder-closed"
  (title := /-- Hölder continuity of the transform up to the real axis -/)
  (statement := /-- In the setting of \cref{cor:stieltjes-density-holder} the transform has an extension to the closed upper half-plane that is $\gamma$-Hölder with constant $\frac{12C}{\gamma(1-\gamma)}$. -/)
  (proof := /-- Combine \cref{cor:stieltjes-density-holder,lem:holder-extension-half-plane}. -/)
  (latexEnv := "theorem")]
theorem exists_holderOnWith_eqOn_resolventTransform_withDensity {ρ : ℝ → ℝ} (hρ : Integrable ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρC : HolderWith C γ ρ) (h0 : 0 < γ) (h1 : γ < 1) :
    ∃ G : ℂ → ℂ, HolderOnWith (12 * C / (γ * (1 - γ))) γ G {z | 0 ≤ z.im} ∧
      EqOn G (resolventTransform (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)))
        {z : ℂ | 0 < z.im} :=
  exists_holderOnWith_extension_upperHalfPlane
    (holderOnWith_resolventTransform_withDensity hρ hρ0 hρC h0 h1) h0

/-! ### Local estimates on regions closed under upward translation -/

/-- Within one height, the average of the imaginary parts controls the full difference. -/
@[blueprint "lem:stieltjes-sub-height"
  (title := /-- Comparison within one height -/)
  (statement := /-- For the Stieltjes transform $m$ of a finite measure, if $z,w\in\mathbb H$ and $|z-w|\le\min(\operatorname{Im}z,\operatorname{Im}w)$, then $|m(z)-m(w)|\le(\operatorname{Im}m(z)+\operatorname{Im}m(w))/2$. -/)
  (proof := /-- For $r_z=(x-z)^{-1}$ we have $|r_z-r_w|=|z-w||r_z||r_w|$ and $\operatorname{Im}r_z=(\operatorname{Im}z)|r_z|^2$ by \cref{lem:stieltjes-kernel}. Bound the product by half the sum of squares and integrate using \cref{lem:stieltjes-integrable}. -/)
  (latexEnv := "lemma")]
private theorem norm_sub_le_half_im_add {μ : Measure ℝ} [IsFiniteMeasure μ] {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im) (hdz : ‖z - w‖ ≤ z.im) (hdw : ‖z - w‖ ≤ w.im) :
    ‖resolventTransform μ z - resolventTransform μ w‖ ≤
      ((resolventTransform μ z).im + (resolventTransform μ w).im) / 2 := by
  have hz' := integrable_resolvent_of_im_ne_zero (μ := μ) hz.ne'
  have hw' := integrable_resolvent_of_im_ne_zero (μ := μ) hw.ne'
  have him (u : ℂ) (x : ℝ) : (resolvent u x).im = u.im * ‖resolvent u x‖ ^ 2 := by
    simp [resolvent_real_eq_inv, inv_im, normSq_eq_norm_sq, div_eq_mul_inv]
  simp only [resolventTransform_apply]
  have iz : Integrable (fun x ↦ (resolvent z x).im) μ := hz'.im
  have iw : Integrable (fun x ↦ (resolvent w x).im) μ := hw'.im
  have hi {u : ℂ} (hu : Integrable (resolvent u) μ) :
      (∫ x, resolvent u x ∂μ).im = ∫ x, (resolvent u x).im ∂μ := (integral_im hu).symm
  rw [hi hz', hi hw', ← integral_add iz iw, ← integral_div,
    ← integral_sub hz' hw']
  refine norm_integral_le_of_norm_le ((iz.add iw).div_const 2) (.of_forall fun x ↦ ?_)
  have he : resolvent z x - resolvent w x = (z - w) * (resolvent z x * resolvent w x) := by
    have h₁ := ofReal_sub_ne_zero hz.ne' x
    have h₂ := ofReal_sub_ne_zero hw.ne' x
    simp only [resolvent_real_eq_inv]
    field_simp
    ring
  simp only [he, norm_mul, him]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_assoc]
  calc
    _ ≤ ‖z - w‖ * (‖resolvent z x‖ ^ 2 + ‖resolvent w x‖ ^ 2) := by
      gcongr
      nlinarith [sq_nonneg (‖resolvent z x‖ - ‖resolvent w x‖)]
    _ ≤ _ := by rw [mul_add]; gcongr

/-- Sum the increments from height `h` down to the first dyadic step below the starting height. -/
@[blueprint "lem:holder-vertical-steps"
  (title := /-- Summing vertical increments -/)
  (statement := /-- Suppose $\gamma>0$, $C\ge0$, $z\in\mathbb H$ and $F$ satisfies $|F(z+it)-F(z+iu)|\le C(t-u)^\gamma$ for $0\le u\le t$ with $t-u\le\operatorname{Im}z+u$. Then $|F(z+ih)-F(z)|\le Ch^\gamma/(1-2^{-\gamma})$ for $h\ge0$. -/)
  (proof := /-- Induct on $n$ such that $h\le2^n\operatorname{Im}z$, splitting the interval at $h/2$. -/)
  (latexEnv := "lemma")]
private theorem norm_vertical_sub_le {Y : Type*} [NormedAddCommGroup Y] {F : ℂ → Y}
    {z : ℂ} {r B : ℝ} (hz : 0 < z.im) (hr : 0 < r) (hB : 0 ≤ B)
    (h : ∀ t u : ℝ, 0 ≤ u → u ≤ t → t - u ≤ z.im + u →
      ‖F (z + t * I) - F (z + u * I)‖ ≤ B * (t - u) ^ r)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖F (z + t * I) - F z‖ ≤ B / (1 - (1 / 2 : ℝ) ^ r) * t ^ r := by
  let q := (1 / 2 : ℝ) ^ r
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hr
  have hq₀ : 0 ≤ q := by positivity
  have hpos := sub_pos.mpr hq
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / z.im) one_lt_two
  have htn := (div_lt_iff₀ hz).mp hn
  clear hn
  induction n generalizing t with
  | zero =>
    have hstep := h t 0 le_rfl ht (by simpa using htn.le)
    simp only [ofReal_zero, zero_mul, add_zero, sub_zero] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right
      (le_div_self hB hpos (sub_le_self _ hq₀)) (by positivity))
  | succ n ih =>
    rw [pow_succ] at htn
    have hhalf := ih (t / 2) (by positivity) (by linarith)
    have hstep := h t (t / 2) (by positivity) (by linarith) (by linarith)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F (z + (t / 2 : ℝ) * I)) _).trans
      ((add_le_add hstep hhalf).trans ?_)
    rw [show t - t / 2 = t / 2 by ring, show t / 2 = 1 / 2 * t by ring,
      Real.mul_rpow (by norm_num) ht]
    change B * (q * t ^ r) + B / (1 - q) * (q * t ^ r) ≤ B / (1 - q) * t ^ r
    have hle := mul_le_of_le_one_left (show 0 ≤ B * t ^ r by positivity) hq.le
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hle hpos.le]

/-- A Hölder estimate within both heights extends to all pairs by vertical translation. -/
@[blueprint "lem:holder-within-height"
  (title := /-- From short steps to arbitrary distances -/)
  (statement := /-- On an upward closed subset of $\mathbb H$, suppose $|F(z)-F(w)|\le B|z-w|^r$ whenever $|z-w|$ is at most both heights, with $B\ge0$ and $r>0$. Then $F$ is $r$-Hölder with constant $B+2B/(1-2^{-r})$. -/)
  (proof := /-- Translate both points upwards by $|z-w|$. Compare there and control both vertical increments by \cref{lem:holder-vertical-steps}. -/)
  (latexEnv := "lemma")]
private theorem holderOnWith_of_le_height {Y : Type*} [NormedAddCommGroup Y] {F : ℂ → Y}
    {s : Set ℂ} {B : ℝ} (hB : 0 ≤ B) (hγ : 0 < γ) (hs : ∀ z ∈ s, 0 < z.im)
    (hup : ∀ z ∈ s, ∀ t : ℝ, 0 ≤ t → z + t * I ∈ s)
    (near : ∀ z ∈ s, ∀ w ∈ s, ‖z - w‖ ≤ z.im → ‖z - w‖ ≤ w.im →
      ‖F z - F w‖ ≤ B * ‖z - w‖ ^ (γ : ℝ)) :
    HolderOnWith (B + 2 * (B / (1 - (1 / 2 : ℝ) ^ (γ : ℝ)))).toNNReal γ F s := by
  have hr : 0 < (γ : ℝ) := by exact_mod_cast hγ
  intro z hz w hw
  let d := ‖z - w‖
  have hd : 0 ≤ d := norm_nonneg _
  have vertical (v : ℂ) (hv : v ∈ s) := norm_vertical_sub_le (F := F) (hs v hv) hr hB
    (fun t u hu hut htu ↦ by
      have he : ‖(v + t * I) - (v + u * I)‖ = t - u := by
        rw [add_sub_add_left_eq_sub, ← sub_mul, ← ofReal_sub, norm_mul, norm_I, mul_one,
          norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hut)]
      rw [← he]
      apply near _ (hup v hv t (hu.trans hut)) _ (hup v hv u hu)
      · rw [he]; simpa using htu.trans (by gcongr : v.im + u ≤ v.im + t)
      · rw [he]; simpa using htu) d hd
  have middle := near _ (hup z hz d hd) _ (hup w hw d hd)
    (by simpa [d] using (show d ≤ z.im + d from le_add_of_nonneg_left (hs z hz).le))
    (by simpa [d] using (show d ≤ w.im + d from le_add_of_nonneg_left (hs w hw).le))
  rw [add_sub_add_right_eq_sub] at middle
  have hz' := vertical z hz
  rw [norm_sub_rev] at hz'
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg γ.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [dist_eq_norm, dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hz' ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add middle (vertical w hw)))).trans ?_)
  rw [← add_mul, ← add_mul]
  gcongr
  refine le_trans ?_ (Real.le_coe_toNNReal _)
  exact le_of_eq (by ring)

/-- A Hölder estimate for the smaller of the difference and the sum of imaginary parts
suffices on any region of the upper half-plane closed under upward translation. -/
-- leanbrowse: supporting = local Hölder estimate
@[blueprint "lem:stieltjes-holder-min"
  (title := /-- From a two-point alternative to Hölder continuity -/)
  (statement := /-- Let $m$ be the Stieltjes transform of a finite measure and $D\subseteq\mathbb H$ be closed under upward translation. Suppose $\min(|m(z)-m(w)|,\operatorname{Im}m(z)+\operatorname{Im}m(w))\le B|z-w|^r$ on $D$, with $r>0$ and $B\ge0$. Then $m$ is $r$-Hölder on $D$ with constant $B+2B/(1-2^{-r})$. -/)
  (proof := /-- Apply \cref{lem:holder-within-height} using \cref{lem:stieltjes-sub-height}. -/)
  (latexEnv := "lemma")]
theorem holderOnWith_resolventTransform_of_min_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {s : Set ℂ} {B : ℝ} (hB : 0 ≤ B) (hγ : 0 < γ) (hs : ∀ z ∈ s, 0 < z.im)
    (hup : ∀ z ∈ s, ∀ t : ℝ, 0 ≤ t → z + t * I ∈ s)
    (h : ∀ z ∈ s, ∀ w ∈ s, min ‖resolventTransform μ z - resolventTransform μ w‖
      ((resolventTransform μ z).im + (resolventTransform μ w).im) ≤ B * ‖z - w‖ ^ (γ : ℝ)) :
    HolderOnWith (B + 2 * (B / (1 - (1 / 2 : ℝ) ^ (γ : ℝ)))).toNNReal γ
      (resolventTransform μ) s := by
  refine holderOnWith_of_le_height hB hγ hs hup fun z hz w hw hdz hdw ↦ ?_
  have hhalf := norm_sub_le_half_im_add (μ := μ) (hs z hz) (hs w hw) hdz hdw
  have hsum := hhalf.trans (half_le_self (add_nonneg
    (im_resolventTransform_nonneg (hs z hz).le) (im_resolventTransform_nonneg (hs w hw).le)))
  simpa only [min_eq_left hsum] using h z hz w hw

/-- Estimates above common levels of the imaginary part give a uniform Hölder constant. -/
-- leanbrowse: supporting = superlevel estimate
@[blueprint "lem:stieltjes-holder-superlevel"
  (title := /-- Hölder continuity from common levels of the imaginary part -/)
  (statement := /-- Fix an integer $n\ge1$ and $B,K\in\mathbb R$. Let $m$ be the Stieltjes transform of a finite measure with $\operatorname{Im}m\le B$ on an upward closed $D\subseteq\mathbb H$. For $0<q\le1$, assume $|m(z)-m(w)|\le Kq$ if $z,w\in D$, $|z-w|\le q^n$ and both imaginary parts are at least $q$. Then $m$ is $1/n$-Hölder on $D$ with constant depending only on $n,B,K$. -/)
  (proof := /-- For distances below both heights, \cref{lem:stieltjes-sub-height} and $|\operatorname{Im}(m(z)-m(w))|\le|m(z)-m(w)|$ bound the increment by twice either imaginary part. Use $q=|z-w|^{1/n}$ for distances at most one and the bound $B$ otherwise. Apply \cref{lem:holder-within-height}. -/)
  (latexEnv := "lemma")]
theorem exists_forall_holderOnWith_resolventTransform_of_superlevel {n : ℕ} (hn : 0 < n)
    (B K : ℝ) :
    ∃ C : ℝ≥0, ∀ {μ : Measure ℝ} [IsFiniteMeasure μ] {s : Set ℂ},
      (∀ z ∈ s, 0 < z.im) → (∀ z ∈ s, ∀ t : ℝ, 0 ≤ t → z + t * I ∈ s) →
      (∀ z ∈ s, (resolventTransform μ z).im ≤ B) →
      (∀ z ∈ s, ∀ w ∈ s, ∀ q : ℝ, 0 < q → q ≤ 1 → ‖z - w‖ ≤ q ^ n →
        q ≤ (resolventTransform μ z).im → q ≤ (resolventTransform μ w).im →
        ‖resolventTransform μ z - resolventTransform μ w‖ ≤ K * q) →
      HolderOnWith C (1 / n) (resolventTransform μ) s := by
  let D := max 2 (max B K)
  let r : ℝ≥0 := 1 / n
  have hD : 0 ≤ D := zero_le_two.trans (le_max_left _ _)
  refine ⟨(D + 2 * (D / (1 - (1 / 2 : ℝ) ^ (r : ℝ)))).toNNReal, ?_⟩
  intro μ _ s hs hup hb h
  refine holderOnWith_of_le_height hD (show 0 < r by unfold r; positivity) hs hup ?_
  intro z hz w hw hdz hdw
  have hhalf := norm_sub_le_half_im_add (μ := μ) (hs z hz) (hs w hw) hdz hdw
  simp only [r, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
  rcases le_total 1 ‖z - w‖ with hd | hd
  · have hBD : B ≤ D := (le_max_left _ _).trans (le_max_right _ _)
    refine hhalf.trans (le_trans ?_ (le_mul_of_one_le_right hD
      (Real.one_le_rpow hd (by positivity))))
    linarith [hb z hz, hb w hw]
  by_cases he : z = w
  · subst w
    rw [sub_self, norm_zero]
    positivity
  let q := ‖z - w‖ ^ (1 / (n : ℝ))
  have hq : 0 < q := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr he) _
  have hq₁ : q ≤ 1 := Real.rpow_le_one (norm_nonneg _) hd (by positivity)
  have heq : q ^ n = ‖z - w‖ := by
    unfold q
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      one_div_mul_cancel (by positivity : (n : ℝ) ≠ 0), Real.rpow_one]
  rcases le_or_gt ‖resolventTransform μ z - resolventTransform μ w‖ (2 * q) with hsmall | hlarge
  · exact hsmall.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le)
  have him := abs_im_le_norm (resolventTransform μ z - resolventTransform μ w)
  rw [sub_im, abs_le] at him
  have hzq : q ≤ (resolventTransform μ z).im := by linarith only [hlarge, hhalf, him.1]
  have hwq : q ≤ (resolventTransform μ w).im := by linarith only [hlarge, hhalf, him.2]
  exact (h z hz w hw q hq hq₁ heq.ge hzq hwq).trans
    (mul_le_mul_of_nonneg_right ((le_max_right B K).trans (le_max_right _ _)) hq.le)

end MeasureTheory

end

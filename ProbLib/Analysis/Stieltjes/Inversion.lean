/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import ProbLib.Analysis.Stieltjes.Basic

import Architect
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stieltjes inversion

Let `μ` be a finite measure on `ℝ` with Stieltjes transform `m`. As `η → 0⁺`, the measures with
density `π⁻¹ Im m(x + iη)` converge to `μ`. We prove this in integrated form against bounded
continuous functions and for intervals, where the two endpoints count with weight one half. We also
prove that `μ` does not charge a set on which the boundary values of `Im m` vanish, and that a
family of finite measures is measurable in a parameter if its transforms are.

## Main statements

* `MeasureTheory.tendsto_integral_im_resolventTransform_smul`: inversion for bounded continuous
  functions with values in a Banach space.
* `MeasureTheory.tendsto_intervalIntegral_im_resolventTransform`: inversion for intervals.
* `MeasureTheory.measure_eq_zero_of_tendsto_im_resolventTransform`: vanishing boundary values.
* `MeasureTheory.Measure.measurable_of_measurable_resolventTransform`: measurable families.

## References

* [G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*]
  [anderson_guionnet_zeitouni2010], Theorem 2.4.3

## Sources

Adapted from TauCeti, commit 5d07c80, files `Inversion.lean` and `Density.lean` in
`TauCeti/MeasureTheory/Measure/ResolventTransform/`; modified by the ProbLib contributors. This
concerns the interval version and the statement on null sets.

## Tags

Stieltjes transform, Stieltjes inversion, Poisson kernel
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Real

namespace MeasureTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

section TestFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Poisson kernel at height `η` is a rescaling of `(1 + u²)⁻¹`. -/
@[blueprint "lem:poisson-rescale"
  (title := /-- Rescaling the Poisson kernel -/)
  (statement := /-- For $\eta>0$, $t\in\mathbb R$ and $g\colon\mathbb R\to E$, $\int\frac{\eta}{(t-x)^2+\eta^2}g(x)\,dx=\int\frac{1}{1+u^2}g(t+\eta u)\,du$. -/)
  (proof := /-- Substitute $x=t+\eta u$. -/)
  (latexEnv := "lemma")]
private theorem integral_poisson_smul {η : ℝ} (hη : 0 < η) (t : ℝ) (g : ℝ → E) :
    ∫ x, (η / ((t - x) ^ 2 + η ^ 2)) • g x = ∫ u, (1 + u ^ 2)⁻¹ • g (t + η * u) := by
  let G : ℝ → E := fun x ↦ (η / ((t - x) ^ 2 + η ^ 2)) • g x
  have e : (fun u ↦ (1 + u ^ 2)⁻¹ • g (t + η * u)) = fun u ↦ η • G (t + η * u) := by
    funext u
    simp only [G, smul_smul]
    congr 1
    have h : 0 < 1 + u ^ 2 := by positivity
    have h' : 0 < (t - (t + η * u)) ^ 2 + η ^ 2 := by positivity
    field_simp
    ring
  have d := Measure.integral_comp_mul_left (fun x ↦ G (t + x)) η
  rw [integral_add_left_eq_self G, abs_of_pos (inv_pos.mpr hη)] at d
  rw [e, integral_smul, d, smul_inv_smul₀ hη.ne']

/-- The Poisson kernel at height `η > 0` is integrable. -/
@[blueprint "lem:poisson-integrable"
  (title := /-- Integrability of the Poisson kernel -/)
  (statement := /-- For $\eta>0$ and $t\in\mathbb R$ the function $x\mapsto\eta/((t-x)^2+\eta^2)$ is integrable on $\mathbb R$. -/)
  (proof := /-- It is a translate and a dilate of $(1+u^2)^{-1}$. -/)
  (latexEnv := "lemma")]
private theorem integrable_poisson {η : ℝ} (hη : 0 < η) (t : ℝ) :
    Integrable fun x ↦ η / ((t - x) ^ 2 + η ^ 2) := by
  have h := ((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hη.ne')).comp_sub_left
    t).const_mul η⁻¹
  refine h.congr (.of_forall fun x ↦ ?_)
  dsimp only
  field_simp
  ring

/-- Testing `Im m(· + iη)` against `f` is the same as integrating the Poisson average of `f` against
the measure. -/
-- leanbrowse: supporting = smoothing
@[blueprint "lem:stieltjes-smoothing"
  (title := /-- Smoothed integral -/)
  (statement := /-- Let $\mu$ be finite, $f\colon\mathbb R\to E$ bounded and continuous, and $\eta>0$. Then $\int\operatorname{Im}m_\mu(x+i\eta)f(x)\,dx=\int\!\!\int\frac{f(t+\eta u)}{1+u^2}\,du\,\mu(dt)$. -/)
  (proof := /-- Insert \cref{lem:stieltjes-im}, exchange the integrals, which is allowed since the Poisson kernel is integrable by \cref{lem:poisson-integrable} with integral independent of $t$, and use \cref{lem:poisson-rescale}. -/)
  (latexEnv := "lemma")]
theorem integral_im_resolventTransform_smul [CompleteSpace E] (f : ℝ →ᵇ E) {η : ℝ}
    (hη : 0 < η) :
    ∫ x : ℝ, (resolventTransform μ (x + η * I)).im • f x =
      ∫ t, (∫ u, (1 + u ^ 2)⁻¹ • f (t + η * u)) ∂μ := by
  let G : ℝ × ℝ → E := fun p ↦ (η / ((p.2 - p.1) ^ 2 + η ^ 2)) • f p.1
  have hGc : Continuous G :=
    (continuous_const.div (by fun_prop) fun p ↦ by positivity).smul
      (f.continuous.comp continuous_fst)
  have hG : Integrable G (volume.prod μ) := by
    refine (integrable_prod_iff' hGc.aestronglyMeasurable).2 ⟨.of_forall fun t ↦ ?_, ?_⟩
    · exact (integrable_poisson hη t).smul_bdd ‖f‖ f.continuous.aestronglyMeasurable
        (.of_forall f.norm_coe_le_norm)
    · refine .of_bound (hGc.norm.comp continuous_swap).aestronglyMeasurable.integral_prod_right'
        (π * ‖f‖) (.of_forall fun t ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      calc ∫ x, ‖G (x, t)‖ ≤ ∫ x, (η / ((t - x) ^ 2 + η ^ 2)) • ‖f‖ := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              ((integrable_poisson hη t).smul_const _) (.of_forall fun x ↦ ?_)
            dsimp only [G]
            rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
            gcongr
            exact f.norm_coe_le_norm x
        _ = π * ‖f‖ := by
            rw [integral_poisson_smul hη t fun _ ↦ ‖f‖, integral_smul_const,
              integral_univ_inv_one_add_sq, smul_eq_mul]
  calc ∫ x : ℝ, (resolventTransform μ (x + η * I)).im • f x = ∫ x, ∫ t, G (x, t) ∂μ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp [G, im_resolventTransform, integral_smul_const]
    _ = ∫ t, (∫ x, G (x, t)) ∂μ := integral_integral_swap hG
    _ = _ := integral_congr_ae (.of_forall fun t ↦ integral_poisson_smul hη t f)

/-- **Stieltjes inversion for test functions.** For a finite measure `μ` on `ℝ` and a bounded
continuous function `f`, the integrals `∫ Im m(x + iη) f(x) dx` tend to `π ∫ f dμ` as `η → 0⁺`. -/
@[blueprint "thm:stieltjes-inversion"
  (title := /-- Stieltjes inversion for test functions -/)
  (statement := /-- Let $\mu$ be a finite measure on $\mathbb R$, let $E$ be a Banach space and $f\colon\mathbb R\to E$ bounded and continuous. Then $\int\operatorname{Im}m_\mu(x+i\eta)f(x)\,dx\to\pi\int f\,d\mu$ as $\eta\to0^+$. -/)
  (proof := /-- By \cref{lem:stieltjes-smoothing} the left side is an integral of $f(t+\eta u)/(1+u^2)$ over $\mu(dt)\,du$. Apply dominated convergence twice and $\int(1+u^2)^{-1}du=\pi$. -/)
  (latexEnv := "theorem")]
theorem tendsto_integral_im_resolventTransform_smul [CompleteSpace E] (f : ℝ →ᵇ E) :
    Tendsto (fun η : ℝ ↦ ∫ x : ℝ, (resolventTransform μ (x + η * I)).im • f x) (𝓝[>] 0)
      (𝓝 (π • ∫ x, f x ∂μ)) := by
  have hb (t η u : ℝ) : ‖(1 + u ^ 2)⁻¹ • f (t + η * u)‖ ≤ (1 + u ^ 2)⁻¹ * ‖f‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact f.norm_coe_le_norm _
  have hi : Integrable fun u : ℝ ↦ (1 + u ^ 2)⁻¹ * ‖f‖ :=
    integrable_inv_one_add_sq.mul_const _
  have hcu (t η : ℝ) : Continuous fun u : ℝ ↦ (1 + u ^ 2)⁻¹ • f (t + η * u) :=
    (Continuous.inv₀ (by fun_prop) fun u ↦ by positivity).smul (by fun_prop)
  have hct (η : ℝ) : Continuous fun t : ℝ ↦ ∫ u, (1 + u ^ 2)⁻¹ • f (t + η * u) :=
    continuous_of_dominated (fun t ↦ (hcu t η).aestronglyMeasurable)
      (fun t ↦ .of_forall (hb t η)) hi (.of_forall fun u ↦ by fun_prop)
  have hlim : Tendsto (fun η : ℝ ↦ ∫ t, (∫ u, (1 + u ^ 2)⁻¹ • f (t + η * u)) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ t, π • f t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ∫ u : ℝ, (1 + u ^ 2)⁻¹ * ‖f‖)
      (.of_forall fun η ↦ (hct η).aestronglyMeasurable)
      (.of_forall fun η ↦ .of_forall fun t ↦ norm_integral_le_of_norm_le hi (.of_forall (hb t η)))
      (integrable_const _) (.of_forall fun t ↦ ?_)
    have h0 : ∫ u : ℝ, (1 + u ^ 2)⁻¹ • f (t + 0 * u) = π • f t := by
      simp [integral_smul_const]
    rw [← h0]
    refine (Continuous.tendsto ?_ 0).mono_left nhdsWithin_le_nhds
    exact continuous_of_dominated (fun η ↦ (hcu t η).aestronglyMeasurable)
      (fun η ↦ .of_forall (hb t η)) hi (.of_forall fun u ↦ by fun_prop)
  rw [integral_smul] at hlim
  exact hlim.congr' (eventually_mem_nhdsWithin.mono fun η hη ↦
    (integral_im_resolventTransform_smul f hη).symm)

end TestFunctions

section Intervals

/-- The integral of the Poisson kernel over an interval is a difference of arctangents. -/
@[blueprint "lem:poisson-interval"
  (title := /-- Poisson kernel on an interval -/)
  (statement := /-- For $\eta\ne0$, $\int_a^b\frac{\eta}{(t-x)^2+\eta^2}\,dx=\arctan\frac{b-t}\eta-\arctan\frac{a-t}\eta$. -/)
  (proof := /-- The integrand is the derivative of $x\mapsto\arctan((x-t)/\eta)$. -/)
  (latexEnv := "lemma")]
private theorem intervalIntegral_poisson {η : ℝ} (hη : η ≠ 0) (a b t : ℝ) :
    ∫ x in a..b, η / ((t - x) ^ 2 + η ^ 2) =
      Real.arctan ((b - t) / η) - Real.arctan ((a - t) / η) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ Real.arctan ((x - t) / η))
    (fun x _ ↦ ?_) (Continuous.intervalIntegrable
      (continuous_const.div (by fun_prop) fun x ↦ by positivity) _ _)
  have h := (((hasDerivAt_id' x).sub_const t).div_const η).arctan
  convert h using 1
  field_simp
  ring

/-- Integrating the imaginary part of the transform over a horizontal segment gives an integral of
arctangents. -/
@[blueprint "lem:stieltjes-interval"
  (title := /-- Horizontal segments -/)
  (statement := /-- If $\mu$ is finite and $\eta\ne0$ then $\int_a^b\operatorname{Im}m_\mu(x+i\eta)\,dx=\int(\arctan\frac{b-t}\eta-\arctan\frac{a-t}\eta)\,\mu(dt)$. -/)
  (proof := /-- Insert \cref{lem:stieltjes-im}, exchange the integrals and use \cref{lem:poisson-interval}. -/)
  (latexEnv := "lemma")]
theorem intervalIntegral_im_resolventTransform (a b : ℝ) {η : ℝ} (hη : η ≠ 0) :
    ∫ x in a..b, (resolventTransform μ (x + η * I)).im =
      ∫ t, (Real.arctan ((b - t) / η) - Real.arctan ((a - t) / η)) ∂μ := by
  have hz (x : ℝ) : ((x : ℂ) + η * I).re = x ∧ ((x : ℂ) + η * I).im = η := by simp
  simp only [im_resolventTransform, (hz _).1, (hz _).2]
  rw [intervalIntegral_integral_swap]
  · simp_rw [intervalIntegral_poisson hη]
  have : IsFiniteMeasure (volume.restrict (uIoc a b)) := isFiniteMeasure_restrict.2
    (ne_top_of_le_ne_top isCompact_uIcc.measure_lt_top.ne (measure_mono uIoc_subset_uIcc))
  refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) |η|⁻¹ (.of_forall ?_)
  · exact continuous_const.div (by fun_prop) fun p ↦ by positivity
  · rintro ⟨x, t⟩
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < (t - x) ^ 2 + η ^ 2)]
    calc |η| / ((t - x) ^ 2 + η ^ 2) ≤ |η| / η ^ 2 :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)
      _ = |η|⁻¹ := by rw [← sq_abs]; field_simp

/-- As `η → 0⁺`, `arctan (s / η)` tends to `π / 2` times the sign of `s`. -/
@[blueprint "lem:arctan-sign"
  (title := /-- Arctangent and sign -/)
  (statement := /-- For $s\in\mathbb R$, $\arctan(s/\eta)\to\frac\pi2\operatorname{sign}(s)$ as $\eta\to0^+$. -/)
  (proof := /-- Distinguish the sign of $s$ and use the limits of the arctangent at $\pm\infty$. -/)
  (latexEnv := "lemma")]
private theorem tendsto_arctan_div_nhdsGT (s : ℝ) :
    Tendsto (fun η : ℝ ↦ Real.arctan (s / η)) (𝓝[>] 0) (𝓝 (π / 2 * Real.sign s)) := by
  simp only [div_eq_mul_inv s]
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [Real.sign_of_neg hs, mul_neg_one]
    exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg hs)
  · simp
  · rw [Real.sign_of_pos hs, mul_one]
    exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop hs)

/-- **Stieltjes inversion for intervals.** The endpoints count with weight one half. -/
@[blueprint "thm:stieltjes-inversion-interval"
  (title := /-- Stieltjes inversion for intervals -/)
  (statement := /-- Let $\mu$ be a finite measure on $\mathbb R$ and $a<b$. Then $\frac1\pi\int_a^b\operatorname{Im}m_\mu(x+i\eta)\,dx\to\mu((a,b))+\frac12(\mu(\{a\})+\mu(\{b\}))$ as $\eta\to0^+$. -/)
  (proof := /-- By \cref{lem:stieltjes-interval} the left side is the integral of a function of $t$ bounded by one, which converges to $\frac12(\operatorname{sign}(b-t)-\operatorname{sign}(a-t))$ by \cref{lem:arctan-sign}. Apply dominated convergence. -/)
  (latexEnv := "theorem")]
theorem tendsto_intervalIntegral_im_resolventTransform {a b : ℝ} (hab : a < b) :
    Tendsto (fun η : ℝ ↦ π⁻¹ * ∫ x in a..b, (resolventTransform μ (x + η * I)).im) (𝓝[>] 0)
      (𝓝 (μ.real (Ioo a b) + (μ.real {a} + μ.real {b}) / 2)) := by
  have hπ := Real.pi_pos
  let φ : ℝ → ℝ := fun t ↦ (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) t +
    (({a} : Set ℝ).indicator (fun _ ↦ (1 / 2 : ℝ)) t + ({b} : Set ℝ).indicator (fun _ ↦ 1 / 2) t)
  have hφ : ∫ t, φ t ∂μ = μ.real (Ioo a b) + (μ.real {a} + μ.real {b}) / 2 := by
    have hi {s : Set ℝ} (hs : MeasurableSet s) (c : ℝ) :
        Integrable (s.indicator fun _ ↦ c) μ := (integrable_const c).indicator hs
    have h2 : Integrable (fun t ↦ ({a} : Set ℝ).indicator (fun _ ↦ (1 / 2 : ℝ)) t +
        ({b} : Set ℝ).indicator (fun _ ↦ 1 / 2) t) μ :=
      (hi (measurableSet_singleton a) _).add (hi (measurableSet_singleton b) _)
    rw [integral_add (hi measurableSet_Ioo _) h2,
      integral_add (hi (measurableSet_singleton a) _) (hi (measurableSet_singleton b) _)]
    simp only [integral_indicator_const _ measurableSet_Ioo,
      integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul]
    ring
  rw [← hφ]
  have hlim : Tendsto (fun η : ℝ ↦ ∫ t, π⁻¹ * (Real.arctan ((b - t) / η) -
      Real.arctan ((a - t) / η)) ∂μ) (𝓝[>] 0) (𝓝 (∫ t, φ t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
      (.of_forall fun η ↦ (Measurable.aestronglyMeasurable (by fun_prop)))
      (.of_forall fun η ↦ .of_forall fun t ↦ ?_) (integrable_const 1) (.of_forall fun t ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hπ, inv_mul_le_iff₀ hπ, mul_one, abs_le]
      constructor <;> linarith [Real.arctan_lt_pi_div_two ((b - t) / η),
        Real.neg_pi_div_two_lt_arctan ((b - t) / η), Real.arctan_lt_pi_div_two ((a - t) / η),
        Real.neg_pi_div_two_lt_arctan ((a - t) / η)]
    · have h := ((tendsto_arctan_div_nhdsGT (b - t)).sub
        (tendsto_arctan_div_nhdsGT (a - t))).const_mul π⁻¹
      convert h using 2
      rw [← mul_sub, ← mul_assoc, show π⁻¹ * (π / 2) = 1 / 2 by field_simp]
      simp only [φ, indicator_apply, mem_Ioo, mem_singleton_iff]
      rcases lt_trichotomy t a with h1 | rfl | h1
      · rw [Real.sign_of_pos (by linarith), Real.sign_of_pos (by linarith)]
        simp [h1.not_gt, h1.ne, (h1.trans hab).ne]
      · rw [Real.sign_of_pos (by linarith)]
        simp [hab.ne]
      rcases lt_trichotomy t b with h2 | rfl | h2
      · rw [Real.sign_of_pos (by linarith), Real.sign_of_neg (by linarith)]
        simp [h1, h2, h1.ne', h2.ne]
        norm_num
      · rw [Real.sign_of_neg (show a - t < 0 by linarith)]
        simp [hab.ne']
      · rw [Real.sign_of_neg (by linarith), Real.sign_of_neg (by linarith)]
        simp [h2.not_gt, h1.ne', h2.ne']
  refine hlim.congr' (eventually_mem_nhdsWithin.mono fun η hη ↦ ?_)
  dsimp only
  rw [intervalIntegral_im_resolventTransform a b (mem_Ioi.1 hη).ne', integral_const_mul]

end Intervals

/-- If `μ` is at most `ν` on all small closed balls around the points of `t`, then `μ t ≤ ν t`. The
set `t` need not be measurable. -/
-- leanbrowse: supporting = covering
@[blueprint "lem:measure-le-of-balls"
  (title := /-- Comparison of measures on small balls -/)
  (statement := /-- Let $X$ be a separable metric space with the Besicovitch covering property, for example $\mathbb R$. Let $\mu$ be an s-finite and $\nu$ a locally finite Borel measure on $X$ and let $t\subset X$. If $\mu(\bar B(x,\delta))\le\nu(\bar B(x,\delta))$ for every $x\in t$ and all sufficiently small $\delta>0$, then $\mu(t)\le\nu(t)$. -/)
  (proof := /-- This is the Besicovitch covering theorem. -/)
  (latexEnv := "lemma")]
theorem measure_le_of_eventually_closedBall_le {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [SFinite μ] [IsLocallyFiniteMeasure ν] {t : Set X}
    (h : ∀ x ∈ t, ∀ᶠ δ : ℝ in 𝓝[>] 0, μ (closedBall x δ) ≤ ν (closedBall x δ)) : μ t ≤ ν t :=
  (Besicovitch.vitaliFamily μ).measure_le_of_frequently_le ν .rfl t fun x hx ↦
    (Besicovitch.tendsto_filterAt μ x).frequently (h x hx).frequently

/-- A finite measure does not charge a set at every point of which the imaginary part of its
transform has vertical limit zero. The set need not be measurable. -/
@[blueprint "thm:stieltjes-null"
  (title := /-- Vanishing boundary values -/)
  (statement := /-- Let $\mu$ be a finite measure on $\mathbb R$ and $s\subset\mathbb R$ with $\operatorname{Im}m_\mu(x+i\eta)\to0$ as $\eta\to0^+$ for every $x\in s$. Then $\mu(s)=0$. -/)
  (proof := /-- Let $c>0$. By \cref{prop:stieltjes-mass-interval}, $\mu([x-\eta,x+\eta])\le2\eta c$ for $x\in s$ and small $\eta$. By \cref{lem:measure-le-of-balls}, $\mu(t)\le c|t|$ for bounded $t\subset s$. Let $c\to0$. -/)
  (latexEnv := "theorem")]
theorem measure_eq_zero_of_tendsto_im_resolventTransform {s : Set ℝ}
    (h : ∀ x ∈ s, Tendsto (fun η : ℝ ↦ (resolventTransform μ (x + η * I)).im)
      (𝓝[>] 0) (𝓝 0)) : μ s = 0 := by
  have hle (t : Set ℝ) (ht : t ⊆ s) (c : ℝ≥0) (hc : 0 < c) :
      μ t ≤ (c : ℝ≥0∞) * volume t := by
    have := (volume : Measure ℝ).isLocallyFiniteMeasure_smul (ENNReal.coe_ne_top (r := c))
    refine measure_le_of_eventually_closedBall_le (ν := (c : ℝ≥0∞) • volume) fun x hx ↦ ?_
    have hcReal : 0 < (c : ℝ) := by exact_mod_cast hc
    filter_upwards [self_mem_nhdsWithin, (h x (ht hx)).eventually (Iio_mem_nhds hcReal)]
      with η hη hηc
    have hη' : 0 < η := hη
    rw [smul_apply, smul_eq_mul, Real.volume_closedBall, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul c.coe_nonneg, mul_comm (c : ℝ), ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal
      ((measureReal_closedBall_le_mul_im_resolventTransform x hη').trans
        (mul_le_mul_of_nonneg_left (le_of_lt hηc) (by positivity)))
  have hzero (n : ℕ) : μ (s ∩ closedBall 0 n) = 0 := by
    let t := s ∩ closedBall (0 : ℝ) n
    have ht : volume t ≠ ∞ :=
      ne_top_of_le_ne_top (isCompact_closedBall (0 : ℝ) (n : ℝ)).measure_lt_top.ne
        (measure_mono inter_subset_right)
    apply le_antisymm _ bot_le
    refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ≥0)) (f := fun c : ℝ≥0 ↦ (c : ℝ≥0∞) * volume t) ?_ ?_
    · have hc : Tendsto (fun c : ℝ≥0 ↦ (c : ℝ≥0∞)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (ENNReal.continuous_coe.tendsto (0 : ℝ≥0)).mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.mul_const hc (Or.inr ht)
    · filter_upwards [self_mem_nhdsWithin] with c hc
      exact hle t inter_subset_left c hc
  rw [← iUnion_inter_closedBall_nat s 0]
  exact measure_iUnion_null hzero

/-- A finite measure does not charge a set of real points near which its transform has a continuous
extension with real values on the set. This covers analytic extensions with real boundary values. -/
@[blueprint "lem:stieltjes-support"
  (title := /-- Support from boundary values -/)
  (statement := /-- Let $\mu$ be a finite measure on $\mathbb R$, let $s\subset\mathbb R$, and let $g\colon\mathbb C\to\mathbb C$ agree with $m_\mu$ on the upper half-plane and be continuous and real at every point of $s$. Then $\mu(s)=0$. -/)
  (proof := /-- The vertical limits of $\operatorname{Im}m_\mu$ on $s$ vanish. Apply \cref{thm:stieltjes-null}. -/)
  (latexEnv := "lemma")]
theorem measure_eq_zero_of_continuousAt_of_im_eq_zero {g : ℂ → ℂ} {s : Set ℝ}
    (h : ∀ z : ℂ, 0 < z.im → resolventTransform μ z = g z)
    (hg : ∀ x ∈ s, ContinuousAt g x) (him : ∀ x ∈ s, (g x).im = 0) : μ s = 0 := by
  refine measure_eq_zero_of_tendsto_im_resolventTransform fun x hx ↦ ?_
  have hc : Tendsto (fun η : ℝ ↦ (x : ℂ) + η * I) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun η : ℝ ↦ (x : ℂ) + η * I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 := (continuous_im.tendsto _).comp ((hg x hx).tendsto.comp hc)
  rw [him x hx] at h1
  refine h1.congr' (eventually_mem_nhdsWithin.mono fun η hη ↦ ?_)
  simp [h (x + η * I) (by simpa using hη)]

end MeasureTheory

namespace MeasureTheory.Measure

/-- A family of finite measures on the line is measurable in the parameter if its Stieltjes
transforms are. -/
@[blueprint "lem:stieltjes-measurable-family"
  (title := /-- Measurable families of measures -/)
  (statement := /-- Let $(\mu_x)_{x\in X}$ be finite measures on $\mathbb R$ such that $x\mapsto m_{\mu_x}(z)$ is measurable whenever $\operatorname{Im}z>0$. Then $x\mapsto\mu_x$ is measurable. -/)
  (proof := /-- On a horizontal line the transform is continuous by \cref{lem:stieltjes-continuous-horizontal} and measurable in $x$, so it is jointly measurable. By \cref{prop:stieltjes-infinity,prop:stieltjes-atom,thm:stieltjes-inversion-interval} the total mass, the mass of a point and the mass of an open interval are limits of measurable functions of $x$. The rational intervals form a $\pi$-system that generates the Borel sets. -/)
  (latexEnv := "lemma")]
theorem measurable_of_measurable_resolventTransform {X : Type*} [MeasurableSpace X]
    {μ : X → Measure ℝ} [∀ x, IsFiniteMeasure (μ x)]
    (h : ∀ z : ℂ, 0 < z.im → Measurable fun x ↦ resolventTransform (μ x) z) : Measurable μ := by
  have him : ∀ c η : ℝ, ((c : ℂ) + η * I).im = η := fun c η ↦ by simp
  have hn : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      .of_forall fun n ↦ by simp only [mem_Ioi]; positivity⟩
  have huniv : Measurable fun x ↦ (μ x).real univ := by
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) x ↦
      ((n : ℝ) + 1) * (resolventTransform (μ x) ((((n : ℝ) + 1 : ℝ) : ℂ) * I)).im) (fun n ↦ ?_)
      (tendsto_pi_nhds.2 fun x ↦ ?_)
    · exact (measurable_im.comp (h _ (by rw [im_ofReal_mul, I_im]; positivity))).const_mul _
    · have hlim := ((continuous_re.tendsto _).comp
        (tendsto_mul_I_mul_resolventTransform (μ := μ x))).neg
      simpa [Function.comp_def] using hlim.comp
        (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hatom (c : ℝ) : Measurable fun x ↦ (μ x).real {c} := by
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) x ↦
      -((((n : ℝ) + 1)⁻¹ : ℝ) * I *
        resolventTransform (μ x) (c + (((n : ℝ) + 1)⁻¹ : ℝ) * I)).re)
      (fun n ↦ ?_) (tendsto_pi_nhds.2 fun x ↦ ?_)
    · have := h (c + (((n : ℝ) + 1)⁻¹ : ℝ) * I) (by rw [him]; positivity)
      fun_prop
    · simpa [Function.comp_def] using ((continuous_re.tendsto _).comp
        ((tendsto_mul_I_mul_resolventTransform_nhdsGT (μ := μ x) c).comp hn)).neg
  refine .measure_of_isPiSystem Real.borel_eq_generateFrom_Ioo_rat
    Real.isPiSystem_Ioo_rat (fun s hs ↦ ?_) (by simpa [measureReal_def] using huniv.ennreal_ofReal)
  simp only [mem_iUnion, mem_singleton_iff] at hs
  obtain ⟨p, q, hpq, rfl⟩ := hs
  have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
  have hmeas : Measurable fun x ↦
      (μ x).real (Ioo p q) + ((μ x).real {(p : ℝ)} + (μ x).real {(q : ℝ)}) / 2 := by
    refine measurable_of_tendsto_metrizable (fun n ↦ ?_) (tendsto_pi_nhds.mpr fun x ↦
      (tendsto_intervalIntegral_im_resolventTransform (μ := μ x) hpq').comp hn)
    have hη : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hj : Measurable (Function.uncurry fun (E : ℝ) (x : X) ↦
        resolventTransform (μ x) (E + (((n : ℝ) + 1)⁻¹ : ℝ) * I)) :=
      measurable_uncurry_of_continuous_of_measurable
        (fun x ↦ continuous_resolventTransform_horizontal hη.ne') fun E ↦ h _ (by rwa [him])
    simp only [Function.comp_def, intervalIntegral.integral_of_le hpq'.le]
    refine Measurable.const_mul (StronglyMeasurable.measurable ?_) _
    exact ((measurable_im.comp hj).comp measurable_swap).stronglyMeasurable.integral_prod_right'
  have hreal : Measurable fun x ↦ (μ x).real (Ioo p q) := by
    convert hmeas.sub (((hatom p).add (hatom q)).div_const 2) using 1
    ext x
    simp
  simpa [measureReal_def] using hreal.ennreal_ofReal

end MeasureTheory.Measure

end

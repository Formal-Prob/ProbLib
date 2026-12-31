/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.ResolventTransform

import Architect
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Measure.Prokhorov
import ProbLib.Analysis.Stieltjes.Inversion
import ProbLib.Analysis.Stieltjes.Uniqueness

/-!
# Which functions are Stieltjes transforms

An analytic function `f` from the upper half-plane to its closure is the Stieltjes transform of a
finite measure on `ℝ` if and only if `f(iη) = O(1 / η)` as `η → ∞`. The mass of the measure is the
limit of `-iη f(iη)`. This is a form of the theorem of Herglotz, Nevanlinna and Pick.

The proof starts from Herglotz's theorem on the unit disc: a function analytic on the disc with
non-negative real part has as real part the Poisson integral of a finite measure on the circle. This
follows from the Poisson formula on smaller discs and compactness. The Cayley transform carries the
result to the half-plane, and the growth condition excludes mass at infinity.

## Main statements

* `Complex.exists_measure_re_eq_integral_poissonKernel`: Herglotz's theorem on the disc.
* `MeasureTheory.exists_isFiniteMeasure_resolventTransform_eq`: the representation theorem.
* `MeasureTheory.exists_isFiniteMeasure_resolventTransform_eq_of_tendsto`: the same with the mass.
* `MeasureTheory.existsUnique_probabilityMeasure_resolventTransform_eq`: probability measures.
* `MeasureTheory.exists_probabilityMeasure_resolventTransform_eq_of_support`: probability measures
  whose support is read off from the boundary values of `f`.

## References

* [P. L. Duren, *Theory of Hᵖ spaces*][duren1970], Theorem 1.1, for the theorem on the disc

## Tags

Stieltjes transform, Herglotz theorem, Nevanlinna function, Pick function
-/

public section

open Asymptotics Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Real

namespace Complex

/-- A non-negative continuous function on the unit circle defines a finite measure on the circle. -/
@[blueprint "lem:circle-density"
  (title := /-- Measures with a density on the circle -/)
  (statement := /-- Let $g\ge0$ be continuous on the unit circle. There is a finite measure $\sigma$ on $\mathbb C$, supported on the unit circle, such that $\int\phi\,d\sigma$ is the circle average of $\phi g$ for every continuous $\phi\colon\mathbb C\to\mathbb R$. -/)
  (proof := /-- Take the image under $\theta\mapsto e^{i\theta}$ of the measure with density $g(e^{i\theta})/2\pi$ on $(0,2\pi]$. -/)
  (latexEnv := "lemma")]
private theorem exists_finiteMeasure_integral_eq_circleAverage {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere 0 1)) (h0 : ∀ ζ ∈ sphere (0 : ℂ) 1, 0 ≤ g ζ) :
    ∃ σ : FiniteMeasure ℂ, (σ : Measure ℂ) (sphere 0 1)ᶜ = 0 ∧ ∀ φ : ℂ → ℝ, Continuous φ →
      ∫ ζ, φ ζ ∂(σ : Measure ℂ) = Real.circleAverage (φ * g) 0 1 := by
  have hmem (θ : ℝ) : circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 := by simp
  have hcirc : Measurable (circleMap 0 1) := measurable_circleMap 0 1
  have hG : Continuous fun θ ↦ (2 * π)⁻¹ * g (circleMap 0 1 θ) :=
    continuous_const.mul (hg.comp_continuous (continuous_circleMap 0 1) hmem)
  have hG0 (θ : ℝ) : 0 ≤ (2 * π)⁻¹ * g (circleMap 0 1 θ) :=
    mul_nonneg (by positivity) (h0 _ (hmem θ))
  let τ : Measure ℝ := (volume.restrict (Ioc 0 (2 * π))).withDensity
    fun θ ↦ ENNReal.ofReal ((2 * π)⁻¹ * g (circleMap 0 1 θ))
  have hτ : IsFiniteMeasure τ := isFiniteMeasure_withDensity_ofReal
    ((hG.integrableOn_Icc (a := 0) (b := 2 * π)).mono_set Ioc_subset_Icc_self).2
  refine ⟨⟨τ.map (circleMap 0 1), inferInstance⟩, ?_, fun φ hφ ↦ ?_⟩
  · change τ.map (circleMap 0 1) (sphere 0 1)ᶜ = 0
    rw [Measure.map_apply hcirc isClosed_sphere.measurableSet.compl]
    convert measure_empty (μ := τ)
    ext θ
    simp
  · change ∫ ζ, φ ζ ∂(τ.map (circleMap 0 1)) = _
    rw [integral_map hcirc.aemeasurable hφ.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hG.measurable.ennreal_ofReal (by simp),
      Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity), ← integral_smul]
    refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    simp only [ENNReal.toReal_ofReal (hG0 θ), Pi.mul_apply, smul_eq_mul]
    ring

/-- On the unit circle the Poisson kernel agrees with a bounded continuous function. -/
@[blueprint "lem:poisson-kernel-extension"
  (title := /-- The Poisson kernel as a test function -/)
  (statement := /-- For $|w|<1$ there is a bounded continuous function on $\mathbb C$ which equals the Poisson kernel $\frac{|\zeta|^2-|w|^2}{|\zeta-w|^2}$ for $|\zeta|=1$. -/)
  (proof := /-- Take $\frac{1-|w|^2}{\max(|\zeta-w|,1-|w|)^2}$ and note that $|\zeta-w|\ge1-|w|$ on the circle. -/)
  (latexEnv := "lemma")]
private theorem exists_boundedContinuousFunction_eq_poissonKernel {w : ℂ} (hw : w ∈ ball 0 1) :
    ∃ φ : ℂ →ᵇ ℝ, ∀ ζ ∈ sphere (0 : ℂ) 1, φ ζ = poissonKernel 0 w ζ := by
  have hw' : ‖w‖ < 1 := by simpa using hw
  have hδ : 0 < 1 - ‖w‖ := sub_pos.2 hw'
  have hpos (ζ : ℂ) : 0 < max ‖ζ - w‖ (1 - ‖w‖) := lt_max_of_lt_right hδ
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ζ ↦ (1 - ‖w‖ ^ 2) / max ‖ζ - w‖ (1 - ‖w‖) ^ 2)
    (continuous_const.div (by fun_prop) fun ζ ↦ (pow_pos (hpos ζ) 2).ne')
    (|1 - ‖w‖ ^ 2| / (1 - ‖w‖) ^ 2) (fun ζ ↦ ?_), fun ζ hζ ↦ ?_⟩
  · rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    gcongr
    exact le_max_right _ _
  · have hζ' : ‖ζ‖ = 1 := by simpa using hζ
    have hle : 1 - ‖w‖ ≤ ‖ζ - w‖ := by simpa [hζ'] using norm_sub_norm_le ζ w
    simp [poissonKernel_def, hζ', max_eq_left hle]

/-- **Herglotz's theorem.** The real part of an analytic function on the unit disc is the Poisson
integral of a finite measure on the unit circle, provided that it is non-negative. -/
@[blueprint "thm:herglotz-disc"
  (title := /-- Herglotz's theorem on the disc -/)
  (statement := /-- Let $F$ be analytic on the unit disc with $\operatorname{Re}F\ge0$. There is a finite measure $\sigma$ on $\mathbb C$, supported on the unit circle, with $\operatorname{Re}F(w)=\int\frac{|\zeta|^2-|w|^2}{|\zeta-w|^2}\,\sigma(d\zeta)$ for $|w|<1$. -/)
  (proof := /-- For $r_n\uparrow1$ let $\sigma_n$ be the measure of \cref{lem:circle-density} with density $\operatorname{Re}F(r_n\zeta)$. Its mass is $\operatorname{Re}F(0)$ and the Poisson formula gives $\int P_w\,d\sigma_n=\operatorname{Re}F(r_nw)$. The measures of bounded mass on the circle form a compact set, so $\sigma_n$ converges along an ultrafilter. Test the convergence with the functions of \cref{lem:poisson-kernel-extension}. -/)
  (latexEnv := "theorem")]
theorem exists_measure_re_eq_integral_poissonKernel {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (h0 : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (F w).re) :
    ∃ σ : Measure ℂ, IsFiniteMeasure σ ∧ σ (sphere 0 1)ᶜ = 0 ∧
      ∀ w ∈ ball (0 : ℂ) 1, (F w).re = ∫ ζ, poissonKernel 0 w ζ ∂σ := by
  obtain ⟨r, -, hr, hrlim⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  have hmaps (n : ℕ) {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) : (r n : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
    have hζ' : ‖ζ‖ ≤ 1 := by simpa using hζ
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg (hr n).1.le]
    nlinarith [(hr n).1, (hr n).2, norm_nonneg ζ]
  let g : ℕ → ℂ → ℝ := fun n ζ ↦ (F (r n * ζ)).re
  have hharm (n : ℕ) : HarmonicOnNhd (g n) (closedBall 0 1) := by
    intro ζ hζ
    refine AnalyticAt.harmonicAt_re (f := fun ζ ↦ F (r n * ζ)) ?_
    exact AnalyticAt.comp (g := F) (f := fun ζ ↦ (r n : ℂ) * ζ)
      (hF.analyticAt (isOpen_ball.mem_nhds (hmaps n hζ))) (analyticAt_const.mul analyticAt_id)
  have hgc (n : ℕ) : ContinuousOn (g n) (sphere 0 1) := fun ζ hζ ↦
    (hharm n ζ (sphere_subset_closedBall hζ)).1.continuousAt.continuousWithinAt
  choose σ hσ hσφ using fun n ↦ exists_finiteMeasure_integral_eq_circleAverage (hgc n)
    fun ζ hζ ↦ h0 _ (hmaps n (sphere_subset_closedBall hζ))
  -- The masses are bounded, so the measures converge along an ultrafilter.
  have hmass (n : ℕ) : (σ n).mass ≤ (F 0).re.toNNReal := by
    have h1 := hσφ n (fun _ ↦ 1) continuous_const
    have h2 := (hharm n).circleAverage_poissonKernel_smul (w := 0) (by simp)
    have h3 : Real.circleAverage ((fun _ ↦ (1 : ℝ)) * g n) 0 1 =
        Real.circleAverage (poissonKernel 0 0 • g n) 0 1 := by
      refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
      have hζ' : ‖ζ‖ = 1 := by simpa using hζ
      simp [poissonKernel_def, hζ']
    rw [h3, h2] at h1
    refine NNReal.coe_le_coe.1 (le_of_eq_of_le ?_ (Real.le_coe_toNNReal _))
    simpa [g, measureReal_def, ← FiniteMeasure.ennreal_mass] using h1
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨σ', ⟨-, hσ'⟩, hlim⟩ := (isCompact_setOfPred_finiteMeasure_le_of_isCompact
    (F 0).re.toNNReal (isCompact_sphere (0 : ℂ) 1)).ultrafilter_le_nhds (U.map σ)
    (tendsto_principal.2 (.of_forall fun n ↦
      ⟨hmass n, (FiniteMeasure.null_iff_toMeasure_null _ _).2 (hσ n)⟩))
  rw [FiniteMeasure.null_iff_toMeasure_null] at hσ'
  refine ⟨σ', inferInstance, hσ', fun w hw ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := exists_boundedContinuousFunction_eq_poissonKernel hw
  have hφσ (n : ℕ) : ∫ ζ, φ ζ ∂(σ n : Measure ℂ) = (F (r n * w)).re := by
    rw [hσφ n φ φ.continuous]
    change _ = g n w
    rw [← (hharm n).circleAverage_poissonKernel_smul hw]
    refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
    simp [hφ ζ (by simpa using hζ)]
  have hFlim : Tendsto (fun n ↦ (F (r n * w)).re) U (𝓝 (F w).re) := by
    have hc : ContinuousAt F w := (hF.differentiableAt (isOpen_ball.mem_nhds hw)).continuousAt
    have hrw : Tendsto (fun n ↦ (r n : ℂ) * w) atTop (𝓝 w) := by
      simpa using ((continuous_ofReal.tendsto _).comp hrlim).mul_const w
    exact ((continuous_re.tendsto _).comp (hc.tendsto.comp hrw)).mono_left (Ultrafilter.of_le _)
  have hσlim := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1
    (show Tendsto σ U (𝓝 σ') from hlim) φ
  simp only [hφσ] at hσlim
  rw [tendsto_nhds_unique hFlim hσlim]
  exact integral_congr_ae ((measure_eq_zero_iff_ae_notMem.1 hσ').mono fun ζ hζ ↦
    hφ ζ (not_not.1 hζ))

/-- Imaginary part of the Cayley transform `ζ ↦ i (1 + ζ) / (1 - ζ)`. For `ζ = 1` both sides are
zero. -/
@[blueprint "lem:cayley-im"
  (title := /-- Imaginary part of the Cayley transform -/)
  (statement := /-- For $\zeta\in\mathbb C$, $\operatorname{Im}\bigl(i\tfrac{1+\zeta}{1-\zeta}\bigr)=\frac{1-|\zeta|^2}{|1-\zeta|^2}$. -/)
  (proof := /-- Compute in coordinates. -/)
  (latexEnv := "lemma")]
private theorem im_cayley (ζ : ℂ) :
    (I * (1 + ζ) / (1 - ζ)).im = (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 := by
  simp only [div_im, Complex.sq_norm, normSq_apply, mul_re, mul_im, I_re, I_im, add_re, add_im,
    sub_re, sub_im, one_re, one_im]
  ring

/-- The Poisson kernel of the disc in the coordinates of the half-plane. -/
@[blueprint "lem:poisson-kernel-cayley"
  (title := /-- Poisson kernels of the disc and of the half-plane -/)
  (statement := /-- Let $\operatorname{Im}z>0$, $w=\frac{z-i}{z+i}$ and $|\zeta|=1$. The Poisson kernel of the disc at $(w,\zeta)$ is $\operatorname{Im}z$ if $\zeta=1$. Otherwise it is $(1+t^2)\frac{\operatorname{Im}z}{(t-\operatorname{Re}z)^2+(\operatorname{Im}z)^2}$ with $t=\operatorname{Re}\bigl(i\tfrac{1+\zeta}{1-\zeta}\bigr)$. -/)
  (proof := /-- One has $1-|w|^2=4\operatorname{Im}z/|z+i|^2$. If $\zeta\ne1$ then $i\frac{1+\zeta}{1-\zeta}=t$ is real by \cref{lem:cayley-im}, so $\zeta=\frac{t-i}{t+i}$ and $\zeta-w=\frac{2i(t-z)}{(t+i)(z+i)}$. -/)
  (latexEnv := "lemma")]
private theorem poissonKernel_cayley {z ζ : ℂ} (hz : 0 < z.im) (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    poissonKernel 0 ((z - I) / (z + I)) ζ = if ζ = 1 then z.im else
      (1 + (I * (1 + ζ) / (1 - ζ)).re ^ 2) *
        (z.im / (((I * (1 + ζ) / (1 - ζ)).re - z.re) ^ 2 + z.im ^ 2)) := by
  have hζ' : ‖ζ‖ = 1 := by simpa using hζ
  have hzI : z + I ≠ 0 := fun h ↦ by
    have := congrArg im h
    simp at this
    linarith
  have hN : 0 < ‖z + I‖ := norm_pos_iff.2 hzI
  have h1 : 1 - ‖(z - I) / (z + I)‖ ^ 2 = 4 * z.im / ‖z + I‖ ^ 2 := by
    rw [norm_div, div_pow, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im]
    ring
  simp only [poissonKernel_def, sub_zero, hζ', one_pow, h1]
  split_ifs with h
  · have h2 : ζ - (z - I) / (z + I) = 2 * I / (z + I) := by
      rw [h]
      field_simp
      ring
    rw [h2, norm_div, div_pow, norm_mul, norm_I]
    norm_num
    field_simp
  · have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    set t := (I * (1 + ζ) / (1 - ζ)).re with ht
    have hC : I * (1 + ζ) / (1 - ζ) = t :=
      Complex.ext (by simp [ht]) (by rw [im_cayley, hζ']; simp)
    have htI : (t : ℂ) + I ≠ 0 := fun h ↦ by simpa using congrArg im h
    have hζt : ζ * (t + I) = t - I := by
      rw [div_eq_iff h1ζ] at hC
      linear_combination hC
    have h2 : ζ - (z - I) / (z + I) = 2 * I * (t - z) / ((t + I) * (z + I)) := by
      rw [eq_div_iff (mul_ne_zero htI hzI), sub_mul]
      have h3 : (z - I) / (z + I) * ((t + I) * (z + I)) = (z - I) * (t + I) := by
        field_simp
      rw [h3]
      linear_combination (z + I) * hζt
    have h4 : ‖(t : ℂ) - z‖ ^ 2 = (t - z.re) ^ 2 + z.im ^ 2 := by
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
      ring
    have h5 : ‖(t : ℂ) + I‖ ^ 2 = 1 + t ^ 2 := by
      simp only [Complex.sq_norm, normSq_apply, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im]
      ring
    have h6 : 0 < (t - z.re) ^ 2 + z.im ^ 2 := by positivity
    rw [h2, norm_div, div_pow, norm_mul, norm_mul, norm_mul, norm_I, mul_pow, mul_pow, mul_pow,
      h4, h5]
    norm_num
    field_simp

/-- **Herglotz's theorem on the half-plane.** The imaginary part of a function that maps the upper
half-plane to its closure is a Poisson integral over the unit circle. -/
@[blueprint "lem:herglotz-half-plane"
  (title := /-- Herglotz's theorem on the half-plane -/)
  (statement := /-- Let $f$ be analytic on the upper half-plane with $\operatorname{Im}f\ge0$. There is a finite measure $\sigma$ on the unit circle such that $\operatorname{Im}f(z)$ is the integral over $\sigma(d\zeta)$ of the Poisson kernel of the disc at $(\frac{z-i}{z+i},\zeta)$, for $\operatorname{Im}z>0$. -/)
  (proof := /-- Apply \cref{thm:herglotz-disc} to $F(\zeta)=-if\bigl(i\frac{1+\zeta}{1-\zeta}\bigr)$, which is analytic on the disc by \cref{lem:cayley-im}. -/)
  (latexEnv := "lemma")]
private theorem exists_measure_im_eq_integral_poissonKernel {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | 0 < z.im}) (h0 : ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im) :
    ∃ σ : Measure ℂ, IsFiniteMeasure σ ∧ σ (sphere 0 1)ᶜ = 0 ∧
      ∀ z : ℂ, 0 < z.im → (f z).im = ∫ ζ, poissonKernel 0 ((z - I) / (z + I)) ζ ∂σ := by
  have hne {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : 1 - ζ ≠ 0 := by
    intro h
    rw [← sub_eq_zero.1 h] at hζ
    simp at hζ
  have hmaps {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : 0 < (I * (1 + ζ) / (1 - ζ)).im := by
    have hζ' : ‖ζ‖ < 1 := by simpa using hζ
    have := norm_pos_iff.2 (hne hζ)
    have : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    rw [im_cayley]
    positivity
  obtain ⟨σ, hσ, hσs, h⟩ := exists_measure_re_eq_integral_poissonKernel
    (F := fun ζ ↦ -I * f (I * (1 + ζ) / (1 - ζ)))
    ((hf.comp (.div (by fun_prop) (by fun_prop) fun ζ hζ ↦ hne hζ) fun ζ hζ ↦ hmaps hζ).const_mul _)
    (fun ζ hζ ↦ by simpa using h0 _ (hmaps hζ))
  refine ⟨σ, hσ, hσs, fun z hz ↦ ?_⟩
  have hzI : z + I ≠ 0 := fun h ↦ by
    have := congrArg im h
    simp at this
    linarith
  have hw : (z - I) / (z + I) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 hzI),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, I_re, I_im]
    nlinarith
  have hz' : I * (1 + (z - I) / (z + I)) / (1 - (z - I) / (z + I)) = z := by
    have h1 : 1 + (z - I) / (z + I) = 2 * z / (z + I) := by
      field_simp
      ring
    have h2 : 1 - (z - I) / (z + I) = 2 * I / (z + I) := by
      field_simp
      ring
    rw [h1, h2]
    field_simp
  rw [← h _ hw, hz']
  simp

end Complex

namespace MeasureTheory

/-- The point `t = i (1 + ζ) / (1 - ζ)` of the real line that corresponds to `ζ` on the circle. -/
@[blueprint "def:cayley-real"
  (title := /-- Real coordinate on the circle -/)
  (statement := /-- For $\zeta\in\mathbb C$ let $T(\zeta)=\operatorname{Re}\bigl(i\tfrac{1+\zeta}{1-\zeta}\bigr)$, with $T(1)=0$. -/)]
private noncomputable def cayleyRe (ζ : ℂ) : ℝ := (I * (1 + ζ) / (1 - ζ)).re

/-- The real coordinate is measurable. -/
@[blueprint "lem:cayley-real-measurable"
  (title := /-- Measurability of the coordinate -/)
  (statement := /-- The function $T$ of \cref{def:cayley-real} is measurable. -/)
  (proof := /-- It is built from measurable operations. -/)
  (latexEnv := "lemma")]
private theorem measurable_cayleyRe : Measurable cayleyRe := by
  unfold cayleyRe
  exact measurable_re.comp (by fun_prop)

/-- The Poisson kernel of the disc at the point that corresponds to `i n`, multiplied by `n`. -/
@[blueprint "def:herglotz-kernel"
  (title := /-- Rescaled kernel on the circle -/)
  (statement := /-- Let $k_n(\zeta)=n^2$ for $\zeta=1$ and $k_n(\zeta)=(1+T(\zeta)^2)\frac{n^2}{T(\zeta)^2+n^2}$ otherwise, with $T$ as in \cref{def:cayley-real}. -/)]
private noncomputable def herglotzKernel (n : ℕ) (ζ : ℂ) : ℝ := by
  classical
  exact if ζ = 1 then (n : ℝ) ^ 2 else
    (1 + cayleyRe ζ ^ 2) * ((n : ℝ) ^ 2 / (cayleyRe ζ ^ 2 + (n : ℝ) ^ 2))

/-- The rescaled kernel is measurable and has values in `[0, n ^ 2 + 1]`. -/
@[blueprint "lem:herglotz-kernel-bound"
  (title := /-- Bounds for the rescaled kernel -/)
  (statement := /-- The function $k_n$ of \cref{def:herglotz-kernel} is measurable and $0\le k_n\le n^2+1$. -/)
  (proof := /-- The function $T$ of \cref{def:cayley-real} is measurable by \cref{lem:cayley-real-measurable}. For $n\ge1$, $(1+T^2)n^2\le(n^2+1)(T^2+n^2)$, and $k_0\le1$. -/)
  (latexEnv := "lemma")]
private theorem herglotzKernel_bounds (n : ℕ) : Measurable (herglotzKernel n) ∧
    (∀ ζ, 0 ≤ herglotzKernel n ζ) ∧ ∀ ζ, herglotzKernel n ζ ≤ (n : ℝ) ^ 2 + 1 := by
  refine ⟨?_, fun ζ ↦ ?_, fun ζ ↦ ?_⟩
  · have := measurable_cayleyRe
    exact Measurable.ite (measurableSet_singleton 1) measurable_const (by fun_prop)
  · dsimp only [herglotzKernel]
    split_ifs <;> positivity
  · dsimp only [herglotzKernel]
    rcases n.eq_zero_or_pos with rfl | hn
    · split_ifs <;> simp
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    split_ifs
    · linarith
    · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (cayleyRe ζ), mul_nonneg (sq_nonneg (cayleyRe ζ)) (sq_nonneg (n : ℝ)),
        sq_nonneg ((n : ℝ) ^ 2)]

/-- The growth condition bounds the integrals of the rescaled kernels. -/
@[blueprint "lem:herglotz-kernel-integral"
  (title := /-- Integrals of the rescaled kernels -/)
  (statement := /-- Let $\sigma$ be a finite measure on the unit circle and $u(z)$ the integral over $\sigma(d\zeta)$ of the Poisson kernel of the disc at $(\frac{z-i}{z+i},\zeta)$. If $\eta\,u(i\eta)\le C$ for all large $\eta$, then $\int k_n\,d\sigma\le C$ for all large $n$, with $k_n$ as in \cref{def:herglotz-kernel}. -/)
  (proof := /-- By \cref{lem:poisson-kernel-cayley}, $k_n$ is $n$ times the Poisson kernel at $z=in$. It is integrable by \cref{lem:herglotz-kernel-bound}. -/)
  (latexEnv := "lemma")]
private theorem eventually_lintegral_herglotzKernel_le {σ : Measure ℂ} [IsFiniteMeasure σ]
    (hσ : σ (sphere 0 1)ᶜ = 0) {u : ℂ → ℝ} (hu : ∀ z : ℂ, 0 < z.im →
      u z = ∫ ζ, poissonKernel 0 ((z - I) / (z + I)) ζ ∂σ)
    {C : ℝ} (hC : ∀ᶠ η : ℝ in atTop, η * u (η * I) ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∫⁻ ζ, ENNReal.ofReal (herglotzKernel n ζ) ∂σ ≤ ENNReal.ofReal C := by
  have hsphere : ∀ᵐ ζ ∂σ, ζ ∈ sphere (0 : ℂ) 1 :=
    (measure_eq_zero_iff_ae_notMem.1 hσ).mono fun ζ hζ ↦ not_not.1 hζ
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hC, eventually_gt_atTop 0] with n hn hn0
  have him : 0 < (((n : ℝ) : ℂ) * I).im := by simpa using hn0
  have hk : ∀ᵐ ζ ∂σ, n * poissonKernel 0 ((((n : ℝ) : ℂ) * I - I) / (((n : ℝ) : ℂ) * I + I)) ζ =
      herglotzKernel n ζ := by
    filter_upwards [hsphere] with ζ hζ
    rw [poissonKernel_cayley him hζ]
    simp only [herglotzKernel, cayleyRe]
    split_ifs
    · simp [sq]
    · simp
      ring
  obtain ⟨hkm, hk0, hkb⟩ := herglotzKernel_bounds n
  have hint : Integrable (herglotzKernel n) σ := .of_bound hkm.aestronglyMeasurable _
    (.of_forall fun ζ ↦ (Real.norm_of_nonneg (hk0 ζ)).trans_le (hkb ζ))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hk0), ← integral_congr_ae hk,
    integral_const_mul, ← hu _ him]
  exact ENNReal.ofReal_le_ofReal hn

/-- The growth condition excludes mass at the point of the circle that corresponds to infinity, and
gives a finite second moment in the real coordinate. -/
@[blueprint "lem:herglotz-moment"
  (title := /-- No mass at infinity -/)
  (statement := /-- Let $\sigma$ be a finite measure on the unit circle and $u(z)$ the integral over $\sigma(d\zeta)$ of the Poisson kernel of the disc at $(\frac{z-i}{z+i},\zeta)$. If $\eta\,u(i\eta)\le C$ for all large $\eta$, then $\sigma(\{1\})=0$ and $\int(1+T^2)\,d\sigma<\infty$ with $T$ as in \cref{def:cayley-real}. -/)
  (proof := /-- The kernels $k_n$ of \cref{def:herglotz-kernel} converge to $\infty$ at $\zeta=1$ and to $1+T^2$ elsewhere, and their integrals are bounded by \cref{lem:herglotz-kernel-integral}. Apply Fatou's lemma. The functions are measurable by \cref{lem:cayley-real-measurable,lem:herglotz-kernel-bound}. -/)
  (latexEnv := "lemma")]
private theorem lintegral_lt_top_of_mul_le {σ : Measure ℂ} [IsFiniteMeasure σ]
    (hσ : σ (sphere 0 1)ᶜ = 0) {u : ℂ → ℝ} (hu : ∀ z : ℂ, 0 < z.im →
      u z = ∫ ζ, poissonKernel 0 ((z - I) / (z + I)) ζ ∂σ)
    {C : ℝ} (hC : ∀ᶠ η : ℝ in atTop, η * u (η * I) ≤ C) :
    σ {1} = 0 ∧ ∫⁻ ζ, ENNReal.ofReal (1 + cayleyRe ζ ^ 2) ∂σ < ∞ := by
  have hkint := eventually_lintegral_herglotzKernel_le hσ hu hC
  let Φ : ℂ → ℝ≥0∞ := fun ζ ↦ if ζ = 1 then ∞ else ENNReal.ofReal (1 + cayleyRe ζ ^ 2)
  have hlim (ζ : ℂ) : Tendsto (fun n ↦ ENNReal.ofReal (herglotzKernel n ζ)) atTop (𝓝 (Φ ζ)) := by
    have hsq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
    by_cases h : ζ = 1
    · simpa only [herglotzKernel, Φ, ite_eq_left h] using! ENNReal.tendsto_ofReal_atTop.comp hsq
    · simp only [herglotzKernel, Φ, ite_eq_right h]
      refine ENNReal.tendsto_ofReal ?_
      have h1 : Tendsto (fun n : ℕ ↦ 1 - cayleyRe ζ ^ 2 / (cayleyRe ζ ^ 2 + (n : ℝ) ^ 2)) atTop
          (𝓝 (1 - 0)) :=
        (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ hsq)).const_sub 1
      have h2 := h1.const_mul (1 + cayleyRe ζ ^ 2)
      rw [sub_zero, mul_one] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      congr 1
      field_simp
      ring
  have hΦ : ∫⁻ ζ, Φ ζ ∂σ < ∞ := by
    calc ∫⁻ ζ, Φ ζ ∂σ = ∫⁻ ζ, liminf (fun n ↦ ENNReal.ofReal (herglotzKernel n ζ)) atTop ∂σ :=
          lintegral_congr fun ζ ↦ (hlim ζ).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ ζ, ENNReal.ofReal (herglotzKernel n ζ) ∂σ) atTop :=
          lintegral_liminf_le fun n ↦ (herglotzKernel_bounds n).1.ennreal_ofReal
      _ ≤ ENNReal.ofReal C := liminf_le_of_frequently_le' hkint.frequently
      _ < ∞ := ENNReal.ofReal_lt_top
  refine ⟨?_, (lintegral_mono fun ζ ↦ ?_).trans_lt hΦ⟩
  · have hΦm : Measurable Φ := Measurable.ite (measurableSet_singleton 1) measurable_const
      (by have := measurable_cayleyRe; fun_prop)
    refine measure_mono_null (fun ζ hζ ↦ ?_) (ae_iff.1 (ae_lt_top hΦm hΦ.ne))
    simp [Φ, mem_singleton_iff.1 hζ]
  · dsimp only [Φ]
    split_ifs <;> simp

/-- A function with non-negative imaginary part and the right decay has the imaginary part of a
Stieltjes transform. -/
@[blueprint "lem:representation-im"
  (title := /-- Representation of the imaginary part -/)
  (statement := /-- Let $f$ be analytic on the upper half-plane with $\operatorname{Im}f\ge0$ and $\eta\operatorname{Im}f(i\eta)\le C$ for all large $\eta$. There is a finite measure $\mu$ on $\mathbb R$ with $\operatorname{Im}m_\mu=\operatorname{Im}f$ on the upper half-plane. -/)
  (proof := /-- Take $\sigma$ from \cref{lem:herglotz-half-plane} and let $\mu$ be the image of $(1+T^2)\sigma$ under the map $T$ of \cref{def:cayley-real}. It is finite and $\sigma(\{1\})=0$ by \cref{lem:herglotz-moment}. Change variables with \cref{lem:poisson-kernel-cayley,lem:cayley-real-measurable} and compare with \cref{lem:stieltjes-im}. -/)
  (latexEnv := "lemma")]
private theorem exists_isFiniteMeasure_im_resolventTransform_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | 0 < z.im}) (h0 : ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im)
    {C : ℝ} (hC : ∀ᶠ η : ℝ in atTop, η * (f (η * I)).im ≤ C) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ z : ℂ, 0 < z.im → (resolventTransform μ z).im = (f z).im := by
  obtain ⟨σ, hσ, hσs, h⟩ := exists_measure_im_eq_integral_poissonKernel hf h0
  obtain ⟨h1, hfin⟩ := lintegral_lt_top_of_mul_le (u := fun z ↦ (f z).im) hσs h hC
  have hT := measurable_cayleyRe
  have hdm : Measurable fun ζ ↦ ENNReal.ofReal (1 + cayleyRe ζ ^ 2) := by fun_prop
  let τ : Measure ℂ := σ.withDensity fun ζ ↦ ENNReal.ofReal (1 + cayleyRe ζ ^ 2)
  have hτ : IsFiniteMeasure τ := isFiniteMeasure_withDensity hfin.ne
  refine ⟨τ.map cayleyRe, inferInstance, fun z hz ↦ ?_⟩
  have hker : Measurable fun x : ℝ ↦ z.im / ((x - z.re) ^ 2 + z.im ^ 2) := by fun_prop
  rw [im_resolventTransform, integral_map hT.aemeasurable hker.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hdm (by simp), h z hz]
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hσs, measure_eq_zero_iff_ae_notMem.1 h1]
    with ζ hζ hζ1
  rw [poissonKernel_cayley hz (not_not.1 hζ), ite_eq_right (by simpa using hζ1),
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rfl

/-- **Representation theorem.** An analytic function on the upper half-plane with non-negative
imaginary part and `f(iη) = O(1 / η)` as `η → ∞` is the Stieltjes transform of a finite measure. The
measure is unique by `MeasureTheory.Measure.ext_of_resolventTransform_eq`. The decay is also
necessary, by `MeasureTheory.norm_resolventTransform_le`. -/
@[blueprint "thm:stieltjes-representation"
  (title := /-- Representation theorem -/)
  (statement := /-- Let $f$ be analytic on the upper half-plane with $\operatorname{Im}f\ge0$, and let $f(i\eta)=O(1/\eta)$ as $\eta\to\infty$. There is a finite measure $\mu$ on $\mathbb R$ with $f=m_\mu$ on the upper half-plane. -/)
  (proof := /-- Take $\mu$ from \cref{lem:representation-im}. The function $m_\mu-f$ is analytic by \cref{lem:stieltjes-analytic} and has vanishing imaginary part, so it is constant. By \cref{lem:stieltjes-bound} it tends to zero along the imaginary axis. -/)
  (latexEnv := "theorem")]
theorem exists_isFiniteMeasure_resolventTransform_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | 0 < z.im}) (h0 : ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im)
    (hO : (fun η : ℝ ↦ f (η * I)) =O[atTop] fun η ↦ η⁻¹) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ z : ℂ, 0 < z.im → resolventTransform μ z = f z := by
  obtain ⟨C, hC⟩ := hO.bound
  have hC' : ∀ᶠ η : ℝ in atTop, η * (f (η * I)).im ≤ C := by
    filter_upwards [hC, eventually_gt_atTop 0] with η hη hpos
    rw [Real.norm_of_nonneg (inv_nonneg.2 hpos.le), ← div_eq_mul_inv, le_div_iff₀ hpos] at hη
    nlinarith [(le_abs_self _).trans (abs_im_le_norm (f (η * I)))]
  obtain ⟨μ, hμ, him⟩ := exists_isFiniteMeasure_im_resolventTransform_eq hf h0 hC'
  refine ⟨μ, hμ, ?_⟩
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have han : AnalyticOnNhd ℂ (fun z ↦ resolventTransform μ z - f z) {z | 0 < z.im} :=
    (analyticOnNhd_resolventTransform.mono fun z hz ↦ ne_of_gt hz).sub (hf.analyticOnNhd ho)
  obtain ⟨c, hc⟩ := han.eq_const_of_im_eq_const (c₀ := 0)
    (fun z hz ↦ by simp [him z hz]) ho
    ⟨⟨I, by simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
  have hinv : Tendsto (fun η : ℝ ↦ η⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hm : Tendsto (fun η : ℝ ↦ resolventTransform μ (η * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hinv.mul_const (μ.real univ))
    filter_upwards [eventually_gt_atTop 0] with η hη
    simpa [abs_of_pos hη] using
      norm_resolventTransform_le (μ := μ) (z := η * I) (by simpa using hη.ne')
  have hc0 : c = 0 := by
    have h1 := hm.sub (hO.trans_tendsto hinv)
    rw [sub_zero] at h1
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
    filter_upwards [eventually_gt_atTop 0] with η hη
    exact (hc _ (by simpa using hη)).symm
  intro z hz
  rw [← sub_eq_zero, hc z hz, hc0]

/-- **Representation theorem with the mass.** If in addition `iη f(iη) → -c` then the measure has
mass `c`. In particular `c` is real and non-negative. -/
@[blueprint "thm:stieltjes-representation-mass"
  (title := /-- Representation theorem with the mass -/)
  (statement := /-- Let $f$ be analytic on the upper half-plane with $\operatorname{Im}f\ge0$, and let $i\eta f(i\eta)\to-c$ as $\eta\to\infty$, where $c\in\mathbb C$. There is a finite measure $\mu$ on $\mathbb R$ with $\mu(\mathbb R)=c$ and $f=m_\mu$ on the upper half-plane. -/)
  (proof := /-- The limit implies $f(i\eta)=O(1/\eta)$. Apply \cref{thm:stieltjes-representation} and identify the mass with \cref{prop:stieltjes-infinity}. -/)
  (latexEnv := "theorem")]
theorem exists_isFiniteMeasure_resolventTransform_eq_of_tendsto {f : ℂ → ℂ} {c : ℂ}
    (hf : DifferentiableOn ℂ f {z | 0 < z.im}) (h0 : ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im)
    (hlim : Tendsto (fun η : ℝ ↦ (η * I) * f (η * I)) atTop (𝓝 (-c))) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (μ.real univ : ℂ) = c ∧
      ∀ z : ℂ, 0 < z.im → resolventTransform μ z = f z := by
  have hO : (fun η : ℝ ↦ f (η * I)) =O[atTop] fun η ↦ η⁻¹ := by
    have h1 := (isBigO_refl (fun η : ℝ ↦ ((η : ℂ) * I)⁻¹) atTop).mul (hlim.isBigO_one ℂ)
    refine (h1.congr' ?_ .rfl).trans (IsBigO.of_norm_eventuallyLE ?_)
    · filter_upwards [eventually_gt_atTop 0] with η hη
      have hη' : (η : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hη.ne') I_ne_zero
      exact inv_mul_cancel_left₀ hη' _
    · filter_upwards [eventually_gt_atTop 0] with η hη
      simp [abs_of_pos hη]
  obtain ⟨μ, hμ, h⟩ := exists_isFiniteMeasure_resolventTransform_eq hf h0 hO
  refine ⟨μ, hμ, ?_, h⟩
  refine neg_injective (tendsto_nhds_unique (tendsto_mul_I_mul_resolventTransform (μ := μ))
    (hlim.congr' ?_))
  filter_upwards [eventually_gt_atTop 0] with η hη
  rw [h _ (by simpa using hη)]

/-- **Representation theorem for probability measures.** An analytic function `f` on the upper
half-plane with non-negative imaginary part and `iη f(iη) → -1` as `η → ∞` is the Stieltjes
transform of exactly one probability measure. -/
@[blueprint "thm:stieltjes-representation-probability"
  (title := /-- Representation theorem for probability measures -/)
  (statement := /-- Let $f$ be analytic on the upper half-plane with $\operatorname{Im}f\ge0$ and $i\eta f(i\eta)\to-1$ as $\eta\to\infty$. There is exactly one probability measure $\mu$ on $\mathbb R$ with $f=m_\mu$ on the upper half-plane. -/)
  (proof := /-- Existence is \cref{thm:stieltjes-representation-mass} with $c=1$ and uniqueness is \cref{cor:stieltjes-unique}. -/)
  (latexEnv := "theorem")]
theorem existsUnique_probabilityMeasure_resolventTransform_eq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | 0 < z.im}) (h0 : ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im)
    (hlim : Tendsto (fun η : ℝ ↦ (η * I) * f (η * I)) atTop (𝓝 (-1))) :
    ∃! μ : ProbabilityMeasure ℝ,
      ∀ z : ℂ, 0 < z.im → resolventTransform (μ : Measure ℝ) z = f z := by
  obtain ⟨μ, hμ, hmass, h⟩ := exists_isFiniteMeasure_resolventTransform_eq_of_tendsto hf h0 hlim
  have hp : IsProbabilityMeasure μ := by
    have h1 : μ.real univ = 1 := by exact_mod_cast hmass
    refine ⟨?_⟩
    rw [← ofReal_measureReal, h1, ENNReal.ofReal_one]
  refine ⟨⟨μ, hp⟩, h, fun ν hν ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  exact Measure.ext_of_resolventTransform_eq (ν := μ) fun z hz ↦ (hν z hz).trans (h z hz).symm

/-- **Representation theorem with support.** Let `f` be analytic on the upper half-plane with
non-negative imaginary part and `iη f(iη) → -1`. If `Im f` has vertical limit zero at every real
point outside `K`, then the representing probability measure is carried by `K`. The set `K` is
arbitrary; in applications it is a compact interval outside which `f` extends analytically with real
boundary values. -/
@[blueprint "thm:stieltjes-representation-support"
  (title := /-- Representation theorem with support -/)
  (statement := /-- Let $f$ be analytic on the upper half-plane with $\operatorname{Im}f\ge0$ and $i\eta f(i\eta)\to-1$ as $\eta\to\infty$. Let $K\subset\mathbb R$ be such that $\operatorname{Im}f(x+i\eta)\to0$ as $\eta\to0^+$ for every $x\notin K$. There is a probability measure $\mu$ on $\mathbb R$ with $\mu(\mathbb R\setminus K)=0$ and $f=m_\mu$ on the upper half-plane. -/)
  (proof := /-- Take $\mu$ from \cref{thm:stieltjes-representation-probability} and apply \cref{thm:stieltjes-null} to the complement of $K$. -/)
  (latexEnv := "theorem")]
theorem exists_probabilityMeasure_resolventTransform_eq_of_support {f : ℂ → ℂ} {K : Set ℝ}
    (hf : DifferentiableOn ℂ f {z | 0 < z.im}) (h0 : ∀ z : ℂ, 0 < z.im → 0 ≤ (f z).im)
    (hlim : Tendsto (fun η : ℝ ↦ (η * I) * f (η * I)) atTop (𝓝 (-1)))
    (hK : ∀ x ∉ K, Tendsto (fun η : ℝ ↦ (f (x + η * I)).im) (𝓝[>] 0) (𝓝 0)) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) Kᶜ = 0 ∧
      ∀ z : ℂ, 0 < z.im → resolventTransform (μ : Measure ℝ) z = f z := by
  obtain ⟨μ, h, -⟩ := existsUnique_probabilityMeasure_resolventTransform_eq hf h0 hlim
  refine ⟨μ, measure_eq_zero_of_tendsto_im_resolventTransform fun x hx ↦ ?_, h⟩
  refine (hK x hx).congr' (eventually_mem_nhdsWithin.mono fun η hη ↦ ?_)
  simp only [h (x + η * I) (by simpa using hη)]

end MeasureTheory

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import ProbLib.QVE.Silverstein

import Architect
import ProbLib.Analysis.Stieltjes.Basic
import ProbLib.Analysis.Stieltjes.Square
import ProbLib.Analysis.Stieltjes.Uniqueness

/-!
# The generalized Marchenko–Pastur law

Let `S = N⁻¹ Xᴴ X` be the sample covariance matrix of `N` observations in dimension `p`. If `p / N`
tends to `φ` and the spectral distribution of the population covariance matrix tends to `H`, then the
spectral distribution of `S` tends to the generalized Marchenko–Pastur law `μ` of `φ` and `H`. Its
Stieltjes transform at `z` is `∫ (-z (1 + t m(z)))⁻¹ dH(t)`, where `m` is the solution of
Silverstein's equation from `ProbLib.QVE.Silverstein`.

We define `μ` from the measures that the quadratic vector equation generates, so that existence and
positivity are free. For `H = δ₁` the density is computed in `ProbLib.QVE.MarchenkoPasturDensity`.

## Main definitions

* `QVE.marchenkoPasturLaw`: the generalized Marchenko–Pastur law.

## Main statements

* `QVE.resolventTransform_marchenkoPasturLaw`: its Stieltjes transform outside `[0, ∞)`.
* `QVE.companionLaw_add_smul_dirac`: it agrees with the companion law up to atoms at zero.
* `QVE.tendsto_resolventTransform_marchenkoPasturLaw`: continuity in `φ` and `H`.

## References

* [V. A. Marčenko, L. A. Pastur, *Distribution of eigenvalues for some sets of random matrices*]
  [marcenko_pastur1967]
* [J. W. Silverstein, Z. D. Bai, *On the empirical distribution of eigenvalues of a class of large
  dimensional random matrices*][silverstein_bai1995]

## Tags

Marchenko–Pastur law, sample covariance matrix, limiting spectral distribution
-/

@[expose] public section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace QVE

variable {φ : ℝ≥0} {H : Measure ℝ} {M : ℝ} {w z m : ℂ}

/-- The factors in Silverstein's equation do not vanish, and their inverses are bounded. -/
-- leanbrowse: supporting = Silverstein's equation
@[blueprint "lem:silverstein-factor-lower"
  (title := /-- Uniform lower bound for the factors -/)
  (statement := /-- Let $z\in\mathbb C\setminus[0,\infty)$. There is $c>0$ such that $|1+t\,\widetilde m(z)|\ge c$ for all $t\ge0$, all $\varphi\ge0$ and all finite measures $H$, where $\widetilde m$ is the Stieltjes transform of the companion law $\widetilde\mu_{\varphi,H}$ of \cref{def:companion-law}. -/)
  (proof := /-- Write $z=w^2$ with $\operatorname{Im}w>0$ and use \cref{lem:silverstein-factor}. Its hypothesis holds by \cref{lem:companion-half-plane}. -/)
  (latexEnv := "lemma")]
theorem exists_pos_forall_le_norm_one_add (hz : -z ∈ slitPlane) :
    ∃ c : ℝ, 0 < c ∧ ∀ (H : Measure ℝ) [IsFiniteMeasure H] (φ : ℝ≥0) (t : ℝ), 0 ≤ t →
      c ≤ ‖1 + t * resolventTransform (companionLaw φ H) z‖ := by
  obtain ⟨w, hw, rfl, -⟩ := exists_sq_eq_of_neg_mem_slitPlane hz
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hw2 : 0 < ‖w ^ 2‖ := norm_pos_iff.2 (pow_ne_zero 2 hw0)
  refine ⟨w.im ^ 2 / ‖w ^ 2‖, by positivity, fun H _ φ t ht ↦ ?_⟩
  rw [div_le_iff₀' hw2, ← norm_mul]
  exact sq_im_le_norm_sq_mul_one_add hw (im_mul_resolventTransform_companionLaw_pos hw).le ht

private theorem integrable_div_one_add [IsFiniteMeasure H] (hH : H (Icc 0 M)ᶜ = 0) {c : ℝ}
    (hc : 0 < c) (h : ∀ t : ℝ, 0 ≤ t → c ≤ ‖1 + t * m‖) :
    Integrable (fun t : ℝ ↦ (t : ℂ) / (1 + t * m)) H := by
  have hm : Measurable fun t : ℝ ↦ (t : ℂ) / (1 + t * m) := by fun_prop
  refine .of_bound hm.aestronglyMeasurable (M / c) ?_
  filter_upwards [compl_mem_ae_iff.2 hH] with t ht
  rw [compl_compl] at ht
  rw [norm_div, norm_real, Real.norm_of_nonneg ht.1]
  exact div_le_div₀ (ht.1.trans ht.2) ht.2 hc (h t ht.1)

/-- **The generalized Marchenko–Pastur law** of an aspect ratio `φ` and a population spectral
distribution `H`. It is the limiting spectral distribution of the sample covariance matrix
`N⁻¹ Xᴴ X` of `N` observations in dimension `p`, if `p / N` tends to `φ` and the spectral
distribution of the population covariance matrix tends to `H`. The choice `H = δ₁` gives the
classical Marchenko–Pastur law.

The definition averages the measures that the quadratic vector equation generates at the points `t`
over `H` and takes the image under `x ↦ x ^ 2`. The result has the same mass as `H`. It has the
stated meaning only if `H` is a probability measure on a bounded subset of `[0, ∞)`. For `φ = 0` it
is `H`, the case of infinitely many observations per dimension. -/
@[blueprint "def:marchenko-pastur"
  (title := /-- Generalized Marchenko--Pastur law -/)
  (statement := /-- Let $\varphi\ge0$ and let $H$ be a probability measure on $[0,\infty)$ with bounded support. Let $\kappa$ be the kernel of \cref{def:silverstein-kernel}. The generalized Marchenko--Pastur law $\mu_{\varphi,H}$ is the image under $x\mapsto x^2$ of the density of states, \cref{def:density-of-states}, of the quadratic vector equation for $\kappa$ without shift, averaged over the points $t\in\mathbb R$ with weight $H$. -/)]
noncomputable def marchenkoPasturLaw (φ : ℝ≥0) (H : Measure ℝ) : Measure ℝ :=
  (densityOfStates (silversteinKernel φ H) 0 (H.map Sum.inr)).map (· ^ 2)

/-- The generalized Marchenko–Pastur law of a probability measure is a probability measure. -/
@[blueprint "inst:marchenko-pastur-probability"
  (title := /-- The generalized Marchenko--Pastur law is a probability measure -/)
  (statement := /-- If $H$ is a probability measure, then so is the measure $\mu_{\varphi,H}$ of \cref{def:marchenko-pastur}. -/)
  (proof := /-- It is an image of an average of probability measures, \cref{inst:qve-spectral-markov}. -/)
  (latexEnv := "lemma")]
instance isProbabilityMeasure_marchenkoPasturLaw (φ : ℝ≥0) (H : Measure ℝ)
    [IsProbabilityMeasure H] : IsProbabilityMeasure (marchenkoPasturLaw φ H) := by
  have : IsProbabilityMeasure (H.map (Sum.inr : ℝ → Unit ⊕ ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_inr.aemeasurable).2 inferInstance
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- The generalized Marchenko–Pastur law is carried by a bounded interval in `[0, ∞)`. -/
@[blueprint "prop:mp-support"
  (title := /-- Support of the generalized Marchenko--Pastur law -/)
  (statement := /-- If $H$ is a finite measure on $[0,M]$, then $\mu_{\varphi,H}$ is carried by $[0,4M\max(1,\varphi H(\mathbb R))]$. -/)
  (proof := /-- The masses of the kernel are at most $M\max(1,\varphi H(\mathbb R))$. Apply \cref{cor:density-of-states-support} and square. -/)
  (latexEnv := "proposition")]
theorem marchenkoPasturLaw_compl_Icc [IsFiniteMeasure H] (hM : 0 ≤ M) (hH : H (Icc 0 M)ᶜ = 0) :
    marchenkoPasturLaw φ H (Icc 0 (4 * (M * max 1 (φ * H.real univ))))ᶜ = 0 := by
  rw [marchenkoPasturLaw, Measure.map_apply (by fun_prop) measurableSet_Icc.compl]
  refine measure_mono_null (fun x hx ↦ ?_) (densityOfStates_compl_Icc
    (κ := silversteinKernel φ H) (a := 0) (A := 0) measurable_zero (by simp)
    (silversteinKernel_real_univ_le hM hH) (H.map Sum.inr))
  refine fun h ↦ hx ⟨by positivity, ?_⟩
  have h1 := sq_le_sq' (by linarith [h.1]) h.2
  rw [zero_add, mul_pow, Real.sq_sqrt (by positivity)] at h1
  norm_num at h1 ⊢
  exact h1

/-- The Stieltjes transform of the generalized Marchenko–Pastur law. -/
@[blueprint "thm:mp-transform"
  (title := /-- Transform of the generalized Marchenko--Pastur law -/)
  (statement := /-- Let $H$ be a finite measure on $[0,M]$ and $z\in\mathbb C\setminus[0,\infty)$. Then \[\int\frac{\mu_{\varphi,H}(dx)}{x-z}=\int\frac{H(dt)}{-z(1+t\,\widetilde m(z))},\] where $\widetilde m$ is the Stieltjes transform of the companion law of \cref{def:companion-law}. -/)
  (proof := /-- Write $z=w^2$ with $\operatorname{Im}w>0$. The measure $\int\rho_t\,H(dt)$ is symmetric, so $w$ times the left side is its transform at $w$ by \cref{lem:stieltjes-square}. This is the average of the solution of the quadratic vector equation, whose components are given by \cref{lem:silverstein-components}. -/)
  (latexEnv := "theorem")]
theorem resolventTransform_marchenkoPasturLaw [IsFiniteMeasure H] (hH : H (Icc 0 M)ᶜ = 0)
    (hz : -z ∈ slitPlane) :
    resolventTransform (marchenkoPasturLaw φ H) z =
      ∫ t, (-z * (1 + t * resolventTransform (companionLaw φ H) z))⁻¹ ∂H := by
  obtain ⟨w, hw, rfl, -⟩ := exists_sq_eq_of_neg_mem_slitPlane hz
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hsymm : (densityOfStates (silversteinKernel φ H) 0 (H.map Sum.inr)).map (fun x ↦ -x) =
      densityOfStates (silversteinKernel φ H) 0 (H.map Sum.inr) := by
    rw [densityOfStates, Measure.map_comp _ _ measurable_neg]
    congr 1
    ext1 x
    rw [Kernel.map_apply _ measurable_neg, map_neg_spectralMeasure_zero]
  refine mul_left_cancel₀ hw0 ?_
  rw [marchenkoPasturLaw, mul_resolventTransform_map_sq hsymm hw,
    resolventTransform_densityOfStates measurable_zero _ hw,
    integral_map measurable_inr.aemeasurable (measurable_solution _ _ _).aestronglyMeasurable,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [silversteinWeight_ae_eq hH] with t ht
  rw [solution_silversteinKernel_inr hw, ht, mul_inv, mul_inv, inv_neg, pow_two, mul_inv]
  field_simp

/-- The companion law and the generalized Marchenko–Pastur law differ only by atoms at zero. -/
@[blueprint "thm:mp-companion"
  (title := /-- The two laws agree up to atoms at zero -/)
  (statement := /-- If $H$ is a probability measure on $[0,M]$, then $\widetilde\mu_{\varphi,H}+\varphi\,\delta_0=\varphi\,\mu_{\varphi,H}+\delta_0$. -/)
  (proof := /-- Compare Stieltjes transforms with \cref{thm:mp-transform} and \cref{thm:silverstein-equation}, and use $\frac1{1+tm}=1-\frac{tm}{1+tm}$. The transforms determine the measures, \cref{cor:stieltjes-unique}. -/)
  (latexEnv := "theorem")]
theorem companionLaw_add_smul_dirac [IsProbabilityMeasure H] (hH : H (Icc 0 M)ᶜ = 0) :
    companionLaw φ H + φ • Measure.dirac 0 = φ • marchenkoPasturLaw φ H + Measure.dirac 0 := by
  refine Measure.ext_of_resolventTransform_eq fun z hz ↦ ?_
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hz' : -z ∈ slitPlane := .inr (by simpa using hz.ne')
  have hd : resolventTransform (Measure.dirac (0 : ℝ)) z = -z⁻¹ := by
    rw [resolventTransform_eq_integral_inv]
    simp [inv_neg]
  have hsm (μ : Measure ℝ) : resolventTransform (φ • μ) z = φ * resolventTransform μ z := by
    rw [ENNReal.smul_def, resolventTransform_smul_measure]
    simp
  set m := resolventTransform (companionLaw φ H) z with hm
  have h1 : m * (-z + φ * ∫ t, (t : ℂ) / (1 + t * m) ∂H) = 1 := companionLaw_equation hH hz'
  have h2 : ∫ t, (-z * (1 + t * m))⁻¹ ∂H = -z⁻¹ + z⁻¹ * (m * ∫ t, (t : ℂ) / (1 + t * m) ∂H) := by
    obtain ⟨c, hc, hcm⟩ := exists_pos_forall_le_norm_one_add hz'
    have h3 : Integrable (fun t : ℝ ↦ z⁻¹ * (m * ((t : ℂ) / (1 + t * m)))) H :=
      ((integrable_div_one_add hH hc (hcm H φ)).const_mul m).const_mul z⁻¹
    rw [← integral_const_mul, ← integral_const_mul]
    have h5 : -z⁻¹ = ∫ _, -z⁻¹ ∂H := by simp
    rw [h5, ← integral_add (integrable_const _) h3]
    refine integral_congr_ae ?_
    filter_upwards [silversteinWeight_ae_eq hH] with t ht
    have h4 : 1 + t * m ≠ 0 := norm_pos_iff.1 (hc.trans_le
      (hcm H φ t (ht ▸ silversteinWeight_nonneg H t)))
    field_simp
    ring
  rw [resolventTransform_add_measure hz.ne', resolventTransform_add_measure hz.ne', hsm, hsm, hd,
    resolventTransform_marchenkoPasturLaw hH hz', ← hm, h2]
  linear_combination (-z⁻¹) * h1 - m * mul_inv_cancel₀ hz0

section Continuity

variable {ι : Type*} {l : Filter ι} {φs : ι → ℝ≥0} {Hs : ι → ProbabilityMeasure ℝ}
  {H : ProbabilityMeasure ℝ}

/-- Weak convergence and integrals of functions that are continuous on `[0, M]`. -/
private theorem tendsto_integral_of_continuousOn (h : Tendsto Hs l (𝓝 H)) (hM : 0 ≤ M)
    (hHs : ∀ i, (Hs i : Measure ℝ) (Icc 0 M)ᶜ = 0) (hH : (H : Measure ℝ) (Icc 0 M)ᶜ = 0)
    {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 M)) :
    Tendsto (fun i ↦ ∫ t, f t ∂(Hs i : Measure ℝ)) l (𝓝 (∫ t, f t ∂(H : Measure ℝ))) := by
  have hg : Continuous fun t ↦ f (projIcc 0 M hM t) :=
    hf.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) fun t ↦
      (projIcc 0 M hM t).property
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let g : BoundedContinuousFunction ℝ ℂ :=
    .ofNormedAddCommGroup _ hg C fun t ↦ hC _ (projIcc 0 M hM t).property
  have hfg (μ : Measure ℝ) (hμ : μ (Icc 0 M)ᶜ = 0) : ∫ t, f t ∂μ = ∫ t, g t ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 hμ] with t ht
    rw [compl_compl] at ht
    exact congrArg f (projIcc_of_mem hM ht ▸ rfl)
  simp_rw [hfg _ (hHs _), hfg _ hH]
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 h g

/-- The transform of the companion law depends continuously on `φ` and `H`. -/
@[blueprint "thm:companion-continuous"
  (title := /-- Continuity of the companion transform -/)
  (statement := /-- Let $\varphi_i\to\varphi$ and let $H_i\to H$ weakly, where all measures are probability measures on $[0,M]$. Then the Stieltjes transform of $\widetilde\mu_{\varphi_i,H_i}$ converges to that of $\widetilde\mu_{\varphi,H}$ at every $z\in\mathbb C\setminus[0,\infty)$. -/)
  (proof := /-- The limit $m$ solves the equation for $(\varphi_i,H_i)$ up to an error that tends to $0$, since $t\mapsto t/(1+tm)$ is continuous on $[0,M]$. Now use \cref{thm:silverstein-stability}. -/)
  (latexEnv := "theorem")]
theorem tendsto_resolventTransform_companionLaw (hφ : Tendsto φs l (𝓝 φ)) (h : Tendsto Hs l (𝓝 H))
    (hM : 0 ≤ M) (hHs : ∀ i, (Hs i : Measure ℝ) (Icc 0 M)ᶜ = 0)
    (hH : (H : Measure ℝ) (Icc 0 M)ᶜ = 0) (hz : -z ∈ slitPlane) :
    Tendsto (fun i ↦ resolventTransform (companionLaw (φs i) (Hs i)) z) l
      (𝓝 (resolventTransform (companionLaw φ H) z)) := by
  obtain ⟨w, hw, rfl, -⟩ := exists_sq_eq_of_neg_mem_slitPlane hz
  set m := resolventTransform (companionLaw φ H) (w ^ 2) with hm
  obtain ⟨K, -, hK⟩ := exists_forall_norm_sub_resolventTransform_companionLaw_le hM (φ + 1) ‖w‖ hw
  obtain ⟨c, hc, hcm⟩ := exists_pos_forall_le_norm_one_add hz
  have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) / (1 + t * m)) (Icc 0 M) :=
    .div (by fun_prop) (by fun_prop) fun t ht ↦ norm_pos_iff.1 (hc.trans_le (hcm H φ t ht.1))
  have h1 : Tendsto (fun i ↦ m⁻¹ - (-w ^ 2 + φs i * ∫ t, (t : ℂ) / (1 + t * m) ∂(Hs i : Measure ℝ)))
      l (𝓝 0) := by
    have h2 := (((continuous_ofReal.comp NNReal.continuous_coe).tendsto φ).comp hφ).mul
      (tendsto_integral_of_continuousOn h hM hHs hH hcont)
    refine ((h2.const_add (-w ^ 2)).const_sub m⁻¹).trans_eq (congrArg 𝓝 ?_)
    rw [sub_eq_zero]
    exact inv_eq_of_mul_eq_one_right (companionLaw_equation hH hz)
  have h3 : ∀ᶠ i in l, ‖m - resolventTransform (companionLaw (φs i) (Hs i)) (w ^ 2)‖ ≤
      K * ‖m⁻¹ - (-w ^ 2 + φs i * ∫ t, (t : ℂ) / (1 + t * m) ∂(Hs i : Measure ℝ))‖ := by
    filter_upwards [hφ.eventually_le_const (lt_add_one φ)] with i hi
    refine hK (φs i) (Hs i) w m (hHs i) (by simpa using mod_cast hi) le_rfl le_rfl
      (im_mul_resolventTransform_companionLaw_pos hw) ?_
    rw [hm, mul_resolventTransform_companionLaw hw]
    exact norm_solution_le hw _
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (h3.mono fun i hi ↦ (norm_sub_rev _ _).trans_le hi) ?_)
  simpa using h1.norm.const_mul K

private theorem norm_inv_sub_inv_le (hz : z ≠ 0) {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : t ∈ Icc 0 M)
    {m' : ℂ} (h : c ≤ ‖1 + t * m‖) (h' : c ≤ ‖1 + t * m'‖) :
    ‖(-z * (1 + t * m))⁻¹ - (-z * (1 + t * m'))⁻¹‖ ≤ ‖z‖⁻¹ * (M * ‖m' - m‖ / c ^ 2) := by
  have h1 : 1 + t * m ≠ 0 := norm_pos_iff.1 (hc.trans_le h)
  have h2 : 1 + t * m' ≠ 0 := norm_pos_iff.1 (hc.trans_le h')
  have h3 : (-z * (1 + t * m))⁻¹ - (-z * (1 + t * m'))⁻¹ =
      -(z⁻¹ * (t * (m' - m) / ((1 + t * m) * (1 + t * m')))) := by
    field_simp
    ring
  rw [h3, norm_neg, norm_mul, norm_inv, norm_div, norm_mul, norm_mul, norm_real,
    Real.norm_of_nonneg ht.1, pow_two]
  have := ht.2
  have := ht.1.trans ht.2
  gcongr

/-- The transform of the generalized Marchenko–Pastur law depends continuously on `φ` and `H`. -/
@[blueprint "thm:mp-continuous"
  (title := /-- Continuity of the generalized Marchenko--Pastur law -/)
  (statement := /-- Under the assumptions of \cref{thm:companion-continuous} the Stieltjes transform of $\mu_{\varphi_i,H_i}$ converges to that of $\mu_{\varphi,H}$ at every $z\in\mathbb C\setminus[0,\infty)$. -/)
  (proof := /-- In \cref{thm:mp-transform} replace $\widetilde m_i(z)$ by its limit with \cref{thm:companion-continuous}. The error is uniform in $t\in[0,M]$ by \cref{lem:silverstein-factor-lower}. The remaining integrand is continuous on $[0,M]$. -/)
  (latexEnv := "theorem")]
theorem tendsto_resolventTransform_marchenkoPasturLaw (hφ : Tendsto φs l (𝓝 φ))
    (h : Tendsto Hs l (𝓝 H)) (hM : 0 ≤ M) (hHs : ∀ i, (Hs i : Measure ℝ) (Icc 0 M)ᶜ = 0)
    (hH : (H : Measure ℝ) (Icc 0 M)ᶜ = 0) (hz : -z ∈ slitPlane) :
    Tendsto (fun i ↦ resolventTransform (marchenkoPasturLaw (φs i) (Hs i)) z) l
      (𝓝 (resolventTransform (marchenkoPasturLaw φ H) z)) := by
  have hm := tendsto_resolventTransform_companionLaw hφ h hM hHs hH hz
  set m := resolventTransform (companionLaw φ H) z
  set ms := fun i ↦ resolventTransform (companionLaw (φs i) (Hs i)) z
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  obtain ⟨c, hc, hcm⟩ := exists_pos_forall_le_norm_one_add hz
  have hne (φ' : ℝ≥0) (H' : ProbabilityMeasure ℝ) {t : ℝ} (ht : 0 ≤ t) :
      1 + t * resolventTransform (companionLaw φ' H') z ≠ 0 :=
    norm_pos_iff.1 (hc.trans_le (hcm H' φ' t ht))
  have hcont : ContinuousOn (fun t : ℝ ↦ (-z * (1 + t * m))⁻¹) (Icc 0 M) :=
    .inv₀ (by fun_prop) fun t ht ↦ mul_ne_zero (neg_ne_zero.2 hz0) (hne φ H ht.1)
  have h1 := tendsto_integral_of_continuousOn h hM hHs hH hcont
  simp_rw [resolventTransform_marchenkoPasturLaw (hHs _) hz,
    resolventTransform_marchenkoPasturLaw hH hz]
  refine h1.congr_dist (squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_)
    (g := fun i ↦ ‖z‖⁻¹ * (M * ‖ms i - m‖ / c ^ 2)) ?_)
  · have hI (φ' : ℝ≥0) (H' : ProbabilityMeasure ℝ) : Integrable
        (fun t : ℝ ↦ (-z * (1 + t * resolventTransform (companionLaw φ' H') z))⁻¹) (Hs i) := by
      have hmeas : Measurable
        fun t : ℝ ↦ (-z * (1 + t * resolventTransform (companionLaw φ' H') z))⁻¹ := by fun_prop
      refine .of_bound hmeas.aestronglyMeasurable (‖z‖ * c)⁻¹ ?_
      filter_upwards [compl_mem_ae_iff.2 (hHs i)] with t ht
      rw [compl_compl] at ht
      rw [norm_inv, norm_mul, norm_neg]
      have := hcm H' φ' t ht.1
      gcongr
    rw [dist_eq_norm, ← integral_sub (hI φ H) (hI (φs i) (Hs i))]
    refine (norm_integral_le_of_norm_le_const (C := ‖z‖⁻¹ * (M * ‖ms i - m‖ / c ^ 2)) ?_).trans_eq
      (by simp)
    filter_upwards [compl_mem_ae_iff.2 (hHs i)] with t ht
    rw [compl_compl] at ht
    exact norm_inv_sub_inv_le hz0 hc ht (hcm H φ t ht.1) (hcm (Hs i) (φs i) t ht.1)
  · have := (((tendsto_iff_norm_sub_tendsto_zero.1 hm).const_mul M).div_const (c ^ 2)).const_mul
      ‖z‖⁻¹
    simpa using this

end Continuity

end QVE

end

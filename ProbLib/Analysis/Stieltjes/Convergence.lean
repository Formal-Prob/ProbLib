/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Architect
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UrysohnsLemma
import ProbLib.Analysis.Stieltjes.Inversion
import ProbLib.Analysis.Stieltjes.Representation

/-!
# Weak convergence and Stieltjes transforms

Probability measures on `ℝ` converge weakly if and only if their Stieltjes transforms converge
pointwise on the upper half-plane to the transform of a probability measure. We prove a two-sided
version, in which the target may vary as well: if `ν i` is tight and the difference of the
transforms of `μ i` and `ν i` tends to zero, then so does the difference of the integrals of every
bounded continuous function. It is enough to know the convergence on a set with an accumulation
point off the real axis. All statements hold along an arbitrary filter.

The proof has two steps. The transforms are locally uniformly bounded and equicontinuous, so by the
identity theorem convergence spreads from such a set to the upper half-plane (Vitali's argument).
Then a test function of compact support is replaced by its Poisson average at a small height `η`,
which is uniformly close to it and whose integral only depends on the transform at height `η`.

## Main statements

* `MeasureTheory.tendsto_resolventTransform_sub_of_accPt`: convergence spreads from a set with an
  accumulation point.
* `MeasureTheory.tendsto_integral_sub_of_tendsto_resolventTransform_sub`: the version with varying
  targets.
* `MeasureTheory.exists_finset_forall_norm_integral_sub_lt`: a uniform version that uses finitely
  many spectral parameters, suited to convergence in probability.
* `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform`: the equivalence.
* `MeasureTheory.ProbabilityMeasure.exists_tendsto_of_tendsto_resolventTransform`: a limit exists
  when the limit of the transforms has the decay `-1 / z`.

## References

* [G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*]
  [anderson_guionnet_zeitouni2010], Theorem 2.4.4

## Sources

Adapted from TauCeti, commit 5d07c80, files `WeakConvergence.lean` in
`TauCeti/MeasureTheory/Measure/ResolventTransform/` and
`TauCeti/Probability/Distributions/Cauchy/ApproximateIdentity.lean`; modified by the ProbLib
contributors. The first concerns the equicontinuity argument, the convergence of the transforms
under weak convergence and the statement of the equivalence, the second the uniform bound for
Poisson averages.

## Tags

Stieltjes transform, weak convergence, tightness
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ComplexConjugate Real

namespace MeasureTheory

variable {ι : Type*} {l : Filter ι} {μ ν : ι → Measure ℝ}

section Spreading

variable [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)] {M : ℝ}

/-- Transforms of measures of bounded mass are equicontinuous off the real axis. -/
@[blueprint "lem:stieltjes-equicontinuous"
  (title := /-- Equicontinuity -/)
  (statement := /-- Let $\mu_i,\nu_i$ be measures on $\mathbb R$ of mass at most $M$. The functions $m_{\mu_i}-m_{\nu_i}$ are equicontinuous at every $z$ with $\operatorname{Im}z\ne0$. -/)
  (proof := /-- Use the Lipschitz bound of \cref{lem:stieltjes-lipschitz}. -/)
  (latexEnv := "lemma")]
private theorem equicontinuousAt_resolventTransform_sub (hμ : ∀ i, (μ i).real univ ≤ M)
    (hν : ∀ i, (ν i).real univ ≤ M) {z : ℂ} (hz : z.im ≠ 0) :
    EquicontinuousAt (fun i w ↦ resolventTransform (μ i) w - resolventTransform (ν i) w) z := by
  refine Metric.equicontinuousAt_of_continuity_modulus
    (fun w ↦ ‖z - w‖ / (|z.im| * |w.im|) * M + ‖z - w‖ / (|z.im| * |w.im|) * M) ?_ _ ?_
  · have h : ContinuousAt (fun w : ℂ ↦ ‖z - w‖ / (|z.im| * |w.im|) * M +
        ‖z - w‖ / (|z.im| * |w.im|) * M) z := by
      have hc : ContinuousAt (fun w : ℂ ↦ ‖z - w‖ / (|z.im| * |w.im|)) z :=
        ContinuousAt.div (by fun_prop) (by fun_prop)
          (mul_ne_zero (abs_ne_zero.2 hz) (abs_ne_zero.2 hz))
      exact (hc.mul_const M).add (hc.mul_const M)
    simpa using h.tendsto
  · filter_upwards [(continuous_im.tendsto z).eventually_ne hz] with w hw i
    rw [dist_eq_norm, sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_resolventTransform_sub_le hz hw).trans (by gcongr; exact hμ i)
    · exact (norm_resolventTransform_sub_le hz hw).trans (by gcongr; exact hν i)

/-- Pointwise convergence of transforms is locally uniform. -/
@[blueprint "lem:stieltjes-locally-uniform"
  (title := /-- Locally uniform convergence -/)
  (statement := /-- Let $\mu_i,\nu_i$ be measures on $\mathbb R$ of mass at most $M$ and let $U$ be an open set that does not meet the real axis. If $m_{\mu_i}-m_{\nu_i}\to g$ pointwise on $U$ along a filter, then the convergence is locally uniform on $U$. -/)
  (proof := /-- On compact sets pointwise convergence of an equicontinuous family is uniform. Apply this to \cref{lem:stieltjes-equicontinuous}. -/)
  (latexEnv := "lemma")]
theorem tendstoLocallyUniformlyOn_resolventTransform_sub (hμ : ∀ i, (μ i).real univ ≤ M)
    (hν : ∀ i, (ν i).real univ ≤ M) {U : Set ℂ} (hUo : IsOpen U) (hU : U ⊆ {z | z.im ≠ 0})
    {g : ℂ → ℂ} (h : ∀ z ∈ U, Tendsto (fun i ↦ resolventTransform (μ i) z -
      resolventTransform (ν i) z) l (𝓝 (g z))) :
    TendstoLocallyUniformlyOn
      (fun i z ↦ resolventTransform (μ i) z - resolventTransform (ν i) z) g l U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hUo]
  intro K hKU hK
  have h1 := (EquicontinuousOn.tendsto_uniformOnFun_iff_pi' (𝔖 := {K})
    (F := fun i z ↦ resolventTransform (μ i) z - resolventTransform (ν i) z)
    (by simpa using hK) (by
      rintro _ rfl z hz
      exact (equicontinuousAt_resolventTransform_sub hμ hν (hU (hKU hz))).equicontinuousWithinAt _)
    l g).2 (by
      rw [tendsto_pi_nhds]
      rintro ⟨z, hz⟩
      exact h z (hKU (by simpa using hz)))
  exact UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 h1 K (mem_singleton K)

/-- **Convergence spreads from a set with an accumulation point.** Let `μ i` and `ν i` be measures
of bounded mass. If the difference of their transforms tends to zero on a set with an accumulation
point off the real axis, then it tends to zero at every point off the real axis. -/
@[blueprint "thm:stieltjes-vitali"
  (title := /-- Spreading of convergence -/)
  (statement := /-- Let $\mu_i,\nu_i$ be measures on $\mathbb R$ of mass at most $M$, and let $D\subset\mathbb C$ have an accumulation point $z_0$ with $\operatorname{Im}z_0\ne0$. If $m_{\mu_i}(z)-m_{\nu_i}(z)\to0$ along a filter for every $z\in D$, then this holds for every $z$ with $\operatorname{Im}z\ne0$. -/)
  (proof := /-- It suffices to consider ultrafilters. By \cref{lem:stieltjes-bound} the differences converge pointwise along an ultrafilter, and by \cref{lem:stieltjes-locally-uniform} locally uniformly, so the limit is analytic by \cref{lem:stieltjes-analytic}. It vanishes on $D$, hence on the half-plane that contains $z_0$. The other half-plane follows by \cref{lem:stieltjes-conj}. -/)
  (latexEnv := "theorem")]
theorem tendsto_resolventTransform_sub_of_accPt (hμ : ∀ i, (μ i).real univ ≤ M)
    (hν : ∀ i, (ν i).real univ ≤ M) {D : Set ℂ} {z₀ : ℂ} (hz₀ : z₀.im ≠ 0)
    (hD : AccPt z₀ (𝓟 D)) (h : ∀ z ∈ D, Tendsto (fun i ↦ resolventTransform (μ i) z -
      resolventTransform (ν i) z) l (𝓝 0)) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun i ↦ resolventTransform (μ i) z - resolventTransform (ν i) z) l (𝓝 0) := by
  have key {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U) (hU : U ⊆ {z | z.im ≠ 0})
      (h₀ : z₀ ∈ U) {w : ℂ} (hw : w ∈ U) :
      Tendsto (fun i ↦ resolventTransform (μ i) w - resolventTransform (ν i) w) l (𝓝 0) := by
    rw [tendsto_iff_ultrafilter]
    intro V hV
    have hlim (w : ℂ) : ∃ a, w ∈ U → Tendsto (fun i ↦ resolventTransform (μ i) w -
        resolventTransform (ν i) w) V (𝓝 a) := by
      by_cases hw : w ∈ U
      · obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) (|w.im|⁻¹ * M + |w.im|⁻¹ * M)
          ).ultrafilter_le_nhds (V.map fun i ↦ resolventTransform (μ i) w -
            resolventTransform (ν i) w) (tendsto_principal.2 (.of_forall fun i ↦ by
              rw [mem_closedBall_zero_iff]
              refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
              · exact (norm_resolventTransform_le (hU hw)).trans (by gcongr; exact hμ i)
              · exact (norm_resolventTransform_le (hU hw)).trans (by gcongr; exact hν i)))
        exact ⟨a, fun _ ↦ ha⟩
      · exact ⟨0, fun h ↦ absurd h hw⟩
    choose g hg using hlim
    have hgan : AnalyticOnNhd ℂ g U := by
      refine DifferentiableOn.analyticOnNhd ?_ hUo
      refine (tendstoLocallyUniformlyOn_resolventTransform_sub hμ hν hUo hU hg).differentiableOn
        (.of_forall fun i ↦ ?_) hUo
      exact ((analyticOnNhd_resolventTransform.sub analyticOnNhd_resolventTransform).mono
        hU).differentiableOn
    have hfreq : ∃ᶠ w in 𝓝[≠] z₀, g w = 0 := by
      refine ((accPt_iff_frequently_nhdsNE.1 hD).and_eventually
        (eventually_nhdsWithin_of_eventually_nhds (hUo.mem_nhds h₀))).mono fun w hw ↦ ?_
      exact tendsto_nhds_unique (hg w hw.2) ((h w hw.1).mono_left hV)
    have hzero := hgan.eqOn_zero_of_preconnected_of_frequently_eq_zero hUc h₀ hfreq hw
    simpa [hzero] using hg w hw
  have hconj (w : ℂ) (hw : Tendsto (fun i ↦ resolventTransform (μ i) (conj w) -
      resolventTransform (ν i) (conj w)) l (𝓝 0)) :
      Tendsto (fun i ↦ resolventTransform (μ i) w - resolventTransform (ν i) w) l (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_conj.tendsto 0).comp hw
  have hpos := key (isOpen_lt continuous_const continuous_im)
    (convex_halfSpace_im_gt 0).isPreconnected fun _ hw ↦ ne_of_gt hw
  have hneg := key (isOpen_lt continuous_im continuous_const)
    (convex_halfSpace_im_lt 0).isPreconnected fun _ hw ↦ ne_of_lt hw
  rcases hz₀.lt_or_gt with h₀ | h₀ <;> rcases hz.lt_or_gt with h₁ | h₁
  · exact hneg h₀ h₁
  · exact hconj z (hneg h₀ (by simpa using h₁))
  · exact hconj z (hpos h₀ (by simpa using h₁))
  · exact hpos h₀ h₁

end Spreading

section TestFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Poisson averages at small height are uniformly close to a uniformly continuous function. -/
@[blueprint "lem:poisson-average-uniform"
  (title := /-- Poisson averages -/)
  (statement := /-- Let $f\colon\mathbb R\to E$ be bounded and uniformly continuous and $\varepsilon>0$. There is $\eta>0$ with $\bigl\|\int\frac{f(t+\eta u)}{1+u^2}\,du-\pi f(t)\bigr\|\le\varepsilon$ for all $t\in\mathbb R$. -/)
  (proof := /-- Choose $\delta$ with $\|f(t+s)-f(t)\|\le\varepsilon/2\pi$ for $|s|<\delta$. Then $\|f(t+s)-f(t)\|\le\varepsilon/2\pi+2\|f\|\min(1,|s|/\delta)$ for all $s$, and $\int\frac{\min(1,\eta|u|/\delta)}{1+u^2}du\to0$ as $\eta\to0$ by dominated convergence. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_norm_poisson_average_sub_le [CompleteSpace E] (f : ℝ →ᵇ E)
    (hf : UniformContinuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ t : ℝ, ‖(∫ u : ℝ, (1 + u ^ 2)⁻¹ • f (t + η * u)) - π • f t‖ ≤ ε := by
  have hπ := Real.pi_pos
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.1 hf (ε / (2 * π)) (by positivity)
  let w : ℝ → ℝ → ℝ := fun η u ↦ (1 + u ^ 2)⁻¹ * (2 * ‖f‖ * min 1 (|η * u| / δ))
  have hwc (η : ℝ) : Continuous (w η) :=
    (Continuous.inv₀ (by fun_prop) fun u ↦ by positivity).mul (by fun_prop)
  have hwb (η u : ℝ) : ‖w η u‖ ≤ (1 + u ^ 2)⁻¹ * (2 * ‖f‖) := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (min_le_left _ _))
      (by positivity)
  have hi : Integrable fun u : ℝ ↦ (1 + u ^ 2)⁻¹ * (2 * ‖f‖) :=
    integrable_inv_one_add_sq.mul_const _
  have hwi (η : ℝ) : Integrable (w η) := hi.mono' (hwc η).aestronglyMeasurable
    (.of_forall (hwb η))
  have hlim : Tendsto (fun η ↦ ∫ u, w η u) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun η ↦ ∫ u, w η u :=
      continuous_of_dominated (fun η ↦ (hwc η).aestronglyMeasurable)
        (fun η ↦ .of_forall (hwb η)) hi (.of_forall fun u ↦ by fun_prop)
    simpa [w] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨η, hη, hη0⟩ := ((hlim.eventually (gt_mem_nhds (half_pos hε))).and
    self_mem_nhdsWithin).exists
  refine ⟨η, hη0, fun t ↦ ?_⟩
  have hpt (u : ℝ) : ‖f (t + η * u) - f t‖ ≤ ε / (2 * π) + 2 * ‖f‖ * min 1 (|η * u| / δ) := by
    rcases lt_or_ge |η * u| δ with h | h
    · have := hfδ (a := t + η * u) (b := t) (by simpa [Real.dist_eq] using h)
      rw [dist_eq_norm] at this
      exact this.le.trans (le_add_of_nonneg_right (by positivity))
    · rw [min_eq_left ((one_le_div hδ).2 h), mul_one, two_mul ‖f‖]
      exact ((norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _)
        (f.norm_coe_le_norm _))).trans (le_add_of_nonneg_left (by positivity))
  have hfi : Integrable fun u : ℝ ↦ (1 + u ^ 2)⁻¹ • f (t + η * u) :=
    integrable_inv_one_add_sq.smul_bdd ‖f‖
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun u ↦ f.norm_coe_le_norm _)
  have hrepr : (∫ u : ℝ, (1 + u ^ 2)⁻¹ • f (t + η * u)) - π • f t =
      ∫ u : ℝ, (1 + u ^ 2)⁻¹ • (f (t + η * u) - f t) := by
    simp only [smul_sub]
    rw [integral_sub hfi (integrable_inv_one_add_sq.smul_const _), integral_smul_const,
      integral_univ_inv_one_add_sq]
  rw [hrepr]
  calc ‖∫ u : ℝ, (1 + u ^ 2)⁻¹ • (f (t + η * u) - f t)‖
      ≤ ∫ u : ℝ, ((1 + u ^ 2)⁻¹ * (ε / (2 * π)) + w η u) := by
        refine norm_integral_le_of_norm_le
          ((integrable_inv_one_add_sq.mul_const _).add (hwi η)) (.of_forall fun u ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (by positivity), ← mul_add]
        gcongr
        exact hpt u
    _ = π * (ε / (2 * π)) + ∫ u, w η u := by
        rw [integral_add (integrable_inv_one_add_sq.mul_const _) (hwi η), integral_mul_const,
          integral_univ_inv_one_add_sq]
    _ ≤ ε := by
        have : π * (ε / (2 * π)) = ε / 2 := by field_simp
        rw [this]
        linarith

variable [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]

/-- The smoothing error is uniform over all probability measures. -/
@[blueprint "lem:stieltjes-smoothing-error"
  (title := /-- Uniform smoothing error -/)
  (statement := /-- Let $\rho$ be a probability measure on $\mathbb R$, $f\colon\mathbb R\to E$ bounded and continuous and $\eta>0$. If $\bigl\|\int\frac{f(t+\eta u)}{1+u^2}\,du-\pi f(t)\bigr\|\le\varepsilon$ for all $t$, then $\bigl\|\int\operatorname{Im}m_\rho(x+i\eta)f(x)\,dx-\pi\int f\,d\rho\bigr\|\le\varepsilon$. -/)
  (proof := /-- By \cref{lem:stieltjes-smoothing} the first integral is the $\rho$-average of $\int\frac{f(t+\eta u)}{1+u^2}\,du$. -/)
  (latexEnv := "lemma")]
private theorem norm_integral_im_resolventTransform_smul_sub_le [CompleteSpace E] (f : ℝ →ᵇ E)
    {η ε : ℝ} (hη : 0 < η)
    (hfη : ∀ t, ‖(∫ u : ℝ, (1 + u ^ 2)⁻¹ • f (t + η * u)) - π • f t‖ ≤ ε)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    ‖(∫ x : ℝ, (resolventTransform ρ (x + η * I)).im • f x) - π • ∫ x, f x ∂ρ‖ ≤ ε := by
  have hc : Continuous fun t : ℝ ↦ ∫ u : ℝ, (1 + u ^ 2)⁻¹ • f (t + η * u) :=
    continuous_of_dominated (bound := fun u ↦ (1 + u ^ 2)⁻¹ * ‖f‖)
      (fun t ↦ ((Continuous.inv₀ (by fun_prop) fun u ↦ by positivity).smul
        (by fun_prop)).aestronglyMeasurable)
      (fun t ↦ .of_forall fun u ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        gcongr
        exact f.norm_coe_le_norm _)
      (integrable_inv_one_add_sq.mul_const _) (.of_forall fun u ↦ by fun_prop)
  have hπf : Integrable (fun t ↦ π • f t) ρ :=
    (Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (.of_forall f.norm_coe_le_norm)).smul π
  have hd : Integrable (fun t ↦ (∫ u : ℝ, (1 + u ^ 2)⁻¹ • f (t + η * u)) - π • f t) ρ :=
    .of_bound (hc.sub (by fun_prop)).aestronglyMeasurable _ (.of_forall hfη)
  have hs : Integrable (fun t ↦ ∫ u : ℝ, (1 + u ^ 2)⁻¹ • f (t + η * u)) ρ :=
    (hd.add hπf).congr (.of_forall fun t ↦ by simp)
  rw [integral_im_resolventTransform_smul f hη, ← integral_smul, ← integral_sub hs hπf]
  simpa using norm_integral_le_of_norm_le_const (μ := ρ) (.of_forall hfη)

/-- Convergence of transforms implies convergence of integrals of functions of compact support. -/
@[blueprint "lem:stieltjes-vague"
  (title := /-- Test functions of compact support -/)
  (statement := /-- Let $\mu_i,\nu_i$ be probability measures on $\mathbb R$ with $m_{\mu_i}(z)-m_{\nu_i}(z)\to0$ along a filter whenever $\operatorname{Im}z>0$. Then $\int f\,d\mu_i-\int f\,d\nu_i\to0$ for every continuous $f\colon\mathbb R\to E$ of compact support. -/)
  (proof := /-- Up to a small error that is uniform in $i$, \cref{lem:poisson-average-uniform,lem:stieltjes-smoothing-error} allow to replace $\pi\int f\,d\mu_i$ by $\int\operatorname{Im}m_{\mu_i}(x+i\eta)f(x)\,dx$ with a fixed $\eta$. The transforms converge uniformly on the compact set $\operatorname{supp}f+i\eta$ by \cref{lem:stieltjes-locally-uniform}. The integrands are continuous by \cref{lem:stieltjes-im-continuous-horizontal}. -/)
  (latexEnv := "lemma")]
private theorem tendsto_integral_sub_of_hasCompactSupport [CompleteSpace E]
    (h : ∀ z : ℂ, 0 < z.im → Tendsto (fun i ↦ resolventTransform (μ i) z -
      resolventTransform (ν i) z) l (𝓝 0))
    (f : ℝ →ᵇ E) (hf : HasCompactSupport f) :
    Tendsto (fun i ↦ ∫ x, f x ∂μ i - ∫ x, f x ∂ν i) l (𝓝 0) := by
  have hπ := Real.pi_pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hfη⟩ := exists_forall_norm_poisson_average_sub_le f
    (hf.uniformContinuous_of_continuous f.continuous) (show 0 < ε * π / 4 by positivity)
  -- At the fixed height the transforms converge uniformly on the support.
  let K : Set ℂ := (fun x : ℝ ↦ (x : ℂ) + η * I) '' tsupport f
  have hK : IsCompact K := hf.isCompact.image (by fun_prop)
  have hKU : K ⊆ {z | 0 < z.im} := by
    rintro _ ⟨x, -, rfl⟩
    simpa using hη
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact
    (isOpen_lt continuous_const continuous_im)).1
    (tendstoLocallyUniformlyOn_resolventTransform_sub (M := 1) (g := 0) (fun i ↦ by simp)
      (fun i ↦ by simp) (isOpen_lt continuous_const continuous_im) (fun _ hw ↦ ne_of_gt hw) h)
    K hKU hK
  have hfi : Integrable f := f.continuous.integrable_of_hasCompactSupport hf
  set B := ∫ x, ‖f x‖ with hB
  have hB0 : 0 ≤ B := integral_nonneg fun _ ↦ norm_nonneg _
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (ε * π / (4 * (B + 1))) (by positivity)]
    with i hi
  have hmid : ‖(∫ x : ℝ, (resolventTransform (μ i) (x + η * I)).im • f x) -
      ∫ x : ℝ, (resolventTransform (ν i) (x + η * I)).im • f x‖ ≤ ε * π / 4 := by
    have hint (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
        Integrable fun x : ℝ ↦ (resolventTransform ρ (x + η * I)).im • f x :=
      ((continuous_im_resolventTransform_horizontal hη.ne').smul
        f.continuous).integrable_of_hasCompactSupport hf.smul_left
    rw [← integral_sub (hint _) (hint _)]
    calc _ ≤ ∫ x, ε * π / (4 * (B + 1)) * ‖f x‖ := by
          refine norm_integral_le_of_norm_le (hfi.norm.const_mul _) (.of_forall fun x ↦ ?_)
          rw [← sub_smul, norm_smul]
          by_cases hx : x ∈ tsupport f
          · have := hi _ (mem_image_of_mem _ hx)
            rw [Pi.zero_apply, dist_zero_left] at this
            gcongr
            rw [← sub_im]
            exact (abs_im_le_norm _).trans this.le
          · simp [image_eq_zero_of_notMem_tsupport hx]
      _ = ε * π / 4 * (B / (B + 1)) := by
          rw [integral_const_mul, ← hB]
          field_simp
      _ ≤ ε * π / 4 := mul_le_of_le_one_right (by positivity)
          (div_le_one_of_le₀ (by linarith) (by positivity))
  have h1 := norm_integral_im_resolventTransform_smul_sub_le f hη hfη (μ i)
  have h2 := norm_integral_im_resolventTransform_smul_sub_le f hη hfη (ν i)
  set a := ∫ x : ℝ, (resolventTransform (μ i) (x + η * I)).im • f x
  set b := ∫ x : ℝ, (resolventTransform (ν i) (x + η * I)).im • f x
  set p := ∫ x, f x ∂μ i
  set q := ∫ x, f x ∂ν i
  have h3 : π * ‖p - q‖ ≤ 3 * (ε * π / 4) := by
    have h4 : π * ‖p - q‖ = ‖π • (p - q)‖ := by rw [norm_smul, Real.norm_of_nonneg hπ.le]
    rw [h4,
      show π • (p - q) = -(a - π • p) + (a - b) + (b - π • q) by rw [smul_sub]; abel]
    refine norm_add₃_le.trans ?_
    rw [norm_neg]
    linarith
  rw [dist_zero_right]
  nlinarith

/-- The error of a cutoff is controlled by the mass that it misses. -/
@[blueprint "lem:cutoff-error"
  (title := /-- Error of a cutoff -/)
  (statement := /-- Let $\rho$ be a probability measure on $\mathbb R$, $f\colon\mathbb R\to E$ bounded and continuous and $\chi\colon\mathbb R\to[0,1]$ continuous. Then $\|\int f\,d\rho-\int\chi f\,d\rho\|\le\|f\|_\infty(1-\int\chi\,d\rho)$. -/)
  (proof := /-- $\|f-\chi f\|\le\|f\|_\infty(1-\chi)$. -/)
  (latexEnv := "lemma")]
private theorem norm_integral_sub_cutoff_le (f : ℝ →ᵇ E) (χ : ℝ →ᵇ ℝ) (hχ : ∀ x, χ x ∈ Icc 0 1)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    ‖∫ x, f x ∂ρ - ∫ x, (χ • f) x ∂ρ‖ ≤ ‖f‖ * (1 - ∫ x, χ x ∂ρ) := by
  have hi (k : ℝ →ᵇ E) : Integrable k ρ :=
    .of_bound k.continuous.aestronglyMeasurable ‖k‖ (.of_forall k.norm_coe_le_norm)
  rw [← integral_sub (hi f) (hi (χ • f))]
  calc _ ≤ ∫ x, ‖f‖ * (1 - χ x) ∂ρ := by
        refine norm_integral_le_of_norm_le
          (((integrable_const 1).sub (χ.integrable ρ)).const_mul _) (.of_forall fun x ↦ ?_)
        have hx : f x - (χ • f) x = (1 - χ x) • f x := by
          rw [sub_smul, one_smul]
          rfl
        rw [hx, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hχ x).2), mul_comm]
        exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (sub_nonneg.2 (hχ x).2)
    _ = _ := by
        rw [integral_const_mul, integral_sub (integrable_const _) (χ.integrable ρ)]
        simp

/-- A cutoff that is one on `K` misses at most the mass outside `K`. -/
@[blueprint "lem:cutoff-tail"
  (title := /-- Mass missed by a cutoff -/)
  (statement := /-- Let $\rho$ be a probability measure on $\mathbb R$, $K$ a measurable set, and $\chi\colon\mathbb R\to[0,1]$ continuous with $\chi=1$ on $K$. If $\rho(K^c)\le\varepsilon$ then $1-\int\chi\,d\rho\le\varepsilon$. -/)
  (proof := /-- $\int\chi\,d\rho\ge\rho(K)=1-\rho(K^c)$. -/)
  (latexEnv := "lemma")]
private theorem one_sub_integral_cutoff_le {χ : ℝ →ᵇ ℝ} (hχ : ∀ x, 0 ≤ χ x) {K : Set ℝ}
    (hK : MeasurableSet K) (hχ1 : ∀ x ∈ K, χ x = 1) {ε : ℝ} (hε : 0 ≤ ε) {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] (h : ρ Kᶜ ≤ ENNReal.ofReal ε) : 1 - ∫ x, χ x ∂ρ ≤ ε := by
  have h1 : ρ.real K ≤ ∫ x, χ x ∂ρ := by
    rw [← integral_indicator_one hK]
    refine integral_mono ((integrable_const 1).indicator hK) (χ.integrable _) fun x ↦ ?_
    by_cases hx : x ∈ K
    · simp [hx, hχ1 x hx]
    · simpa [hx] using hχ x
  have h2 : ρ.real Kᶜ ≤ ε := ENNReal.toReal_le_of_le_ofReal hε h
  rw [probReal_compl_eq_one_sub hK] at h2
  linarith

/-- **Varying targets.** Let `μ i` and `ν i` be probability measures and let `ν i` be tight. If the
difference of their Stieltjes transforms tends to zero on a set with an accumulation point off the
real axis, then the difference of the integrals of every bounded continuous function tends to zero.
Tightness of `μ i` is not assumed. -/
@[blueprint "thm:stieltjes-convergence-varying"
  (title := /-- Weak convergence with varying targets -/)
  (statement := /-- Let $\mu_i,\nu_i$ be probability measures on $\mathbb R$ such that $(\nu_i)$ is tight. Let $D\subset\mathbb C$ have an accumulation point off the real axis and let $m_{\mu_i}(z)-m_{\nu_i}(z)\to0$ along a filter for every $z\in D$. Then $\int f\,d\mu_i-\int f\,d\nu_i\to0$ for every bounded continuous $f$ with values in a Banach space. -/)
  (proof := /-- By \cref{thm:stieltjes-vitali} and \cref{lem:stieltjes-vague} the claim holds for functions of compact support. Let $\chi$ be a cutoff that equals $1$ on a compact set that carries most of the mass of every $\nu_i$. Then $\int(1-\chi)\,d\nu_i$ is small by \cref{lem:cutoff-tail}, and $\int(1-\chi)\,d\mu_i$ is eventually small, since both measures have mass one. Conclude with \cref{lem:cutoff-error}. -/)
  (latexEnv := "theorem")]
theorem tendsto_integral_sub_of_tendsto_resolventTransform_sub [CompleteSpace E]
    (hν : IsTightMeasureSet (range ν)) {D : Set ℂ} {z₀ : ℂ} (hz₀ : z₀.im ≠ 0)
    (hD : AccPt z₀ (𝓟 D)) (h : ∀ z ∈ D, Tendsto (fun i ↦ resolventTransform (μ i) z -
      resolventTransform (ν i) z) l (𝓝 0)) (f : ℝ →ᵇ E) :
    Tendsto (fun i ↦ ∫ x, f x ∂μ i - ∫ x, f x ∂ν i) l (𝓝 0) := by
  have h' (z : ℂ) (hz : 0 < z.im) := tendsto_resolventTransform_sub_of_accPt (M := 1)
    (fun i ↦ by simp) (fun i ↦ by simp) hz₀ hD h hz.ne'
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ε' := ε / (4 * (‖f‖ + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨K, hK, hKν⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hν
    (ENNReal.ofReal ε') (by simpa using hε')
  obtain ⟨χ, hχ1, -, hχc, hχ⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  let χ' : ℝ →ᵇ ℝ := .ofNormedAddCommGroup χ χ.continuous 1 fun x ↦ by
    rw [Real.norm_of_nonneg (hχ x).1]
    exact (hχ x).2
  let g : ℝ →ᵇ E := χ' • f
  have hcut (ρ : Measure ℝ) [IsProbabilityMeasure ρ] := norm_integral_sub_cutoff_le f χ' hχ ρ
  have htail (i : ι) : 1 - ∫ x, χ' x ∂ν i ≤ ε' :=
    one_sub_integral_cutoff_le (fun x ↦ (hχ x).1) hK.measurableSet (fun x hx ↦ hχ1 hx) hε'.le
      (hKν _ (mem_range_self i))
  have hg := tendsto_integral_sub_of_hasCompactSupport h' g hχc.smul_right
  have hc := tendsto_integral_sub_of_hasCompactSupport h' χ' hχc
  filter_upwards [Metric.tendsto_nhds.1 hg (ε / 4) (by positivity),
    Metric.tendsto_nhds.1 hc ε' hε'] with i h1 h2
  rw [dist_zero_right] at h1 h2 ⊢
  have h3 := (abs_lt.1 h2).1
  have h4 : ‖f‖ * (1 - ∫ x, χ' x ∂μ i) ≤ ‖f‖ * (2 * ε') := by
    gcongr
    linarith [htail i]
  have h5 : ‖f‖ * (1 - ∫ x, χ' x ∂ν i) ≤ ‖f‖ * ε' := by
    gcongr
    exact htail i
  have h6 : ‖f‖ * ε' < ε / 4 := by
    have : (‖f‖ + 1) * ε' = ε / 4 := by
      simp only [ε']
      field_simp
    linarith
  have h7 : ∫ x, f x ∂μ i - ∫ x, f x ∂ν i = (∫ x, f x ∂μ i - ∫ x, g x ∂μ i) +
      (∫ x, g x ∂μ i - ∫ x, g x ∂ν i) - (∫ x, f x ∂ν i - ∫ x, g x ∂ν i) := by abel
  rw [h7]
  refine ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans_lt ?_
  linarith [hcut (μ i), hcut (ν i)]

/-- **A uniform version with finitely many spectral parameters.** Let `S` be a tight set of
probability measures, let `D` have an accumulation point off the real axis, let `f` be bounded and
continuous and `ε > 0`. If the transforms of a probability measure `ρ` and of `σ ∈ S` are close at
finitely many points of `D` that depend only on `S`, `D`, `f`, `ε`, then the integrals of `f` differ
by less than `ε`. -/
@[blueprint "cor:stieltjes-finitely-many"
  (title := /-- Finitely many spectral parameters -/)
  (statement := /-- Let $S$ be a tight set of probability measures on $\mathbb R$, let $D\subset\mathbb C$ have an accumulation point off the real axis, let $f$ be bounded and continuous and $\varepsilon>0$. There are a finite $T\subset D$ and $\delta>0$ such that $\|\int f\,d\rho-\int f\,d\sigma\|<\varepsilon$ for every probability measure $\rho$ and every $\sigma\in S$ with $|m_\rho(z)-m_\sigma(z)|<\delta$ for all $z\in T$. -/)
  (proof := /-- Otherwise there is a counterexample for every finite $T\subset D$ and every $\delta=1/(n+1)$. Along the filter of pairs $(T,n)\to\infty$ the transforms converge on $D$, which contradicts \cref{thm:stieltjes-convergence-varying}. -/)
  (latexEnv := "corollary")]
theorem exists_finset_forall_norm_integral_sub_lt [CompleteSpace E] {S : Set (Measure ℝ)}
    (hS : IsTightMeasureSet S) (hS' : ∀ σ ∈ S, IsProbabilityMeasure σ) {D : Set ℂ} {z₀ : ℂ}
    (hz₀ : z₀.im ≠ 0) (hD : AccPt z₀ (𝓟 D)) (f : ℝ →ᵇ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset ℂ, ↑T ⊆ D ∧ ∃ δ > 0, ∀ ρ σ : Measure ℝ, IsProbabilityMeasure ρ → σ ∈ S →
      (∀ z ∈ T, ‖resolventTransform ρ z - resolventTransform σ z‖ < δ) →
        ‖∫ x, f x ∂ρ - ∫ x, f x ∂σ‖ < ε := by
  classical
  by_contra! hcon
  have hcon' (p : Finset D × ℕ) := hcon (p.1.map (.subtype _)) (by
    intro z hz
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hz)
    exact w.property)
    ((p.2 : ℝ) + 1)⁻¹ (by positivity)
  choose ρ σ hρ hσ hclose hfar using hcon'
  have hσp (p) : IsProbabilityMeasure (σ p) := hS' _ (hσ p)
  have hlim := tendsto_integral_sub_of_tendsto_resolventTransform_sub (μ := ρ) (ν := σ)
    (l := atTop) (hS.subset (range_subset_iff.2 hσ)) hz₀ hD (fun z hz ↦ by
      refine squeeze_zero_norm' (a := fun p ↦ ((p.2 : ℝ) + 1)⁻¹) ?_ ?_
      · filter_upwards [eventually_ge_atTop (({⟨z, hz⟩}, 0) : Finset D × ℕ)] with p hp
        exact (hclose p z (Finset.mem_map.2 ⟨⟨z, hz⟩, hp.1 (by simp), rfl⟩)).le
      · have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        rw [← prod_atTop_atTop_eq]
        exact h1.comp tendsto_snd) f
  obtain ⟨p, hp⟩ := (Metric.tendsto_nhds.1 hlim ε hε).exists
  rw [dist_zero_right] at hp
  exact (hfar p).not_gt hp

end TestFunctions

namespace ProbabilityMeasure

variable {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}

/-- Weak convergence implies convergence of the Stieltjes transforms off the real axis. -/
@[blueprint "lem:stieltjes-of-weak"
  (title := /-- Weak convergence implies convergence of transforms -/)
  (statement := /-- If probability measures $\mu_i$ on $\mathbb R$ converge weakly to $\mu$ along a filter then $m_{\mu_i}(z)\to m_\mu(z)$ whenever $\operatorname{Im}z\ne0$. -/)
  (proof := /-- The kernel is a bounded continuous function by \cref{lem:stieltjes-kernel-continuous,lem:stieltjes-kernel-bound}. -/)
  (latexEnv := "lemma")]
theorem tendsto_resolventTransform_of_tendsto (h : Tendsto μs l (𝓝 μ)) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun i ↦ resolventTransform (μs i : Measure ℝ) z) l
      (𝓝 (resolventTransform (μ : Measure ℝ) z)) := by
  rw [tendsto_iff_forall_integral_rclike_tendsto ℂ] at h
  simpa only [resolventTransform_apply, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using
    h (.ofNormedAddCommGroup _ (continuous_resolvent_real hz) _ (norm_resolvent_real_le hz))

/-- **Weak convergence from a set with an accumulation point.** Along any filter, probability
measures converge weakly to `μ` if their Stieltjes transforms converge to that of `μ` on a set with
an accumulation point off the real axis. -/
@[blueprint "thm:stieltjes-convergence-accumulation"
  (title := /-- Weak convergence from a set with an accumulation point -/)
  (statement := /-- Let $\mu_i,\mu$ be probability measures on $\mathbb R$ and let $D\subset\mathbb C$ have an accumulation point off the real axis. If $m_{\mu_i}(z)\to m_\mu(z)$ along a filter for every $z\in D$, then $\mu_i\to\mu$ weakly. -/)
  (proof := /-- A single probability measure is tight. Apply \cref{thm:stieltjes-convergence-varying} with $\nu_i=\mu$. -/)
  (latexEnv := "theorem")]
theorem tendsto_of_accPt_tendsto_resolventTransform {D : Set ℂ} {z₀ : ℂ} (hz₀ : z₀.im ≠ 0)
    (hD : AccPt z₀ (𝓟 D)) (h : ∀ z ∈ D, Tendsto (fun i ↦ resolventTransform (μs i : Measure ℝ) z) l
      (𝓝 (resolventTransform (μ : Measure ℝ) z))) :
    Tendsto μs l (𝓝 μ) := by
  rw [tendsto_iff_forall_integral_tendsto]
  intro f
  rw [← tendsto_sub_nhds_zero_iff]
  exact tendsto_integral_sub_of_tendsto_resolventTransform_sub (μ := fun i ↦ (μs i : Measure ℝ))
    (ν := fun _ ↦ (μ : Measure ℝ)) (isTightMeasureSet_singleton.subset (by
      rintro _ ⟨i, rfl⟩
      exact mem_singleton _)) hz₀ hD (fun z hz ↦ tendsto_sub_nhds_zero_iff.2 (h z hz)) f

/-- The upper half-plane accumulates at `i`. -/
@[blueprint "lem:upper-half-plane-accumulation"
  (title := /-- Accumulation point of the upper half-plane -/)
  (statement := /-- The point $i$ is an accumulation point of the open upper half-plane. -/)
  (proof := /-- The half-plane is open and $\mathbb C$ has no isolated points. -/)
  (latexEnv := "lemma")]
theorem _root_.Complex.accPt_I_setOf_im_pos : AccPt I (𝓟 {z : ℂ | 0 < z.im}) :=
  accPt_iff_frequently_nhdsNE.2 (eventually_nhdsWithin_of_eventually_nhds
    ((isOpen_lt continuous_const continuous_im).mem_nhds (by simp))).frequently

/-- **Weak convergence and Stieltjes transforms.** Along any filter, probability measures on `ℝ`
converge weakly to `μ` if and only if their Stieltjes transforms converge to that of `μ` at every
point of the upper half-plane. -/
@[blueprint "thm:stieltjes-convergence"
  (title := /-- Weak convergence and Stieltjes transforms -/)
  (statement := /-- Let $\mu_i,\mu$ be probability measures on $\mathbb R$. Along any filter, $\mu_i\to\mu$ weakly if and only if $m_{\mu_i}(z)\to m_\mu(z)$ for every $z$ with $\operatorname{Im}z>0$. -/)
  (proof := /-- Combine \cref{lem:stieltjes-of-weak} and \cref{thm:stieltjes-convergence-accumulation}, using \cref{lem:upper-half-plane-accumulation}. -/)
  (latexEnv := "theorem")]
theorem tendsto_iff_tendsto_resolventTransform :
    Tendsto μs l (𝓝 μ) ↔ ∀ z : ℂ, 0 < z.im →
      Tendsto (fun i ↦ resolventTransform (μs i : Measure ℝ) z) l
        (𝓝 (resolventTransform (μ : Measure ℝ) z)) :=
  ⟨fun h _ hz ↦ tendsto_resolventTransform_of_tendsto h hz.ne',
    tendsto_of_accPt_tendsto_resolventTransform (by simp) Complex.accPt_I_setOf_im_pos⟩

/-- **Existence of the limit.** If the Stieltjes transforms of probability measures converge
pointwise on the upper half-plane to a function `g` with `iη g(iη) → -1` as `η → ∞`, then `g` is the
transform of a probability measure and the measures converge weakly to it. -/
@[blueprint "thm:stieltjes-convergence-exists"
  (title := /-- Existence of the weak limit -/)
  (statement := /-- Let $\mu_i$ be probability measures on $\mathbb R$ and suppose that $m_{\mu_i}(z)\to g(z)$ along a proper filter for every $z$ with $\operatorname{Im}z>0$, where $i\eta g(i\eta)\to-1$ as $\eta\to\infty$. There is a probability measure $\mu$ with $m_\mu=g$ on the upper half-plane and $\mu_i\to\mu$ weakly. -/)
  (proof := /-- The convergence is locally uniform by \cref{lem:stieltjes-locally-uniform} and the transforms are analytic by \cref{lem:stieltjes-analytic}, so $g$ is analytic. Moreover $\operatorname{Im}g\ge0$ by \cref{lem:stieltjes-im-nonneg}. Apply \cref{thm:stieltjes-representation-probability,thm:stieltjes-convergence}. -/)
  (latexEnv := "theorem")]
theorem exists_tendsto_of_tendsto_resolventTransform [l.NeBot] {g : ℂ → ℂ}
    (h : ∀ z : ℂ, 0 < z.im → Tendsto (fun i ↦ resolventTransform (μs i : Measure ℝ) z) l
      (𝓝 (g z))) (hg : Tendsto (fun η : ℝ ↦ (η * I) * g (η * I)) atTop (𝓝 (-1))) :
    ∃ μ : ProbabilityMeasure ℝ, Tendsto μs l (𝓝 μ) ∧
      ∀ z : ℂ, 0 < z.im → resolventTransform (μ : Measure ℝ) z = g z := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hd : DifferentiableOn ℂ g {z | 0 < z.im} := by
    have h1 := tendstoLocallyUniformlyOn_resolventTransform_sub (M := 1) (l := l)
      (μ := fun i ↦ (μs i : Measure ℝ)) (ν := fun _ ↦ 0) (g := g) (fun i ↦ by simp)
      (fun i ↦ by simp) ho (fun _ hw ↦ ne_of_gt hw) (by simpa using h)
    refine h1.differentiableOn (.of_forall fun i ↦ ?_) ho
    exact ((analyticOnNhd_resolventTransform.sub analyticOnNhd_resolventTransform).mono
      fun _ hw ↦ ne_of_gt hw).differentiableOn
  obtain ⟨μ, hμ, -⟩ := existsUnique_probabilityMeasure_resolventTransform_eq hd (fun z hz ↦
    ge_of_tendsto' ((continuous_im.tendsto _).comp (h z hz)) fun i ↦
      im_resolventTransform_nonneg hz.le) hg
  exact ⟨μ, tendsto_iff_tendsto_resolventTransform.2 fun z hz ↦ by simpa [hμ z hz] using h z hz, hμ⟩

end ProbabilityMeasure

end MeasureTheory

end

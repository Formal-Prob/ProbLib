/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.Holder

import Architect
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Measure.Sub
import ProbLib.Analysis.Stieltjes.Inversion

/-!
# Boundary values of the Stieltjes transform and densities

Let `μ` be a finite measure on `ℝ` with Stieltjes transform `m`, and let `s` be an open set of real
numbers. If `Im m(x + iη)` converges as `η → 0⁺` for every `x ∈ s`, with a limit `g x` that is
continuous on `s`, then `μ` has the density `π⁻¹ g` on `s`. Outside `s` the measure is arbitrary.
Conversely, `Im m(x + iη) → π f(x)` where `μ` has a continuous density `f`. Uniform bounds and
Hölder bounds for `Im m` close to the real axis pass to the density.

## Main statements

* `MeasureTheory.Measure.restrict_le_smul_volume_of_im_resolventTransform_le`: a bounded imaginary
  part gives a bounded density.
* `MeasureTheory.tendsto_im_resolventTransform_of_restrict_eq_withDensity`: boundary values of a
  measure with a continuous density.
* `MeasureTheory.Measure.restrict_eq_withDensity_of_tendsto_im_resolventTransform`: continuous
  vertical limits give a density.
* `MeasureTheory.Measure.restrict_eq_withDensity_of_continuousOn`: continuous extensions.
* `MeasureTheory.exists_holderOnWith_restrict_eq_withDensity`: Hölder bounds.

## References

* [G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*]
  [anderson_guionnet_zeitouni2010], section 2.4.1

## Sources

Adapted from TauCeti, commit 5d07c80, files `Density.lean` and `Inversion.lean` in
`TauCeti/MeasureTheory/Measure/ResolventTransform/` and
`TauCeti/Probability/Distributions/Cauchy/ApproximateIdentity.lean`; modified by the ProbLib
contributors. The first two concern the comparison of the measure with its candidate density, the
last one the Poisson kernel as an approximate identity.

## Tags

Stieltjes transform, density, boundary values, Hölder continuity
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace MeasureTheory

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {s : Set ℝ}

/-- **Bounded imaginary part, bounded density.** If `Im m(x + iη) ≤ C` for `x` in an open set `s`
and all sufficiently small `η > 0`, uniformly in `x`, then `μ ≤ (C / π) · volume` on `s`. In
particular `μ` is absolutely continuous on `s`. -/
@[blueprint "thm:stieltjes-bounded-density"
  (title := /-- Bounded imaginary part -/)
  (statement := /-- Let $\mu$ be a finite measure on $\mathbb R$, let $s\subset\mathbb R$ be open and let $C\in\mathbb R$ be such that $\operatorname{Im}m_\mu(x+i\eta)\le C$ for all $x\in s$ and all sufficiently small $\eta>0$. Then $\mu(A)\le\frac C\pi|A|$ for every Borel set $A\subset s$. -/)
  (proof := /-- For $a<b$ with $(a,b)\subset s$, \cref{thm:stieltjes-inversion-interval} gives $\mu((a,b))\le\frac C\pi(b-a)$. Hence small closed balls around points of $s$ satisfy the claimed bound, and \cref{lem:measure-le-of-balls} extends it to all Borel sets. Continuity on lines is \cref{lem:stieltjes-im-continuous-horizontal}. -/)
  (latexEnv := "theorem")]
theorem Measure.restrict_le_smul_volume_of_im_resolventTransform_le (hs : IsOpen s) {C : ℝ}
    (h : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ x ∈ s, (resolventTransform μ (x + η * I)).im ≤ C) :
    μ.restrict s ≤ ENNReal.ofReal (C / π) • volume.restrict s := by
  have hπ := Real.pi_pos
  have hIoo {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ s) :
      μ.real (Ioo a b) ≤ C / π * (b - a) := by
    refine le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ (μ.real {a} + μ.real {b}) / 2))
      (le_of_tendsto (tendsto_intervalIntegral_im_resolventTransform (μ := μ) hab) ?_)
    filter_upwards [h, self_mem_nhdsWithin] with η hη hη0
    have hc := continuous_im_resolventTransform_horizontal (μ := μ) (mem_Ioi.1 hη0).ne'
    have h1 : ∫ x in a..b, (resolventTransform μ (x + η * I)).im ≤ ∫ _ in a..b, C :=
      intervalIntegral.integral_mono_on_of_le_Ioo hab.le (hc.intervalIntegrable _ _)
        intervalIntegrable_const fun x hx ↦ hη x (hsub hx)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    calc _ ≤ π⁻¹ * ((b - a) * C) := by gcongr
      _ = _ := by ring
  let c := ENNReal.ofReal (C / π)
  have : IsLocallyFiniteMeasure (c • (volume : Measure ℝ)) :=
    (volume : Measure ℝ).isLocallyFiniteMeasure_smul ENNReal.ofReal_ne_top
  have hle (t : Set ℝ) (ht : t ⊆ s) : μ t ≤ (c • (volume : Measure ℝ)) t := by
    refine measure_le_of_eventually_closedBall_le fun x hx ↦ ?_
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hs x (ht hx)
    filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
    -- Enlarge the closed ball slightly.
    have hbd : μ.real (closedBall x δ) ≤ C / π * (2 * δ) := by
      have hlim : Tendsto (fun θ : ℝ ↦ C / π * (2 * θ)) (𝓝[>] δ) (𝓝 (C / π * (2 * δ))) :=
        (Continuous.tendsto (by fun_prop) δ).mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hδ.2] with θ hθ
      have h1 := hIoo (a := x - θ) (b := x + θ) (by linarith [hδ.1, hθ.1])
        (by rw [← Real.ball_eq_Ioo]; exact (ball_subset_ball hθ.2.le).trans hrs)
      rw [← Real.ball_eq_Ioo] at h1
      refine (measureReal_mono (closedBall_subset_ball hθ.1)).trans (h1.trans_eq (by ring))
    rw [smul_apply, smul_eq_mul, Real.volume_closedBall, ← ofReal_measureReal]
    rcases le_or_gt 0 (C / π) with hC | hC
    · rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal hbd
    · rw [ENNReal.ofReal_of_nonpos (hbd.trans
        (mul_nonpos_of_nonpos_of_nonneg hC.le (by linarith [hδ.1])))]
      exact zero_le
  refine Measure.le_iff.2 fun t ht ↦ ?_
  rw [Measure.restrict_apply ht, ← Measure.restrict_smul, Measure.restrict_apply ht]
  exact hle _ inter_subset_right

/-- A measure with a density on `s` lives on `s`. -/
@[blueprint "lem:density-restrict"
  (title := /-- Restricting a measure with a density -/)
  (statement := /-- Let $\nu$ be the measure with density $\phi$ with respect to Lebesgue measure on a Borel set $s$. Then the restriction of $\nu$ to $s$ is $\nu$. -/)
  (proof := /-- Restriction commutes with densities and is idempotent. -/)
  (latexEnv := "lemma")]
private theorem withDensity_restrict_self (hs : MeasurableSet s) (φ : ℝ → ℝ≥0∞) :
    ((volume.restrict s).withDensity φ).restrict s = (volume.restrict s).withDensity φ := by
  rw [restrict_withDensity hs, Measure.restrict_restrict hs, inter_self]

/-- Poisson integrals converge to the function at points of continuity. -/
@[blueprint "lem:poisson-approximate-identity"
  (title := /-- The Poisson kernel is an approximate identity -/)
  (statement := /-- Let $g$ be integrable on $\mathbb R$ and continuous at $x$. Then $\int\frac{\eta}{(t-x)^2+\eta^2}g(t)\,dt\to\pi g(x)$ as $\eta\to0^+$. -/)
  (proof := /-- The kernel is $\pi$ times a rescaling of the probability density $\pi^{-1}(1+t^2)^{-1}$, which is $o(1/|t|)$ at infinity. -/)
  (latexEnv := "lemma")]
private theorem tendsto_integral_poisson_mul {g : ℝ → ℝ} (hg : Integrable g) {x : ℝ}
    (hx : ContinuousAt g x) :
    Tendsto (fun η : ℝ ↦ ∫ t, η / ((t - x) ^ 2 + η ^ 2) * g t) (𝓝[>] 0) (𝓝 (π * g x)) := by
  have hπ := Real.pi_pos
  have hdecay : Tendsto (fun t : ℝ ↦ ‖t‖ ^ Module.finrank ℝ ℝ * (π⁻¹ * (1 + t ^ 2)⁻¹))
      (Bornology.cobounded ℝ) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ ↦ π⁻¹ * ‖t‖⁻¹) (Bornology.cobounded ℝ) (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℝ))).const_mul
        π⁻¹
    refine squeeze_zero' (.of_forall fun t ↦ by positivity) ?_ ht
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Module.finrank_self, pow_one, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) ht, Real.norm_eq_abs]
    nlinarith [sq_abs t]
  have hpeak := (tendsto_integral_comp_smul_smul_of_integrable' (μ := volume)
    (φ := fun t : ℝ ↦ π⁻¹ * (1 + t ^ 2)⁻¹) (fun t ↦ by positivity)
    (by rw [integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ hπ.ne'])
    hdecay hg hx).const_mul π
  refine (hpeak.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη' : 0 < η := hη
  rw [Function.comp_apply, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [Module.finrank_self, pow_one, smul_eq_mul]
  have : 0 < (t - x) ^ 2 + η ^ 2 := by positivity
  have : 0 < 1 + (η⁻¹ * (x - t)) ^ 2 := by positivity
  field_simp
  ring

/-- **Boundary values of a measure with a continuous density.** If `μ` has a density `g` on an open
set `s`, with `g` continuous on `s`, then `Im m(x + iη) → π g(x)` for `x ∈ s` with `g x ≥ 0`. The
measure is arbitrary outside `s`. -/
@[blueprint "thm:stieltjes-boundary-of-density"
  (title := /-- Boundary values of a measure with a density -/)
  (statement := /-- Let $\mu$ be a finite measure on $\mathbb R$ which has the density $\max(g,0)$ on an open set $s$, where $g$ is continuous on $s$. Then $\operatorname{Im}m_\mu(x+i\eta)\to\pi g(x)$ as $\eta\to0^+$ for every $x\in s$ with $g(x)\ge0$. -/)
  (proof := /-- Split $\mu$ with \cref{lem:stieltjes-add}. The part outside $s$ contributes $O(\eta)$ by \cref{lem:stieltjes-im-support}. For the part in $s$ insert the density in \cref{lem:stieltjes-im} and apply \cref{lem:poisson-approximate-identity}. -/)
  (latexEnv := "theorem")]
theorem tendsto_im_resolventTransform_of_restrict_eq_withDensity (hs : IsOpen s) {g : ℝ → ℝ}
    (hg : ContinuousOn g s)
    (h : μ.restrict s = (volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (g x))
    {x : ℝ} (hx : x ∈ s) (hgx : 0 ≤ g x) :
    Tendsto (fun η : ℝ ↦ (resolventTransform μ (x + η * I)).im) (𝓝[>] 0) (𝓝 (π * g x)) := by
  classical
  let G : ℝ → ℝ := s.indicator fun t ↦ max (g t) 0
  have hG0 (t : ℝ) : 0 ≤ G t := indicator_nonneg (fun _ _ ↦ le_max_right _ _) t
  have hGm : Measurable G := by
    have h1 := (hg.sup (continuousOn_const (c := (0 : ℝ)))).measurable_piecewise
      (continuousOn_const (c := (0 : ℝ)) (s := sᶜ)) hs.measurableSet
    simpa only [← Pi.zero_def, piecewise_eq_indicator] using! h1
  have hν : μ.restrict s = volume.withDensity fun t ↦ ENNReal.ofReal (G t) := by
    rw [h, ← withDensity_indicator hs.measurableSet]
    congr 1
    ext t
    by_cases ht : t ∈ s <;> simp [G, ht, ENNReal.ofReal_max]
  have hGi : Integrable G := by
    refine (lintegral_ofReal_ne_top_iff_integrable hGm.aestronglyMeasurable (.of_forall hG0)).1 ?_
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hν]
    exact measure_ne_top _ _
  have hGx : ContinuousAt G x :=
    ((hg.continuousAt (hs.mem_nhds hx)).sup (continuousAt_const (y := (0 : ℝ)))).congr (by
      filter_upwards [hs.mem_nhds hx] with t ht
      simp [G, ht])
  -- The part in `s`.
  have h1 : Tendsto (fun η : ℝ ↦ (resolventTransform (μ.restrict s) (x + η * I)).im) (𝓝[>] 0)
      (𝓝 (π * g x)) := by
    have h2 := tendsto_integral_poisson_mul hGi hGx
    rw [show G x = g x by simp [G, hx, hgx]] at h2
    refine h2.congr fun η ↦ ?_
    rw [im_resolventTransform, hν,
      integral_withDensity_eq_integral_toReal_smul hGm.ennreal_ofReal (by simp)]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp [ENNReal.toReal_ofReal (hG0 t), mul_comm]
  -- The part outside `s`.
  have h2 : Tendsto (fun η : ℝ ↦ (resolventTransform (μ.restrict sᶜ) (x + η * I)).im) (𝓝[>] 0)
      (𝓝 0) := by
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hs x hx
    have h3 : Tendsto (fun η : ℝ ↦ |η| * (r ^ 2)⁻¹ * (μ.restrict sᶜ).real univ) (𝓝[>] 0)
        (𝓝 0) := by
      have hc : Continuous fun η : ℝ ↦ |η| * (r ^ 2)⁻¹ * (μ.restrict sᶜ).real univ := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun η ↦ ?_) h3
    have h4 : ∀ᵐ t : ℝ ∂μ.restrict sᶜ, r ≤ ‖(t : ℂ) - (x + η * I)‖ := by
      filter_upwards [ae_restrict_mem hs.measurableSet.compl] with t ht
      have h5 : r ≤ |t - x| := not_lt.1 fun h ↦ ht (hrs (by simpa [Real.dist_eq] using h))
      exact h5.trans (by simpa using abs_re_le_norm ((t : ℂ) - (x + η * I)))
    simpa using abs_im_resolventTransform_le_of_ae_le hr h4
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr' (eventually_mem_nhdsWithin.mono fun η hη ↦ ?_)
  rw [← add_im, ← resolventTransform_add_measure (by simpa using (mem_Ioi.1 hη).ne'),
    Measure.restrict_add_restrict_compl hs.measurableSet]

/-- Fatou's lemma: the vertical limits define a density below the measure, on intervals. -/
@[blueprint "lem:stieltjes-fatou"
  (title := /-- Lower bound on intervals -/)
  (statement := /-- Let $\mu$ be a finite measure on $\mathbb R$, $a<b$, and $\operatorname{Im}m_\mu(x+i\eta)\to g(x)$ as $\eta\to0^+$ for every $x\in(a,b]$. Then $\frac1\pi\int_a^bg\,dx\le\mu([a,b])$. -/)
  (proof := /-- Apply Fatou's lemma to \cref{thm:stieltjes-inversion-interval}. The integrands are non-negative by \cref{lem:stieltjes-im-nonneg}, continuous by \cref{lem:stieltjes-im-continuous-horizontal} for $\eta\ne0$ and zero by \cref{lem:stieltjes-im} for $\eta=0$. -/)
  (latexEnv := "lemma")]
private theorem lintegral_Ioc_le_measure_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (h : ∀ x ∈ Ioc a b, Tendsto (fun η : ℝ ↦ (resolventTransform μ (x + η * I)).im)
      (𝓝[>] 0) (𝓝 (g x))) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (π⁻¹ * g x) ≤ μ (Icc a b) := by
  let F := fun (η x : ℝ) ↦ π⁻¹ * (resolventTransform μ (x + η * I)).im
  have hlim : Tendsto (fun η ↦ ∫ x in Ioc a b, F η x) (𝓝[>] 0)
      (𝓝 (μ.real (Ioo a b) + (μ.real {a} + μ.real {b}) / 2)) := by
    simpa only [F, intervalIntegral.integral_of_le hab.le, integral_const_mul] using
      tendsto_intervalIntegral_im_resolventTransform (μ := μ) hab
  have hcont {η : ℝ} (hη : η ≠ 0) : Continuous (F η) :=
    continuous_const.mul (continuous_im_resolventTransform_horizontal hη)
  have heq : (fun η ↦ ∫⁻ x in Ioc a b, ENNReal.ofReal (F η x)) =ᶠ[𝓝[>] 0]
      fun η ↦ ENNReal.ofReal (∫ x in Ioc a b, F η x) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    rw [ofReal_integral_eq_lintegral_ofReal
      ((hcont (mem_Ioi.1 hη).ne').integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
    exact .of_forall fun x ↦ mul_nonneg (by positivity)
      (im_resolventTransform_nonneg (by simpa using (mem_Ioi.1 hη).le))
  calc _ = ∫⁻ x in Ioc a b, liminf (fun η ↦ ENNReal.ofReal (F η x)) (𝓝[>] 0) :=
        lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
          ((ENNReal.continuous_ofReal.tendsto _).comp ((h x hx).const_mul π⁻¹)).liminf_eq.symm)
    _ ≤ liminf (fun η ↦ ∫⁻ x in Ioc a b, ENNReal.ofReal (F η x)) (𝓝[>] 0) := by
        refine lintegral_liminf_le' fun η ↦ ?_
        rcases eq_or_ne η 0 with rfl | hη
        · simp [F, im_resolventTransform]
        · exact (hcont hη).measurable.ennreal_ofReal.aemeasurable
    _ = ENNReal.ofReal (μ.real (Ioo a b) + (μ.real {a} + μ.real {b}) / 2) :=
        (((ENNReal.continuous_ofReal.tendsto _).comp hlim).congr' heq.symm).liminf_eq
    _ ≤ μ (Icc a b) := by
        rw [← ofReal_measureReal]
        apply ENNReal.ofReal_le_ofReal
        rw [← Ico_union_right hab.le, ← Ioo_union_left hab,
          measureReal_union (by simp [hab.ne']) (measurableSet_singleton b),
          measureReal_union (by simp) (measurableSet_singleton a)]
        linarith [measureReal_nonneg (μ := μ) (s := {a}), measureReal_nonneg (μ := μ) (s := {b})]

/-- The vertical limits define a density below the measure. -/
@[blueprint "lem:stieltjes-density-le"
  (title := /-- The density is dominated by the measure -/)
  (statement := /-- Let $\mu$ be a finite measure on $\mathbb R$, $s\subset\mathbb R$ open, and $\operatorname{Im}m_\mu(x+i\eta)\to g(x)$ as $\eta\to0^+$ for every $x\in s$. Then the measure with density $\frac1\pi g$ on $s$ is at most $\mu$. -/)
  (proof := /-- The left measure lives on $s$ by \cref{lem:density-restrict}. By \cref{lem:stieltjes-fatou} the bound holds for small closed balls around points of $s$. Apply \cref{lem:measure-le-of-balls}. -/)
  (latexEnv := "lemma")]
private theorem withDensity_restrict_le (hs : IsOpen s) {g : ℝ → ℝ}
    (h : ∀ x ∈ s, Tendsto (fun η : ℝ ↦ (resolventTransform μ (x + η * I)).im)
      (𝓝[>] 0) (𝓝 (g x))) :
    (volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (π⁻¹ * g x)) ≤ μ := by
  let ν := (volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (π⁻¹ * g x)
  have hν : ν ≪ volume :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  refine Measure.le_iff.2 fun t ht ↦ ?_
  have hts : ν t = ν (t ∩ s) := by
    rw [← Measure.restrict_apply ht, withDensity_restrict_self hs.measurableSet]
  change ν t ≤ μ t
  rw [hts]
  refine (measure_le_of_eventually_closedBall_le (t := t ∩ s)
    fun x hx ↦ ?_).trans (measure_mono inter_subset_left)
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hs x hx.2
  filter_upwards [Ioo_mem_nhdsGT hr] with η hη
  have hball : closedBall x η ⊆ s := (closedBall_subset_ball hη.2).trans hrs
  rw [Real.closedBall_eq_Icc] at hball ⊢
  have hlt : x - η < x + η := by linarith [hη.1]
  have hνIoc : ν (Icc (x - η) (x + η)) = ν (Ioc (x - η) (x + η)) := by
    rw [← Ioc_union_left hlt.le, measure_union (by simp) (measurableSet_singleton _),
      hν (measure_singleton _), add_zero]
  rw [hνIoc, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Icc_self.trans hball)]
  exact lintegral_Ioc_le_measure_Icc hlt fun y hy ↦ h y (hball (Ioc_subset_Icc_self hy))

/-- **Continuous vertical limits give a density.** If `Im m(x + iη) → g x` as `η → 0⁺` for every
point `x` of an open set `s`, and `g` is continuous on `s`, then `μ` has the density `π⁻¹ g` on `s`.
The convergence need not be uniform. -/
@[blueprint "thm:stieltjes-density"
  (title := /-- Density from continuous vertical limits -/)
  (statement := /-- Let $\mu$ be a finite measure on $\mathbb R$, $s\subset\mathbb R$ open, and $\operatorname{Im}m_\mu(x+i\eta)\to g(x)$ as $\eta\to0^+$ for every $x\in s$, with $g$ continuous on $s$. Then the restriction of $\mu$ to $s$ has the density $\frac1\pi g$. -/)
  (proof := /-- Let $\nu$ be the measure with density $\frac1\pi g$ on $s$. By \cref{lem:stieltjes-density-le}, $\nu\le\mu$, and $\nu$ lives on $s$ by \cref{lem:density-restrict}. By \cref{thm:stieltjes-boundary-of-density} the transforms of $\nu$ and $\mu$ have the same vertical limits on $s$, so by \cref{lem:stieltjes-add,thm:stieltjes-null} the measure $\mu-\nu$ does not charge $s$. Here $g\ge0$ on $s$ by \cref{lem:stieltjes-im-nonneg}. -/)
  (latexEnv := "theorem")]
theorem Measure.restrict_eq_withDensity_of_tendsto_im_resolventTransform (hs : IsOpen s)
    {g : ℝ → ℝ} (hg : ContinuousOn g s)
    (h : ∀ x ∈ s, Tendsto (fun η : ℝ ↦ (resolventTransform μ (x + η * I)).im)
      (𝓝[>] 0) (𝓝 (g x))) :
    μ.restrict s = (volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (π⁻¹ * g x) := by
  let ν := (volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (π⁻¹ * g x)
  have hνle : ν ≤ μ := withDensity_restrict_le hs h
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hνle
  have hνs : ν.restrict s = ν := withDensity_restrict_self hs.measurableSet _
  have hadd : μ - ν + ν = μ := Measure.sub_add_cancel_of_le hνle
  have hzero : (μ - ν) s = 0 := by
    refine measure_eq_zero_of_tendsto_im_resolventTransform fun x hx ↦ ?_
    have hg0 : 0 ≤ g x := ge_of_tendsto (h x hx) (eventually_mem_nhdsWithin.mono fun η hη ↦
      im_resolventTransform_nonneg (by simpa using (mem_Ioi.1 hη).le))
    have hνlim := tendsto_im_resolventTransform_of_restrict_eq_withDensity (μ := ν) hs
      (g := fun x ↦ π⁻¹ * g x) (continuousOn_const.mul hg) hνs hx (by positivity)
    rw [mul_inv_cancel_left₀ Real.pi_ne_zero] at hνlim
    have hlim := (h x hx).sub hνlim
    rw [sub_self] at hlim
    refine hlim.congr' (eventually_mem_nhdsWithin.mono fun η hη ↦ ?_)
    conv_lhs => rw [← hadd]
    rw [resolventTransform_add_measure (by simpa using (mem_Ioi.1 hη).ne'), add_im,
      add_sub_cancel_right]
  calc μ.restrict s = (μ - ν).restrict s + ν.restrict s := by rw [← Measure.restrict_add, hadd]
    _ = ν := by rw [Measure.restrict_eq_zero.2 hzero, zero_add, hνs]

/-- **Density from a continuous extension.** If the imaginary part of the transform extends
continuously from the upper half-plane to the points of an open set `s` of the real line, then `μ`
has on `s` the density `π⁻¹` times the extension. -/
@[blueprint "cor:stieltjes-density-extension"
  (title := /-- Density from a continuous extension -/)
  (statement := /-- Let $\mu$ be a finite measure on $\mathbb R$, $s\subset\mathbb R$ open, and let $u$ be a continuous real function on $\{\operatorname{Re}z\in s,\operatorname{Im}z\ge0\}$ which equals $\operatorname{Im}m_\mu$ for $\operatorname{Im}z>0$. Then the restriction of $\mu$ to $s$ has the density $\frac1\pi u$. -/)
  (proof := /-- The restriction of $u$ to $s$ is continuous and is the vertical limit of $\operatorname{Im}m_\mu$. Apply \cref{thm:stieltjes-density}. -/)
  (latexEnv := "corollary")]
theorem Measure.restrict_eq_withDensity_of_continuousOn (hs : IsOpen s) {u : ℂ → ℝ}
    (hu : ContinuousOn u {z | z.re ∈ s ∧ 0 ≤ z.im})
    (h : ∀ z : ℂ, z.re ∈ s → 0 < z.im → (resolventTransform μ z).im = u z) :
    μ.restrict s = (volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (π⁻¹ * u x) := by
  refine restrict_eq_withDensity_of_tendsto_im_resolventTransform hs
    (hu.comp continuous_ofReal.continuousOn fun x hx ↦ by simpa using hx) fun x hx ↦ ?_
  have hc : Tendsto (fun η : ℝ ↦ (x : ℂ) + η * I) (𝓝[>] 0)
      (𝓝[{z | z.re ∈ s ∧ 0 ≤ z.im}] (x : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Continuous fun η : ℝ ↦ (x : ℂ) + η * I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin.mono fun η hη ↦ by simpa [hx] using (mem_Ioi.1 hη).le
  refine ((hu x (by simpa using hx)).tendsto.comp hc).congr'
    (eventually_mem_nhdsWithin.mono fun η hη ↦ ?_)
  exact (h _ (by simpa using hx) (by simpa using hη)).symm

/-- **Hölder bounds pass to the density.** Let `Im m` be Hölder continuous with constant `C` and
exponent `r > 0` on the part of a strip `0 < Im z < η₀` above an open set `s`. Then `Im m` has
vertical limits `g` on `s`, the function `g` is Hölder continuous on `s` with the same constant and
exponent, and `μ` has the density `π⁻¹ g` on `s`. -/
@[blueprint "thm:stieltjes-holder"
  (title := /-- Hölder bounds for the density -/)
  (statement := /-- Let $\mu$ be a finite measure on $\mathbb R$, $s\subset\mathbb R$ open, $\eta_0>0$, $r>0$, and $|\operatorname{Im}m_\mu(z)-\operatorname{Im}m_\mu(w)|\le C|z-w|^r$ for all $z,w$ with real parts in $s$ and imaginary parts in $(0,\eta_0)$. There is $g\ge0$ on $s$ with $|g(x)-g(y)|\le C|x-y|^r$ such that $\operatorname{Im}m_\mu(x+i\eta)\to g(x)$ as $\eta\to0^+$ for $x\in s$ and the restriction of $\mu$ to $s$ has the density $\frac1\pi g$. -/)
  (proof := /-- For fixed $x$ the values $\operatorname{Im}m_\mu(x+i\eta)$ are Cauchy as $\eta\to0^+$, so the limit exists. It is non-negative by \cref{lem:stieltjes-im-nonneg}. The bound passes to the limit, and \cref{thm:stieltjes-density} gives the density. -/)
  (latexEnv := "theorem")]
theorem exists_holderOnWith_restrict_eq_withDensity (hs : IsOpen s) {η₀ : ℝ} (hη₀ : 0 < η₀)
    {C r : ℝ≥0} (hr : 0 < r) (h : HolderOnWith C r (fun z : ℂ ↦ (resolventTransform μ z).im)
      {z | z.re ∈ s ∧ z.im ∈ Ioo 0 η₀}) :
    ∃ g : ℝ → ℝ, HolderOnWith C r g s ∧ (∀ x ∈ s, 0 ≤ g x) ∧
      (∀ x ∈ s, Tendsto (fun η : ℝ ↦ (resolventTransform μ (x + η * I)).im)
        (𝓝[>] 0) (𝓝 (g x))) ∧
      μ.restrict s = (volume.restrict s).withDensity fun x ↦ ENNReal.ofReal (π⁻¹ * g x) := by
  have hev : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Ioo 0 η₀ := Ioo_mem_nhdsGT hη₀
  have hmem {x : ℝ} (hx : x ∈ s) {η : ℝ} (hη : η ∈ Ioo 0 η₀) :
      (x : ℂ) + η * I ∈ {z : ℂ | z.re ∈ s ∧ z.im ∈ Ioo 0 η₀} := by simpa using ⟨hx, hη⟩
  have hex (x : ℝ) : ∃ a, x ∈ s → Tendsto (fun η : ℝ ↦ (resolventTransform μ (x + η * I)).im)
      (𝓝[>] 0) (𝓝 a) := by
    by_cases hx : x ∈ s
    · have hcauchy : Cauchy (map (fun η : ℝ ↦ (x : ℂ) + η * I) (𝓝[>] 0)) := by
        have hc : Continuous fun η : ℝ ↦ (x : ℂ) + η * I := by fun_prop
        exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).cauchy_map
      have hle : map (fun η : ℝ ↦ (x : ℂ) + η * I) (𝓝[>] 0) ≤
          𝓟 {z : ℂ | z.re ∈ s ∧ z.im ∈ Ioo 0 η₀} :=
        tendsto_principal.2 (hev.mono fun η hη ↦ hmem hx hη)
      obtain ⟨a, ha⟩ := cauchy_iff_exists_le_nhds.1
        (hcauchy.map_of_le (h.uniformContinuousOn hr) hle)
      exact ⟨a, fun _ ↦ ha⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose g hg using hex
  have hhol : HolderOnWith C r g s := by
    intro x hx y hy
    refine le_of_tendsto ((hg x hx).edist (hg y hy)) (hev.mono fun η hη ↦ ?_)
    have h1 := h _ (hmem hx hη) _ (hmem hy hη)
    rwa [edist_add_right, isometry_ofReal.edist_eq] at h1
  refine ⟨g, hhol, fun x hx ↦ ?_, hg, ?_⟩
  · exact ge_of_tendsto (hg x hx) (hev.mono fun η hη ↦
      im_resolventTransform_nonneg (by simpa using hη.1.le))
  · exact Measure.restrict_eq_withDensity_of_tendsto_im_resolventTransform hs
      (hhol.continuousOn hr) hg

end MeasureTheory

end

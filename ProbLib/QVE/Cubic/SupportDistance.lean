/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import ProbLib.QVE.Cubic.Expansion
public import ProbLib.QVE.Cubic.VerticalLine

import Architect
import ProbLib.Analysis.Stieltjes.Basic
import ProbLib.QVE.Regularity.Density
import ProbLib.QVE.SaturatedOperator

/-!
# The linear coefficient of the cubic equation and the distance to the support

For a globally bounded solution, the distance to the support raised to the power `2/3`
is at most a constant times `1 - ‖F‖ + v²`, where `F` is the saturated operator and `v`
is the mean imaginary part. Above a gap we compare the Poisson integral at two heights.
The cube root estimate for the solution at the larger height then bounds `v` at the
smaller one.

## Main statements

* `QVE.exists_forall_averageIm_le_of_le_dist`: the size of `v` above a gap.
* `QVE.exists_forall_infDist_support_rpow_le`: the bound of the distance.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.12 (ii) and Corollary A.1. The proof there uses the shape of the
  density.

## Tags

quadratic vector equation, cubic equation, density of states, spectral gap
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace QVE

universe u

section Fixed

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ}
  {M : ℝ≥0} {a : X → ℝ}

/-- The average of the imaginary part above a gap. -/
@[blueprint "lem:qve-average-im-gap"
  (title := /-- The average of the imaginary part above a gap -/)
  (statement := /-- Let $S$ be a profile, \cref{def:qve-profile}, $a$ measurable and $\Delta>0$ at most the distance of $\tau\in\mathbb R$ to the support of the density of states, \cref{def:density-of-states}. Then $\eta^{-1}v(\tau+i\eta)\le2\Delta^{-1}v(\tau+i\Delta)$ for $\eta>0$, \cref{def:qve-average-im}. -/)
  (proof := /-- $v$ is the imaginary part of the transform of the density of states, \cref{lem:qve-mean-transform}. Apply \cref{lem:stieltjes-im-div-gap}. -/)
  (latexEnv := "lemma")]
private theorem averageIm_div_le_of_le_dist (hS : IsProfile π S M) (ha : Measurable a) {τ Δ η : ℝ}
    (hΔ : 0 < Δ)
    (h : ∀ t ∈ (densityOfStates (profileKernel π S) a π).support, Δ ≤ |t - τ|) (hη : 0 < η) :
    averageIm π S a (τ + η * I) / η ≤ 2 * (averageIm π S a (τ + Δ * I) / Δ) := by
  have := hS.isFiniteKernel
  have e {η : ℝ} (hη : 0 < η) : averageIm π S a (τ + η * I) =
      (resolventTransform (densityOfStates (profileKernel π S) a π) (τ + η * I)).im := by
    have hz : 0 < ((τ : ℂ) + η * I).im := by simpa using hη
    rw [im_resolventTransform_densityOfStates ha π hz, averageIm, extendedSolution_of_im_pos ha hz]
  rw [e hη, e hΔ]
  exact im_resolventTransform_div_le_of_le_abs_sub hΔ
    (Filter.mem_of_superset Measure.support_mem_ae h) hη

end Fixed

/-- **Size of the average above a gap.** At height `η` above a point at distance at least `Δ` from the
support, the average of `Im m` is at most `C η Δ ^ (-2 / 3)`. -/
@[blueprint "thm:qve-average-im-outside"
  (title := /-- Size of the average above a gap -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. If $\tau\in\mathbb R$ has distance at least $\Delta>0$ to the support of the density of states, \cref{def:density-of-states}, then $v(\tau+i\eta)\Delta^{2/3}\le C\eta$ for all $\eta>0$, \cref{def:qve-average-im}. -/)
  (proof := /-- Since $v(\tau)=0$, \cref{lem:qve-average-holder,thm:qve-extended-holder} give $v(\tau+i\Delta)\le C\Delta^{1/3}$. Insert this in \cref{lem:qve-average-im-gap}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_averageIm_le_of_le_dist (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ {τ Δ η : ℝ}, 0 < Δ →
        (∀ t ∈ (densityOfStates (profileKernel π S) a π).support, Δ ≤ |t - τ|) → 0 < η →
        averageIm π S a (τ + η * I) * Δ ^ (2 / 3 : ℝ) ≤ C * η := by
  obtain ⟨C, hC⟩ := exists_forall_holderOnWith_extendedSolution.{u} M A Φ ρ L
  refine ⟨2 * C + 1, by linarith [C.coe_nonneg],
    fun {X _ π _ S a} hQ {τ Δ η} hΔ h hη ↦ ?_⟩
  have h₀ : averageIm π S a τ ≤ 0 := by
    by_contra! hc
    have h₁ : τ ∈ (densityOfStates (profileKernel π S) a π).support := by
      rw [support_densityOfStates_eq_closure hQ]
      exact subset_closure hc
    have := h τ h₁
    rw [sub_self, abs_zero] at this
    linarith
  have h₁ := (holderOnWith_integral_im_extendedSolution hQ
    (hC hQ)).dist_le (x := (τ + Δ * I : ℂ)) (y := (τ : ℂ))
    (by simpa using hΔ.le) (by simp)
  have h₂ : dist (τ + Δ * I : ℂ) τ = Δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg hΔ.le]
  rw [h₂, Real.dist_eq, NNReal.coe_inv, NNReal.coe_ofNat] at h₁
  have h₃ : averageIm π S a (τ + Δ * I) ≤ C * Δ ^ (3⁻¹ : ℝ) := by
    have := (le_abs_self _).trans h₁
    change averageIm π S a (τ + Δ * I) - averageIm π S a τ ≤ _ at this
    linarith
  have h₄ := averageIm_div_le_of_le_dist hQ.isProfile hQ.measurable hΔ h hη
  have e₁ : Δ ^ (3⁻¹ : ℝ) * Δ ^ (2 / 3 : ℝ) = Δ := by
    rw [← Real.rpow_add hΔ]; norm_num
  rw [div_le_iff₀ hη] at h₄
  calc _ ≤ 2 * (averageIm π S a (τ + Δ * I) / Δ) * η * Δ ^ (2 / 3 : ℝ) := by gcongr
    _ ≤ 2 * (C * Δ ^ (3⁻¹ : ℝ) / Δ) * η * Δ ^ (2 / 3 : ℝ) := by gcongr
    _ = 2 * C * η * (Δ ^ (3⁻¹ : ℝ) * Δ ^ (2 / 3 : ℝ)) / Δ := by ring
    _ = 2 * C * η := by rw [e₁]; field_simp
    _ ≤ _ := by gcongr; linarith

/-- The imaginary part of the spectral parameter is at most a constant times `β v`. -/
@[blueprint "lem:qve-im-le-beta"
  (title := /-- The product of beta and the average -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. For $\operatorname{Im}z\ge0$ and $|z|\le R$, one has $\beta(z)\ge0$ and $\operatorname{Im}z\le C\beta(z)v(z)$, where $\beta(z)$ is the number of \cref{def:qve-cubic-beta} for the boundary value $m(z)$, \cref{def:qve-extended-solution}, and $v(z)$ is as in \cref{def:qve-average-im}. -/)
  (proof := /-- By \cref{prop:saturated-norm-le-one} we have $\beta\ge0$. Use \cref{thm:qve-extended-solves,lem:qve-expansion-size,lem:bad-component-comparable} to compare the projection with the mean imaginary part. For the Perron function $f$ of \cref{prop:saturated-perron-uniform,lem:perron-norm-le} one has $\beta\int f\frac{\operatorname{Im}m}{|m|}\,d\pi=\operatorname{Im}z\int f|m|\,d\pi$ by \cref{thm:qve-saturated-norm-formula}, and $f$, $|m|$ are bounded above and below. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_im_le_beta_mul (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ R →
        0 ≤ cubicBeta π S (extendedSolution (profileKernel π S) a z) ∧
        z.im ≤ C * (cubicBeta π S (extendedSolution (profileKernel π S) a z) *
          averageIm π S a z) := by
  obtain ⟨C, hC, hpf⟩ := exists_forall_isPerronFunction_saturatedPerron.{u} M A Φ R ρ L
  have hC0 : 0 < C := by linarith
  refine ⟨C ^ 2 * C ^ 2, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_pow₀ hC),
    fun {X _ π _ S a} hQ z hz hzR ↦ ?_⟩
  have hm := isBoundedSolution_extendedSolution hQ trivial hz
  obtain ⟨hc, hf⟩ := hpf hQ z trivial hz hzR
  have hβ : 0 ≤ cubicBeta π S (extendedSolution (profileKernel π S) a z) :=
    sub_nonneg.2 (norm_saturated_extendedSolution_le_one hQ trivial hz)
  have hcpos : 0 < C⁻¹ := by positivity
  obtain ⟨e₁, -⟩ := im_badComponent_self hQ.isProfile hm hf hcpos hc
  have e₂ := (hf.im_badComponent_comparable hm.measurable hc hm.norm_le hm.measurable hm.norm_le
    hm.im_nonneg).2
  have e₃ := hm.one_sub_norm_saturated_mul hQ.isProfile hf.measurable
    ⟨C, fun x ↦ (Real.norm_of_nonneg (hf.pos_and_norm_le x).1.le).trans_le (hf.le x)⟩ hf.eigen
  rw [← e₁] at e₃
  refine ⟨hβ, ?_⟩
  have hi : Integrable (fun x ↦ saturatedPerron π S a z x *
      ‖extendedSolution (profileKernel π S) a z x‖) π := by
    refine .of_bound (hf.measurable.mul hm.measurable.norm).aestronglyMeasurable (C * Φ)
      (.of_forall fun x ↦ ?_)
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (hf.pos_and_norm_le x).1.le]
    exact mul_le_mul (hf.le x) (hm.norm_le x) (norm_nonneg _) hC0.le
  have e₄ : (C ^ 2)⁻¹ ≤ ∫ x, saturatedPerron π S a z x *
      ‖extendedSolution (profileKernel π S) a z x‖ ∂π := by
    calc (C ^ 2)⁻¹ = ∫ _, C⁻¹ * C⁻¹ ∂π := by
          rw [integral_const, probReal_univ, one_smul]; field_simp
      _ ≤ _ := integral_mono (integrable_const _) hi fun x ↦
          mul_le_mul (hf.inv_le x) (hc x) hcpos.le (hf.pos_and_norm_le x).1.le
  have e₅ : z.im * (C ^ 2)⁻¹ ≤ cubicBeta π S (extendedSolution (profileKernel π S) a z) *
      (C ^ 2 * averageIm π S a z) :=
    (mul_le_mul_of_nonneg_left e₄ hz).trans (e₃.symm.trans_le (mul_le_mul_of_nonneg_left e₂ hβ))
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at e₅
  linarith

/-- The bound for `β` above a point at distance at least `Δ` from the support. -/
@[blueprint "lem:qve-beta-outside"
  (title := /-- The size of beta above a gap -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Suppose $\tau$ has distance at least $\Delta>0$ from the support of the density of states, \cref{def:density-of-states}. For $\eta\ge0$ and $|\tau+i\eta|\le R$, one has $\Delta^{2/3}\le C\beta(\tau+i\eta)$, with $\beta$ as in \cref{lem:qve-im-le-beta}. -/)
  (proof := /-- For $\eta>0$ insert \cref{thm:qve-average-im-outside} in \cref{lem:qve-im-le-beta} and divide by $\eta$. For $\eta=0$ use the continuity of $\beta$, \cref{thm:saturated-holder}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_rpow_le_beta (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ {τ Δ η : ℝ}, 0 < Δ →
        (∀ t ∈ (densityOfStates (profileKernel π S) a π).support, Δ ≤ |t - τ|) → 0 ≤ η →
        ‖(τ + η * I : ℂ)‖ ≤ R → Δ ^ (2 / 3 : ℝ) ≤
          C * cubicBeta π S (extendedSolution (profileKernel π S) a (τ + η * I)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_averageIm_le_of_le_dist.{u} M A Φ ρ L
  obtain ⟨C₂, hC₂, h₂⟩ := exists_forall_im_le_beta_mul.{u} M A Φ (R + 1) ρ L
  obtain ⟨C₃, -, h₃⟩ := exists_forall_abs_saturated_sub_le.{u} M A Φ (R + 1) ρ L
  refine ⟨C₂ * C₁, one_le_mul_of_one_le_of_one_le hC₂ hC₁,
    fun {X _ π _ S a} hQ {τ Δ η} hΔ h hη hR ↦ ?_⟩
  set β : ℝ → ℝ := fun η ↦ cubicBeta π S (extendedSolution (profileKernel π S) a (τ + η * I))
  have him (η : ℝ) : (τ + η * I : ℂ).im = η := by simp
  have hpos {η : ℝ} (hη : 0 < η) (hR : ‖(τ + η * I : ℂ)‖ ≤ R + 1) :
      Δ ^ (2 / 3 : ℝ) ≤ C₂ * C₁ * β η := by
    obtain ⟨hβ, e₁⟩ := h₂ hQ (τ + η * I) (by rw [him]; exact hη.le) hR
    have e₂ := h₁ hQ hΔ h hη
    rw [him] at e₁
    have e₃ : η * Δ ^ (2 / 3 : ℝ) ≤ η * (C₂ * C₁ * β η) := by
      calc _ ≤ C₂ * (β η * averageIm π S a (τ + η * I)) * Δ ^ (2 / 3 : ℝ) := by gcongr
        _ = C₂ * β η * (averageIm π S a (τ + η * I) * Δ ^ (2 / 3 : ℝ)) := by ring
        _ ≤ C₂ * β η * (C₁ * η) := by
            refine mul_le_mul_of_nonneg_left e₂ (mul_nonneg (by linarith) hβ)
        _ = _ := by ring
    exact le_of_mul_le_mul_left e₃ hη
  rcases hη.eq_or_lt with rfl | hη
  swap
  · exact hpos hη (by linarith)
  have hd (s : ℝ) (hs : 0 < s) : ‖(τ + s * I : ℂ) - (τ + (0 : ℝ) * I)‖ = s := by
    rw [ofReal_zero, zero_mul, add_zero, add_sub_cancel_left, norm_mul, norm_I, mul_one,
      norm_real, Real.norm_of_nonneg hs.le]
  have hlim : Tendsto (fun s : ℝ ↦ C₂ * C₁ * (β 0 + C₃ * s ^ (3⁻¹ : ℝ))) (𝓝[>] 0)
      (𝓝 (C₂ * C₁ * β 0)) := by
    have : Continuous fun s : ℝ ↦ C₂ * C₁ * (β 0 + C₃ * s ^ (3⁻¹ : ℝ)) := by
      have := Real.continuous_rpow_const (q := 3⁻¹) (by norm_num)
      fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.zero_rpow (by norm_num), mul_zero, add_zero] at this
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  have hsR : ‖(τ + s * I : ℂ)‖ ≤ R + 1 := by
    have := norm_add_le (τ + (0 : ℝ) * I : ℂ) ((τ + s * I : ℂ) - (τ + (0 : ℝ) * I))
    rw [add_sub_cancel, hd s hs.1] at this
    linarith [hs.2]
  refine (hpos hs.1 hsR).trans ?_
  have e₁ := (h₃ hQ (τ + s * I) (τ + (0 : ℝ) * I) trivial trivial (by rw [him]; exact hs.1.le)
    (by rw [him]) hsR (by linarith)).1
  rw [hd s hs.1] at e₁
  have e₂ : β s ≤ β 0 + C₃ * s ^ (3⁻¹ : ℝ) := by
    have := (abs_le.1 e₁).1
    simp only [β, cubicBeta]
    linarith
  gcongr

/-- **The distance to the support and the linear coefficient.** Let `ϖ` be the distance of `z` to the support
of the density of states. Then `ϖ ^ (2 / 3)` is at most a constant times `β + v ^ 2`. The constant is uniform
on bounded subsets of the closed half-plane. -/
@[blueprint "thm:qve-support-distance"
  (title := /-- The distance to the support and the linear coefficient -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $\operatorname{Im}z\ge0$ and $|z|\le R$, and let $\varpi$ be the distance of $z$ to the support of the density of states, \cref{def:density-of-states}. Then $\varpi^{2/3}\le C(\beta(z)+v(z)^2)$, where $\beta(z)$ is the number of \cref{def:qve-cubic-beta} for the boundary value $m(z)$, \cref{def:qve-extended-solution}, and $v(z)$ is as in \cref{def:qve-average-im}. -/)
  (proof := /-- Let $\eta=\operatorname{Im}z$ and let $\Delta$ be the distance of $\operatorname{Re}z$ to the support, so that $\varpi\le\Delta+\eta$. If $\Delta>\eta$, use \cref{lem:qve-beta-outside}. If $\Delta\le\eta$, then $\eta\le C\beta v$ by \cref{lem:qve-im-le-beta}, so $\eta^{2/3}\le C\beta$ if $v\le\eta^{1/3}$, and otherwise $\eta^{2/3}\le v^2$. -/)
  (latexEnv := "theorem")]
theorem exists_forall_infDist_support_rpow_le (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ R →
        Metric.infDist z (ofReal '' (densityOfStates (profileKernel π S) a π).support) ^
            (2 / 3 : ℝ) ≤
          C * (cubicBeta π S (extendedSolution (profileKernel π S) a z) +
            averageIm π S a z ^ 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_im_le_beta_mul.{u} M A Φ R ρ L
  obtain ⟨C₂, hC₂, h₂⟩ := exists_forall_rpow_le_beta.{u} M A Φ R ρ L
  refine ⟨2 * (C₁ + C₂), by linarith, fun {X _ π _ S a} hQ z hz hzR ↦ ?_⟩
  set s := (densityOfStates (profileKernel π S) a π).support
  set η := z.im
  set Δ := Metric.infDist z.re s
  obtain ⟨hβ, e₁⟩ := h₁ hQ z hz hzR
  set β := cubicBeta π S (extendedSolution (profileKernel π S) a z)
  set v := averageIm π S a z
  have hΔ0 : 0 ≤ Δ := Metric.infDist_nonneg
  have hϖ : Metric.infDist z (ofReal '' s) ≤ Δ + η := by
    have e₂ := Metric.infDist_le_infDist_add_dist (s := ofReal '' s) (x := z) (y := (z.re : ℂ))
    have e₃ : dist z z.re = η := by
      rw [dist_eq_norm]
      nth_rw 1 [← re_add_im z]
      rw [add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hz]
    rwa [Metric.infDist_image isometry_ofReal, e₃] at e₂
  have hmul {t : ℝ} (ht : 0 ≤ t) (h : Δ + η ≤ 2 * t) :
      Metric.infDist z (ofReal '' s) ^ (2 / 3 : ℝ) ≤ 2 * t ^ (2 / 3 : ℝ) := by
    calc _ ≤ (2 * t) ^ (2 / 3 : ℝ) := by
          gcongr; exacts [Metric.infDist_nonneg, hϖ.trans h]
      _ = 2 ^ (2 / 3 : ℝ) * t ^ (2 / 3 : ℝ) := Real.mul_rpow (by norm_num) ht
      _ ≤ 2 ^ (1 : ℝ) * t ^ (2 / 3 : ℝ) := by gcongr <;> norm_num
      _ = _ := by rw [Real.rpow_one]
  rcases lt_or_ge η Δ with hc | hc
  · refine (hmul hΔ0 (by linarith)).trans ?_
    have e₂ := h₂ hQ (τ := z.re) (η := η) (hz.trans_lt hc) (fun t ht ↦ by
      have := Metric.infDist_le_dist_of_mem (x := z.re) ht
      rwa [dist_comm, Real.dist_eq] at this) hz (by rwa [re_add_im])
    rw [re_add_im] at e₂
    change _ ≤ C₂ * β at e₂
    nlinarith [sq_nonneg v]
  · refine (hmul hz (by linarith)).trans ?_
    set y := η ^ (3⁻¹ : ℝ)
    have hy : 0 ≤ y := by positivity
    have e₂ : η ^ (2 / 3 : ℝ) = y ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; norm_num
    have e₃ : η = y * y ^ 2 := by
      have : y ^ 3 = η := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; norm_num
      rw [← this]; ring
    rw [e₂]
    have e₄ : y ^ 2 ≤ C₁ * β + v ^ 2 := by
      rcases le_or_gt v y with hv | hv
      · rcases hy.eq_or_lt with h0 | h0
        · rw [← h0]
          linarith [mul_nonneg (zero_le_one.trans hC₁) hβ, sq_nonneg v]
        have : y * y ^ 2 ≤ y * (C₁ * β) := by
          calc y * y ^ 2 = η := e₃.symm
            _ ≤ C₁ * (β * v) := e₁
            _ ≤ C₁ * (β * y) := by gcongr
            _ = _ := by ring
        linarith [le_of_mul_le_mul_left this h0, sq_nonneg v]
      · have : y ^ 2 ≤ v ^ 2 := by gcongr
        linarith [mul_nonneg (zero_le_one.trans hC₁) hβ]
    nlinarith [sq_nonneg v]

end QVE

end

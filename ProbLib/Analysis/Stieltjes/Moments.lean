/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.ResolventTransform

import Architect
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import ProbLib.Analysis.Stieltjes.Basic

/-!
# Moments and the expansion of the Stieltjes transform at infinity

Let `μ` be a finite measure on the line that is carried by `[-S, S]`. Its Stieltjes transform has
the expansion `-∑ k, (∫ t ^ k ∂μ) / z ^ (k + 1)` for `‖z‖ > S`. Together with the uniqueness of the
coefficients of a power series this turns an equation for the transform into a recursion for the
moments.

## Main statements

* `MeasureTheory.hasSum_resolventTransform`: the expansion at infinity.
* `eq_zero_of_frequently_hasSum_pow`: a power series that sums to zero at points accumulating at the
  origin vanishes.

## Tags

Stieltjes transform, moments
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Topology

/-- If `∑ k, w ^ k • d k` converges with sum zero for points `w ≠ 0` arbitrarily close to the
origin, then all coefficients vanish. -/
@[blueprint "lem:power-series-zero"
  (title := /-- Power series with accumulating zeros -/)
  (statement := /-- Let $(d_k)$ be elements of a Banach space over a nontrivially normed field. If $\sum_kw^kd_k$ converges with sum $0$ for points $w\ne0$ arbitrarily close to $0$, then $d_k=0$ for all $k$. -/)
  (proof := /-- Convergence at one point $w_0\ne0$ gives a positive radius of convergence. The zeros of an analytic function that does not vanish near $0$ do not accumulate at $0$, and the coefficients are determined by the sum. -/)
  (latexEnv := "lemma")]
theorem eq_zero_of_frequently_hasSum_pow {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {d : ℕ → E}
    (h : ∃ᶠ w in 𝓝[≠] (0 : 𝕜), HasSum (fun k ↦ w ^ k • d k) 0) : d = 0 := by
  obtain ⟨w₀, hw₀, hne⟩ := (h.and_eventually self_mem_nhdsWithin).exists
  set p : FormalMultilinearSeries 𝕜 𝕜 E := fun k ↦ .mkPiRing 𝕜 (Fin k) (d k) with hp
  have hr : (‖w₀‖₊ : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_tendsto (l := 0) ?_
    simpa [hp, norm_smul, mul_comm] using hw₀.summable.tendsto_atTop_zero.norm
  have hf := (p.hasFPowerSeriesOnBall (lt_of_lt_of_le (by simpa using hne) hr)).hasFPowerSeriesAt
  have hz : ∃ᶠ w in 𝓝[≠] (0 : 𝕜), p.sum w = 0 := h.mono fun w hw ↦ by
    rw [← hw.tsum_eq]
    exact tsum_congr fun k ↦ by simp [hp]
  have h0 := hf.eq_zero_of_eventually (hf.analyticAt.frequently_zero_iff_eventually_zero.1 hz)
  ext k
  simpa [hp] using congrArg (fun q : FormalMultilinearSeries 𝕜 𝕜 E ↦ q k fun _ ↦ 1) h0

namespace MeasureTheory

variable {μ : Measure ℝ} {S : ℝ}

/-- **Expansion of the Stieltjes transform at infinity.** The coefficients are the moments. -/
@[blueprint "prop:stieltjes-expansion"
  (title := /-- Expansion of the Stieltjes transform at infinity -/)
  (statement := /-- Let $\mu$ be a finite measure on $\mathbb R$ with $\mu(\mathbb R\setminus[-S,S])=0$ and $|z|>S\ge0$. Then $z\int\frac{\mu(dt)}{t-z}=-\sum_{k\ge0}z^{-k}\int t^k\,\mu(dt)$, and the series converges. -/)
  (proof := /-- Expand $z/(t-z)$ in a geometric series for $|t|\le S$ and integrate term by term. The terms are bounded by $(S/|z|)^k$. -/)
  (latexEnv := "proposition")]
theorem hasSum_resolventTransform [IsFiniteMeasure μ] (hS0 : 0 ≤ S)
    (hS : μ (Icc (-S) S)ᶜ = 0) {z : ℂ} (hz : S < ‖z‖) :
    HasSum (fun k ↦ ((∫ t, t ^ k ∂μ : ℝ) : ℂ) * z⁻¹ ^ k) (-(z * resolventTransform μ z)) := by
  have hz0 : 0 < ‖z‖ := hS0.trans_lt hz
  have hz' : z ≠ 0 := norm_pos_iff.1 hz0
  have hq : S * ‖z‖⁻¹ < 1 := by rwa [← div_eq_mul_inv, div_lt_one hz0]
  have hae := measure_eq_zero_iff_ae_notMem.1 hS
  have hb : ∀ᵐ t : ℝ ∂μ, ‖(t : ℂ) * z⁻¹‖ ≤ S * ‖z‖⁻¹ := by
    filter_upwards [hae] with t ht
    rw [norm_mul, norm_inv, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (abs_le.2 (not_not.1 ht)) (by positivity)
  have h := hasSum_integral_of_dominated_convergence (μ := μ)
    (F := fun k t ↦ ((t : ℂ) * z⁻¹) ^ k) (f := fun t : ℝ ↦ -(z * ((t : ℂ) - z)⁻¹))
    (fun k _ ↦ (S * ‖z‖⁻¹) ^ k) (fun k ↦ by fun_prop)
    (fun k ↦ hb.mono fun t ht ↦ by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ht k)
    (.of_forall fun t ↦ summable_geometric_of_lt_one (by positivity) hq)
    (integrable_const _) (hb.mono fun t ht ↦ by
      convert hasSum_geometric_of_norm_lt_one (ht.trans_lt hq) using 1
      have h1 : (1 : ℂ) - t * z⁻¹ = -((t - z) * z⁻¹) := by field_simp; ring
      rw [h1, inv_neg, mul_inv, inv_inv, mul_comm])
  convert h using 1
  · ext k
    simp_rw [mul_pow, integral_mul_const, ← Complex.ofReal_pow]
    rw [integral_complex_ofReal]
  · rw [integral_neg, integral_const_mul, resolventTransform_eq_integral_inv]

end MeasureTheory

end

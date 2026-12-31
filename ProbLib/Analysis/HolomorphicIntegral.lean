/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Architect
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville

/-!
# Integrals of holomorphic functions

An integral of holomorphic functions is holomorphic in the parameter if the functions are locally
bounded, uniformly in the integration variable. No hypothesis on the derivative is needed, because
Cauchy's estimate bounds it.

## Main statements

* `MeasureTheory.differentiableOn_integral`: the integral is holomorphic.

## Tags

holomorphic function, parametric integral
-/

public section

open Filter Metric Set
open scoped Topology

namespace MeasureTheory

/-- An integral of holomorphic functions that are locally bounded, uniformly in the integration
variable, is holomorphic. -/
@[blueprint "lem:qve-holomorphic-integral"
  (title := /-- Holomorphic integrals -/)
  (statement := /-- Let $\mu$ be a finite measure on $Y$, $U\subseteq\mathbb C$ open and $F\colon\mathbb C\times Y\to E$ a function into a complex normed space such that $F(z,\cdot)$ is almost everywhere strongly measurable for $z\in U$, $F(\cdot,y)$ is holomorphic on $U$ for every $y$, and every point of $U$ has a neighborhood on which $F$ is bounded uniformly in $y$. Then $z\mapsto\int F(z,y)\,\mu(dy)$ is holomorphic on $U$. -/)
  (proof := /-- Cauchy's estimate bounds the derivative in $z$ locally, uniformly in $y$. The derivative is measurable in $y$ as a limit of difference quotients. Differentiate under the integral sign. -/)
  (latexEnv := "lemma")]
theorem differentiableOn_integral {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    [IsFiniteMeasure μ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set ℂ}
    (hU : IsOpen U) {F : ℂ → Y → E}
    (hmeas : ∀ z ∈ U, AEStronglyMeasurable (F z) μ)
    (hd : ∀ y, DifferentiableOn ℂ (fun z ↦ F z y) U)
    (hb : ∀ z ∈ U, ∃ C, ∀ᶠ w in 𝓝 z, ∀ y, ‖F w y‖ ≤ C) :
    DifferentiableOn ℂ (fun z ↦ ∫ y, F z y ∂μ) U := by
  intro z hz
  obtain ⟨C, hC⟩ := hb z hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hC.and (hU.mem_nhds hz))
  have hr2 : 0 < r / 2 := half_pos hr
  have hsub : ∀ w ∈ ball z (r / 2), closedBall w (r / 4) ⊆ ball z r := fun w hw ↦
    (closedBall_subset_ball (by linarith : r / 4 < r / 2)).trans
      (ball_subset_ball' (by linarith [mem_ball.mp hw]))
  have hder : ∀ y, ∀ w ∈ ball z (r / 2), HasDerivAt (fun w ↦ F w y) (deriv (fun w ↦ F w y) w) w :=
    fun y w hw ↦ ((hd y).differentiableAt (hU.mem_nhds
      (hball w (ball_subset_ball (by linarith) hw)).2)).hasDerivAt
  have hbound : ∀ y, ∀ w ∈ ball z (r / 2), ‖deriv (fun w ↦ F w y) w‖ ≤ C / (r / 4) := by
    intro y w hw
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_
      fun v hv ↦ (hball v (hsub w hw (sphere_subset_closedBall hv))).1 y
    refine DifferentiableOn.diffContOnCl fun v hv ↦ ?_
    exact ((hd y).differentiableAt (hU.mem_nhds
      (hball v (hsub w hw (closure_ball_subset_closedBall hv))).2)).differentiableWithinAt
  have hmeas' : AEStronglyMeasurable (fun y ↦ deriv (fun w ↦ F w y) z) μ := by
    obtain ⟨s, hs0, hs⟩ : ∃ s : ℕ → ℂ, (∀ n, z + s n ∈ ball z r ∧ s n ≠ 0) ∧
        Tendsto s atTop (𝓝[≠] 0) := by
      have h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), z + t ∈ ball z r ∧ t ≠ 0 := by
        refine Eventually.and (nhdsWithin_le_nhds ?_) self_mem_nhdsWithin
        filter_upwards [ball_mem_nhds (0 : ℂ) hr] with t ht using by simpa using ht
      obtain ⟨s, hs⟩ := exists_seq_tendsto (𝓝[≠] (0 : ℂ))
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hs.eventually h)
      exact ⟨fun n ↦ s (n + N), fun n ↦ hN _ (Nat.le_add_left _ _),
        hs.comp (tendsto_add_atTop_nat N)⟩
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n ↦ (s n)⁻¹ • (F (z + s n) - F z)) (fun n ↦ ?_) (.of_forall fun y ↦ ?_)
    · exact ((hmeas _ (hball _ (hs0 n).1).2).sub (hmeas z hz)).const_smul _
    · exact (hasDerivAt_iff_tendsto_slope_zero.mp (hder y z (mem_ball_self hr2))).comp hs
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z hr2)
    (F' := fun w y ↦ deriv (fun w ↦ F w y) w) ?_ ?_ hmeas' (.of_forall hbound)
    (integrable_const _) (.of_forall hder)).2.differentiableAt.differentiableWithinAt
  · filter_upwards [hU.mem_nhds hz] with w hw using hmeas w hw
  · exact Integrable.of_bound (hmeas z hz) C (.of_forall (hball z (mem_ball_self hr)).1)

end MeasureTheory

end

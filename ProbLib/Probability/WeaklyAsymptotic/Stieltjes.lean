/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.MeasureTheory.Measure.Tight
public import ProbLib.Probability.WeaklyAsymptotic.Basic

import Architect
import ProbLib.Analysis.Stieltjes.Convergence

/-!
# Weak asymptotics of random measures from Stieltjes transforms

A global law says that the empirical spectral measure of a random matrix and a deterministic measure,
which may change with the dimension, are weakly asymptotic in probability,
`ProbabilityTheory.WeaklyAsymptoticInProb`. This file proves this relation and its almost sure
analogue from the convergence of Stieltjes transforms.

For the empirical spectral measure of a random matrix the transform is the normalized trace of the
Green function, `Matrix.IsHermitian.resolventTransform_empiricalSpectralMeasure`.

## Main statements

* `ProbabilityTheory.weaklyAsymptoticInProb_of_resolventTransform`: the relation follows from the
  convergence in probability of the Stieltjes transforms.
* `ProbabilityTheory.ae_tendsto_integral_sub_of_resolventTransform`: the almost sure analogue, on
  one event for all test functions.

## Tags

random measure, weak convergence, Stieltjes transform, convergence in probability
-/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal

namespace ProbabilityTheory

variable {ι : Type*} {l : Filter ι}

section InProbability

variable {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}

variable {ρ : ∀ i, Ω i → Measure ℝ} {ν : ι → Measure ℝ} {D : Set ℂ} {z₀ : ℂ}

/-- **Weak asymptotics in probability from Stieltjes transforms.** Let `ρ i ω` be random probability
measures and let `ν i` be tight deterministic probability measures. If the difference of the
Stieltjes transforms tends to zero in probability at every point of a set `D` with an accumulation
point off the real axis, then `ρ i` and `ν i` are weakly asymptotic in probability. -/
@[blueprint "thm:random-measure-probability"
  (title := /-- Weak asymptotics from Stieltjes transforms -/)
  (statement := /-- Let $\rho_i$ be random probability measures on $\mathbb R$, on probability spaces that may depend on $i$, and $\nu_i$ deterministic probability measures that form a tight family. Let $D\subset\mathbb C$ have an accumulation point off the real axis. If $\int\frac{\rho_i(dx)}{x-z}-\int\frac{\nu_i(dx)}{x-z}\to0$ in probability along a filter, \cref{def:vanish-in-prob}, for every $z\in D$, then $\rho_i$ and $\nu_i$ are weakly asymptotic in probability, \cref{def:weakly-asymptotic}. -/)
  (proof := /-- By \cref{cor:stieltjes-finitely-many} there are finitely many points of $D$ and a $\delta>0$ such that the integrals differ by less than $\varepsilon$ whenever the transforms at these points differ by less than $\delta$. The probability that this fails is at most a finite sum of probabilities that tend to zero. -/)
  (latexEnv := "theorem")]
theorem weaklyAsymptoticInProb_of_resolventTransform
    [∀ i ω, IsProbabilityMeasure (ρ i ω)] [∀ i, IsProbabilityMeasure (ν i)]
    (hν : IsTightMeasureSet (range ν)) (hz₀ : z₀.im ≠ 0) (hD : AccPt z₀ (𝓟 D))
    (h : ∀ z ∈ D, VanishInProb P l
      fun i ω ↦ resolventTransform (ρ i ω) z - resolventTransform (ν i) z) :
    WeaklyAsymptoticInProb P l ρ fun i _ ↦ ν i := by
  intro f ε hε
  obtain ⟨T, hT, δ, hδ, hf⟩ := exists_finset_forall_norm_integral_sub_lt hν
    (by rintro _ ⟨i, rfl⟩; infer_instance) hz₀ hD f hε
  have h1 := tendsto_finsetSum T fun z hz ↦ h z (hT hz) δ hδ
  rw [Finset.sum_const_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun i ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_biUnion_finset_le T _)
  by_contra hc
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hc
  exact (hf (ρ i ω) (ν i) inferInstance ⟨i, rfl⟩ hc).not_ge hω

end InProbability

/-- **Almost sure weak asymptotics from Stieltjes transforms.** Let `ρ i ω` be random probability
measures on one probability space and let `ν i` be tight deterministic probability measures. If the
difference of the Stieltjes transforms tends to zero almost surely at every point of a set `D` with
an accumulation point off the real axis, then almost surely the difference of the integrals tends to
zero for all bounded continuous functions simultaneously. -/
@[blueprint "thm:random-measure-almost-sure"
  (title := /-- Almost sure weak asymptotics -/)
  (statement := /-- Let $\rho_i$ be random probability measures on $\mathbb R$, on one probability space, and $\nu_i$ deterministic probability measures that form a tight family. Let $D\subset\mathbb C$ have an accumulation point off the real axis. If for every $z\in D$ almost surely $\int\frac{\rho_i(dx)}{x-z}-\int\frac{\nu_i(dx)}{x-z}\to0$, then almost surely $\int f\,d\rho_i-\int f\,d\nu_i\to0$ for all bounded continuous $f\colon\mathbb R\to E$, where $E$ is a Banach space. -/)
  (proof := /-- A sequence in $D$ converges to the accumulation point. On an event of full probability the transforms converge at all points of the sequence, and \cref{thm:stieltjes-convergence-varying} applies. -/)
  (latexEnv := "theorem")]
theorem ae_tendsto_integral_sub_of_resolventTransform {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ρ : ι → Ω → Measure ℝ} {ν : ι → Measure ℝ} {D : Set ℂ} {z₀ : ℂ}
    [∀ i ω, IsProbabilityMeasure (ρ i ω)] [∀ i, IsProbabilityMeasure (ν i)]
    (hν : IsTightMeasureSet (range ν)) (hz₀ : z₀.im ≠ 0) (hD : AccPt z₀ (𝓟 D))
    (h : ∀ z ∈ D, ∀ᵐ ω ∂P, Tendsto (fun i ↦ resolventTransform (ρ i ω) z -
      resolventTransform (ν i) z) l (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ f : ℝ →ᵇ E, Tendsto (fun i ↦ ∫ x, f x ∂ρ i ω - ∫ x, f x ∂ν i) l (𝓝 0) := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1
    (accPt_principal_iff_clusterPt.1 hD).mem_closure
  have hacc : AccPt z₀ (𝓟 (range u)) := by
    rw [accPt_iff_frequently]
    exact hlim.frequently (Frequently.of_forall fun k ↦ ⟨(hu k).2, k, rfl⟩)
  filter_upwards [ae_all_iff.2 fun k ↦ h (u k) (hu k).1] with ω hω f
  refine tendsto_integral_sub_of_tendsto_resolventTransform_sub hν hz₀ hacc ?_ f
  rintro _ ⟨k, rfl⟩
  exact hω k

end ProbabilityTheory

end

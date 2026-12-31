/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import ProbLib.Probability.VanishInProbability

import Architect

/-!
# Weak asymptotics of random measures in probability

This file defines a relation between two families of random measures, which need not converge: the
integrals of every bounded continuous function differ by a quantity that tends to zero in
probability. The members of a family may live on different probability spaces. An example is the
comparison of the empirical spectral measure of a random matrix with a deterministic measure that
changes with the dimension.

## Main definitions

* `ProbabilityTheory.WeaklyAsymptoticInProb`: weak asymptotics in probability.

## Main statements

* `ProbabilityTheory.vanishInProb_sub_iff_tendstoInMeasure`: on a fixed measure space, convergence
  of the difference to zero in probability is convergence in measure.
* `ProbabilityTheory.WeaklyAsymptoticInProb.trans`: the relation is transitive.
* `ProbabilityTheory.weaklyAsymptoticInProb_const_iff`: for deterministic measures the relation is
  convergence of the differences of the integrals, and weak convergence if the limit is fixed.

## Tags

random measure, weak convergence, convergence in probability
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction

namespace ProbabilityTheory

variable {ι : Type*} {l : Filter ι}

/-- On one measure space, the difference to a fixed function tends to zero in probability if and
only if the functions converge in measure. -/
@[blueprint "lem:vanish-in-measure"
  (title := /-- One measure space -/)
  (statement := /-- Let $f_i$ and $g$ be functions on one measure space with values in a normed group. Then $f_i-g\to0$ in probability, \cref{def:vanish-in-prob}, if and only if $f_i\to g$ in measure. -/)
  (proof := /-- Both sides say that the measure of $\{\|f_i-g\|\ge\varepsilon\}$ tends to zero for every $\varepsilon>0$. -/)
  (latexEnv := "lemma")]
theorem vanishInProb_sub_iff_tendstoInMeasure {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω} {f : ι → Ω → E} {g : Ω → E} :
    VanishInProb (fun _ ↦ P) l (fun i ω ↦ f i ω - g ω) ↔ TendstoInMeasure P f l g := by
  simp only [tendstoInMeasure_iff_dist, dist_eq_norm]
  rfl

variable {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {ρ ν θ : ∀ i, Ω i → Measure S}

/-- **Weak asymptotics in probability.** The random measures `ρ i` and `ν i`, defined on the
probability space `(Ω i, P i)`, are asymptotic along the filter `l` if `∫ f dρ i - ∫ f dν i` tends
to zero in probability for every bounded continuous real function `f`.

The probability spaces may vary with `i`, and neither family needs to converge. If both measures are
deterministic and the second one does not depend on `i`, this is weak convergence, see
`ProbabilityTheory.weaklyAsymptoticInProb_const_iff`. On one probability space, and if `ν i = ν'`
does not depend on `i`, it says that `∫ f dρ i` tends to `∫ f dν'` in the sense of
`MeasureTheory.TendstoInMeasure` for every `f`, see
`ProbabilityTheory.vanishInProb_sub_iff_tendstoInMeasure`. The definition is meant for finite
measures: if `f` is not integrable, its integral is `0` by convention. -/
@[blueprint "def:weakly-asymptotic"
  (title := /-- Weak asymptotics in probability -/)
  (statement := /-- Let $\rho_i,\nu_i$ be random measures on a topological space, on probability spaces that may depend on $i$, and let $i$ run along a filter. They are weakly asymptotic in probability if $\int f\,d\rho_i-\int f\,d\nu_i\to0$ in probability, \cref{def:vanish-in-prob}, for every bounded continuous real function $f$. -/)]
def WeaklyAsymptoticInProb (P : ∀ i, Measure (Ω i)) (l : Filter ι) (ρ ν : ∀ i, Ω i → Measure S) :
    Prop :=
  ∀ f : S →ᵇ ℝ, VanishInProb P l fun i ω ↦ ∫ x, f x ∂ρ i ω - ∫ x, f x ∂ν i ω

/-- Weak asymptotics in probability is a transitive relation. -/
@[blueprint "lem:weakly-asymptotic-trans"
  (title := /-- Transitivity of asymptotic equality -/)
  (statement := /-- The relation of \cref{def:weakly-asymptotic} is transitive. -/)
  (proof := /-- Add the differences of the integrals, \cref{lem:vanish-add}. -/)
  (latexEnv := "lemma")]
theorem WeaklyAsymptoticInProb.trans (h : WeaklyAsymptoticInProb P l ρ ν)
    (h' : WeaklyAsymptoticInProb P l ν θ) : WeaklyAsymptoticInProb P l ρ θ := fun f ↦ by
  simpa using (h f).add (h' f)

/-- For deterministic measures, weak asymptotics in probability means that the differences of the
integrals tend to zero. If `ν i` does not depend on `i`, this is weak convergence. -/
@[blueprint "lem:weakly-asymptotic-deterministic"
  (title := /-- Deterministic measures -/)
  (statement := /-- Two families of deterministic measures $\rho_i,\nu_i$ satisfy the relation of \cref{def:weakly-asymptotic} if and only if $\int f\,d\rho_i-\int f\,d\nu_i\to0$ for every bounded continuous real $f$. -/)
  (proof := /-- \cref{lem:vanish-deterministic}. -/)
  (latexEnv := "lemma")]
theorem weaklyAsymptoticInProb_const_iff [∀ i, IsProbabilityMeasure (P i)]
    {ρ ν : ι → Measure S} :
    WeaklyAsymptoticInProb P l (fun i _ ↦ ρ i) (fun i _ ↦ ν i) ↔
      ∀ f : S →ᵇ ℝ, Tendsto (fun i ↦ ∫ x, f x ∂ρ i - ∫ x, f x ∂ν i) l (𝓝 0) :=
  forall_congr' fun _ ↦ vanishInProb_const_iff.trans tendsto_zero_iff_norm_tendsto_zero.symm

end ProbabilityTheory

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Invariance

import Architect
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import ProbLib.Probability.Kernel.Integrable

/-!
# Reversible kernels acting on functions

Mathlib defines reversibility of a kernel with respect to a measure on sets. This file proves the
corresponding symmetry of the measure `π(dx) κ(x, dy)` and of the integral operator on functions.

## Main statements

* `ProbabilityTheory.Kernel.isReversible_iff`: reversibility is the invariance of `π(dx) κ(x, dy)`
  under exchanging the coordinates.
* `ProbabilityTheory.Kernel.IsReversible.integral_mul_of_integrable`: `∫ u * κ v ∂π = ∫ v * κ u ∂π`
  for `u` integrable and `v` bounded.
* `ProbabilityTheory.Kernel.IsReversible.integral_mul`: the same for bounded `u` and `v`.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.Kernel

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} {π : Measure X} [IsFiniteMeasure π]
  [IsFiniteKernel κ]

/-- A finite kernel is reversible if and only if the joint law `π(dx) κ(x, dy)` is invariant under
exchanging the coordinates. -/
@[blueprint "lem:reversible-swap"
  (title := /-- Symmetry of the joint law -/)
  (statement := /-- Let $\kappa$ be a finite kernel on $X$ and $\pi$ a finite measure. Then $\kappa$ is reversible with respect to $\pi$ if and only if the measure $\pi(dx)\,\kappa_x(dy)$ on $X\times X$ is invariant under $(x,y)\mapsto(y,x)$. -/)
  (proof := /-- Reversibility says that the two measures agree on products of measurable sets, and these determine finite measures. -/)
  (latexEnv := "lemma")]
theorem isReversible_iff : κ.IsReversible π ↔ (π ⊗ₘ κ).map Prod.swap = π ⊗ₘ κ := by
  refine ⟨fun h ↦ Measure.ext_prod fun {A B} hA hB ↦ ?_, fun h A B hA hB ↦ ?_⟩
  · rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod,
      Measure.compProd_apply_prod hB hA, Measure.compProd_apply_prod hA hB, h hB hA]
  · rw [← Measure.compProd_apply_prod hA hB, ← Measure.compProd_apply_prod hB hA, ← h,
      Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod, h]

variable {𝕜 : Type*} [RCLike 𝕜]

/-- For a reversible kernel, `v x * u y` with `v` bounded and `u` integrable is integrable against
`π(dx) κ(x, dy)`. -/
@[blueprint "lem:reversible-integrable"
  (title := /-- Integrability for an integrable function -/)
  (statement := /-- Let $\kappa$ be a finite kernel that is reversible with respect to a finite measure $\pi$, let $u$ be measurable and $\pi$-integrable and $v$ measurable and bounded. Then $v(x)u(y)$ is integrable against $\pi(dx)\,\kappa_x(dy)$. -/)
  (proof := /-- Exchange the variables, \cref{lem:reversible-swap}, and use \cref{lem:compprod-integrable-mul}. -/)
  (latexEnv := "lemma")]
theorem IsReversible.integrable_snd_mul_fst (h : κ.IsReversible π) {u v : X → 𝕜}
    (hum : Measurable u) (hu : Integrable u π) (hv : Measurable v) {D : ℝ} (hD : ∀ y, ‖v y‖ ≤ D) :
    Integrable (fun p : X × X ↦ v p.1 * u p.2) (π ⊗ₘ κ) := by
  have he : (fun p : X × X ↦ v p.1 * u p.2) = (fun p ↦ u p.1 * v p.2) ∘ Prod.swap := by
    ext p; exact mul_comm _ _
  rw [he, ← integrable_map_measure (by fun_prop) measurable_swap.aemeasurable,
    isReversible_iff.1 h]
  exact integrable_fst_mul_snd κ hum hu hv hD

/-- For a reversible kernel, `v x * u y` with `v` bounded and `u` integrable has the same integral
against `π(dx) κ(x, dy)` as `u x * v y`. -/
@[blueprint "lem:reversible-integral-integrable"
  (title := /-- Symmetry for an integrable function -/)
  (statement := /-- Let $\kappa$ be a finite kernel that is reversible with respect to a finite measure $\pi$, let $u$ be measurable and $\pi$-integrable and $v$ measurable and bounded. Then the integral of $v(x)u(y)$ against $\pi(dx)\,\kappa_x(dy)$ is $\int u(x)\int v\,d\kappa_x\,\pi(dx)$. -/)
  (proof := /-- By \cref{lem:reversible-swap} this is the integral of $u(x)v(y)$, which exists by \cref{lem:compprod-integrable-mul}. -/)
  (latexEnv := "lemma")]
theorem IsReversible.integral_snd_mul_fst (h : κ.IsReversible π) {u v : X → 𝕜}
    (hum : Measurable u) (hu : Integrable u π) (hv : Measurable v) {D : ℝ} (hD : ∀ y, ‖v y‖ ≤ D) :
    ∫ p, v p.1 * u p.2 ∂(π ⊗ₘ κ) = ∫ x, u x * ∫ y, v y ∂κ x ∂π := by
  have he : (fun p : X × X ↦ v p.1 * u p.2) = (fun p ↦ u p.1 * v p.2) ∘ Prod.swap := by
    ext p; exact mul_comm _ _
  rw [he]
  simp only [Function.comp_def]
  rw [← integral_map (φ := Prod.swap) (f := fun p : X × X ↦ u p.1 * v p.2)
    measurable_swap.aemeasurable (by fun_prop), isReversible_iff.1 h,
    Measure.integral_compProd (integrable_fst_mul_snd κ hum hu hv hD)]
  simp only [integral_const_mul]

/-- A finite reversible kernel acts symmetrically on pairs of an integrable and a bounded function.
-/
@[blueprint "lem:reversible-integral-mul"
  (title := /-- Reversible kernels are symmetric, integrable case -/)
  (statement := /-- Let $\kappa$ be a finite kernel that is reversible with respect to a finite measure $\pi$, let $u$ be measurable and $\pi$-integrable and $v$ measurable and bounded, with real or complex values. Then $\int u\,(\kappa v)\,d\pi=\int v\,(\kappa u)\,d\pi$, where $(\kappa v)(x)=\int v\,d\kappa_x$. -/)
  (proof := /-- Both sides are the integral of $v(x)u(y)$ against $\pi(dx)\,\kappa_x(dy)$, by \cref{lem:reversible-integral-integrable,lem:reversible-integrable} and Fubini's theorem. -/)
  (latexEnv := "lemma")]
theorem IsReversible.integral_mul_of_integrable (h : κ.IsReversible π) {u v : X → 𝕜}
    (hum : Measurable u) (hu : Integrable u π) (hv : Measurable v) {D : ℝ} (hD : ∀ x, ‖v x‖ ≤ D) :
    ∫ x, u x * ∫ y, v y ∂κ x ∂π = ∫ x, v x * ∫ y, u y ∂κ x ∂π := by
  rw [← h.integral_snd_mul_fst hum hu hv hD,
    Measure.integral_compProd (h.integrable_snd_mul_fst hum hu hv hD)]
  simp only [integral_const_mul]

/-- A finite reversible kernel acts symmetrically on bounded measurable functions. -/
@[blueprint "lem:reversible-integral"
  (title := /-- Reversible kernels are symmetric -/)
  (statement := /-- Let $\kappa$ be a finite kernel that is reversible with respect to a finite measure $\pi$. Then $\int u\,(\kappa v)\,d\pi=\int v\,(\kappa u)\,d\pi$ for all bounded measurable real or complex functions $u,v$ on $X$, where $(\kappa v)(x)=\int v\,d\kappa_x$. -/)
  (proof := /-- Bounded measurable functions are $\pi$-integrable. Use \cref{lem:reversible-integral-mul}. -/)
  (latexEnv := "lemma")]
theorem IsReversible.integral_mul (h : κ.IsReversible π) {u v : X → 𝕜} (hu : Measurable u)
    (hv : Measurable v) {C D : ℝ} (hC : ∀ x, ‖u x‖ ≤ C) (hD : ∀ x, ‖v x‖ ≤ D) :
    ∫ x, u x * ∫ y, v y ∂κ x ∂π = ∫ x, v x * ∫ y, u y ∂κ x ∂π :=
  h.integral_mul_of_integrable hu (.of_bound hu.aestronglyMeasurable C (.of_forall hC)) hv hD

end ProbabilityTheory.Kernel

end

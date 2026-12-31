/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Architect
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import ProbLib.Probability.Kernel.Bound

/-!
# Integrability of bounded functions against finite kernels

## Main statements

* `ProbabilityTheory.Kernel.integrable_mul_integral`: for bounded measurable `u, v` and a finite
  kernel `κ`, the function `x ↦ u x * ∫ v dκ x` is integrable against every finite measure.
* `ProbabilityTheory.Kernel.integrable_fst_mul_snd`: for `u` integrable against `π` and `v` bounded,
  the function `u x * v y` is integrable against `π(dx) κ(x, dy)`.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.Kernel

variable {X Y 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]

/-- For bounded measurable `u` and `v` and a finite kernel `κ`, the function `x ↦ u x * ∫ v dκ x` is
integrable against every finite measure. -/
-- leanbrowse: supporting = integrability
@[blueprint "lem:kernel-integrable-mul"
  (title := /-- Integrability of a quadratic form -/)
  (statement := /-- Let $\kappa$ be a finite kernel from $X$ to $Y$, $\pi$ a finite measure on $X$, and let $u$ on $X$ and $v$ on $Y$ be bounded, measurable, with real or complex values. Then $x\mapsto u(x)\int v\,d\kappa_x$ is $\pi$-integrable. -/)
  (proof := /-- The function is measurable, and it is bounded because the total masses of $\kappa$ are, \cref{lem:qve-kernel-bound}. -/)
  (latexEnv := "lemma")]
theorem integrable_mul_integral (κ : Kernel X Y) [IsFiniteKernel κ] (π : Measure X)
    [IsFiniteMeasure π] {u : X → 𝕜} {v : Y → 𝕜} (hu : Measurable u) (hv : Measurable v) {C D : ℝ}
    (hC : ∀ x, ‖u x‖ ≤ C) (hD : ∀ y, ‖v y‖ ≤ D) : Integrable (fun x ↦ u x * ∫ y, v y ∂κ x) π := by
  refine .of_bound (hu.mul
    (hv.stronglyMeasurable.integral_kernel (κ := κ)).measurable).aestronglyMeasurable
    (C * (|D| * κ.bound.toReal)) (.of_forall fun x ↦ ?_)
  rw [norm_mul]
  refine mul_le_mul (hC x) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hC x))
  exact (norm_integral_le_of_norm_le_const (.of_forall fun y ↦ (hD y).trans (le_abs_self D))).trans
    (mul_le_mul_of_nonneg_left (κ.measureReal_univ_le_bound x) (abs_nonneg D))

/-- If `u` is integrable and `v` is bounded, then `u x * v y` is integrable against
`π(dx) κ(x, dy)`. -/
-- leanbrowse: supporting = integrability
@[blueprint "lem:compprod-integrable-mul"
  (title := /-- Integrability of a product -/)
  (statement := /-- Let $\kappa$ be a finite kernel from $X$ to $Y$ and $\pi$ a finite measure on $X$. If $u$ is $\pi$-integrable and $v$ is measurable and bounded, then $u(x)v(y)$ is integrable against $\pi(dx)\,\kappa_x(dy)$. -/)
  (proof := /-- For fixed $x$ the function is bounded, and $|u(x)|\int|v|\,d\kappa_x$ is bounded by a multiple of $|u(x)|$ by \cref{lem:qve-kernel-bound}. -/)
  (latexEnv := "lemma")]
theorem integrable_fst_mul_snd (κ : Kernel X Y) [IsFiniteKernel κ] {π : Measure X}
    [IsFiniteMeasure π] {u : X → 𝕜} {v : Y → 𝕜}
    (hum : Measurable u) (hu : Integrable u π) (hv : Measurable v) {D : ℝ} (hD : ∀ y, ‖v y‖ ≤ D) :
    Integrable (fun p : X × Y ↦ u p.1 * v p.2) (π ⊗ₘ κ) := by
  have hm : AEStronglyMeasurable (fun p : X × Y ↦ u p.1 * v p.2) (π ⊗ₘ κ) := by fun_prop
  refine (Measure.integrable_compProd_iff hm).2 ⟨.of_forall fun x ↦ ?_, ?_⟩
  · exact (Integrable.of_bound (μ := κ x) hv.aestronglyMeasurable D (.of_forall hD)).const_mul (u x)
  · simp only [norm_mul, integral_const_mul]
    refine hu.norm.mul_bdd (c := |D| * κ.bound.toReal)
      (hv.norm.stronglyMeasurable.integral_kernel (κ := κ)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    exact (norm_integral_le_of_norm_le_const (.of_forall fun y ↦ by
      rw [norm_norm]; exact (hD y).trans (le_abs_self D))).trans
      (mul_le_mul_of_nonneg_left (κ.measureReal_univ_le_bound x) (abs_nonneg D))

end ProbabilityTheory.Kernel

end

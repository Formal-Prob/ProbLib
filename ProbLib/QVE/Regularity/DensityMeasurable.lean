/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module


public import ProbLib.QVE.Regularity.Extension

import Architect
import ProbLib.Analysis.DenseRange
import ProbLib.QVE.Analytic

/-!
# Measurability of the density on the real axis

The function `QVE.densityAt` is defined at every real point as a limit from the upper half-plane. We
show that it is a measurable function on the whole real axis, also if the limit does not exist at some
points. So it can be evaluated at a random point, for instance at an eigenvalue of a random matrix.

## Main statements

* `QVE.measurable_densityAt`: the density is measurable.

## Tags

quadratic vector equation, density of states, measurability
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace QVE

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} [IsFiniteKernel κ] {a : X → ℝ}

/-- The extended solution on the real axis is jointly measurable. -/
@[blueprint "lem:qve-extended-solution-measurable"
  (title := /-- Measurability of the extended solution -/)
  (statement := /-- Let $\kappa$ be finite and $a$ measurable. The extended solution $\hat m_x(\tau)$ of \cref{def:qve-extended-solution} is a measurable function of $(\tau,x)\in\mathbb R\times X$. -/)
  (proof := /-- The solution is continuous in the upper half-plane, \cref{thm:qve-holomorphic}. The function is the limit of $m_x(\tau+w)$ as $w\to0$ in the upper half-plane, where the limit exists, and a constant elsewhere. By \cref{lem:tendsto-dense-sequence} it is enough to take $w$ from a dense sequence, and each function is measurable by \cref{prop:qve-jointly-measurable}. -/)
  (latexEnv := "lemma")]
theorem stronglyMeasurable_extendedSolution (ha : Measurable a) :
    StronglyMeasurable fun p : ℝ × X ↦ extendedSolution κ a p.1 p.2 := by
  let A : Set ℂ := {w | 0 < w.im}
  have hA : IsOpen A := isOpen_lt continuous_const Complex.continuous_im
  let u : ℕ → ℂ := TopologicalSpace.denseSeq ℂ
  have hn (τ : ℝ) : 𝓝[A] (τ : ℂ) = map (fun w ↦ (τ : ℂ) + w) (𝓝[A] 0) := by
    have := (Homeomorph.addLeft (τ : ℂ)).isEmbedding.map_nhdsWithin_eq A 0
    simp only [Homeomorph.coe_addLeft, add_zero] at this
    rw [this]
    congr 1
    ext z
    simp [A]
  have h (p : ℝ × X) : extendedSolution κ a p.1 p.2 =
      limUnder (comap u (𝓝[A] 0)) fun k ↦ solution κ a (p.1 + u k) p.2 := by
    have hc : ContinuousOn (fun w ↦ solution κ a (p.1 + w) p.2) A :=
      (differentiableOn_solution κ ha p.2).continuousOn.comp
        (f := fun w ↦ (p.1 : ℂ) + w) (by fun_prop) fun w hw ↦ by simpa [A] using hw
    have hl (c : ℂ) :=
      tendsto_comap_denseRange_iff hA hc (TopologicalSpace.denseRange_denseSeq ℂ) 0 c
    simp only [extendedSolution, extendFrom, limUnder, lim, ← Tendsto.eq_1,
      Function.comp_def] at hl ⊢
    simp only [hl, hn p.1, A, tendsto_map'_iff, Function.comp_def, u]
  simp only [h]
  exact StronglyMeasurable.limUnder fun k ↦
    ((measurable_uncurry_solution κ ha).comp (f := fun p : ℝ × X ↦ ((p.1 : ℂ) + u k, p.2))
      (by fun_prop)).stronglyMeasurable

/-- **The density is measurable** on the real axis, also if the limit that defines it does not exist at
some points. -/
@[blueprint "lem:qve-density-at-measurable"
  (title := /-- The density is measurable -/)
  (statement := /-- Let $\kappa$ be finite and $a$ measurable. The density $\varrho(\tau)$ of \cref{def:qve-density-at} is a measurable function of $\tau\in\mathbb R$. -/)
  (proof := /-- Integrate the imaginary part of the extended solution, \cref{def:qve-extended-solution}, over $x$. It is measurable by \cref{lem:qve-extended-solution-measurable}. -/)
  (latexEnv := "lemma")]
theorem measurable_densityAt {π : Measure X} [SFinite π] (ha : Measurable a) :
    Measurable (densityAt κ a π) :=
  ((Complex.continuous_im.comp_stronglyMeasurable
    (stronglyMeasurable_extendedSolution ha)).integral_prod_right').measurable.const_mul _

end QVE

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Gaussian.OrnsteinUhlenbeck
public import ProbLib.Probability.Gaussian.WignerMatrix
public import ProbLib.Probability.MatrixBorelSpace

import Architect
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Gaussian noise and the matrix-valued heat semigroup

For a Gaussian Hermitian matrix `U` the kernels `A ↦ law (A + √t U)` form the semigroup
of matrix-valued Brownian motion.

## Main statements

* `ProbabilityTheory.IsGaussianHermitian.heatKernel_comp`: the heat semigroup property.

## Tags

Gaussian Hermitian matrix, heat semigroup
-/

public section

open MeasureTheory
open scoped NNReal ProbabilityTheory

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace ProbabilityTheory.IsGaussianHermitian

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {U : Ω → Matrix n n ℂ} {s : Matrix n n ℝ} {t : Matrix n n ℂ}

omit [Fintype n] [IsProbabilityMeasure P] in
/-- A random matrix with measurable entries is measurable. -/
@[blueprint "lem:gaussian-hermitian-measurable"
  (title := /-- Gaussian Hermitian matrices are measurable -/)
  (statement := /-- A matrix as in \cref{def:gaussian-hermitian} is a measurable function with values in the space of matrices. -/)
  (proof := /-- Its entries are measurable. -/)
  (latexEnv := "lemma")]
theorem measurable_matrix (h : IsGaussianHermitian U P s t) : Measurable U :=
  Measurable.of_eval_matrix _ h.measurable

omit [IsProbabilityMeasure P] in
open scoped Matrix.Norms.Elementwise in
/-- The law of a centred Gaussian Hermitian matrix is a centred Gaussian measure. -/
@[blueprint "lem:gaussian-hermitian-law"
  (title := /-- The law of a Gaussian Hermitian matrix -/)
  (statement := /-- The law of a matrix as in \cref{def:gaussian-hermitian} is a Gaussian measure on the space of matrices with mean zero. -/)
  (proof := /-- This is part of the definition; the mean is computed entry by entry. -/)
  (latexEnv := "lemma")]
theorem isGaussian_map_and_integral (h : IsGaussianHermitian U P s t) :
    @IsGaussian (Matrix n n ℂ)
      (PseudoMetricSpace.toUniformSpace (α := Matrix n n ℂ)).toTopologicalSpace _ _ _ (P.map U) ∧
      ∫ A, A ∂(P.map U) = 0 := by
  refine ⟨h.hasGaussianLaw.isGaussian_map, ?_⟩
  have hG : HasGaussianLaw U P := h.hasGaussianLaw
  have hi := hG.integrable
  refine (integral_map h.measurable_matrix.aemeasurable aestronglyMeasurable_id).trans ?_
  ext i j
  let L : Matrix n n ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (L.integral_comp_comm hi).symm.trans (h.integral_eq_zero i j)

omit [Fintype n] [IsProbabilityMeasure P] in
open scoped Matrix.Norms.Elementwise in
/-- **Composition of kernels with Gaussian matrix noise.** -/
@[blueprint "lem:matrix-noise-comp"
  (title := /-- Composition of kernels with Gaussian matrix noise -/)
  (statement := /-- For the law of a matrix as in \cref{def:gaussian-hermitian} the kernels of \cref{def:additive-noise-kernel} compose as in \cref{lem:additive-noise-kernel-comp}. -/)
  (proof := /-- \cref{lem:additive-noise-kernel-comp,lem:gaussian-hermitian-law}. -/)
  (latexEnv := "lemma")]
theorem additiveNoiseKernel_comp [Finite n] (h : IsGaussianHermitian U P s t) (a b a' b' : ℝ) :
    additiveNoiseKernel (P.map U) a' b' ∘ₖ additiveNoiseKernel (P.map U) a b =
      additiveNoiseKernel (P.map U) (a' * a) √((a' * b) ^ 2 + b' ^ 2) := by
  have := Fintype.ofFinite n
  obtain ⟨h₁, h₂⟩ := h.isGaussian_map_and_integral
  exact ProbabilityTheory.additiveNoiseKernel_comp h₂ a b a' b'

omit [Fintype n] [IsProbabilityMeasure P] in
open scoped Matrix.Norms.Elementwise in
/-- **The semigroup of the matrix-valued Brownian motion.** -/
@[blueprint "thm:matrix-heat-semigroup"
  (title := /-- The semigroup of the matrix-valued Brownian motion -/)
  (statement := /-- Let $U$ be a centred Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}. The kernels $Q_t(A,\cdot)$, the law of $A+\sqrt t\,U$, satisfy $Q_rQ_t=Q_{r+t}$. These are the kernels of \cref{def:gaussian-heat-kernel} for the law of $U$. -/)
  (proof := /-- \cref{thm:heat-semigroup,lem:gaussian-hermitian-law}. -/)
  (latexEnv := "theorem")]
theorem heatKernel_comp [Finite n] (h : IsGaussianHermitian U P s t) (r r' : ℝ≥0) :
    heatKernel (P.map U) r' ∘ₖ heatKernel (P.map U) r = heatKernel (P.map U) (r + r') := by
  have := Fintype.ofFinite n
  obtain ⟨h₁, h₂⟩ := h.isGaussian_map_and_integral
  exact ProbabilityTheory.heatKernel_comp h₂ r r'

end ProbabilityTheory.IsGaussianHermitian

end

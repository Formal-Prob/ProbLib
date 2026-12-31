/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import ProbLib.LinearAlgebra.EigenvalueCount
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.RandomMatrix.Spectral.EmpiricalMeasure

import Architect
import Mathlib.MeasureTheory.Function.Floor
import ProbLib.RandomMatrix.Spectral.Counting

/-!
# Measurability of the empirical spectral measure

For a random Hermitian matrix the empirical spectral measure is a random measure, that is, a
measurable map into the space of measures with the Giry σ-algebra.

## Main statements

* `Matrix.IsHermitian.measurable_empiricalSpectralMeasure`: the empirical spectral measure of a
  random Hermitian matrix is a random measure.
* `Matrix.IsHermitian.measurable_eigenvalueCount`: the number of eigenvalues in a measurable set is
  a random variable.

## Tags

random matrix, measurability, empirical spectral measure
-/

public section

open MeasureTheory

namespace Matrix

variable {n Ω 𝕜 : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] [RCLike 𝕜]
  {X : Ω → Matrix n n 𝕜}

/-- The empirical spectral measure of a random Hermitian matrix is a random measure. -/
@[blueprint "thm:empirical-measurable"
  (title := /-- The empirical spectral measure is a random measure -/)
  (statement := /-- If $X$ is a measurable function with values in the Hermitian $N\times N$ matrices, then $\omega\mapsto\mu_{X(\omega)}$ is a measurable map into the measures on $\mathbb R$, with $\mu$ from \cref{def:empirical-spectral-measure}. -/)
  (proof := /-- The eigenvalues are measurable by \cref{cor:sorted-eigenvalues-measurable,lem:sorted-eigenvalues-hermitian}, and $x\mapsto\delta_x$ is measurable. -/)
  (latexEnv := "theorem")]
theorem IsHermitian.measurable_empiricalSpectralMeasure (hX : Measurable X)
    (h : ∀ ω, (X ω).IsHermitian) : Measurable fun ω ↦ (h ω).empiricalSpectralMeasure := by
  have he₀ : Measurable fun ω ↦ (h ω).eigenvalues₀ := by
    simpa only [Function.comp_def, (h _).sortedEigenvalues_eq] using
      measurable_sortedEigenvalues.comp hX
  have he (i : n) : Measurable fun ω ↦ (h ω).eigenvalues i :=
    (measurable_pi_apply _).comp he₀
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [IsHermitian.empiricalSpectralMeasure, _root_.smul_apply, _root_.sum_apply, smul_eq_mul]
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _
  exact (Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp (he i))

/-- The number of eigenvalues of a random Hermitian matrix in a measurable set is a random
variable. -/
@[blueprint "cor:eigenvalue-count-measurable"
  (title := /-- The number of eigenvalues is a random variable -/)
  (statement := /-- If $X$ is a measurable function with values in the Hermitian matrices and $s\subseteq\mathbb R$ is a Borel set, then $\omega\mapsto\mathcal N_{X(\omega)}(s)$ is measurable, with $\mathcal N$ from \cref{def:eigenvalue-count}. -/)
  (proof := /-- By \cref{lem:eigenvalue-count-measure} it is a multiple of the mass of $s$, which is measurable by \cref{thm:empirical-measurable}. -/)
  (latexEnv := "corollary")]
theorem IsHermitian.measurable_eigenvalueCount (hX : Measurable X) (h : ∀ ω, (X ω).IsHermitian)
    {s : Set ℝ} (hs : MeasurableSet s) : Measurable fun ω ↦ (h ω).eigenvalueCount s := by
  have hm : Measurable fun ω ↦ ((h ω).eigenvalueCount s : ℝ) := by
    simp only [IsHermitian.eigenvalueCount_eq_card_mul_measureReal, measureReal_def]
    exact (((Measure.measurable_coe hs).comp
      (IsHermitian.measurable_empiricalSpectralMeasure hX h)).ennreal_toReal).const_mul _
  simpa [Function.comp_def] using Nat.measurable_floor.comp hm

end Matrix

end

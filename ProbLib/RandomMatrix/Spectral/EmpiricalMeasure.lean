/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import ProbLib.LinearAlgebra.Resolvent.Basic

import Architect
import ProbLib.LinearAlgebra.Trace

/-!
# The empirical spectral measure of a Hermitian matrix

The empirical spectral measure of a Hermitian `N × N` matrix `A` is the uniform probability measure
on its eigenvalues, counted with multiplicity. The integral of a function `f` against it is the
normalized trace of `f(A)`, where `f(A)` is given by the continuous functional calculus. For
`f(x) = (x - z)⁻¹` this says that the Stieltjes transform of the measure, which is Mathlib's
`MeasureTheory.resolventTransform`, is the normalized trace of the Green function.

## Main definitions

* `Matrix.IsHermitian.empiricalSpectralMeasure`: the measure.
* `RandomMatrix.greenTrace`: the normalized trace of the Green function.

## Main statements

* `Matrix.IsHermitian.integral_empiricalSpectralMeasure`: integrals are averages over eigenvalues.
* `Matrix.IsHermitian.integral_empiricalSpectralMeasure_eq_trace_cfc`: integrals are normalized
  traces.
* `Matrix.IsHermitian.integral_pow_empiricalSpectralMeasure`: moments are normalized traces of
  powers.
* `Matrix.IsHermitian.resolventTransform_empiricalSpectralMeasure`: the Stieltjes transform is the
  normalized trace of the Green function.

## Tags

random matrix, empirical spectral measure, Stieltjes transform
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace Matrix.IsHermitian

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜}

/-- The empirical spectral measure of a Hermitian matrix: the uniform probability measure on its
eigenvalues, counted with multiplicity. It is `0` if the index type is empty. -/
@[blueprint "def:empirical-spectral-measure"
  (title := /-- Empirical spectral measure -/)
  (statement := /-- For a Hermitian $N\times N$ matrix $A$ with eigenvalues $\lambda_1,\dots,\lambda_N$ let $\mu_A=\frac1N\sum_i\delta_{\lambda_i}$. If $N=0$, then $\mu_A=0$. -/)]
noncomputable def empiricalSpectralMeasure (hA : A.IsHermitian) : Measure ℝ :=
  (Fintype.card n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (hA.eigenvalues i)

/-- The empirical spectral measure is a probability measure if the index type is not empty. -/
@[blueprint "inst:empirical-probability"
  (title := /-- The empirical spectral measure is a probability measure -/)
  (statement := /-- If $N\ge1$, then the measure $\mu_A$ of \cref{def:empirical-spectral-measure} has total mass one. -/)
  (proof := /-- Each of the $N$ point masses has mass one. -/)
  (latexEnv := "lemma")]
instance isProbabilityMeasure_empiricalSpectralMeasure [Nonempty n] (hA : A.IsHermitian) :
    IsProbabilityMeasure hA.empiricalSpectralMeasure where
  measure_univ := by
    simp [empiricalSpectralMeasure, ENNReal.inv_mul_cancel]

/-- The empirical spectral measure is finite, also if the index type is empty. -/
@[blueprint "inst:empirical-finite"
  (title := /-- Finite total mass -/)
  (statement := /-- The measure $\mu_A$ of \cref{def:empirical-spectral-measure} is finite for every $N\ge0$. -/)
  (proof := /-- It is a probability measure by \cref{inst:empirical-probability}, or zero. -/)
  (latexEnv := "lemma")]
instance isFiniteMeasure_empiricalSpectralMeasure (hA : A.IsHermitian) :
    IsFiniteMeasure hA.empiricalSpectralMeasure := by
  cases isEmpty_or_nonempty n
  · exact ⟨by simp [empiricalSpectralMeasure]⟩
  · infer_instance

/-- The mass of a set is the proportion of eigenvalues in it. No measurability is needed. -/
@[blueprint "lem:empirical-apply"
  (title := /-- Mass of a set -/)
  (statement := /-- For every $s\subseteq\mathbb R$, $\mu_A(s)=\frac1N\#\{i:\lambda_i\in s\}$, with $\mu_A$ from \cref{def:empirical-spectral-measure}. -/)
  (proof := /-- A point mass at $\lambda_i$ gives mass one to $s$ if $\lambda_i\in s$, and zero otherwise. -/)
  (latexEnv := "lemma")]
theorem measureReal_empiricalSpectralMeasure (hA : A.IsHermitian) (s : Set ℝ)
    [DecidablePred (· ∈ s)] :
    hA.empiricalSpectralMeasure.real s = #{i | hA.eigenvalues i ∈ s} / Fintype.card n := by
  rw [measureReal_def, empiricalSpectralMeasure, _root_.smul_apply, _root_.sum_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    sum_congr rfl fun i _ ↦ Measure.dirac_apply (hA.eigenvalues i) s]
  simp [Set.indicator_apply, div_eq_inv_mul]

/-- A property holds almost everywhere for the empirical spectral measure if and only if it holds
for all eigenvalues. -/
@[blueprint "lem:empirical-ae"
  (title := /-- Almost everywhere statements -/)
  (statement := /-- A property holds $\mu_A$-almost everywhere, with $\mu_A$ from \cref{def:empirical-spectral-measure}, if and only if every eigenvalue of $A$ has it. -/)
  (proof := /-- The null sets of $\mu_A$ are the sets without eigenvalues. -/)
  (latexEnv := "lemma")]
theorem ae_empiricalSpectralMeasure_iff (hA : A.IsHermitian) {p : ℝ → Prop} :
    (∀ᵐ x ∂hA.empiricalSpectralMeasure, p x) ↔ ∀ i, p (hA.eigenvalues i) := by
  simp [ae_iff, empiricalSpectralMeasure]

section Integral

variable {E : Type*} [NormedAddCommGroup E]

/-- Every function is integrable with respect to the empirical spectral measure. -/
@[blueprint "lem:empirical-integrable"
  (title := /-- Integrability for the empirical spectral measure -/)
  (statement := /-- Every function from $\mathbb R$ to a normed space is integrable with respect to the measure $\mu_A$ of \cref{def:empirical-spectral-measure}. -/)
  (proof := /-- This holds for point masses, and $\mu_A$ is a finite combination of them. -/)
  (latexEnv := "lemma")]
theorem integrable_empiricalSpectralMeasure (hA : A.IsHermitian) (f : ℝ → E) :
    Integrable f hA.empiricalSpectralMeasure := by
  cases isEmpty_or_nonempty n
  · simp [empiricalSpectralMeasure]
  · exact (integrable_finsetSum_measure.2 fun i _ ↦ integrable_dirac eNorm_lt_top).smul_measure
      (by simp)

variable [NormedSpace ℝ E]

/-- The integral of a function against the empirical spectral measure is its average over the
eigenvalues. -/
@[blueprint "prop:empirical-integral"
  (title := /-- Integral as an average over eigenvalues -/)
  (statement := /-- For every function $f$ from $\mathbb R$ to a real normed space, $\int f\,d\mu_A=\frac1N\sum_if(\lambda_i)$, with $\mu_A$ from \cref{def:empirical-spectral-measure}. -/)
  (proof := /-- The integral is linear in the measure. -/)
  (latexEnv := "proposition")]
theorem integral_empiricalSpectralMeasure [CompleteSpace E] (hA : A.IsHermitian) (f : ℝ → E) :
    ∫ x, f x ∂hA.empiricalSpectralMeasure =
      (Fintype.card n : ℝ)⁻¹ • ∑ i, f (hA.eigenvalues i) := by
  rw [empiricalSpectralMeasure, integral_smul_measure, integral_finsetSum_measure fun i _ ↦
    integrable_dirac eNorm_lt_top]
  simp

end Integral

/-- The integral of a real function `f` against the empirical spectral measure is the normalized
trace of `f(A)`. -/
@[blueprint "prop:empirical-trace"
  (title := /-- Integral as a normalised trace -/)
  (statement := /-- For every $f\colon\mathbb R\to\mathbb R$, $\int f\,d\mu_A=\frac1N\operatorname{tr}f(A)$, with $\mu_A$ from \cref{def:empirical-spectral-measure}. -/)
  (proof := /-- \cref{prop:empirical-integral} and \cref{lem:trace-cfc}. -/)
  (latexEnv := "proposition")]
theorem integral_empiricalSpectralMeasure_eq_trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ((∫ x, f x ∂hA.empiricalSpectralMeasure : ℝ) : 𝕜) =
      (Fintype.card n : 𝕜)⁻¹ * (_root_.cfc f A).trace := by
  rw [hA.integral_empiricalSpectralMeasure, hA.trace_cfc]
  simp

/-- The moments of the empirical spectral measure are the normalized traces of the powers. -/
@[blueprint "cor:empirical-moments"
  (title := /-- Moments -/)
  (statement := /-- For every $k\in\mathbb N$, $\int x^k\,\mu_A(dx)=\frac1N\operatorname{tr}A^k$, with $\mu_A$ from \cref{def:empirical-spectral-measure}. -/)
  (proof := /-- \cref{prop:empirical-trace} with $f(x)=x^k$. -/)
  (latexEnv := "corollary")]
theorem integral_pow_empiricalSpectralMeasure (hA : A.IsHermitian) (k : ℕ) :
    ((∫ x, x ^ k ∂hA.empiricalSpectralMeasure : ℝ) : 𝕜) =
      (Fintype.card n : 𝕜)⁻¹ * (A ^ k).trace := by
  rw [hA.integral_empiricalSpectralMeasure_eq_trace_cfc, cfc_pow_id A k hA.isSelfAdjoint]

/-- **The Stieltjes transform of the empirical spectral measure is the normalized trace of the
Green function.** With Mathlib's definition of `resolventTransform` as the integral of
`(x - z)⁻¹` there is no sign. -/
@[blueprint "thm:empirical-stieltjes"
  (title := /-- Stieltjes transform of the empirical spectral measure -/)
  (statement := /-- Let $H$ be a complex Hermitian $N\times N$ matrix and let $H-z$ be invertible, for instance $\operatorname{Im}z\ne0$. Then $\int\frac{\mu_H(dx)}{x-z}=\frac1N\operatorname{tr}G(z)$, with $\mu_H$ from \cref{def:empirical-spectral-measure} and $G$ from \cref{def:green-function}. -/)
  (proof := /-- Both sides equal $\frac1N\sum_i(\lambda_i-z)^{-1}$, by \cref{prop:empirical-integral} and \cref{lem:green-trace}. -/)
  (latexEnv := "theorem")]
theorem resolventTransform_empiricalSpectralMeasure {H : Matrix n n ℂ} (hH : H.IsHermitian) {z : ℂ}
    (hz : IsUnit (H - z • (1 : Matrix n n ℂ))) :
    resolventTransform hH.empiricalSpectralMeasure z =
      (Fintype.card n : ℂ)⁻¹ * (greenFunction H z).trace := by
  rw [resolventTransform_apply, hH.integral_empiricalSpectralMeasure, hH.trace_greenFunction hz]
  simp [resolvent, Ring.inverse_eq_inv']

end Matrix.IsHermitian

namespace RandomMatrix

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The normalized trace of the Green function of `H`, the average of its diagonal entries. It is the
Stieltjes transform of the empirical spectral measure if `H` is Hermitian and `z` is not real. It is
`0` if the index type is empty. -/
@[blueprint "def:green-trace"
  (title := /-- Normalized trace of the Green function -/)
  (statement := /-- For an $N\times N$ matrix $H$ and $z\in\mathbb C$, $g(z)=\frac1N\operatorname{tr}G(z)$, with the Green function $G$ of \cref{def:green-function}. -/)]
noncomputable def greenTrace (H : Matrix n n ℂ) (z : ℂ) : ℂ :=
  (Fintype.card n : ℂ)⁻¹ * (greenFunction H z).trace

/-- The normalized trace of the Green function is the Stieltjes transform of the empirical spectral
measure. -/
-- leanbrowse: supporting = normalized trace as a stieltjes transform
@[blueprint "lem:green-trace-stieltjes"
  (title := /-- The normalized trace as a Stieltjes transform -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z\ne0$, then $g(z)$ from \cref{def:green-trace} is the Stieltjes transform of $\mu_H$ from \cref{def:empirical-spectral-measure} at $z$. -/)
  (proof := /-- This is \cref{thm:empirical-stieltjes}. -/)
  (latexEnv := "lemma")]
theorem greenTrace_eq_resolventTransform {H : Matrix n n ℂ} (hH : H.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) : greenTrace H z = resolventTransform hH.empiricalSpectralMeasure z :=
  (hH.resolventTransform_empiricalSpectralMeasure (hH.isUnit_sub_smul_one hz)).symm

end RandomMatrix

end

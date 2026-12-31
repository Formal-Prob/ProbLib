/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.Probability.Gaussian.WignerMatrix

import Architect

/-!
# Concentration of one ordered eigenvalue

An ordered eigenvalue is a Lipschitz function of a Hermitian matrix with constant `1` for the
Hilbert–Schmidt norm. For a deformed Gaussian Hermitian matrix it is therefore sub-Gaussian.

## Main statements

* `ProbabilityTheory.IsGaussianHermitian.measureReal_lt_abs_sortedEigenvalues_sub_le`: the tail bound.

## Tags

random matrix, eigenvalue, concentration, sub-Gaussian
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace ProbabilityTheory.IsGaussianHermitian

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : Ω → Matrix n n ℂ} {s : Matrix n n ℝ} {t D : Matrix n n ℂ}

/-- **Concentration of one ordered eigenvalue** of `D + X`, for a fixed Hermitian matrix `D` and a
Gaussian Hermitian matrix `X`. The dimension enters only through the parameters of `X`. -/
@[blueprint "thm:sorted-eigenvalue-concentration"
  (title := /-- Concentration of one ordered eigenvalue -/)
  (statement := /-- Let $X$ have parameters $(s,t)$ as in \cref{def:gaussian-hermitian}, with $|s_{ij}|+|t_{ij}|\le\sigma$ for all $i,j$, let $D$ be Hermitian and let $\lambda_k$ be from \cref{def:sorted-eigenvalues}. Then $\mathbb P(|\lambda_k(D+X)-\mathbb E\lambda_k(D+X)|>\rho)\le2\exp(-\frac{\rho^2}{2\sigma})$ for $\rho\ge0$. -/)
  (proof := /-- By \cref{cor:eigenvalue-frobenius,lem:sorted-eigenvalues-hermitian} the map $A\mapsto\lambda_k(D+A)$ is Lipschitz with constant $1$ on Hermitian matrices. Apply \cref{thm:gaussian-hermitian-lipschitz}. -/)
  (latexEnv := "theorem")]
theorem measureReal_lt_abs_sortedEigenvalues_sub_le (h : IsGaussianHermitian X P s t)
    (hD : D.IsHermitian) {σ : ℝ≥0} (hσ : ∀ i j, |s i j| + ‖t i j‖ ≤ σ)
    (k : Fin (Fintype.card n)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    P.real {ω | ρ < |(D + X ω).sortedEigenvalues k - ∫ ω', (D + X ω').sortedEigenvalues k ∂P|} ≤
      2 * Real.exp (-ρ ^ 2 / (2 * σ)) := by
  have := h.isProbabilityMeasure
  have key := (h.variance_le_and_hasSubgaussianMGF_of_lipschitz (K := 1) hσ
    (f := fun A ↦ (D + A).sortedEigenvalues k) fun A B hA hB ↦ by
      rw [(hD.add hA).sortedEigenvalues_eq, (hD.add hB).sortedEigenvalues_eq, NNReal.coe_one,
        one_mul]
      refine Real.abs_le_sqrt (((hD.add hA).sq_eigenvalues₀_sub_le (hD.add hB) k).trans_eq ?_)
      simp).2
  rw [one_pow, mul_one] at key
  set Y := fun ω ↦ (D + X ω).sortedEigenvalues k - ∫ ω', (D + X ω').sortedEigenvalues k ∂P
  calc _ ≤ P.real ({ω | ρ ≤ Y ω} ∪ {ω | ρ ≤ (-Y) ω}) := by
        refine measureReal_mono fun ω hω ↦ ?_
        have hω : ρ < |Y ω| := hω
        exact le_abs.1 hω.le
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by
        rw [two_mul]
        exact add_le_add (key.measure_ge_le hρ) (key.neg.measure_ge_le hρ)

end ProbabilityTheory.IsGaussianHermitian

end

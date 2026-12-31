/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.EigenvalueCount
public import ProbLib.RandomMatrix.Spectral.EmpiricalMeasure

import Architect
import ProbLib.Analysis.Stieltjes.Basic

/-!
# Counting eigenvalues with the Green function

The Green function at `E + i η` controls the spectrum of a Hermitian matrix at scale `η`: the number
of eigenvalues within distance `η` of `E` is at most `2 η Im tr G (E + i η)`.

## Main statements

* `Matrix.IsHermitian.eigenvalueCount_eq_card_mul_measureReal`: the number of eigenvalues in a set
  in terms of the empirical spectral measure.
* `Matrix.IsHermitian.eigenvalueCount_closedBall_le_trace`,
  `Matrix.IsHermitian.eigenvalueCount_closedBall_le_resolventTransform`: the bound for the number of
  eigenvalues in an interval.

## Tags

random matrix, eigenvalue counting function, Stieltjes transform
-/

public section

open MeasureTheory

namespace Matrix.IsHermitian

/-- The number of eigenvalues in a set is the dimension times its empirical spectral measure. -/
@[blueprint "lem:eigenvalue-count-measure"
  (title := /-- Count and empirical spectral measure -/)
  (statement := /-- $\mathcal N_A(s)=N\mu_A(s)$ for every $s\subseteq\mathbb R$, with $\mathcal N_A$ from \cref{def:eigenvalue-count} and $\mu_A$ from \cref{def:empirical-spectral-measure}. -/)
  (proof := /-- \cref{lem:empirical-apply}. For $N=0$ both sides are zero. -/)
  (latexEnv := "lemma")]
theorem eigenvalueCount_eq_card_mul_measureReal {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {A : Matrix n n 𝕜} (hA : A.IsHermitian) (s : Set ℝ) :
    (hA.eigenvalueCount s : ℝ) = Fintype.card n * hA.empiricalSpectralMeasure.real s := by
  classical
  rw [hA.measureReal_empiricalSpectralMeasure, hA.eigenvalueCount_eq_card_filter]
  cases isEmpty_or_nonempty n
  · simp
  · field_simp

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

/-- The number of eigenvalues within distance `η` of `E` is at most `2 N η Im m(E + iη)`, where `m`
is the Stieltjes transform of the empirical spectral measure. -/
@[blueprint "prop:eigenvalue-count-stieltjes"
  (title := /-- Eigenvalues in an interval, Stieltjes transform -/)
  (statement := /-- Let $H$ be a Hermitian $N\times N$ matrix, $\eta>0$ and $m_N(z)=\int\frac{\mu_H(dx)}{x-z}$. Then $\mathcal N_H([E-\eta,E+\eta])\le2N\eta\operatorname{Im}m_N(E+i\eta)$, with $\mathcal N_H$ from \cref{def:eigenvalue-count} and $\mu_H$ from \cref{def:empirical-spectral-measure}. -/)
  (proof := /-- By \cref{lem:eigenvalue-count-measure} and the bound \cref{prop:stieltjes-mass-interval} for the mass of an interval. -/)
  (latexEnv := "proposition")]
theorem eigenvalueCount_closedBall_le_resolventTransform (hH : H.IsHermitian) (E : ℝ) {η : ℝ}
    (hη : 0 < η) :
    (hH.eigenvalueCount (Metric.closedBall E η) : ℝ) ≤
      2 * Fintype.card n * η *
        (resolventTransform hH.empiricalSpectralMeasure (E + η * Complex.I)).im := by
  rw [hH.eigenvalueCount_eq_card_mul_measureReal]
  refine (mul_le_mul_of_nonneg_left (measureReal_closedBall_le_mul_im_resolventTransform E hη)
    (Nat.cast_nonneg _)).trans_eq ?_
  ring

/-- The number of eigenvalues within distance `η` of `E` is at most `2 η Im tr G(E + iη)`. -/
@[blueprint "prop:eigenvalue-count-trace"
  (title := /-- Eigenvalues in an interval, trace of the Green function -/)
  (statement := /-- Let $H$ be Hermitian and $\eta>0$. Then $\mathcal N_H([E-\eta,E+\eta])\le2\eta\operatorname{Im}\operatorname{tr}G(E+i\eta)$, with $\mathcal N_H$ from \cref{def:eigenvalue-count}. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- \cref{prop:eigenvalue-count-stieltjes} and \cref{thm:empirical-stieltjes}. For $N=0$ both sides are zero. -/)
  (latexEnv := "proposition")]
theorem eigenvalueCount_closedBall_le_trace (hH : H.IsHermitian) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    (hH.eigenvalueCount (Metric.closedBall E η) : ℝ) ≤
      2 * η * (greenFunction H (E + η * Complex.I)).trace.im := by
  refine (hH.eigenvalueCount_closedBall_le_resolventTransform E hη).trans_eq ?_
  rw [hH.resolventTransform_empiricalSpectralMeasure
    (hH.isUnit_sub_smul_one (by simpa using hη.ne'))]
  cases isEmpty_or_nonempty n
  · simp [trace]
  · have h : (Fintype.card n : ℂ)⁻¹ = ((Fintype.card n : ℝ)⁻¹ : ℝ) := by simp
    rw [h, Complex.im_ofReal_mul]
    field_simp

end Matrix.IsHermitian

end

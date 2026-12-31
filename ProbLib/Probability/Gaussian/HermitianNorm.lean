/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import ProbLib.Probability.Gaussian.WignerMatrix
public import ProbLib.Probability.StochasticDomination.Basic

import Architect

/-!
# Norms of Gaussian Hermitian matrices with overwhelming probability

The operator norm of a Gaussian Hermitian matrix of dimension `N` with variances of order `1 / N` is
bounded with overwhelming probability, and so are the norms of its blocks, uniformly in the block.

## Main statements

* `ProbabilityTheory.IsGaussianHermitian.overwhelminglyLikely_norm_submatrix_le`: blocks.
* `ProbabilityTheory.IsGaussianHermitian.overwhelminglyLikely_norm_le`: the whole matrix.

## Tags

Gaussian measure, Hermitian matrix, operator norm, random matrix
-/

public section

open Filter MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory.IsGaussianHermitian

variable {I : Type*} {ν : I → Type*} [∀ i, Fintype (ν i)] [∀ i, DecidableEq (ν i)] {Ω : I → Type*}
  [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} {H : ∀ i, Ω i → Matrix (ν i) (ν i) ℂ}
  {s : ∀ i, Matrix (ν i) (ν i) ℝ} {t : ∀ i, Matrix (ν i) (ν i) ℂ}

/-- **Norms of blocks, with overwhelming probability.** Let `H i` be Gaussian Hermitian matrices of
dimension `N i` with `|s| + |t| ≤ C / N i`. Then every block with rows `R i` and columns `S i`
satisfies `‖H_RS‖ ≤ 12 * √(C * (|R| + |S| + N ^ ε) / N)` with overwhelming probability. The index
`i` may contain the sets, so the bound is uniform in them. -/
@[blueprint "thm:gaussian-hermitian-block-norm-overwhelming"
  (title := /-- Norms of blocks with overwhelming probability -/)
  (statement := /-- Let $(H_i)_{i\in I}$ be centred Gaussian Hermitian matrices as in \cref{def:gaussian-hermitian}, of dimension $N_i$ and with $|s_{ab}|+|t_{ab}|\le C/N_i$, let $R_i,S_i$ be sets of indices and $\varepsilon>0$. Then $\|(H_i)_{R_iS_i}\|\le12\sqrt{C(|R_i|+|S_i|+N_i^\varepsilon)/N_i}$ with overwhelming probability, \cref{def:overwhelming}. -/)
  (proof := /-- Take $u=N_i^\varepsilon$ in \cref{thm:gaussian-hermitian-block-norm} and apply \cref{lem:overwhelming-of-exponential}. -/)
  (latexEnv := "theorem")]
theorem overwhelminglyLikely_norm_submatrix_le {C : ℝ≥0} (h : ∀ i, IsGaussianHermitian (H i) (P i)
    (s i) (t i)) (hC : ∀ i a b, |s i a b| + ‖t i a b‖ ≤ C / Fintype.card (ν i))
    {R S : I → Type*} [∀ i, Fintype (R i)] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {r : ∀ i, R i → ν i} {c : ∀ i, S i → ν i} (hr : ∀ i, Function.Injective (r i))
    (hc : ∀ i, Function.Injective (c i)) {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (ν i)) fun i ↦
      {ω | ‖(H i ω).submatrix (r i) (c i)‖ ≤ 12 * √(C / Fintype.card (ν i) *
        (Fintype.card (R i) + Fintype.card (S i) + (Fintype.card (ν i) : ℝ) ^ ε))} := by
  have := fun i ↦ (h i).isProbabilityMeasure
  refine .of_measureReal_le_exp hε (.of_forall fun i ↦ ?_)
  have hσ (a b : ν i) : |s i a b| + ‖t i a b‖ ≤ ((C / Fintype.card (ν i) : ℝ≥0) : ℝ) := by
    push_cast; exact hC i a b
  refine le_trans (le_of_eq ?_) ((h i).measureReal_lt_norm_submatrix_le hσ (hr i) (hc i)
    (u := (Fintype.card (ν i) : ℝ) ^ ε) (by positivity))
  congr 1
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  push_cast
  rfl

/-- **The norm is bounded with overwhelming probability**: `‖H‖ ≤ 21 * √C` if `|s| + |t| ≤ C / N`.
For the GUE `C = 1`, for the GOE `C = 2`. -/
@[blueprint "cor:gaussian-hermitian-norm-overwhelming"
  (title := /-- The norm is bounded -/)
  (statement := /-- Let $(H_i)_{i\in I}$ be centred Gaussian Hermitian matrices as in \cref{def:gaussian-hermitian}, of dimension $N_i$ and with $|s_{ab}|+|t_{ab}|\le C/N_i$. Then $\|H_i\|\le21\sqrt C$ with overwhelming probability, \cref{def:overwhelming}. -/)
  (proof := /-- Take all indices and $\varepsilon=1$ in \cref{thm:gaussian-hermitian-block-norm-overwhelming}. -/)
  (latexEnv := "corollary")]
theorem overwhelminglyLikely_norm_le {C : ℝ≥0} (h : ∀ i, IsGaussianHermitian (H i) (P i)
    (s i) (t i)) (hC : ∀ i a b, |s i a b| + ‖t i a b‖ ≤ C / Fintype.card (ν i)) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (ν i)) fun i ↦ {ω | ‖H i ω‖ ≤ 21 * √C} := by
  have hb := overwhelminglyLikely_norm_submatrix_le h hC (r := fun i ↦ id) (c := fun i ↦ id)
    (fun i ↦ Function.injective_id) (fun i ↦ Function.injective_id) one_pos
  refine hb.mono_eventually ?_
  filter_upwards [eventually_le_size (fun i ↦ Fintype.card (ν i)) 1] with i hi ω hω
  have hN : (0 : ℝ) < Fintype.card (ν i) := by linarith
  refine le_trans (Set.mem_ofPred_eq ▸ hω : ‖H i ω‖ ≤ _) ?_
  rw [Real.rpow_one]
  have e : (C / Fintype.card (ν i) * (Fintype.card (ν i) + Fintype.card (ν i) +
      Fintype.card (ν i)) : ℝ) = 3 * C := by field_simp; ring
  rw [e, Real.sqrt_mul (by norm_num)]
  have h3 : √3 ≤ 7 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  nlinarith [Real.sqrt_nonneg (C : ℝ)]

end ProbabilityTheory.IsGaussianHermitian

end

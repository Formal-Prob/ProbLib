/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Probability.Moments.SubGaussian

import Architect
import ProbLib.Probability.Concentration.MatrixNet

/-!
# Norms of matrices with independent sub-Gaussian rows or entries

For a real `m × n` matrix with independent rows and common sub-Gaussian proxy `c` in every
unit direction, we bound the operator norm by `8 * √(c * (m + n + u))` except on an event of
probability at most `exp (-u)` for `u ≥ 0`. The rows may have different laws and dependent entries.
For independent entries the bound also covers complex matrices, with `2 * (m + n)` in place of
`m + n`.

## Main statements

* `RandomMatrix.measureReal_lt_l2_opNorm_le_of_iIndepFun_row`: independent rows.
* `RandomMatrix.measureReal_lt_l2_opNorm_le_of_iIndepFun`: independent real or complex entries.

## References

* [R. Vershynin, *High-Dimensional Probability*][vershynin2018], §4.4

## Tags

random matrix, operator norm, sub-Gaussian
-/

public section

open Finset Matrix MeasureTheory Module ProbabilityTheory Real
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace RandomMatrix

variable {Ω m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {c : ℝ≥0}

/-- The squares of the coordinates of a unit vector add up to one. -/
private theorem sum_nnNorm_sq_eq_one {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] {x : EuclideanSpace 𝕜 ι}
    (hx : ‖x‖ = 1) : ∑ i, ‖x i‖₊ ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq x
  rw [hx, one_pow] at h
  rw [← NNReal.coe_inj]
  push_cast
  exact h.symm

/-- Mathlib's `HasSubgaussianMGF.const_mul` with the variance proxy written as a product. -/
private theorem hasSubgaussianMGF_const_mul {X : Ω → ℝ} (h : HasSubgaussianMGF X c P) (r : ℝ) :
    HasSubgaussianMGF (fun ω ↦ r * X ω) (‖r‖₊ ^ 2 * c) P := by
  convert h.const_mul r using 1
  rw [← NNReal.coe_inj]
  push_cast
  rw [norm_eq_abs, sq_abs]
  rfl

/-- **Norm of a matrix with independent sub-Gaussian rows.** Let the rows of the real `m × n` matrix
`A` be independent, and let their scalar products with unit vectors be sub-Gaussian with variance
proxy `c`. Then `‖A‖ ≤ 8 * √(c * (|m| + |n| + u))` outside an event of probability at most
`exp (-u)` for `u ≥ 0`. -/
@[blueprint "thm:norm-subgaussian-rows"
  (title := /-- Norm of a matrix with independent sub-Gaussian rows -/)
  (statement := /-- Let $A$ be a random real $m\times n$ matrix with independent rows $a_1,\dots,a_m$, such that $\langle a_i,y\rangle$ is sub-Gaussian with variance proxy $c$ for every $i$ and every unit vector $y$. Then $\mathbb P\bigl(\|A\|>8\sqrt{c(m+n+u)}\bigr)\le e^{-u}$ for every $u\ge0$. -/)
  (proof := /-- For unit vectors $x,y$ the form $\langle x,Ay\rangle=\sum_ix_i\langle a_i,y\rangle$ is a sum of independent variables, and it is sub-Gaussian with variance proxy $\sum_ix_i^2c=c$. Apply \cref{thm:subgaussian-matrix-norm-rclike}. -/)
  (latexEnv := "theorem")]
theorem measureReal_lt_l2_opNorm_le_of_iIndepFun_row {A : Ω → Matrix m n ℝ}
    (hA : iIndepFun (fun i ω ↦ A ω i) P)
    (hc : ∀ i (y : EuclideanSpace ℝ n), ‖y‖ = 1 → HasSubgaussianMGF (fun ω ↦ A ω i ⬝ᵥ y) c P)
    {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | 8 * √(c * (Fintype.card m + Fintype.card n + u)) < ‖A ω‖} ≤ exp (-u) := by
  have := hA.isProbabilityMeasure
  have h := measureReal_lt_l2_opNorm_le_of_hasSubgaussianMGF (P := P) (M := A) (v := c)
    (fun x y hx hy ↦ ?_) hu
  · simpa using h
  have h1 := HasSubgaussianMGF.sum_of_iIndepFun (s := univ)
    (hA.comp (fun i r ↦ x i * (r ⬝ᵥ y)) fun i ↦ by unfold dotProduct; fun_prop)
    fun i _ ↦ hasSubgaussianMGF_const_mul (hc i y hy) (x i)
  convert h1 using 1
  · ext ω
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mulVec, mul_comm]
  · rw [← sum_mul, sum_nnNorm_sq_eq_one hx, one_mul]

/-- **Norm of a matrix with independent sub-Gaussian entries**, real or complex. The hypothesis says
that `Re (w * A i j)` is sub-Gaussian with variance proxy `c` for all scalars `w` of modulus one.
Then `‖A‖ ≤ 8 * √(c * (d * (|m| + |n|) + u))` for `u ≥ 0` outside an event of probability at most
`exp (-u)`, where `d` is the real dimension of the scalars. The entries need not have the same law. -/
@[blueprint "thm:norm-subgaussian-entries"
  (title := /-- Norm of a matrix with independent sub-Gaussian entries -/)
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, and $d=\dim_{\mathbb R}\mathbb K$. Let $A$ be a random $m\times n$ matrix over $\mathbb K$ with independent entries, such that $\operatorname{Re}(wa_{ij})$ is sub-Gaussian with variance proxy $c$ for all $i,j$ and all $w\in\mathbb K$ with $|w|=1$. Then $\mathbb P\bigl(\|A\|>8\sqrt{c(d(m+n)+u)}\bigr)\le e^{-u}$ for every $u\ge0$. -/)
  (proof := /-- For unit vectors $x,y$ the form $\operatorname{Re}\langle x,Ay\rangle=\sum_{i,j}\operatorname{Re}(\bar x_iy_ja_{ij})$ is a sum of independent variables. It is sub-Gaussian with variance proxy $\sum_{i,j}|x_i|^2|y_j|^2c=c$. Apply \cref{thm:subgaussian-matrix-norm-rclike}. -/)
  (latexEnv := "theorem")]
theorem measureReal_lt_l2_opNorm_le_of_iIndepFun {𝕜 : Type*} [RCLike 𝕜] {A : Ω → Matrix m n 𝕜}
    (hA : iIndepFun (fun (p : m × n) ω ↦ A ω p.1 p.2) P)
    (hc : ∀ i j (w : 𝕜), ‖w‖ = 1 → HasSubgaussianMGF (fun ω ↦ RCLike.re (w * A ω i j)) c P)
    {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | 8 * √(c * (finrank ℝ 𝕜 * (Fintype.card m + Fintype.card n) + u)) < ‖A ω‖} ≤
      exp (-u) := by
  have := hA.isProbabilityMeasure
  refine measureReal_lt_l2_opNorm_le_of_hasSubgaussianMGF (fun x y hx hy ↦ ?_) hu
  -- the hypothesis for an arbitrary scalar
  have h0 (i : m) (j : n) (z : 𝕜) :
      HasSubgaussianMGF (fun ω ↦ RCLike.re (z * A ω i j)) (‖z‖₊ ^ 2 * c) P := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    have hz' : (‖z‖ : 𝕜) ≠ 0 := by simpa using hz
    have h1 := hasSubgaussianMGF_const_mul (hc i j ((‖z‖ : 𝕜)⁻¹ * z) (by simp [hz])) ‖z‖
    convert h1 using 1
    · ext ω
      rw [← RCLike.re_ofReal_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hz', one_mul]
    · rw [nnNorm_norm]
  have h1 := HasSubgaussianMGF.sum_of_iIndepFun (s := univ)
    (hA.comp (fun p z ↦ RCLike.re (conj (x p.1) * y p.2 * z)) fun p ↦ by fun_prop)
    fun p _ ↦ h0 p.1 p.2 (conj (x p.1) * y p.2)
  convert h1 using 1
  · ext ω
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mulVec, ofLp_toLpLin,
      Pi.star_apply, RCLike.star_def, sum_mul, map_sum, Fintype.sum_prod_type,
      Function.comp_apply]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by congr 1; ring
  · rw [← sum_mul, Fintype.sum_prod_type]
    simp only [nnNorm_mul, mul_pow, RCLike.nnNorm_conj, ← mul_sum, sum_nnNorm_sq_eq_one hy,
      mul_one, sum_nnNorm_sq_eq_one hx, one_mul]

end RandomMatrix

end

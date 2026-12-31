/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import ProbLib.RandomMatrix.Model.GaussianSingularValues

import Architect
import ProbLib.LinearAlgebra.SingularValues
import ProbLib.RandomMatrix.Model.SubGaussianCovariance

/-!
# Singular values of Gaussian and sub-Gaussian matrices

For `t ≥ 0` the bounds hold simultaneously for labels `k < n` of a real `m × n` matrix.

## Main results

* `RandomMatrix.measureReal_exists_singularValues_gaussian_le`: for independent standard Gaussian
  entries, `√m - √n - t < σ k < √m + √n + t` except with probability at most `2 * exp (-t² / 2)`.
* `RandomMatrix.measureReal_exists_lt_abs_singularValues_sub_le`: for independent isotropic sub-Gaussian
  rows of proxy `c`, `|σ k - √m| ≤ 43 * c * (√n + t)` except with probability at most `exp (-t²)`.

## Tags

random matrix, singular value, Gaussian matrix, sub-Gaussian
-/

public section

open Matrix MeasureTheory Module ProbabilityTheory
open scoped Matrix.Norms.L2Operator NNReal

namespace RandomMatrix

variable {m n Ω : Type*} [Fintype m] [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω}

/-- If `a * ‖x‖ ≤ ‖A x‖` for all `x`, then all singular values of `A` with a label below `|n|` are at
least `a`. -/
@[blueprint "lem:all-singular-lower"
  (title := /-- Uniform lower bounds on every label -/)
  (statement := /-- If $\|Ax\|\ge a\|x\|$ for every $x$, then $\sigma_k(A)\ge a$ for each $k$ below the number of columns. -/)
  (proof := /-- Use \cref{lem:last-singular-value-iff} and monotonicity. -/)
  (latexEnv := "lemma")]
private lemma le_singularValues_of_forall {A : Matrix m n ℝ} {a : ℝ}
    (h : ∀ x, a * ‖x‖ ≤ ‖toEuclideanLin A x‖) {k : ℕ} (hk : k < Fintype.card n) :
    a ≤ (toEuclideanLin A).singularValues k := by
  have : Nonempty n := Fintype.card_pos_iff.1 (by lia)
  refine ((toEuclideanLin A).le_singularValues_finrank_sub_one_iff.2 h).trans
    ((toEuclideanLin A).singularValues_antitone ?_)
  rw [finrank_euclideanSpace]
  lia

/-- **Singular values of a Gaussian matrix.** Let `G` be an `m × n` matrix with independent standard
Gaussian entries and `t ≥ 0`. Outside an event of probability at most `2 * exp (-t² / 2)`, all singular values
with a label below `|n|` are between `√m - √n - t` and `√m + √n + t`. For empty `n` there is no such
label. -/
@[blueprint "cor:gaussian-singular-values"
  (title := /-- The singular values of a Gaussian matrix -/)
  (statement := /-- Let $G$ be a real $m\times n$ matrix with independent standard Gaussian entries and singular values $\sigma_0\ge\dots\ge\sigma_{n-1}$. For $t\ge0$, the inequalities $\sqrt m-\sqrt n-t<\sigma_k<\sqrt m+\sqrt n+t$ hold for all $k<n$, outside an event of probability at most $2e^{-t^2/2}$. -/)
  (proof := /-- With no columns the event is empty. Otherwise use monotonicity and \cref{lem:singular-values-le-norm} to reduce to the last label and operator norm. Add the bounds of \cref{thm:gaussian-matrix-norm-tail,thm:gaussian-smallest-singular-tail}. -/)
  (latexEnv := "corollary")]
theorem measureReal_exists_singularValues_gaussian_le {G : Ω → Matrix m n ℝ}
    (hG : ∀ i j, HasLaw (fun ω ↦ G ω i j) (gaussianReal 0 1) P)
    (hi : iIndepFun (fun (p : m × n) ω ↦ G ω p.1 p.2) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ¬∀ k < Fintype.card n,
      √(Fintype.card m) - √(Fintype.card n) - t < (toEuclideanLin (G ω)).singularValues k ∧
      (toEuclideanLin (G ω)).singularValues k < √(Fintype.card m) + √(Fintype.card n) + t} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  have := hi.isProbabilityMeasure
  rcases isEmpty_or_nonempty n with hn | hn
  · simp only [Fintype.card_eq_zero, not_lt_zero, IsEmpty.forall_iff, implies_true,
      not_true_eq_false, Set.ofPred_false, measureReal_empty]
    positivity
  rw [two_mul]
  refine (measureReal_mono fun ω hω ↦ ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_singularValues_gaussian_le_le hG hi ht)
      (measureReal_norm_gaussian_ge_le hG hi ht)))
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  contrapose! hω
  intro k hk
  have h := (toEuclideanLin (G ω)).singularValues_antitone
  exact ⟨hω.1.trans_le (h (Nat.le_sub_one_of_lt hk)),
    lt_of_le_of_lt ((toEuclideanLin (G ω)).singularValues_le_norm k) hω.2⟩

/-- **Singular values of a sub-Gaussian matrix.** Let `A` be an `m × n` matrix with independent
isotropic rows that are sub-Gaussian with variance proxy `c`, and `t ≥ 0`. Outside an event of
probability at most `exp (-t²)`, all singular values with a label below `|n|` are within
`43 * c * (√n + t)` of `√m`. -/
@[blueprint "cor:subgaussian-singular-values"
  (title := /-- The singular values of a sub-Gaussian matrix -/)
  (statement := /-- Let $A$ be a random real $m\times n$ matrix with independent rows $a_1,\dots,a_m$ such that $\mathbb E\,a_{ij}a_{ik}=\delta_{jk}$ and $\langle a_i,y\rangle$ is sub-Gaussian with variance proxy $c$ for every $i$ and every unit vector $y$. For $t\ge0$, all singular values satisfy $|\sigma_k-\sqrt m|\le43c(\sqrt n+t)$, $k<n$, outside an event of probability at most $e^{-t^2}$. -/)
  (proof := /-- \Cref{cor:isotropic-singular-values} bounds $\|Ax\|$ for all $x$ from both sides. Use \cref{lem:all-singular-lower,lem:singular-values-le-norm}. -/)
  (latexEnv := "corollary")]
theorem measureReal_exists_lt_abs_singularValues_sub_le {A : Ω → Matrix m n ℝ} {c : ℝ≥0}
    (hA : iIndepFun (fun i ω ↦ A ω i) P)
    (hc : ∀ i (y : EuclideanSpace ℝ n), ‖y‖ = 1 → HasSubgaussianMGF (fun ω ↦ A ω i ⬝ᵥ y) c P)
    (hI : ∀ i j k, ∫ ω, A ω i j * A ω i k ∂P = (1 : Matrix n n ℝ) j k) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∃ k < Fintype.card n, 43 * c * (√(Fintype.card n) + t) <
      |(toEuclideanLin (A ω)).singularValues k - √(Fintype.card m)|} ≤ Real.exp (-t ^ 2) := by
  have := hA.isProbabilityMeasure
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_exists_lt_abs_norm_sub_le hA hc hI ht)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  contrapose! hω
  intro k hk
  have h1 : (toEuclideanLin (A ω)).singularValues k ≤
      √(Fintype.card m) + 43 * c * (√(Fintype.card n) + t) :=
    ((toEuclideanLin (A ω)).singularValues_le_norm k).trans
      (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ (hω x).2)
  have h2 := le_singularValues_of_forall (fun x ↦ (hω x).1) hk
  exact abs_le.2 ⟨by linarith, by linarith⟩

end RandomMatrix

end

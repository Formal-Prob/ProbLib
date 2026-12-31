/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.Model.GaussianEnsemble

import Architect

/-!
# Principal submatrices of the Gaussian ensembles

A principal submatrix of a GUE or a GOE matrix is, after scaling, a matrix of the same ensemble in the
smaller dimension.

## Main statements

* `RandomMatrix.IsGUE.sqrt_smul_submatrix`, `RandomMatrix.IsGOE.sqrt_smul_submatrix`,
  `RandomMatrix.IsGaussianEnsemble.sqrt_smul_submatrix`: the ensembles.
* `RandomMatrix.IsGaussianEnsemble.submatrix_equiv`: a change of the index set.

## Tags

random matrix, Gaussian ensemble, submatrix
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace RandomMatrix

variable {m n Ω : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {H : Ω → Matrix m m ℂ} {s : Matrix m m ℝ}
  {t : Matrix m m ℂ} {e : n → m}

/-- The scaling of the variances. -/
@[blueprint "lem:submatrix-variance-scaling"
  (title := /-- Scaling of the variances -/)
  (statement := /-- If $M\ne0$, then $\sqrt{M/N}^2\cdot\frac1M=\frac1N$. -/)
  (proof := /-- Clear. -/)
  (latexEnv := "lemma")]
private theorem sq_sqrt_div_mul_inv {M : ℕ} (hM : 0 < M) (N : ℕ) :
    √(M / N) ^ 2 * (M : ℝ)⁻¹ = (N : ℝ)⁻¹ := by
  have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [Real.sq_sqrt (by positivity)]
  field_simp

/-- A principal submatrix of a GUE matrix, scaled by the square root of the quotient of the
dimensions, is a GUE matrix. -/
@[blueprint "lem:gue-submatrix"
  (title := /-- Principal submatrices of a GUE matrix -/)
  (statement := /-- Let $U$ be a GUE matrix of dimension $M$, \cref{def:gue}, and $e$ an injection from a set of $N$ indices. Then $\sqrt{M/N}\,(U_{e(i)e(j)})_{ij}$ is a GUE matrix of dimension $N$. -/)
  (proof := /-- By \cref{lem:gaussian-hermitian-submatrix} it is Gaussian, with $s=\frac MN\cdot\frac1M$ and $t=0$, \cref{lem:submatrix-variance-scaling,lem:gaussian-hermitian-smul}. -/)
  (latexEnv := "lemma")]
theorem IsGUE.sqrt_smul_submatrix (h : IsGUE H P) (he : Function.Injective e) :
    IsGUE (fun ω ↦ √(Fintype.card m / Fintype.card n) • (H ω).submatrix e e) P where
  toIsGaussianHermitian := by
    have h₁ := (h.toIsGaussianHermitian.submatrix he).smul √(Fintype.card m / Fintype.card n)
    convert h₁ using 1
    · ext i j
      exact (sq_sqrt_div_mul_inv (Fintype.card_pos_iff.2 ⟨e i⟩) _).symm
    · ext i j; simp

/-- A principal submatrix of a GOE matrix, scaled by the square root of the quotient of the
dimensions, is a GOE matrix. -/
@[blueprint "lem:goe-submatrix"
  (title := /-- Principal submatrices of a GOE matrix -/)
  (statement := /-- Let $U$ be a GOE matrix of dimension $M$, \cref{def:goe}, and $e$ an injection from a set of $N$ indices. Then $\sqrt{M/N}\,(U_{e(i)e(j)})_{ij}$ is a GOE matrix of dimension $N$. -/)
  (proof := /-- By \cref{lem:gaussian-hermitian-submatrix} it is Gaussian, with $s=t=\frac MN\cdot\frac1M$, \cref{lem:submatrix-variance-scaling,lem:gaussian-hermitian-smul}, and it is real. -/)
  (latexEnv := "lemma")]
theorem IsGOE.sqrt_smul_submatrix (h : IsGOE H P) (he : Function.Injective e) :
    IsGOE (fun ω ↦ √(Fintype.card m / Fintype.card n) • (H ω).submatrix e e) P where
  toIsGaussianHermitian := by
    have h₁ := (h.toIsGaussianHermitian.submatrix he).smul √(Fintype.card m / Fintype.card n)
    convert h₁ using 1
    · ext i j
      exact (sq_sqrt_div_mul_inv (Fintype.card_pos_iff.2 ⟨e i⟩) _).symm
    · ext i j
      simp only [of_apply, Matrix.smul_apply, submatrix_apply, Complex.real_smul,
        ← Complex.ofReal_mul, sq_sqrt_div_mul_inv (Fintype.card_pos_iff.2 ⟨e i⟩)]
  im_eq_zero ω i j := by simp [h.im_eq_zero]

/-- A principal submatrix of a matrix from the ensemble with parameter `β`, scaled by the square root of the
quotient of the dimensions, belongs to the ensemble with parameter `β`. -/
@[blueprint "lem:gaussian-ensemble-submatrix"
  (title := /-- Principal submatrices of a Gaussian ensemble -/)
  (statement := /-- Let $U$ be a matrix of dimension $M$ from the Gaussian ensemble with parameter $\beta$, \cref{def:gaussian-ensemble-beta}, and $e$ an injection from a set of $N$ indices. Then $\sqrt{M/N}\,(U_{e(i)e(j)})_{ij}$ belongs to the ensemble of dimension $N$ with parameter $\beta$. -/)
  (proof := /-- \cref{lem:gue-submatrix,lem:goe-submatrix}. -/)
  (latexEnv := "lemma")]
theorem IsGaussianEnsemble.sqrt_smul_submatrix {β : ℝ} (h : IsGaussianEnsemble H P β)
    (he : Function.Injective e) :
    IsGaussianEnsemble (fun ω ↦ √(Fintype.card m / Fintype.card n) • (H ω).submatrix e e) P β :=
  h.imp (fun h ↦ ⟨h.1, h.2.sqrt_smul_submatrix he⟩) fun h ↦ ⟨h.1, h.2.sqrt_smul_submatrix he⟩

/-- The Gaussian ensembles do not depend on the names of the indices. -/
-- leanbrowse: supporting = reindexing
@[blueprint "lem:gaussian-ensemble-reindex"
  (title := /-- Renaming the indices of a Gaussian ensemble -/)
  (statement := /-- Let $U$ belong to the Gaussian ensemble with parameter $\beta$, \cref{def:gaussian-ensemble-beta}, and let $e$ be a bijection onto its index set. Then $(U_{e(i)e(j)})_{i,j}$ belongs to the ensemble with parameter $\beta$. -/)
  (proof := /-- This is \cref{lem:gaussian-ensemble-submatrix} for a submatrix of full size. -/)
  (latexEnv := "lemma")]
theorem IsGaussianEnsemble.submatrix_equiv {β : ℝ} (h : IsGaussianEnsemble H P β) (e : n ≃ m) :
    IsGaussianEnsemble (fun ω ↦ (H ω).submatrix e e) P β := by
  have h₁ := h.sqrt_smul_submatrix e.injective
  have hc (ω : Ω) : √((Fintype.card m : ℝ) / Fintype.card n) • (H ω).submatrix e e =
      (H ω).submatrix e e := by
    rcases isEmpty_or_nonempty n with hn | hn
    · exact Subsingleton.elim _ _
    · rw [← Fintype.card_congr e, div_self (by simp), Real.sqrt_one, one_smul]
  simpa only [hc] using h₁

end RandomMatrix

end

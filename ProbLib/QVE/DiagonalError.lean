/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import ProbLib.LinearAlgebra.Resolvent.Minor
public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.QVE.Defs

import Architect
import ProbLib.LinearAlgebra.Resolvent.Measurable
import ProbLib.LinearAlgebra.Resolvent.Schur

/-!
# The equation for the diagonal of a Green function

Let `A` be a Hermitian matrix, `s` a matrix with non-negative entries and `a` a real vector. The diagonal
entries `G i i` of the Green function of `A` satisfy the quadratic vector equation for the kernel of `s`
with shift `a` up to an error `QVE.diagonalError s a A z i`. This is an identity, without any
probability. If `A + diag a` is a random matrix of Wigner type with variance matrix `s`, the error is small;
the global law and the local law bound it in different ways. For a matrix of Wigner type the shift is `0`.

## Main definitions

* `QVE.diagonalError`: the error in the equation.

## Main statements

* `QVE.isPerturbedSolution_greenFunction`: the perturbed equation.
* `QVE.diagonalError_eq`: Schur's formula for the error.
* `QVE.measurable_diagonalError`: measurability for a random matrix.

## Tags

Green function, quadratic vector equation, Schur complement
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory

namespace QVE

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {s : Matrix n n ℝ} {a : n → ℝ} {z : ℂ}

/-- The error with which the diagonal of the Green function solves the quadratic vector equation for the
variance matrix `s` and the shift `a`. If `G i i = 0`, which does not happen for Hermitian `A` and
`Im z ≠ 0`, the term `(G i i)⁻¹` is `0`. -/
@[blueprint "def:diagonal-error"
  (title := /-- Error in the equation for the diagonal -/)
  (statement := /-- For a real matrix $s$, a real vector $a$, a complex matrix $A$ and $G=(A-z)^{-1}$ put $d_i=-\frac1{G_{ii}}-z-a_i-\sum_js_{ij}G_{jj}$. The vector $a$ is the shift. It is $0$ unless it is mentioned. -/)]
noncomputable def diagonalError (s : Matrix n n ℝ) (a : n → ℝ) (A : Matrix n n ℂ) (z : ℂ)
    (i : n) : ℂ :=
  -(greenFunction A z i i)⁻¹ - z - a i - ∑ j, s i j * greenFunction A z j j

/-- The diagonal of the Green function of a Hermitian matrix solves the perturbed quadratic vector
equation with the error `diagonalError`, for every shift. -/
@[blueprint "lem:green-diagonal-perturbed"
  (title := /-- Perturbed equation for the diagonal -/)
  (statement := /-- Let $s$ have non-negative entries, $A$ be Hermitian and $\operatorname{Im}z>0$. Then $(G_{ii})_i$ solves the perturbed equation of \cref{def:qve-perturbed} for the kernel of $s$ and the shift $a$, with the error $d$ of \cref{def:diagonal-error}. -/)
  (proof := /-- The entries $G_{ii}$ are bounded by $1/\operatorname{Im}z$ and do not vanish. The rest is the definition of $d$. -/)
  (latexEnv := "lemma")]
theorem isPerturbedSolution_greenFunction [MeasurableSpace n] [DiscreteMeasurableSpace n]
    (hs : ∀ i j, 0 ≤ s i j) {A : Matrix n n ℂ} (hA : A.IsHermitian) (hz : 0 < z.im) :
    IsPerturbedSolution s.toKernel a z (diagonalError s a A z)
      fun i ↦ greenFunction A z i i where
  measurable := .of_discrete
  bounded := ⟨|z.im|⁻¹, fun i ↦ hA.norm_greenFunction_apply_le hz.ne' i i⟩
  ne_zero i := by
    simpa using hA.greenMinor_apply_self_ne_zero hz.ne' (notMem_empty i)
  neg_inv_eq i := by
    simp only [integral_toKernel hs, diagonalError, Complex.real_smul]
    ring

/-- Schur's formula for the error. -/
@[blueprint "lem:diagonal-error-schur"
  (title := /-- Decomposition of the error -/)
  (statement := /-- For Hermitian $A$ and $\operatorname{Im}z\ne0$ the error of \cref{def:diagonal-error} is $d_i=-(A_{ii}+a_i)+\Bigl(\sum_{k,l}A_{ik}G^{(i)}_{kl}A_{li}-\sum_ks_{ik}G^{(i)}_{kk}\Bigr)+\sum_ks_{ik}\bigl(G^{(i)}_{kk}-G_{kk}\bigr)$, where $G^{(i)}$ is the Green function of the minor without the index $i$. -/)
  (proof := /-- Schur's formula for $1/G_{ii}$. -/)
  (latexEnv := "lemma")]
theorem diagonalError_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) (hz : z.im ≠ 0) (i : n) :
    diagonalError s a A z i = -(A i i + a i) +
      (∑ k, ∑ l, A i k * greenMinor A {i} z k l * A l i - ∑ k, s i k * greenMinor A {i} z k k) +
      (∑ k, s i k * greenMinor A {i} z k k - ∑ k, s i k * greenFunction A z k k) := by
  rw [diagonalError, hA.inv_greenFunction_apply_self hz]
  ring

/-- The error is a random variable. -/
@[blueprint "lem:diagonal-error-measurable"
  (title := /-- Measurability of the error -/)
  (statement := /-- If $H$ is a measurable random matrix then the error of \cref{def:diagonal-error} is measurable. -/)
  (proof := /-- The Green function is a measurable function of the matrix. -/)
  (latexEnv := "lemma")]
theorem measurable_diagonalError [MeasurableSpace Ω] {H : Ω → Matrix n n ℂ}
    (hH : Measurable H) (s : Matrix n n ℝ) (a : n → ℝ) (z : ℂ) (i : n) :
    Measurable fun ω ↦ diagonalError s a (H ω) z i := by
  have h (j : n) : Measurable fun ω ↦ greenFunction (H ω) z j j := by
    simpa using (hH.greenMinor measurable_const ∅).eval_matrix (i := j) (j := j)
  unfold diagonalError
  fun_prop

end QVE

end

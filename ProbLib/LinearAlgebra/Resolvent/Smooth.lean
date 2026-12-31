/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import ProbLib.LinearAlgebra.Resolvent.Basic

import Architect
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smoothness of the Green function

## Main statements

* `Matrix.IsHermitian.contDiffAt_greenFunction_apply`: the entries of the Green function are smooth
  functions of the matrix at Hermitian matrices, in the real sense.

## Implementation notes

The statement uses the norm with the largest entry; all norms on matrices are equivalent.

## Tags

Green function, resolvent, smooth function
-/

public section

open scoped Matrix.Norms.Elementwise

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {z : ℂ} {r : WithTop ℕ∞}

/-- Determinants of smooth families of matrices are smooth. -/
@[blueprint "lem:determinant-smooth"
  (title := /-- Determinants of smooth families -/)
  (statement := /-- If the entries of $F(B)$ are $r$ times continuously differentiable over $\mathbb R$ in $B$, then so is $\det F(B)$. -/)
  (proof := /-- The determinant is a polynomial in the entries. -/)
  (latexEnv := "lemma")]
private theorem contDiff_det {F : Matrix n n ℂ → Matrix n n ℂ}
    (hF : ∀ i j, ContDiff ℝ r fun B ↦ F B i j) : ContDiff ℝ r fun B ↦ (F B).det := by
  simp only [det_apply]
  exact ContDiff.sum fun σ _ ↦ (contDiff_prod fun i _ ↦ hF _ _).const_smul _

/-- The Green function is a smooth function of the matrix at Hermitian matrices. -/
-- leanbrowse: supporting = smoothness of the green function
@[blueprint "lem:green-smooth"
  (title := /-- The Green function is smooth -/)
  (statement := /-- Let $A$ be Hermitian and $\operatorname{Im}z\ne0$. The entries of the Green function, \cref{def:green-function}, are smooth functions over $\mathbb R$ at $A$. -/)
  (proof := /-- Cramer's rule, \cref{lem:determinant-smooth,lem:green-unit}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.contDiffAt_greenFunction_apply (hA : A.IsHermitian) (hz : z.im ≠ 0) (i j : n) :
    ContDiffAt ℝ r (fun B ↦ greenFunction B z i j) A := by
  have h0 (i j : n) : ContDiff ℝ r fun B : Matrix n n ℂ ↦ (B - z • (1 : Matrix n n ℂ)) i j :=
    (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.sub contDiff_const
  have hd : (A - z • (1 : Matrix n n ℂ)).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).1 (hA.isUnit_sub_smul_one hz)).ne_zero
  have h1 : ContDiff ℝ r fun B : Matrix n n ℂ ↦ (B - z • (1 : Matrix n n ℂ)).adjugate i j := by
    simp only [adjugate_apply]
    refine contDiff_det fun a b ↦ ?_
    by_cases h : a = j
    · subst h
      simp only [updateRow_self]
      exact contDiff_const
    · simp only [updateRow_ne h]
      exact h0 a b
  have h2 : (fun B ↦ greenFunction B z i j) = fun B : Matrix n n ℂ ↦
      ((B - z • (1 : Matrix n n ℂ)).det)⁻¹ * (B - z • (1 : Matrix n n ℂ)).adjugate i j := by
    funext B
    rw [greenFunction, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [h2]
  exact ((contDiff_det h0).contDiffAt.inv hd).mul h1.contDiffAt

end Matrix

end

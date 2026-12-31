/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.Probability.Gaussian.EntryDeriv

import Architect
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Matrix.Normed

/-!
# Entry derivatives of the resolvent

We compute the entry derivatives, `Matrix.entryDeriv`, of the entries of the Green function of
`D + A` as a function of the Hermitian matrix `A`, and show that all of them are bounded when
the spectral parameter is not real. Gaussian integration by parts therefore applies to every
polynomial in the entries of the Green function.

## Main statements

* `Matrix.IsHermitian.hasBoundedEntryDeriv_greenFunction`: boundedness.
* `Matrix.IsHermitian.entryDeriv_greenFunction`: `∂ₖₗ G i j = - G i k * G l j`.
* `Matrix.IsHermitian.entryDeriv_sum_mul_greenFunction`: the derivative of `∑ c, a c * G c c`.

## Tags

resolvent, Green function, integration by parts
-/

public section

open scoped ComplexConjugate

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {D A : Matrix n n ℂ} {z : ℂ}

/-- The entries of the resolvent are differentiable over `ℂ`. -/
-- leanbrowse: supporting = differentiability of the resolvent
@[blueprint "lem:green-differentiable"
  (title := /-- Differentiability of the resolvent -/)
  (statement := /-- If $D+A-z$ is invertible, then the entries of the Green function of $D+B$, \cref{def:green-function}, are complex-differentiable in $B$ at $B=A$. -/)
  (proof := /-- The inverse is differentiable at invertible elements of a Banach algebra. -/)
  (latexEnv := "lemma")]
theorem differentiableAt_greenFunction_apply (hz : IsUnit (D + A - z • (1 : Matrix n n ℂ)))
    (i j : n) : DifferentiableAt ℂ (fun B ↦ greenFunction (D + B) z i j) A := by
  let : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  have h₁ : DifferentiableAt ℂ (fun B : Matrix n n ℂ ↦ D + B - z • (1 : Matrix n n ℂ)) A := by
    fun_prop
  have h₂ := (differentiableAt_inverse (𝕜 := ℂ) hz).comp A h₁
  let e : Matrix n n ℂ →ₗ[ℂ] ℂ := entryLinearMap ℂ ℂ i j
  have h₃ := e.toContinuousLinearMap.differentiableAt.comp A h₂
  refine h₃.congr_of_eventuallyEq (Filter.Eventually.of_forall fun B ↦ ?_)
  simp [greenFunction, e, nonsing_inv_eq_ringInverse]

/-- The entry derivatives of the entries of the resolvent. -/
-- leanbrowse: supporting = entry derivatives of the resolvent
@[blueprint "lem:green-entry-derivative"
  (title := /-- Entry derivatives of the resolvent -/)
  (statement := /-- Let $G(A)$ be the Green function of $D+A$, \cref{def:green-function}, and let $D+A-z$ be invertible. Then $\partial_{kl}G_{ij}=-G_{ik}G_{lj}$ at $A$, with $\partial_{kl}$ from \cref{def:entry-derivative}. -/)
  (proof := /-- By \cref{lem:green-differentiable,lem:entry-derivative-holomorphic} the entry derivative is the derivative along a matrix unit, which is \cref{prop:green-deriv-matrix}. -/)
  (latexEnv := "lemma")]
theorem entryDeriv_greenFunction (hz : IsUnit (D + A - z • (1 : Matrix n n ℂ))) (i j k l : n) :
    entryDeriv (fun B ↦ greenFunction (D + B) z i j) A k l =
      -(greenFunction (D + A) z i k * greenFunction (D + A) z l j) := by
  have hd := differentiableAt_greenFunction_apply hz i j
  rw [entryDeriv_of_differentiableAt hd]
  let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
  let : NormedSpace ℂ (Matrix n n ℂ) := Matrix.normedSpace
  have h₁ := (HasFDerivAt.hasLineDerivAt (E := Matrix n n ℂ) hd.hasFDerivAt
    (single k l 1)).lineDeriv
  have h₂ := hasDerivAt_greenFunction_add_smul_apply (H := D + A) (z := z)
    (single k l 1) (t₀ := (0 : ℂ)) (by simpa using hz) i j
  refine h₁.symm.trans ?_
  simpa [lineDeriv, add_assoc, Matrix.mul_apply, single_apply, ite_and] using h₂.deriv

variable (hD : D.IsHermitian) (hz : z.im ≠ 0)
include hD hz

/-- The entries of the resolvent of `D + A` are bounded functions of the Hermitian matrix `A`, with
bounded entry derivatives, if the spectral parameter is not real. -/
-- leanbrowse: supporting = the resolvent has bounded entry derivatives
@[blueprint "lem:green-bounded-derivatives"
  (title := /-- The resolvent has bounded entry derivatives -/)
  (statement := /-- Let $D$ be Hermitian and $\operatorname{Im}z\ne0$. The entries of the Green function of $D+A$, as functions of $A$, have bounded entry derivatives in the sense of \cref{def:bounded-entry-derivatives}. -/)
  (proof := /-- Entries of $G$ are at most $|\operatorname{Im}z|^{-1}$; use \cref{lem:green-entry-derivative,lem:green-differentiable}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.hasBoundedEntryDeriv_greenFunction (i j : n) :
    HasBoundedEntryDeriv fun A ↦ greenFunction (D + A) z i j where
  differentiableAt A hA := by
    let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
    let : NormedSpace ℂ (Matrix n n ℂ) := Matrix.normedSpace
    exact DifferentiableAt.restrictScalars (E := Matrix n n ℂ) ℝ
      (differentiableAt_greenFunction_apply ((hD.add hA).isUnit_sub_smul_one hz) i j)
  exists_norm_le := ⟨_, fun A hA ↦ (hD.add hA).norm_greenFunction_apply_le hz i j⟩
  exists_norm_entryDeriv_le := by
    refine ⟨|z.im|⁻¹ * |z.im|⁻¹, fun A hA k l ↦ ?_⟩
    rw [entryDeriv_greenFunction ((hD.add hA).isUnit_sub_smul_one hz), norm_neg]
    exact norm_mul_le_of_le ((hD.add hA).norm_greenFunction_apply_le hz i k)
      ((hD.add hA).norm_greenFunction_apply_le hz l j)

/-- Linear combinations of the diagonal entries of the resolvent. -/
-- leanbrowse: supporting = linear forms in the diagonal of the resolvent
@[blueprint "lem:green-diagonal-bounded-derivatives"
  (title := /-- Linear forms in the diagonal of the resolvent -/)
  (statement := /-- Let $D$ be Hermitian, $\operatorname{Im}z\ne0$ and $a\in\mathbb C^n$. Then $A\mapsto\sum_ca_cG_{cc}(A)$, with the Green function $G(A)$ of $D+A$, has bounded entry derivatives, \cref{def:bounded-entry-derivatives}. -/)
  (proof := /-- \cref{lem:green-bounded-derivatives,lem:bounded-deriv-sum,lem:bounded-deriv-const-mul}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.hasBoundedEntryDeriv_sum_mul_greenFunction (a : n → ℂ) :
    HasBoundedEntryDeriv fun A ↦ ∑ c, a c * greenFunction (D + A) z c c :=
  .sum _ fun c _ ↦ (hD.hasBoundedEntryDeriv_greenFunction hz c c).const_mul (a c)

/-- The entry derivative of `∑ c, a c * G c c` in the entry `(k, l)` is the entry `(l, k)` of
`- G * diagonal a * G`. -/
-- leanbrowse: supporting = derivative of linear forms in the diagonal of the resolvent
@[blueprint "lem:green-diagonal-entry-derivative"
  (title := /-- Derivative of linear forms in the diagonal of the resolvent -/)
  (statement := /-- Let $D,A$ be Hermitian, $\operatorname{Im}z\ne0$ and $a\in\mathbb C^n$. For the Green function $G$ of $D+A$, $\partial_{kl}\sum_ca_cG_{cc}=-(G\operatorname{diag}(a)G)_{lk}$, with $\partial_{kl}$ from \cref{def:entry-derivative}. -/)
  (proof := /-- Sum \cref{lem:green-entry-derivative}, with \cref{lem:entry-derivative-sum,lem:entry-derivative-const-mul,lem:green-bounded-derivatives}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.entryDeriv_sum_mul_greenFunction (hA : A.IsHermitian) (a : n → ℂ) (k l : n) :
    entryDeriv (fun A ↦ ∑ c, a c * greenFunction (D + A) z c c) A k l =
      -(greenFunction (D + A) z * diagonal a * greenFunction (D + A) z) l k := by
  have hu := (hD.add hA).isUnit_sub_smul_one hz
  have hg (c : n) := (hD.hasBoundedEntryDeriv_greenFunction hz c c).differentiableAt A hA
  rw [entryDeriv_sum _ fun c _ ↦
    ((hD.hasBoundedEntryDeriv_greenFunction hz c c).const_mul (a c)).differentiableAt A hA,
    Matrix.mul_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [entryDeriv_const_mul (hg c), entryDeriv_greenFunction hu, mul_diagonal]
  ring

end Matrix

end

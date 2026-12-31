/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Architect
import Mathlib.Analysis.Matrix.Order

/-!
# Inverses of sums of positive matrices

Let `A` be positive definite. With the inverse square root `T` of `A` the inverse of `A + B` is
`T (1 + T B T)⁻¹ T`, which reduces questions about `(A + B)⁻¹` to the case `A = 1`. For positive
semidefinite `B` the norm of the inverse is at most the norm of `A⁻¹`.

## Main statements

* `Matrix.PosSemidef.norm_inv_one_add_le`: the inverse of `1 + P` is a contraction.
* `Matrix.PosDef.exists_mul_self_eq_inv`: the inverse square root.
* `Matrix.PosDef.mul_inv_one_add_mul_mul`: the reduction to the identity matrix.
* `Matrix.PosDef.norm_inv_add_le`: the norm bound.
* `Matrix.PosSemidef.trace_mul_nonneg`: the trace of a product of two positive semidefinite
  matrices.

## Tags

positive definite matrix, inverse, square root, trace
-/

public section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

section RCLike

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- The trace of a product of two positive semidefinite matrices is nonnegative. -/
@[blueprint "lem:trace-psd-mul"
  (title := /-- Trace of a product of positive matrices -/)
  (statement := /-- If $A$ and $S$ are positive semidefinite, then $\operatorname{tr}(AS)\ge0$. -/)
  (proof := /-- Write $A=C^*C$. Then $\operatorname{tr}(AS)=\operatorname{tr}(CSC^*)$. -/)
  (latexEnv := "lemma")]
theorem PosSemidef.trace_mul_nonneg {A S : Matrix n n 𝕜} (hA : A.PosSemidef) (hS : S.PosSemidef) :
    0 ≤ (A * S).trace := by
  classical
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hA.nonneg
  rw [Matrix.mul_assoc, trace_mul_comm]
  exact (hS.mul_mul_conjTranspose_same C).trace_nonneg

/-- Conjugation by a Hermitian matrix preserves positive semidefiniteness. -/
-- leanbrowse: supporting = a conjugated covariance matrix
@[blueprint "lem:hermitian-conjugate-psd"
  (title := /-- Conjugation by a Hermitian matrix -/)
  (statement := /-- If $T$ is Hermitian and $S$ positive semidefinite, then $TST$ is positive semidefinite. -/)
  (proof := /-- $TST=TST^*$. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.posSemidef_mul_mul {T S : Matrix n n 𝕜} (hT : T.IsHermitian)
    (hS : S.PosSemidef) : (T * S * T).PosSemidef := by
  simpa [hT.eq] using hS.mul_mul_conjTranspose_same T

variable [DecidableEq n] {A S T : Matrix n n 𝕜}

/-- For positive semidefinite `P` the inverse of `1 + P` is a contraction. -/
@[blueprint "lem:inverse-one-add"
  (title := /-- The inverse of one plus a positive matrix -/)
  (statement := /-- If $P$ is positive semidefinite, then $\|(1+P)^{-1}\|\le1$. -/)
  (proof := /-- Let $x=(1+P)y$. Then $\|y\|^2\le\operatorname{Re}\langle y,(1+P)y\rangle\le\|y\|\|x\|$. -/)
  (latexEnv := "lemma")]
theorem PosSemidef.norm_inv_one_add_le {P : Matrix n n 𝕜} (hP : P.PosSemidef) :
    ‖(1 + P)⁻¹‖ ≤ 1 := by
  have hu : IsUnit (1 + P).det := (isUnit_iff_isUnit_det _).1 (PosDef.one.add_posSemidef hP).isUnit
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  set y : EuclideanSpace 𝕜 n := toEuclideanCLM (n := n) (𝕜 := 𝕜) (1 + P)⁻¹ x
  have hx : x = y + toEuclideanCLM (n := n) (𝕜 := 𝕜) P y := by
    have e : toEuclideanCLM (n := n) (𝕜 := 𝕜) ((1 + P) * (1 + P)⁻¹) x = x := by
      rw [mul_nonsing_inv _ hu, map_one, one_apply_eq_self]
    conv_lhs => rw [← e]
    simp [y, map_mul, map_add]
  have h0 : 0 ≤ RCLike.re (inner 𝕜 y (toEuclideanCLM (n := n) (𝕜 := 𝕜) P y)) := by
    have := (RCLike.nonneg_iff.1 (hP.dotProduct_mulVec_nonneg y.ofLp)).1
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using this
  change ‖y‖ ≤ 1 * ‖x‖
  have h1 : ‖y‖ * ‖y‖ ≤ ‖y‖ * ‖x‖ := by
    refine le_trans ?_ (re_inner_le_norm (𝕜 := 𝕜) y x)
    rw [hx, inner_add_right, map_add, inner_self_eq_norm_mul_norm]
    linarith
  rcases (norm_nonneg y).eq_or_lt with h | h
  · rw [← h]; positivity
  · rw [one_mul]; exact le_of_mul_le_mul_left h1 h

/-- The inverse square root of a positive definite matrix. -/
-- leanbrowse: supporting = the inverse square root
@[blueprint "lem:posdef-inverse-root"
  (title := /-- Inverse square root -/)
  (statement := /-- For every positive definite $A$ there is an invertible Hermitian $T$ with $T^2=A^{-1}$ and $\|T\|^2=\|A^{-1}\|$. -/)
  (proof := /-- Take the square root of $A^{-1}$. -/)
  (latexEnv := "lemma")]
theorem PosDef.exists_mul_self_eq_inv (hA : A.PosDef) :
    ∃ T : Matrix n n 𝕜, T.IsHermitian ∧ IsUnit T ∧ T * T = A⁻¹ ∧ ‖T‖ ^ 2 = ‖A⁻¹‖ := by
  have h1 : (CFC.sqrt A⁻¹).IsHermitian :=
    (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A⁻¹)).isHermitian
  have h2 : CFC.sqrt A⁻¹ * CFC.sqrt A⁻¹ = A⁻¹ :=
    CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg
  refine ⟨_, h1, ?_, h2, ?_⟩
  · refine (Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_of_mul_isUnit_left (y := (CFC.sqrt A⁻¹).det) ?_)
    rw [← det_mul, h2]
    exact (Matrix.isUnit_iff_isUnit_det _).1 hA.inv.isUnit
  · rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, h1.eq, h2]

/-- Conjugation of the resolvent at `-1` by the inverse square root. -/
-- leanbrowse: supporting = the reduction to the identity matrix
@[blueprint "lem:conjugated-inverse"
  (title := /-- Conjugation of an inverse -/)
  (statement := /-- Let $A$ be positive definite and $T$ invertible with $T^2=A^{-1}$. Then $T(1+TBT)^{-1}T=(A+B)^{-1}$ for every $B$. -/)
  (proof := /-- $T^{-1}(1+TBT)T^{-1}=A+B$. -/)
  (latexEnv := "lemma")]
theorem PosDef.mul_inv_one_add_mul_mul (hA : A.PosDef) (hT : IsUnit T) (hTA : T * T = A⁻¹)
    (B : Matrix n n 𝕜) : T * (1 + T * B * T)⁻¹ * T = (A + B)⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hT
  have hAd := (Matrix.isUnit_iff_isUnit_det _).1 hA.isUnit
  have h1 : T⁻¹ * (1 + T * B * T) * T⁻¹ = A + B := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ← Matrix.mul_inv_rev, hTA,
      nonsing_inv_nonsing_inv _ hAd, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      nonsing_inv_mul _ hd, Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.mul_one]
  rw [← h1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hd, Matrix.mul_assoc]

/-- Adding a positive semidefinite matrix does not increase the norm of the inverse. -/
@[blueprint "lem:posdef-inverse-add"
  (title := /-- The inverse of a sum -/)
  (statement := /-- If $A$ is positive definite and $S$ positive semidefinite, then $\|(A+S)^{-1}\|\le\|A^{-1}\|$. -/)
  (proof := /-- By \cref{lem:conjugated-inverse,lem:posdef-inverse-root} it is $\|T(1+TST)^{-1}T\|\le\|T\|^2$, since $\|(1+TST)^{-1}\|\le1$ by \cref{lem:inverse-one-add}. -/)
  (latexEnv := "lemma")]
theorem PosDef.norm_inv_add_le (hA : A.PosDef) (hS : S.PosSemidef) :
    ‖(A + S)⁻¹‖ ≤ ‖A⁻¹‖ := by
  obtain ⟨T, hTh, hT, hTA, hTn⟩ := hA.exists_mul_self_eq_inv
  have h1 : (T * S * T).PosSemidef := by
    simpa [hTh.eq] using hS.mul_mul_conjTranspose_same T
  rw [← hA.mul_inv_one_add_mul_mul hT hTA, ← hTn, pow_two]
  calc _ ≤ ‖T‖ * ‖(1 + T * S * T)⁻¹‖ * ‖T‖ := (l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ ‖T‖ * 1 * ‖T‖ := by gcongr; exact h1.norm_inv_one_add_le
    _ = _ := by ring

end RCLike

/-- The norm of the inverse of a positive multiple of the identity matrix. In dimension zero it is
`0`. -/
-- leanbrowse: supporting = inverse of a scalar matrix
@[blueprint "lem:inverse-scalar-identity"
  (title := /-- Inverse of a scalar matrix -/)
  (statement := /-- For real $r>0$ and the complex identity matrix, $\|(rI)^{-1}\|\le r^{-1}$. -/)
  (proof := /-- In dimension zero the norm vanishes. Otherwise use $(rI)^{-1}=r^{-1}I$ and $\|I\|=1$. -/)
  (latexEnv := "lemma")]
theorem norm_inv_smul_one_le {n : Type*} [Fintype n] [DecidableEq n] {r : ℝ} (hr : 0 < r) :
    ‖((r : ℂ) • (1 : Matrix n n ℂ))⁻¹‖ ≤ r⁻¹ := by
  rcases isEmpty_or_nonempty n with h | h
  · rw [Subsingleton.elim ((r : ℂ) • (1 : Matrix n n ℂ))⁻¹ 0, norm_zero]
    positivity
  · have h1 : ((r : ℂ) • (1 : Matrix n n ℂ))⁻¹ = (r : ℂ)⁻¹ • 1 := by
      refine inv_eq_left_inv ?_
      rw [Matrix.smul_mul, Matrix.one_mul, inv_smul_smul₀ (by exact_mod_cast hr.ne')]
    rw [h1, norm_smul, CStarRing.norm_one, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hr.le]

end Matrix

end

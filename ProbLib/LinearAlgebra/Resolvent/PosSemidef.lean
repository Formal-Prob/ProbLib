/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Basic

import Architect
import Mathlib.Analysis.Matrix.Order

/-!
# The Green function of a positive semidefinite matrix

The Green function of a positive semidefinite matrix `S` is defined outside `[0, ∞)`, and in
particular on the negative half-line, where it is the matrix `(S + λ)⁻¹` of ridge regression. We
write the spectral parameter as `z = w ^ 2` with `w` in the upper half-plane. Then all points
outside `[0, ∞)` are treated at once: the norm is at most `(Im w) ^ (-2)`, and multiplication by `w`
maps the quadratic forms of the Green function into the upper half-plane.

The second half of the file has the analogous facts for the inverse of `1 + m S` with a complex
number `m`. These matrices are the deterministic equivalents of sample covariance matrices.

## Main statements

* `Matrix.PosSemidef.norm_greenFunction_sq_le`: the norm bound.
* `Matrix.PosSemidef.im_mul_dotProduct_greenFunction_sq_nonneg`: the half-plane property.
* `Matrix.PosSemidef.norm_inv_one_add_smul_le`: the norm of the inverse of `1 + m S`.
* `Matrix.IsHermitian.trace_mul_inv_one_add_smul`: traces of this inverse.

## Tags

resolvent, Green function, positive semidefinite matrix, ridge regression
-/

public section

open Complex
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator MatrixOrder

namespace Matrix

/-- The square of a point in the upper half-plane is not in `[0, ∞)`, and it keeps a distance from
this half-line. -/
@[blueprint "lem:sq-distance"
  (title := /-- Distance of a square to the half-line -/)
  (statement := /-- If $\operatorname{Im}w\ge0$ and $t\ge0$, then $|t-w^2|\ge(\operatorname{Im}w)^2$. -/)
  (proof := /-- $t-w^2=(\sqrt t-w)(\sqrt t+w)$, and both factors have an imaginary part of size $\operatorname{Im}w$. -/)
  (latexEnv := "lemma")]
theorem _root_.Complex.sq_im_le_norm_ofReal_sub_sq (w : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    w.im ^ 2 ≤ ‖(t : ℂ) - w ^ 2‖ := by
  have h : (t : ℂ) - w ^ 2 = (√t - w) * (√t + w) := by
    have : ((√t : ℝ) : ℂ) ^ 2 = t := by exact_mod_cast congrArg ofReal (Real.sq_sqrt ht)
    linear_combination -this
  rw [h, norm_mul, ← sq_abs, pow_two]
  gcongr
  · simpa using abs_im_le_norm (√t - w)
  · simpa using abs_im_le_norm (√t + w)

variable {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℂ} {w m : ℂ}

/-- `S - w ^ 2` is invertible if `S` is positive semidefinite and `w` lies in the upper half-plane.
-/
-- leanbrowse: supporting = invertibility at a squared parameter
@[blueprint "lem:psd-green-unit"
  (title := /-- Invertibility outside the half-line -/)
  (statement := /-- If $S$ is positive semidefinite and $\operatorname{Im}w>0$, then $S-w^2$ is invertible. -/)
  (proof := /-- $|\lambda-w^2|\ge(\operatorname{Im}w)^2$ for $\lambda\ge0$ by \cref{lem:sq-distance}. -/)
  (latexEnv := "lemma")]
theorem PosSemidef.isUnit_sub_sq_smul_one (hS : S.PosSemidef) (hw : 0 < w.im) :
    IsUnit (S - w ^ 2 • (1 : Matrix n n ℂ)) := by
  refine hS.isHermitian.isUnit_sub_smul_one_iff.2 fun k hk ↦ ?_
  have h := sq_im_le_norm_ofReal_sub_sq w (hS.eigenvalues_nonneg k)
  rw [hk, sub_self, norm_zero] at h
  exact h.not_gt (by positivity)

/-- The norm of the Green function of a positive semidefinite matrix at `w ^ 2`. For `w = i √λ` it
says that `(S + λ)⁻¹` has norm at most `1 / λ`. -/
@[blueprint "prop:psd-green-norm"
  (title := /-- Norm bound outside the half-line -/)
  (statement := /-- If $S$ is positive semidefinite and $\operatorname{Im}w>0$, then $\|G(w^2)\|\le(\operatorname{Im}w)^{-2}$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- \cref{lem:green-norm-distance} with the distance of \cref{lem:sq-distance}. -/)
  (latexEnv := "proposition")]
theorem PosSemidef.norm_greenFunction_sq_le (hS : S.PosSemidef) (hw : 0 < w.im) :
    ‖greenFunction S (w ^ 2)‖ ≤ (w.im ^ 2)⁻¹ :=
  hS.isHermitian.norm_greenFunction_le_inv (by positivity) fun k ↦
    sq_im_le_norm_ofReal_sub_sq w (hS.eigenvalues_nonneg k)

/-- After multiplication by `w`, the quadratic forms of the Green function at `w ^ 2` lie in the
closed upper half-plane. -/
@[blueprint "lem:psd-green-half-plane"
  (title := /-- Half-plane property of quadratic forms -/)
  (statement := /-- If $S$ is positive semidefinite and $\operatorname{Im}w>0$, then $\operatorname{Im}\bigl(w\,v^*G(w^2)v\bigr)\ge0$ for every vector $v$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- By \cref{lem:green-spectral-form} it suffices that $\operatorname{Im}\frac{w}{\lambda-w^2}\ge0$ for $\lambda\ge0$, and the numerator of this is $(\lambda+|w|^2)\operatorname{Im}w$. -/)
  (latexEnv := "lemma")]
theorem PosSemidef.im_mul_dotProduct_greenFunction_sq_nonneg (hS : S.PosSemidef) (hw : 0 < w.im)
    (v : n → ℂ) : 0 ≤ (w * (star v ⬝ᵥ greenFunction S (w ^ 2) *ᵥ v)).im := by
  rw [hS.isHermitian.dotProduct_greenFunction_mulVec (hS.isUnit_sub_sq_smul_one hw), Finset.mul_sum,
    im_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have ht := hS.eigenvalues_nonneg k
  set t := hS.isHermitian.eigenvalues k
  rw [mul_div_assoc', mul_comm w, mul_div_assoc, im_ofReal_mul]
  refine mul_nonneg (by positivity) ?_
  rw [div_im, ← sub_div]
  refine div_nonneg ?_ (normSq_nonneg _)
  simp only [pow_two, sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im]
  nlinarith [mul_nonneg hw.le ht, mul_nonneg hw.le (sq_nonneg w.re),
    mul_nonneg hw.le (sq_nonneg w.im)]

/-- The half-plane property for traces against a positive semidefinite matrix. -/
@[blueprint "lem:psd-green-trace-half-plane"
  (title := /-- Half-plane property of traces -/)
  (statement := /-- If $A$ and $S$ are positive semidefinite and $\operatorname{Im}w>0$, then $\operatorname{Im}\bigl(w\operatorname{tr}AG(w^2)\bigr)\ge0$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- Write $A=B^*B$ and apply \cref{lem:psd-green-half-plane} to the rows of $B$. -/)
  (latexEnv := "lemma")]
theorem PosSemidef.im_mul_trace_mul_greenFunction_sq_nonneg {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (hS : S.PosSemidef) (hw : 0 < w.im) : 0 ≤ (w * (A * greenFunction S (w ^ 2)).trace).im := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hA.nonneg
  rw [Matrix.mul_assoc, trace_mul_comm, trace, Finset.mul_sum, im_sum]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have h := hS.im_mul_dotProduct_greenFunction_sq_nonneg hw (star (B k))
  rw [star_star] at h
  rw [Matrix.mul_assoc]
  exact h

/-- Diagonalization of `1 + m S`. -/
-- leanbrowse: supporting = Resolvent
@[blueprint "lem:one-add-diagonal"
  (title := /-- Diagonalization of an affine function -/)
  (statement := /-- Let $S$ be Hermitian with eigenvalues $\lambda_k$, let $U$ be the unitary matrix of eigenvectors and $m\in\mathbb C$. Then $1+mS=U\operatorname{diag}(1+\lambda_km)U^*$. -/)
  (proof := /-- The spectral theorem. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.one_add_smul_eq_conjStarAlgAut (hS : S.IsHermitian) (m : ℂ) :
    1 + m • S = Unitary.conjStarAlgAut ℂ _ hS.eigenvectorUnitary
      (diagonal fun k ↦ 1 + hS.eigenvalues k * m) := by
  have : (diagonal fun k ↦ 1 + (hS.eigenvalues k : ℂ) * m) =
      1 + m • diagonal (RCLike.ofReal ∘ hS.eigenvalues) := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp [mul_comm]
    · simp [h]
  rw [this, map_add, map_smul, map_one, ← hS.spectral_theorem]

/-- Diagonalization of the inverse of `1 + m S`. -/
-- leanbrowse: supporting = Resolvent
@[blueprint "lem:inv-one-add-diagonal"
  (title := /-- Diagonalization of the inverse -/)
  (statement := /-- In the situation of \cref{lem:one-add-diagonal}, if $1+\lambda_km\ne0$ for all $k$, then $(1+mS)^{-1}=U\operatorname{diag}((1+\lambda_km)^{-1})U^*$. -/)
  (proof := /-- Multiply with \cref{lem:one-add-diagonal}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.inv_one_add_smul_eq_conjStarAlgAut (hS : S.IsHermitian)
    (h : ∀ k, 1 + hS.eigenvalues k * m ≠ 0) :
    (1 + m • S)⁻¹ = Unitary.conjStarAlgAut ℂ _ hS.eigenvectorUnitary
      (diagonal fun k ↦ (1 + hS.eigenvalues k * m)⁻¹) := by
  refine inv_eq_right_inv ?_
  rw [hS.one_add_smul_eq_conjStarAlgAut, ← map_mul, diagonal_mul_diagonal]
  simp [h]

/-- `1 + m S` is invertible if no factor `1 + λ m` vanishes. -/
-- leanbrowse: supporting = Resolvent
@[blueprint "lem:one-add-unit"
  (title := /-- Invertibility of an affine function -/)
  (statement := /-- If $S$ is Hermitian with eigenvalues $\lambda_k$ and $1+\lambda_km\ne0$ for all $k$, then $1+mS$ is invertible. -/)
  (proof := /-- \cref{lem:one-add-diagonal}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.isUnit_one_add_smul (hS : S.IsHermitian)
    (h : ∀ k, 1 + hS.eigenvalues k * m ≠ 0) : IsUnit (1 + m • S) := by
  rw [hS.one_add_smul_eq_conjStarAlgAut, isUnit_map_iff, isUnit_diagonal, Pi.isUnit_iff]
  exact fun k ↦ (h k).isUnit

/-- The trace of `S (1 + m S)⁻¹` as a sum over the eigenvalues. -/
@[blueprint "lem:trace-mul-inv-one-add"
  (title := /-- Weighted trace of the inverse -/)
  (statement := /-- In the situation of \cref{lem:inv-one-add-diagonal}, $\operatorname{tr}S(1+mS)^{-1}=\sum_k\frac{\lambda_k}{1+\lambda_km}$. -/)
  (proof := /-- \cref{lem:inv-one-add-diagonal} and invariance of the trace. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.trace_mul_inv_one_add_smul (hS : S.IsHermitian)
    (h : ∀ k, 1 + hS.eigenvalues k * m ≠ 0) :
    (S * (1 + m • S)⁻¹).trace = ∑ k, (hS.eigenvalues k : ℂ) / (1 + hS.eigenvalues k * m) := by
  conv_lhs => rw [hS.inv_one_add_smul_eq_conjStarAlgAut h]
  nth_rw 1 [hS.spectral_theorem]
  rw [← map_mul, diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  rfl

/-- The trace of `(1 + m S)⁻¹` as a sum over the eigenvalues. -/
@[blueprint "lem:trace-inv-one-add"
  (title := /-- Trace of the inverse -/)
  (statement := /-- In the situation of \cref{lem:inv-one-add-diagonal}, $\operatorname{tr}(1+mS)^{-1}=\sum_k\frac1{1+\lambda_km}$. -/)
  (proof := /-- \cref{lem:inv-one-add-diagonal} and invariance of the trace. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.trace_inv_one_add_smul (hS : S.IsHermitian)
    (h : ∀ k, 1 + hS.eigenvalues k * m ≠ 0) :
    ((1 + m • S)⁻¹).trace = ∑ k, (1 + hS.eigenvalues k * m)⁻¹ := by
  rw [hS.inv_one_add_smul_eq_conjStarAlgAut h, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]

/-- The factors `1 + λ m` do not vanish if `w m` lies in the closed upper half-plane for some `w` in
the open upper half-plane. -/
@[blueprint "lem:psd-one-add-ne-zero"
  (title := /-- The factors do not vanish -/)
  (statement := /-- Let $S$ be positive semidefinite with eigenvalues $\lambda_k$, $\operatorname{Im}w>0$ and $\operatorname{Im}(wm)\ge0$. Then $1+\lambda_km\ne0$ for all $k$. -/)
  (proof := /-- $\operatorname{Im}\bigl(w(1+\lambda_km)\bigr)\ge\operatorname{Im}w>0$. -/)
  (latexEnv := "lemma")]
theorem PosSemidef.one_add_eigenvalues_mul_ne_zero (hS : S.PosSemidef) (hw : 0 < w.im)
    (hm : 0 ≤ (w * m).im) (k : n) : 1 + hS.isHermitian.eigenvalues k * m ≠ 0 := fun h ↦ by
  have h1 := mul_nonneg (hS.eigenvalues_nonneg k) hm
  have h2 : (w * (1 + hS.isHermitian.eigenvalues k * m)).im =
      w.im + hS.isHermitian.eigenvalues k * (w * m).im := by
    rw [mul_add, mul_left_comm, add_im, im_ofReal_mul, mul_one]
  rw [h, mul_zero, zero_im] at h2
  linarith

/-- The inverse of `-w ^ 2 (1 + m S)` satisfies the same norm bound as the Green function at
`w ^ 2`. -/
@[blueprint "prop:psd-inv-one-add-norm"
  (title := /-- Norm of the inverse -/)
  (statement := /-- Let $S$ be positive semidefinite, $\operatorname{Im}w>0$ and $\operatorname{Im}(wm)\ge0$. Then $\|(-w^2)^{-1}(1+mS)^{-1}\|\le(\operatorname{Im}w)^{-2}$. -/)
  (proof := /-- By \cref{lem:inv-one-add-diagonal} the norm is the maximum of $|w\,(w+\lambda_kwm)|^{-1}$, and both factors have modulus at least $\operatorname{Im}w$. -/)
  (latexEnv := "proposition")]
theorem PosSemidef.norm_inv_one_add_smul_le (hS : S.PosSemidef) (hw : 0 < w.im)
    (hm : 0 ≤ (w * m).im) : ‖(-w ^ 2)⁻¹ • (1 + m • S)⁻¹‖ ≤ (w.im ^ 2)⁻¹ := by
  rw [hS.isHermitian.inv_one_add_smul_eq_conjStarAlgAut (hS.one_add_eigenvalues_mul_ne_zero hw hm),
    ← map_smul, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, ← diagonal_smul, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_
  have hk := hS.eigenvalues_nonneg k
  set t := hS.isHermitian.eigenvalues k
  have h1 : w.im ≤ ‖w + t * (w * m)‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _))
    simpa using mul_nonneg hk hm
  have h2 : w.im ≤ ‖w‖ := (le_abs_self _).trans (abs_im_le_norm _)
  rw [Pi.smul_apply, smul_eq_mul, ← mul_inv, norm_inv,
    show -w ^ 2 * (1 + t * m) = -(w * (w + t * (w * m))) by ring, norm_neg, norm_mul, pow_two]
  gcongr

end Matrix

end

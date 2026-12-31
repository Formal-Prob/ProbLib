/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Basic

import Architect
import ProbLib.LinearAlgebra.TraceNorm

/-!
# Bounds for sesquilinear forms of Green functions and diagonal matrices

## Main statements

* `Matrix.IsHermitian.norm_dotProduct_greenFunction_mulVec_le`: a form of the Green function is
  at most `‖x‖ ‖y‖ / |Im z|`.
* `Matrix.IsHermitian.norm_greenFunction_le_div`: the norm of the Green function at a distance from
  the spectrum.
* `Matrix.norm_dotProduct_diagonal_le`, `Matrix.im_dotProduct_diagonal_le`: a form of a diagonal
  matrix between vectors of norm at most one, and its imaginary part.

## Tags

Green function, resolvent, sesquilinear form
-/

public section

open Finset

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {z : ℂ}

open scoped Matrix.Norms.L2Operator in
/-- The Green function at a distance from a disc that contains the spectrum. -/
-- leanbrowse: supporting = the green function at large parameters
@[blueprint "lem:green-norm-large-parameter"
  (title := /-- The Green function at large parameters -/)
  (statement := /-- Let $A$ be Hermitian, $\operatorname{Im}z\ne0$, $\|A\|\le r$ and $|z|\ge r+1$. Then $\|G(z)\|\le\frac{r+1}{|z|}$ for the Green function of \cref{def:green-function}. -/)
  (proof := /-- By \cref{lem:green-mul-left,lem:green-unit} $zG=AG-1$, so $|z|\|G\|\le r\|G\|+1$. Hence $\|G\|\le1$, and then $|z|\|G\|\le r+1$. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.norm_greenFunction_le_div (hA : A.IsHermitian) (hz : z.im ≠ 0) {r : ℝ}
    (hr : 0 ≤ r) (h : ‖A‖ ≤ r) (hrz : r + 1 ≤ ‖z‖) : ‖greenFunction A z‖ ≤ (r + 1) / ‖z‖ := by
  have h1 : z • greenFunction A z = A * greenFunction A z - 1 := by
    rw [mul_greenFunction (hA.isUnit_sub_smul_one hz), add_sub_cancel_left]
  have h2 : ‖z‖ * ‖greenFunction A z‖ ≤ r * ‖greenFunction A z‖ + 1 := by
    rw [← norm_smul, h1]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_mul_le _ _).trans (by gcongr)) ?_)
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by simp
  have h3 : ‖greenFunction A z‖ ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hrz (norm_nonneg (greenFunction A z))]
  rw [le_div_iff₀ (by linarith)]
  nlinarith

open scoped Matrix.Norms.L2Operator in
/-- A form between vectors of norm at most one is at most the operator norm. -/
-- leanbrowse: supporting = forms and the operator norm
@[blueprint "lem:unit-form-opnorm"
  (title := /-- Forms and the operator norm -/)
  (statement := /-- If $\|x\|,\|y\|\le1$, then $|\langle x,By\rangle|\le\|B\|$. -/)
  (proof := /-- \cref{lem:bilinear-le-opnorm}. -/)
  (latexEnv := "lemma")]
theorem norm_dotProduct_mulVec_le_l2_opNorm (B : Matrix n n ℂ) {x y : n → ℂ}
    (hx : ∑ a, ‖x a‖ ^ 2 ≤ 1) (hy : ∑ a, ‖y a‖ ^ 2 ≤ 1) : ‖star x ⬝ᵥ B *ᵥ y‖ ≤ ‖B‖ := by
  have h := norm_star_dotProduct_mulVec_le B (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  refine h.trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 hx)).trans
    (Real.sqrt_le_one.2 hy)

open scoped Matrix.Norms.L2Operator in
/-- The Green function between two vectors is at most the inverse distance to the real axis. -/
-- leanbrowse: supporting = trivial bound for a form of the green function
@[blueprint "lem:green-form-norm"
  (title := /-- Trivial bound for a form of the Green function -/)
  (statement := /-- Let $A$ be Hermitian and $\operatorname{Im}z\ne0$. Then $|\langle x,Gy\rangle|\le|\operatorname{Im}z|^{-1}\|x\|\|y\|$ for the Green function of \cref{def:green-function}. -/)
  (proof := /-- \cref{lem:bilinear-le-opnorm,prop:green-norm}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.norm_dotProduct_greenFunction_mulVec_le (hA : A.IsHermitian) (hz : z.im ≠ 0)
    (x y : n → ℂ) :
    ‖star x ⬝ᵥ greenFunction A z *ᵥ y‖ ≤
      |z.im|⁻¹ * (√(∑ i, ‖x i‖ ^ 2) * √(∑ i, ‖y i‖ ^ 2)) := by
  have h := norm_star_dotProduct_mulVec_le (greenFunction A z) (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hA.norm_greenFunction_le hz) (by positivity))

/-- The bilinear form of a diagonal matrix between two vectors of norm at most one. -/
-- leanbrowse: supporting = a form of a diagonal matrix
@[blueprint "lem:diagonal-form-norm"
  (title := /-- A form of a diagonal matrix -/)
  (statement := /-- If $|m_a|\le K$ for all $a$, $K\ge0$ and $\|w\|,\|v\|\le1$, then $|\langle w,\operatorname{diag}(m)v\rangle|\le K$. -/)
  (proof := /-- Cauchy--Schwarz. -/)
  (latexEnv := "lemma")]
theorem norm_dotProduct_diagonal_le {m w v : n → ℂ} {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ a, ‖m a‖ ≤ K)
    (hw : ∑ a, ‖w a‖ ^ 2 ≤ 1) (hv : ∑ a, ‖v a‖ ^ 2 ≤ 1) :
    ‖star w ⬝ᵥ diagonal m *ᵥ v‖ ≤ K := by
  calc _ ≤ ∑ a, K * (‖w a‖ * ‖v a‖) := by
        refine norm_sum_le_of_le _ fun a _ ↦ ?_
        rw [mulVec_diagonal, Pi.star_apply, norm_mul, norm_star, norm_mul]
        have := mul_le_mul_of_nonneg_right (hK a) (mul_nonneg (norm_nonneg (w a))
          (norm_nonneg (v a)))
        linarith
    _ ≤ K * (√(∑ a, ‖w a‖ ^ 2) * √(∑ a, ‖v a‖ ^ 2)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hK0
    _ ≤ K * (1 * 1) := by
        gcongr
        exacts [Real.sqrt_le_one.2 hw, Real.sqrt_le_one.2 hv]
    _ = K := by ring

/-- The imaginary part of the form of a diagonal matrix in one direction. -/
-- leanbrowse: supporting = imaginary part of a diagonal form
@[blueprint "lem:diagonal-form-im"
  (title := /-- Imaginary part of a diagonal form -/)
  (statement := /-- If $\rho\ge0$, $\operatorname{Im}m_a\le\rho$ for all $a$ and $\|x\|\le1$, then $\operatorname{Im}\langle x,\operatorname{diag}(m)x\rangle\le\rho$. -/)
  (proof := /-- The form is $\sum_a|x_a|^2m_a$. -/)
  (latexEnv := "lemma")]
theorem im_dotProduct_diagonal_le {m x : n → ℂ}
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ∀ a, (m a).im ≤ ρ) (hx : ∑ a, ‖x a‖ ^ 2 ≤ 1) :
    (star x ⬝ᵥ diagonal m *ᵥ x).im ≤ ρ := by
  have h (a : n) : (star x a * (diagonal m *ᵥ x) a).im = ‖x a‖ ^ 2 * (m a).im := by
    rw [mulVec_diagonal, Pi.star_apply, show star (x a) * (m a * x a) =
      (star (x a) * x a) * m a by ring, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.im_ofReal_mul, Complex.normSq_eq_norm_sq]
  rw [dotProduct, Complex.im_sum, sum_congr rfl fun a _ ↦ h a]
  calc _ ≤ ∑ a, ‖x a‖ ^ 2 * ρ := by gcongr with a; exact hρ a
    _ ≤ ρ := by rw [← sum_mul]; exact mul_le_of_le_one_left hρ0 hx

end Matrix

end

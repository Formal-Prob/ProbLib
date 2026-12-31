/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Ward

import Architect

/-!
# The Green function controls eigenvectors

The squared entry `|u i| ^ 2` of a normalized eigenvector of a Hermitian matrix, with eigenvalue
within distance `η` of `E`, is at most `2 η Im G i i (E + i η)`. In random matrix theory this is the
criterion for the delocalization of eigenvectors.

## Main statements

* `Matrix.IsHermitian.norm_sq_dotProduct_eigenvector_le`: the bound for the component of any
  eigenvector in any direction.
* `Matrix.IsHermitian.norm_sq_dotProduct_eigenvector_le_of_abs_sub_le`: the same bound at the
  spectral parameter `E + i η`, for an eigenvalue within distance `η` of `E`.

## Tags

resolvent, Green function, eigenvector, delocalization
-/

public section

open Finset

namespace Matrix.IsHermitian

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} {z : ℂ}

/-- The component of an eigenvector in any direction is controlled by the Green function. The
vector `u` need not be normalized, and may be any vector of the eigenspace. -/
@[blueprint "thm:eigenvector-component"
  (title := /-- Components of an eigenvector -/)
  (statement := /-- Let $H$ be Hermitian, $Hu=\lambda u$ with $\lambda\in\mathbb R$, and $\operatorname{Im}z>0$. Then $|\langle u,v\rangle|^2\le\|u\|^2\frac{|\lambda-z|^2}{\operatorname{Im}z}\operatorname{Im}\langle v,G(z)v\rangle$ for every vector $v$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- Since $v=(H-z)G(z)v$ by \cref{lem:green-right-inverse}, $\langle u,v\rangle=(\lambda-z)\langle u,G(z)v\rangle$. Use Cauchy–Schwarz and \cref{prop:ward-form}. -/)
  (latexEnv := "theorem")]
theorem norm_sq_dotProduct_eigenvector_le (hH : H.IsHermitian) (hz : 0 < z.im) {u : n → ℂ} {μ : ℝ}
    (hu : H *ᵥ u = (μ : ℂ) • u) (v : n → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) *
      (‖(μ : ℂ) - z‖ ^ 2 / z.im * (star v ⬝ᵥ greenFunction H z *ᵥ v).im) := by
  have hunit := hH.isUnit_sub_smul_one hz.ne'
  set w := greenFunction H z *ᵥ v with hw
  have hv : v = (H - z • 1) *ᵥ w := by
    rw [hw, mulVec_mulVec, sub_smul_one_mul_greenFunction hunit, one_mulVec]
  have huH : star u ᵥ* H = (μ : ℂ) • star u := by
    rw [← hH.eq, ← star_mulVec, hu, star_smul, Complex.star_def, Complex.conj_ofReal]
  have h : star u ⬝ᵥ v = (μ - z) * (star u ⬝ᵥ w) := by
    rw [hv, dotProduct_mulVec, vecMul_sub, huH, vecMul_smul, vecMul_one, ← sub_smul,
      smul_dotProduct, smul_eq_mul]
  have hcs : ‖star u ⬝ᵥ w‖ ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖w i‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simp only [norm_mul, Pi.star_apply, norm_star]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  rw [hH.im_dotProduct_greenFunction_mulVec hunit, ← hw, h, norm_mul, mul_pow]
  refine (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq ?_
  field_simp

/-- **Delocalization criterion** in any direction `v`: if the eigenvalue of `u` is within distance
`η` of `E`, then `|⟨u, v⟩|²` is at most `2 η Im ⟨v, G(E + iη) v⟩`, relative to the squared norm of
`u`. -/
@[blueprint "cor:eigenvector-direction"
  (title := /-- Delocalization criterion in any direction -/)
  (statement := /-- Let $H$ be Hermitian, $Hu=\lambda u$ with $\lambda\in\mathbb R$, $\eta>0$ and $|\lambda-E|\le\eta$. Then $|\langle u,v\rangle|^2\le2\eta\operatorname{Im}\langle v,G(E+i\eta)v\rangle\,\|u\|^2$ for every vector $v$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- \cref{thm:eigenvector-component}, since $|\lambda-E-i\eta|^2\le2\eta^2$ and $\operatorname{Im}\langle v,G(E+i\eta)v\rangle\ge0$ by \cref{lem:green-form-nonneg}. -/)
  (latexEnv := "corollary")]
theorem norm_sq_dotProduct_eigenvector_le_of_abs_sub_le (hH : H.IsHermitian) {E η : ℝ}
    (hη : 0 < η) {u : n → ℂ} {μ : ℝ} (hu : H *ᵥ u = (μ : ℂ) • u) (hμ : |μ - E| ≤ η) (v : n → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤
      2 * η * (star v ⬝ᵥ greenFunction H (E + η * Complex.I) *ᵥ v).im * ∑ j, ‖u j‖ ^ 2 := by
  have him : ((E : ℂ) + η * Complex.I).im = η := by simp
  have h := hH.norm_sq_dotProduct_eigenvector_le (him.symm ▸ hη) hu v
  have hG := hH.im_dotProduct_greenFunction_mulVec_nonneg (him.symm ▸ hη) v
  have hn : ‖(μ : ℂ) - (E + η * Complex.I)‖ ^ 2 ≤ 2 * η * η := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    nlinarith [sq_abs (μ - E), pow_le_pow_left₀ (abs_nonneg _) hμ 2]
  rw [him] at h
  rw [mul_comm]
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hG)
    (sum_nonneg fun _ _ ↦ sq_nonneg _))
  rwa [div_le_iff₀ hη]

end Matrix.IsHermitian

end

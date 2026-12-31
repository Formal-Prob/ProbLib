/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum

import Architect
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# The Green function of a Hermitian matrix

The Green function of a square complex matrix `H` at `z` is `G(z) = (H - z)⁻¹`. This is the sign
convention of random matrix theory; Mathlib's `resolvent` is `(z - H)⁻¹`, see
`Matrix.greenFunction_eq_neg_resolvent`.

The algebraic identities hold for every square matrix `H` and every `z` at which `H - z` is
invertible, and take `IsUnit (H - z • 1)` as hypothesis. For a Hermitian matrix this holds off the
real axis (`Matrix.IsHermitian.isUnit_sub_smul_one`), and more generally off the set of eigenvalues
(`Matrix.IsHermitian.isUnit_sub_smul_one_iff`).

## Main definitions

* `Matrix.greenFunction`: the matrix `(H - z)⁻¹`.

## Main statements

* `Matrix.IsHermitian.isUnit_sub_smul_one`: `H - z` is invertible off the real axis.
* `Matrix.greenFunction_sub_greenFunction`, `Matrix.greenFunction_sub_greenFunction_eq_mul_sub_mul`:
  the resolvent identities in `z` and in `H`.
* `Matrix.IsHermitian.greenFunction_apply`: the spectral decomposition of the entries.
* `Matrix.IsHermitian.norm_greenFunction_le`: the operator norm is at most `1 / |Im z|`.
* `Matrix.hasDerivAt_greenFunction`, `Matrix.hasDerivAt_greenFunction_apply`,
  `Matrix.hasDerivAt_greenFunction_add_smul_apply`: the derivatives in `z` and in `H`.

The operator norm is the one of `Matrix.Norms.L2Operator`.

## Tags

resolvent, Green function, random matrix
-/

@[expose] public section

open Filter Topology ComplexConjugate

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Green function `G(z) = (H - z)⁻¹` of a square complex matrix. It is `0` when `H - z` is not
invertible. -/
@[blueprint "def:green-function"
  (title := /-- Green function -/)
  (statement := /-- For a square complex matrix $H$ and $z\in\mathbb C$ set $G(z)=(H-z)^{-1}$, with the convention $G(z)=0$ if $H-z$ is not invertible. -/)]
noncomputable def greenFunction (H : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  (H - z • 1)⁻¹

/-- The Green function is minus Mathlib's resolvent. -/
@[blueprint "lem:green-resolvent"
  (title := /-- Green function and resolvent -/)
  (statement := /-- The Green function of \cref{def:green-function} is $-(z-H)^{-1}$. -/)
  (proof := /-- Negate the matrix inside the inverse in \cref{def:green-function}. -/)
  (latexEnv := "lemma")]
theorem greenFunction_eq_neg_resolvent (H : Matrix n n ℂ) (z : ℂ) :
    greenFunction H z = -resolvent H z := by
  rw [greenFunction, resolvent, ← nonsing_inv_eq_ringInverse, Algebra.algebraMap_eq_smul_one,
    ← neg_sub (z • 1) H]
  by_cases h : IsUnit (z • (1 : Matrix n n ℂ) - H).det
  · exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ h])
  · rw [nonsing_inv_apply_not_isUnit _ h, neg_zero, nonsing_inv_apply_not_isUnit]
    rwa [← isUnit_iff_isUnit_det, IsUnit.neg_iff, isUnit_iff_isUnit_det]

variable {H H' : Matrix n n ℂ} {z w : ℂ}

/-! ### Invertibility -/

/-- `H - z` is invertible exactly when `z` is not in the spectrum of `H`. -/
@[blueprint "lem:green-unit-spectrum"
  (title := /-- Invertibility off the spectrum -/)
  (statement := /-- For a square complex matrix $H$, the matrix $H-z$ is invertible if and only if $z$ is not in the spectrum of $H$. -/)
  (proof := /-- The spectrum is the set of $z$ for which $z-H$ is not invertible. -/)
  (latexEnv := "lemma")]
theorem isUnit_sub_smul_one_iff_notMem_spectrum :
    IsUnit (H - z • (1 : Matrix n n ℂ)) ↔ z ∉ spectrum ℂ H := by
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one, ← neg_sub, IsUnit.neg_iff]

/-- For a Hermitian matrix, `H - z` is invertible exactly when `z` is not an eigenvalue. -/
@[blueprint "lem:green-unit-eigenvalues"
  (title := /-- Invertibility off the eigenvalues -/)
  (statement := /-- If $H$ is Hermitian with eigenvalues $\lambda_k$, then $H-z$ is invertible if and only if $\lambda_k\ne z$ for every $k$. -/)
  (proof := /-- By \cref{lem:green-unit-spectrum}, since the spectrum is the set of eigenvalues. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.isUnit_sub_smul_one_iff (hH : H.IsHermitian) :
    IsUnit (H - z • (1 : Matrix n n ℂ)) ↔ ∀ k, (hH.eigenvalues k : ℂ) ≠ z := by
  rw [isUnit_sub_smul_one_iff_notMem_spectrum, hH.spectrum_eq_image_range]
  simp

/-- For a Hermitian matrix, `H - z` is invertible off the real axis. -/
@[blueprint "lem:green-unit"
  (title := /-- Invertibility off the real axis -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z\ne0$, then $H-z$ is invertible. -/)
  (proof := /-- The eigenvalues are real, so \cref{lem:green-unit-eigenvalues} applies. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.isUnit_sub_smul_one (hH : H.IsHermitian) (hz : z.im ≠ 0) :
    IsUnit (H - z • (1 : Matrix n n ℂ)) :=
  hH.isUnit_sub_smul_one_iff.2 fun k hk ↦ hz (by rw [← hk, Complex.ofReal_im])

/-- The Green function is a right inverse of `H - z`. -/
@[blueprint "lem:green-right-inverse"
  (title := /-- Right inverse -/)
  (statement := /-- If $H-z$ is invertible, then $(H-z)G(z)=1$, with $G$ from \cref{def:green-function}. -/)
  (proof := /-- Definition of the inverse. -/)
  (latexEnv := "lemma")]
theorem sub_smul_one_mul_greenFunction (hz : IsUnit (H - z • (1 : Matrix n n ℂ))) :
    (H - z • 1) * greenFunction H z = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hz)

/-- The Green function is a left inverse of `H - z`. -/
@[blueprint "lem:green-left-inverse"
  (title := /-- Left inverse -/)
  (statement := /-- If $H-z$ is invertible, then $G(z)(H-z)=1$, with $G$ from \cref{def:green-function}. -/)
  (proof := /-- Definition of the inverse. -/)
  (latexEnv := "lemma")]
theorem greenFunction_mul_sub_smul_one (hz : IsUnit (H - z • (1 : Matrix n n ℂ))) :
    greenFunction H z * (H - z • 1) = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hz)

/-- The identity `H G = 1 + z G`. -/
-- leanbrowse: supporting = left multiplication by the matrix
@[blueprint "lem:green-mul-left"
  (title := /-- The product $HG$ -/)
  (statement := /-- If $H-z$ is invertible, then $HG(z)=1+zG(z)$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- Rearrange \cref{lem:green-right-inverse}. -/)
  (latexEnv := "lemma")]
theorem mul_greenFunction (hz : IsUnit (H - z • (1 : Matrix n n ℂ))) :
    H * greenFunction H z = 1 + z • greenFunction H z := by
  rw [← sub_smul_one_mul_greenFunction hz, sub_mul, smul_mul_assoc, one_mul, sub_add_cancel]

/-- The identity `G H = 1 + z G`. -/
-- leanbrowse: supporting = right multiplication by the matrix
@[blueprint "lem:green-mul-right"
  (title := /-- The product $GH$ -/)
  (statement := /-- If $H-z$ is invertible, then $G(z)H=1+zG(z)$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- Rearrange \cref{lem:green-left-inverse}. -/)
  (latexEnv := "lemma")]
theorem greenFunction_mul (hz : IsUnit (H - z • (1 : Matrix n n ℂ))) :
    greenFunction H z * H = 1 + z • greenFunction H z := by
  rw [← greenFunction_mul_sub_smul_one hz, mul_sub, mul_smul_comm, mul_one, sub_add_cancel]

/-! ### Symmetries and commutation -/

/-- The adjoint of the Green function of `H` at `z` is the Green function of `Hᴴ` at `conj z`. -/
@[blueprint "lem:green-conj-transpose"
  (title := /-- Adjoint of the Green function -/)
  (statement := /-- For every square matrix $H$ and every $z$, the adjoint of $(H-z)^{-1}$ is $(H^*-\bar z)^{-1}$. The inverses are Green functions in the sense of \cref{def:green-function}. -/)
  (proof := /-- The adjoint commutes with the inverse in \cref{def:green-function}. -/)
  (latexEnv := "lemma")]
theorem conjTranspose_greenFunction (H : Matrix n n ℂ) (z : ℂ) :
    (greenFunction H z)ᴴ = greenFunction Hᴴ (conj z) := by
  rw [greenFunction, greenFunction, conjTranspose_nonsing_inv, conjTranspose_sub,
    conjTranspose_smul, conjTranspose_one, Complex.star_def]

/-- For a Hermitian matrix, `G(z)ᴴ = G(conj z)`. -/
@[blueprint "lem:green-adjoint"
  (title := /-- Adjoint for a Hermitian matrix -/)
  (statement := /-- If $H$ is Hermitian, then $G(z)^*=G(\bar z)$ for every $z$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- \cref{lem:green-conj-transpose} with $H^*=H$. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.conjTranspose_greenFunction (hH : H.IsHermitian) (z : ℂ) :
    (greenFunction H z)ᴴ = greenFunction H (conj z) := by
  rw [Matrix.conjTranspose_greenFunction, hH.eq]

/-- The transpose of the Green function of `H` is the Green function of `Hᵀ`. -/
@[blueprint "lem:green-transpose"
  (title := /-- Transpose of the Green function -/)
  (statement := /-- For every square matrix $H$ and every $z$, the transpose of $(H-z)^{-1}$ is $(H^{\mathsf T}-z)^{-1}$. The inverses are Green functions in the sense of \cref{def:green-function}. -/)
  (proof := /-- The transpose commutes with the inverse in \cref{def:green-function}. -/)
  (latexEnv := "lemma")]
theorem transpose_greenFunction (H : Matrix n n ℂ) (z : ℂ) :
    (greenFunction H z)ᵀ = greenFunction Hᵀ z := by
  rw [greenFunction, greenFunction, transpose_nonsing_inv, transpose_sub, transpose_smul,
    transpose_one]

/-- The Green function of a symmetric matrix is symmetric. A real symmetric matrix is a Hermitian
matrix with this property. -/
@[blueprint "lem:green-symmetric"
  (title := /-- Real symmetric matrices -/)
  (statement := /-- If $H^{\mathsf T}=H$, in particular if $H$ is real symmetric, then $G(z)^{\mathsf T}=G(z)$ for every $z$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- \cref{lem:green-transpose}. -/)
  (latexEnv := "lemma")]
theorem IsSymm.greenFunction (hH : H.IsSymm) (z : ℂ) : (greenFunction H z).IsSymm := by
  rw [IsSymm, transpose_greenFunction, hH.eq]

omit [Fintype n] [DecidableEq n] in
/-- A Hermitian matrix with real entries is symmetric. -/
@[blueprint "lem:hermitian-real-symmetric"
  (title := /-- Hermitian matrices with real entries -/)
  (statement := /-- A Hermitian matrix whose entries have imaginary part zero is symmetric. -/)
  (proof := /-- $h_{ji}=\overline{h_{ij}}=h_{ij}$. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.isSymm_of_im_eq_zero (hH : H.IsHermitian) (h : ∀ i j, (H i j).im = 0) :
    H.IsSymm := by
  ext i j
  rw [transpose_apply, ← hH.apply i j, Complex.star_def, Complex.conj_eq_iff_im.2 (h j i)]

/-- The Green functions of commuting matrices commute, at any two spectral parameters. -/
@[blueprint "lem:green-commute"
  (title := /-- Commutation of Green functions -/)
  (statement := /-- If $HH'=H'H$, then $(H-z)^{-1}$ and $(H'-w)^{-1}$ commute for all $z,w\in\mathbb C$. In particular $G(z)G(w)=G(w)G(z)$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- $H-z$ and $H'-w$ commute, and $(AB)^{-1}=B^{-1}A^{-1}$ for all square matrices. -/)
  (latexEnv := "lemma")]
theorem commute_greenFunction (h : Commute H H') (z w : ℂ) :
    Commute (greenFunction H z) (greenFunction H' w) := by
  have hc : Commute (H - z • 1) (H' - w • 1) :=
    ((h.sub_right ((Commute.one_right H).smul_right w))).sub_left
      (((Commute.one_left H').smul_left z).sub_right
        (((Commute.one_left _).smul_left z).smul_right w))
  rw [Commute, SemiconjBy, greenFunction, greenFunction, ← mul_inv_rev, ← mul_inv_rev, hc.eq]

/-- A matrix commutes with its Green function. -/
@[blueprint "lem:green-commute-self"
  (title := /-- $H$ commutes with $G$ -/)
  (statement := /-- For every square matrix $H$ and every $z$, $HG(z)=G(z)H$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- Both products equal $1+zG(z)$ by \cref{lem:green-mul-left} and \cref{lem:green-mul-right}; if $H-z$ is not invertible, then $G(z)=0$. -/)
  (latexEnv := "lemma")]
theorem commute_self_greenFunction (H : Matrix n n ℂ) (z : ℂ) : Commute H (greenFunction H z) := by
  by_cases hz : IsUnit (H - z • (1 : Matrix n n ℂ))
  · rw [Commute, SemiconjBy, mul_greenFunction hz, greenFunction_mul hz]
  · rw [greenFunction, nonsing_inv_apply_not_isUnit _ (by rwa [← isUnit_iff_isUnit_det])]
    exact Commute.zero_right H

/-- **The Green function under a change of scale.** There is no condition on `A - z`: if it is not invertible,
then both sides are `0`. -/
@[blueprint "lem:green-smul"
  (title := /-- The Green function under a change of scale -/)
  (statement := /-- For every square matrix $A$, $z\in\mathbb C$ and $c\in\mathbb R\setminus\{0\}$, $(cA-cz)^{-1}=c^{-1}(A-z)^{-1}$, for the Green functions of \cref{def:green-function}. -/)
  (proof := /-- $cA-cz=c(A-z)$. -/)
  (latexEnv := "lemma")]
theorem greenFunction_smul_mul (A : Matrix n n ℂ) (z : ℂ) {c : ℝ} (hc : c ≠ 0) :
    greenFunction (c • A) (c * z) = (c : ℂ)⁻¹ • greenFunction A z := by
  have h : c • A - ((c : ℂ) * z) • (1 : Matrix n n ℂ) = (c : ℂ) • (A - z • 1) := by
    rw [smul_sub, smul_smul]
    rfl
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have : Invertible (c : ℂ) := invertibleOfNonzero hc'
  unfold greenFunction
  rw [h]
  by_cases hu : IsUnit (A - z • (1 : Matrix n n ℂ)).det
  · rw [Matrix.inv_smul _ _ hu, invOf_eq_inv]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hu, Matrix.nonsing_inv_apply_not_isUnit, smul_zero]
    rw [Matrix.det_smul]
    simpa [hc'] using hu

/-! ### Resolvent identities -/

/-- **Resolvent identity** for two matrices and two spectral parameters. -/
@[blueprint "lem:green-resolvent-identity-general"
  (title := /-- General resolvent identity -/)
  (statement := /-- If $H-z$ and $H'-w$ are invertible, then $(H-z)^{-1}-(H'-w)^{-1}=(H-z)^{-1}\bigl((H'-w)-(H-z)\bigr)(H'-w)^{-1}$. The inverses are Green functions in the sense of \cref{def:green-function}. -/)
  (proof := /-- This is the formula $A^{-1}-B^{-1}=A^{-1}(B-A)B^{-1}$. -/)
  (latexEnv := "lemma")]
theorem greenFunction_sub_greenFunction_eq_mul (hz : IsUnit (H - z • (1 : Matrix n n ℂ)))
    (hw : IsUnit (H' - w • (1 : Matrix n n ℂ))) :
    greenFunction H z - greenFunction H' w =
      greenFunction H z * ((H' - w • 1) - (H - z • 1)) * greenFunction H' w :=
  Matrix.inv_sub_inv (iff_of_true hz hw)

/-- **Resolvent identity** in the spectral parameter. -/
@[blueprint "lem:green-resolvent-identity"
  (title := /-- Resolvent identity in the spectral parameter -/)
  (statement := /-- If $H-z$ and $H-w$ are invertible, then $G(z)-G(w)=(z-w)G(z)G(w)$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- \cref{lem:green-resolvent-identity-general} with equal matrices. -/)
  (latexEnv := "lemma")]
theorem greenFunction_sub_greenFunction (hz : IsUnit (H - z • (1 : Matrix n n ℂ)))
    (hw : IsUnit (H - w • (1 : Matrix n n ℂ))) :
    greenFunction H z - greenFunction H w =
      (z - w) • (greenFunction H z * greenFunction H w) := by
  rw [greenFunction_sub_greenFunction_eq_mul hz hw, sub_sub_sub_cancel_left, ← sub_smul,
    mul_smul_comm, mul_one, smul_mul_assoc]

/-- **Resolvent identity** in the matrix. -/
@[blueprint "lem:green-resolvent-identity-matrix"
  (title := /-- Resolvent identity in the matrix -/)
  (statement := /-- If $H-z$ and $H'-z$ are invertible, then $(H-z)^{-1}-(H'-z)^{-1}=(H-z)^{-1}(H'-H)(H'-z)^{-1}$. The inverses are Green functions in the sense of \cref{def:green-function}. -/)
  (proof := /-- \cref{lem:green-resolvent-identity-general} with equal spectral parameters. -/)
  (latexEnv := "lemma")]
theorem greenFunction_sub_greenFunction_eq_mul_sub_mul (hz : IsUnit (H - z • (1 : Matrix n n ℂ)))
    (hz' : IsUnit (H' - z • (1 : Matrix n n ℂ))) :
    greenFunction H z - greenFunction H' z =
      greenFunction H z * (H' - H) * greenFunction H' z := by
  rw [greenFunction_sub_greenFunction_eq_mul hz hz', sub_sub_sub_cancel_right]

/-! ### Spectral decomposition -/

/-- **Spectral decomposition** of the Green function, in matrix form. -/
@[blueprint "lem:green-diagonalization"
  (title := /-- Diagonalisation of the Green function -/)
  (statement := /-- Let $H$ be Hermitian with eigenvalues $\lambda_k$, let $U$ be the unitary matrix of eigenvectors, and let $H-z$ be invertible. Then $G(z)=U\operatorname{diag}\bigl((\lambda_k-z)^{-1}\bigr)U^*$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- By the spectral theorem $H-z=U\operatorname{diag}(\lambda_k-z)U^*$, and $\lambda_k\ne z$ by \cref{lem:green-unit-eigenvalues}. Multiply with the claimed inverse. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.greenFunction_eq_conjStarAlgAut (hH : H.IsHermitian)
    (hz : IsUnit (H - z • (1 : Matrix n n ℂ))) :
    greenFunction H z = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
      (diagonal fun k ↦ ((hH.eigenvalues k : ℂ) - z)⁻¹) := by
  have hd (k : n) : (hH.eigenvalues k : ℂ) - z ≠ 0 :=
    sub_ne_zero.2 (hH.isUnit_sub_smul_one_iff.1 hz k)
  have hs : H - z • 1 = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
      (diagonal fun k ↦ (hH.eigenvalues k : ℂ) - z) := by
    have : (diagonal fun k ↦ (hH.eigenvalues k : ℂ) - z) =
        diagonal (RCLike.ofReal ∘ hH.eigenvalues) - z • (1 : Matrix n n ℂ) := by
      rw [smul_one_eq_diagonal, diagonal_sub]
      rfl
    rw [this, map_sub, map_smul, map_one, ← hH.spectral_theorem]
  refine inv_eq_right_inv ?_
  rw [hs, ← map_mul, diagonal_mul_diagonal]
  simp [hd]

/-- **Spectral decomposition** of the entries of the Green function. -/
@[blueprint "prop:green-spectral"
  (title := /-- Spectral decomposition of the entries -/)
  (statement := /-- Let $H$ be Hermitian with eigenvalues $\lambda_k$ and orthonormal eigenvectors $u_k$, and let $H-z$ be invertible. Then $G_{ij}(z)=\sum_k\frac{u_k(i)\overline{u_k(j)}}{\lambda_k-z}$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- Take entries in \cref{lem:green-diagonalization}. -/)
  (latexEnv := "proposition")]
theorem IsHermitian.greenFunction_apply (hH : H.IsHermitian)
    (hz : IsUnit (H - z • (1 : Matrix n n ℂ))) (i j : n) :
    greenFunction H z i j = ∑ k, hH.eigenvectorBasis k i * conj (hH.eigenvectorBasis k j) /
      (hH.eigenvalues k - z) := by
  rw [hH.greenFunction_eq_conjStarAlgAut hz, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_diagonal, star_apply, eigenvectorUnitary_apply, eigenvectorUnitary_apply,
    Complex.star_def]
  ring

/-- The trace of the Green function is the sum of `1 / (λ - z)` over the eigenvalues. -/
@[blueprint "lem:green-trace"
  (title := /-- Trace of the Green function -/)
  (statement := /-- If $H$ is Hermitian with eigenvalues $\lambda_k$ and $H-z$ is invertible, then $\operatorname{tr}G(z)=\sum_k(\lambda_k-z)^{-1}$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- The trace is invariant under the conjugation in \cref{lem:green-diagonalization}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.trace_greenFunction (hH : H.IsHermitian)
    (hz : IsUnit (H - z • (1 : Matrix n n ℂ))) :
    (greenFunction H z).trace = ∑ k, ((hH.eigenvalues k : ℂ) - z)⁻¹ := by
  rw [hH.greenFunction_eq_conjStarAlgAut hz, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]

/-- **Spectral decomposition** of the quadratic form of the Green function. -/
@[blueprint "lem:green-spectral-form"
  (title := /-- Spectral decomposition of the quadratic form -/)
  (statement := /-- Let $H$ be Hermitian with eigenvalues $\lambda_k$ and orthonormal eigenvectors $u_k$, and let $H-z$ be invertible. Then $\langle v,G(z)v\rangle=\sum_k\frac{|\langle u_k,v\rangle|^2}{\lambda_k-z}$ for every vector $v$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- Insert \cref{lem:green-diagonalization}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.dotProduct_greenFunction_mulVec (hH : H.IsHermitian)
    (hz : IsUnit (H - z • (1 : Matrix n n ℂ))) (v : n → ℂ) :
    star v ⬝ᵥ greenFunction H z *ᵥ v =
      ∑ k, (‖star ⇑(hH.eigenvectorBasis k) ⬝ᵥ v‖ ^ 2 : ℝ) / ((hH.eigenvalues k : ℂ) - z) := by
  set U : Matrix n n ℂ := hH.eigenvectorUnitary.val
  have hU (k : n) : (star U *ᵥ v) k = star ⇑(hH.eigenvectorBasis k) ⬝ᵥ v := rfl
  rw [hH.greenFunction_eq_conjStarAlgAut hz, Unitary.conjStarAlgAut_apply, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_mulVec, ← star_star (star v ᵥ* U), star_vecMul, star_star]
  simp only [dotProduct, Pi.star_apply, mulVec_diagonal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← star_eq_conjTranspose, hU, Complex.star_def, Complex.ofReal_pow, ← Complex.conj_mul']
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  ring

/-! ### Norm bounds -/

section Norm

open scoped Matrix.Norms.L2Operator

/-- The operator norm of the Green function is at most the inverse of the distance from `z` to the
eigenvalues. -/
@[blueprint "lem:green-norm-distance"
  (title := /-- Norm bound by the distance to the spectrum -/)
  (statement := /-- Let $H$ be Hermitian and $\delta>0$ with $|\lambda_k-z|\ge\delta$ for every eigenvalue $\lambda_k$. Then $\|G(z)\|\le1/\delta$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- $H-z$ is invertible by \cref{lem:green-unit-eigenvalues}. The norm is invariant under the conjugation in \cref{lem:green-diagonalization}, and a diagonal matrix has the largest modulus of its entries as norm. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.norm_greenFunction_le_inv (hH : H.IsHermitian) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ k, δ ≤ ‖(hH.eigenvalues k : ℂ) - z‖) : ‖greenFunction H z‖ ≤ δ⁻¹ := by
  have hz : IsUnit (H - z • (1 : Matrix n n ℂ)) := hH.isUnit_sub_smul_one_iff.2 fun k hk ↦ by
    simpa [hk, hδ.not_ge] using h k
  rw [hH.greenFunction_eq_conjStarAlgAut hz, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.2 hδ.le)).2 fun k ↦ ?_
  rw [norm_inv]
  exact inv_anti₀ hδ (h k)

/-- The operator norm of the Green function is at most `1 / |Im z|`. For real `z` the right-hand
side is `0` by convention, hence the hypothesis. -/
@[blueprint "prop:green-norm"
  (title := /-- Norm bound -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z\ne0$, then $\|G(z)\|\le1/|\operatorname{Im}z|$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- \cref{lem:green-norm-distance}, since the eigenvalues are real and so $|\lambda_k-z|\ge|\operatorname{Im}z|$. -/)
  (latexEnv := "proposition")]
theorem IsHermitian.norm_greenFunction_le (hH : H.IsHermitian) (hz : z.im ≠ 0) :
    ‖greenFunction H z‖ ≤ |z.im|⁻¹ :=
  hH.norm_greenFunction_le_inv (abs_pos.2 hz) fun k ↦ by
    simpa using Complex.abs_im_le_norm ((hH.eigenvalues k : ℂ) - z)

/-- Every entry of the Green function is at most `1 / |Im z|`. -/
@[blueprint "lem:green-entry-norm"
  (title := /-- Entry bound -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z\ne0$, then $|G_{ij}(z)|\le1/|\operatorname{Im}z|$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- Entries are bounded by the operator norm. Use \cref{prop:green-norm}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.norm_greenFunction_apply_le (hH : H.IsHermitian) (hz : z.im ≠ 0) (i j : n) :
    ‖greenFunction H z i j‖ ≤ |z.im|⁻¹ :=
  (norm_apply_le_l2_opNorm _ i j).trans (hH.norm_greenFunction_le hz)

end Norm

/-! ### Continuity and derivatives -/

/-- The Green function is jointly continuous in `H` and `z` where `H - z` is invertible. -/
@[blueprint "lem:green-continuous"
  (title := /-- Joint continuity -/)
  (statement := /-- The map $(H,z)\mapsto(H-z)^{-1}$ is continuous at every $(H,z)$ for which $H-z$ is invertible. The inverses are Green functions in the sense of \cref{def:green-function}. -/)
  (proof := /-- The inverse is the adjugate divided by the determinant, which does not vanish. -/)
  (latexEnv := "lemma")]
theorem continuousAt_greenFunction (hz : IsUnit (H - z • (1 : Matrix n n ℂ))) :
    ContinuousAt (fun p : Matrix n n ℂ × ℂ ↦ greenFunction p.1 p.2) (H, z) := by
  have hdet : (H - z • (1 : Matrix n n ℂ)).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 hz).ne_zero
  have hinv : ContinuousAt (Inv.inv : Matrix n n ℂ → _) (H - z • 1) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  exact ContinuousAt.comp (f := fun p : Matrix n n ℂ × ℂ ↦ p.1 - p.2 • (1 : Matrix n n ℂ))
    (x := (H, z)) hinv (by fun_prop)

/-- The derivative of an entry of the Green function along a line `H + t V`. The parameter `t` may
be real or complex. -/
@[blueprint "prop:green-deriv-matrix"
  (title := /-- Derivative in the matrix -/)
  (statement := /-- Let $V$ be a square matrix and $t_0$ a real or complex number for which $H+t_0V-z$ is invertible, with inverse $G$. Then $\frac{d}{dt}\bigl((H+tV-z)^{-1}\bigr)_{ij}\big|_{t=t_0}=-(GVG)_{ij}$. The inverses are Green functions in the sense of \cref{def:green-function}. -/)
  (proof := /-- By \cref{lem:green-resolvent-identity-matrix} the difference quotient is $-(G_tVG)_{ij}$, where $G_t$ is the Green function of $H+tV$; pass to the limit with \cref{lem:green-continuous}. -/)
  (latexEnv := "proposition")]
theorem hasDerivAt_greenFunction_add_smul_apply {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
    (V : Matrix n n ℂ) {t₀ : 𝕜} (hz : IsUnit (H + t₀ • V - z • (1 : Matrix n n ℂ))) (i j : n) :
    HasDerivAt (fun t : 𝕜 ↦ greenFunction (H + t • V) z i j)
      (-(greenFunction (H + t₀ • V) z * V * greenFunction (H + t₀ • V) z) i j) t₀ := by
  have hc : ContinuousAt (fun t : 𝕜 ↦ greenFunction (H + t • V) z) t₀ :=
    ContinuousAt.comp (f := fun t : 𝕜 ↦ (H + t • V, z)) (continuousAt_greenFunction hz)
      (by fun_prop)
  have hu : ∀ᶠ t in 𝓝 t₀, IsUnit (H + t • V - z • (1 : Matrix n n ℂ)) := by
    have hd : Continuous fun t : 𝕜 ↦ (H + t • V - z • (1 : Matrix n n ℂ)).det := by fun_prop
    filter_upwards [hd.continuousAt.eventually_ne ((isUnit_iff_isUnit_det _).1 hz).ne_zero]
      with w hw using (isUnit_iff_isUnit_det _).2 hw.isUnit
  rw [hasDerivAt_iff_tendsto_slope]
  set G := greenFunction (H + t₀ • V) z
  have ht : Tendsto (fun t : 𝕜 ↦ -(greenFunction (H + t • V) z * V * G) i j) (𝓝[≠] t₀)
      (𝓝 (-(G * V * G) i j)) := by
    have : ContinuousAt (fun t : 𝕜 ↦ (greenFunction (H + t • V) z * V * G) i j) t₀ :=
      ((continuous_id.matrix_elem i j).continuousAt).comp
        ((hc.mul continuousAt_const).mul continuousAt_const)
    exact this.neg.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hne
  have hV : H + t₀ • V - (H + t • V) = -((t - t₀) • V) := by
    rw [add_sub_add_left_eq_sub, ← sub_smul, ← neg_sub t, neg_smul]
  rw [slope_def_module, ← Matrix.sub_apply, greenFunction_sub_greenFunction_eq_mul_sub_mul ht hz,
    hV, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, Matrix.neg_apply,
    Matrix.smul_apply, smul_neg, inv_smul_smul₀ (sub_ne_zero.2 hne)]

/-- The derivative of an entry of the Green function in `z` is the entry of `G(z)²`. -/
@[blueprint "lem:green-deriv"
  (title := /-- Derivative in the spectral parameter -/)
  (statement := /-- If $H-z$ is invertible, then $\frac{d}{dz}G_{ij}(z)=(G(z)^2)_{ij}$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- $G(z)$ is the Green function of $H-z\cdot1$ at $0$, so \cref{prop:green-deriv-matrix} applies with $V=-1$. -/)
  (latexEnv := "lemma")]
theorem hasDerivAt_greenFunction_apply (hz : IsUnit (H - z • (1 : Matrix n n ℂ))) (i j : n) :
    HasDerivAt (fun w ↦ greenFunction H w i j) ((greenFunction H z * greenFunction H z) i j) z := by
  have hs (w : ℂ) : greenFunction (H + -(w • 1)) 0 = greenFunction H w := by
    simp [greenFunction, sub_eq_add_neg]
  have h := hasDerivAt_greenFunction_add_smul_apply (H := H) (z := 0) (-1) (t₀ := z)
    (by simpa [← sub_eq_add_neg] using hz) i j
  simpa [hs] using h

open scoped Matrix.Norms.L2Operator in
/-- The Green function is differentiable in the spectral parameter with derivative `G(z)²`. For a
single entry see `Matrix.hasDerivAt_greenFunction_apply`. -/
@[blueprint "lem:green-deriv-matrix-valued"
  (title := /-- Derivative of the resolvent as a matrix -/)
  (statement := /-- If $H-z$ is invertible, then $G$ is differentiable at $z$ in operator norm with derivative $G(z)^2$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- The derivative of the resolvent in a Banach algebra. -/)
  (latexEnv := "lemma")]
theorem hasDerivAt_greenFunction (hz : IsUnit (H - z • (1 : Matrix n n ℂ))) :
    HasDerivAt (greenFunction H) (greenFunction H z * greenFunction H z) z := by
  have h0 : greenFunction H = -resolvent H := funext fun y ↦ greenFunction_eq_neg_resolvent H y
  have h : z ∈ resolventSet ℂ H := by
    rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one, ← neg_sub]
    exact hz.neg
  rw [h0]
  simpa [pow_two] using (spectrum.hasDerivAt_resolvent_const_left h).neg

end Matrix

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import ProbLib.LinearAlgebra.Resolvent.Basic

import Architect
import ProbLib.LinearAlgebra.HilbertSchmidt

/-!
# The Ward identity

For a Hermitian matrix `H` and `G = (H - z)⁻¹` one has `Im G = Im z • G Gᴴ`, where `Im` is the
imaginary part of a matrix in the sense of star algebras (Mathlib's `ℑ`). The diagonal entries of
this identity are the Ward identity `∑ j, |G i j| ^ 2 = Im (G i i) / Im z`. It gives the positivity
of the imaginary part, and controls how the entries of `G (E + i η)` grow when `η` is lowered.

## Main statements

* `Matrix.IsHermitian.imaginaryPart_greenFunction`: `ℑ G = Im z • G Gᴴ`.
* `Matrix.IsHermitian.sum_norm_sq_greenFunction`: the Ward identity.
* `Matrix.IsHermitian.im_dotProduct_greenFunction_mulVec`,
  `Matrix.IsHermitian.im_dotProduct_greenFunction_mulVec_eq_vecMul`: the Ward identity in any
  direction.
* `Matrix.IsHermitian.posDef_imaginaryPart_greenFunction`: the imaginary part is positive definite
  in the upper half-plane.
* `Matrix.IsHermitian.norm_dotProduct_greenFunction_mulVec_le_of_le`: bounds at height `η`
  for two directions give a bound at any lower height `η'` with a factor `η / η'`.

## Tags

resolvent, Green function, Ward identity
-/

public section

open ComplexConjugate ComplexOrder ComplexStarModule Set

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} {z w : ℂ}

/-! ### The Ward identity -/

omit [DecidableEq n] in
/-- The quadratic form of the adjoint is the complex conjugate of the quadratic form. -/
-- leanbrowse: supporting = quadratic form of the adjoint
@[blueprint "lem:adjoint-form"
  (title := /-- Quadratic form of the adjoint -/)
  (statement := /-- For every square complex matrix $A$ and every vector $v$, $\langle v,A^*v\rangle=\overline{\langle v,Av\rangle}$. -/)
  (proof := /-- Move $A^*$ to the left factor. -/)
  (latexEnv := "lemma")]
theorem dotProduct_conjTranspose_mulVec_self (A : Matrix n n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ Aᴴ *ᵥ v = conj (star v ⬝ᵥ A *ᵥ v) := by
  rw [dotProduct_mulVec, ← star_mulVec, ← Complex.star_def, star_dotProduct]

/-- If `H - z` is invertible and `H` is Hermitian, then `H - conj z` is invertible. -/
@[blueprint "lem:green-unit-conj"
  (title := /-- Invertibility at the conjugate parameter -/)
  (statement := /-- If $H$ is Hermitian and $H-z$ is invertible, then $H-\bar z$ is invertible. -/)
  (proof := /-- It is the adjoint of $H-z$. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.isUnit_sub_conj_smul_one (hH : H.IsHermitian)
    (hz : IsUnit (H - z • (1 : Matrix n n ℂ))) : IsUnit (H - conj z • (1 : Matrix n n ℂ)) := by
  simpa [star_eq_conjTranspose, hH.eq] using hz.star

/-- **Ward identity** in matrix form, `Im G = Im z • G Gᴴ`. -/
@[blueprint "prop:ward-matrix"
  (title := /-- Ward identity, matrix form -/)
  (statement := /-- If $H$ is Hermitian and $H-z$ is invertible, then $\operatorname{Im}G(z)=\frac1{2i}(G(z)-G(z)^*)=\operatorname{Im}z\;G(z)G(z)^*$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- By \cref{lem:green-adjoint} and \cref{lem:green-resolvent-identity}, $G(z)-G(z)^*=G(z)-G(\bar z)=(z-\bar z)G(z)G(\bar z)$. -/)
  (latexEnv := "proposition")]
theorem IsHermitian.imaginaryPart_greenFunction (hH : H.IsHermitian)
    (hz : IsUnit (H - z • (1 : Matrix n n ℂ))) :
    (ℑ (greenFunction H z) : Matrix n n ℂ) =
      z.im • (greenFunction H z * (greenFunction H z)ᴴ) := by
  rw [imaginaryPart_apply_coe, star_eq_conjTranspose, hH.conjTranspose_greenFunction,
    greenFunction_sub_greenFunction hz (hH.isUnit_sub_conj_smul_one hz), Complex.sub_conj]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  linear_combination -(z.im : ℂ) *
    (greenFunction H z * greenFunction H (conj z)) i j * Complex.I_mul_I

/-- The factors of the Ward identity commute: `G Gᴴ = Gᴴ G`. -/
@[blueprint "lem:green-normal"
  (title := /-- The Green function is normal -/)
  (statement := /-- If $H$ is Hermitian, then $G(z)G(z)^*=G(z)^*G(z)$ for every $z$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- \cref{lem:green-adjoint} and \cref{lem:green-commute}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.commute_greenFunction_conjTranspose (hH : H.IsHermitian) (z : ℂ) :
    Commute (greenFunction H z) (greenFunction H z)ᴴ := by
  rw [hH.conjTranspose_greenFunction]
  exact commute_greenFunction (Commute.refl H) _ _

omit [DecidableEq n] in
/-- The quadratic form of `Aᴴ A` is a sum of squares. -/
@[blueprint "lem:gram-form"
  (title := /-- Quadratic form of $A^*A$ -/)
  (statement := /-- For every square complex matrix $A$ and every vector $v$, $\langle v,A^*Av\rangle=\sum_i|(Av)_i|^2$. -/)
  (proof := /-- Move $A^*$ to the left factor. -/)
  (latexEnv := "lemma")]
private theorem dotProduct_conjTranspose_mul_self_mulVec (A : Matrix n n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ (Aᴴ * A) *ᵥ v = (∑ i, ‖(A *ᵥ v) i‖ ^ 2 : ℝ) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, dotProduct, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- **Ward identity** for the quadratic form: `Im ⟨v, G v⟩ = Im z ‖G v‖²`. -/
@[blueprint "prop:ward-form"
  (title := /-- Ward identity for the quadratic form -/)
  (statement := /-- If $H$ is Hermitian and $H-z$ is invertible, then $\operatorname{Im}\langle v,G(z)v\rangle=\operatorname{Im}z\,\|G(z)v\|^2$ for every vector $v$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- By \cref{lem:green-adjoint}, \cref{lem:green-resolvent-identity} and \cref{lem:green-commute}, $G-G^*=2i\operatorname{Im}z\,G^*G$. Take the quadratic form at $v$ and use \cref{lem:adjoint-form} and \cref{lem:gram-form}. -/)
  (latexEnv := "proposition")]
theorem IsHermitian.im_dotProduct_greenFunction_mulVec (hH : H.IsHermitian)
    (hz : IsUnit (H - z • (1 : Matrix n n ℂ))) (v : n → ℂ) :
    (star v ⬝ᵥ greenFunction H z *ᵥ v).im = z.im * ∑ i, ‖(greenFunction H z *ᵥ v) i‖ ^ 2 := by
  set G := greenFunction H z
  have h : G - Gᴴ = (2 * z.im * Complex.I) • (Gᴴ * G) := by
    rw [hH.conjTranspose_greenFunction, greenFunction_sub_greenFunction hz
      (hH.isUnit_sub_conj_smul_one hz), Complex.sub_conj,
      (commute_greenFunction (Commute.refl H) _ _).eq]
    push_cast
    rfl
  have h2 := congrArg (fun A : Matrix n n ℂ ↦ (star v ⬝ᵥ A *ᵥ v).im) h
  simp only [sub_mulVec, dotProduct_sub, dotProduct_conjTranspose_mulVec_self, smul_mulVec,
    dotProduct_smul, dotProduct_conjTranspose_mul_self_mulVec, Complex.sub_im,
    Complex.conj_im, smul_eq_mul] at h2
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat] at h2
  linarith

/-- **Ward identity** for the quadratic form, with the vector on the left:
`Im ⟨v, G v⟩ = Im z ‖v* G‖²`. -/
@[blueprint "lem:ward-form-left"
  (title := /-- Ward identity for the quadratic form, vector on the left -/)
  (statement := /-- If $H$ is Hermitian and $H-z$ is invertible, then $\operatorname{Im}\langle v,G(z)v\rangle=\operatorname{Im}z\,\|v^*G(z)\|^2$ for every vector $v$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- Apply \cref{prop:ward-form} at $\bar z$, where $H-\bar z$ is invertible by \cref{lem:green-unit-conj}, and use \cref{lem:green-adjoint} and \cref{lem:adjoint-form}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.im_dotProduct_greenFunction_mulVec_eq_vecMul (hH : H.IsHermitian)
    (hz : IsUnit (H - z • (1 : Matrix n n ℂ))) (v : n → ℂ) :
    (star v ⬝ᵥ greenFunction H z *ᵥ v).im = z.im * ∑ i, ‖(star v ᵥ* greenFunction H z) i‖ ^ 2 := by
  have h := hH.im_dotProduct_greenFunction_mulVec (hH.isUnit_sub_conj_smul_one hz) v
  rw [← hH.conjTranspose_greenFunction, dotProduct_conjTranspose_mulVec_self, Complex.conj_im,
    Complex.conj_im, neg_mul, neg_inj] at h
  rw [h, ← star_star (star v ᵥ* greenFunction H z), star_vecMul, star_star]
  simp only [Pi.star_apply, norm_star]

/-- **Ward identity** for a row of the Green function. For real `z` off the spectrum the
identity fails: the right-hand side is `0` by convention, the left-hand side is positive. -/
@[blueprint "thm:ward"
  (title := /-- Ward identity -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z\ne0$, then $\sum_j|G_{ij}(z)|^2=\operatorname{Im}G_{ii}(z)/\operatorname{Im}z$ for every $i$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- The diagonal entry $(i,i)$ of \cref{prop:ward-matrix}. -/)
  (latexEnv := "theorem")]
theorem IsHermitian.sum_norm_sq_greenFunction (hH : H.IsHermitian) (hz : z.im ≠ 0) (i : n) :
    ∑ j, ‖greenFunction H z i j‖ ^ 2 = (greenFunction H z i i).im / z.im := by
  have h := congrArg (fun A : Matrix n n ℂ ↦ (A i i).re)
    (hH.imaginaryPart_greenFunction (hH.isUnit_sub_smul_one hz))
  rw [imaginaryPart_apply_coe] at h
  simp only [Matrix.smul_apply, Matrix.sub_apply, star_apply, Matrix.mul_apply,
    conjTranspose_apply, Complex.star_def, Complex.mul_conj',
    ← Complex.ofReal_pow, ← Complex.ofReal_sum] at h
  rw [eq_div_iff hz]
  simp [-Complex.ofReal_pow] at h
  linarith

/-- **Ward identity** for a column of the Green function. -/
@[blueprint "lem:ward-column"
  (title := /-- Ward identity for columns -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z\ne0$, then $\sum_j|G_{ji}(z)|^2=\operatorname{Im}G_{ii}(z)/\operatorname{Im}z$ for every $i$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- Apply \cref{thm:ward} at $\bar z$ and use \cref{lem:green-adjoint}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.sum_norm_sq_greenFunction_col (hH : H.IsHermitian) (hz : z.im ≠ 0) (i : n) :
    ∑ j, ‖greenFunction H z j i‖ ^ 2 = (greenFunction H z i i).im / z.im := by
  have h := hH.sum_norm_sq_greenFunction (z := conj z) (by simpa using hz) i
  rw [← hH.conjTranspose_greenFunction] at h
  simpa using h

/-- The Ward identity for the sum of all squared entries. -/
-- leanbrowse: supporting = ward identity, summed
@[blueprint "lem:ward-sum"
  (title := /-- Ward identity, summed -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z\ne0$, then $\sum_{ij}|G_{ij}(z)|^2=\operatorname{Im}\operatorname{tr}G(z)/\operatorname{Im}z$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- Sum \cref{thm:ward} over the rows. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.sum_sum_norm_sq_greenFunction (hH : H.IsHermitian) (hz : z.im ≠ 0) :
    ∑ i, ∑ j, ‖greenFunction H z i j‖ ^ 2 = (greenFunction H z).trace.im / z.im := by
  simp only [hH.sum_norm_sq_greenFunction hz, ← Finset.sum_div, trace, diag_apply, Complex.im_sum]

open scoped Matrix.Norms.L2Operator in
/-- Entries of `G` against those of `G * diagonal c * G`, in Hilbert–Schmidt norm. -/
-- leanbrowse: supporting = pairing of resolvent products
@[blueprint "lem:green-hs-pairing"
  (title := /-- Pairing of resolvent products -/)
  (statement := /-- Let $H$ be Hermitian, $\eta=\operatorname{Im}z>0$ and $|c_a|\le\gamma$. With $K=G\operatorname{diag}(c)G$, both $\sum_{ab}|G_{ba}||K_{ab}|$ and $\sum_{ab}|G_{ba}||K_{ba}|$ are at most $\gamma\operatorname{Im}\operatorname{tr}G/\eta^2$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- \cref{lem:hs-cauchy-schwarz}, \cref{lem:hs-mul-left} with $\|G\operatorname{diag}(c)\|\le\gamma/\eta$, and \cref{lem:ward-sum}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.sum_norm_greenFunction_mul_norm_conj_diagonal_le (hH : H.IsHermitian)
    (hz : 0 < z.im) {c : n → ℂ} {γ : ℝ} (hγ : 0 ≤ γ) (hc : ∀ a, ‖c a‖ ≤ γ) :
    let G := greenFunction H z
    (∑ a, ∑ b, ‖G b a‖ * ‖(G * diagonal c * G) a b‖ ≤ γ * (G.trace.im / z.im ^ 2)) ∧
      ∑ a, ∑ b, ‖G b a‖ * ‖(G * diagonal c * G) b a‖ ≤ γ * (G.trace.im / z.im ^ 2) := by
  intro G
  set S := G.trace.im / z.im with hS
  have hG : ∑ a, ∑ b, ‖G a b‖ ^ 2 = S := hH.sum_sum_norm_sq_greenFunction hz.ne'
  have hG' : ∑ a, ∑ b, ‖Gᵀ a b‖ ^ 2 = S := by rw [← hG, Finset.sum_comm]; rfl
  have hS0 : 0 ≤ S := hG ▸ by positivity
  have hop : ‖G * diagonal c‖ ≤ z.im⁻¹ * γ := by
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (inv_nonneg.2 hz.le))
    · exact (hH.norm_greenFunction_le hz.ne').trans_eq (by rw [abs_of_pos hz])
    · rw [l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg hγ).2 hc
  have hK : √(∑ a, ∑ b, ‖(G * diagonal c * G) a b‖ ^ 2) ≤ z.im⁻¹ * γ * √S := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (sum_sum_norm_sq_mul_le_left _ _).trans ?_⟩
    rw [hG, mul_pow, Real.sq_sqrt hS0]
    gcongr
  have hE : √S * (z.im⁻¹ * γ * √S) = γ * (G.trace.im / z.im ^ 2) := by
    rw [show √S * (z.im⁻¹ * γ * √S) = z.im⁻¹ * γ * (√S * √S) by ring, Real.mul_self_sqrt hS0, hS]
    field_simp
  rw [← hE]
  constructor
  · refine (sum_sum_norm_mul_norm_le Gᵀ (G * diagonal c * G)).trans ?_
    rw [hG']
    gcongr
  · rw [Finset.sum_comm]
    refine (sum_sum_norm_mul_norm_le G (G * diagonal c * G)).trans ?_
    rw [hG]
    gcongr

/-! ### Positivity of the imaginary part -/

/-- The imaginary part of the Green function is positive definite in the upper half-plane. -/
@[blueprint "prop:green-im-posdef"
  (title := /-- The imaginary part of the Green function is positive definite -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z>0$, then the Hermitian matrix $\operatorname{Im}G(z)=\frac1{2i}(G(z)-G(z)^*)$ is positive definite. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- By \cref{prop:ward-matrix} it is a positive multiple of $GG^*$, and $G$ is invertible. -/)
  (latexEnv := "proposition")]
theorem IsHermitian.posDef_imaginaryPart_greenFunction (hH : H.IsHermitian) (hz : 0 < z.im) :
    (ℑ (greenFunction H z) : Matrix n n ℂ).PosDef := by
  have hu := hH.isUnit_sub_smul_one hz.ne'
  rw [hH.imaginaryPart_greenFunction hu]
  refine (PosDef.mul_conjTranspose_self _ (vecMul_injective_of_isUnit ?_)).smul hz
  exact IsUnit.of_mul_eq_one _ (greenFunction_mul_sub_smul_one hu)

/-- The diagonal entries of the Green function are in the upper half-plane if `z` is. -/
@[blueprint "lem:green-im-pos"
  (title := /-- Positivity of diagonal entries -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z>0$, then $\operatorname{Im}G_{ii}(z)>0$ for every $i$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- $\operatorname{Im}G_{ii}$ is a diagonal entry of the matrix $\operatorname{Im}G$, which is positive definite by \cref{prop:green-im-posdef}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.im_greenFunction_apply_self_pos (hH : H.IsHermitian) (hz : 0 < z.im) (i : n) :
    0 < (greenFunction H z i i).im := by
  have h := (hH.posDef_imaginaryPart_greenFunction hz).diag_pos (i := i)
  rw [imaginaryPart_apply_coe] at h
  have h' := (Complex.lt_def.1 h).1
  simp [star_apply] at h'
  linarith

/-- The diagonal entries of the Green function do not vanish off the real axis. -/
@[blueprint "lem:green-diag-ne-zero"
  (title := /-- Diagonal entries do not vanish -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z\ne0$, then $G_{ii}(z)\ne0$ for every $i$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- \cref{lem:green-im-pos} at $z$ or at $\bar z$, with \cref{lem:green-adjoint}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.greenFunction_apply_self_ne_zero (hH : H.IsHermitian) (hz : z.im ≠ 0) (i : n) :
    greenFunction H z i i ≠ 0 := by
  intro h0
  rcases hz.lt_or_gt with hz | hz
  · have h := hH.im_greenFunction_apply_self_pos (z := conj z) (by simpa using hz) i
    rw [← hH.conjTranspose_greenFunction] at h
    simp [h0] at h
  · simpa [h0] using hH.im_greenFunction_apply_self_pos hz i

/-- The imaginary part of the quadratic form is non-negative in the upper half-plane. -/
@[blueprint "lem:green-form-nonneg"
  (title := /-- Positivity of the quadratic form -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z>0$, then $\operatorname{Im}\langle v,G(z)v\rangle\ge0$ for every vector $v$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- \cref{prop:ward-form}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.im_dotProduct_greenFunction_mulVec_nonneg (hH : H.IsHermitian)
    (hz : 0 < z.im) (v : n → ℂ) : 0 ≤ (star v ⬝ᵥ greenFunction H z *ᵥ v).im := by
  rw [hH.im_dotProduct_greenFunction_mulVec (hH.isUnit_sub_smul_one hz.ne')]
  positivity

/-! ### Products of two Green functions -/

/-- The Ward identity bounds the product of two Green functions between any two vectors. -/
@[blueprint "lem:ward-form-product"
  (title := /-- Product of two Green functions between two vectors -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z,\operatorname{Im}w\ne0$, then $|\langle x,G(z)G(w)y\rangle|\le\Bigl(\frac{\operatorname{Im}\langle x,G(z)x\rangle}{\operatorname{Im}z}\Bigr)^{1/2}\Bigl(\frac{\operatorname{Im}\langle y,G(w)y\rangle}{\operatorname{Im}w}\Bigr)^{1/2}$ for all vectors $x,y$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- Cauchy–Schwarz for $x^*G(z)$ and $G(w)y$, with \cref{lem:ward-form-left} and \cref{prop:ward-form}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.norm_dotProduct_greenFunction_mul_greenFunction_mulVec_le
    (hH : H.IsHermitian) (hz : z.im ≠ 0) (hw : w.im ≠ 0) (x y : n → ℂ) :
    ‖star x ⬝ᵥ (greenFunction H z * greenFunction H w) *ᵥ y‖ ≤
      √((star x ⬝ᵥ greenFunction H z *ᵥ x).im / z.im) *
        √((star y ⬝ᵥ greenFunction H w *ᵥ y).im / w.im) := by
  rw [hH.im_dotProduct_greenFunction_mulVec_eq_vecMul (hH.isUnit_sub_smul_one hz),
    hH.im_dotProduct_greenFunction_mulVec (hH.isUnit_sub_smul_one hw),
    mul_div_cancel_left₀ _ hz, mul_div_cancel_left₀ _ hw, ← mulVec_mulVec, dotProduct_mulVec]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The Ward identity bounds the entries of a product of two Green functions, even with absolute
values inside the sum. -/
@[blueprint "lem:ward-product"
  (title := /-- Products of two Green functions -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z,\operatorname{Im}w\ne0$, then $\sum_k|G_{ik}(z)||G_{kj}(w)|\le\Bigl(\frac{\operatorname{Im}G_{ii}(z)}{\operatorname{Im}z}\Bigr)^{1/2}\Bigl(\frac{\operatorname{Im}G_{jj}(w)}{\operatorname{Im}w}\Bigr)^{1/2}$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- Cauchy–Schwarz, \cref{thm:ward} and \cref{lem:ward-column}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.sum_norm_mul_norm_greenFunction_le (hH : H.IsHermitian) (hz : z.im ≠ 0)
    (hw : w.im ≠ 0) (i j : n) :
    ∑ k, ‖greenFunction H z i k‖ * ‖greenFunction H w k j‖ ≤
      √((greenFunction H z i i).im / z.im) * √((greenFunction H w j j).im / w.im) := by
  rw [← hH.sum_norm_sq_greenFunction hz, ← hH.sum_norm_sq_greenFunction_col hw]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The derivative `G²` of the Green function in `z` is bounded entrywise by the imaginary parts of
the diagonal entries. -/
@[blueprint "lem:green-deriv-bound"
  (title := /-- Bound on the derivative in the spectral parameter -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z>0$, then $|(G(z)^2)_{ij}|\le(\operatorname{Im}G_{ii}(z)\operatorname{Im}G_{jj}(z))^{1/2}/\operatorname{Im}z$. By \cref{lem:green-deriv} the left-hand side is $|\partial_zG_{ij}(z)|$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- \cref{lem:ward-product} with $w=z$. The square roots can be combined since $\operatorname{Im}G_{ii}>0$ by \cref{lem:green-im-pos}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.norm_greenFunction_mul_self_apply_le (hH : H.IsHermitian) (hz : 0 < z.im)
    (i j : n) :
    ‖(greenFunction H z * greenFunction H z) i j‖ ≤
      √((greenFunction H z i i).im * (greenFunction H z j j).im) / z.im := by
  have hi := (hH.im_greenFunction_apply_self_pos hz i).le
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  refine (hH.sum_norm_mul_norm_greenFunction_le hz.ne' hz.ne' i j).trans_eq ?_
  rw [Real.sqrt_div hi, Real.sqrt_div (hH.im_greenFunction_apply_self_pos hz j).le,
    Real.sqrt_mul hi, div_mul_div_comm, Real.mul_self_sqrt hz.le]

/-! ### Lowering the imaginary part of the spectral parameter -/

/-- The imaginary part of the quadratic form of the Green function, as a sum of Poisson kernels. -/
@[blueprint "lem:green-im-poisson"
  (title := /-- Poisson kernel representation -/)
  (statement := /-- Let $H$ be Hermitian with eigenvalues $\lambda_k$ and orthonormal eigenvectors $u_k$, and let $H-z$ be invertible. Then $\operatorname{Im}\langle v,G(z)v\rangle=\sum_k|\langle u_k,v\rangle|^2\frac{\operatorname{Im}z}{|\lambda_k-z|^2}$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- Take imaginary parts in \cref{lem:green-spectral-form}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.im_dotProduct_greenFunction_mulVec_eq_sum (hH : H.IsHermitian)
    (hz : IsUnit (H - z • (1 : Matrix n n ℂ))) (v : n → ℂ) :
    (star v ⬝ᵥ greenFunction H z *ᵥ v).im =
      ∑ k, ‖star ⇑(hH.eigenvectorBasis k) ⬝ᵥ v‖ ^ 2 *
        (z.im / ‖(hH.eigenvalues k : ℂ) - z‖ ^ 2) := by
  rw [hH.dotProduct_greenFunction_mulVec hz, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [div_eq_mul_inv, Complex.im_ofReal_mul, Complex.inv_im, Complex.normSq_eq_norm_sq]
  simp

/-- `η Im ⟨v, G(E + iη) v⟩` increases with `η`. -/
@[blueprint "prop:green-form-monotone"
  (title := /-- Monotonicity for the quadratic form -/)
  (statement := /-- If $H$ is Hermitian, then $\eta\mapsto\eta\operatorname{Im}\langle v,G(E+i\eta)v\rangle$ is increasing on $[0,\infty)$ for every vector $v$ and every $E\in\mathbb R$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- By \cref{lem:green-im-poisson} it is a sum of non-negative multiples of $\eta^2/((\lambda_k-E)^2+\eta^2)$, and each of these functions is increasing. At $\eta=0$ the value is $0$. -/)
  (latexEnv := "proposition")]
theorem IsHermitian.monotoneOn_mul_im_dotProduct_greenFunction (hH : H.IsHermitian) (E : ℝ)
    (v : n → ℂ) :
    MonotoneOn (fun η : ℝ ↦ η * (star v ⬝ᵥ greenFunction H (E + η * Complex.I) *ᵥ v).im)
      (Ici 0) := by
  have key {η : ℝ} (hη : 0 < η) :
      η * (star v ⬝ᵥ greenFunction H (E + η * Complex.I) *ᵥ v).im =
        ∑ k, ‖star ⇑(hH.eigenvectorBasis k) ⬝ᵥ v‖ ^ 2 *
          (η ^ 2 / ((hH.eigenvalues k - E) ^ 2 + η ^ 2)) := by
    rw [hH.im_dotProduct_greenFunction_mulVec_eq_sum
      (hH.isUnit_sub_smul_one (by simpa using hη.ne')), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hn : ‖(hH.eigenvalues k : ℂ) - (E + η * Complex.I)‖ ^ 2 =
        (hH.eigenvalues k - E) ^ 2 + η ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      ring
    rw [hn]
    simp
    ring
  intro a ha b hb hab
  rcases (mem_Ici.1 ha).eq_or_lt with rfl | ha
  · rcases (mem_Ici.1 hb).eq_or_lt with rfl | hb
    · rfl
    · simp only [zero_mul, key hb]
      positivity
  · have hb : 0 < b := ha.trans_le hab
    simp only [key ha, key hb]
    gcongr ∑ k, _ * ?_ with k
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hab 2)
      (sq_nonneg (hH.eigenvalues k - E))]

/-- Lowering the imaginary part of the spectral parameter from `η` to `η'` increases the imaginary
part of the quadratic form by a factor of at most `η / η'`. -/
@[blueprint "lem:green-form-lower"
  (title := /-- Quadratic form at a smaller height -/)
  (statement := /-- If $H$ is Hermitian and $0<\eta'\le\eta$, then $\operatorname{Im}\langle v,G(E+i\eta')v\rangle\le\frac{\eta}{\eta'}\operatorname{Im}\langle v,G(E+i\eta)v\rangle$ for every vector $v$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- Divide the inequality in \cref{prop:green-form-monotone} by $\eta'$. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.im_dotProduct_greenFunction_mulVec_le_of_le (hH : H.IsHermitian) (E : ℝ)
    {η η' : ℝ} (hη' : 0 < η') (h : η' ≤ η) (v : n → ℂ) :
    (star v ⬝ᵥ greenFunction H (E + η' * Complex.I) *ᵥ v).im ≤
      η / η' * (star v ⬝ᵥ greenFunction H (E + η * Complex.I) *ᵥ v).im := by
  have := hH.monotoneOn_mul_im_dotProduct_greenFunction E v hη'.le (hη'.le.trans h) h
  rw [div_mul_eq_mul_div, le_div_iff₀ hη', mul_comm]
  exact this

/-- Change of the Green function between two vectors when the imaginary part of the spectral
parameter is lowered from `η` to `η'`. -/
@[blueprint "prop:green-form-change"
  (title := /-- Change between two vectors at a smaller height -/)
  (statement := /-- Let $H$ be Hermitian, $0<\eta'\le\eta$, $z=E+i\eta$ and $z'=E+i\eta'$. Then $|\langle x,G(z')y\rangle-\langle x,G(z)y\rangle|\le\Bigl(\frac{\eta}{\eta'}-1\Bigr)\bigl(\operatorname{Im}\langle x,G(z)x\rangle\operatorname{Im}\langle y,G(z)y\rangle\bigr)^{1/2}$ for all vectors $x,y$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- By \cref{lem:green-resolvent-identity} the difference is $(z'-z)\langle x,G(z')G(z)y\rangle$. Bound the product with \cref{lem:ward-form-product}, and then $\operatorname{Im}\langle x,G(z')x\rangle$ with \cref{lem:green-form-lower}. The square roots can be combined by \cref{lem:green-form-nonneg}. -/)
  (latexEnv := "proposition")]
theorem IsHermitian.norm_dotProduct_greenFunction_mulVec_sub_le_of_le (hH : H.IsHermitian) (E : ℝ)
    {η η' : ℝ} (hη' : 0 < η') (h : η' ≤ η) (x y : n → ℂ) :
    ‖star x ⬝ᵥ greenFunction H (E + η' * Complex.I) *ᵥ y -
        star x ⬝ᵥ greenFunction H (E + η * Complex.I) *ᵥ y‖ ≤
      (η / η' - 1) * √((star x ⬝ᵥ greenFunction H (E + η * Complex.I) *ᵥ x).im *
        (star y ⬝ᵥ greenFunction H (E + η * Complex.I) *ᵥ y).im) := by
  have hη : 0 < η := hη'.trans_le h
  have hz : ((E : ℂ) + η * Complex.I).im = η := by simp
  have hz' : ((E : ℂ) + η' * Complex.I).im = η' := by simp
  have hs : (E + η' * Complex.I) - (E + η * Complex.I) = ((η' - η : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hle := hH.im_dotProduct_greenFunction_mulVec_le_of_le E hη' h x
  have hw := hH.norm_dotProduct_greenFunction_mul_greenFunction_mulVec_le
    (hz'.trans_ne hη'.ne') (hz.trans_ne hη.ne') x y
  have hx := hH.im_dotProduct_greenFunction_mulVec_nonneg (hz.symm ▸ hη) x
  rw [hz, hz'] at hw
  rw [← dotProduct_sub, ← sub_mulVec, greenFunction_sub_greenFunction
    (hH.isUnit_sub_smul_one (hz'.trans_ne hη'.ne')) (hH.isUnit_sub_smul_one (hz.trans_ne hη.ne')),
    hs, smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonpos (by linarith), neg_sub]
  set A := (star x ⬝ᵥ greenFunction H (E + η * Complex.I) *ᵥ x).im
  set B := (star y ⬝ᵥ greenFunction H (E + η * Complex.I) *ᵥ y).im
  set A' := (star x ⬝ᵥ greenFunction H (E + η' * Complex.I) *ᵥ x).im
  have h0 : 0 ≤ η - η' := by linarith
  calc _ ≤ (η - η') * (√(A' / η') * √(B / η)) := mul_le_mul_of_nonneg_left hw h0
    _ ≤ (η - η') * (√(η / η' * A / η') * √(B / η)) := by gcongr
    _ = (η - η') * (√(A * B) / η') := by
        rw [← Real.sqrt_mul (by positivity), show η / η' * A / η' * (B / η) = A * B / η' ^ 2 by
          field_simp, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hη'.le]
    _ = _ := by field_simp

/-- A bound `M` for the Green function at height `η` between two vectors and for both quadratic
forms gives the bound `(η / η') * M` at any lower height `η'`. -/
@[blueprint "prop:green-form-lower-bound"
  (title := /-- Bound between two vectors at a smaller height -/)
  (statement := /-- Let $H$ be Hermitian, $0<\eta'\le\eta$ and $z=E+i\eta$. If $|\langle x,G(z)y\rangle|$, $\operatorname{Im}\langle x,G(z)x\rangle$ and $\operatorname{Im}\langle y,G(z)y\rangle$ are at most $M$, then $|\langle x,G(E+i\eta')y\rangle|\le\frac{\eta}{\eta'}M$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- By \cref{prop:green-form-change} the form changes by at most $(\eta/\eta'-1)M$, since the imaginary parts are non-negative by \cref{lem:green-form-nonneg}. -/)
  (latexEnv := "proposition")]
theorem IsHermitian.norm_dotProduct_greenFunction_mulVec_le_of_le (hH : H.IsHermitian) (E : ℝ)
    {η η' M : ℝ} (hη' : 0 < η') (h : η' ≤ η) {x y : n → ℂ}
    (hxy : ‖star x ⬝ᵥ greenFunction H (E + η * Complex.I) *ᵥ y‖ ≤ M)
    (hx : (star x ⬝ᵥ greenFunction H (E + η * Complex.I) *ᵥ x).im ≤ M)
    (hy : (star y ⬝ᵥ greenFunction H (E + η * Complex.I) *ᵥ y).im ≤ M) :
    ‖star x ⬝ᵥ greenFunction H (E + η' * Complex.I) *ᵥ y‖ ≤ η / η' * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hxy
  have hy0 := hH.im_dotProduct_greenFunction_mulVec_nonneg (z := E + η * Complex.I)
    (by simpa using hη'.trans_le h) y
  have hs : √((star x ⬝ᵥ greenFunction H (E + η * Complex.I) *ᵥ x).im *
      (star y ⬝ᵥ greenFunction H (E + η * Complex.I) *ᵥ y).im) ≤ M :=
    Real.sqrt_le_iff.2 ⟨hM0, by rw [sq]; exact mul_le_mul hx hy hy0 hM0⟩
  have h1 : 0 ≤ η / η' - 1 := sub_nonneg.2 ((one_le_div hη').2 h)
  calc _ ≤ _ := norm_le_norm_add_norm_sub' _ (star x ⬝ᵥ greenFunction H (E + η * Complex.I) *ᵥ y)
    _ ≤ M + (η / η' - 1) * M := add_le_add hxy
        ((hH.norm_dotProduct_greenFunction_mulVec_sub_le_of_le E hη' h x y).trans
          (mul_le_mul_of_nonneg_left hs h1))
    _ = _ := by ring

end Matrix

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import ProbLib.LinearAlgebra.TraceNorm

import Architect
import Mathlib.Analysis.Matrix.Order

/-!
# Real matrices as complex matrices

A real matrix can be read as a complex matrix, with the same operator norm, inverse, trace and
positivity. With this a theorem on complex matrices gives a theorem on real matrices. We state the
facts for a field `𝕜` which is `ℝ` or `ℂ`, so that both cases are treated at once: the embedding
`RCLike.toComplex 𝕜` of `𝕜` into `ℂ` is the usual one for `ℝ`, and the identity for `ℂ`.

## Main definitions

* `RCLike.toComplex`: the embedding.

## Main statements

* `Matrix.map_toComplex_inv`: inverses.
* `Matrix.l2_opNorm_map_toComplex`: the operator norm.
* `Matrix.PosSemidef.map_toComplex`: positivity.
* `Matrix.TraceNormLE.map_toComplex`: the trace norm.

## Tags

complexification, real matrix, operator norm
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

section RCLike

/-- The embedding `z ↦ re z + i im z` of a field `𝕜`, which is `ℝ` or `ℂ`, into the complex numbers.
For `𝕜 = ℝ` it is the inclusion and for `𝕜 = ℂ` the identity. This is Mathlib's continuous linear
map `RCLike.map 𝕜 ℂ` as a ring homomorphism, see `RCLike.toComplex_eq_map`. -/
@[blueprint "def:to-complex"
  (title := /-- The embedding into the complex numbers -/)
  (statement := /-- Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$. The map $\iota\colon\mathbb K\to\mathbb C$ is the inclusion. For a matrix $A$ over $\mathbb K$ let $\iota(A)$ be the same matrix over $\mathbb C$. -/)]
noncomputable def RCLike.toComplex (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun z := ⟨RCLike.re z, RCLike.im z⟩
  map_one' := by simp [Complex.ext_iff]
  map_mul' z w := by simp [Complex.ext_iff]
  map_zero' := by simp [Complex.ext_iff]
  map_add' z w := by simp [Complex.ext_iff]

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The real part. -/
-- leanbrowse: supporting = real part of the embedding
@[blueprint "lem:to-complex-re"
  (title := /-- Real part of the embedding -/)
  (statement := /-- For $\iota$ of \cref{def:to-complex}, $\operatorname{Re}\iota(z)=\operatorname{Re}z$. -/)
  (proof := /-- This is the first coordinate in the definition. -/)
  (latexEnv := "lemma"), simp]
theorem RCLike.toComplex_re (z : 𝕜) : (RCLike.toComplex 𝕜 z).re = RCLike.re z := rfl

/-- The imaginary part. -/
-- leanbrowse: supporting = imaginary part of the embedding
@[blueprint "lem:to-complex-im"
  (title := /-- Imaginary part of the embedding -/)
  (statement := /-- For $\iota$ of \cref{def:to-complex}, $\operatorname{Im}\iota(z)=\operatorname{Im}z$. -/)
  (proof := /-- This is the second coordinate in the definition. -/)
  (latexEnv := "lemma"), simp]
theorem RCLike.toComplex_im (z : 𝕜) : (RCLike.toComplex 𝕜 z).im = RCLike.im z := rfl

/-- The embedding agrees with the map `RCLike.map` of Mathlib. -/
-- leanbrowse: supporting = agreement with the canonical map
@[blueprint "lem:to-complex-map"
  (title := /-- Agreement with the canonical map -/)
  (statement := /-- The embedding of \cref{def:to-complex} agrees with the canonical map from $\mathbb K$ to $\mathbb C$. -/)
  (proof := /-- Compare coordinates by \cref{lem:to-complex-re,lem:to-complex-im}. -/)
  (latexEnv := "lemma")]
theorem RCLike.toComplex_eq_map (z : 𝕜) : RCLike.toComplex 𝕜 z = RCLike.map 𝕜 ℂ z := by
  simp [Complex.ext_iff]

/-- The embedding of a real number. -/
-- leanbrowse: supporting = embedding real numbers
@[blueprint "lem:to-complex-real"
  (title := /-- Embedding real numbers -/)
  (statement := /-- For $\iota$ of \cref{def:to-complex} and real $r$, $\iota(r)=r$. -/)
  (proof := /-- The coordinates are $r$ and zero by \cref{lem:to-complex-re,lem:to-complex-im}. -/)
  (latexEnv := "lemma"), simp]
theorem RCLike.toComplex_ofReal (r : ℝ) : RCLike.toComplex 𝕜 (r : 𝕜) = r := by
  simp [Complex.ext_iff]

/-- The embedding commutes with the conjugation. -/
-- leanbrowse: supporting = embedding conjugates
@[blueprint "lem:to-complex-conj"
  (title := /-- Embedding conjugates -/)
  (statement := /-- For $\iota$ of \cref{def:to-complex}, $\iota(\bar z)=\overline{\iota(z)}$. -/)
  (proof := /-- Conjugation negates the imaginary part. Use \cref{lem:to-complex-re,lem:to-complex-im}. -/)
  (latexEnv := "lemma"), simp]
theorem RCLike.toComplex_conj (z : 𝕜) :
    RCLike.toComplex 𝕜 (conj z) = conj (RCLike.toComplex 𝕜 z) := by
  simp [Complex.ext_iff]

/-- The embedding is linear over the real numbers. -/
-- leanbrowse: supporting = real scalar multiplication
@[blueprint "lem:to-complex-smul"
  (title := /-- Real scalar multiplication -/)
  (statement := /-- For $\iota$ of \cref{def:to-complex} and real $r$, $\iota(rz)=r\iota(z)$. -/)
  (proof := /-- Both coordinates scale by $r$ in \cref{lem:to-complex-re,lem:to-complex-im}. -/)
  (latexEnv := "lemma"), simp]
theorem RCLike.toComplex_smul (r : ℝ) (z : 𝕜) :
    RCLike.toComplex 𝕜 (r • z) = r • RCLike.toComplex 𝕜 z := by
  simp [Complex.ext_iff, RCLike.smul_re, RCLike.smul_im]

/-- The embedding preserves the norm. -/
-- leanbrowse: supporting = preservation of absolute value
@[blueprint "lem:to-complex-abs"
  (title := /-- Preservation of absolute value -/)
  (statement := /-- For $\iota$ of \cref{def:to-complex}, $|\iota(z)|=|z|$. -/)
  (proof := /-- Both squares equal $(\operatorname{Re}z)^2+(\operatorname{Im}z)^2$. -/)
  (latexEnv := "lemma"), simp]
theorem RCLike.norm_toComplex (z : 𝕜) : ‖RCLike.toComplex 𝕜 z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
    RCLike.norm_sq_eq_def]
  rfl

/-- The embedding is continuous. -/
-- leanbrowse: supporting = continuity of the embedding
@[blueprint "lem:to-complex-continuous"
  (title := /-- Continuity of the embedding -/)
  (statement := /-- The embedding of \cref{def:to-complex} is continuous. -/)
  (proof := /-- It is additive and preserves absolute values by \cref{lem:to-complex-abs}. -/)
  (latexEnv := "lemma")]
theorem RCLike.continuous_toComplex : Continuous (RCLike.toComplex 𝕜) :=
  AddMonoidHomClass.continuous_of_bound (RCLike.toComplex 𝕜) 1 fun z ↦ by simp

end RCLike

namespace Matrix

variable {l m n 𝕜 : Type*} [RCLike 𝕜]

/-- The embedding commutes with the conjugate transpose. -/
-- leanbrowse: supporting = embedding adjoints
@[blueprint "lem:to-complex-adjoint"
  (title := /-- Embedding adjoints -/)
  (statement := /-- For $\iota$ of \cref{def:to-complex} applied entrywise, $\iota(A)^*=\iota(A^*)$. -/)
  (proof := /-- Apply \cref{lem:to-complex-conj} to each entry. -/)
  (latexEnv := "lemma")]
theorem conjTranspose_map_toComplex (A : Matrix m n 𝕜) :
    (A.map (RCLike.toComplex 𝕜))ᴴ = Aᴴ.map (RCLike.toComplex 𝕜) := by
  ext i j
  simp

/-- The embedding is linear over the real numbers. -/
-- leanbrowse: supporting = real multiples of matrices
@[blueprint "lem:to-complex-matrix-smul"
  (title := /-- Real multiples of matrices -/)
  (statement := /-- For $\iota$ of \cref{def:to-complex} and real $r$, $\iota(rA)=r\iota(A)$. -/)
  (proof := /-- Apply \cref{lem:to-complex-smul} entrywise. -/)
  (latexEnv := "lemma")]
theorem map_toComplex_smul (r : ℝ) (A : Matrix m n 𝕜) :
    (r • A).map (RCLike.toComplex 𝕜) = r • A.map (RCLike.toComplex 𝕜) := by
  ext i j
  simp

/-- The embedding commutes with the trace. -/
-- leanbrowse: supporting = embedding traces
@[blueprint "lem:to-complex-trace"
  (title := /-- Embedding traces -/)
  (statement := /-- For $\iota$ of \cref{def:to-complex} and square $A$, $\operatorname{tr}(\iota(A))=\iota(\operatorname{tr}A)$. -/)
  (proof := /-- The embedding preserves the sum of diagonal entries. -/)
  (latexEnv := "lemma")]
theorem trace_map_toComplex [Fintype n] (A : Matrix n n 𝕜) :
    (A.map (RCLike.toComplex 𝕜)).trace = RCLike.toComplex 𝕜 A.trace := by
  simp [Matrix.trace, map_sum]

/-- The embedding commutes with quadratic forms. -/
-- leanbrowse: supporting = embedding quadratic forms
@[blueprint "lem:to-complex-form"
  (title := /-- Embedding quadratic forms -/)
  (statement := /-- For $\iota$ of \cref{def:to-complex}, $\iota(v)^*\iota(A)\iota(v)=\iota(v^*Av)$. -/)
  (proof := /-- Expand both sums and use multiplicativity, additivity and \cref{lem:to-complex-conj}. -/)
  (latexEnv := "lemma")]
theorem star_dotProduct_map_toComplex_mulVec [Fintype n] (A : Matrix n n 𝕜) (v : n → 𝕜) :
    star (RCLike.toComplex 𝕜 ∘ v) ⬝ᵥ A.map (RCLike.toComplex 𝕜) *ᵥ (RCLike.toComplex 𝕜 ∘ v) =
      RCLike.toComplex 𝕜 (star v ⬝ᵥ A *ᵥ v) := by
  simp [dotProduct, mulVec, map_sum]

variable [Fintype n]

/-- The embedding preserves the Euclidean norm of a vector. -/
-- leanbrowse: supporting = euclidean norm under the embedding
@[blueprint "lem:to-complex-vector-norm"
  (title := /-- Euclidean norm under the embedding -/)
  (statement := /-- For $\iota$ of \cref{def:to-complex}, $\|\iota(w)\|_2=\|w\|_2$. -/)
  (proof := /-- Use \cref{lem:to-complex-abs} in the sum of squares. -/)
  (latexEnv := "lemma")]
theorem norm_toLp_toComplex_comp (w : EuclideanSpace 𝕜 n) :
    ‖(WithLp.toLp 2 (RCLike.toComplex 𝕜 ∘ ⇑w) : EuclideanSpace ℂ n)‖ = ‖w‖ := by
  simp [EuclideanSpace.norm_eq]

/-- The embedding commutes with the inverse. -/
@[blueprint "lem:to-complex-inverse"
  (title := /-- The inverse of a matrix read as a complex matrix -/)
  (statement := /-- For a square matrix $A$ over $\mathbb K$ and $\iota$ from \cref{def:to-complex}, $\iota(A^{-1})=\iota(A)^{-1}$. -/)
  (proof := /-- The adjugate and the determinant are polynomials in the entries. -/)
  (latexEnv := "lemma")]
theorem map_toComplex_inv [DecidableEq n] (A : Matrix n n 𝕜) :
    A⁻¹.map (RCLike.toComplex 𝕜) = (A.map (RCLike.toComplex 𝕜))⁻¹ := by
  have hd : (A.map (RCLike.toComplex 𝕜)).det = RCLike.toComplex 𝕜 A.det :=
    ((RCLike.toComplex 𝕜).map_det A).symm
  have ha : (A.map (RCLike.toComplex 𝕜)).adjugate = A.adjugate.map (RCLike.toComplex 𝕜) :=
    ((RCLike.toComplex 𝕜).map_adjugate A).symm
  rw [inv_def, inv_def, hd, ha, Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  ext i j
  simp

/-- The embedding commutes with the inverse of a regularized matrix. -/
-- leanbrowse: supporting = embedding shifted inverses
@[blueprint "lem:to-complex-shift-inv"
  (title := /-- Embedding shifted inverses -/)
  (statement := /-- For $\iota$ of \cref{def:to-complex}, square $A$ and real $r$, $\iota((A+rI)^{-1})=(\iota(A)+rI)^{-1}$. -/)
  (proof := /-- Apply \cref{lem:to-complex-inverse,lem:to-complex-matrix-smul} and use additivity. -/)
  (latexEnv := "lemma")]
theorem map_toComplex_inv_add_smul_one [DecidableEq n] (A : Matrix n n 𝕜) (r : ℝ) :
    (A + r • 1)⁻¹.map (RCLike.toComplex 𝕜) = (A.map (RCLike.toComplex 𝕜) + r • 1)⁻¹ := by
  rw [map_toComplex_inv, Matrix.map_add _ (map_add _), map_toComplex_smul]
  simp

omit [Fintype n] in
/-- The embedding preserves positive semidefiniteness. -/
@[blueprint "lem:to-complex-psd"
  (title := /-- Positive semidefinite matrices -/)
  (statement := /-- If a matrix $A$ over $\mathbb K$ is positive semidefinite, then so is $\iota(A)$, \cref{def:to-complex}. -/)
  (proof := /-- Write $A=B^*B$. -/)
  (latexEnv := "lemma")]
theorem PosSemidef.map_toComplex [Finite n] {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    (A.map (RCLike.toComplex 𝕜)).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 (nonneg_iff_posSemidef.2 hA)
  rw [star_eq_conjTranspose, Matrix.map_mul, ← conjTranspose_map_toComplex]
  exact posSemidef_conjTranspose_mul_self _

/-- The operator norm of a Hermitian matrix as a norm of the vector of eigenvalues. -/
private theorem IsHermitian.l2_opNorm_map_toComplex [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) : ‖A.map (RCLike.toComplex 𝕜)‖ = ‖A‖ := by
  set U : Matrix n n 𝕜 := hA.eigenvectorUnitary.val
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have h1 : A = U * diagonal (fun k ↦ (hA.eigenvalues k : 𝕜)) * Uᴴ := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  let V : unitary (Matrix n n ℂ) := ⟨U.map (RCLike.toComplex 𝕜), by
    rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_map_toComplex, ← Matrix.map_mul,
      ← Matrix.map_mul, hU, hU']
    simp⟩
  have h2 : A.map (RCLike.toComplex 𝕜) =
      V.val * diagonal (fun k ↦ (hA.eigenvalues k : ℂ)) * (star V).val := by
    conv_lhs => rw [h1]
    rw [Matrix.map_mul, Matrix.map_mul, ← conjTranspose_map_toComplex, diagonal_map (map_zero _)]
    simp [V, star_eq_conjTranspose]
  have h3 : ‖A‖ = ‖diagonal fun k ↦ (hA.eigenvalues k : 𝕜)‖ := by
    conv_lhs => rw [h1]
    exact (CStarRing.norm_mul_coe_unitary _ (star hA.eigenvectorUnitary)).trans
      (CStarRing.norm_coe_unitary_mul hA.eigenvectorUnitary _)
  rw [h2, h3, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal,
    l2_opNorm_diagonal]
  simp [Pi.norm_def]

/-- The embedding preserves the operator norm. -/
@[blueprint "prop:to-complex-norm"
  (title := /-- Operator norm -/)
  (statement := /-- For every matrix $A$ over $\mathbb K$ and $\iota$ from \cref{def:to-complex}, $\|\iota(A)\|=\|A\|$. -/)
  (proof := /-- As $\|A\|^2=\|A^*A\|$, we may assume that $A$ is Hermitian. The spectral theorem over $\mathbb K$ gives a diagonalization of $\iota(A)$ with the same eigenvalues. -/)
  (latexEnv := "proposition")]
theorem l2_opNorm_map_toComplex [Fintype m] [DecidableEq n] (A : Matrix m n 𝕜) :
    ‖A.map (RCLike.toComplex 𝕜)‖ = ‖A‖ := by
  have h := (isHermitian_conjTranspose_mul_self A).l2_opNorm_map_toComplex
  rw [Matrix.map_mul, ← conjTranspose_map_toComplex, l2_opNorm_conjTranspose_mul_self,
    l2_opNorm_conjTranspose_mul_self] at h
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 h

/-- The embedding does not increase the trace norm. -/
@[blueprint "lem:to-complex-trace-norm"
  (title := /-- Trace norm -/)
  (statement := /-- If a matrix $C$ over $\mathbb K$ has trace norm at most $c$, \cref{def:trace-norm-le}, then so has $\iota(C)$, \cref{def:to-complex}. -/)
  (proof := /-- Write $C=\sum_ks_kv_ku_k^*$ with $\sum_ks_k\le c$, \cref{prop:trace-norm-decomposition}. The embedding preserves the norms of vectors, and the trace norm of $v_ku_k^*$ is at most one, \cref{lem:trace-norm-rank-one}. -/)
  (latexEnv := "lemma")]
theorem TraceNormLE.map_toComplex [Fintype m] [DecidableEq n] {C : Matrix n m 𝕜} {c : ℝ}
    (h : C.TraceNormLE c) (hc : 0 ≤ c) : (C.map (RCLike.toComplex 𝕜)).TraceNormLE c := by
  obtain ⟨s, u, v, hs, hsc, hu, hv, rfl⟩ := h.exists_eq_sum hc
  intro M
  have h1 : (∑ k, (s k : 𝕜) • vecMulVec ⇑(v k) (star ⇑(u k))).map (RCLike.toComplex 𝕜) =
      ∑ k, (s k : ℂ) • vecMulVec (RCLike.toComplex 𝕜 ∘ ⇑(v k))
        (star (RCLike.toComplex 𝕜 ∘ ⇑(u k))) := by
    ext i j
    simp [Matrix.sum_apply, vecMulVec_apply]
  rw [h1, Matrix.sum_mul, trace_sum]
  calc _ ≤ ∑ k, s k * ‖M‖ := norm_sum_le_of_le _ fun k _ ↦ by
        have h2 := (traceNormLE_vecMulVec ((norm_toLp_toComplex_comp _).trans_le (hu k))
          ((norm_toLp_toComplex_comp _).trans_le (hv k))).smul (s k : ℂ) M
        rwa [Complex.norm_real, Real.norm_of_nonneg (hs k), mul_one] at h2
    _ = (∑ k, s k) * ‖M‖ := (Finset.sum_mul ..).symm
    _ ≤ c * ‖M‖ := by gcongr

end Matrix

end

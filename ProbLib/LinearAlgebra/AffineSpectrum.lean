/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Weyl

import Architect
import ProbLib.LinearAlgebra.DiagonalPerturbation

/-!
# Ordered eigenvalues of affine functions of a matrix

For a Hermitian matrix `A` with eigenvalues `λ₀ ≥ λ₁ ≥ …`, the ordered eigenvalues of `a A + b` are
`a λₖ + b` if `a ≥ 0`. We also record that a permutation of the index set does not change the
ordered eigenvalues.

## Main statements

* `Matrix.IsHermitian.sortedEigenvalues_smul_add_smul_one`: the spectrum of `a A + b`.
* `Matrix.IsHermitian.sortedEigenvalues_smul`: the spectrum of `a A`.
* `Matrix.IsHermitian.sortedEigenvalues_submatrix_equiv`: a change of the index set.

## Tags

eigenvalue, Hermitian matrix, spectrum
-/

public section

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [RCLike 𝕜]
  {A : Matrix n n 𝕜}

/-- **Ordered eigenvalues of an affine function** of a Hermitian matrix. The condition `0 ≤ a` is
needed, because a negative factor reverses the order. -/
@[blueprint "lem:sorted-eigenvalues-affine"
  (title := /-- Ordered eigenvalues of an affine function of a matrix -/)
  (statement := /-- Let $A$ be Hermitian, $a\ge0$ and $b\in\mathbb R$. The numbers of \cref{def:sorted-eigenvalues} satisfy $\lambda_k(aA+b)=a\lambda_k(A)+b$. -/)
  (proof := /-- Diagonalise $A$. Then $aA+b$ is unitarily equivalent to a diagonal matrix with the entries $a\lambda_k(A)+b$, which are decreasing. The ordered eigenvalues are the sorted roots of the characteristic polynomial, \cref{lem:sorted-eigenvalues-hermitian}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.sortedEigenvalues_smul_add_smul_one (hA : A.IsHermitian) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) : (a • A + b • (1 : Matrix n n 𝕜)).sortedEigenvalues =
      fun k ↦ a * A.sortedEigenvalues k + b := by
  have hB : (a • A + b • (1 : Matrix n n 𝕜)).IsHermitian :=
    (hA.smul (star_trivial a)).add (isHermitian_one.smul (star_trivial b))
  have hc : (a • A + b • (1 : Matrix n n 𝕜)).charpoly =
      (diagonal fun i ↦ ((a * hA.eigenvalues i + b : ℝ) : 𝕜)).charpoly := by
    have hd : a • A + b • (1 : Matrix n n 𝕜) =
        Unitary.conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
          (diagonal fun i ↦ ((a * hA.eigenvalues i + b : ℝ) : 𝕜)) := by
      have e : (diagonal fun i ↦ ((a * hA.eigenvalues i + b : ℝ) : 𝕜)) =
          (a : 𝕜) • diagonal (RCLike.ofReal ∘ hA.eigenvalues) + (b : 𝕜) • (1 : Matrix n n 𝕜) := by
        ext i j
        rcases eq_or_ne i j with rfl | hij
        · simp [RCLike.real_smul_eq_coe_mul]
        · simp [hij]
      rw [e, map_add, map_smul, map_smul, map_one, ← hA.spectral_theorem]
      simp only [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    rw [hd, Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc]
    simp
  have hv : Antitone fun k ↦ a * hA.eigenvalues₀ k + b := fun k l hkl ↦
    add_le_add_left (mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hkl) ha) b
  rw [hB.sortedEigenvalues_eq, hA.sortedEigenvalues_eq]
  refine List.ofFn_injective ?_
  have hr : (diagonal fun i ↦ ((a * hA.eigenvalues i + b : ℝ) : 𝕜)).charpoly.roots.map RCLike.re =
      ↑(List.ofFn fun k ↦ a * hA.eigenvalues₀ k + b) := by
    have h := Polynomial.roots_multiset_prod_X_sub_C
      (Finset.univ.val.map fun i ↦ ((a * hA.eigenvalues i + b : ℝ) : 𝕜))
    rw [Multiset.map_map] at h
    rw [charpoly_diagonal, Finset.prod_eq_multiset_prod]
    refine (congrArg _ h).trans ?_
    simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re, ← Fin.univ_val_map]
    exact congrArg Finset.val (Finset.map_univ_equiv
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm) ▸
      (Multiset.map_map (fun k ↦ a * hA.eigenvalues₀ k + b) _ _).symm
  rw [← hB.sort_roots_charpoly_eq_eigenvalues₀, hc, hr, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hv.sortedGE_ofFn

/-- The ordered eigenvalues of a non-negative multiple of a Hermitian matrix. -/
-- leanbrowse: supporting = scaling ordered eigenvalues
@[blueprint "lem:sorted-eigenvalues-smul"
  (title := /-- Ordered eigenvalues of a multiple -/)
  (statement := /-- If $A$ is Hermitian and $a\ge0$, then $\lambda_k(aA)=a\lambda_k(A)$ for the numbers of \cref{def:sorted-eigenvalues}. -/)
  (proof := /-- \cref{lem:sorted-eigenvalues-affine} with $b=0$. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.sortedEigenvalues_smul (hA : A.IsHermitian) {a : ℝ} (ha : 0 ≤ a) :
    (a • A).sortedEigenvalues = fun k ↦ a * A.sortedEigenvalues k := by
  simpa using hA.sortedEigenvalues_smul_add_smul_one ha 0

/-- A bijection of the index sets does not change the ordered eigenvalues. -/
@[blueprint "lem:sorted-eigenvalues-reindex"
  (title := /-- Ordered eigenvalues and the index set -/)
  (statement := /-- Let $A$ be Hermitian with index set $n$ and $e\colon m\to n$ a bijection. The matrices $(A_{e(i)e(j)})$ and $A$ have the same ordered eigenvalues, \cref{def:sorted-eigenvalues}. -/)
  (proof := /-- \cref{cor:cauchy-interlacing-upper,cor:cauchy-interlacing-lower} for two matrices of the same size. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.sortedEigenvalues_submatrix_equiv (hA : A.IsHermitian) (e : m ≃ n)
    (k : Fin (Fintype.card m)) :
    (A.submatrix e e).sortedEigenvalues k =
      A.sortedEigenvalues (Fin.cast (Fintype.card_congr e) k) := by
  have h := Fintype.card_congr e
  rw [(hA.submatrix e).sortedEigenvalues_eq, hA.sortedEigenvalues_eq]
  exact le_antisymm (hA.eigenvalues₀_submatrix_le e.injective le_rfl)
    (hA.eigenvalues₀_le_submatrix e.injective (by simp [h, add_comm]))

/-- Translating every diagonal input translates each ordered eigenvalue by the same amount
in the presence of a fixed Hermitian perturbation. -/
-- leanbrowse: supporting = shifting a diagonal input
@[blueprint "lem:sorted-eigenvalues-diagonal-shift"
  (title := /-- Translating the diagonal input -/)
  (statement := /-- For Hermitian $H$, real $v$ and real $b$, the ordered eigenvalues of $\operatorname{diag}(v+b)+H$ equal those of $\operatorname{diag}(v)+H$ plus $b$, \cref{def:sorted-eigenvalues}. -/)
  (proof := /-- The real diagonal is Hermitian by \cref{lem:real-diagonal-adjoint}. Apply \cref{lem:sorted-eigenvalues-affine} with multiplier one. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.sortedEigenvalues_diagonal_add_const {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (v : n → ℝ) (b : ℝ) (k : Fin (Fintype.card n)) :
    (diagonal (fun i ↦ ((v i + b : ℝ) : ℂ)) + H).sortedEigenvalues k =
      (diagonal (fun i ↦ (v i : ℂ)) + H).sortedEigenvalues k + b := by
  let M := diagonal (fun i ↦ (v i : ℂ)) + H
  have hM : M.IsHermitian := (isHermitian_diagonal_ofReal v).add hH
  have shift : diagonal (fun i ↦ ((v i + b : ℝ) : ℂ)) + H =
      (1 : ℝ) • M + b • (1 : Matrix n n ℂ) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [M]
      ring
    · simp [M, hij]
  simp only [shift, hM.sortedEigenvalues_smul_add_smul_one zero_le_one, one_mul, M]

end Matrix

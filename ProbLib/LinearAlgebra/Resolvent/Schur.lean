/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Minor

import Architect

/-!
# Schur complement formulas for the Green function

The inverse of a block of the Green function is a Schur complement: it is the same block of
`H - z - H G⁽ˢ⁾ H`, where `G⁽ˢ⁾` is the Green function of the minor without the indices `S` of the
block. For one index this expresses `1 / G i i` through the row `i` of `H` and a matrix that does
not depend on this row.

All formulas are stated for the minor without a set `T`, so that they can be iterated. For the full
matrix take `T = ∅` and use `Matrix.greenMinor_empty`. In the sums the indices in the removed set
contribute `0`, see `Matrix.greenMinor_apply_of_mem_left`.

## Main statements

* `Matrix.submatrix_greenMinor_mul`: the block formula in product form.
* `Matrix.inv_greenMinor_apply_self`: the formula for one index.
* `Matrix.greenMinor_apply_eq_mul_sub_sum`: the formula for an off-diagonal entry, with both indices
  removed.
* `Matrix.IsHermitian.inv_greenMinor_apply_self`, `Matrix.IsHermitian.inv_greenFunction_apply_self`:
  the formula for one index for a Hermitian matrix off the real axis.

## Tags

resolvent, Green function, Schur complement
-/

public section

open Finset

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} {T S : Finset n} {z : ℂ}
  {i j : n}

/-- **Schur complement formula** for a block, as a product of two matrices indexed by `S`. -/
@[blueprint "prop:schur-block-mul"
  (title := /-- Schur complement of a block, product form -/)
  (statement := /-- Let $T$ and $S$ be disjoint, and let $H^{(T)}-z$ and $H^{(T\cup S)}-z$ be invertible. Then the matrices $(G^{(T)}_{ab})_{a,b\in S}$ and $\bigl(h_{ab}-z\delta_{ab}-\sum_{k,l}h_{ak}G^{(T\cup S)}_{kl}h_{lb}\bigr)_{a,b\in S}$ have product $1$, with the Green functions of \cref{def:green-minor}. -/)
  (proof := /-- By \cref{prop:green-minor-nested} for the sets $T\subseteq T\cup S$, $G^{(T)}_{aj}=-\sum_{l\in S}G^{(T)}_{al}\sum_kh_{lk}G^{(T\cup S)}_{kj}$ for $a\in S$ and $j\notin T\cup S$. Insert this into the identity $\sum_jG^{(T)}_{aj}h_{jb}=\delta_{ab}+zG^{(T)}_{ab}$ of \cref{lem:green-minor-mul-right}. -/)
  (latexEnv := "proposition")]
theorem submatrix_greenMinor_mul (hTS : Disjoint T S)
    (hT : IsUnit (H.submatrixCompl T - z • (1 : Matrix _ _ ℂ)))
    (hS : IsUnit (H.submatrixCompl (T ∪ S) - z • (1 : Matrix _ _ ℂ))) :
    (greenMinor H T z).submatrix (Subtype.val : S → n) (Subtype.val : S → n) *
      (H - z • 1 - H * greenMinor H (T ∪ S) z * H).submatrix Subtype.val Subtype.val = 1 := by
  ext a b
  have ha : a.val ∉ T := disjoint_right.1 hTS a.property
  have hb : b.val ∉ T := disjoint_right.1 hTS b.property
  set G := greenMinor H T z
  set K := H * greenMinor H (T ∪ S) z
  have hG {m : n} (hm : m ∈ T) : G a m = 0 := greenMinor_apply_of_mem_right hm
  have hrow (m : n) : G a m * H m b =
      (if m ∈ S then G a m * H m b else 0) - ∑ l ∈ S, G a l * (K l m * H m b) := by
    by_cases hm : m ∈ T ∪ S
    · have h0 : ∑ l ∈ S, G a l * (K l m * H m b) = 0 := sum_eq_zero fun l _ ↦ by
        simp [K, Matrix.mul_apply, greenMinor_apply_of_mem_right hm]
      rcases mem_union.1 hm with hm | hm
      · rw [h0, hG hm]
        simp
      · rw [h0, ite_eq_left hm, sub_zero]
    · have h := greenMinor_eq_add_sum subset_union_left hT hS a hm
      rw [greenMinor_apply_of_mem_left (mem_union_right _ a.property), sum_union hTS,
        sum_eq_zero fun l hl ↦ by rw [show greenMinor H T z a l = 0 from hG hl, zero_mul],
        zero_add] at h
      have h' : G a m = -∑ l ∈ S, G a l * K l m := eq_neg_of_add_eq_zero_left h.symm
      rw [ite_eq_right fun h' ↦ hm (mem_union_right _ h'), h']
      simp [sum_mul, mul_assoc]
  have h := greenMinor_mul_apply hT ha hb
  rw [Matrix.mul_apply, sum_congr rfl fun m _ ↦ hrow m, sum_sub_distrib, sum_ite_mem, univ_inter,
    sum_comm] at h
  simp only [← mul_sum, ← Matrix.mul_apply] at h
  rw [Matrix.mul_apply, univ_eq_attach]
  refine (sum_attach S fun l ↦ G a l * (H - z • 1 - K * H) l b).trans ?_
  have hz : ∑ l ∈ S, G a l * (z * (1 : Matrix n n ℂ) l b) = z * G a b := by
    rw [sum_eq_single_of_mem b.val b.property fun l _ hl ↦ by simp [Matrix.one_apply_ne hl]]
    simp [mul_comm]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib, hz]
  rw [Matrix.one_apply] at h ⊢
  simp only [Subtype.ext_iff]
  linear_combination h

omit [DecidableEq n] in
/-- An entry of a product of three matrices as a double sum. -/
@[blueprint "lem:triple-product-entry"
  (title := /-- Entries of a triple product -/)
  (statement := /-- For square matrices $A,B,C$, $(ABC)_{ij}=\sum_{k,l}a_{ik}b_{kl}c_{lj}$. -/)
  (proof := /-- Expand both products and exchange the sums. -/)
  (latexEnv := "lemma")]
private theorem mul_mul_apply_eq_sum (A B C : Matrix n n ℂ) (i j : n) :
    (A * B * C) i j = ∑ k, ∑ l, A i k * B k l * C l j := by
  simp only [Matrix.mul_apply, sum_mul]
  exact sum_comm

/-- **Schur complement formula** for a diagonal entry of the Green function. -/
@[blueprint "thm:schur"
  (title := /-- Schur complement formula -/)
  (statement := /-- Let $i\notin T$, and let $H^{(T)}-z$ and $H^{(T\cup\{i\})}-z$ be invertible. Then $\frac1{G^{(T)}_{ii}}=h_{ii}-z-\sum_{k,l}h_{ik}G^{(T\cup\{i\})}_{kl}h_{li}$, with the Green functions of \cref{def:green-minor}. The sum runs over $k,l\notin T\cup\{i\}$, as the other terms vanish. -/)
  (proof := /-- \cref{prop:schur-block-mul} for $S=\{i\}$, with \cref{lem:triple-product-entry}. -/)
  (latexEnv := "theorem")]
theorem inv_greenMinor_apply_self (hT : IsUnit (H.submatrixCompl T - z • (1 : Matrix _ _ ℂ)))
    (hT' : IsUnit (H.submatrixCompl (insert i T) - z • (1 : Matrix _ _ ℂ))) (hi : i ∉ T) :
    (greenMinor H T z i i)⁻¹ =
      H i i - z - ∑ k, ∑ l, H i k * greenMinor H (insert i T) z k l * H l i := by
  have hU : insert i T = T ∪ {i} := by rw [union_comm, insert_eq]
  rw [hU] at hT' ⊢
  have h := congrFun₂ (submatrix_greenMinor_mul (disjoint_singleton_right.2 hi) hT hT')
    ⟨i, mem_singleton_self i⟩ ⟨i, mem_singleton_self i⟩
  rw [Matrix.mul_apply, Fintype.sum_unique] at h
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← mul_mul_apply_eq_sum]
  simpa using h

/-- Formula for an off-diagonal entry of the Green function in terms of the rows `i` and `j` of `H`
and the minor without both indices. -/
@[blueprint "prop:schur-offdiag"
  (title := /-- Off-diagonal entries -/)
  (statement := /-- Let $i\ne j$ be outside $T$, and let $H^{(T)}-z$, $H^{(T\cup\{i\})}-z$ and $H^{(T\cup\{i,j\})}-z$ be invertible. Then $G^{(T)}_{ij}=-G^{(T)}_{ii}G^{(T\cup\{i\})}_{jj}\Bigl(h_{ij}-\sum_{k,l}h_{ik}G^{(T\cup\{i,j\})}_{kl}h_{lj}\Bigr)$, with the Green functions of \cref{def:green-minor}. -/)
  (proof := /-- Start from \cref{prop:green-row}. Expand $G^{(T\cup\{i\})}_{kj}$ for $k\ne j$ with \cref{lem:green-column}. -/)
  (latexEnv := "proposition")]
theorem greenMinor_apply_eq_mul_sub_sum (hT : IsUnit (H.submatrixCompl T - z • (1 : Matrix _ _ ℂ)))
    (hi : IsUnit (H.submatrixCompl (insert i T) - z • (1 : Matrix _ _ ℂ)))
    (hj : IsUnit (H.submatrixCompl (insert j (insert i T)) - z • (1 : Matrix _ _ ℂ)))
    (hij : i ≠ j) :
    greenMinor H T z i j = -(greenMinor H T z i i * greenMinor H (insert i T) z j j *
      (H i j - ∑ k, ∑ l, H i k * greenMinor H (insert j (insert i T)) z k l * H l j)) := by
  set K := greenMinor H (insert j (insert i T)) z
  set d := greenMinor H (insert i T) z j j
  have hk (k : n) : H i k * greenMinor H (insert i T) z k j =
      (if k = j then H i j * d else 0) - d * ∑ l, H i k * K k l * H l j := by
    rcases eq_or_ne k j with rfl | hkj
    · simp [K, d, greenMinor_apply_of_mem_left (mem_insert_self k _)]
    · rw [greenMinor_apply_eq_neg_mul_sum_right hi hj hkj, ite_eq_right hkj]
      simp only [mul_assoc, ← mul_sum]
      ring
  rw [greenMinor_apply_eq_neg_mul_sum hT hi hij, sum_congr rfl fun k _ ↦ hk k, sum_sub_distrib,
    sum_ite_eq' univ j, ite_eq_left (mem_univ j), ← mul_sum]
  ring

/-! ### Hermitian matrices off the real axis -/

/-- **Schur complement formula** for a minor of a Hermitian matrix. -/
@[blueprint "thm:schur-hermitian"
  (title := /-- Schur complement formula, Hermitian case -/)
  (statement := /-- If $H$ is Hermitian, $\operatorname{Im}z\ne0$ and $i\notin T$, then $\frac1{G^{(T)}_{ii}}=h_{ii}-z-\sum_{k,l}h_{ik}G^{(T\cup\{i\})}_{kl}h_{li}$, with the Green functions of \cref{def:green-minor}. The sum runs over $k,l\notin T\cup\{i\}$, as the other terms vanish. -/)
  (proof := /-- \cref{thm:schur}, by \cref{lem:green-minor-unit}. -/)
  (latexEnv := "theorem")]
theorem IsHermitian.inv_greenMinor_apply_self (hH : H.IsHermitian) (hz : z.im ≠ 0) (hi : i ∉ T) :
    (greenMinor H T z i i)⁻¹ =
      H i i - z - ∑ k, ∑ l, H i k * greenMinor H (insert i T) z k l * H l i :=
  Matrix.inv_greenMinor_apply_self (hH.isUnit_submatrixCompl_sub_smul_one hz)
    (hH.isUnit_submatrixCompl_sub_smul_one hz) hi

/-- **Schur complement formula** for a Hermitian matrix. -/
@[blueprint "cor:schur-hermitian"
  (title := /-- Schur complement formula for a Hermitian matrix -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z\ne0$, then $\frac1{G_{ii}}=h_{ii}-z-\sum_{k,l\ne i}h_{ik}G^{(i)}_{kl}h_{li}$ for every $i$, where $G$ is the matrix of \cref{def:green-function} and $G^{(i)}$ is the matrix of \cref{def:green-minor} for $T=\{i\}$. In Lean the sum runs over all $k,l$, and the terms with $k=i$ or $l=i$ vanish. -/)
  (proof := /-- \cref{thm:schur-hermitian} with $T=\emptyset$, by \cref{lem:green-minor-empty}. -/)
  (latexEnv := "corollary")]
theorem IsHermitian.inv_greenFunction_apply_self (hH : H.IsHermitian) (hz : z.im ≠ 0) (i : n) :
    (greenFunction H z i i)⁻¹ =
      H i i - z - ∑ k, ∑ l, H i k * greenMinor H {i} z k l * H l i := by
  simpa using hH.inv_greenMinor_apply_self hz (notMem_empty i)

end Matrix

end

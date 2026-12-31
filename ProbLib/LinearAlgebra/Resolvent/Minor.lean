/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.PowerDecomposition
public import ProbLib.LinearAlgebra.Resolvent.Ward

import Architect

/-!
# Green functions of minors

For a finite set `T` of indices, `H⁽ᵀ⁾` is the matrix `H` with the rows and columns in `T` removed,
and `G⁽ᵀ⁾ = (H⁽ᵀ⁾ - z)⁻¹`. This file defines both and proves the identities that relate `G⁽ᵀ⁾` to
`G⁽ᵀ ᵏ⁾`, where one more index is removed.

## Representation

The minor `Matrix.submatrixCompl H T` is a submatrix on the subtype `{i // i ∉ T}`, so that it is
Hermitian and has the right eigenvalues and trace. Its Green function is then extended by `0` to a
matrix `Matrix.greenMinor H T z` on the full index type. With this convention

* the matrices for different `T` have the same type, so removing indices one after the other is
  `insert k T` and needs no transport between subtypes;
* a sum over the indices outside `T` is a sum over all indices;
* the identities hold for all `i`, `j`, or for all `i ≠ j`, also when an index is in `T`.

Setting the removed rows and columns of `H` to `0` instead would produce entries `-1 / z` on the
diagonal of the Green function, which spoil traces and the Ward identity.

The case `T = ∅` is the Green function of `H`, see `Matrix.greenMinor_empty`.

## Main definitions

* `Matrix.submatrixCompl`: the submatrix on the complement of `T`.
* `Matrix.greenMinor`: its Green function, extended by `0`.

## Main statements

* `Matrix.greenMinor_eq_add_sum`: the relation between the Green functions of two nested minors.
* `Matrix.greenMinor_apply_eq_neg_mul_sum`: the row formula.
* `Matrix.greenMinor_eq_greenMinor_insert_add`: removal of one index.
* `Matrix.inv_greenMinor_sub_inv_greenMinor_insert`: removal of one index for inverse diagonal
  entries.
* `Matrix.IsHermitian.greenMinor_sub_greenMinor_insert`,
  `Matrix.IsHermitian.inv_greenMinor_sub_inv_greenMinor_insert`: removal off the real axis.
* `Matrix.IsHermitian.sum_norm_sq_greenMinor`: the Ward identity.

## Tags

resolvent, Green function, minor
-/

@[expose] public section

open ComplexConjugate Finset

namespace Matrix

/-! ### Definitions -/

/-- The minor of a square matrix `H` obtained by removing the rows and columns with index in `T`.
It is indexed by the subtype `{i // i ∉ T}`, which is empty if `T` contains all indices. -/
@[blueprint "def:minor"
  (title := /-- Minor -/)
  (statement := /-- For a square matrix $H$ and a finite set $T$ of indices, $H^{(T)}$ is the submatrix $(h_{ij})_{i,j\notin T}$. -/)]
abbrev submatrixCompl {n α : Type*} (H : Matrix n n α) (T : Finset n) :
    Matrix {i // i ∉ T} {i // i ∉ T} α :=
  H.submatrix Subtype.val Subtype.val

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Green function of the minor of `H` without the indices in `T`, extended by `0` to a matrix
on all indices. Like `Matrix.greenFunction`, it is `0` if the minor of `H - z` is not invertible. -/
@[blueprint "def:green-minor"
  (title := /-- Green function of a minor -/)
  (statement := /-- For $i,j\notin T$ let $G^{(T)}_{ij}(z)=\bigl((H^{(T)}-z)^{-1}\bigr)_{ij}$, with $H^{(T)}$ from \cref{def:minor}. If $i\in T$ or $j\in T$, set $G^{(T)}_{ij}(z)=0$. -/)]
noncomputable def greenMinor (H : Matrix n n ℂ) (T : Finset n) (z : ℂ) : Matrix n n ℂ :=
  of fun i j ↦ if h : i ∉ T ∧ j ∉ T then
    greenFunction (H.submatrixCompl T) z ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

variable {H H' : Matrix n n ℂ} {T S : Finset n} {z : ℂ} {i j k : n}

/-- On indices outside `T`, `greenMinor` is the Green function of the minor. -/
@[blueprint "lem:green-minor-coe"
  (title := /-- Entries outside the removed set -/)
  (statement := /-- For indices outside $T$, the entries of $G^{(T)}$ from \cref{def:green-minor} are those of $(H^{(T)}-z)^{-1}$. -/)
  (proof := /-- Definition. -/)
  (latexEnv := "lemma"), simp]
theorem greenMinor_coe (H : Matrix n n ℂ) (T : Finset n) (z : ℂ) (i j : {i // i ∉ T}) :
    greenMinor H T z i j = greenFunction (H.submatrixCompl T) z i j := by
  simp [greenMinor, i.property, j.property]

/-- `greenMinor` vanishes on the removed rows. -/
-- leanbrowse: supporting = deleted row
@[blueprint "lem:green-minor-row-zero"
  (title := /-- Removed rows -/)
  (statement := /-- If $i\in T$, then $G^{(T)}_{ij}=0$ for every $j$, with $G^{(T)}$ from \cref{def:green-minor}. -/)
  (proof := /-- Definition. -/)
  (latexEnv := "lemma")]
theorem greenMinor_apply_of_mem_left (hi : i ∈ T) : greenMinor H T z i j = 0 := by
  simp [greenMinor, hi]

/-- `greenMinor` vanishes on the removed columns. -/
-- leanbrowse: supporting = deleted column
@[blueprint "lem:green-minor-column-zero"
  (title := /-- Removed columns -/)
  (statement := /-- If $j\in T$, then $G^{(T)}_{ij}=0$ for every $i$, with $G^{(T)}$ from \cref{def:green-minor}. -/)
  (proof := /-- Definition. -/)
  (latexEnv := "lemma")]
theorem greenMinor_apply_of_mem_right (hj : j ∈ T) : greenMinor H T z i j = 0 := by
  simp [greenMinor, hj]

/-- Removing no index gives the Green function. -/
@[blueprint "lem:green-minor-empty"
  (title := /-- Removing nothing -/)
  (statement := /-- $G^{(\emptyset)}=G$, with $G^{(T)}$ from \cref{def:green-minor} and $G$ from \cref{def:green-function}. -/)
  (proof := /-- The index type of the minor is in bijection with the full index type, and the inverse commutes with relabelling. -/)
  (latexEnv := "lemma"), simp]
theorem greenMinor_empty (H : Matrix n n ℂ) (z : ℂ) : greenMinor H ∅ z = greenFunction H z := by
  let e : {i // i ∉ (∅ : Finset n)} ≃ n := Equiv.subtypeUnivEquiv fun i ↦ notMem_empty i
  have h : greenFunction (H.submatrixCompl ∅) z = (greenFunction H z).submatrix e e := by
    rw [greenFunction, greenFunction, ← inv_submatrix_equiv]
    congr 1
    ext a b
    simp [Matrix.one_apply, e, Subtype.ext_iff]
  ext i j
  rw [greenMinor, of_apply, dite_eq_left ⟨notMem_empty i, notMem_empty j⟩, h]
  rfl

/-- The Green function of the minor depends only on the entries of `H` with both indices outside
`T`. For a random matrix with independent entries this gives the independence of `G⁽ᵀ⁾` from the
rows and columns in `T`. -/
@[blueprint "lem:green-minor-congr"
  (title := /-- Dependence on the retained entries -/)
  (statement := /-- If $h_{ij}=h'_{ij}$ for all $i,j\notin T$, then $H$ and $H'$ have the same $G^{(T)}$ of \cref{def:green-minor}. -/)
  (proof := /-- The two minors are equal. -/)
  (latexEnv := "lemma")]
theorem greenMinor_congr (h : ∀ i ∉ T, ∀ j ∉ T, H i j = H' i j) :
    greenMinor H T z = greenMinor H' T z := by
  have : H.submatrixCompl T = H'.submatrixCompl T := ext fun i j ↦ h i i.property j j.property
  simp only [greenMinor, this]

/-- The Green function of a minor does not change if a removed row and column are replaced by
zeros. -/
-- leanbrowse: supporting = Green function of a minor
@[blueprint "lem:green-minor-erase-index"
  (title := /-- Erasing a removed index -/)
  (statement := /-- For $r\in T$ the Green function $G^{(T)}$ of \cref{def:green-minor} does not change if the row and the column $r$ of the matrix are replaced by $0$, \cref{def:erase-index}. -/)
  (proof := /-- \cref{lem:green-minor-congr}. -/)
  (latexEnv := "lemma")]
theorem greenMinor_eraseIndex (A : Matrix n n ℂ) (z : ℂ) {T : Finset n} {r : n} (hr : r ∈ T) :
    greenMinor (A.eraseIndex r) T z = greenMinor A T z :=
  greenMinor_congr fun a ha b hb ↦ by
    have h1 : a ≠ r := fun h ↦ ha (h ▸ hr)
    have h2 : b ≠ r := fun h ↦ hb (h ▸ hr)
    simp [eraseIndex_apply, h1, h2]

/-- The transpose of the Green function of a minor. -/
@[blueprint "lem:green-minor-transpose"
  (title := /-- Transpose for minors -/)
  (statement := /-- The transpose of $G^{(T)}$ of \cref{def:green-minor} for $H$ is $G^{(T)}$ for $H^{\mathsf T}$. -/)
  (proof := /-- \cref{lem:green-transpose} for the minor. -/)
  (latexEnv := "lemma")]
theorem transpose_greenMinor (H : Matrix n n ℂ) (T : Finset n) (z : ℂ) :
    (greenMinor H T z)ᵀ = greenMinor Hᵀ T z := by
  ext i j
  have h := transpose_greenFunction (H.submatrixCompl T) z
  rw [transpose_submatrix] at h
  simp only [greenMinor, transpose_apply, of_apply, ← h, and_comm]

/-- For a Hermitian matrix, `G⁽ᵀ⁾(z)ᴴ = G⁽ᵀ⁾(conj z)`. -/
@[blueprint "lem:green-minor-adjoint"
  (title := /-- Adjoint for minors -/)
  (statement := /-- If $H$ is Hermitian, then $G^{(T)}(z)^*=G^{(T)}(\bar z)$ for the matrices of \cref{def:green-minor}. -/)
  (proof := /-- \cref{lem:green-adjoint} for the minor. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.conjTranspose_greenMinor (hH : H.IsHermitian) (T : Finset n) (z : ℂ) :
    (greenMinor H T z)ᴴ = greenMinor H T (conj z) := by
  ext i j
  have h := (hH.submatrix (Subtype.val : {i // i ∉ T} → n)).conjTranspose_greenFunction z
  simp only [greenMinor, conjTranspose_apply, of_apply, ← h, and_comm (a := i ∉ T)]
  split_ifs <;> simp

/-- The minors of `H - z` are invertible off the real axis if `H` is Hermitian. -/
@[blueprint "lem:green-minor-unit"
  (title := /-- Invertibility of the minors -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z\ne0$, then $H^{(T)}-z$ is invertible for every finite set $T$, with $H^{(T)}$ from \cref{def:minor}. -/)
  (proof := /-- The minor is Hermitian, so \cref{lem:green-unit} applies. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.isUnit_submatrixCompl_sub_smul_one (hH : H.IsHermitian) (hz : z.im ≠ 0) :
    IsUnit (H.submatrixCompl T - z • (1 : Matrix {i // i ∉ T} {i // i ∉ T} ℂ)) :=
  (hH.submatrix _).isUnit_sub_smul_one hz

/-! ### Sums over the retained indices -/

omit [Fintype n] [DecidableEq n] in
/-- A sum whose terms vanish on `T` is a sum over the complement of `T`. -/
@[blueprint "lem:sum-complement"
  (title := /-- Sums over the complement -/)
  (statement := /-- If $f(i)=0$ for every $i\in T$, then $\sum_if(i)=\sum_{i\notin T}f(i)$. -/)
  (proof := /-- Drop the vanishing terms. -/)
  (latexEnv := "lemma")]
theorem sum_eq_sum_subtype_notMem [Fintype n] [DecidableEq n] {M : Type*} [AddCommMonoid M]
    {f : n → M} (hf : ∀ i ∈ T, f i = 0) : ∑ i, f i = ∑ i : {i // i ∉ T}, f i := by
  rw [← sum_subtype (univ.filter (· ∉ T)) (by simp) f, sum_filter_of_ne]
  exact fun i _ hi hT ↦ hi (hf i hT)

/-- The trace of `greenMinor` is the trace of the Green function of the minor. -/
@[blueprint "lem:green-minor-trace"
  (title := /-- Trace for minors -/)
  (statement := /-- $\sum_iG^{(T)}_{ii}(z)=\operatorname{tr}(H^{(T)}-z)^{-1}$, with $G^{(T)}$ from \cref{def:green-minor}. -/)
  (proof := /-- The terms with $i\in T$ vanish by \cref{lem:green-minor-row-zero}, so \cref{lem:sum-complement} applies. -/)
  (latexEnv := "lemma")]
theorem trace_greenMinor (H : Matrix n n ℂ) (T : Finset n) (z : ℂ) :
    (greenMinor H T z).trace = (greenFunction (H.submatrixCompl T) z).trace := by
  simp only [trace, diag_apply]
  rw [sum_eq_sum_subtype_notMem fun i hi ↦ greenMinor_apply_of_mem_left hi]
  simp only [greenMinor_coe]

/-- The identity `H G⁽ᵀ⁾ = 1 + z G⁽ᵀ⁾` on the rows outside `T`. -/
@[blueprint "lem:green-minor-mul-left"
  (title := /-- The product $HG^{(T)}$ -/)
  (statement := /-- If $H^{(T)}-z$ is invertible and $i,j\notin T$, then $\sum_kh_{ik}G^{(T)}_{kj}=\delta_{ij}+zG^{(T)}_{ij}$, with $G^{(T)}$ from \cref{def:green-minor}. -/)
  (proof := /-- The terms with $k\in T$ vanish by \cref{lem:green-minor-row-zero} and are dropped with \cref{lem:sum-complement}. The rest is \cref{lem:green-mul-left} for the minor. -/)
  (latexEnv := "lemma")]
theorem mul_greenMinor_apply (hT : IsUnit (H.submatrixCompl T - z • (1 : Matrix _ _ ℂ)))
    (hi : i ∉ T) (hj : j ∉ T) :
    (H * greenMinor H T z) i j = (1 : Matrix n n ℂ) i j + z * greenMinor H T z i j := by
  have h := congrFun₂ (mul_greenFunction hT) ⟨i, hi⟩ ⟨j, hj⟩
  rw [Matrix.mul_apply] at h
  rw [Matrix.mul_apply, sum_eq_sum_subtype_notMem fun k hk ↦ by
    rw [greenMinor_apply_of_mem_left hk, mul_zero]]
  have hc (a b : {i // i ∉ T}) := greenMinor_coe H T z a b
  simpa [← hc, Matrix.one_apply] using h

/-- The identity `G⁽ᵀ⁾ H = 1 + z G⁽ᵀ⁾` on the columns outside `T`. -/
@[blueprint "lem:green-minor-mul-right"
  (title := /-- The product $G^{(T)}H$ -/)
  (statement := /-- If $H^{(T)}-z$ is invertible and $i,j\notin T$, then $\sum_kG^{(T)}_{ik}h_{kj}=\delta_{ij}+zG^{(T)}_{ij}$, with $G^{(T)}$ from \cref{def:green-minor}. -/)
  (proof := /-- The terms with $k\in T$ vanish by \cref{lem:green-minor-column-zero} and are dropped with \cref{lem:sum-complement}. The rest is \cref{lem:green-mul-right} for the minor. -/)
  (latexEnv := "lemma")]
theorem greenMinor_mul_apply (hT : IsUnit (H.submatrixCompl T - z • (1 : Matrix _ _ ℂ)))
    (hi : i ∉ T) (hj : j ∉ T) :
    (greenMinor H T z * H) i j = (1 : Matrix n n ℂ) i j + z * greenMinor H T z i j := by
  have h := congrFun₂ (greenFunction_mul hT) ⟨i, hi⟩ ⟨j, hj⟩
  rw [Matrix.mul_apply] at h
  rw [Matrix.mul_apply, sum_eq_sum_subtype_notMem fun k hk ↦ by
    rw [greenMinor_apply_of_mem_right hk, zero_mul]]
  have hc (a b : {i // i ∉ T}) := greenMinor_coe H T z a b
  simpa [← hc, Matrix.one_apply] using h

/-! ### Removing indices -/

/-- Relation between the Green functions of two nested minors. This is the source of the other
removal identities. -/
@[blueprint "prop:green-minor-nested"
  (title := /-- Nested minors -/)
  (statement := /-- Let $T\subseteq S$ and let $H^{(T)}-z$ and $H^{(S)}-z$ be invertible. Then $G^{(S)}_{ij}=G^{(T)}_{ij}+\sum_{l\in S}G^{(T)}_{il}\sum_kh_{lk}G^{(S)}_{kj}$ for all $i$ and all $j\notin S$, with the matrices of \cref{def:green-minor}. -/)
  (proof := /-- For $i\in T$ both sides vanish by \cref{lem:green-minor-row-zero}. Otherwise compute $(G^{(T)}HG^{(S)})_{ij}$ in two ways: with \cref{lem:green-minor-mul-right} for $G^{(T)}H$, and with \cref{lem:green-minor-mul-left} for the rows of $HG^{(S)}$ outside $S$. -/)
  (latexEnv := "proposition")]
theorem greenMinor_eq_add_sum (hTS : T ⊆ S)
    (hT : IsUnit (H.submatrixCompl T - z • (1 : Matrix _ _ ℂ)))
    (hS : IsUnit (H.submatrixCompl S - z • (1 : Matrix _ _ ℂ))) (i : n) (hj : j ∉ S) :
    greenMinor H S z i j = greenMinor H T z i j +
      ∑ l ∈ S, greenMinor H T z i l * (H * greenMinor H S z) l j := by
  by_cases hi : i ∈ T
  · simp [greenMinor_apply_of_mem_left hi, greenMinor_apply_of_mem_left (hTS hi)]
  have h1 : (greenMinor H T z * H * greenMinor H S z) i j =
      greenMinor H S z i j + z * (greenMinor H T z * greenMinor H S z) i j := by
    have (m : n) : (greenMinor H T z * H) i m * greenMinor H S z m j =
        (1 : Matrix n n ℂ) i m * greenMinor H S z m j +
          z * (greenMinor H T z i m * greenMinor H S z m j) := by
      by_cases hm : m ∈ T
      · simp [greenMinor_apply_of_mem_left (hTS hm)]
      · rw [greenMinor_mul_apply hT hi hm]
        ring
    rw [Matrix.mul_apply, sum_congr rfl fun m _ ↦ this m, sum_add_distrib, ← mul_sum,
      ← Matrix.mul_apply, ← Matrix.mul_apply, one_mul]
  have h2 : (greenMinor H T z * (H * greenMinor H S z)) i j =
      greenMinor H T z i j + z * (greenMinor H T z * greenMinor H S z) i j +
        ∑ l ∈ S, greenMinor H T z i l * (H * greenMinor H S z) l j := by
    have (m : n) : greenMinor H T z i m * (H * greenMinor H S z) m j =
        greenMinor H T z i m * (1 : Matrix n n ℂ) m j +
          z * (greenMinor H T z i m * greenMinor H S z m j) +
          if m ∈ S then greenMinor H T z i m * (H * greenMinor H S z) m j else 0 := by
      by_cases hm : m ∈ S
      · simp [greenMinor_apply_of_mem_left hm, hm, Matrix.one_apply_ne (ne_of_mem_of_not_mem hm hj)]
      · rw [mul_greenMinor_apply hS hm hj, ite_eq_right hm]
        ring
    rw [Matrix.mul_apply, sum_congr rfl fun m _ ↦ this m, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← Matrix.mul_apply, ← Matrix.mul_apply, mul_one, sum_ite_mem, univ_inter]
  rw [← Matrix.mul_assoc, h1] at h2
  linear_combination h2

/-- **Row formula**: an off-diagonal entry of `G⁽ᵀ⁾` in terms of row `i` of `H` and of the minor
without `i`. All sums may be read as sums over the indices outside `T ∪ {i}`. -/
@[blueprint "prop:green-row"
  (title := /-- Row formula -/)
  (statement := /-- Let $H^{(T)}-z$ and $H^{(T\cup\{i\})}-z$ be invertible. Then $G^{(T)}_{ij}=-G^{(T)}_{ii}\sum_kh_{ik}G^{(T\cup\{i\})}_{kj}$ for all $j\ne i$, with the matrices of \cref{def:green-minor}. -/)
  (proof := /-- \cref{prop:green-minor-nested} with $S=T\cup\{i\}$ in row $i$, where the left-hand side vanishes. If $j\in T$ or $i\in T$, both sides vanish. -/)
  (latexEnv := "proposition")]
theorem greenMinor_apply_eq_neg_mul_sum (hT : IsUnit (H.submatrixCompl T - z • (1 : Matrix _ _ ℂ)))
    (hT' : IsUnit (H.submatrixCompl (insert i T) - z • (1 : Matrix _ _ ℂ))) (hij : i ≠ j) :
    greenMinor H T z i j =
      -(greenMinor H T z i i * ∑ k, H i k * greenMinor H (insert i T) z k j) := by
  by_cases hj : j ∈ T
  · simp [greenMinor_apply_of_mem_right hj, greenMinor_apply_of_mem_right (mem_insert_of_mem hj)]
  have h := greenMinor_eq_add_sum (subset_insert i T) hT hT' i (j := j) (by simp [hij.symm, hj])
  rw [greenMinor_apply_of_mem_left (mem_insert_self i T), sum_eq_single_of_mem i
    (mem_insert_self i T), Matrix.mul_apply] at h
  · linear_combination -h
  · intro l hl hli
    rw [greenMinor_apply_of_mem_right (mem_of_mem_insert_of_ne hl hli), zero_mul]

/-- **Column formula**, the transpose of `Matrix.greenMinor_apply_eq_neg_mul_sum`. -/
@[blueprint "lem:green-column"
  (title := /-- Column formula -/)
  (statement := /-- Let $H^{(T)}-z$ and $H^{(T\cup\{j\})}-z$ be invertible. Then $G^{(T)}_{ij}=-G^{(T)}_{jj}\sum_kG^{(T\cup\{j\})}_{ik}h_{kj}$ for all $i\ne j$, with the matrices of \cref{def:green-minor}. -/)
  (proof := /-- \cref{prop:green-row} for the transposed matrix, with \cref{lem:green-minor-transpose}. -/)
  (latexEnv := "lemma")]
theorem greenMinor_apply_eq_neg_mul_sum_right
    (hT : IsUnit (H.submatrixCompl T - z • (1 : Matrix _ _ ℂ)))
    (hT' : IsUnit (H.submatrixCompl (insert j T) - z • (1 : Matrix _ _ ℂ))) (hij : i ≠ j) :
    greenMinor H T z i j =
      -(greenMinor H T z j j * ∑ k, greenMinor H (insert j T) z i k * H k j) := by
  have ht (S : Finset n) (h : IsUnit (H.submatrixCompl S - z • (1 : Matrix _ _ ℂ))) :
      IsUnit (Hᵀ.submatrixCompl S - z • (1 : Matrix _ _ ℂ)) := by
    simpa [transpose_submatrix] using (isUnit_transpose _).2 h
  have h := greenMinor_apply_eq_neg_mul_sum (ht _ hT) (ht _ hT') hij.symm
  simpa only [← transpose_greenMinor, transpose_apply, mul_comm (H _ j)] using h

/-- A diagonal entry of `G⁽ᵀ⁾` does not vanish if one more index can be removed. -/
@[blueprint "lem:green-minor-diag-ne-zero"
  (title := /-- Diagonal entries of minors -/)
  (statement := /-- If $i\notin T$ and $H^{(T)}-z$ and $H^{(T\cup\{i\})}-z$ are invertible, then $G^{(T)}_{ii}\ne0$, with $G^{(T)}$ from \cref{def:green-minor}. -/)
  (proof := /-- If $G^{(T)}_{ii}=0$, then row $i$ of $G^{(T)}$ vanishes by \cref{prop:green-row}. This contradicts \cref{lem:green-minor-mul-right}. -/)
  (latexEnv := "lemma")]
theorem greenMinor_apply_self_ne_zero (hT : IsUnit (H.submatrixCompl T - z • (1 : Matrix _ _ ℂ)))
    (hT' : IsUnit (H.submatrixCompl (insert i T) - z • (1 : Matrix _ _ ℂ))) (hi : i ∉ T) :
    greenMinor H T z i i ≠ 0 := by
  intro h0
  have hrow (j : n) : greenMinor H T z i j = 0 := by
    rcases eq_or_ne i j with rfl | hij
    · exact h0
    · rw [greenMinor_apply_eq_neg_mul_sum hT hT' hij, h0, zero_mul, neg_zero]
  simpa [Matrix.mul_apply, hrow] using greenMinor_mul_apply hT hi hi

/-- **Removal of one index**. The identity holds for all indices, also if some of them are equal or
are in `T`. -/
@[blueprint "thm:green-minor-update"
  (title := /-- Removing one index -/)
  (statement := /-- Let $H^{(T)}-z$ and $H^{(T\cup\{k\})}-z$ be invertible. Then $G^{(T)}_{ij}=G^{(T\cup\{k\})}_{ij}+\frac{G^{(T)}_{ik}G^{(T)}_{kj}}{G^{(T)}_{kk}}$ for all $i,j$, with the matrices of \cref{def:green-minor}. If $k\in T$, the quotient is read as $0$. -/)
  (proof := /-- For $j\ne k$ insert \cref{prop:green-row} for row $k$ into \cref{prop:green-minor-nested} with $S=T\cup\{k\}$, and divide by $G^{(T)}_{kk}$, which is not zero by \cref{lem:green-minor-diag-ne-zero}. The cases $j=k$, $k\in T$ and $j\in T$ are immediate. -/)
  (latexEnv := "theorem")]
theorem greenMinor_eq_greenMinor_insert_add
    (hT : IsUnit (H.submatrixCompl T - z • (1 : Matrix _ _ ℂ)))
    (hT' : IsUnit (H.submatrixCompl (insert k T) - z • (1 : Matrix _ _ ℂ))) (i j : n) :
    greenMinor H T z i j = greenMinor H (insert k T) z i j +
      greenMinor H T z i k * greenMinor H T z k j / greenMinor H T z k k := by
  by_cases hk : k ∈ T
  · simp [insert_eq_of_mem hk, greenMinor_apply_of_mem_left hk]
  have hne := greenMinor_apply_self_ne_zero hT hT' hk
  rcases eq_or_ne k j with rfl | hkj
  · rw [greenMinor_apply_of_mem_right (mem_insert_self k T), zero_add, mul_div_cancel_right₀ _ hne]
  by_cases hj : j ∈ T
  · simp [greenMinor_apply_of_mem_right hj, greenMinor_apply_of_mem_right (mem_insert_of_mem hj)]
  have h := greenMinor_eq_add_sum (subset_insert k T) hT hT' i (j := j) (by simp [hkj.symm, hj])
  rw [sum_eq_single_of_mem k (mem_insert_self k T), Matrix.mul_apply] at h
  · rw [h, greenMinor_apply_eq_neg_mul_sum hT hT' hkj]
    field_simp
    ring
  · intro l hl hlk
    rw [greenMinor_apply_of_mem_right (mem_of_mem_insert_of_ne hl hlk), zero_mul]

/-- Removal of one index for the inverse of a diagonal entry. For a Hermitian matrix and
`Im z ≠ 0`, use `Matrix.IsHermitian.inv_greenMinor_sub_inv_greenMinor_insert`. -/
@[blueprint "prop:green-minor-inverse-update"
  (title := /-- Removing one index, inverse entries -/)
  (statement := /-- Let $H^{(T)}-z$ and $H^{(T\cup\{k\})}-z$ be invertible, $G^{(T)}_{ii}\ne0$ and $G^{(T\cup\{k\})}_{ii}\ne0$. Then $\frac1{G^{(T)}_{ii}}-\frac1{G^{(T\cup\{k\})}_{ii}}=-\frac{G^{(T)}_{ik}G^{(T)}_{ki}}{G^{(T)}_{ii}\,G^{(T\cup\{k\})}_{ii}\,G^{(T)}_{kk}}$, with the matrices of \cref{def:green-minor}. -/)
  (proof := /-- Divide \cref{thm:green-minor-update} for $i=j$ by $G^{(T)}_{ii}G^{(T\cup\{k\})}_{ii}$. -/)
  (latexEnv := "proposition")]
theorem inv_greenMinor_sub_inv_greenMinor_insert
    (hT : IsUnit (H.submatrixCompl T - z • (1 : Matrix _ _ ℂ)))
    (hT' : IsUnit (H.submatrixCompl (insert k T) - z • (1 : Matrix _ _ ℂ)))
    (hi : greenMinor H T z i i ≠ 0) (hi' : greenMinor H (insert k T) z i i ≠ 0) :
    (greenMinor H T z i i)⁻¹ - (greenMinor H (insert k T) z i i)⁻¹ =
      -(greenMinor H T z i k * greenMinor H T z k i /
        (greenMinor H T z i i * greenMinor H (insert k T) z i i * greenMinor H T z k k)) := by
  have h : greenMinor H T z i k * greenMinor H T z k i / greenMinor H T z k k =
      greenMinor H T z i i - greenMinor H (insert k T) z i i :=
    (sub_eq_of_eq_add' (greenMinor_eq_greenMinor_insert_add hT hT' i i)).symm
  rw [mul_comm (_ * _) (greenMinor H T z k k), ← div_div, h, _root_.inv_sub_inv hi hi', ← neg_div,
    neg_sub]

/-! ### Hermitian matrices off the real axis -/

/-- For a Hermitian matrix, a diagonal entry of `G⁽ᵀ⁾` with index outside `T` does not vanish off
the real axis. -/
@[blueprint "lem:green-minor-diag-ne-zero-hermitian"
  (title := /-- Diagonal entries of minors, Hermitian case -/)
  (statement := /-- If $H$ is Hermitian, $\operatorname{Im}z\ne0$ and $i\notin T$, then $G^{(T)}_{ii}(z)\ne0$, with $G^{(T)}$ from \cref{def:green-minor}. -/)
  (proof := /-- \cref{lem:green-minor-diag-ne-zero} and \cref{lem:green-minor-unit}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.greenMinor_apply_self_ne_zero (hH : H.IsHermitian) (hz : z.im ≠ 0)
    (hi : i ∉ T) : greenMinor H T z i i ≠ 0 :=
  Matrix.greenMinor_apply_self_ne_zero (hH.isUnit_submatrixCompl_sub_smul_one hz)
    (hH.isUnit_submatrixCompl_sub_smul_one hz) hi

/-- **Removal of one index** from a minor of a Hermitian matrix. The identity holds for all indices,
also if some of them are equal or are in `T`. -/
@[blueprint "prop:green-minor-update-hermitian"
  (title := /-- Removing one index, Hermitian case -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z\ne0$, then $G^{(T)}_{ij}-G^{(T\cup\{k\})}_{ij}=\frac{G^{(T)}_{ik}G^{(T)}_{kj}}{G^{(T)}_{kk}}$ for all $i,j,k$ and every finite set $T$, with the matrices of \cref{def:green-minor}. If $k\in T$, the quotient is read as $0$. -/)
  (proof := /-- \cref{thm:green-minor-update}, by \cref{lem:green-minor-unit}. -/)
  (latexEnv := "proposition")]
theorem IsHermitian.greenMinor_sub_greenMinor_insert (hH : H.IsHermitian) (hz : z.im ≠ 0)
    (T : Finset n) (i j k : n) :
    greenMinor H T z i j - greenMinor H (insert k T) z i j =
      greenMinor H T z i k * greenMinor H T z k j / greenMinor H T z k k :=
  sub_eq_of_eq_add' (greenMinor_eq_greenMinor_insert_add (hH.isUnit_submatrixCompl_sub_smul_one hz)
    (hH.isUnit_submatrixCompl_sub_smul_one hz) i j)

/-- Removal of one index from a minor of a Hermitian matrix, for the inverse of a diagonal entry.
If `i ∈ T`, both sides are `0`. -/
@[blueprint "prop:green-minor-inverse-update-hermitian"
  (title := /-- Removing one index, inverse entries, Hermitian case -/)
  (statement := /-- If $H$ is Hermitian, $\operatorname{Im}z\ne0$, $i\notin T$ and $i\ne k$, then $\frac1{G^{(T)}_{ii}}-\frac1{G^{(T\cup\{k\})}_{ii}}=-\frac{G^{(T)}_{ik}G^{(T)}_{ki}}{G^{(T)}_{ii}\,G^{(T\cup\{k\})}_{ii}\,G^{(T)}_{kk}}$, with the matrices of \cref{def:green-minor}. In Lean the case $i\in T$ is included, where all terms are read as $0$. -/)
  (proof := /-- \cref{prop:green-minor-inverse-update}, by \cref{lem:green-minor-unit} and \cref{lem:green-minor-diag-ne-zero-hermitian}. If $i\in T$, all entries vanish by \cref{lem:green-minor-row-zero}. -/)
  (latexEnv := "proposition")]
theorem IsHermitian.inv_greenMinor_sub_inv_greenMinor_insert (hH : H.IsHermitian) (hz : z.im ≠ 0)
    (T : Finset n) (hik : i ≠ k) :
    (greenMinor H T z i i)⁻¹ - (greenMinor H (insert k T) z i i)⁻¹ =
      -(greenMinor H T z i k * greenMinor H T z k i /
        (greenMinor H T z i i * greenMinor H (insert k T) z i i * greenMinor H T z k k)) := by
  by_cases hi : i ∈ T
  · simp [greenMinor_apply_of_mem_left hi, greenMinor_apply_of_mem_left (mem_insert_of_mem hi)]
  · exact Matrix.inv_greenMinor_sub_inv_greenMinor_insert (hH.isUnit_submatrixCompl_sub_smul_one hz)
      (hH.isUnit_submatrixCompl_sub_smul_one hz) (hH.greenMinor_apply_self_ne_zero hz hi)
      (hH.greenMinor_apply_self_ne_zero hz (by simp [hik, hi]))

/-- **Ward identity** for a minor. It holds for every index: both sides vanish on `T`. -/
@[blueprint "prop:ward-minor"
  (title := /-- Ward identity for minors -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z\ne0$, then $\sum_j|G^{(T)}_{ij}(z)|^2=\operatorname{Im}G^{(T)}_{ii}(z)/\operatorname{Im}z$ for every $i$, with $G^{(T)}$ from \cref{def:green-minor}. -/)
  (proof := /-- \cref{thm:ward} for the minor, since the terms with $j\in T$ vanish by \cref{lem:green-minor-column-zero} and can be dropped with \cref{lem:sum-complement}. -/)
  (latexEnv := "proposition")]
theorem IsHermitian.sum_norm_sq_greenMinor (hH : H.IsHermitian) (hz : z.im ≠ 0) (T : Finset n)
    (i : n) :
    ∑ j, ‖greenMinor H T z i j‖ ^ 2 = (greenMinor H T z i i).im / z.im := by
  by_cases hi : i ∈ T
  · simp [greenMinor_apply_of_mem_left hi]
  rw [sum_eq_sum_subtype_notMem (T := T) fun j hj ↦ by
    rw [greenMinor_apply_of_mem_right hj, norm_zero, zero_pow two_ne_zero]]
  have h := (hH.submatrix (Subtype.val : {i // i ∉ T} → n)).sum_norm_sq_greenFunction hz ⟨i, hi⟩
  simpa only [← greenMinor_coe] using h

/-- **Ward identity** for the columns of a minor. -/
@[blueprint "lem:ward-minor-column"
  (title := /-- Ward identity for columns of minors -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z\ne0$, then $\sum_j|G^{(T)}_{ji}(z)|^2=\operatorname{Im}G^{(T)}_{ii}(z)/\operatorname{Im}z$ for every $i$, with $G^{(T)}$ from \cref{def:green-minor}. -/)
  (proof := /-- Apply \cref{prop:ward-minor} at $\bar z$ and use \cref{lem:green-minor-adjoint}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.sum_norm_sq_greenMinor_col (hH : H.IsHermitian) (hz : z.im ≠ 0) (T : Finset n)
    (i : n) :
    ∑ j, ‖greenMinor H T z j i‖ ^ 2 = (greenMinor H T z i i).im / z.im := by
  have h := hH.sum_norm_sq_greenMinor (z := conj z) (by simpa using hz) T i
  rw [← hH.conjTranspose_greenMinor] at h
  simpa using h

/-- Every entry of the Green function of a minor is at most `1 / |Im z|`. -/
@[blueprint "lem:green-minor-entry-norm"
  (title := /-- Entry bound for minors -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z\ne0$, then $|G^{(T)}_{ij}(z)|\le1/|\operatorname{Im}z|$ for all $i,j$, with $G^{(T)}$ from \cref{def:green-minor}. -/)
  (proof := /-- \cref{lem:green-entry-norm} for the minor. The other entries are zero. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.norm_greenMinor_apply_le (hH : H.IsHermitian) (hz : z.im ≠ 0) (T : Finset n)
    (i j : n) : ‖greenMinor H T z i j‖ ≤ |z.im|⁻¹ := by
  rw [greenMinor, of_apply]
  split_ifs with h
  · exact (hH.submatrix _).norm_greenFunction_apply_le hz _ _
  · simp

/-- The diagonal entries of the Green function of a minor with index outside `T` are in the upper
half-plane if `z` is. -/
@[blueprint "lem:green-minor-im-pos"
  (title := /-- Positivity for minors -/)
  (statement := /-- If $H$ is Hermitian, $\operatorname{Im}z>0$ and $i\notin T$, then $\operatorname{Im}G^{(T)}_{ii}(z)>0$, with $G^{(T)}$ from \cref{def:green-minor}. -/)
  (proof := /-- \cref{lem:green-im-pos} for the minor. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.im_greenMinor_apply_self_pos (hH : H.IsHermitian) (hz : 0 < z.im)
    (hi : i ∉ T) : 0 < (greenMinor H T z i i).im := by
  rw [show greenMinor H T z i i = _ from greenMinor_coe H T z ⟨i, hi⟩ ⟨i, hi⟩]
  exact (hH.submatrix _).im_greenFunction_apply_self_pos hz _

end Matrix

end

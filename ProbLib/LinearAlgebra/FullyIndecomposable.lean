/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import Architect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.Hall.Basic

/-!
# Fully indecomposable matrices

A square matrix is fully indecomposable if it has no zero submatrix of size `p × q` with `p, q ≥ 1`
and `p + q ≥ n`. In contrast to irreducibility, the property is invariant under independent
permutations of the rows and of the columns.

The last theorem concerns the functional `w ↦ ⟨w, A w⟩ - 2 ∑ log w i` on positive vectors, whose
critical points `w` make `w i * A i j * w j` doubly stochastic. If `A` is fully indecomposable, the
sublevel sets of the functional are bounded, with constants that depend on `A` only through its
dimension and its smallest positive entry.

## Main definitions

* `Matrix.IsFullyIndecomposable`

## Main statements

* `Matrix.IsFullyIndecomposable.exists_perm`: some permutation avoids the zeros of the matrix.
* `Matrix.IsFullyIndecomposable.pow_pos`: the powers `A ^ m` with `m ≥ n - 1` are positive.
* `Matrix.IsIrreducible.isFullyIndecomposable`: irreducible matrices with positive diagonal.
* `Matrix.exists_forall_isFullyIndecomposable_le`: bounded sublevel sets.

## References

* [R. B. Bapat, T. E. S. Raghavan, *Nonnegative Matrices and Applications*][bapat_raghavan1997]
* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Proposition 6.9 and Lemma 6.10

## Tags

fully indecomposable matrix, doubly stochastic scaling, Hall's theorem
-/

@[expose] public section

open Finset

namespace Matrix

variable {m n R : Type*} [Fintype m] [Fintype n]

/-- A square matrix is fully indecomposable if every submatrix with `p ≥ 1` rows and `q ≥ 1`
columns, `p + q ≥ n`, has a nonzero entry. A `1 × 1` matrix is fully indecomposable if and only if
its entry is not zero. The matrix with empty index type is fully indecomposable. -/
@[blueprint "def:fully-indecomposable"
  (title := /-- Fully indecomposable matrix -/)
  (statement := /-- An $n\times n$ matrix $A$ is fully indecomposable if for all non-empty sets $I,J$ of indices with $|I|+|J|\ge n$ there are $i\in I$ and $j\in J$ with $A_{ij}\ne0$. -/)]
def IsFullyIndecomposable [Zero R] (A : Matrix n n R) : Prop :=
  ∀ I J : Finset n, I.Nonempty → J.Nonempty → Fintype.card n ≤ #I + #J →
    ∃ i ∈ I, ∃ j ∈ J, A i j ≠ 0

namespace IsFullyIndecomposable

section Zero

variable [Zero R] {A : Matrix n n R}

/-- Full indecomposability is invariant under independent permutations of rows and columns. -/
@[blueprint "lem:fully-indecomposable-permute"
  (title := /-- Permutation of rows and columns -/)
  (statement := /-- If $A$ is fully indecomposable, \cref{def:fully-indecomposable}, and $e,f$ are bijections onto its index set, then $(A_{e(i)f(j)})_{ij}$ is fully indecomposable. -/)
  (proof := /-- Bijections preserve the cardinality of the sets of indices. -/)
  (latexEnv := "lemma")]
theorem submatrix (hA : A.IsFullyIndecomposable) (e f : m ≃ n) :
    (A.submatrix e f).IsFullyIndecomposable := fun I J hI hJ h ↦ by
  obtain ⟨i, hi, j, hj, hij⟩ := hA (I.map e.toEmbedding) (J.map f.toEmbedding) (hI.map) (hJ.map)
    (by simpa [← Fintype.card_congr e] using h)
  obtain ⟨i, hi', rfl⟩ := mem_map.1 hi
  obtain ⟨j, hj', rfl⟩ := mem_map.1 hj
  exact ⟨i, hi', j, hj', hij⟩

/-- Full indecomposability depends only on the zeros of the matrix, and is inherited by matrices
with fewer zeros. -/
-- leanbrowse: supporting = zeros
@[blueprint "lem:fully-indecomposable-mono"
  (title := /-- Fewer zeros -/)
  (statement := /-- If $A$ is fully indecomposable, \cref{def:fully-indecomposable}, and $B_{ij}\ne0$ whenever $A_{ij}\ne0$, then $B$ is fully indecomposable. -/)
  (proof := /-- A nonzero entry of a submatrix of $A$ is a nonzero entry of the submatrix of $B$. -/)
  (latexEnv := "lemma")]
theorem of_ne_zero {R' : Type*} [Zero R'] {B : Matrix n n R'} (hA : A.IsFullyIndecomposable)
    (h : ∀ i j, A i j ≠ 0 → B i j ≠ 0) : B.IsFullyIndecomposable := fun I J hI hJ hc ↦ by
  obtain ⟨i, hi, j, hj, hij⟩ := hA I J hI hJ hc
  exact ⟨i, hi, j, hj, h i j hij⟩

/-- Every row of a fully indecomposable matrix has a nonzero entry. -/
-- leanbrowse: supporting = rows
@[blueprint "lem:fully-indecomposable-row"
  (title := /-- Rows of a fully indecomposable matrix -/)
  (statement := /-- Every row of a fully indecomposable matrix, \cref{def:fully-indecomposable}, has a nonzero entry. -/)
  (proof := /-- Take one row and all columns in the definition. -/)
  (latexEnv := "lemma")]
theorem exists_ne_zero (hA : A.IsFullyIndecomposable) (i : n) : ∃ j, A i j ≠ 0 := by
  obtain ⟨_, hk, j, -, h⟩ := hA {i} univ (singleton_nonempty i) ⟨i, mem_univ i⟩ (by simp)
  exact ⟨j, by simpa [mem_singleton.1 hk] using h⟩

/-- A proper non-empty set of rows of a fully indecomposable matrix meets strictly more columns. -/
@[blueprint "lem:fully-indecomposable-expansion"
  (title := /-- Sets of rows expand -/)
  (statement := /-- Let $A$ be fully indecomposable, \cref{def:fully-indecomposable}, and let $I$ be a non-empty proper set of indices. If $J$ contains every $j$ with $A_{ij}\ne0$ for some $i\in I$, then $|I|<|J|$. -/)
  (proof := /-- Otherwise the complement of $J$ has at least $n-|I|\ge1$ elements, and $A$ vanishes on $I\times J^c$. -/)
  (latexEnv := "lemma")]
theorem card_lt_card (hA : A.IsFullyIndecomposable) {I J : Finset n} (hI : I.Nonempty)
    (hI' : I ≠ univ) (hJ : ∀ i ∈ I, ∀ j, A i j ≠ 0 → j ∈ J) : #I < #J := by
  classical
  by_contra! h
  have hc := card_add_card_compl J
  have hlt := (card_lt_iff_ne_univ I).2 hI'
  obtain ⟨i, hi, j, hj, hij⟩ := hA I Jᶜ hI (card_pos.1 (by lia)) (by lia)
  exact (mem_compl.1 hj) (hJ i hi j hij)

/-- A fully indecomposable matrix has a permutation that avoids its zeros. -/
@[blueprint "lem:fully-indecomposable-permutation"
  (title := /-- A permutation without zeros -/)
  (statement := /-- If $A$ is fully indecomposable, \cref{def:fully-indecomposable}, there is a permutation $\sigma$ with $A_{i\sigma(i)}\ne0$ for all $i$. -/)
  (proof := /-- By \cref{lem:fully-indecomposable-expansion}, and since every column has a nonzero entry, every set of rows meets at least as many columns. This is the condition of Hall's marriage theorem. -/)
  (latexEnv := "lemma")]
theorem exists_perm (hA : A.IsFullyIndecomposable) : ∃ σ : Equiv.Perm n, ∀ i, A i (σ i) ≠ 0 := by
  classical
  obtain ⟨f, hf, h⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective
    fun i j ↦ A i j ≠ 0).1 fun I ↦ by
      rcases I.eq_empty_or_nonempty with rfl | hI
      · simp
      by_cases hI' : I = univ
      · obtain rfl := hI'
        refine card_le_card fun j _ ↦ ?_
        obtain ⟨i, hi, k, hk, hik⟩ := hA univ {j} hI (singleton_nonempty j) (by simp)
        exact mem_filter.2 ⟨mem_univ j, i, hi, by simpa [mem_singleton.1 hk] using hik⟩
      · exact (hA.card_lt_card hI hI' fun i hi j hij ↦ mem_filter.2 ⟨mem_univ j, i, hi, hij⟩).le
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), h⟩

end Zero

/-- The powers `A ^ m`, `m ≥ n - 1`, of a fully indecomposable matrix with non-negative entries are
positive. -/
@[blueprint "prop:fully-indecomposable-pow"
  (title := /-- Powers of a fully indecomposable matrix -/)
  (statement := /-- Let $A$ be a fully indecomposable $n\times n$ matrix, \cref{def:fully-indecomposable}, with non-negative entries. If $m\ge n-1$, all entries of $A^m$ are positive. -/)
  (proof := /-- Fix a row $i$ and let $R_m$ be the set of $j$ with $(A^m)_{ij}>0$. Then $R_{m+1}$ is the set of columns that meet the rows in $R_m$. By \cref{lem:fully-indecomposable-expansion} it has more elements than $R_m$ until all indices are reached. If all indices are reached, this remains so because every column has a nonzero entry. Hence $|R_m|\ge\min(m+1,n)$. -/)
  (latexEnv := "proposition")]
theorem pow_pos [DecidableEq n] [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix n n R} (hA : A.IsFullyIndecomposable) (h₀ : ∀ i j, 0 ≤ A i j) {k : ℕ}
    (hk : Fintype.card n ≤ k + 1) (i j : n) : 0 < (A ^ k) i j := by
  classical
  have hp : ∀ k i j, 0 ≤ (A ^ k) i j := by
    intro k
    induction k with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (h₀ l j)
  have hs : ∀ k l j, 0 < (A ^ k) i l → A l j ≠ 0 → 0 < (A ^ (k + 1)) i j := fun k l j hl hj ↦ by
    rw [pow_succ, Matrix.mul_apply]
    exact (mul_pos hl ((h₀ l j).lt_of_ne' hj)).trans_le
      (single_le_sum (f := fun l ↦ (A ^ k) i l * A l j)
        (fun l _ ↦ mul_nonneg (hp k i l) (h₀ l j)) (mem_univ l))
  have hc : ∀ k, min (k + 1) (Fintype.card n) ≤ #{j | 0 < (A ^ k) i j} := by
    intro k
    induction k with
    | zero => exact (min_le_left _ _).trans (card_pos.2 ⟨i, by simp⟩)
    | succ k ih =>
      by_cases hu : ({j | 0 < (A ^ k) i j} : Finset n) = univ
      · refine (min_le_right _ _).trans (card_le_card fun j _ ↦ ?_)
        obtain ⟨l, -, j', hj', h⟩ := hA univ {j} ⟨i, mem_univ i⟩ (singleton_nonempty j) (by simp)
        obtain rfl := mem_singleton.1 hj'
        exact mem_filter.2 ⟨mem_univ _, hs k l _ (mem_filter.1 (hu.ge (mem_univ l))).2 h⟩
      · have hn : ({j | 0 < (A ^ k) i j} : Finset n).Nonempty := card_pos.1 <|
          (lt_min k.succ_pos (Fintype.card_pos_iff.2 ⟨i⟩)).trans_le ih
        have := hA.card_lt_card hn hu (J := {j | 0 < (A ^ (k + 1)) i j}) fun l hl j hj ↦
          mem_filter.2 ⟨mem_univ j, hs k l j (mem_filter.1 hl).2 hj⟩
        lia
  have hu := (card_eq_iff_eq_univ _).1 ((card_le_univ _).antisymm
    ((le_min hk le_rfl).trans (hc k)))
  exact (mem_filter.1 (hu.ge (mem_univ j))).2

end IsFullyIndecomposable

/-- An irreducible matrix with nonzero diagonal is fully indecomposable. -/
@[blueprint "lem:irreducible-fully-indecomposable"
  (title := /-- Irreducible matrices with positive diagonal -/)
  (statement := /-- An irreducible matrix with non-negative entries whose diagonal entries do not vanish is fully indecomposable, \cref{def:fully-indecomposable}. -/)
  (proof := /-- Let $A$ vanish on $I\times J$ with $|I|+|J|\ge n$. The diagonal shows that $I$ and $J$ are disjoint, so $J$ is the complement of $I$. No path in the graph of $A$ leaves $I$, which contradicts irreducibility. -/)
  (latexEnv := "lemma")]
theorem IsIrreducible.isFullyIndecomposable [Ring R] [LinearOrder R] {A : Matrix n n R}
    (hA : A.IsIrreducible) (hd : ∀ i, A i i ≠ 0) : A.IsFullyIndecomposable := by
  classical
  intro I J ⟨i, hi⟩ ⟨j, hj⟩ h
  by_contra! h0
  have hdis : Disjoint I J := disjoint_left.2 fun k hk hk' ↦ hd k (h0 k hk k hk')
  have hu : I ∪ J = univ := (card_eq_iff_eq_univ _).1
    ((card_le_univ _).antisymm (by rwa [card_union_of_disjoint hdis]))
  let : Quiver n := A.toQuiver
  have hpath : ∀ {k : n}, Quiver.Path i k → k ∈ I := fun p ↦ by
    induction p with
    | nil => exact hi
    | @cons b c p e ih =>
      by_contra hc
      have hcJ : c ∈ J := (mem_union.1 (hu ▸ mem_univ c)).resolve_left hc
      exact e.down.ne' (h0 b ih c hcJ)
  obtain ⟨p, -⟩ := hA.connected i j
  exact disjoint_left.1 hdis (hpath p) hj

/-! ### The scaling functional -/

/-- Products of a positive vector with bounded functional: every product `w i * w j` over a nonzero
entry is bounded above, and the products along a permutation without zeros are bounded below. -/
-- leanbrowse: supporting = products
@[blueprint "lem:scaling-products"
  (title := /-- Products of the entries -/)
  (statement := /-- Let $A$ be an $n\times n$ matrix whose nonzero entries are at least $c>0$, let $\sigma$ be a permutation with $A_{i\sigma(i)}\ne0$, and let $w$ be a positive vector with $\sum_{ij}w_iA_{ij}w_j-2\sum_i\log w_i\le\Psi$. With $\ell=1+\log(c/2)$, $\frac c2w_iw_j\le\Psi-n\ell$ if $A_{ij}\ne0$, and $-\log(w_iw_{\sigma(i)})\le\Psi-(n-1)\ell$. -/)
  (proof := /-- The quadratic form is at least $c\,w_iw_j$ if $A_{ij}\ne0$, and at least $c\sum_kt_k$ with $t_k=w_kw_{\sigma(k)}$, hence at least the mean of the two. Since $2\sum\log w_k=\sum\log t_k$ and $\frac c2t-\log t\ge\ell$ for $t>0$, both claims follow. -/)
  (latexEnv := "lemma")]
private theorem mul_le_and_neg_log_le {A : Matrix n n ℝ} {c Ψ : ℝ} (hc : 0 < c)
    (hAc : ∀ i j, A i j ≠ 0 → c ≤ A i j) {σ : Equiv.Perm n} (hσ : ∀ i, A i (σ i) ≠ 0) {w : n → ℝ}
    (hw : ∀ i, 0 < w i) (h : ∑ i, ∑ j, w i * A i j * w j - 2 * ∑ i, Real.log (w i) ≤ Ψ) :
    (∀ i j, A i j ≠ 0 → c / 2 * (w i * w j) ≤ Ψ - Fintype.card n * (1 + Real.log (c / 2))) ∧
      ∀ i, -Real.log (w i * w (σ i)) ≤ Ψ - (Fintype.card n - 1) * (1 + Real.log (c / 2)) := by
  have ht : ∀ i, 0 < w i * w (σ i) := fun i ↦ mul_pos (hw i) (hw _)
  have hA0 : ∀ i j, 0 ≤ w i * A i j * w j := fun i j ↦ by
    have : 0 ≤ A i j := by
      by_cases h0 : A i j = 0
      · exact h0.ge
      · exact hc.le.trans (hAc i j h0)
    exact mul_nonneg (mul_nonneg (hw i).le this) (hw j).le
  have hterm : ∀ i j, A i j ≠ 0 → c * (w i * w j) ≤ w i * A i j * w j := fun i j h0 ↦ by
    nlinarith [mul_le_mul_of_nonneg_right (hAc i j h0) (mul_pos (hw i) (hw j)).le]
  have hlog : 2 * ∑ i, Real.log (w i) = ∑ i, Real.log (w i * w (σ i)) := by
    simp_rw [fun i ↦ Real.log_mul (hw i).ne' (hw (σ i)).ne', sum_add_distrib,
      Equiv.sum_comp σ fun i ↦ Real.log (w i), two_mul]
  have hℓ : ∀ i, 1 + Real.log (c / 2) ≤
      c / 2 * (w i * w (σ i)) - Real.log (w i * w (σ i)) := fun i ↦ by
    have := Real.log_le_sub_one_of_pos (mul_pos (half_pos hc) (ht i))
    rw [Real.log_mul (half_pos hc).ne' (ht i).ne'] at this
    linarith
  have hdiag : ∑ i, c * (w i * w (σ i)) ≤ ∑ i, ∑ j, w i * A i j * w j := sum_le_sum fun i _ ↦
    (hterm i _ (hσ i)).trans
      (single_le_sum (f := fun j ↦ w i * A i j * w j) (fun j _ ↦ hA0 i j) (mem_univ _))
  have hsum : ∑ i, (c / 2 * (w i * w (σ i)) - Real.log (w i * w (σ i))) =
      (∑ i, c * (w i * w (σ i))) / 2 - 2 * ∑ i, Real.log (w i) := by
    rw [hlog, sum_sub_distrib, Finset.sum_div]
    congr 1
    exact sum_congr rfl fun i _ ↦ by ring
  constructor
  · intro i j hij
    have h1 : c * (w i * w j) ≤ ∑ i, ∑ j, w i * A i j * w j := (hterm i j hij).trans <|
      (single_le_sum (f := fun j ↦ w i * A i j * w j) (fun j _ ↦ hA0 i j) (mem_univ j)).trans
        (single_le_sum (f := fun i ↦ ∑ j, w i * A i j * w j)
          (fun i _ ↦ sum_nonneg fun j _ ↦ hA0 i j) (mem_univ i))
    have h2 := sum_le_sum fun i (_ : i ∈ univ) ↦ hℓ i
    rw [hsum, sum_const, nsmul_eq_mul, card_univ] at h2
    linarith
  · intro i
    classical
    have h2 := sum_le_sum fun k (_ : k ∈ univ.erase i) ↦ hℓ k
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i⟩), Nat.cast_one] at h2
    have h3 := add_sum_erase univ (fun i ↦ c / 2 * (w i * w (σ i)) - Real.log (w i * w (σ i)))
      (mem_univ i)
    rw [hsum] at h3
    have h4 := mul_pos (half_pos hc) (ht i)
    have h6 : 0 ≤ ∑ i, c * (w i * w (σ i)) := sum_nonneg fun i _ ↦ mul_nonneg hc.le (ht i).le
    linarith

/-- A comparison along the nonzero entries of a matrix iterates along the entries of its powers. -/
-- leanbrowse: supporting = iteration along paths
@[blueprint "lem:compare-along-powers"
  (title := /-- Comparison along powers of a matrix -/)
  (statement := /-- Let $B$ be a real square matrix, $w$ a vector with positive entries and $q\in\mathbb R$ such that $w_i\le qw_j$ whenever $B_{ij}\ne0$. Then $w_i\le q^kw_j$ whenever $(B^k)_{ij}\ne0$. -/)
  (proof := /-- Induction on $k$: if $(B^{k+1})_{ij}\ne0$ there is $l$ with $(B^k)_{il}\ne0$ and $B_{lj}\ne0$. -/)
  (latexEnv := "lemma")]
private theorem le_pow_mul_of_pow_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} {w : n → ℝ} (hw : ∀ i, 0 < w i) {q : ℝ}
    (h : ∀ i j, B i j ≠ 0 → w i ≤ q * w j) (k : ℕ) :
    ∀ i j, (B ^ k) i j ≠ 0 → w i ≤ q ^ k * w j := by
  induction k with
  | zero =>
    intro i j hij
    have : i = j := by by_contra h0; simp [Matrix.one_apply_ne h0] at hij
    simp [this]
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply] at hij
    obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero hij
    have hl2 := h l j (right_ne_zero_of_mul hl)
    have hr : 0 ≤ q := by
      by_contra! h0
      exact (hw l).not_ge (hl2.trans (mul_nonpos_of_nonpos_of_nonneg h0.le (hw j).le))
    calc w i ≤ q ^ k * w l := ih i l (left_ne_zero_of_mul hl)
      _ ≤ q ^ k * (q * w j) := by gcongr
      _ = _ := by ring

/-- **Bounded sublevel sets of the scaling functional.** Let the nonzero entries of a fully
indecomposable matrix `A` be at least `c > 0`. A positive vector `w` with
`⟨w, A w⟩ - 2 ∑ log w i ≤ Ψ` has entries in `[C⁻¹, C]`, where `C` depends only on the index type, on
`c` and on `Ψ`. -/
@[blueprint "prop:scaling-bound"
  (title := /-- Bounded sublevel sets of the scaling functional -/)
  (statement := /-- For all $n\in\mathbb N$, $c>0$ and $\Psi\in\mathbb R$ there is $C\ge1$ such that the following holds. Let $A$ be a fully indecomposable $n\times n$ matrix, \cref{def:fully-indecomposable}, whose nonzero entries are at least $c$, and let $w$ be a vector with positive entries and $\sum_{ij}w_iA_{ij}w_j-2\sum_i\log w_i\le\Psi$. Then $C^{-1}\le w_i\le C$ for all $i$. -/)
  (proof := /-- Take $\sigma$ from \cref{lem:fully-indecomposable-permutation}. By \cref{lem:scaling-products} the products $w_iw_{\sigma(i)}$ are at least some $\alpha>0$ and the products $w_iw_j$ with $A_{ij}\ne0$ are at most some $\beta$. If $A_{i\sigma(j)}\ne0$ then $\alpha w_i\le\beta w_j$, because $w_iw_{\sigma(j)}\le\beta$ and $w_jw_{\sigma(j)}\ge\alpha$. The matrix $(A_{i\sigma(j)})$ is fully indecomposable by \cref{lem:fully-indecomposable-permute}, so its power $n-1$ is positive by \cref{prop:fully-indecomposable-pow}. Hence $w_i\le(\beta/\alpha)^{n-1}w_j$ for all $i,j$, by \cref{lem:compare-along-powers}. For $j=\sigma(i)$ this bounds $w_i^2$, and the lower bound follows from $w_iw_{\sigma(i)}\ge\alpha$. -/)
  (latexEnv := "proposition")]
theorem exists_forall_isFullyIndecomposable_le (n : Type*) [Fintype n] {c : ℝ} (hc : 0 < c)
    (Ψ : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ A : Matrix n n ℝ, A.IsFullyIndecomposable →
      (∀ i j, A i j ≠ 0 → c ≤ A i j) → ∀ w : n → ℝ, (∀ i, 0 < w i) →
      ∑ i, ∑ j, w i * A i j * w j - 2 * ∑ i, Real.log (w i) ≤ Ψ → ∀ i, C⁻¹ ≤ w i ∧ w i ≤ C := by
  classical
  set ℓ := 1 + Real.log (c / 2) with hℓ
  set α := Real.exp (-(Ψ - (Fintype.card n - 1) * ℓ)) with hα
  set β := 2 / c * (Ψ - Fintype.card n * ℓ) with hβ
  set D := 1 + |(β / α) ^ (Fintype.card n - 1) * β| with hD
  have hα0 : 0 < α := Real.exp_pos _
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (abs_nonneg _)
  refine ⟨max D (D / α), le_max_of_le_left hD1, fun A hA hAc w hw h ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hA.exists_perm
  obtain ⟨h1, h2⟩ := mul_le_and_neg_log_le hc hAc hσ hw h
  have hup : ∀ i j, A i j ≠ 0 → w i * w j ≤ β := fun i j hij ↦ by
    have := h1 i j hij
    rw [hβ, div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have hlow : ∀ i, α ≤ w i * w (σ i) := fun i ↦
    (Real.le_log_iff_exp_le (mul_pos (hw i) (hw _))).1 (neg_le.1 (h2 i))
  have hstep : ∀ i j, A i (σ j) ≠ 0 → w i ≤ β / α * w j := fun i j hij ↦ by
    rw [div_mul_eq_mul_div, le_div_iff₀ hα0]
    refine le_of_mul_le_mul_right ?_ (hw (σ j))
    have hβ0 : 0 ≤ β := (mul_pos (hw i) (hw _)).le.trans (hup _ _ hij)
    nlinarith [mul_le_mul (hup _ _ hij) (hlow j) hα0.le hβ0]
  have hpow := fun k ↦ le_pow_mul_of_pow_ne_zero (B := A.submatrix id σ) hw hstep k
  have hA' := (hA.submatrix (Equiv.refl n) σ).pow_pos (k := Fintype.card n - 1)
    (fun i j ↦ by
      by_cases h0 : A i (σ j) = 0
      · exact h0.ge
      · exact hc.le.trans (hAc _ _ h0)) (by lia)
  have hle : ∀ i, w i ≤ D := fun i ↦ by
    have h3 := hpow _ i (σ i) (hA' i (σ i)).ne'
    have hs := hup i _ (hσ i)
    have hr : 0 ≤ (β / α) ^ (Fintype.card n - 1) := by
      by_contra! h0
      exact (hw i).not_ge (h3.trans (mul_nonpos_of_nonpos_of_nonneg h0.le (hw _).le))
    have h4 : w i ^ 2 ≤ |(β / α) ^ (Fintype.card n - 1) * β| := by
      refine le_trans ?_ (le_abs_self _)
      nlinarith [mul_le_mul_of_nonneg_left h3 (hw i).le, mul_le_mul_of_nonneg_left hs hr]
    nlinarith [sq_nonneg (w i - 1)]
  refine fun i ↦ ⟨?_, (hle i).trans (le_max_left _ _)⟩
  have h5 := hlow (σ.symm i)
  rw [σ.apply_symm_apply] at h5
  have h6 : α / D ≤ w i := by
    rw [div_le_iff₀ (one_pos.trans_le hD1)]
    nlinarith [mul_le_mul_of_nonneg_right (hle (σ.symm i)) (hw i).le]
  refine le_trans ?_ h6
  rw [← inv_div D α]
  exact inv_anti₀ (div_pos (one_pos.trans_le hD1) hα0) (le_max_right _ _)

end Matrix

end

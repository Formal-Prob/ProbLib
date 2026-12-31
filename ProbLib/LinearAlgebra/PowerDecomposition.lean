/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Data.Matrix.Mul

import Architect

/-!
# Decomposition of matrix powers at the last visit

An entry of `A ^ k` is a sum over walks of length `k`. A walk that starts at `i` is split at a visit
to `i`, so that the other part avoids `i`. This gives exact formulas for the row `i` of `A ^ k` in
terms of

* the diagonal entries `(A ^ p) i i` with `p < k`,
* the row `i` of `A`,
* the powers of the matrix `Matrix.eraseIndex A i`, in which the row and the column `i` are
  replaced by zeros and which therefore contains no entry with an index `i`.

If `A` is a random matrix with independent entries, then the last two are independent. The
formulas replace the bookkeeping with walks. They hold over every semiring.

## Main definitions

* `Matrix.eraseIndex`: the matrix with the row and the column `i` replaced by zeros.

## Main statements

* `Matrix.pow_succ_apply_of_ne`: entries of the row `i` off the diagonal.
* `Matrix.pow_add_two_apply_self`: the diagonal entry.

## Tags

matrix power, closed walk, last visit
-/

@[expose] public section

open Finset

namespace Matrix

variable {n R : Type*} [DecidableEq n]

/-- The matrix `A` with the row `i` and the column `i` replaced by zeros. It has the same index type
as `A`. For Green functions use `Matrix.submatrixCompl`, where the index is removed from the type.
-/
@[blueprint "def:erase-index"
  (title := /-- Matrix with an erased index -/)
  (statement := /-- For a square matrix $A$ and an index $i$ let $A^{[i]}$ be the matrix with $A^{[i]}_{ab}=A_{ab}$ if $a\ne i$ and $b\ne i$, and $A^{[i]}_{ab}=0$ otherwise. -/)]
def eraseIndex [Zero R] (A : Matrix n n R) (i : n) : Matrix n n R :=
  Matrix.of fun a b ↦ if a = i ∨ b = i then 0 else A a b

/-- The entries of the matrix with an erased index. -/
@[blueprint "lem:erase-index-apply"
  (title := /-- Entries after erasing an index -/)
  (statement := /-- $A^{[i]}_{ab}$ is $0$ if $a=i$ or $b=i$, and $A_{ab}$ otherwise, for the matrix of \cref{def:erase-index}. -/)
  (proof := /-- By definition. -/)
  (latexEnv := "lemma")]
theorem eraseIndex_apply [Zero R] (A : Matrix n n R) (i a b : n) :
    A.eraseIndex i a b = if a = i ∨ b = i then 0 else A a b := rfl

variable [Fintype n] [Semiring R]

/-- **Decomposition at the last visit.** A walk from `i` to `b ≠ i` consists of a closed walk at
`i`, a step, and a walk that avoids `i`. -/
@[blueprint "prop:last-visit"
  (title := /-- Decomposition at the last visit -/)
  (statement := /-- For a square matrix $A$ over a semiring, $b\ne i$ and $k\ge0$, $(A^{k+1})_{ib}=\sum_{p+q=k}(A^p)_{ii}\sum_cA_{ic}\bigl((A^{[i]})^q\bigr)_{cb}$, with the matrix of \cref{def:erase-index}. -/)
  (proof := /-- Induction on $k$. In $(A^{k+2})_{ib}=\sum_d(A^{k+1})_{id}A_{db}$ the term $d=i$ gives $p=k+1$. For $d\ne i$ insert the formula for $k$ and use $A_{db}=A^{[i]}_{db}$. -/)
  (latexEnv := "proposition")]
theorem pow_succ_apply_of_ne (A : Matrix n n R) {i b : n} (hb : b ≠ i) (k : ℕ) :
    (A ^ (k + 1)) i b = ∑ p ∈ antidiagonal k,
      (A ^ p.1) i i * ∑ c, A i c * (A.eraseIndex i ^ p.2) c b := by
  induction k generalizing b with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, ← add_sum_erase _ _ (mem_univ i), Nat.sum_antidiagonal_succ',
      pow_zero]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    congr 1
    calc ∑ d ∈ univ.erase i, (A ^ (k + 1)) i d * A d b
        = ∑ d, ∑ p ∈ antidiagonal k, (A ^ p.1) i i *
            ((∑ c, A i c * (A.eraseIndex i ^ p.2) c d) * A.eraseIndex i d b) := by
          rw [← add_sum_erase univ _ (mem_univ i)]
          simp only [eraseIndex_apply, true_or, ite_true, mul_zero, sum_const_zero, zero_add]
          refine sum_congr rfl fun d hd ↦ ?_
          rw [ih (ne_of_mem_erase hd), sum_mul]
          simp [ne_of_mem_erase hd, hb, mul_assoc]
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun p _ ↦ ?_
          simp_rw [pow_succ, Matrix.mul_apply, ← mul_sum, sum_mul, mul_sum, ← mul_assoc]
          rw [sum_comm]

/-- **Decomposition of closed walks at the last visit before the end.** A closed walk at `i` either
ends with a loop at `i`, or consists of a closed walk at `i` and an excursion that avoids `i`. -/
@[blueprint "prop:closed-walk-decomposition"
  (title := /-- Decomposition of closed walks -/)
  (statement := /-- For a square matrix $A$ over a semiring and $k\ge0$, $(A^{k+2})_{ii}=(A^{k+1})_{ii}A_{ii}+\sum_{p+q=k}(A^p)_{ii}\sum_{c,d}A_{ic}\bigl(((A^{[i]})^q)^{[i]}\bigr)_{cd}A_{di}$, with the notation of \cref{def:erase-index}. The outer operation $[i]$ matters for $q=0$ only. -/)
  (proof := /-- Write $(A^{k+2})_{ii}=\sum_d(A^{k+1})_{id}A_{di}$ and use \cref{prop:last-visit} for $d\ne i$. If $c=i\ne d$, then $((A^{[i]})^q)_{cd}=0$. -/)
  (latexEnv := "proposition")]
theorem pow_add_two_apply_self (A : Matrix n n R) (i : n) (k : ℕ) :
    (A ^ (k + 2)) i i = (A ^ (k + 1)) i i * A i i + ∑ p ∈ antidiagonal k,
      (A ^ p.1) i i * ∑ c, ∑ d, A i c * (A.eraseIndex i ^ p.2).eraseIndex i c d * A d i := by
  have hrow (q : ℕ) (d : n) (hd : d ≠ i) : (A.eraseIndex i ^ q) i d = 0 := by
    cases q with
    | zero => simp [hd.symm]
    | succ q => simp [pow_succ', Matrix.mul_apply, eraseIndex_apply]
  rw [pow_succ, Matrix.mul_apply, ← add_sum_erase _ _ (mem_univ i)]
  congr 1
  calc ∑ d ∈ univ.erase i, (A ^ (k + 1)) i d * A d i
      = ∑ d ∈ univ.erase i, ∑ p ∈ antidiagonal k, (A ^ p.1) i i *
          ∑ c, A i c * (A.eraseIndex i ^ p.2).eraseIndex i c d * A d i := by
        refine sum_congr rfl fun d hd ↦ ?_
        have hd' := ne_of_mem_erase hd
        rw [pow_succ_apply_of_ne A hd', sum_mul]
        refine sum_congr rfl fun p _ ↦ ?_
        rw [mul_assoc, sum_mul]
        congr 1
        refine sum_congr rfl fun c _ ↦ ?_
        rcases eq_or_ne c i with rfl | hc
        · simp [hrow _ d hd', eraseIndex_apply]
        · simp [eraseIndex_apply, hc, hd']
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun p _ ↦ ?_
        rw [← mul_sum, sum_comm (s := univ) (t := univ)]
        congr 1
        rw [← add_sum_erase univ _ (mem_univ i)]
        simp [eraseIndex_apply]

end Matrix

end

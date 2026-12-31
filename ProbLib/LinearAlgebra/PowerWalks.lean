/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Trace

import Architect

/-!
# Matrix powers as sums over walks

The entry `(i, j)` of `A ^ k` is the sum over all walks of length `k` from `i` to `j` of the
products of the entries of `A` along the walk. A walk of length `k` is a function `Fin (k + 1) → n`.
The trace of `A ^ k` is the sum over the closed walks. For the decomposition of walks at the visits
to an index see `Matrix.pow_succ_apply_of_ne` and `Matrix.pow_add_two_apply_self`.

## Main statements

* `Matrix.pow_apply_eq_sum_walks`: the entries of a power.
* `Matrix.trace_pow_eq_sum_walks`: the trace of a power.

## Tags

matrix power, walk, closed walk
-/

public section

open Finset

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]

/-- **Powers of a matrix as sums over walks.** For `k = 0` the only walk from `i` to `j` is the
constant one, and it exists if and only if `i = j`. -/
@[blueprint "prop:power-walks"
  (title := /-- Powers as sums over walks -/)
  (statement := /-- For an $n\times n$ matrix $A$ over a commutative semiring and $k\ge0$, $(A^k)_{ij}=\sum_w\prod_{t=1}^kA_{w_{t-1}w_t}$, where $w=(w_0,\dots,w_k)$ runs through the walks with $w_0=i$ and $w_k=j$. -/)
  (proof := /-- Induction on $k$ with $(A^{k+1})_{ij}=\sum_cA_{ic}(A^k)_{cj}$. -/)
  (latexEnv := "proposition")]
theorem pow_apply_eq_sum_walks (A : Matrix n n R) (k : ℕ) (i j : n) :
    (A ^ k) i j = ∑ w : Fin (k + 1) → n with w 0 = i ∧ w (Fin.last k) = j,
      ∏ t : Fin k, A (w t.castSucc) (w t.succ) := by
  induction k generalizing i with
  | zero =>
    rw [sum_filter, ← (Equiv.funUnique (Fin 1) n).symm.sum_comp]
    simp [Matrix.one_apply, ite_and, Fin.last]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, sum_filter, ← (Fin.consEquiv fun _ ↦ n).sum_comp,
      Fintype.sum_prod_type]
    simp_rw [ih, sum_filter, mul_sum, ite_and]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ,
      sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
    rw [sum_comm]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [sum_eq_single (w 0) (fun x _ hx ↦ by simp [hx.symm]) (by simp)]
    simp [Fin.prod_univ_succ]

/-- The trace of a power as a sum over closed walks. -/
@[blueprint "cor:trace-power-walks"
  (title := /-- Traces of powers as sums over closed walks -/)
  (statement := /-- For an $n\times n$ matrix $A$ over a commutative semiring and $k\ge0$, $\operatorname{tr}A^k=\sum_w\prod_{t=1}^kA_{w_{t-1}w_t}$, where $w=(w_0,\dots,w_k)$ runs through the walks with $w_0=w_k$. -/)
  (proof := /-- Sum \cref{prop:power-walks} for $j=i$ over $i$. -/)
  (latexEnv := "corollary")]
theorem trace_pow_eq_sum_walks (A : Matrix n n R) (k : ℕ) :
    (A ^ k).trace = ∑ w : Fin (k + 1) → n with w 0 = w (Fin.last k),
      ∏ t : Fin k, A (w t.castSucc) (w t.succ) := by
  simp_rw [Matrix.trace, Matrix.diag_apply, pow_apply_eq_sum_walks, sum_filter, ite_and]
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [sum_ite_eq univ (w 0), ite_eq_left (mem_univ _)]
  simp only [eq_comm]

end Matrix

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import ProbLib.LinearAlgebra.FullyIndecomposable

import Architect
import Mathlib.Tactic.TFAE

/-!
# Scaling nonnegative matrices to doubly stochastic matrices

## Main statements

* `Matrix.IsIrreducible.tfae_isUniquelyScalable` is Theorem A.4. For a symmetric irreducible
  matrix, unique scalability, stability of scalability and full indecomposability are equivalent.
* `Matrix.isUniquelyScalable_iff_isFullyIndecomposable` is Sinkhorn's theorem.
* `Matrix.IsFullyIndecomposable.existsUnique_symmetric_scaling` gives the symmetric scaling.

## Main definitions

* `Matrix.IsScalable` and `Matrix.IsUniquelyScalable` describe positive diagonal scalings.

For existence we minimize the scaling functional in the logarithms of the two factors. Adding a
constant to the first vector and subtracting it from the second preserves the functional. After
fixing one coordinate, a permutation avoiding the zeros gives bounds on both vectors.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorems A.4 and A.5

## Tags

doubly stochastic matrix, Sinkhorn scaling, full indecomposability
-/

@[expose] public section

open Finset Real

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Positive diagonal factors scale `A` to a doubly stochastic matrix. The empty matrix is scalable. -/
@[blueprint "def:matrix-scalable"
  (title := /-- Scalability -/)
  (statement := /-- A real square matrix $A$ is scalable if some positive vectors $d,e$ make $(d_i A_{ij} e_j)_{ij}$ doubly stochastic. This includes the empty matrix. -/)]
def IsScalable (A : Matrix n n ℝ) : Prop :=
  ∃ d e : n → ℝ, (∀ i, 0 < d i) ∧ (∀ i, 0 < e i) ∧
    diagonal d * A * diagonal e ∈ doublyStochastic ℝ n

/-- The scaling vectors exist and are unique up to reciprocal positive factors.
The empty matrix is uniquely scalable, with any positive factor. -/
@[blueprint "def:matrix-uniquely-scalable"
  (title := /-- Uniqueness of the scaling vectors -/)
  (statement := /-- A matrix is uniquely scalable if it is scalable in the sense of \cref{def:matrix-scalable} and any two pairs of scaling vectors satisfy $d'=cd$, $e'=c^{-1}e$ for some $c>0$. -/)]
def IsUniquelyScalable (A : Matrix n n ℝ) : Prop :=
  A.IsScalable ∧ ∀ d e d' e' : n → ℝ, (∀ i, 0 < d i) → (∀ i, 0 < e i) → (∀ i, 0 < d' i) →
    (∀ i, 0 < e' i) → diagonal d * A * diagonal e ∈ doublyStochastic ℝ n →
    diagonal d' * A * diagonal e' ∈ doublyStochastic ℝ n →
    ∃ c : ℝ, 0 < c ∧ d' = c • d ∧ e' = c⁻¹ • e

variable {A : Matrix n n ℝ}

/-! ### Sublevel sets in logarithmic coordinates -/

section Energy

omit [DecidableEq n]

/-- An inequality along the support of a fully indecomposable matrix bounds all differences. -/
@[blueprint "lem:scaling-differences"
  (title := /-- Comparing coordinates along the support -/)
  (statement := /-- Let $A\ge0$ be fully indecomposable as in \cref{def:fully-indecomposable}, and let $\sigma$ be any permutation. If $x_i\le x_j+D$ whenever $A_{i\sigma(j)}\ne0$, then $x_i\le x_j+nD$ for every $i,j$. -/)
  (proof := /-- Permute the columns by \cref{lem:fully-indecomposable-permute}. Iterate the comparison along nonzero entries of powers. The $n$th power is positive by \cref{prop:fully-indecomposable-pow}. -/)
  (latexEnv := "lemma")]
private theorem le_add_of_support (h0 : ∀ i j, 0 ≤ A i j) (hA : A.IsFullyIndecomposable)
    (σ : Equiv.Perm n) {x : n → ℝ} {D : ℝ}
    (h : ∀ i j, A i (σ j) ≠ 0 → x i ≤ x j + D) (i j : n) :
    x i ≤ x j + Fintype.card n * D := by
  classical
  let B := A.submatrix (Equiv.refl n) σ
  have hpow : ∀ k : ℕ, ∀ l, (B ^ k) i l ≠ 0 → x i ≤ x l + k * D := by
    intro k
    induction k with
    | zero =>
      intro l hl
      have : i = l := by by_contra hn; simp [Matrix.one_apply_ne hn] at hl
      simp [this]
    | succ k ih =>
      intro l hl
      rw [pow_succ, Matrix.mul_apply] at hl
      obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero hl
      push_cast
      linarith [ih m (left_ne_zero_of_mul hm), h m l (right_ne_zero_of_mul hm)]
  exact hpow _ j ((hA.submatrix (Equiv.refl n) σ).pow_pos
    (fun i j ↦ h0 i (σ j)) (Nat.le_succ _) i j).ne'

/-- The scaling functional on logarithms of row and column factors, zero in dimension zero. -/
@[blueprint "def:matrix-log-scaling-energy"
  (title := /-- Scaling functional in logarithmic coordinates -/)
  (statement := /-- For a real square matrix $A$ put $F_A(x,y)=\sum_{ij} A_{ij}\exp(x_i+y_j)-\sum_i x_i-\sum_j y_j$. -/)]
private noncomputable def logScalingEnergy (A : Matrix n n ℝ) (x y : n → ℝ) : ℝ :=
  (∑ i, ∑ j, A i j * exp (x i + y j)) - ∑ i, x i - ∑ j, y j

/-- A sublevel bounds the sums on the support above and those on a permutation below. -/
@[blueprint "lem:scaling-log-entries"
  (title := /-- Bounds along a permutation -/)
  (statement := /-- Suppose $A\ge0$ and $A_{i\sigma(i)}>0$ for a permutation $\sigma$. Given $P$, there are $L,U$ such that $F_A(x,y)\le P$ in \cref{def:matrix-log-scaling-energy} implies $x_i+y_j\le U$ on the support and $x_i+y_{\sigma(i)}\ge L$ for all $i$. -/)
  (proof := /-- Write $S$ for the exponential sum. Summing $2t\le e^t$ at $t=\log A_{i\sigma(i)}+x_i+y_{\sigma(i)}$ bounds $S$ above by $2P-2\sum_i\log A_{i\sigma(i)}$. This bounds each nonzero term and hence $x_i+y_j$. The nonnegative deficits $U-x_i-y_{\sigma(i)}$ sum to at most $nU+P$. -/)
  (latexEnv := "lemma")]
private theorem exists_log_entry_bounds (h0 : ∀ i j, 0 ≤ A i j) {σ : Equiv.Perm n}
    (hσ : ∀ i, A i (σ i) ≠ 0) (P : ℝ) :
    ∃ L U : ℝ, ∀ x y, logScalingEnergy A x y ≤ P →
      (∀ i j, A i j ≠ 0 → x i + y j ≤ U) ∧ ∀ i, L ≤ x i + y (σ i) := by
  obtain ⟨b, hb⟩ := Finite.bddBelow_range (fun p : n × n ↦ log (A p.1 p.2))
  let U := 2 * P - 2 * ∑ i, log (A i (σ i)) - b
  refine ⟨U - (Fintype.card n * U + P), U, fun x y hP ↦ ?_⟩
  let T := fun i j ↦ A i j * exp (x i + y j)
  have ht (i j) : 0 ≤ T i j := mul_nonneg (h0 i j) (exp_pos _).le
  have hlog (i j) (hij : A i j ≠ 0) : 2 * (log (A i j) + (x i + y j)) ≤ T i j := by
    have he := two_mul_le_exp (x := log (A i j) + (x i + y j))
    rwa [exp_add, exp_log ((h0 i j).lt_of_ne' hij)] at he
  have hsum := sum_le_sum fun i (_ : i ∈ univ) ↦
    (hlog i _ (hσ i)).trans (single_le_sum (f := T i) (fun j _ ↦ ht i j) (mem_univ _))
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, Equiv.sum_comp σ y] at hsum
  change (∑ i, ∑ j, T i j) - ∑ i, x i - ∑ j, y j ≤ P at hP
  have hnonneg : 0 ≤ ∑ i, ∑ j, T i j := sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ht i j
  have htotal : (∑ i, ∑ j, T i j) ≤ 2 * P - 2 * ∑ i, log (A i (σ i)) := by
    linarith only [hsum, hP]
  have hup (i j) (hij : A i j ≠ 0) : x i + y j ≤ U := by
    have hterm := (single_le_sum (f := T i) (fun k _ ↦ ht i k) (mem_univ j)).trans
      (single_le_sum (f := fun k ↦ ∑ l, T k l)
        (fun k _ ↦ sum_nonneg fun l _ ↦ ht k l) (mem_univ i))
    have hb' : b ≤ log (A i j) := hb ⟨(i, j), rfl⟩
    dsimp [U]
    linarith only [hlog i j hij, hb', hterm, htotal, hnonneg]
  refine ⟨hup, fun i ↦ ?_⟩
  have hdeficit := single_le_sum (f := fun k ↦ U - (x k + y (σ k)))
    (fun k _ ↦ sub_nonneg.2 (hup k _ (hσ k))) (mem_univ i)
  rw [sum_sub_distrib, sum_add_distrib, Equiv.sum_comp σ y, sum_const, card_univ,
    nsmul_eq_mul] at hdeficit
  linarith only [hdeficit, hnonneg, hP]

/-- The logarithmic functional attains a global minimum, including in dimension zero. -/
@[blueprint "lem:scaling-log-minimum"
  (title := /-- Attainment of the scaling minimum -/)
  (statement := /-- For $A\ge0$ fully indecomposable as in \cref{def:fully-indecomposable}, the functional of \cref{def:matrix-log-scaling-energy} has a global minimum. -/)
  (proof := /-- In positive dimension fix an index $a$. Take $\sigma$ from \cref{lem:fully-indecomposable-permutation} and $L,U$ from \cref{lem:scaling-log-entries} at level $F_A(0,0)$. On the support of the permuted matrix $x_i-x_j\le U-L$, so \cref{lem:scaling-differences} bounds every difference. Thus $(x-x_a,y+x_a)$ lies in a fixed compact box and has unchanged energy. Minimize there by continuity. In dimension zero there is only one pair. -/)
  (latexEnv := "lemma")]
private theorem exists_min_logScalingEnergy (h0 : ∀ i j, 0 ≤ A i j)
    (hA : A.IsFullyIndecomposable) :
    ∃ x y, ∀ u v, logScalingEnergy A x y ≤ logScalingEnergy A u v := by
  cases isEmpty_or_nonempty n with
  | inl hempty =>
    exact ⟨0, 0, fun u v ↦ by simp [logScalingEnergy]⟩
  | inr hn =>
    obtain ⟨a⟩ := hn
    obtain ⟨σ, hσ⟩ := hA.exists_perm
    obtain ⟨L, U, hb⟩ := exists_log_entry_bounds h0 hσ (logScalingEnergy A 0 0)
    let C := Fintype.card n * (U - L)
    let K : Set ((n → ℝ) × (n → ℝ)) :=
      Set.Icc (fun _ ↦ -C, fun _ ↦ L - C) (fun _ ↦ C, fun _ ↦ U + C)
    have hbox (x y) (h : logScalingEnergy A x y ≤ logScalingEnergy A 0 0) :
        (fun i ↦ x i - x a, fun j ↦ y j + x a) ∈ K := by
      obtain ⟨hu, hl⟩ := hb x y h
      have hdiff : ∀ i j, x i ≤ x j + C :=
        le_add_of_support h0 hA σ fun i j hij ↦ by linarith [hu i _ hij, hl j]
      refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun i ↦ ?_, fun j ↦ ?_⟩
      · linarith [hdiff a i]
      · obtain ⟨i, rfl⟩ := σ.surjective j
        linarith [hl i, hdiff i a]
      · linarith [hdiff i a]
      · obtain ⟨i, rfl⟩ := σ.surjective j
        linarith [hu i _ (hσ i), hdiff a i]
    have hzero : (fun _ ↦ 0, fun _ ↦ 0) ∈ K := by simpa using hbox 0 0 le_rfl
    have hc : Continuous fun p : (n → ℝ) × (n → ℝ) ↦ logScalingEnergy A p.1 p.2 := by
      unfold logScalingEnergy
      fun_prop
    obtain ⟨⟨x, y⟩, -, hmin⟩ := (show IsCompact K from isCompact_Icc).exists_isMinOn
      ⟨_, hzero⟩ hc.continuousOn
    refine ⟨x, y, fun u v ↦ ?_⟩
    rcases le_total (logScalingEnergy A 0 0) (logScalingEnergy A u v) with h | h
    · exact (isMinOn_iff.1 hmin _ hzero).trans h
    refine (isMinOn_iff.1 hmin _ (hbox u v h)).trans_eq ?_
    simp only [logScalingEnergy, sub_add_add_cancel, sum_sub_distrib, sum_add_distrib]
    ring

/-! ### The equations at the minimum -/

/-- At a minimum in the row variables every row has mass one. -/
@[blueprint "lem:scaling-log-rows"
  (title := /-- Row normalization at a minimum -/)
  (statement := /-- Suppose $A\ge0$ has no zero row and $x$ minimizes $F_A(\cdot,y)$ of \cref{def:matrix-log-scaling-energy}. Then every row of $(A_{ij}\exp(x_i+y_j))_{ij}$ sums to one. -/)
  (proof := /-- If the row sums are $r_i>0$, replacing $x_i$ by $x_i-\log r_i$ changes the energy by $\sum_i(1+\log r_i-r_i)$. Each term is nonpositive, with equality only at $r_i=1$. -/)
  (latexEnv := "lemma")]
private theorem sum_row_eq_one_of_min (h0 : ∀ i j, 0 ≤ A i j) (hr : ∀ i, ∃ j, A i j ≠ 0)
    {x y : n → ℝ} (hmin : ∀ u, logScalingEnergy A x y ≤ logScalingEnergy A u y) (i : n) :
    ∑ j, A i j * exp (x i + y j) = 1 := by
  let r := fun k ↦ ∑ j, A k j * exp (x k + y j)
  have hp (k) : 0 < r k := by
    obtain ⟨j, hj⟩ := hr k
    exact sum_pos' (fun l _ ↦ mul_nonneg (h0 k l) (exp_pos _).le)
      ⟨j, mem_univ j, mul_pos ((h0 k j).lt_of_ne' hj) (exp_pos _)⟩
  have hnorm (k) : ∑ j, A k j * exp (x k - log (r k) + y j) = 1 := by
    simp_rw [sub_add_eq_add_sub, exp_sub, exp_log (hp k), ← mul_div_assoc, ← sum_div]
    exact div_self (hp k).ne'
  have h := hmin (fun k ↦ x k - log (r k))
  simp only [logScalingEnergy, hnorm, sum_sub_distrib] at h
  by_contra hne
  have hlt : ∑ k, log (r k) < ∑ k, (r k - 1) :=
    sum_lt_sum (fun k _ ↦ log_le_sub_one_of_pos (hp k))
      ⟨i, mem_univ i, log_lt_sub_one_of_pos (hp i) hne⟩
  rw [sum_sub_distrib] at hlt
  unfold r at *
  linarith

end Energy

/-- A minimum gives both sets of scaling equations by transposing for the column equations. -/
@[blueprint "lem:scaling-existence"
  (title := /-- Existence of positive diagonal factors -/)
  (statement := /-- Every nonnegative fully indecomposable matrix as in \cref{def:fully-indecomposable} is scalable in the sense of \cref{def:matrix-scalable}. -/)
  (proof := /-- Exponentiate the two vectors in \cref{lem:scaling-log-minimum}. By \cref{lem:scaling-log-rows} the rows have unit mass. Apply the same argument to the transpose for the columns. Both matrices have nonzero rows by \cref{lem:fully-indecomposable-permutation}. -/)
  (latexEnv := "lemma")]
private theorem exists_scaling (h0 : ∀ i j, 0 ≤ A i j) (hA : A.IsFullyIndecomposable) :
    A.IsScalable := by
  obtain ⟨x, y, hmin⟩ := exists_min_logScalingEnergy h0 hA
  obtain ⟨σ, hσ⟩ := hA.exists_perm
  have hc (j) : ∃ i, Aᵀ j i ≠ 0 := by
    obtain ⟨i, rfl⟩ := σ.surjective j
    exact ⟨i, hσ i⟩
  have ht (v) : logScalingEnergy Aᵀ v x = logScalingEnergy A x v := by
    unfold logScalingEnergy
    rw [sum_comm, sub_right_comm]
    simp only [transpose_apply, add_comm]
  have hmin' (v) : logScalingEnergy Aᵀ y x ≤ logScalingEnergy Aᵀ v x := by
    rw [ht, ht]
    exact hmin x v
  refine ⟨fun i ↦ exp (x i), fun j ↦ exp (y j), fun _ ↦ exp_pos _, fun _ ↦ exp_pos _, ?_⟩
  rw [mem_doublyStochastic_iff_sum]
  simp only [mul_diagonal, diagonal_mul]
  refine ⟨fun i j ↦ mul_nonneg (mul_nonneg (exp_pos _).le (h0 i j)) (exp_pos _).le, ?_, ?_⟩
  · intro i
    simpa only [exp_add, mul_left_comm, mul_comm, mul_assoc] using
      sum_row_eq_one_of_min h0 (fun k ↦ ⟨_, hσ k⟩) (fun u ↦ hmin u y) i
  · intro j
    simpa only [transpose_apply, exp_add, mul_left_comm, mul_comm, mul_assoc] using
      sum_row_eq_one_of_min (fun i j ↦ h0 j i) hc hmin' j

/-! ### Uniqueness of the factors -/

/-- Two doubly stochastic scalings give matching ratios on every nonzero entry. -/
@[blueprint "lem:scaling-ratios"
  (title := /-- Agreement of row and column ratios -/)
  (statement := /-- Let $A\ge0$ and let $(d,e),(d',e')$ give doubly stochastic scalings with $d_i>0$ and $e'_j>0$ for all $i,j$. Then $d'_i/d_i=e_j/e'_j$ whenever $A_{ij}\ne0$. -/)
  (proof := /-- Write $r_i=d'_i/d_i$, $s_j=e_j/e'_j$. For either scaled matrix $M$, the sum of $M_{ij}(r_i-s_j)$ is $\sum_i r_i-\sum_j s_j$. Subtraction gives $\sum_{ij}d_i A_{ij}e'_j(r_i-s_j)^2=0$. Every term is nonnegative. -/)
  (latexEnv := "lemma")]
private theorem scaling_ratios_eq (h0 : ∀ i j, 0 ≤ A i j) {d e d' e' : n → ℝ}
    (hd : ∀ i, 0 < d i) (he' : ∀ j, 0 < e' j)
    (h : diagonal d * A * diagonal e ∈ doublyStochastic ℝ n)
    (h' : diagonal d' * A * diagonal e' ∈ doublyStochastic ℝ n) :
    ∀ i j, A i j ≠ 0 → d' i / d i = e j / e' j := by
  let r := fun i ↦ d' i / d i
  let s := fun j ↦ e j / e' j
  have hmass {M : Matrix n n ℝ} (hM : M ∈ doublyStochastic ℝ n) :
      ∑ i, ∑ j, M i j * (r i - s j) = ∑ i, r i - ∑ j, s j := by
    simp_rw [mul_sub, sum_sub_distrib]
    congr 1
    · simp_rw [← sum_mul, sum_row_of_mem_doublyStochastic hM, one_mul]
    · rw [sum_comm]
      simp_rw [← sum_mul, sum_col_of_mem_doublyStochastic hM, one_mul]
  let T := fun i j ↦ d i * A i j * e' j * (r i - s j) ^ 2
  have ht (i j) : 0 ≤ T i j :=
    mul_nonneg (mul_nonneg (mul_nonneg (hd i).le (h0 i j)) (he' j).le) (sq_nonneg _)
  have hsum : ∑ i, ∑ j, T i j = 0 := by
    refine Eq.trans ?_ (sub_eq_zero.mpr ((hmass h').trans (hmass h).symm))
    simp only [← sum_sub_distrib, mul_diagonal, diagonal_mul]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    dsimp [T, r, s]
    field_simp [(hd i).ne', (he' j).ne']
  intro i j hij
  have hrow := (sum_eq_zero_iff_of_nonneg fun k _ ↦
    sum_nonneg fun l _ ↦ ht k l).1 hsum i (mem_univ i)
  have hterm := (sum_eq_zero_iff_of_nonneg fun l _ ↦ ht i l).1 hrow j (mem_univ j)
  have hp := mul_pos (mul_pos (hd i) ((h0 i j).lt_of_ne' hij)) (he' j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hp.ne'))

/-- A nonnegative fully indecomposable matrix is uniquely scalable. The empty matrix is included. -/
@[blueprint "lem:sinkhorn-fully-indecomposable"
  (title := /-- Scaling of a fully indecomposable matrix -/)
  (statement := /-- A nonnegative fully indecomposable matrix in the sense of \cref{def:fully-indecomposable} is uniquely scalable as in \cref{def:matrix-uniquely-scalable}. -/)
  (proof := /-- Existence follows from \cref{lem:scaling-existence}. Take a permutation avoiding zeros by \cref{lem:fully-indecomposable-permutation}. By \cref{lem:scaling-ratios} the row ratios agree along the support after permuting columns, so \cref{lem:scaling-differences} with $D=0$ makes them constant. The column ratios agree with this constant along the permutation. In dimension zero take the factor one. -/)
  (latexEnv := "lemma")]
private theorem IsFullyIndecomposable.isUniquelyScalable {A : Matrix n n ℝ} (h0 : ∀ i j, 0 ≤ A i j)
    (hA : A.IsFullyIndecomposable) : A.IsUniquelyScalable := by
  refine ⟨exists_scaling h0 hA, ?_⟩
  intro d e d' e' hd he hd' he' h h'
  cases isEmpty_or_nonempty n with
  | inl hempty => exact ⟨1, one_pos, Subsingleton.elim .., Subsingleton.elim ..⟩
  | inr hn =>
    obtain ⟨a⟩ := hn
    obtain ⟨σ, hσ⟩ := hA.exists_perm
    have hr := scaling_ratios_eq h0 hd he' h h'
    let r := fun i ↦ d' i / d i
    have hle (i j) : r i ≤ r j := by
      have hstep (k l) (hkl : A k (σ l) ≠ 0) : r k ≤ r l + 0 := by
        rw [add_zero]
        exact ((hr k _ hkl).trans (hr l _ (hσ l)).symm).le
      simpa using le_add_of_support h0 hA σ hstep i j
    have heq (i) : r i = r a := (hle i a).antisymm (hle a i)
    refine ⟨r a, div_pos (hd' a) (hd a), ?_, ?_⟩
    · exact funext fun i ↦ (div_eq_iff (hd i).ne').mp (heq i)
    · funext j
      obtain ⟨i, rfl⟩ := σ.surjective j
      change e' (σ i) = (r a)⁻¹ * e (σ i)
      rw [← heq i, show r i = _ from hr i _ (hσ i), inv_div]
      exact (div_mul_cancel₀ _ (he (σ i)).ne').symm

/-- A symmetric fully indecomposable nonnegative matrix has exactly one symmetric scaling.
For the empty matrix this is the unique empty vector. -/
@[blueprint "thm:unique-symmetric-scaling"
  (title := /-- Unique symmetric diagonal scaling -/)
  (statement := /-- If $A\ge0$ is symmetric and fully indecomposable as in \cref{def:fully-indecomposable}, there is a unique positive $w$ making $(w_i A_{ij} w_j)_{ij}$ doubly stochastic. -/)
  (proof := /-- By \cref{lem:sinkhorn-fully-indecomposable,def:matrix-uniquely-scalable}, a scaling $(d,e)$ and its transpose satisfy $e=cd$ with $c>0$. Take $w=\sqrt c\,d$. For two symmetric scalings in positive dimension, the proportionality factor equals its inverse and is positive, hence equals one. In dimension zero uniqueness is automatic. -/)
  (latexEnv := "theorem")]
theorem IsFullyIndecomposable.existsUnique_symmetric_scaling {A : Matrix n n ℝ}
    (h0 : ∀ i j, 0 ≤ A i j) (hs : A.IsSymm) (hA : A.IsFullyIndecomposable) :
    ∃! d : n → ℝ, (∀ i, 0 < d i) ∧ diagonal d * A * diagonal d ∈ doublyStochastic ℝ n := by
  obtain ⟨⟨d, e, hd, he, h⟩, hu⟩ := hA.isUniquelyScalable h0
  have ht : diagonal e * A * diagonal d ∈ doublyStochastic ℝ n := by
    simpa only [transpose_mul, diagonal_transpose, hs.eq, Matrix.mul_assoc] using
      transpose_mem_doublyStochastic_iff.mpr h
  obtain ⟨c, hc, heq, -⟩ := hu d e e d hd he he hd h ht
  let w := √c • d
  have hw (i) : 0 < w i := mul_pos (sqrt_pos.2 hc) (hd i)
  have hm : diagonal w * A * diagonal w ∈ doublyStochastic ℝ n := by
    suffices diagonal w * A * diagonal w = diagonal d * A * diagonal e by rwa [this]
    ext i j
    simp only [w, heq, mul_diagonal, diagonal_mul, Pi.smul_apply, smul_eq_mul]
    linear_combination d i * A i j * d j * sq_sqrt hc.le
  refine ⟨w, ⟨hw, hm⟩, ?_⟩
  rintro v ⟨hv, hv'⟩
  obtain ⟨b, hb, h₁, h₂⟩ := hu w w v v hw hw hv hv hm hv'
  funext i
  have heq' : b⁻¹ = b := mul_right_cancel₀ (hw i).ne' (congrFun (h₂.symm.trans h₁) i)
  have hb1 : b = 1 := by rcases inv_eq_self₀.mp heq' with h | h | h <;> linarith
  rw [h₁, hb1, one_smul]

/-! ### Zero rectangles and nonuniqueness -/

/-- In a scalable matrix a large zero rectangle forces the opposite rectangle to vanish. -/
@[blueprint "lem:scaling-zero-rectangle"
  (title := /-- Opposite zero rectangles -/)
  (statement := /-- Let $A$ be scalable as in \cref{def:matrix-scalable}. If $A$ vanishes on $I\times J$ and $|I|+|J|\ge n$, then $|I|+|J|=n$ and $A$ vanishes on $I^c\times J^c$. -/)
  (proof := /-- Positive diagonal scalings preserve zeros. In the doubly stochastic matrix the rows in $I$ send mass $|I|$ into $J^c$, which receives exactly $n-|J|$ in total. Thus equality holds and no mass comes from $I^c$. -/)
  (latexEnv := "lemma")]
private theorem IsScalable.zero_compl (hA : A.IsScalable) {I J : Finset n}
    (hc : Fintype.card n ≤ #I + #J) (hz : ∀ i ∈ I, ∀ j ∈ J, A i j = 0) :
    #I + #J = Fintype.card n ∧ ∀ i ∈ Iᶜ, ∀ j ∈ Jᶜ, A i j = 0 := by
  obtain ⟨d, e, hd, he, h⟩ := hA
  let M := diagonal d * A * diagonal e
  have hzero (i j) : M i j = 0 ↔ A i j = 0 := by
    simp [M, mul_diagonal, diagonal_mul, (hd i).ne', (he j).ne']
  let r := fun i ↦ ∑ j ∈ Jᶜ, M i j
  have hp (i j) : 0 ≤ M i j := nonneg_of_mem_doublyStochastic h
  have hr (i) : 0 ≤ r i := sum_nonneg fun j _ ↦ hp i j
  have hrow (i) (hi : i ∈ I) : r i = 1 := by
    have hJ : ∑ j ∈ J, M i j = 0 := sum_eq_zero fun j hj ↦ (hzero i j).2 (hz i hi j hj)
    simpa only [hJ, zero_add] using
      (sum_add_sum_compl J (M i)).trans (sum_row_of_mem_doublyStochastic h i)
  have hmass : (#I : ℝ) + ∑ i ∈ Iᶜ, r i = #(Jᶜ) := by
    have hI : ∑ i ∈ I, r i = #I := by rw [sum_congr rfl hrow]; simp
    rw [← hI, sum_add_sum_compl]
    unfold r
    rw [sum_comm (f := fun i j ↦ M i j)]
    simp only [M, sum_col_of_mem_doublyStochastic h, sum_const, nsmul_eq_mul, mul_one]
  have hle : #I ≤ #(Jᶜ) := by
    have hle' : (#I : ℝ) ≤ #(Jᶜ) :=
      hmass ▸ le_add_of_nonneg_right (sum_nonneg fun i _ ↦ hr i)
    exact_mod_cast hle'
  have hcard := card_add_card_compl J
  have heq : #I = #(Jᶜ) := by lia
  rw [heq, add_eq_left] at hmass
  refine ⟨by lia, fun i hi j hj ↦ (hzero i j).1 ?_⟩
  have hi0 := (sum_eq_zero_iff_of_nonneg fun k _ ↦ hr k).1 hmass i hi
  exact (sum_eq_zero_iff_of_nonneg fun k _ ↦ hp i k).1 hi0 j hj

/-- Opposite zero rectangles allow the two parts of a scaling to be varied independently. -/
@[blueprint "lem:unique-scaling-fully-indecomposable"
  (title := /-- Full indecomposability from uniqueness -/)
  (statement := /-- A uniquely scalable matrix as in \cref{def:matrix-uniquely-scalable} is fully indecomposable in the sense of \cref{def:fully-indecomposable}. -/)
  (proof := /-- If a large zero rectangle $I\times J$ exists with both sets nonempty, \cref{lem:scaling-zero-rectangle} gives the opposite zero rectangle and $|I^c|=|J|>0$. Double the row factors on $I$ and halve the column factors on $J^c$. The matrix is unchanged, but the row factors have two different ratios. -/)
  (latexEnv := "lemma")]
private theorem IsUniquelyScalable.isFullyIndecomposable (hA : A.IsUniquelyScalable) :
    A.IsFullyIndecomposable := by
  intro I J hI hJ hc
  by_contra! hz
  obtain ⟨hcard, hz'⟩ := hA.1.zero_compl hc hz
  obtain ⟨d, e, hd, he, h⟩ := hA.1
  let u := fun i ↦ if i ∈ I then 2 * d i else d i
  let v := fun j ↦ if j ∈ J then e j else e j / 2
  have hu (i) : 0 < u i := by
    unfold u
    split
    · exact mul_pos two_pos (hd i)
    · exact hd i
  have hv (j) : 0 < v j := by
    unfold v
    split
    · exact he j
    · exact half_pos (he j)
  have heq : diagonal u * A * diagonal v = diagonal d * A * diagonal e := by
    ext i j
    simp only [mul_diagonal, diagonal_mul, u, v]
    split_ifs with hi hj hj
    · simp [hz i hi j hj]
    · ring
    · rfl
    · simp [hz' i (mem_compl.2 hi) j (mem_compl.2 hj)]
  obtain ⟨c, -, hu', -⟩ := hA.2 d e u v hd he hu hv h (heq.symm ▸ h)
  obtain ⟨i, hi⟩ := hI
  have : (Iᶜ : Finset n).Nonempty := card_pos.1 (by
    have := card_add_card_compl I
    have := card_pos.2 hJ
    lia)
  obtain ⟨k, hk⟩ := this
  have htwo : 2 = c := mul_right_cancel₀ (hd i).ne' (by
    simpa only [u, hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul] using congrFun hu' i)
  have hone : 1 = c := mul_right_cancel₀ (hd k).ne' (by
    simpa only [u, mem_compl.1 hk, ↓reduceIte, one_mul, Pi.smul_apply, smul_eq_mul] using
      congrFun hu' k)
  linarith

/-- **Sinkhorn's theorem.** A nonnegative matrix is uniquely scalable if and only if it is fully
indecomposable. The matrix with empty index type has both properties. -/
@[blueprint "thm:sinkhorn"
  (title := /-- Sinkhorn's theorem -/)
  (statement := /-- A nonnegative square matrix is uniquely scalable, \cref{def:matrix-uniquely-scalable}, if and only if it is fully indecomposable, \cref{def:fully-indecomposable}. -/)
  (proof := /-- \cref{lem:sinkhorn-fully-indecomposable,lem:unique-scaling-fully-indecomposable}. -/)
  (latexEnv := "theorem")]
theorem isUniquelyScalable_iff_isFullyIndecomposable {A : Matrix n n ℝ} (h0 : ∀ i j, 0 ≤ A i j) :
    A.IsUniquelyScalable ↔ A.IsFullyIndecomposable :=
  ⟨fun h ↦ h.isFullyIndecomposable, fun h ↦ h.isUniquelyScalable h0⟩

/-! ### Stability under symmetric perturbations -/

omit [DecidableEq n] in
/-- In an irreducible matrix a large zero rectangle contains a diagonal position. -/
@[blueprint "lem:scaling-diagonal-position"
  (title := /-- A diagonal position in a zero rectangle -/)
  (statement := /-- If an irreducible matrix vanishes on $I\times J$ with $I,J$ nonempty and $|I|+|J|\ge n$, then $I\cap J$ is nonempty. -/)
  (proof := /-- Otherwise the sets partition the indices. A path starting in $I$ cannot enter $J$, contradicting irreducibility. -/)
  (latexEnv := "lemma")]
private theorem IsIrreducible.exists_mem_both (hA : A.IsIrreducible) {I J : Finset n}
    (hI : I.Nonempty) (hJ : J.Nonempty) (hc : Fintype.card n ≤ #I + #J)
    (hz : ∀ i ∈ I, ∀ j ∈ J, A i j = 0) : ∃ k ∈ I, k ∈ J := by
  classical
  by_contra! hdis
  have hu : I ∪ J = univ := (card_eq_iff_eq_univ _).1 <| (card_le_univ _).antisymm (by
    rwa [card_union_of_disjoint (disjoint_left.2 hdis)])
  obtain ⟨i, hi⟩ := hI
  obtain ⟨j, hj⟩ := hJ
  let : Quiver n := A.toQuiver
  have hstay {k : n} (p : Quiver.Path i k) : k ∈ I := by
    induction p with
    | nil => exact hi
    | @cons b c p e ih =>
      have hc' := mem_union.1 (show c ∈ I ∪ J by rw [hu]; exact mem_univ _)
      exact hc'.resolve_right fun h ↦ e.down.ne' (hz b ih c h)
  obtain ⟨p, -⟩ := hA.connected i j
  exact hdis j (hstay p) hj

/-- Stability forces full indecomposability by adding one positive diagonal entry. -/
@[blueprint "lem:stable-scaling-fully-indecomposable"
  (title := /-- Obstruction to stable scalability -/)
  (statement := /-- Let $A$ be symmetric and irreducible. If every symmetric nonnegative matrix within some positive entrywise tolerance of $A$ is scalable as in \cref{def:matrix-scalable}, then $A$ is fully indecomposable as in \cref{def:fully-indecomposable}. -/)
  (proof := /-- The hypothesis includes $A$. Given a large zero rectangle $I\times J$, \cref{lem:scaling-zero-rectangle} gives $|I|+|J|=n$ and a zero rectangle $I^c\times J^c$. By \cref{lem:scaling-diagonal-position} choose $k\in I\cap J$. Increasing $A_{kk}$ preserves the second rectangle, so the same mass balance forces the perturbed entry to vanish. -/)
  (latexEnv := "lemma")]
private theorem IsIrreducible.isFullyIndecomposable_of_stable (hA : A.IsIrreducible)
    (hs : A.IsSymm) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ B : Matrix n n ℝ, B.IsSymm → (∀ i j, 0 ≤ B i j) →
      (∀ i j, |A i j - B i j| ≤ ε) → B.IsScalable) : A.IsFullyIndecomposable := by
  intro I J hI hJ hc
  by_contra! hz
  have ha := h A hs hA.nonneg (fun _ _ ↦ by simpa using hε.le)
  obtain ⟨hcard, hz'⟩ := ha.zero_compl hc hz
  obtain ⟨k, hk, hk'⟩ := hA.exists_mem_both hI hJ hc hz
  let D : Matrix n n ℝ := diagonal (fun i ↦ if i = k then ε else 0)
  have hD (i j) : 0 ≤ D i j ∧ D i j ≤ ε := by
    simp only [D, diagonal_apply]
    split_ifs <;> simp [hε.le]
  have hb : (A + D).IsScalable := by
    refine h _ (hs.add (isSymm_diagonal _))
      (fun i j ↦ add_nonneg (hA.nonneg i j) (hD i j).1) ?_
    intro i j
    change |A i j - (A i j + D i j)| ≤ ε
    rw [sub_add_cancel_left, abs_neg, abs_of_nonneg (hD i j).1]
    exact (hD i j).2
  have hc' : Fintype.card n ≤ #(Iᶜ) + #(Jᶜ) := by
    have := card_add_card_compl I
    have := card_add_card_compl J
    lia
  have hzero (i) (hi : i ∈ Iᶜ) (j) (hj : j ∈ Jᶜ) : (A + D) i j = 0 := by
    have hik : i ≠ k := fun heq ↦ mem_compl.1 hi (heq ▸ hk)
    simp [hz' i hi j hj, D, diagonal_apply, hik]
  have hkk := (hb.zero_compl hc' hzero).2 k (by simpa using hk) k (by simpa using hk')
  simp [D, hz k hk k hk', hε.ne'] at hkk

open Filter Topology in
/-- **Theorem A.4.** For symmetric irreducible matrices, unique scalability, scalability of
all sufficiently close symmetric nonnegative matrices and full indecomposability are equivalent. -/
@[blueprint "thm:scaling-tfae"
  (title := /-- Scalability and full indecomposability -/)
  (statement := /-- For a symmetric irreducible nonnegative matrix $A$, the following are equivalent. (i) $A$ is uniquely scalable as in \cref{def:matrix-uniquely-scalable}. (ii) For some $\varepsilon>0$ every symmetric $B\ge0$ with $|A_{ij}-B_{ij}|\le\varepsilon$ for all $i,j$ is scalable as in \cref{def:matrix-scalable}. (iii) $A$ is fully indecomposable as in \cref{def:fully-indecomposable}. -/)
  (proof := /-- Conditions (i) and (iii) are equivalent by \cref{thm:sinkhorn}. For (iii) to (ii), choose the tolerance below every positive entry. Then $B$ remains fully indecomposable by \cref{lem:fully-indecomposable-mono}, so \cref{lem:scaling-existence} applies. The reverse implication is \cref{lem:stable-scaling-fully-indecomposable}. -/)
  (latexEnv := "theorem")]
theorem IsIrreducible.tfae_isUniquelyScalable {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    (hs : A.IsSymm) :
    List.TFAE [A.IsUniquelyScalable,
      ∃ ε : ℝ, 0 < ε ∧ ∀ B : Matrix n n ℝ, B.IsSymm → (∀ i j, 0 ≤ B i j) →
        (∀ i j, |A i j - B i j| ≤ ε) → B.IsScalable,
      A.IsFullyIndecomposable] := by
  tfae_have 1 ↔ 3 := isUniquelyScalable_iff_isFullyIndecomposable hA.nonneg
  tfae_have 2 → 3 := by
    rintro ⟨ε, hε, h⟩
    exact hA.isFullyIndecomposable_of_stable hs hε h
  tfae_have 3 → 2 := by
    intro h
    have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, A i j ≠ 0 → ε < A i j :=
      eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ by
        by_cases hij : A i j = 0
        · exact .of_forall fun _ hn ↦ (hn hij).elim
        · exact (eventually_nhdsWithin_of_eventually_nhds
            (Iio_mem_nhds ((hA.nonneg i j).lt_of_ne' hij))).mono fun _ he _ ↦ he
    obtain ⟨ε, he, hp⟩ := (hsmall.and eventually_mem_nhdsWithin).exists
    refine ⟨ε, hp, fun B _ hB hdist ↦ exists_scaling hB (h.of_ne_zero ?_)⟩
    intro i j hij hz
    have hle := (le_abs_self _).trans (hdist i j)
    rw [hz, sub_zero] at hle
    exact (he i j hij).not_ge hle
  tfae_finish

end Matrix

end

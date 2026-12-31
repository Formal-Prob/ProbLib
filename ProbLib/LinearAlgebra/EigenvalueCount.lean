/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum

import Architect
import ProbLib.LinearAlgebra.CourantFischer

/-!
# The number of eigenvalues in a set

This file defines the number of eigenvalues of a Hermitian matrix in a set of real numbers, and
expresses the position of the ordered eigenvalues by the counting function.

## Main definitions

* `Matrix.IsHermitian.eigenvalueCount`: the number of eigenvalues in a set, with multiplicity. The
  eigenvalue counting function is `E ↦ hA.eigenvalueCount (Set.Iic E)`.

## Main statements

* `Matrix.IsHermitian.le_eigenvalues₀_iff`, `Matrix.IsHermitian.eigenvalues₀_le_iff`: the position
  of an ordered eigenvalue in terms of the counting function.

## Tags

Hermitian matrix, eigenvalue counting function
-/

@[expose] public section

open Finset

namespace Matrix.IsHermitian

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {A : Matrix n n 𝕜}

/-- The number of eigenvalues of a Hermitian matrix in a set `s`, counted with multiplicity. -/
@[blueprint "def:eigenvalue-count"
  (title := /-- Number of eigenvalues in a set -/)
  (statement := /-- For a Hermitian matrix $A$ with eigenvalues $(\lambda_i)$ and $s\subseteq\mathbb R$ let $\mathcal N_A(s)=\#\{i:\lambda_i\in s\}$. The counting function is $E\mapsto\mathcal N_A((-\infty,E])$. -/)]
noncomputable def eigenvalueCount (hA : A.IsHermitian) (s : Set ℝ) : ℕ :=
  {i | hA.eigenvalues i ∈ s}.ncard

/-- The number of eigenvalues as the cardinality of a finite set. -/
@[blueprint "lem:eigenvalue-count-filter"
  (title := /-- Counting over the index type -/)
  (statement := /-- The number of \cref{def:eigenvalue-count} is the cardinality of the finite set $\{i:\lambda_i\in s\}$. -/)
  (proof := /-- Definition. -/)
  (latexEnv := "lemma")]
theorem eigenvalueCount_eq_card_filter (hA : A.IsHermitian) (s : Set ℝ)
    [DecidablePred (· ∈ s)] : hA.eigenvalueCount s = #{i | hA.eigenvalues i ∈ s} := by
  rw [eigenvalueCount, ← Set.ncard_coe_finset]
  simp

/-- The number of eigenvalues in terms of the ordered eigenvalues. -/
@[blueprint "lem:eigenvalue-count-ordered"
  (title := /-- Counting ordered eigenvalues -/)
  (statement := /-- The number of \cref{def:eigenvalue-count} is the number of $k\in\{0,\dots,N-1\}$ for which the $k$th eigenvalue in decreasing order is in $s$. -/)
  (proof := /-- The two enumerations differ by a bijection of the index sets, see \cref{lem:card-eigenvalues-reindex}. -/)
  (latexEnv := "lemma")]
theorem eigenvalueCount_eq_card_filter₀ (hA : A.IsHermitian) (s : Set ℝ)
    [DecidablePred (· ∈ s)] : hA.eigenvalueCount s = #{k | hA.eigenvalues₀ k ∈ s} := by
  rw [eigenvalueCount_eq_card_filter, hA.card_filter_eigenvalues₀ (· ∈ s)]

/-- A larger set contains more eigenvalues. -/
@[blueprint "lem:eigenvalue-count-mono"
  (title := /-- Monotonicity of the count -/)
  (statement := /-- If $s\subseteq t$, then $\mathcal N_A(s)\le\mathcal N_A(t)$, with $\mathcal N_A$ from \cref{def:eigenvalue-count}. -/)
  (proof := /-- Inclusion of finite sets. -/)
  (latexEnv := "lemma")]
theorem eigenvalueCount_mono (hA : A.IsHermitian) : Monotone hA.eigenvalueCount :=
  fun _ _ h ↦ Set.ncard_le_ncard (fun _ hi ↦ h hi) (Set.toFinite _)

/-- The number of eigenvalues in a set and in its complement add up to the dimension. -/
@[blueprint "lem:eigenvalue-count-compl"
  (title := /-- Count in the complement -/)
  (statement := /-- $\mathcal N_A(s)+\mathcal N_A(\mathbb R\setminus s)=N$ for every $s\subseteq\mathbb R$, with $\mathcal N_A$ from \cref{def:eigenvalue-count}. -/)
  (proof := /-- Every index is counted exactly once. -/)
  (latexEnv := "lemma")]
theorem eigenvalueCount_add_eigenvalueCount_compl (hA : A.IsHermitian) (s : Set ℝ) :
    hA.eigenvalueCount s + hA.eigenvalueCount sᶜ = Fintype.card n := by
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_add_ncard_compl {i | hA.eigenvalues i ∈ s}]
  rfl

/-- The `k`-th eigenvalue in decreasing order, starting from `k = 0`, is at least `E` if and only if
more than `k` eigenvalues are at least `E`. -/
@[blueprint "lem:ordered-eigenvalue-ge"
  (title := /-- Lower bound for an ordered eigenvalue -/)
  (statement := /-- Let $\lambda_0\ge\dots\ge\lambda_{N-1}$ be the ordered eigenvalues of $A$. Then $\lambda_k\ge E$ if and only if $k<\mathcal N_A([E,\infty))$, with $\mathcal N_A$ from \cref{def:eigenvalue-count}. -/)
  (proof := /-- By \cref{lem:eigenvalue-count-ordered} count the ordered eigenvalues. If $\lambda_k\ge E$, then $0,\dots,k$ are counted. If $\lambda_k<E$, then only indices below $k$ are counted. -/)
  (latexEnv := "lemma")]
theorem le_eigenvalues₀_iff (hA : A.IsHermitian) {E : ℝ} {k : Fin (Fintype.card n)} :
    E ≤ hA.eigenvalues₀ k ↔ (k : ℕ) < hA.eigenvalueCount (Set.Ici E) := by
  classical
  rw [eigenvalueCount_eq_card_filter₀]
  constructor
  · intro h
    have hs : Iic k ⊆ ({j | hA.eigenvalues₀ j ∈ Set.Ici E} : Finset _) := fun j hj ↦ by
      simpa using h.trans (hA.eigenvalues₀_antitone (mem_Iic.1 hj))
    simpa [Nat.succ_le_iff] using card_le_card hs
  · intro h
    by_contra! hk
    have hs : ({j | hA.eigenvalues₀ j ∈ Set.Ici E} : Finset _) ⊆ Iio k := fun j hj ↦ by
      rw [mem_Iio]
      by_contra! hjk
      exact ((mem_filter.1 hj).2.trans (hA.eigenvalues₀_antitone hjk)).not_gt hk
    exact (card_le_card hs).not_gt (by simpa using h)

/-- The `k`-th eigenvalue in decreasing order, starting from `k = 0`, is at most `E` if and only if
at least `N - k` eigenvalues are at most `E`. -/
@[blueprint "lem:ordered-eigenvalue-le"
  (title := /-- Upper bound for an ordered eigenvalue -/)
  (statement := /-- Let $\lambda_0\ge\dots\ge\lambda_{N-1}$ be the ordered eigenvalues of $A$. Then $\lambda_k\le E$ if and only if $N\le k+\mathcal N_A((-\infty,E])$, with $\mathcal N_A$ from \cref{def:eigenvalue-count}. -/)
  (proof := /-- By \cref{lem:eigenvalue-count-ordered} count the ordered eigenvalues. If $\lambda_k\le E$, then $k,\dots,N-1$ are counted. If $\lambda_k>E$, then only indices above $k$ are counted. -/)
  (latexEnv := "lemma")]
theorem eigenvalues₀_le_iff (hA : A.IsHermitian) {E : ℝ} {k : Fin (Fintype.card n)} :
    hA.eigenvalues₀ k ≤ E ↔ Fintype.card n ≤ k + hA.eigenvalueCount (Set.Iic E) := by
  classical
  rw [eigenvalueCount_eq_card_filter₀]
  have hk := k.isLt
  constructor
  · intro h
    have hs : Ici k ⊆ ({j | hA.eigenvalues₀ j ∈ Set.Iic E} : Finset _) := fun j hj ↦ by
      simpa using (hA.eigenvalues₀_antitone (mem_Ici.1 hj)).trans h
    have := card_le_card hs
    rw [Fin.card_Ici] at this
    omega
  · intro h
    by_contra! hE
    have hs : ({j | hA.eigenvalues₀ j ∈ Set.Iic E} : Finset _) ⊆ Ioi k := fun j hj ↦ by
      rw [mem_Ioi]
      by_contra! hjk
      exact ((hA.eigenvalues₀_antitone hjk).trans (mem_filter.1 hj).2).not_gt hE
    have := card_le_card hs
    rw [Fin.card_Ioi] at this
    omega

end Matrix.IsHermitian

end

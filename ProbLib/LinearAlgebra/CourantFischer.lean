/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum

import Architect
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The Courant–Fischer theorem

Let `T` be a symmetric operator on a finite-dimensional inner product space over `ℝ` or `ℂ`, with
eigenvalues `λ₀ ≥ λ₁ ≥ ⋯ ≥ λₙ₋₁`, repeated according to multiplicity
(`LinearMap.IsSymmetric.eigenvalues`). This file characterises the eigenvalues, and the number of
eigenvalues below a threshold, by the dimensions of the subspaces on which the quadratic form
`x ↦ re ⟪T x, x⟫` is bounded from one side.

The matrix statements are about `Matrix.IsHermitian.eigenvalues₀`, which is by definition the
decreasing list of eigenvalues of the operator `Matrix.toEuclideanLin A`. All indices start at `0`.

## Main statements

* `LinearMap.IsSymmetric.le_eigenvalues_iff`, `LinearMap.IsSymmetric.eigenvalues_le_iff`: the two
  halves of the Courant–Fischer theorem, without suprema and infima.
* `LinearMap.IsSymmetric.isGreatest_card_eigenvalues_lt`: the number of eigenvalues below `c` is the
  largest dimension of a subspace on which the form of `T - c` is negative definite.
* `Matrix.IsHermitian.eigenvalues₀_eq_iSup_iInf`, `Matrix.IsHermitian.eigenvalues₀_eq_iInf_iSup`:
  the **Courant–Fischer theorem** for Hermitian matrices.
* `Matrix.IsHermitian.eigenvalues₀_mono`: the ordered eigenvalues are monotone in the Loewner order.

## References

* [R. A. Horn, C. R. Johnson, *Matrix Analysis*, Section 4.2][horn_johnson2013]

## Tags

eigenvalue, Courant–Fischer, min-max, Loewner order
-/

public section

open Module (finrank)
open Finset RCLike
open scoped InnerProductSpace

namespace Submodule

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- The intersection of two subspaces has at least the expected dimension. -/
-- leanbrowse: supporting = dimension of an intersection
@[blueprint "lem:finrank-inf"
  (title := /-- Dimension of an intersection -/)
  (statement := /-- For subspaces $U,W$ of a finite-dimensional space $V$, $\dim U+\dim W\le\dim(U\cap W)+\dim V$. -/)
  (proof := /-- $\dim U+\dim W=\dim(U\cap W)+\dim(U+W)$. -/)
  (latexEnv := "lemma")]
theorem finrank_add_finrank_le_finrank_inf_add_finrank (U W : Submodule K V) :
    finrank K U + finrank K W ≤ finrank K (U ⊓ W : Submodule K V) + finrank K V := by
  have h₁ := finrank_sup_add_finrank_inf_eq U W
  have h₂ := (U ⊔ W).finrank_le
  omega

/-- Two subspaces whose dimensions add up to more than the dimension of the space share a nonzero
vector. -/
-- leanbrowse: supporting = dimension count
@[blueprint "lem:subspaces-meet"
  (title := /-- Subspaces of large dimension meet -/)
  (statement := /-- Let $U,W$ be subspaces of a finite-dimensional space $V$. If $\dim U+\dim W>\dim V$, then $U\cap W\ne\{0\}$. -/)
  (proof := /-- The dimensions of two subspaces with intersection $\{0\}$ add up to at most $\dim V$. -/)
  (latexEnv := "lemma")]
theorem exists_mem_mem_ne_zero_of_finrank_lt {U W : Submodule K V}
    (h : finrank K V < finrank K U + finrank K W) : ∃ x ∈ U, x ∈ W ∧ x ≠ 0 := by
  by_contra! hc
  exact h.not_ge (finrank_add_finrank_le_of_disjoint (disjoint_def.2 fun x hx hy ↦ hc x hx hy))

end Submodule

namespace LinearMap.IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {S T : E →ₗ[𝕜] E} {n : ℕ}

/-- The quadratic form of a symmetric operator in coordinates with respect to its eigenvectors. -/
-- leanbrowse: supporting = quadratic form in eigen-coordinates
@[blueprint "lem:quadratic-form-eigenbasis"
  (title := /-- Quadratic form in the eigenbasis -/)
  (statement := /-- Let $T$ be a symmetric operator on an $n$-dimensional space with eigenvalues $\lambda_i$ and orthonormal eigenvectors $u_i$. Then $\operatorname{Re}\langle Tx,x\rangle=\sum_i\lambda_i|\langle u_i,x\rangle|^2$. -/)
  (proof := /-- Expand $\langle Tx,x\rangle$ by Parseval's identity and move $T$ to the eigenvectors. -/)
  (latexEnv := "lemma")]
theorem re_inner_apply_self_eq_sum (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (x : E) :
    re ⟪T x, x⟫_𝕜 = ∑ i, hT.eigenvalues hn i * ‖⟪hT.eigenvectorBasis hn i, x⟫_𝕜‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).sum_inner_mul_inner (T x) x, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hT x, hT.apply_eigenvectorBasis hn i, inner_smul_right, mul_assoc,
    ← inner_conj_symm x, RCLike.conj_mul, ← ofReal_pow, ← ofReal_mul, ofReal_re]

/-- The span of a set of eigenvectors: its dimension, and the vanishing of the other coordinates. -/
@[blueprint "lem:eigenvector-span"
  (title := /-- Spans of eigenvectors -/)
  (statement := /-- For every set $P$ of indices there is a subspace of dimension $|P|$ whose elements $x$ satisfy $\langle u_i,x\rangle=0$ for all $i\notin P$. -/)
  (proof := /-- Take the span of the $u_i$ with $i\in P$ and use orthonormality. -/)
  (latexEnv := "lemma")]
private theorem exists_finrank_eq_card (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n)
    (p : Fin n → Prop) [DecidablePred p] :
    ∃ W : Submodule 𝕜 E, finrank 𝕜 W = #{i | p i} ∧
      ∀ x ∈ W, ∀ i, ¬p i → ⟪hT.eigenvectorBasis hn i, x⟫_𝕜 = 0 := by
  set b := hT.eigenvectorBasis hn
  refine ⟨Submodule.span 𝕜 (Set.range (b ∘ (Subtype.val : {i // p i} → Fin n))), ?_,
    fun x hx i hi ↦ ?_⟩
  · rw [finrank_span_eq_card (b.orthonormal.linearIndependent.comp _ Subtype.val_injective),
      Fintype.card_subtype]
  · induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact b.orthonormal.2 fun h ↦ hi (h ▸ j.property)
    | zero => simp
    | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
    | smul a y _ hy => rw [inner_smul_right, hy, mul_zero]

/-- The form of `T` is at least `c ‖x‖²` if every eigenvector to which `x` is not orthogonal has an
eigenvalue at least `c`. -/
@[blueprint "lem:form-lower-eigen"
  (title := /-- Lower bound for the form in the eigenbasis -/)
  (statement := /-- Let $T$ be symmetric with eigenvalues $\lambda_i$ and orthonormal eigenvectors $u_i$. If $\lambda_i\ge c$ for every $i$ with $\langle u_i,x\rangle\ne0$, then $\operatorname{Re}\langle Tx,x\rangle\ge c\|x\|^2$. -/)
  (proof := /-- Compare the sum of \cref{lem:quadratic-form-eigenbasis} with $c\|x\|^2=\sum_ic|\langle u_i,x\rangle|^2$ term by term. -/)
  (latexEnv := "lemma")]
private theorem le_re_inner_of_forall_le (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) {c : ℝ} {x : E}
    (h : ∀ i, ⟪hT.eigenvectorBasis hn i, x⟫_𝕜 ≠ 0 → c ≤ hT.eigenvalues hn i) :
    c * ‖x‖ ^ 2 ≤ re ⟪T x, x⟫_𝕜 := by
  rw [hT.re_inner_apply_self_eq_sum hn, ← (hT.eigenvectorBasis hn).sum_sq_norm_inner_right x,
    mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hi : ⟪hT.eigenvectorBasis hn i, x⟫_𝕜 = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)

/-- The form of `T` is at most `c ‖x‖²` if every eigenvector to which `x` is not orthogonal has an
eigenvalue at most `c`. -/
@[blueprint "lem:form-upper-eigen"
  (title := /-- Upper bound for the form in the eigenbasis -/)
  (statement := /-- Let $T$ be symmetric with eigenvalues $\lambda_i$ and orthonormal eigenvectors $u_i$. If $\lambda_i\le c$ for every $i$ with $\langle u_i,x\rangle\ne0$, then $\operatorname{Re}\langle Tx,x\rangle\le c\|x\|^2$. -/)
  (proof := /-- Compare the sum of \cref{lem:quadratic-form-eigenbasis} with $c\|x\|^2=\sum_ic|\langle u_i,x\rangle|^2$ term by term. -/)
  (latexEnv := "lemma")]
private theorem re_inner_le_of_forall_le (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) {c : ℝ} {x : E}
    (h : ∀ i, ⟪hT.eigenvectorBasis hn i, x⟫_𝕜 ≠ 0 → hT.eigenvalues hn i ≤ c) :
    re ⟪T x, x⟫_𝕜 ≤ c * ‖x‖ ^ 2 := by
  rw [hT.re_inner_apply_self_eq_sum hn, ← (hT.eigenvectorBasis hn).sum_sq_norm_inner_right x,
    mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hi : ⟪hT.eigenvectorBasis hn i, x⟫_𝕜 = 0
  · simp [hi]
  · exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)

/-- If the form of `T` is at least `c ‖x‖²` on a subspace of dimension larger than `i`, then the
eigenvalue of index `i` is at least `c`. -/
-- leanbrowse: supporting = lower bound from a subspace
@[blueprint "lem:eigenvalue-lower-subspace"
  (title := /-- Lower bound from a subspace -/)
  (statement := /-- If $\operatorname{Re}\langle Tx,x\rangle\ge c\|x\|^2$ on a subspace of dimension larger than $i$, then $\lambda_i\ge c$. -/)
  (proof := /-- By \cref{lem:subspaces-meet} the subspace meets the span of $u_i,\dots,u_{n-1}$ from \cref{lem:eigenvector-span}, on which the form is at most $\lambda_i\|x\|^2$ by \cref{lem:form-upper-eigen}. -/)
  (latexEnv := "lemma")]
theorem le_eigenvalues_of_lt_finrank (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) {i : Fin n}
    {c : ℝ} {W : Submodule 𝕜 E} (hW : i < finrank 𝕜 W)
    (h : ∀ x ∈ W, c * ‖x‖ ^ 2 ≤ re ⟪T x, x⟫_𝕜) : c ≤ hT.eigenvalues hn i := by
  obtain ⟨U, hU, hU'⟩ := hT.exists_finrank_eq_card hn (i ≤ ·)
  obtain ⟨x, hxW, hxU, hx⟩ := Submodule.exists_mem_mem_ne_zero_of_finrank_lt (U := W) (W := U) <| by
    rw [hU, hn, filter_le_eq_Ici, Fin.card_Ici]
    omega
  exact le_of_mul_le_mul_right ((h x hxW).trans (hT.re_inner_le_of_forall_le hn fun j hj ↦
    hT.eigenvalues_antitone hn (not_imp_comm.1 (hU' x hxU j) hj))) (pow_pos (norm_pos_iff.2 hx) 2)

/-- If the form of `T` is at most `c ‖x‖²` on a subspace of codimension at most `i`, then the
eigenvalue of index `i` is at most `c`. -/
-- leanbrowse: supporting = upper bound from a subspace
@[blueprint "lem:eigenvalue-upper-subspace"
  (title := /-- Upper bound from a subspace -/)
  (statement := /-- If $\operatorname{Re}\langle Tx,x\rangle\le c\|x\|^2$ on a subspace of codimension at most $i$, then $\lambda_i\le c$. -/)
  (proof := /-- By \cref{lem:subspaces-meet} the subspace meets the span of $u_0,\dots,u_i$ from \cref{lem:eigenvector-span}, on which the form is at least $\lambda_i\|x\|^2$ by \cref{lem:form-lower-eigen}. -/)
  (latexEnv := "lemma")]
theorem eigenvalues_le_of_le_finrank (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) {i : Fin n}
    {c : ℝ} {W : Submodule 𝕜 E} (hW : n ≤ i + finrank 𝕜 W)
    (h : ∀ x ∈ W, re ⟪T x, x⟫_𝕜 ≤ c * ‖x‖ ^ 2) : hT.eigenvalues hn i ≤ c := by
  obtain ⟨U, hU, hU'⟩ := hT.exists_finrank_eq_card hn (· ≤ i)
  obtain ⟨x, hxW, hxU, hx⟩ := Submodule.exists_mem_mem_ne_zero_of_finrank_lt (U := W) (W := U) <| by
    rw [hU, hn, filter_ge_eq_Iic, Fin.card_Iic]
    omega
  exact le_of_mul_le_mul_right ((hT.le_re_inner_of_forall_le hn fun j hj ↦
    hT.eigenvalues_antitone hn (not_imp_comm.1 (hU' x hxU j) hj)).trans (h x hxW))
    (pow_pos (norm_pos_iff.2 hx) 2)

/-- **Courant–Fischer, max–min half.** The eigenvalue of index `i` is at least `c` if and only if
the form of `T` is at least `c ‖x‖²` on some subspace of dimension `i + 1`. -/
@[blueprint "thm:le-eigenvalues-iff"
  (title := /-- Courant--Fischer, max--min half -/)
  (statement := /-- Let $T$ be symmetric on an $n$-dimensional space with eigenvalues $\lambda_0\ge\dots\ge\lambda_{n-1}$, and let $c\in\mathbb R$. Then $\lambda_i\ge c$ if and only if there is a subspace $W$ of dimension $i+1$ with $\operatorname{Re}\langle Tx,x\rangle\ge c\|x\|^2$ for all $x\in W$. -/)
  (proof := /-- For one direction take the span of $u_0,\dots,u_i$ from \cref{lem:eigenvector-span} and apply \cref{lem:form-lower-eigen}. The other is \cref{lem:eigenvalue-lower-subspace}. -/)
  (latexEnv := "theorem")]
theorem le_eigenvalues_iff (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) {i : Fin n} {c : ℝ} :
    c ≤ hT.eigenvalues hn i ↔
      ∃ W : Submodule 𝕜 E, finrank 𝕜 W = i + 1 ∧ ∀ x ∈ W, c * ‖x‖ ^ 2 ≤ re ⟪T x, x⟫_𝕜 := by
  refine ⟨fun hc ↦ ?_, fun ⟨W, hW, h⟩ ↦ hT.le_eigenvalues_of_lt_finrank hn (by omega) h⟩
  obtain ⟨U, hU, hU'⟩ := hT.exists_finrank_eq_card hn (· ≤ i)
  refine ⟨U, by rw [hU, filter_ge_eq_Iic, Fin.card_Iic], fun x hx ↦ ?_⟩
  exact hT.le_re_inner_of_forall_le hn fun j hj ↦
    hc.trans (hT.eigenvalues_antitone hn (not_imp_comm.1 (hU' x hx j) hj))

/-- **Courant–Fischer, min–max half.** The eigenvalue of index `i` is at most `c` if and only if
the form of `T` is at most `c ‖x‖²` on some subspace of dimension `n - i`. -/
@[blueprint "thm:eigenvalues-le-iff"
  (title := /-- Courant--Fischer, min--max half -/)
  (statement := /-- Let $T$ be symmetric on an $n$-dimensional space with eigenvalues $\lambda_0\ge\dots\ge\lambda_{n-1}$, and let $c\in\mathbb R$. Then $\lambda_i\le c$ if and only if there is a subspace $W$ of dimension $n-i$ with $\operatorname{Re}\langle Tx,x\rangle\le c\|x\|^2$ for all $x\in W$. -/)
  (proof := /-- For one direction take the span of $u_i,\dots,u_{n-1}$ from \cref{lem:eigenvector-span} and apply \cref{lem:form-upper-eigen}. The other is \cref{lem:eigenvalue-upper-subspace}. -/)
  (latexEnv := "theorem")]
theorem eigenvalues_le_iff (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) {i : Fin n} {c : ℝ} :
    hT.eigenvalues hn i ≤ c ↔
      ∃ W : Submodule 𝕜 E, finrank 𝕜 W = n - i ∧ ∀ x ∈ W, re ⟪T x, x⟫_𝕜 ≤ c * ‖x‖ ^ 2 := by
  refine ⟨fun hc ↦ ?_, fun ⟨W, hW, h⟩ ↦ hT.eigenvalues_le_of_le_finrank hn (by omega) h⟩
  obtain ⟨U, hU, hU'⟩ := hT.exists_finrank_eq_card hn (i ≤ ·)
  refine ⟨U, by rw [hU, filter_le_eq_Ici, Fin.card_Ici], fun x hx ↦ ?_⟩
  exact hT.re_inner_le_of_forall_le hn fun j hj ↦
    (hT.eigenvalues_antitone hn (not_imp_comm.1 (hU' x hx j) hj)).trans hc

/-- The number of eigenvalues of `T` below `c` is the largest dimension of a subspace on which
`re ⟪T x, x⟫ < c ‖x‖²` for all `x ≠ 0`. -/
@[blueprint "thm:count-below-greatest"
  (title := /-- Counting eigenvalues by negative subspaces -/)
  (statement := /-- For a symmetric operator $T$ and $c\in\mathbb R$, the number of eigenvalues of $T$ below $c$, with multiplicity, is the largest dimension of a subspace $W$ with $\operatorname{Re}\langle Tx,x\rangle<c\|x\|^2$ for all $0\ne x\in W$. -/)
  (proof := /-- The span of the eigenvectors with $\lambda_i<c$ is such a subspace by \cref{lem:eigenvector-span,lem:quadratic-form-eigenbasis}. A larger one would share a nonzero vector with the span of the other eigenvectors by \cref{lem:subspaces-meet}, and there the form is at least $c\|x\|^2$ by \cref{lem:form-lower-eigen}. -/)
  (latexEnv := "theorem")]
theorem isGreatest_card_eigenvalues_lt (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (c : ℝ) :
    IsGreatest {k | ∃ W : Submodule 𝕜 E, finrank 𝕜 W = k ∧
      ∀ x ∈ W, x ≠ 0 → re ⟪T x, x⟫_𝕜 < c * ‖x‖ ^ 2} #{i | hT.eigenvalues hn i < c} := by
  constructor
  · obtain ⟨U, hU, hU'⟩ := hT.exists_finrank_eq_card hn (hT.eigenvalues hn · < c)
    refine ⟨U, hU, fun x hx hx0 ↦ ?_⟩
    have hsum := (hT.eigenvectorBasis hn).sum_sq_norm_inner_right x
    rw [hT.re_inner_apply_self_eq_sum hn, ← hsum, mul_sum]
    obtain ⟨j, -, hj⟩ : ∃ j ∈ univ, ‖⟪hT.eigenvectorBasis hn j, x⟫_𝕜‖ ^ 2 ≠ 0 :=
      exists_ne_zero_of_sum_ne_zero (hsum.trans_ne (by simpa using hx0))
    have hlt (i : Fin n) (hi : ‖⟪hT.eigenvectorBasis hn i, x⟫_𝕜‖ ^ 2 ≠ 0) :
        hT.eigenvalues hn i < c := by
      by_contra h
      simp [hU' x hx i h] at hi
    refine sum_lt_sum (fun i _ ↦ ?_) ⟨j, mem_univ j,
      mul_lt_mul_of_pos_right (hlt j hj) ((sq_nonneg _).lt_of_ne' hj)⟩
    by_cases hi : ‖⟪hT.eigenvectorBasis hn i, x⟫_𝕜‖ ^ 2 = 0
    · simp [hi]
    · exact mul_le_mul_of_nonneg_right (hlt i hi).le (sq_nonneg _)
  · rintro k ⟨W, rfl, hW⟩
    obtain ⟨U, hU, hU'⟩ := hT.exists_finrank_eq_card hn (¬hT.eigenvalues hn · < c)
    by_contra! hk
    have hcard := card_filter_add_card_filter_not (s := univ) (hT.eigenvalues hn · < c)
    rw [card_univ, Fintype.card_fin] at hcard
    obtain ⟨x, hxW, hxU, hx⟩ :=
      Submodule.exists_mem_mem_ne_zero_of_finrank_lt (U := W) (W := U) (by omega)
    exact (hW x hxW hx).not_ge (hT.le_re_inner_of_forall_le hn fun j hj ↦
      not_lt.1 (not_imp_comm.1 (hU' x hxU j) hj))

/-- The ordered eigenvalues of a symmetric operator are monotone in its quadratic form. -/
@[blueprint "lem:eigenvalues-mono-operator"
  (title := /-- Monotonicity of eigenvalues -/)
  (statement := /-- If $S$ and $T$ are symmetric and $\operatorname{Re}\langle Sx,x\rangle\le\operatorname{Re}\langle Tx,x\rangle$ for all $x$, then $\lambda_i(S)\le\lambda_i(T)$ for all $i$. -/)
  (proof := /-- Apply \cref{thm:le-eigenvalues-iff} to $S$ and to $T$ with $c=\lambda_i(S)$ and the same subspace. -/)
  (latexEnv := "lemma")]
theorem eigenvalues_mono (hS : S.IsSymmetric) (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n)
    (h : ∀ x, re ⟪S x, x⟫_𝕜 ≤ re ⟪T x, x⟫_𝕜) (i : Fin n) :
    hS.eigenvalues hn i ≤ hT.eigenvalues hn i := by
  obtain ⟨W, hW, hWS⟩ := (hS.le_eigenvalues_iff hn).1 (le_refl (hS.eigenvalues hn i))
  exact (hT.le_eigenvalues_iff hn).2 ⟨W, hW, fun x hx ↦ (hWS x hx).trans (h x)⟩

/-- The Rayleigh quotient is at least `c` at `x ≠ 0` if and only if the form is at least
`c ‖x‖²`. -/
@[blueprint "lem:le-rayleigh-iff"
  (title := /-- Lower bounds for Rayleigh quotients -/)
  (statement := /-- For $x\ne0$, $c\le\operatorname{Re}\langle Tx,x\rangle/\|x\|^2$ if and only if $c\|x\|^2\le\operatorname{Re}\langle Tx,x\rangle$. -/)
  (proof := /-- Multiply by $\|x\|^2>0$. -/)
  (latexEnv := "lemma")]
private theorem le_rayleighQuotient_iff {x : E} (hx : x ≠ 0) {c : ℝ} :
    c ≤ T.toContinuousLinearMap.rayleighQuotient x ↔ c * ‖x‖ ^ 2 ≤ re ⟪T x, x⟫_𝕜 :=
  le_div_iff₀ (pow_pos (norm_pos_iff.2 hx) 2)

/-- **Courant–Fischer theorem, max–min form.** The eigenvalue of index `i` is the largest value,
over subspaces of dimension `i + 1`, of the infimum of the Rayleigh quotient. -/
@[blueprint "thm:courant-fischer-max-min"
  (title := /-- Courant--Fischer theorem, max--min form -/)
  (statement := /-- Let $T$ be symmetric on an $n$-dimensional space with eigenvalues $\lambda_0\ge\dots\ge\lambda_{n-1}$. Then $\lambda_i=\max_{\dim W=i+1}\inf_{0\ne x\in W}\frac{\operatorname{Re}\langle Tx,x\rangle}{\|x\|^2}$, and the maximum is attained. -/)
  (proof := /-- By \cref{lem:le-rayleigh-iff}, a number $c$ is a lower bound for the Rayleigh quotient on $W$ if and only if the form is at least $c\|x\|^2$ on $W$. The claim is then \cref{thm:le-eigenvalues-iff}. -/)
  (latexEnv := "theorem")]
theorem isGreatest_iInf_rayleighQuotient (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (i : Fin n) :
    IsGreatest (Set.range fun W : {W : Submodule 𝕜 E // finrank 𝕜 W = i + 1} ↦
      ⨅ x : {x : W.val // x ≠ 0}, T.toContinuousLinearMap.rayleighQuotient (x : E))
      (hT.eigenvalues hn i) := by
  have key (W : {W : Submodule 𝕜 E // finrank 𝕜 W = i + 1}) :
      ⨅ x : {x : W.val // x ≠ 0}, T.toContinuousLinearMap.rayleighQuotient (x : E) ≤
        hT.eigenvalues hn i := by
    refine (hT.le_eigenvalues_iff hn).2 ⟨W, W.property, fun x hx ↦ ?_⟩
    obtain rfl | hx0 := eq_or_ne x 0
    · simp
    refine (le_rayleighQuotient_iff hx0).1 (ciInf_le ⟨-‖T.toContinuousLinearMap‖, ?_⟩
      (⟨⟨x, hx⟩, by simpa using hx0⟩ : {x : W.val // x ≠ 0}))
    rintro _ ⟨y, rfl⟩
    exact (abs_le.1 (T.toContinuousLinearMap.rayleighQuotient_le_norm _)).1
  refine ⟨?_, Set.forall_mem_range.2 key⟩
  obtain ⟨W, hW, h⟩ := (hT.le_eigenvalues_iff hn).1 (le_refl (hT.eigenvalues hn i))
  refine ⟨⟨W, hW⟩, (key ⟨W, hW⟩).antisymm ?_⟩
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := 𝕜) (by omega)
  have : Nonempty {x : W // x ≠ 0} := nonempty_subtype.2 (exists_ne 0)
  exact le_ciInf fun x ↦ (le_rayleighQuotient_iff (by simpa using x.property)).2
    (h _ x.val.property)

/-- **Courant–Fischer theorem, min–max form.** The eigenvalue of index `i` is the smallest value,
over subspaces of dimension `n - i`, of the supremum of the Rayleigh quotient. -/
@[blueprint "thm:courant-fischer-min-max"
  (title := /-- Courant--Fischer theorem, min--max form -/)
  (statement := /-- Let $T$ be symmetric on an $n$-dimensional space with eigenvalues $\lambda_0\ge\dots\ge\lambda_{n-1}$. Then $\lambda_i=\min_{\dim W=n-i}\sup_{0\ne x\in W}\frac{\operatorname{Re}\langle Tx,x\rangle}{\|x\|^2}$, and the minimum is attained. -/)
  (proof := /-- A number $c$ is an upper bound for the Rayleigh quotient on $W$ if and only if the form is at most $c\|x\|^2$ on $W$. The claim is then \cref{thm:eigenvalues-le-iff}. -/)
  (latexEnv := "theorem")]
theorem isLeast_iSup_rayleighQuotient (hT : T.IsSymmetric) (hn : finrank 𝕜 E = n) (i : Fin n) :
    IsLeast (Set.range fun W : {W : Submodule 𝕜 E // finrank 𝕜 W = n - i} ↦
      ⨆ x : {x : W.val // x ≠ 0}, T.toContinuousLinearMap.rayleighQuotient (x : E))
      (hT.eigenvalues hn i) := by
  have hle {x : E} (hx : x ≠ 0) {c : ℝ} :
      T.toContinuousLinearMap.rayleighQuotient x ≤ c ↔ re ⟪T x, x⟫_𝕜 ≤ c * ‖x‖ ^ 2 :=
    div_le_iff₀ (pow_pos (norm_pos_iff.2 hx) 2)
  have key (W : {W : Submodule 𝕜 E // finrank 𝕜 W = n - i}) : hT.eigenvalues hn i ≤
      ⨆ x : {x : W.val // x ≠ 0}, T.toContinuousLinearMap.rayleighQuotient (x : E) := by
    refine (hT.eigenvalues_le_iff hn).2 ⟨W, W.property, fun x hx ↦ ?_⟩
    obtain rfl | hx0 := eq_or_ne x 0
    · simp
    refine (hle hx0).1 (le_ciSup (f := fun x : {x : W.val // x ≠ 0} ↦
      T.toContinuousLinearMap.rayleighQuotient (x : E)) ⟨‖T.toContinuousLinearMap‖, ?_⟩
      ⟨⟨x, hx⟩, by simpa using hx0⟩)
    rintro _ ⟨y, rfl⟩
    exact (abs_le.1 (T.toContinuousLinearMap.rayleighQuotient_le_norm _)).2
  refine ⟨?_, Set.forall_mem_range.2 key⟩
  obtain ⟨W, hW, h⟩ := (hT.eigenvalues_le_iff hn).1 (le_refl (hT.eigenvalues hn i))
  refine ⟨⟨W, hW⟩, le_antisymm ?_ (key ⟨W, hW⟩)⟩
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := 𝕜) (by omega)
  have : Nonempty {x : W // x ≠ 0} := nonempty_subtype.2 (exists_ne 0)
  exact ciSup_le fun x ↦ (hle (by simpa using x.property)).2 (h _ x.val.property)

end LinearMap.IsSymmetric

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜}

/-- The quadratic form of `Vᴴ * A * V` is the form of `A` composed with `V`. -/
-- leanbrowse: supporting = form of a congruent matrix
@[blueprint "lem:form-congruence"
  (title := /-- Quadratic form of a congruent matrix -/)
  (statement := /-- For $A\in\mathbb K^{n\times n}$, $V\in\mathbb K^{n\times m}$ and $x\in\mathbb K^m$, $\langle V^*AVx,x\rangle=\langle AVx,Vx\rangle$. -/)
  (proof := /-- $V^*$ is the adjoint of $V$. -/)
  (latexEnv := "lemma")]
theorem inner_toEuclideanLin_conjTranspose_mul_mul {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix n n 𝕜) (V : Matrix n m 𝕜) (x : EuclideanSpace 𝕜 m) :
    ⟪toEuclideanLin (Vᴴ * A * V) x, x⟫_𝕜 =
      ⟪toEuclideanLin A (toEuclideanLin V x), toEuclideanLin V x⟫_𝕜 := by
  rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, Matrix.mul_assoc]
  simp [toLpLin_apply, mulVec_mulVec]

namespace IsHermitian

/-- **Courant–Fischer theorem** for Hermitian matrices, max–min form. -/
@[blueprint "cor:courant-fischer-matrix-max-min"
  (title := /-- Courant--Fischer for Hermitian matrices, max--min form -/)
  (statement := /-- Let $A$ be a Hermitian $n\times n$ matrix over $\mathbb R$ or $\mathbb C$ with eigenvalues $\lambda_0\ge\dots\ge\lambda_{n-1}$. Then $\lambda_i=\sup_{\dim W=i+1}\inf_{0\ne x\in W}\frac{x^*Ax}{\|x\|^2}$. -/)
  (proof := /-- Apply \cref{thm:courant-fischer-max-min} to the operator of $A$ on Euclidean space. -/)
  (latexEnv := "corollary")]
theorem eigenvalues₀_eq_iSup_iInf (hA : A.IsHermitian) (i : Fin (Fintype.card n)) :
    hA.eigenvalues₀ i =
      ⨆ W : {W : Submodule 𝕜 (EuclideanSpace 𝕜 n) // finrank 𝕜 W = i + 1},
        ⨅ x : {x : W.val // x ≠ 0},
          (toEuclideanCLM (n := n) (𝕜 := 𝕜) A).rayleighQuotient (x : EuclideanSpace 𝕜 n) :=
  ((isSymmetric_toEuclideanLin_iff.2 hA).isGreatest_iInf_rayleighQuotient
    finrank_euclideanSpace i).csSup_eq.symm

/-- **Courant–Fischer theorem** for Hermitian matrices, min–max form. -/
@[blueprint "cor:courant-fischer-matrix-min-max"
  (title := /-- Courant--Fischer for Hermitian matrices, min--max form -/)
  (statement := /-- Let $A$ be a Hermitian $n\times n$ matrix over $\mathbb R$ or $\mathbb C$ with eigenvalues $\lambda_0\ge\dots\ge\lambda_{n-1}$. Then $\lambda_i=\inf_{\dim W=n-i}\sup_{0\ne x\in W}\frac{x^*Ax}{\|x\|^2}$. -/)
  (proof := /-- Apply \cref{thm:courant-fischer-min-max} to the operator of $A$ on Euclidean space. -/)
  (latexEnv := "corollary")]
theorem eigenvalues₀_eq_iInf_iSup (hA : A.IsHermitian) (i : Fin (Fintype.card n)) :
    hA.eigenvalues₀ i =
      ⨅ W : {W : Submodule 𝕜 (EuclideanSpace 𝕜 n) // finrank 𝕜 W = Fintype.card n - i},
        ⨆ x : {x : W.val // x ≠ 0},
          (toEuclideanCLM (n := n) (𝕜 := 𝕜) A).rayleighQuotient (x : EuclideanSpace 𝕜 n) :=
  ((isSymmetric_toEuclideanLin_iff.2 hA).isLeast_iSup_rayleighQuotient
    finrank_euclideanSpace i).csInf_eq.symm

/-- `Matrix.IsHermitian.mulVec_eigenvectorBasis` for the operator on Euclidean space. -/
-- leanbrowse: supporting = eigenvector equation
@[blueprint "lem:eigenvector-equation"
  (title := /-- Eigenvector equation on Euclidean space -/)
  (statement := /-- The orthonormal eigenvectors $u_i$ of a Hermitian matrix $A$ satisfy $Au_i=\lambda_iu_i$. -/)
  (proof := /-- This is Mathlib's statement for coordinate vectors, read on Euclidean space. -/)
  (latexEnv := "lemma")]
theorem toEuclideanLin_eigenvectorBasis (hA : A.IsHermitian) (i : n) :
    toEuclideanLin A (hA.eigenvectorBasis i) =
      (hA.eigenvalues i : 𝕜) • hA.eigenvectorBasis i := by
  rw [toLpLin_apply, hA.mulVec_eigenvectorBasis, RCLike.real_smul_eq_coe_smul (K := 𝕜),
    WithLp.toLp_smul, WithLp.toLp_ofLp]

open scoped ComplexOrder MatrixOrder in
/-- The ordered eigenvalues of Hermitian matrices are monotone in the Loewner order. -/
@[blueprint "cor:eigenvalues-mono"
  (title := /-- Eigenvalues are monotone in the Loewner order -/)
  (statement := /-- If $A$ and $B$ are Hermitian and $B-A$ is positive semidefinite, then $\lambda_i(A)\le\lambda_i(B)$ for all $i$. -/)
  (proof := /-- Apply \cref{lem:eigenvalues-mono-operator} to the operators of $A$ and $B$. -/)
  (latexEnv := "corollary")]
theorem eigenvalues₀_mono (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A ≤ B) :
    hA.eigenvalues₀ ≤ hB.eigenvalues₀ := by
  refine (isSymmetric_toEuclideanLin_iff.2 hA).eigenvalues_mono
    (isSymmetric_toEuclideanLin_iff.2 hB) finrank_euclideanSpace fun x ↦ ?_
  have := (isPositive_toEuclideanLin_iff.2 h).re_inner_nonneg_left x
  rwa [map_sub, LinearMap.sub_apply, inner_sub_left, map_sub, sub_nonneg] at this

/-- The two enumerations `eigenvalues` and `eigenvalues₀` of the eigenvalues of a Hermitian matrix
give the same counts. -/
-- leanbrowse: supporting = the two enumerations
@[blueprint "lem:card-eigenvalues-reindex"
  (title := /-- Counting does not depend on the enumeration -/)
  (statement := /-- For every property $p$ of real numbers, Mathlib's two enumerations of the eigenvalues of a Hermitian matrix, by $\{0,\dots,n-1\}$ and by the index type of the matrix, contain the same number of eigenvalues with property $p$. -/)
  (proof := /-- The enumerations differ by a bijection of the index sets. -/)
  (latexEnv := "lemma")]
theorem card_filter_eigenvalues₀ (hA : A.IsHermitian) (p : ℝ → Prop) [DecidablePred p] :
    #{i | p (hA.eigenvalues₀ i)} = #{i | p (hA.eigenvalues i)} := by
  refine (card_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm fun i ↦ ?_).symm
  simp only [mem_filter, mem_univ, true_and]
  rfl

end IsHermitian

end Matrix

end

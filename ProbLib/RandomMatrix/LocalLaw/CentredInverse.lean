/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import ProbLib.LinearAlgebra.MixedDifference
public import ProbLib.LinearAlgebra.PowerDecomposition
public import ProbLib.LinearAlgebra.Resolvent.NearDiagonal
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import ProbLib.LinearAlgebra.Resolvent.Measurable
import ProbLib.LinearAlgebra.Resolvent.MixedDifference
import ProbLib.LinearAlgebra.Resolvent.Schur
import ProbLib.RandomMatrix.Model.EraseIndex
import ProbLib.RandomMatrix.Model.Independence

/-!
# Centred inverse diagonal entries of the Green function

Let `H` be a Wigner-type matrix with variance matrix `s` and Green function `G`. The conditional
expectation of `1 / G k k`, given the matrix without the row and the column `k`, is
`-z - ∑ a, s k a * G^(k) a a`, where `G^(k)` is the Green function of the minor without `k`. The
centred inverse `1 / G k k + z + ∑ a, s k a * G^(k) a a` is defined here as a function of the
matrix, also for minors. For the matrix `A = H - diag a` with a deterministic real vector `a` the
conditional expectation is `-z - a k - ∑ i, s k i * G^(k) i i`, and the centred inverse is changed
accordingly. This file proves the three facts that fluctuation averaging needs: it depends only
on the remaining entries, it is centred, and its mixed differences are small.

## Main definitions

* `RandomMatrix.centredInverse`: the centred inverse for the minor without a set of indices.
* `RandomMatrix.sigmaErase`: the σ-algebra of the matrix without one row and column.

## Main statements

* `RandomMatrix.IsWignerType.condExp_inv_greenFunction`: the conditional expectation of `1 / G k k`.
* `RandomMatrix.IsWignerType.condExp_centredInverse`: the centred inverse has conditional mean zero.
* `RandomMatrix.exists_forall_norm_mixedDiff_centredInverse_le`: mixed differences.

## Tags

random matrix, Green function, fluctuation averaging, conditional expectation
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

namespace RandomMatrix

universe u

section Deterministic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The inverse of the diagonal entry `k` of the Green function of the minor without the indices in `V`,
minus its conditional expectation given the matrix without the row `k`, if `s` is the variance matrix of
`A + diag a`. It is a function of the matrix `A`. It is meant for `k ∉ V`; for `k ∈ V` the first term is
`0`. -/
@[blueprint "def:centred-inverse"
  (title := /-- Centred inverse of a diagonal entry -/)
  (statement := /-- For a real matrix $s$, a real vector $a$, a complex matrix $A$, $z\in\mathbb C$, an index $k$ and a set $V$ of indices put $F_k(V)=\frac1{G^{(V)}_{kk}}+z+a_k+\sum_is_{ki}G^{(V\cup\{k\})}_{ii}$, with the Green functions of \cref{def:green-minor}. -/)]
noncomputable def centredInverse (s : Matrix n n ℝ) (a : n → ℝ) (A : Matrix n n ℂ) (z : ℂ) (k : n)
    (V : Finset n) : ℂ :=
  (greenMinor A V z k k)⁻¹ + z + a k + ∑ i, s k i * greenMinor A (insert k V) z i i

/-- Schur's formula for the centred inverse. -/
@[blueprint "lem:centred-inverse-schur"
  (title := /-- Schur's formula for the centred inverse -/)
  (statement := /-- If $A$ is Hermitian, $\operatorname{Im}z\ne0$ and $k\notin V$, then the centred inverse of \cref{def:centred-inverse} is $F_k(V)=A_{kk}+a_k-\Bigl(\sum_{i,j}A_{ki}G^{(V\cup\{k\})}_{ij}A_{jk}-\sum_is_{ki}G^{(V\cup\{k\})}_{ii}\Bigr)$. -/)
  (proof := /-- Schur's formula for $1/G^{(V)}_{kk}$. -/)
  (latexEnv := "lemma")]
theorem centredInverse_eq (s : Matrix n n ℝ) (a : n → ℝ) {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) {k : n} {V : Finset n} (hk : k ∉ V) :
    centredInverse s a A z k V = A k k + a k -
      (∑ i, ∑ j, A k i * greenMinor A (insert k V) z i j * A j k -
        ∑ i, s k i * greenMinor A (insert k V) z i i) := by
  rw [centredInverse, hA.inv_greenMinor_apply_self hz hk]
  ring

/-- The centred inverse does not depend on the rows and columns with index in `V`. -/
@[blueprint "lem:centred-inverse-erase"
  (title := /-- Independence of the removed rows -/)
  (statement := /-- For $r\in V$ the centred inverse $F_k(V)$ of \cref{def:centred-inverse} does not change if the row and the column $r$ of $A$ are replaced by $0$. -/)
  (proof := /-- \cref{lem:green-minor-erase-index}. -/)
  (latexEnv := "lemma")]
theorem centredInverse_eraseIndex (s : Matrix n n ℝ) (a : n → ℝ) (A : Matrix n n ℂ) (z : ℂ)
    (k : n) {V : Finset n} {r : n} (hr : r ∈ V) :
    centredInverse s a (A.eraseIndex r) z k V = centredInverse s a A z k V := by
  rw [centredInverse, centredInverse, greenMinor_eraseIndex A z hr,
    greenMinor_eraseIndex A z (mem_insert_of_mem hr)]

/-- The centred inverse is a measurable function of the matrix. -/
@[blueprint "lem:centred-inverse-measurable"
  (title := /-- Measurability of the centred inverse -/)
  (statement := /-- The centred inverse of \cref{def:centred-inverse} is a measurable function of the matrix $A$. -/)
  (proof := /-- The Green functions of the minors are measurable. -/)
  (latexEnv := "lemma")]
theorem measurable_centredInverse (s : Matrix n n ℝ) (a : n → ℝ) (z : ℂ) (k : n) (V : Finset n) :
    Measurable fun A ↦ centredInverse s a A z k V := by
  have h (T : Finset n) (i : n) : Measurable fun A : Matrix n n ℂ ↦ greenMinor A T z i i :=
    (measurable_id.greenMinor measurable_const T).eval_matrix
  unfold centredInverse
  fun_prop

omit [DecidableEq n] in
/-- The mixed differences of the diagonal entries of the minors, summed against flat weights. -/
private theorem norm_sum_mul_mixedDiff_le {s : Matrix n n ℝ} {C ψ c c' : ℝ} {k : n}
    {A : Finset n} {D : n → ℂ} (hs : ∀ a b, 0 ≤ s a b) (hC : IsFlat s C) (hψ : 0 ≤ ψ)
    (hN : 1 ≤ Fintype.card n * ψ ^ 2) (hc : 0 ≤ c) (hc' : 0 ≤ c') (hA : A.Nonempty)
    (h1 : ∀ a ∉ A, ‖D a‖ ≤ c * ψ ^ (1 + A.card)) (h2 : ∀ a ∈ A, ‖D a‖ ≤ c' * ψ ^ (A.card - 1)) :
    ‖∑ a, (s k a : ℂ) * D a‖ ≤ C * (c + A.card * c') * ψ ^ (1 + A.card) := by
  classical
  have : Nonempty n := ⟨k⟩
  have hN0 : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hC0 : 0 ≤ C / Fintype.card n := (hs k k).trans (hC k k)
  have hC1 : 0 ≤ C := by rwa [le_div_iff₀ hN0, zero_mul] at hC0
  have h3 (a : n) : ‖(s k a : ℂ) * D a‖ ≤ C / Fintype.card n * (c * ψ ^ (1 + A.card)) +
      if a ∈ A then C / Fintype.card n * (c' * ψ ^ (A.card - 1)) else 0 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs k a)]
    split_ifs with ha
    · refine (mul_le_mul (hC k a) (h2 a ha) (norm_nonneg _) hC0).trans ?_
      exact le_add_of_nonneg_left (by positivity)
    · rw [add_zero]
      exact mul_le_mul (hC k a) (h1 a ha) (norm_nonneg _) hC0
  have h4 : (Fintype.card n : ℝ)⁻¹ ≤ ψ ^ 2 := by
    rw [inv_le_iff_one_le_mul₀' hN0]
    exact hN
  have h5 : ψ ^ 2 * ψ ^ (A.card - 1) = ψ ^ (1 + A.card) := by
    rw [← pow_add]
    congr 1
    have := hA.card_pos
    lia
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ ↦ h3 a).trans ?_)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_mem, univ_inter, sum_const,
    nsmul_eq_mul]
  calc _ = C * (c * ψ ^ (1 + A.card)) +
        A.card * C * c' * ((Fintype.card n : ℝ)⁻¹ * ψ ^ (A.card - 1)) := by field_simp
    _ ≤ C * (c * ψ ^ (1 + A.card)) + A.card * C * c' * (ψ ^ 2 * ψ ^ (A.card - 1)) := by gcongr
    _ = _ := by rw [h5]; ring

end Deterministic

/-- The mixed difference of the centred inverse. The constant `z + a k` does not contribute. -/
private theorem mixedDiff_centredInverse {n : Type*} [Fintype n] [DecidableEq n] (s : Matrix n n ℝ)
    (d : n → ℝ) (H : Matrix n n ℂ) (z : ℂ) (k : n) {A : Finset n} (V : Finset n) (hA : A.Nonempty) :
    mixedDiff A (centredInverse s d H z k) V =
      mixedDiff A (fun T ↦ (greenMinor H T z k k)⁻¹) V +
        ∑ a, (s k a : ℂ) * mixedDiff A (fun T ↦ greenMinor H T z a a) (insert k V) := by
  have hD (a : n) : mixedDiff A (fun T ↦ greenMinor H (insert k T) z a a) V =
      mixedDiff A (fun T ↦ greenMinor H T z a a) (insert k V) := by
    have := mixedDiff_union (fun T ↦ greenMinor H T z a a) A V {k}
    simpa only [union_singleton] using this
  simp_rw [← hD, ← mixedDiff_sum_mul]
  unfold centredInverse
  rw [mixedDiff_add, mixedDiff_add, mixedDiff_add, mixedDiff_const _ hA, mixedDiff_const _ hA,
    add_zero, add_zero]

/-- **Mixed differences of the centred inverse.** If the Green functions of all relevant minors are
nearly diagonal with constants `K` and `ψ ≥ N ^ (-1 / 2)`, then a mixed difference in `r ≥ 1`
directions has size `ψ ^ (1 + r)`. -/
@[blueprint "prop:centred-inverse-mixed-difference"
  (title := /-- Mixed differences of the centred inverse -/)
  (statement := /-- For $K,C\ge0$ and $r\in\mathbb N$ there is $c$ such that the following holds for all $N$ and all shifts $a$. Let $s$ be a non-negative flat matrix with constant $C$, \cref{def:flat}, $A$ Hermitian, $\operatorname{Im}z\ne0$, $0\le\psi\le1$ and $N\psi^2\ge1$. Let $J\ne\emptyset$ and $V$ be sets of indices with $|J|=r$, and let $k\notin J\cup V$. If $G^{(T)}$ is nearly diagonal with constants $K,\psi$, \cref{def:near-diagonal}, for all $T\subseteq J\cup V\cup\{k\}$, then the centred inverse of \cref{def:centred-inverse} satisfies $|\Delta_JF_k(V)|\le c\,\psi^{1+r}$, with the mixed difference of \cref{def:mixed-difference}. -/)
  (proof := /-- The constant $z+a_k$ does not contribute, by \cref{lem:mixed-difference-const}. For $1/G_{kk}$ and for $G_{aa}$ with $a\notin J$ use \cref{thm:green-mixed-difference}. For $a\in J$ all terms with $a\in T$ vanish, so that $\Delta_JG_{aa}=\Delta_{J\setminus\{a\}}G_{aa}$ is only of size $\psi^{r-1}$, but there are $r$ such indices and $s_{ka}\le C/N\le C\psi^2$. -/)
  (latexEnv := "proposition")]
theorem exists_forall_norm_mixedDiff_centredInverse_le (K C : ℝ) (r : ℕ) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {n : Type u} [Fintype n] [DecidableEq n] {s : Matrix n n ℝ} {d : n → ℝ} {H : Matrix n n ℂ}
      {z : ℂ} {ψ : ℝ} {k : n} {A V : Finset n}, (∀ a b, 0 ≤ s a b) → IsFlat s C → H.IsHermitian →
      z.im ≠ 0 → 0 ≤ ψ → ψ ≤ 1 → 1 ≤ Fintype.card n * ψ ^ 2 → A.Nonempty → A.card = r →
      k ∉ A ∪ V → (∀ T ⊆ insert k (A ∪ V), (greenMinor H T z).IsNearDiagonal K ψ) →
      ‖mixedDiff A (centredInverse s d H z k) V‖ ≤ c * ψ ^ (1 + A.card) := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_forall_norm_mixedDiff_greenMinor_le.{u} K r
  obtain ⟨c₂, hc₂, h₂⟩ := exists_forall_norm_mixedDiff_greenMinor_le.{u} K (r - 1)
  refine ⟨c₁ + |C| * (c₁ + r * (c₂ + |K|)), by positivity, fun {n} _ _ {s d H z ψ k A V} hs hC hH
    hz hψ hψ1 hN hA hAr hk hG ↦ ?_⟩
  have hU : A ∪ insert k V = insert k (A ∪ V) := by rw [union_insert]
  have h1 : ‖mixedDiff A (fun T ↦ (greenMinor H T z k k)⁻¹) V‖ ≤ c₁ * ψ ^ (1 + A.card) :=
    (h₁ hH hz hψ hψ1 hA hAr fun T hT ↦ hG T (hT.trans (subset_insert _ _))).2 k hk
  have h2 (a) (ha : a ∉ A) : ‖mixedDiff A (fun T ↦ greenMinor H T z a a) (insert k V)‖ ≤
      c₁ * ψ ^ (1 + A.card) := by
    by_cases haV : a ∈ insert k V
    · rw [mixedDiff, sum_eq_zero fun T _ ↦ by
        rw [greenMinor_apply_of_mem_left (mem_union_right _ haV), smul_zero], norm_zero]
      positivity
    · have h3 : a ∉ A ∪ insert k V := by rw [mem_union, not_or]; exact ⟨ha, haV⟩
      exact (h₁ hH hz hψ hψ1 hA hAr fun T hT ↦ hG T (hU ▸ hT)).1 a h3 a h3
  have h3 (a) (ha : a ∈ A) : ‖mixedDiff A (fun T ↦ greenMinor H T z a a) (insert k V)‖ ≤
      (c₂ + |K|) * ψ ^ (A.card - 1) := by
    by_cases haV : a ∈ insert k V
    · rw [mixedDiff_eq_zero_of_mem _ _ ha haV, norm_zero]
      positivity
    have h4 := mixedDiff_insert (fun T ↦ greenMinor H T z a a) (insert k V) (notMem_erase a A)
    have h5 : mixedDiff (A.erase a) (fun T ↦ greenMinor H T z a a) (insert a (insert k V)) = 0 :=
      sum_eq_zero fun T _ ↦ smul_eq_zero_of_right _
        (greenMinor_apply_of_mem_left (mem_union_right _ (mem_insert_self _ _)))
    rw [insert_erase ha, h5, sub_zero] at h4
    rw [h4]
    rcases (A.erase a).eq_empty_or_nonempty with h0 | h0
    · have h6 : A.card - 1 = 0 := by rw [← card_erase_of_mem ha, h0, card_empty]
      rw [h0, mixedDiff_empty, h6, pow_zero, mul_one]
      refine ((hG _ (insert_subset_insert _ subset_union_right)).norm_diag_le a).trans ?_
      linarith [le_abs_self K]
    · have h6 : a ∉ A.erase a ∪ insert k V := by
        rw [mem_union, not_or]; exact ⟨notMem_erase a A, haV⟩
      refine ((h₂ hH hz hψ hψ1 h0 (by rw [card_erase_of_mem ha, hAr]) fun T hT ↦ hG T
        (hT.trans (hU ▸ union_subset_union_left (erase_subset a A)))).1 a h6 a h6).trans ?_
      rw [card_erase_of_mem ha]
      gcongr ?_ * ?_
      · linarith [abs_nonneg K]
      · exact pow_le_pow_of_le_one hψ hψ1 (Nat.le_add_left _ _)
  have h4 := norm_sum_mul_mixedDiff_le (k := k) hs hC hψ hN hc₁ (by positivity) hA h2 h3
  rw [mixedDiff_centredInverse s d H z k V hA]
  refine (norm_add_le _ _).trans ((add_le_add h1 h4).trans ?_)
  rw [add_mul, hAr]
  gcongr
  exact le_abs_self C

section Random

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {H A : Ω → Matrix n n ℂ} {a : n → ℝ} {z : ℂ} {k : n}

/-- The σ-algebra generated by the random matrix with the row and the column `k` replaced by
zero. -/
@[instance_reducible, blueprint "def:sigma-erase"
  (title := /-- The matrix without one row -/)
  (statement := /-- For a random matrix $H$ and an index $k$, $\mathcal F_k$ is the $\sigma$-algebra generated by the entries $h_{ij}$ with $i,j\ne k$. -/)]
noncomputable def sigmaErase (H : Ω → Matrix n n ℂ) (k : n) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω ↦ (H ω).eraseIndex k) inferInstance

omit [Fintype n] in
/-- `sigmaErase H k` is a sub-σ-algebra. -/
@[blueprint "lem:sigma-erase-le"
  (title := /-- Sub-σ-algebra -/)
  (statement := /-- If the entries of $H$ are measurable, then the $\sigma$-algebra $\mathcal F_k$ of \cref{def:sigma-erase} consists of events. -/)
  (proof := /-- The matrix with an erased index has measurable entries. -/)
  (latexEnv := "lemma")]
theorem IsWignerType.sigmaErase_le (h : IsWignerType H P) (k : n) : sigmaErase H k ≤ mΩ :=
  (Measurable.of_eval_matrix _ (h.eraseIndex k).measurable).comap_le

omit [Fintype n] mΩ in
/-- The matrix `H - diag a` without the row `r` is a function of `H` without the row `r`. -/
private theorem measurable_eraseIndex_of_eq
    (hA : ∀ ω, A ω = H ω - diagonal fun k ↦ (a k : ℂ)) (r : n) :
    Measurable[sigmaErase H r] fun ω ↦ (A ω).eraseIndex r := by
  have h1 : (fun ω ↦ (A ω).eraseIndex r) = (fun M : Matrix n n ℂ ↦
      M - (diagonal fun k ↦ (a k : ℂ)).eraseIndex r) ∘ fun ω ↦ (H ω).eraseIndex r := by
    ext ω i j
    simp only [hA, Function.comp_apply, eraseIndex, of_apply, Matrix.sub_apply]
    split_ifs <;> simp
  rw [h1]
  exact (Measurable.of_eval_matrix _ fun i j ↦ measurable_id.eval_matrix.sub_const _).comp
    (comap_measurable _)

omit mΩ in
/-- The centred inverse for the minor without `V` is measurable with respect to the matrix without
the row `r`, for every `r ∈ V`. The σ-algebra is that of `H`, and the inverse belongs to `H - diag a`. -/
@[blueprint "lem:centred-inverse-sigma-erase"
  (title := /-- Dependence on the remaining rows -/)
  (statement := /-- For $r\in V$ the centred inverse $F_k(V)$ of $H-\operatorname{diag}a$, \cref{def:centred-inverse}, is measurable with respect to the $\sigma$-algebra $\mathcal F_r$ of $H$, \cref{def:sigma-erase}. -/)
  (proof := /-- \cref{lem:centred-inverse-erase} and \cref{lem:centred-inverse-measurable}. -/)
  (latexEnv := "lemma")]
theorem stronglyMeasurable_centredInverse (s : Matrix n n ℝ)
    (hA : ∀ ω, A ω = H ω - diagonal fun k ↦ (a k : ℂ)) (z : ℂ) (k : n) {V : Finset n} {r : n}
    (hr : r ∈ V) :
    StronglyMeasurable[sigmaErase H r] fun ω ↦ centredInverse s a (A ω) z k V := by
  simp_rw [← centredInverse_eraseIndex s a (A _) z k hr]
  exact ((measurable_centredInverse s a z k V).comp
    (measurable_eraseIndex_of_eq hA r)).stronglyMeasurable

omit [Fintype n] in
/-- A sum of products of centred functions of the row `k` with bounded functions of the rest of the
matrix has conditional mean zero. -/
private theorem IsWignerType.condExp_sum_eq_zero (h : IsWignerType H P) {J : Type*} [Fintype J]
    {f : J → (n → ℂ) → ℂ} {g : J → Ω → ℂ} {c : ℝ} (hf : ∀ j, Measurable (f j))
    (hfi : ∀ j, Integrable (fun ω ↦ f j (H ω k)) P) (hf0 : ∀ j, ∫ ω, f j (H ω k) ∂P = 0)
    (hg : ∀ j, StronglyMeasurable[sigmaErase H k] (g j)) (hgc : ∀ j ω, ‖g j ω‖ ≤ c) :
    Integrable (fun ω ↦ ∑ j, f j (H ω k) * g j ω) P ∧
      P[fun ω ↦ ∑ j, f j (H ω k) * g j ω | sigmaErase H k] =ᵐ[P] 0 := by
  have := h.isProbabilityMeasure
  have hle := h.sigmaErase_le k
  have hfg (j : J) : Integrable (fun ω ↦ f j (H ω k) * g j ω) P :=
    (hfi j).mul_bdd (c := c) ((hg j).mono hle).aestronglyMeasurable (.of_forall (hgc j))
  have hrow : Measurable fun ω ↦ H ω k := measurable_pi_iff.2 (h.measurable k)
  have h1 (j : J) : P[fun ω ↦ f j (H ω k) * g j ω | sigmaErase H k] =ᵐ[P] 0 := by
    have h2 := condExp_bilin_of_stronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ) (hg j)
      (hfg j) (hfi j)
    have h3 : P[fun ω ↦ f j (H ω k) | sigmaErase H k] =ᵐ[P] fun _ ↦ ∫ ω, f j (H ω k) ∂P :=
      condExp_indep_eq hrow.comap_le hle
        ((hf j).comp (comap_measurable _)).stronglyMeasurable (h.indepFun_row_eraseIndex k)
    refine h2.trans ?_
    filter_upwards [h3] with ω hω
    simp [hω, hf0 j]
  have h2 : (fun ω ↦ ∑ j, f j (H ω k) * g j ω) = ∑ j, fun ω ↦ f j (H ω k) * g j ω := by
    ext ω; simp
  refine ⟨integrable_finsetSum _ fun j _ ↦ hfg j, ?_⟩
  rw [h2]
  refine (condExp_finsetSum (fun j _ ↦ hfg j) _).trans ?_
  filter_upwards [ae_all_iff.2 h1] with ω hω
  simp [hω]

omit [Fintype n] in
/-- The products of two entries of a row. -/
private theorem IsWignerType.integral_row_mul_conj (h : IsWignerType H P) (k a b : n) :
    Integrable (fun ω ↦ H ω k a * conj (H ω k b)) P ∧
    ∫ ω, H ω k a * conj (H ω k b) ∂P = if a = b then (varianceMatrix H P k a : ℂ) else 0 := by
  have := h.isProbabilityMeasure
  have hi : Integrable (fun ω ↦ H ω k a * conj (H ω k b)) P :=
    (h.memLp_two k a).integrable_mul (h.memLp_two k b).star
  refine ⟨hi, ?_⟩
  split_ifs with hab
  · subst hab
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [integral_complex_ofReal]
    rfl
  · have h1 : (fun ω ↦ H ω k a) ⟂ᵢ[P] fun ω ↦ conj (H ω k b) :=
      ((h.iIndepFun_row k).indepFun hab).comp measurable_id Complex.continuous_conj.measurable
    have h2 := h1.integral_fun_mul_eq_mul_integral (h.measurable k a).aestronglyMeasurable
      (Complex.continuous_conj.measurable.comp (h.measurable k b)).aestronglyMeasurable
    rw [h.integral_eq_zero, zero_mul] at h2
    exact h2

omit mΩ in
/-- The Green function of the minor without `k` is measurable with respect to the matrix without the
row `k`. -/
private theorem stronglyMeasurable_greenMinor
    (hA : ∀ ω, A ω = H ω - diagonal fun k ↦ (a k : ℂ)) (z : ℂ) {T : Finset n}
    (hk : k ∈ T) (i j : n) :
    StronglyMeasurable[sigmaErase H k] fun ω ↦ greenMinor (A ω) T z i j := by
  simp_rw [← greenMinor_eraseIndex (A _) z hk]
  have h : Measurable fun B : Matrix n n ℂ ↦ greenMinor B T z i j :=
    (measurable_id.greenMinor measurable_const T).eval_matrix
  exact (h.comp (measurable_eraseIndex_of_eq hA k)).stronglyMeasurable

/-- The centred inverse is integrable and has conditional mean zero. -/
@[blueprint "lem:centred-inverse-integrable"
  (title := /-- The centred inverse is integrable and centred -/)
  (statement := /-- Let $H$ be of Wigner type, \cref{def:wigner-type}, $a$ a deterministic real vector, $\operatorname{Im}z\ne0$ and $k\notin V$. The centred inverse $F_k(V)$ of \cref{def:centred-inverse} for the variance matrix, the shift $a$ and the matrix $H-\operatorname{diag}a$ is integrable, and $\mathbb E[F_k(V)\mid\mathcal F_k]=0$ almost surely, with $\mathcal F_k$ from \cref{def:sigma-erase} for $H$. -/)
  (proof := /-- By \cref{lem:centred-inverse-schur}, $F_k(V)$ is a sum of the products of $h_{kk}$ with $1$ and of $h_{ki}\overline{h_{kj}}-\delta_{ij}s_{ki}$ with $-G^{(V\cup\{k\})}_{ij}$. The first factors are centred and independent of $\mathcal F_k$, the second factors are bounded and $\mathcal F_k$-measurable. -/)
  (latexEnv := "lemma")]
private theorem IsWignerType.integrable_and_condExp_centredInverse (h : IsWignerType H P)
    (hA : ∀ ω, A ω = H ω - diagonal fun k ↦ (a k : ℂ)) (hz : z.im ≠ 0) {V : Finset n}
    (hk : k ∉ V) :
    Integrable (fun ω ↦ centredInverse (varianceMatrix H P) a (A ω) z k V) P ∧
      P[fun ω ↦ centredInverse (varianceMatrix H P) a (A ω) z k V | sigmaErase H k] =ᵐ[P] 0 := by
  have := h.isProbabilityMeasure
  let f : Option (n × n) → (n → ℂ) → ℂ := fun j x ↦ j.elim (x k) fun p ↦
    x p.1 * conj (x p.2) - if p.1 = p.2 then (varianceMatrix H P k p.1 : ℂ) else 0
  let g : Option (n × n) → Ω → ℂ := fun j ω ↦ j.elim 1 fun p ↦
    -greenMinor (A ω) (insert k V) z p.1 p.2
  have he (ω : Ω) : centredInverse (varianceMatrix H P) a (A ω) z k V =
      ∑ j, f j (H ω k) * g j ω := by
    have hs (b : n) : H ω b k = conj (H ω k b) := ((h.isHermitian ω).apply b k).symm
    have hH : A ω k k + a k = H ω k k := by simp [hA]
    rw [centredInverse_eq _ _ (h.isHermitian_of_eq hA ω) hz hk, hH, sum_sum_mul_greenMinor_eq (hA ω)
      (mem_insert_self k V) (mem_insert_self k V), Fintype.sum_option, Fintype.sum_prod_type]
    have h1 (a : n) : ∑ b, (if a = b then (varianceMatrix H P k a : ℂ) else 0) *
        greenMinor (A ω) (insert k V) z a b =
          varianceMatrix H P k a * greenMinor (A ω) (insert k V) z a a := by simp
    simp only [f, g, Option.elim, mul_one, mul_neg, sum_neg_distrib, sub_mul, sum_sub_distrib, h1,
      ← hs]
    rw [sub_eq_add_neg]
    congr 4 with a
    exact sum_congr rfl fun b _ ↦ by ring
  simp_rw [he]
  refine h.condExp_sum_eq_zero (c := max 1 |z.im|⁻¹) ?_ ?_ ?_ ?_ ?_
  · rintro (_ | p) <;> simp only [f, Option.elim] <;> fun_prop
  · rintro (_ | p)
    · exact (h.memLp_two k k).integrable one_le_two
    · exact (h.integral_row_mul_conj k _ _).1.sub (integrable_const _)
  · rintro (_ | p)
    · exact h.integral_eq_zero k k
    · simp only [f, Option.elim]
      rw [integral_sub (h.integral_row_mul_conj k _ _).1 (integrable_const _),
        (h.integral_row_mul_conj k _ _).2]
      simp
  · rintro (_ | p)
    · exact stronglyMeasurable_const
    · exact (stronglyMeasurable_greenMinor hA z (mem_insert_self k V) p.1 p.2).neg
  · rintro (_ | p) ω
    · simp [g]
    · simpa [g] using .inr ((h.isHermitian_of_eq hA ω).norm_greenMinor_apply_le hz _ _ _)

/-- **The centred inverse has conditional mean zero** given the matrix without the row `k`. The shift `a` is
deterministic. -/
@[blueprint "prop:centred-inverse-condexp"
  (title := /-- The centred inverse is centred -/)
  (statement := /-- Let $H$ be of Wigner type, \cref{def:wigner-type}, $a$ a deterministic real vector, $\operatorname{Im}z\ne0$ and $k\notin V$. The centred inverse of \cref{def:centred-inverse} for the variance matrix, the shift $a$ and the matrix $H-\operatorname{diag}a$ satisfies $\mathbb E[F_k(V)\mid\mathcal F_k]=0$ almost surely, with $\mathcal F_k$ from \cref{def:sigma-erase} for $H$. -/)
  (proof := /-- This is a part of \cref{lem:centred-inverse-integrable}. -/)
  (latexEnv := "proposition")]
theorem IsWignerType.condExp_centredInverse (h : IsWignerType H P)
    (hA : ∀ ω, A ω = H ω - diagonal fun k ↦ (a k : ℂ)) (hz : z.im ≠ 0) {V : Finset n}
    (hk : k ∉ V) :
    P[fun ω ↦ centredInverse (varianceMatrix H P) a (A ω) z k V | sigmaErase H k] =ᵐ[P] 0 :=
  (h.integrable_and_condExp_centredInverse hA hz hk).2

/-- **The conditional expectation of `1 / G k k`** given the matrix without the row `k`. -/
@[blueprint "cor:condexp-inverse-green"
  (title := /-- Conditional expectation of an inverse diagonal entry -/)
  (statement := /-- If $H$ is of Wigner type with variance matrix $s$, \cref{def:wigner-type} and \cref{def:variance-matrix}, $a$ is a deterministic real vector, $G$ is the Green function of $H-\operatorname{diag}a$ and $\operatorname{Im}z\ne0$, then $\mathbb E\bigl[\frac1{G_{kk}}\bigm|\mathcal F_k\bigr]=-z-a_k-\sum_is_{ki}G^{(k)}_{ii}$ almost surely, so that $\frac1{G_{kk}}-\mathbb E\bigl[\frac1{G_{kk}}\bigm|\mathcal F_k\bigr]=F_k(\emptyset)$. Here $\mathcal F_k$ is the $\sigma$-algebra of \cref{def:sigma-erase} for $H$ and $F_k$ is the centred inverse of \cref{def:centred-inverse}. -/)
  (proof := /-- The right-hand side is $\mathcal F_k$-measurable. Use \cref{lem:centred-inverse-integrable} for $V=\emptyset$. -/)
  (latexEnv := "corollary")]
theorem IsWignerType.condExp_inv_greenFunction (h : IsWignerType H P)
    (hA : ∀ ω, A ω = H ω - diagonal fun k ↦ (a k : ℂ)) (hz : z.im ≠ 0) (k : n) :
    P[fun ω ↦ (greenFunction (A ω) z k k)⁻¹ | sigmaErase H k] =ᵐ[P]
      fun ω ↦ (greenFunction (A ω) z k k)⁻¹ -
        centredInverse (varianceMatrix H P) a (A ω) z k ∅ := by
  have := h.isProbabilityMeasure
  obtain ⟨hi, h0⟩ := h.integrable_and_condExp_centredInverse hA hz (notMem_empty k)
  set F := fun ω ↦ centredInverse (varianceMatrix H P) a (A ω) z k ∅
  set R := fun ω ↦ -(z + a k + ∑ i, (varianceMatrix H P k i : ℂ) * greenMinor (A ω) {k} z i i)
  have hR (ω : Ω) : (greenFunction (A ω) z k k)⁻¹ - F ω = R ω := by
    simp only [F, R, centredInverse, greenMinor_empty, insert_empty_eq]
    ring
  have hRm : StronglyMeasurable[sigmaErase H k] R :=
    (stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      stronglyMeasurable_const.mul
        (stronglyMeasurable_greenMinor hA z (mem_singleton_self k) i i))).neg
  have hRi : Integrable R P := by
    refine ((integrable_const (z + a k)).add (integrable_finsetSum _ fun i _ ↦ ?_)).neg
    refine (Integrable.of_bound (h.measurable_greenMinor hA {k} z i i).aestronglyMeasurable |z.im|⁻¹
      (.of_forall fun ω ↦ (h.isHermitian_of_eq hA ω).norm_greenMinor_apply_le hz _ _ _)).const_mul _
  have he : (fun ω ↦ (greenFunction (A ω) z k k)⁻¹) = F + R := by
    ext ω
    rw [Pi.add_apply, ← hR ω]
    ring
  rw [he]
  refine (condExp_add hi hRi _).trans ?_
  rw [condExp_of_stronglyMeasurable (h.sigmaErase_le k) hRm hRi]
  filter_upwards [h0] with ω hω
  rw [Pi.add_apply, hω, Pi.zero_apply, zero_add, hR ω]

end Random

end RandomMatrix

end

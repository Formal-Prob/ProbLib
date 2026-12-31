/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Minor

import Architect
import ProbLib.LinearAlgebra.Resolvent.Ward

/-!
# Green functions that are close to diagonal

A matrix is nearly diagonal if its diagonal entries are bounded from above and from below and its
off-diagonal entries are small. Local laws are proved on the event that the Green function has this
property. The property survives, with constants larger by a factor `2`, the removal of a bounded
number of rows and columns.

## Main definitions

* `Matrix.IsNearDiagonal`: the property.

## Main statements

* `Matrix.norm_sub_diagonal_apply_le`: the entries of `G - diag m`, from the diagonal and the other entries.
* `Matrix.isNearDiagonal_of_norm_sub_diagonal_le`: a sufficient condition.
* `Matrix.IsNearDiagonal.norm_greenMinor_sub_greenFunction_le`: removing the indices in `T` changes
  the remaining entries of the Green function by at most `8 |T| K ψ ^ 2`.
* `Matrix.IsNearDiagonal.greenMinor`: the Green function of the minor is nearly diagonal.

## Tags

resolvent, Green function, minor, local law
-/

@[expose] public section

open Finset

namespace Matrix

variable {n : Type*} {K ψ : ℝ}

/-- The diagonal entries of `G` and their inverses are bounded by `K`, and the off-diagonal entries
are bounded by `ψ`. A diagonal entry that is `0` satisfies the bound on the inverse, because
`0⁻¹ = 0`; this is convenient for Green functions of minors, which are extended by `0`. -/
@[blueprint "def:near-diagonal"
  (title := /-- Nearly diagonal matrix -/)
  (statement := /-- Let $K,\psi\in\mathbb R$. A complex matrix $G$ is nearly diagonal with constants $K,\psi$ if $|G_{ii}|\le K$ and $|G_{ii}|^{-1}\le K$ for all $i$ with $G_{ii}\ne0$, and $|G_{ij}|\le\psi$ for all $i\ne j$. -/)]
structure IsNearDiagonal (G : Matrix n n ℂ) (K ψ : ℝ) : Prop where
  /-- The diagonal entries are bounded. -/
  norm_diag_le : ∀ i, ‖G i i‖ ≤ K
  /-- The inverse diagonal entries are bounded. -/
  norm_inv_diag_le : ∀ i, ‖(G i i)⁻¹‖ ≤ K
  /-- The off-diagonal entries are small. -/
  norm_offDiag_le : ∀ i j, i ≠ j → ‖G i j‖ ≤ ψ

/-- Larger constants give a weaker property. -/
-- leanbrowse: supporting = monotonicity
@[blueprint "lem:near-diagonal-mono"
  (title := /-- Nearly diagonal with larger constants -/)
  (statement := /-- A matrix that is nearly diagonal with constants $K,\psi$, \cref{def:near-diagonal}, is so with all larger constants. -/)
  (proof := /-- Immediate. -/)
  (latexEnv := "lemma")]
theorem IsNearDiagonal.mono {G : Matrix n n ℂ} (h : G.IsNearDiagonal K ψ) {K' ψ' : ℝ} (hK : K ≤ K')
    (hψ : ψ ≤ ψ') : G.IsNearDiagonal K' ψ' :=
  ⟨fun i ↦ (h.norm_diag_le i).trans hK, fun i ↦ (h.norm_inv_diag_le i).trans hK,
    fun i j hij ↦ (h.norm_offDiag_le i j hij).trans hψ⟩

/-- The entries of `G - diag m` are bounded by the distance of the diagonals and the off-diagonal entries. -/
-- leanbrowse: supporting = two cases
@[blueprint "lem:norm-sub-diagonal-entry"
  (title := /-- Entries of the distance to a diagonal matrix -/)
  (statement := /-- If $|G_{ii}-m_i|\le t$ for all $i$ and $|G_{ij}|\le t$ for all $i\ne j$, then $|G_{ij}-m_i\delta_{ij}|\le t$ for all $i,j$. -/)
  (proof := /-- Distinguish $i=j$ and $i\ne j$. -/)
  (latexEnv := "lemma")]
theorem norm_sub_diagonal_apply_le [DecidableEq n] {G : Matrix n n ℂ} {m : n → ℂ} {t : ℝ}
    (hd : ∀ i, ‖G i i - m i‖ ≤ t) (hoff : ∀ i j, i ≠ j → ‖G i j‖ ≤ t) (i j : n) :
    ‖(G - diagonal m) i j‖ ≤ t := by
  rcases eq_or_ne i j with rfl | hij
  · simpa using hd i
  · simpa [diagonal_apply_ne _ hij] using hoff i j hij

/-- A small perturbation of a number that is bounded from below is bounded from below. -/
private theorem norm_inv_le_two_mul {x y : ℂ} {δ : ℝ} (hx : x ≠ 0) (hK : ‖x⁻¹‖ ≤ K)
    (h : ‖y - x‖ ≤ δ) (hδ : 2 * K * δ ≤ 1) : ‖y⁻¹‖ ≤ 2 * K := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hK0 : 0 < K := (norm_pos_iff.2 (inv_ne_zero hx)).trans_le hK
  rw [norm_inv, inv_le_comm₀ hx0 hK0] at hK
  have h1 : δ ≤ K⁻¹ / 2 := by
    rw [le_div_iff₀ two_pos, ← one_div, le_div_iff₀ hK0]
    linarith
  have h2 : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
    rw [norm_sub_rev]
    simpa using norm_add_le y (x - y)
  have h3 : (2 * K)⁻¹ ≤ ‖y‖ := by
    rw [mul_inv, inv_mul_eq_div]
    linarith
  rw [norm_inv]
  exact inv_le_of_inv_le₀ (by positivity) h3

/-- A matrix that is entrywise close to a diagonal matrix with entries bounded from above and from
below is nearly diagonal. -/
@[blueprint "lem:near-diagonal-of-close"
  (title := /-- Matrices close to a diagonal matrix -/)
  (statement := /-- Let $m_i\ne0$ with $|m_i|\le\Phi$ and $|m_i|^{-1}\le\Phi$ for all $i$. If $|G_{ij}-m_i\delta_{ij}|\le\lambda$ for all $i,j$ and $2\Phi\lambda\le1$, then $G$ is nearly diagonal with constants $2\Phi,\lambda$, \cref{def:near-diagonal}. -/)
  (proof := /-- Triangle inequality. Note that $\Phi\ge1$ and hence $\lambda\le\Phi$. -/)
  (latexEnv := "lemma")]
theorem isNearDiagonal_of_norm_sub_diagonal_le [DecidableEq n] {G : Matrix n n ℂ} {m : n → ℂ}
    {Φ lam : ℝ} (hm : ∀ i, m i ≠ 0) (hΦ : ∀ i, ‖m i‖ ≤ Φ) (hΦ' : ∀ i, ‖(m i)⁻¹‖ ≤ Φ)
    (h : ∀ i j, ‖(G - diagonal m) i j‖ ≤ lam) (hlam : 2 * Φ * lam ≤ 1) :
    G.IsNearDiagonal (2 * Φ) lam := by
  have hd (i : n) : ‖G i i - m i‖ ≤ lam := by simpa using h i i
  refine ⟨fun i ↦ ?_, fun i ↦ norm_inv_le_two_mul (hm i) (hΦ' i) (hd i) hlam, fun i j hij ↦ ?_⟩
  · have h0 : 0 < ‖m i‖ := norm_pos_iff.2 (hm i)
    have h1 : 1 ≤ Φ * Φ := by
      calc (1 : ℝ) = ‖m i‖ * ‖(m i)⁻¹‖ := by rw [norm_inv, mul_inv_cancel₀ h0.ne']
        _ ≤ Φ * Φ := by gcongr; exacts [h0.le.trans (hΦ i), hΦ i, hΦ' i]
    have h2 : 0 < Φ := h0.trans_le (hΦ i)
    have h3 : lam ≤ Φ := by nlinarith
    linarith [norm_le_insert' (G i i) (m i), hd i, hΦ i]
  · simpa [diagonal_apply_ne _ hij] using h i j

/-- The normalized Hilbert–Schmidt norm of a nearly diagonal matrix. -/
@[blueprint "lem:near-diagonal-hilbert-schmidt"
  (title := /-- Hilbert–Schmidt norm -/)
  (statement := /-- If the $N\times N$ matrix $G$ is nearly diagonal with constants $K,\psi$, \cref{def:near-diagonal}, then $\frac1N\bigl(\sum_{i,j}|G_{ij}|^2\bigr)^{1/2}\le\frac K{\sqrt N}+\psi$. -/)
  (proof := /-- There are $N$ diagonal entries and fewer than $N^2$ others. -/)
  (latexEnv := "lemma")]
theorem IsNearDiagonal.sqrt_sum_norm_sq_div_card_le [Fintype n] {G : Matrix n n ℂ}
    (h : G.IsNearDiagonal K ψ) (hψ : 0 ≤ ψ) :
    √(∑ i, ∑ j, ‖G i j‖ ^ 2) / Fintype.card n ≤ K * (√(Fintype.card n))⁻¹ + ψ := by
  classical
  rcases isEmpty_or_nonempty n with _ | ⟨⟨i₀⟩⟩
  · simpa using hψ
  have hK : 0 ≤ K := (norm_nonneg _).trans (h.norm_diag_le i₀)
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i₀⟩
  set N : ℝ := (Fintype.card n : ℝ) with hNdef
  have h1 : ∑ i, ∑ j, ‖G i j‖ ^ 2 ≤ N * K ^ 2 + N * (N * ψ ^ 2) := by
    calc _ ≤ ∑ i, ∑ j, ((if i = j then K ^ 2 else 0) + ψ ^ 2) := by
          refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
          split_ifs with hij
          · subst hij
            nlinarith [pow_le_pow_left₀ (norm_nonneg _) (h.norm_diag_le i) 2, sq_nonneg ψ]
          · simpa using pow_le_pow_left₀ (norm_nonneg _) (h.norm_offDiag_le i j hij) 2
      _ = _ := by
          simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
            nsmul_eq_mul, hNdef]
  have h2 : √(∑ i, ∑ j, ‖G i j‖ ^ 2) ≤ √N * K + N * ψ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans ?_⟩
    nlinarith [Real.sq_sqrt hN.le, show 0 ≤ √N * K * (N * ψ) by positivity]
  rw [div_le_iff₀ hN]
  refine h2.trans_eq ?_
  have h3 : √N ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  field_simp
  linear_combination K * Real.mul_self_sqrt hN.le

variable [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} {z : ℂ} {T : Finset n} {p : ℕ}

/-- The second conclusion below follows from the first. -/
private theorem IsNearDiagonal.greenMinor_of_sub_le (h : (greenFunction H z).IsNearDiagonal K ψ)
    (hH : H.IsHermitian) (hz : z.im ≠ 0) (hK : 1 ≤ K) (hψ : 0 ≤ ψ)
    (hp : 16 * p * K * ψ ≤ 1) (hT : T.card ≤ p) (hd : ∀ i ∉ T, ∀ j ∉ T,
      ‖greenMinor H T z i j - greenFunction H z i j‖ ≤ T.card * (8 * K * ψ ^ 2)) :
    (greenMinor H T z).IsNearDiagonal (2 * K) (2 * ψ) := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · rw [greenMinor_empty]
    exact h.mono (by linarith) (by linarith)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hne.card_pos.trans_le hT
  have h1 : (T.card : ℝ) * (8 * K * ψ ^ 2) ≤ ψ / 2 := calc
    _ ≤ p * (8 * K * ψ ^ 2) := by gcongr
    _ = 16 * p * K * ψ * (ψ / 2) := by ring
    _ ≤ 1 * (ψ / 2) := by gcongr
    _ = ψ / 2 := one_mul _
  have h2 : 16 * K * ψ ≤ 1 := le_trans (by
    have : 0 ≤ K * ψ := by positivity
    nlinarith) hp
  have h3 : ψ ≤ 1 := by nlinarith
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · by_cases hi : i ∈ T
    · rw [greenMinor_apply_of_mem_left hi, norm_zero]; positivity
    · linarith [norm_le_insert' (greenMinor H T z i i) (greenFunction H z i i), hd i hi i hi,
        h.norm_diag_le i]
  · by_cases hi : i ∈ T
    · rw [greenMinor_apply_of_mem_left hi, _root_.inv_zero, norm_zero]; positivity
    · exact norm_inv_le_two_mul (hH.greenFunction_apply_self_ne_zero hz i) (h.norm_inv_diag_le i)
        ((hd i hi i hi).trans h1) (by linarith)
  · by_cases hi : i ∈ T
    · rw [greenMinor_apply_of_mem_left hi, norm_zero]; positivity
    by_cases hj : j ∈ T
    · rw [greenMinor_apply_of_mem_right hj, norm_zero]; positivity
    linarith [norm_le_insert' (greenMinor H T z i j) (greenFunction H z i j), hd i hi j hj,
      h.norm_offDiag_le i j hij]

/-- Removing the indices in `T` changes the remaining entries of a nearly diagonal Green function by
an error of second order in the size of the off-diagonal entries. -/
@[blueprint "lem:near-diagonal-minor-sub"
  (title := /-- Effect of removing rows on the entries -/)
  (statement := /-- Let $H$ be Hermitian, $\operatorname{Im}z\ne0$, and let $G=(H-z)^{-1}$ be nearly diagonal with constants $K\ge1$ and $\psi\ge0$, \cref{def:near-diagonal}. If $|T|\le p$ and $16pK\psi\le1$, then $|G^{(T)}_{ij}-G_{ij}|\le8|T|K\psi^2$ for all $i,j\notin T$. -/)
  (proof := /-- Induction on $T$. If $k$ is removed from the minor without $T$, then $G^{(T)}_{ij}$ changes by $G^{(T)}_{ik}G^{(T)}_{kj}/G^{(T)}_{kk}$, \cref{prop:green-minor-update-hermitian}. By the induction hypothesis this is at most $(2\psi)^2\cdot2K$. -/)
  (latexEnv := "lemma")]
theorem IsNearDiagonal.norm_greenMinor_sub_greenFunction_le
    (h : (greenFunction H z).IsNearDiagonal K ψ) (hH : H.IsHermitian) (hz : z.im ≠ 0) (hK : 1 ≤ K)
    (hψ : 0 ≤ ψ) (hp : 16 * p * K * ψ ≤ 1) (hT : T.card ≤ p) {i j : n} (hi : i ∉ T) (hj : j ∉ T) :
    ‖greenMinor H T z i j - greenFunction H z i j‖ ≤ T.card * (8 * K * ψ ^ 2) := by
  induction T using Finset.induction_on generalizing i j with
  | empty => simp [greenMinor_empty]
  | @insert k T hk ih =>
    rw [mem_insert, not_or] at hi hj
    have hT' : T.card ≤ p := (card_le_card (subset_insert k T)).trans hT
    have hN := h.greenMinor_of_sub_le hH hz hK hψ hp hT' fun a ha b hb ↦ ih hT' ha hb
    have h1 := hH.greenMinor_sub_greenMinor_insert hz T i j k
    have h2 : ‖greenMinor H T z i k * greenMinor H T z k j / greenMinor H T z k k‖ ≤
        8 * K * ψ ^ 2 := by
      rw [div_eq_mul_inv, norm_mul, norm_mul]
      calc _ ≤ 2 * ψ * (2 * ψ) * (2 * K) := by
            gcongr
            exacts [hN.norm_offDiag_le i k hi.1, hN.norm_offDiag_le k j (Ne.symm hj.1),
              hN.norm_inv_diag_le k]
        _ = _ := by ring
    rw [card_insert_of_notMem hk, Nat.cast_add_one, add_mul, one_mul]
    have h3 : greenMinor H (insert k T) z i j - greenFunction H z i j =
        (greenMinor H T z i j - greenFunction H z i j) -
          greenMinor H T z i k * greenMinor H T z k j / greenMinor H T z k k := by
      rw [← h1]; ring
    rw [h3]
    exact (norm_sub_le _ _).trans (add_le_add (ih hT' hi.2 hj.2) h2)

/-- If the Green function is nearly diagonal, then so are the Green functions of its minors, as long
as the number of removed rows is bounded and the off-diagonal entries are small enough. -/
@[blueprint "prop:near-diagonal-minor"
  (title := /-- Nearly diagonal Green functions of minors -/)
  (statement := /-- Let $H$ be Hermitian, $\operatorname{Im}z\ne0$, and let $G=(H-z)^{-1}$ be nearly diagonal with constants $K\ge1$ and $\psi\ge0$, \cref{def:near-diagonal}. If $|T|\le p$ and $16pK\psi\le1$, then $G^{(T)}$ is nearly diagonal with constants $2K,2\psi$. -/)
  (proof := /-- By \cref{lem:near-diagonal-minor-sub} the entries change by at most $\psi/2$. This is small compared with $1/K$. -/)
  (latexEnv := "proposition")]
theorem IsNearDiagonal.greenMinor (h : (greenFunction H z).IsNearDiagonal K ψ)
    (hH : H.IsHermitian) (hz : z.im ≠ 0) (hK : 1 ≤ K) (hψ : 0 ≤ ψ)
    (hp : 16 * p * K * ψ ≤ 1) (hT : T.card ≤ p) :
    (greenMinor H T z).IsNearDiagonal (2 * K) (2 * ψ) :=
  h.greenMinor_of_sub_le hH hz hK hψ hp hT fun _ hi _ hj ↦
    h.norm_greenMinor_sub_greenFunction_le hH hz hK hψ hp hT hi hj

end Matrix

end

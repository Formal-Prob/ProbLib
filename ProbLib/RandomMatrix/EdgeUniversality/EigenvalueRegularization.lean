/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.RandomMatrix.Spectral.RegularizedEigenvalue

import Architect
import ProbLib.RandomMatrix.Spectral.Counting

/-!
# Recovering extreme eigenvalues from counts in a finite window

The upper endpoint of the window lies above all eigenvalues. Subtracting the regularized
count there cancels the inverse-distance tail. The error away from
the eigenvalues, and the number of the remaining grid points, are then controlled by the imaginary
trace at a single spectral parameter.

## Main statements

* `RandomMatrix.mul_abs_edgeRegularizedEigenvalue_sub_le` gives the scaled error without any spacing assumption.
-/

@[expose] public section

open Complex Finset Matrix

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
variable {e W q : ℝ}

/-- The regularized eigenvalue in a window of radius `W` at the right edge. The interpretation as an
eigenvalue requires positive parameters and no eigenvalue above the reference energy. -/
@[blueprint "def:edge-regularized-eigenvalue"
  (title := /-- Regularized eigenvalue at the right edge -/)
  (statement := /-- Use \cref{def:eigenvalue-from-count} with $a=e-W$, $h=W/q^{32}$, $m=\lceil2q^{32}\rceil$ and counts $N+C(E)-C(e+3W)$, where $C$ is \cref{def:regularized-count} with cutoffs $h,N^6$. -/)]
noncomputable def edgeRegularizedEigenvalue (A : Matrix n n ℂ) (k : ℕ) (e W q : ℝ) : ℝ :=
  let h := W / q ^ 32
  eigenvalueFromCount (Fintype.card n) k ⌈2 * q ^ 32⌉₊ (e - W) h fun l ↦
    Fintype.card n + (regularizedCount A (e - W + l * h) h (Fintype.card n ^ 6) -
      regularizedCount A (e + 3 * W) h (Fintype.card n ^ 6))

/-- The grid covers the window, with overshoot at most one spacing. -/
-- leanbrowse: supporting = grid size
@[blueprint "lem:edge-grid-length"
  (title := /-- Edge grid length -/)
  (statement := /-- For $q\ge1,W>0$ the grid length in \cref{def:edge-regularized-eigenvalue} lies between $2W$ and $3W$. -/)
  (proof := /-- Bound the ceiling by its argument plus one. -/)
  (latexEnv := "lemma")]
theorem edge_grid_length (hW : 0 < W) (hq : 1 ≤ q) :
    2 * W ≤ ⌈2 * q ^ 32⌉₊ * (W / q ^ 32) ∧ ⌈2 * q ^ 32⌉₊ * (W / q ^ 32) ≤ 3 * W := by
  have hp := one_le_pow₀ hq (n := 32)
  have ha : 2 * q ^ 32 * (W / q ^ 32) = 2 * W := by field_simp
  refine ⟨ha.symm.trans_le (by gcongr; exact Nat.le_ceil _), ?_⟩
  refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le
    (by positivity : 0 ≤ W / q ^ 32)).trans ?_
  rw [add_mul, ha, one_mul]
  linarith [div_le_self hW.le hp]

/-- Away from the grid exceptions the product of distances controls the Poisson denominator. -/
@[blueprint "lem:edge-grid-distance"
  (title := /-- Product of distances -/)
  (statement := /-- Let $W>0$, $Q\ge1$ and $E,R$ lie within $3W$ of $e$. If both distances from $x$ are at least $W/Q$, then $(x-e)^2+(3W)^2\le25 Q^2|E-x||R-x|$. -/)
  (proof := /-- Each of $4Q|E-x|$ and $4Q|R-x|$ dominates $|x-e|$. -/)
  (latexEnv := "lemma")]
private theorem edge_distance_le {E R x Q : ℝ} (hW : 0 < W) (hQ : 1 ≤ Q)
    (hE : |E - e| ≤ 3 * W) (hR : |R - e| ≤ 3 * W)
    (hx : W / Q ≤ |E - x|) (hy : W / Q ≤ |R - x|) :
    (x - e) ^ 2 + (3 * W) ^ 2 ≤ 25 * Q ^ 2 * (|E - x| * |R - x|) := by
  have h {a : ℝ} (ha : |a - e| ≤ 3 * W) (hd : W / Q ≤ |a - x|) :
      W ≤ Q * |a - x| ∧ |x - e| ≤ 4 * (Q * |a - x|) := by
    rw [div_le_iff₀ (by linarith)] at hd
    have ht := abs_sub_le x a e
    rw [abs_sub_comm x a] at ht
    constructor <;> nlinarith [abs_nonneg (a - x)]
  obtain ⟨a, b⟩ := h hE hx
  obtain ⟨c, d⟩ := h hR hy
  rw [← sq_abs (x - e)]
  nlinarith only [mul_le_mul b d (abs_nonneg _) (by positivity), mul_le_mul a c hW.le
    (by positivity)]

/-- One trace controls the error from all distant eigenvalues. -/
@[blueprint "lem:edge-count-tail"
  (title := /-- Summing the cancelled tails -/)
  (statement := /-- For Hermitian $A$ let $W>0$, $q\ge1$, $W\operatorname{Im}\operatorname{tr}G(e+3iW)\le q^4$. At energies $E,R$ within $3W$ of $e$ at distance at least $W/q^{12}$ from the spectrum, the sum of the first terms in \cref{lem:regularized-window-error} for $\eta=W/q^{32}$ is at most $50/q^4$. -/)
  (proof := /-- Apply \cref{lem:edge-grid-distance} with $Q=q^{12}$, then sum using \cref{lem:green-trace}. -/)
  (latexEnv := "lemma")]
private theorem count_tail_le (hA : A.IsHermitian) (hW : 0 < W) (hq : 1 ≤ q)
    (ht : W * (greenFunction A (e + (3 * W : ℝ) * I)).trace.im ≤ q ^ 4)
    {E R : ℝ} (hE : |E - e| ≤ 3 * W) (hR : |R - e| ≤ 3 * W)
    (hx : ∀ i, W / q ^ 12 ≤ |E - hA.eigenvalues i|)
    (hy : ∀ i, W / q ^ 12 ≤ |R - hA.eigenvalues i|) :
    ∑ i, W / q ^ 32 * |R - E| / (|E - hA.eigenvalues i| * |R - hA.eigenvalues i|) ≤
      50 / q ^ 4 := by
  have hRE : |R - E| ≤ 6 * W := by
    have h := abs_sub_le R e E
    rw [abs_sub_comm e] at h
    linarith
  have h₁ : 0 < 3 * W := by positivity
  have h₂ : 0 < W / q ^ 12 := by positivity
  refine le_trans (b := 50 / q ^ 8 *
    (W * (greenFunction A (e + (3 * W : ℝ) * I)).trace.im)) ?_
    ((mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by field_simp))
  rw [hA.trace_greenFunction (hA.isUnit_sub_smul_one (by simpa using h₁.ne')),
    im_sum, mul_sum, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have hc := edge_distance_le hW (one_le_pow₀ hq) hE hR (hx i) (hy i)
  have he := h₂.trans_le (hx i)
  have hr := h₂.trans_le (hy i)
  rw [inv_im, normSq_apply]
  simp only [sub_re, ofReal_re, add_re, re_ofReal_mul, I_re, mul_zero, add_zero, sub_im,
    ofReal_im, add_im, im_ofReal_mul, I_im, mul_one, zero_add, zero_sub, neg_neg]
  refine le_trans (b := W / q ^ 32 * (6 * W) /
    (|E - hA.eigenvalues i| * |R - hA.eigenvalues i|)) (by gcongr) ?_
  field_simp
  nlinarith only [hc]


/-- The error of the finite count on the nonexceptional grid points. -/
@[blueprint "lem:edge-grid-count"
  (title := /-- Count accuracy on the edge grid -/)
  (statement := /-- For Hermitian $A$ assume $N\ge100$, $q\ge100$, $0<W\le1$, $W\operatorname{Im}\operatorname{tr}G(e+3iW)\le q^4$ and all eigenvalues at most $e+W$. At $|E-e|\le3W$ at distance at least $W/q^{12}$ from the spectrum, the count in \cref{def:edge-regularized-eigenvalue} has error at most $1/3$. -/)
  (proof := /-- Apply \cref{lem:regularized-window-error,lem:edge-count-tail}. The upper cutoff contributes at most $6N^{-5}$. -/)
  (latexEnv := "lemma")]
private theorem grid_count_le (hA : A.IsHermitian) (hW : 0 < W) (hw : W ≤ 1) (hq : 100 ≤ q)
    (hN : (100 : ℝ) ≤ Fintype.card n)
    (ht : W * (greenFunction A (e + (3 * W : ℝ) * I)).trace.im ≤ q ^ 4)
    (hl : ∀ i, hA.eigenvalues i ≤ e + W) {E : ℝ} (hE : |E - e| ≤ 3 * W)
    (hx : ∀ i, W / q ^ 12 ≤ |hA.eigenvalues i - E|) :
    |Fintype.card n + (regularizedCount A E (W / q ^ 32) (Fintype.card n ^ 6) -
      regularizedCount A (e + 3 * W) (W / q ^ 32) (Fintype.card n ^ 6)) -
      hA.eigenvalueCount (Set.Iic E)| ≤ 1 / 3 := by
  have hq1 : 1 ≤ q := by linarith
  have hN1 : (1 : ℝ) ≤ Fintype.card n := by linarith
  have hy (i : n) : W / q ^ 12 ≤ |e + 3 * W - hA.eigenvalues i| :=
    (div_le_self hW.le (one_le_pow₀ hq1)).trans ((by linarith [hl i] :
      W ≤ e + 3 * W - hA.eigenvalues i).trans (le_abs_self _))
  simp_rw [abs_sub_comm _ E] at hx
  have hp : 0 < W / q ^ 12 := by positivity
  have hR : |e + 3 * W - e| ≤ 3 * W := by rw [add_sub_cancel_left, abs_of_pos (by positivity)]
  have hc : hA.eigenvalueCount (Set.Iic (e + 3 * W)) = Fintype.card n := by
    rw [hA.eigenvalueCount_eq_card_filter, filter_true_of_mem (fun i _ ↦
      Set.mem_Iic.2 (by linarith [hl i])), card_univ]
  have h := hA.abs_regularizedCount_sub_sub_le (η := W / q ^ 32) (Y := Fintype.card n ^ 6)
    (by positivity) (((div_le_self hW.le (one_le_pow₀ hq1)).trans hw).trans (one_le_pow₀ hN1))
    (fun i ↦ sub_ne_zero.mp (abs_pos.mp (hp.trans_le (hx i))))
    (fun i ↦ sub_ne_zero.mp (abs_pos.mp (hp.trans_le (hy i))))
  rw [hc, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h
  refine le_trans (le_of_eq (congrArg abs (by ring))) (h.trans ?_)
  refine (add_le_add (count_tail_le hA hW hq1 ht hE hR hx hy)
    (show (Fintype.card n : ℝ) * (|e + 3 * W - E| / Fintype.card n ^ 6) ≤ 6 / 100 from ?_)).trans ?_
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h₁ : |e + 3 * W - E| ≤ 6 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hE]
    have h₂ := le_self_pow₀ hN1 (by norm_num : 5 ≠ 0)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left (hN.trans h₂) (zero_le_one.trans hN1)]
  · have hh : (100 : ℝ) ^ 4 ≤ q ^ 4 := by gcongr
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 50) (by norm_num) hh]

/-- Recovery of an eigenvalue at the right edge on the scale `S`. -/
@[blueprint "prop:edge-regularized-eigenvalue-accuracy"
  (title := /-- Accuracy of the regularized eigenvalue at the right edge -/)
  (statement := /-- Suppose $A$ is Hermitian, $N,q\ge100$, $0<W\le1$, $SW=q^2$, $W\operatorname{Im}\operatorname{tr}G(e+3iW)\le q^4$, $\lambda_0\le e+W$ and $|\lambda_k-e|\le W$. Then \cref{def:edge-regularized-eigenvalue} satisfies $S|\ell_k-\lambda_k|\le q^{-4}$. -/)
  (proof := /-- At most $6q^4$ eigenvalues lie within $3W$ by \cref{prop:eigenvalue-count-trace}. Apply \cref{lem:eigenvalue-from-count-error} with \cref{lem:edge-grid-count,lem:edge-grid-length}. -/)
  (latexEnv := "proposition")]
theorem mul_abs_edgeRegularizedEigenvalue_sub_le (hA : A.IsHermitian) (hW : 0 < W) (hw : W ≤ 1)
    (hq : 100 ≤ q) (hN : (100 : ℝ) ≤ Fintype.card n) {S : ℝ} (hs : S * W = q ^ 2)
    (ht : W * (greenFunction A (e + (3 * W : ℝ) * I)).trace.im ≤ q ^ 4)
    (hl : ∀ i, A.sortedEigenvalues i ≤ e + W) {k : Fin (Fintype.card n)}
    (hk : |A.sortedEigenvalues k - e| ≤ W) :
    S * |edgeRegularizedEigenvalue A k e W q - A.sortedEigenvalues k| ≤ (q ^ 4)⁻¹ := by
  have hq1 : 1 ≤ q := by linarith
  have hs0 : 0 < S := pos_of_mul_pos_left (hs.symm ▸ (by positivity : 0 < q ^ 2)) hW.le
  have hh : 0 < W / q ^ 32 := by positivity
  have hκ := div_le_self hW.le (one_le_pow₀ hq1 (n := 12))
  obtain ⟨h₁, h₂⟩ := edge_grid_length hW hq1
  rw [hA.sortedEigenvalues_eq] at hl hk ⊢
  unfold edgeRegularizedEigenvalue
  refine (mul_le_mul_of_nonneg_left (hA.abs_eigenvalueFromCount_sub_le k hh
    (κ := W / q ^ 12) (w := 6 * q ^ 4) (by positivity) ?_ ?_ ?_) hs0.le).trans ?_
  · obtain ⟨a, b⟩ := abs_le.mp hk
    exact ⟨by linarith, by linarith⟩
  · refine le_trans (b := (hA.eigenvalueCount (Metric.closedBall e (3 * W)) : ℝ)) ?_
      ((hA.eigenvalueCount_closedBall_le_trace e (by positivity)).trans (by linarith))
    norm_cast
    refine hA.eigenvalueCount_mono fun t ht ↦ ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · intro l hl' hx
    refine grid_count_le hA hW hw hq hN ht (fun i ↦ hl
      ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)) ?_ hx
    have h₃ : (l : ℝ) * (W / q ^ 32) ≤ ⌈2 * q ^ 32⌉₊ * (W / q ^ 32) := by gcongr
    rw [abs_le]
    constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hh.le]
  · have he : S * (W / q ^ 32 + 6 * q ^ 4 * (2 * (W / q ^ 12) + W / q ^ 32)) =
        (1 + 12 * q ^ 24 + 6 * q ^ 4) / q ^ 30 := by
      rw [show S = q ^ 2 / W from (eq_div_iff hW.ne').2 hs]
      field_simp
      ring
    rw [he, div_le_iff₀ (by positivity), show (q ^ 4)⁻¹ * q ^ 30 = q ^ 26 by field_simp]
    have h₃ : q ^ 4 ≤ q ^ 24 := pow_le_pow_right₀ hq1 (by norm_num)
    have h₄ : 100 * q ^ 24 ≤ q ^ 26 := by
      rw [show 26 = 2 + 24 by decide, pow_add]
      gcongr
      nlinarith
    linarith [one_le_pow₀ hq1 (n := 4)]

end RandomMatrix

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.Universality.EigenvalueRegularization

import Architect
import ProbLib.LinearAlgebra.Resolvent.Perturbation
import ProbLib.LinearAlgebra.Resolvent.Ward

/-!
# Green functions in the edge window

An entrywise estimate at one point above the edge controls the variation of the
compressed Green function over the entire grid, even after changing one entry.

## Main statements

* `RandomMatrix.norm_pairProj_greenFunction_sub_le` bounds the difference at two grid energies.
-/

public section

open Complex Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
variable {e W q d : ℝ}

/-- Ward's identity controls the square of an entry increment by a diagonal imaginary part. -/
@[blueprint "lem:edge-ward-increment"
  (title := /-- An entry increment in the edge window -/)
  (statement := /-- For Hermitian $A$, $W,q>0$, $\operatorname{Im}w=3W$, $\operatorname{Im}z=W/q^{32}$ and $|z-w|\le6W$, assume $\operatorname{Im}G_{jj}(w)\le q^2d$. Then $|G_{ij}(z)-G_{ij}(w)|^2\le12q^{34}d\operatorname{Im}G_{ii}(z)$. -/)
  (proof := /-- Apply \cref{lem:ward-product} to the product in the resolvent identity. -/)
  (latexEnv := "lemma")]
private theorem sq_increment_le (hA : A.IsHermitian) (hW : 0 < W) (hq : 0 < q)
    {z w : ℂ} (hz : z.im = W / q ^ 32) (hw : w.im = 3 * W) (hr : ‖z - w‖ ≤ 6 * W)
    (i j : n) (ht : (greenFunction A w j j).im ≤ q ^ 2 * d) :
    ‖greenFunction A z i j - greenFunction A w i j‖ ^ 2 ≤
      12 * (q ^ 34 * d) * (greenFunction A z i i).im := by
  have hz0 : 0 < z.im := by rw [hz]; positivity
  have hw0 : 0 < w.im := by rw [hw]; positivity
  have h₁ := hA.im_greenFunction_apply_self_pos hz0 i
  have h₂ := hA.im_greenFunction_apply_self_pos hw0 j
  rw [← Matrix.sub_apply, greenFunction_sub_greenFunction (hA.isUnit_sub_smul_one hz0.ne')
    (hA.isUnit_sub_smul_one hw0.ne'), Matrix.smul_apply, norm_smul, Matrix.mul_apply]
  have h := norm_sum_le univ (fun k : n ↦ greenFunction A z i k * greenFunction A w k j)
  simp only [norm_mul] at h
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul hr
    (h.trans (hA.sum_norm_mul_norm_greenFunction_le hz0.ne' hw0.ne' i j))
    (norm_nonneg _) (by positivity)) 2).trans ?_
  rw [mul_pow, mul_pow (√_), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hz, hw]
  refine le_trans (b := (6 * W) ^ 2 * ((greenFunction A z i i).im / (W / q ^ 32) *
    (q ^ 2 * d / (3 * W)))) (by gcongr) ?_
  apply le_of_eq
  field_simp
  ring

/-- Solve the diagonal inequality first, then bound every increment. -/
@[blueprint "lem:edge-ward-window"
  (title := /-- One point controls the whole window -/)
  (statement := /-- For Hermitian $A$ in \cref{lem:edge-ward-increment} assume $d>0$, $q\ge1$ and the diagonal bound at every index. All entry increments are at most $30q^{34}d$. -/)
  (proof := /-- The new diagonal imaginary part is bounded by the old one plus the diagonal increment. Insert this in \cref{lem:edge-ward-increment} first on the diagonal and then off it. -/)
  (latexEnv := "lemma")]
private theorem increment_le (hA : A.IsHermitian) (hW : 0 < W) (hq : 1 ≤ q) (hd : 0 < d)
    {z w : ℂ} (hz : z.im = W / q ^ 32) (hw : w.im = 3 * W) (hr : ‖z - w‖ ≤ 6 * W)
    (ht : ∀ j, (greenFunction A w j j).im ≤ q ^ 2 * d) (i j : n) :
    ‖greenFunction A z i j - greenFunction A w i j‖ ≤ 30 * (q ^ 34 * d) := by
  set t := q ^ 34 * d
  have ht0 : 0 < t := by unfold t; positivity
  have hi : (greenFunction A w i i).im ≤ t :=
    (ht i).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by norm_num)) hd.le)
  have h (j : n) := sq_increment_le hA hW (zero_lt_one.trans_le hq) hz hw hr i j (ht j)
  have hs := (le_abs_self _).trans (abs_im_le_norm (greenFunction A z i i - greenFunction A w i i))
  rw [sub_im] at hs
  have ha : (greenFunction A z i i).im ≤ 30 * t := by
    have hdiag := h i
    change _ ≤ 12 * t * _ at hdiag
    nlinarith [sq_nonneg (‖greenFunction A z i i - greenFunction A w i i‖ - 12 * t)]
  have hij := h j
  change _ ≤ 12 * t * _ at hij
  nlinarith [mul_le_mul_of_nonneg_left ha ht0.le]

/-- The change of one entry costs at most `16 q³ d` in each Green function entry. -/
@[blueprint "lem:edge-perturb-increment"
  (title := /-- Variation under an entry change -/)
  (statement := /-- For Hermitian $A$ suppose $q>0$, $8q^2d\le1$ and $|G_{ij}|\le 2q$ at $z$ with $\operatorname{Im}z>0$. Adding $\Delta_{ab}(u)$ of \cref{def:hermitian-single} with $|u|\le qd$ changes each Green entry by at most $16q^3d$. -/)
  (proof := /-- Use \cref{prop:green-perturbed-bound,lem:entry-power-bound,lem:hermitian-single-sum} in the first-order resolvent identity. -/)
  (latexEnv := "lemma")]
private theorem perturb_increment_le (hA : A.IsHermitian) (hq : 0 < q)
    (hs : 8 * q ^ 2 * d ≤ 1) {z : ℂ} (hz : 0 < z.im)
    (hG : ∀ i j, ‖greenFunction A z i j‖ ≤ 2 * q) (a b : n) {u : ℂ} (hu : ‖u‖ ≤ q * d)
    (i j : n) :
    ‖greenFunction (A + hermitianSingle a b u) z i j - greenFunction A z i j‖ ≤
      16 * q ^ 3 * d := by
  have h₁ := hA.isUnit_sub_smul_one hz.ne'
  have h₂ := (hA.add (isHermitian_hermitianSingle a b u)).isUnit_sub_smul_one hz.ne'
  have hv := (sum_norm_hermitianSingle_le a b u).trans (mul_le_mul_of_nonneg_left hu zero_le_two)
  have hG' (i j : n) : ‖greenFunction (A + hermitianSingle a b u) z i j‖ ≤ 4 * q := by
    refine (norm_greenFunction_add_apply_le h₁ h₂ hG hv (by linarith) i j).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hs hq.le]
  have h := congrFun₂ (greenFunction_add_eq_sum_add h₁ h₂ 1) i j
  rw [sum_range_one, pow_zero, one_mul, Matrix.add_apply] at h
  rw [h, add_sub_cancel_left]
  exact (norm_neg_mul_pow_mul_apply_le hG hG' hv 1 i j).trans_eq (by ring)

/-- A perturbed Green function stays close to the unperturbed one at the reference point. -/
@[blueprint "lem:edge-perturb-window"
  (title := /-- Perturbed Green function in the window -/)
  (statement := /-- Let $A$ be Hermitian, $W,d>0$, $q\ge100$, $q^{40}d\le1$. Assume $|G_{ij}(e+3iW)|\le q$ and $\operatorname{Im}G_{ii}(e+3iW)\le q^2d$. At $|E-e|\le3W$, height $W/q^{32}$, after adding $\Delta_{ab}(u)$ of \cref{def:hermitian-single} with $|u|\le qd$, entries differ from the original reference entries by at most $46q^{34}d$. -/)
  (proof := /-- Combine \cref{lem:edge-ward-window,lem:edge-perturb-increment}. -/)
  (latexEnv := "lemma")]
private theorem window_le (hA : A.IsHermitian) (hW : 0 < W) (hq : 100 ≤ q) (hd : 0 < d)
    (hs : q ^ 40 * d ≤ 1)
    (hg : ∀ i j, ‖greenFunction A (e + (3 * W : ℝ) * I) i j‖ ≤ q)
    (ht : ∀ i, (greenFunction A (e + (3 * W : ℝ) * I) i i).im ≤ q ^ 2 * d)
    (a b : n) {u : ℂ} (hu : ‖u‖ ≤ q * d) {E : ℝ} (hE : |E - e| ≤ 3 * W) (i j : n) :
    ‖greenFunction (A + hermitianSingle a b u) (E + (W / q ^ 32 : ℝ) * I) i j -
      greenFunction A (e + (3 * W : ℝ) * I) i j‖ ≤ 46 * (q ^ 34 * d) := by
  have hq1 : 1 ≤ q := by linarith
  have h₁ : q ^ 34 * d ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1 (by norm_num)) hd.le).trans hs
  have h₂ : 8 * q ^ 2 * d ≤ 1 := by
    refine le_trans ?_ hs
    have h₃ : 8 * q ^ 2 ≤ q ^ 3 := by nlinarith [sq_nonneg q]
    exact mul_le_mul_of_nonneg_right (h₃.trans (pow_le_pow_right₀ hq1 (by norm_num))) hd.le
  let z := (E : ℂ) + (W / q ^ 32 : ℝ) * I
  let w := (e : ℂ) + (3 * W : ℝ) * I
  have hz : z.im = W / q ^ 32 := by simp only [z, add_im, ofReal_im, zero_add,
    im_ofReal_mul, I_im, mul_one]
  have hw : w.im = 3 * W := by simp [w]
  have hr : ‖z - w‖ ≤ 6 * W := by
    rw [show z - w = ((E - e : ℝ) : ℂ) + ((W / q ^ 32 - 3 * W : ℝ) : ℂ) * I by
      unfold z w; push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have h := div_le_self hW.le (one_le_pow₀ hq1 (n := 32))
    rw [abs_of_nonpos (by linarith : W / q ^ 32 - 3 * W ≤ 0)]
    linarith [show 0 < W / q ^ 32 by positivity]
  have hinc := increment_le hA hW hq1 hd hz hw hr ht
  have hG (i j : n) : ‖greenFunction A z i j‖ ≤ 2 * q := by
    linarith [norm_sub_norm_le (greenFunction A z i j) (greenFunction A w i j),
      hinc i j, hg i j]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (greenFunction A z i j) _).trans ((add_le_add
    (perturb_increment_le hA (by linarith) h₂ (by rw [hz]; positivity) hG a b hu i j)
    (hinc i j)).trans ?_)
  linarith [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1 (by norm_num : 3 ≤ 34)) hd.le]

/-- The two compressed resolvents in the count difference stay close after an entry change. -/
@[blueprint "prop:edge-compressed-difference"
  (title := /-- Resolvent difference on the perturbed pair -/)
  (statement := /-- For Hermitian $A$ with $W,d>0$, $q\ge100$, $q^{40}d\le1$ and the reference bounds of \cref{lem:edge-perturb-window}, add $\Delta_{ab}(u)$ of \cref{def:hermitian-single} with $|u|\le qd$. At height $W/q^{32}$ and $|E-e|,|R-e|\le3W$ the compressions to the changed pair have norm at most $4q$ and differ by at most $184q^{34}d$. -/)
  (proof := /-- Subtract the common reference at height $3W$ by \cref{lem:edge-perturb-window} and apply \cref{lem:entry-pair-compression}. -/)
  (latexEnv := "proposition")]
theorem norm_pairProj_greenFunction_sub_le (hA : A.IsHermitian) (hW : 0 < W)
    (hq : 100 ≤ q) (hd : 0 < d) (hs : q ^ 40 * d ≤ 1)
    (hg : ∀ i j, ‖greenFunction A (e + (3 * W : ℝ) * I) i j‖ ≤ q)
    (ht : ∀ i, (greenFunction A (e + (3 * W : ℝ) * I) i i).im ≤ q ^ 2 * d)
    (a b : n) {u : ℂ} (hu : ‖u‖ ≤ q * d) {E R : ℝ}
    (hE : |E - e| ≤ 3 * W) (hR : |R - e| ≤ 3 * W) :
    let P := pairProj a b
    let G := fun x : ℝ ↦ greenFunction (A + hermitianSingle a b u) (x + (W / q ^ 32 : ℝ) * I)
    ‖P * G E * P‖ ≤ 4 * q ∧ ‖P * G R * P‖ ≤ 4 * q ∧
      ‖P * G E * P - P * G R * P‖ ≤ 184 * (q ^ 34 * d) := by
  intro P G
  let B := greenFunction A (e + (3 * W : ℝ) * I)
  have hq1 : 1 ≤ q := by linarith
  have h₁ : q ^ 34 * d ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1 (by norm_num)) hd.le).trans hs
  have h {x : ℝ} (hx : |x - e| ≤ 3 * W) :
      ‖P * G x * P - P * B * P‖ ≤ 2 * (46 * (q ^ 34 * d)) := by
    rw [← sub_mul, ← mul_sub]
    exact norm_pairProj_mul_mul_le a b (by positivity) fun i j ↦
      window_le hA hW hq hd hs hg ht a b hu hx i j
  have hb : ‖P * B * P‖ ≤ 2 * q := norm_pairProj_mul_mul_le a b (by positivity) hg
  have hn {x : ℝ} (hx : |x - e| ≤ 3 * W) : ‖P * G x * P‖ ≤ 4 * q := by
    linarith [norm_sub_norm_le (P * G x * P) (P * B * P), h hx]
  refine ⟨hn hE, hn hR, (norm_sub_le_norm_sub_add_norm_sub _ (P * B * P) _).trans ?_⟩
  rw [norm_sub_rev (P * B * P)]
  linarith [h hE, h hR]


end RandomMatrix

end

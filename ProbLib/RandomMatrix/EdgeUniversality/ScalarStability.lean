/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import ProbLib.RandomMatrix.EdgeUniversality.Defs

import Architect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Scalar stability at a regular critical point

The linear term in the scalar equation vanishes at the critical point. Dividing the remaining
quadratic by the displacement gives a sign condition on its direction. In this sector the
real part minus the imaginary part of each reciprocal is positive. The third moment at the
saddle then bounds the sum from below.

## Main statements

* `RandomMatrix.IsRegularSaddle.norm_shift_le` bounds the shift by a multiple of `t √η`.

## Tags

regular edge, scalar equation, stability
-/

public section

open Finset

namespace RandomMatrix.IsRegularSaddle

variable {N : ℕ} {V : Fin N → ℝ} {A t ξ E η : ℝ} {h w : ℂ}

/-! ### Direction of the shift -/

/-- The critical point and value cancel the constant and linear terms of the equation. -/
@[blueprint "lem:saddle-quadratic"
  (title := /-- Quadratic equation for the shift -/)
  (statement := /-- At a regular saddle, \cref{def:regular-saddle}, write $d_i=\xi-V_i$. For $\Im h>0$, $h+\xi-E+\frac tN\sum_i(d_i+h)^{-1}=h^2\frac tN\sum_i d_i^{-2}(d_i+h)^{-1}$. -/)
  (proof := /-- Substitute the two identities of \cref{def:edge-saddle} and expand each reciprocal exactly to second order. -/)
  (latexEnv := "lemma")]
private theorem shift_eq_sq_mul (hs : IsRegularSaddle V t ξ E A) (hh : 0 < h.im) :
    h + ξ - E + ((t / N : ℝ) : ℂ) * ∑ k, (((ξ - V k : ℝ) : ℂ) + h)⁻¹ =
      h ^ 2 * (((t / N : ℝ) : ℂ) * ∑ k,
        ((1 / (ξ - V k) ^ 2 : ℝ) : ℂ) * (((ξ - V k : ℝ) : ℂ) + h)⁻¹) := by
  have hc := congrArg Complex.ofReal hs.critical
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_one] at hc
  rw [hs.value, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum,
    add_comm (ξ : ℂ), add_sub_add_right_eq_sub]
  conv_lhs => lhs; lhs; rw [← mul_one h, ← hc]
  rw [mul_left_comm h, mul_left_comm (h ^ 2), ← mul_sub, ← mul_add]
  congr 1
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  have hd : ((ξ - V k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr (hs.lt k)).ne'
  have hp : ((ξ - V k : ℝ) : ℂ) + h ≠ 0 :=
    mt (congrArg Complex.im) (by simpa using hh.ne')
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow]
  field_simp
  ring

/-- If the residual is close to the positive imaginary axis, the shift lies in a sector. -/
@[blueprint "lem:saddle-sector"
  (title := /-- Direction of the shift -/)
  (statement := /-- Suppose $\eta,\Im h>0$, $|w-i\eta|\le\eta/2$ and $\Im(w/h)\ge0$. Then $\Re h+\Im h\ge0$. -/)
  (proof := /-- We have $\Im w>0$ and $\Re w\ge-\Im w$. Multiply the quotient inequality by $|h|^2$. -/)
  (latexEnv := "lemma")]
private theorem re_add_im_nonneg (hη : 0 < η) (hh : 0 < h.im)
    (hw : ‖w - η * Complex.I‖ ≤ η / 2) (hq : 0 ≤ (w / h).im) :
    0 ≤ h.re + h.im := by
  have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans hw)).1
  have hi := (abs_le.mp ((Complex.abs_im_le_norm _).trans hw)).1
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one] at hr hi
  rw [Complex.div_im, ← sub_div, Complex.normSq_eq_norm_sq] at hq
  have hn : h ≠ 0 := by rintro rfl; simp at hh
  rw [le_div_iff₀ (by positivity : 0 < ‖h‖ ^ 2), zero_mul] at hq
  apply nonneg_of_mul_nonneg_right _ (show 0 < w.im by linarith)
  nlinarith [mul_nonneg (show 0 ≤ w.re + w.im by linarith) hh.le]

/-- Each summand after dividing the quadratic equation by the shift has positive imaginary part. -/
@[blueprint "lem:saddle-quotient"
  (title := /-- Sign of the quotient -/)
  (statement := /-- For $d_i>0$ and $\Im h>0$, the imaginary part of $h\sum_i d_i^{-2}(d_i+h)^{-1}$ is nonnegative. -/)
  (proof := /-- Each factor $h/(d_i+h)$ has imaginary part $d_i\Im h/|d_i+h|^2$. -/)
  (latexEnv := "lemma")]
private theorem im_mul_sum_nonneg {d : Fin N → ℝ} (hd : ∀ k, 0 < d k) (hh : 0 < h.im) :
    0 ≤ (h * ∑ k, ((1 / d k ^ 2 : ℝ) : ℂ) * ((d k : ℂ) + h)⁻¹).im := by
  rw [mul_sum, Complex.im_sum]
  refine sum_nonneg fun k _ ↦ ?_
  rw [mul_left_comm, Complex.im_ofReal_mul, ← div_eq_mul_inv, Complex.div_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, zero_add, ← sub_div,
    show h.im * (d k + h.re) - h.re * h.im = h.im * d k by ring,
    Complex.normSq_eq_norm_sq]
  have := hd k
  positivity

/-! ### Size of the quadratic coefficient -/

/-- In the sector, the real part minus the imaginary part controls each reciprocal. -/
@[blueprint "lem:saddle-reciprocal"
  (title := /-- Projection of one reciprocal -/)
  (statement := /-- Suppose $\Im h>0$, $\Re h+\Im h\ge0$, $d>0$ and $|h|+d\le Rd$. Then $d^{-3}\le R^2(\Re-\Im)(d^{-2}/(d+h))$. -/)
  (proof := /-- The numerator of the projection of $(d+h)^{-1}$ is at least $d$, and the denominator is at most $(Rd)^2$. -/)
  (latexEnv := "lemma")]
private theorem inv_cube_le_projection {d R : ℝ} (hd : 0 < d) (hh : 0 < h.im)
    (hdir : 0 ≤ h.re + h.im) (hR : d + ‖h‖ ≤ R * d) :
    let b := ((1 / d ^ 2 : ℝ) : ℂ) * ((d : ℂ) + h)⁻¹
    1 / d ^ 3 ≤ R ^ 2 * (b.re - b.im) := by
  have hn : (d : ℂ) + h ≠ 0 := mt (congrArg Complex.im) (by simpa using hh.ne')
  have hbound : ‖(d : ℂ) + h‖ ≤ R * d := (norm_add_le _ _).trans (by
    rw [Complex.norm_real, Real.norm_of_nonneg hd.le]
    exact hR)
  dsimp only
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← mul_sub, Complex.inv_re, Complex.inv_im,
    ← sub_div, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.normSq_eq_norm_sq]
  field_simp
  calc
    _ ≤ (R * d) ^ 2 := by gcongr
    _ = R ^ 2 * d * d := by ring
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left hdir (show 0 ≤ R ^ 2 * d by positivity)
      linarith

/-- Sum the projected reciprocals and use the third moment at the saddle. -/
@[blueprint "lem:saddle-coefficient"
  (title := /-- Lower bound for the quadratic coefficient -/)
  (statement := /-- At a regular saddle with $A,t>0$, let $B=\frac tN\sum_i d_i^{-2}/(d_i+h)$, $d_i=\xi-V_i$. If $\Im h>0$ and $\Re h+\Im h\ge0$, then $1/A\le 2t^2(1+A|h|/t^2)^2|B|$. -/)
  (proof := /-- The gap in \cref{def:regular-saddle} gives $d_i+|h|\le (1+A|h|/t^2)d_i$. Sum \cref{lem:saddle-reciprocal} and use the third moment bound. -/)
  (latexEnv := "lemma")]
private theorem le_norm_coefficient (hs : IsRegularSaddle V t ξ E A) (ht : 0 < t) (hA : 0 < A)
    (hh : 0 < h.im) (hdir : 0 ≤ h.re + h.im) :
    1 / A ≤ t ^ 2 * (1 + A * ‖h‖ / t ^ 2) ^ 2 *
      (2 * ‖((t / N : ℝ) : ℂ) * ∑ k,
        ((1 / (ξ - V k) ^ 2 : ℝ) : ℂ) * (((ξ - V k : ℝ) : ℂ) + h)⁻¹‖) := by
  let R := 1 + A * ‖h‖ / t ^ 2
  let b := fun k ↦ ((1 / (ξ - V k) ^ 2 : ℝ) : ℂ) * (((ξ - V k : ℝ) : ℂ) + h)⁻¹
  let B := ((t / N : ℝ) : ℂ) * ∑ k, b k
  have hsum : ∑ k, 1 / (ξ - V k) ^ 3 ≤ ∑ k, R ^ 2 * ((b k).re - (b k).im) := by
    refine sum_le_sum fun k _ ↦ inv_cube_le_projection (sub_pos.mpr (hs.lt k)) hh hdir ?_
    unfold R
    rw [add_mul, one_mul]
    gcongr
    calc
      ‖h‖ = A * ‖h‖ / t ^ 2 * (t ^ 2 / A) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hs.gap k) (by positivity)
  refine hs.third.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_)
  calc
    _ = t ^ 2 * R ^ 2 * (B.re - B.im) := by
      rw [← mul_sum, sum_sub_distrib]
      simp only [B, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.re_sum, Complex.im_sum]
      ring
    _ ≤ t ^ 2 * R ^ 2 * (2 * ‖B‖) := by
      gcongr
      linarith [B.re_le_norm, (abs_le.mp B.abs_im_le_norm).1]

/-- Absorb the part of the reciprocal bound proportional to the shift. -/
@[blueprint "lem:saddle-absorb"
  (title := /-- Absorption at small heights -/)
  (statement := /-- Let $A\ge1$, $t,\eta>0$, $4A^2\sqrt\eta\le t$, and $x\ge0$. If $x^2/A\le 4t^2(1+Ax/t^2)^2\eta$, then $x\le4At\sqrt\eta$. -/)
  (proof := /-- Use $A\le A^2$ before taking square roots. The term $2A^2\sqrt\eta\,x/t$ is at most $x/2$. -/)
  (latexEnv := "lemma")]
private theorem shift_le_of_sq_le {x : ℝ} (hx : 0 ≤ x) (hA : 1 ≤ A) (ht : 0 < t)
    (hη : 0 < η) (hsmall : 4 * A ^ 2 * √η ≤ t)
    (hsq : x ^ 2 / A ≤ 4 * t ^ 2 * (1 + A * x / t ^ 2) ^ 2 * η) :
    x ≤ 4 * A * t * √η := by
  have hA₀ : 0 < A := by linarith
  have h : x ≤ 2 * A * t * (1 + A * x / t ^ 2) * √η := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hη.le]
    calc
      x ^ 2 ≤ A ^ 2 * (x ^ 2 / A) := by
        rw [sq A, mul_assoc, mul_div_cancel₀ _ hA₀.ne']
        exact le_mul_of_one_le_left (sq_nonneg _) hA
      _ ≤ _ := (mul_le_mul_of_nonneg_left hsq (sq_nonneg A)).trans_eq (by ring)
  have hlin : 2 * A * t * (1 + A * x / t ^ 2) * √η =
      2 * A * t * √η + (4 * A ^ 2 * √η / t) * (x / 2) := by field_simp; ring
  rw [hlin] at h
  linarith [mul_le_mul_of_nonneg_right ((div_le_one ht).mpr hsmall) (show 0 ≤ x / 2 by positivity)]

/-- **Scalar stability at a regular saddle.** A perturbation of size at most half the height
gives a displacement of order `t √η` in the upper half-plane. -/
@[blueprint "thm:saddle-stability"
  (title := /-- Scalar stability at a regular saddle -/)
  (statement := /-- At a regular saddle of \cref{def:regular-saddle} with $A\ge1$, $t,\eta>0$, $4A^2\sqrt\eta\le t$, write $d_i=\xi-V_i$. If $\Im h>0$ and $|h+\xi-E+\frac tN\sum_i(d_i+h)^{-1}-i\eta|\le\eta/2$, then $|h|\le4At\sqrt\eta$. -/)
  (proof := /-- Write $w=h^2B$ by \cref{lem:saddle-quadratic}. By \cref{lem:saddle-quotient,lem:saddle-sector} we have $\Re h+\Im h\ge0$. Multiply \cref{lem:saddle-coefficient} by $|h|^2$, use $|w|\le2\eta$ and apply \cref{lem:saddle-absorb}. -/)
  (latexEnv := "theorem")]
theorem norm_shift_le (hs : IsRegularSaddle V t ξ E A) (hA : 1 ≤ A) (ht : 0 < t)
    (hη : 0 < η) (hsmall : 4 * A ^ 2 * √η ≤ t) (hh : 0 < h.im)
    (herr : ‖h + ξ - E + ((t / N : ℝ) : ℂ) * ∑ k, (((ξ - V k : ℝ) : ℂ) + h)⁻¹ -
      η * Complex.I‖ ≤ η / 2) :
    ‖h‖ ≤ 4 * A * t * √η := by
  let B := ((t / N : ℝ) : ℂ) * ∑ k,
    ((1 / (ξ - V k) ^ 2 : ℝ) : ℂ) * (((ξ - V k : ℝ) : ℂ) + h)⁻¹
  rw [hs.shift_eq_sq_mul hh] at herr
  have hq : 0 ≤ (h ^ 2 * B / h).im := by
    have hn : h ≠ 0 := by rintro rfl; simp at hh
    rw [sq, mul_assoc, mul_div_cancel_left₀ _ hn]
    unfold B
    rw [mul_left_comm, Complex.im_ofReal_mul]
    exact mul_nonneg (by positivity) (im_mul_sum_nonneg (fun k ↦ sub_pos.mpr (hs.lt k)) hh)
  have hdir := re_add_im_nonneg hη hh herr hq
  have hw : ‖h‖ ^ 2 * ‖B‖ ≤ 2 * η := by
    rw [← norm_pow, ← norm_mul]
    refine (norm_le_norm_sub_add _ (η * Complex.I)).trans ?_
    rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hη.le]
    change ‖h ^ 2 * B - η * Complex.I‖ ≤ _ at herr
    linarith
  apply shift_le_of_sq_le (norm_nonneg _) hA ht hη hsmall
  let R := 1 + A * ‖h‖ / t ^ 2
  calc
    _ = ‖h‖ ^ 2 * (1 / A) := by ring
    _ ≤ ‖h‖ ^ 2 * (t ^ 2 * R ^ 2 * (2 * ‖B‖)) :=
      mul_le_mul_of_nonneg_left (hs.le_norm_coefficient ht (by linarith) hh hdir) (sq_nonneg _)
    _ = 2 * t ^ 2 * R ^ 2 * (‖h‖ ^ 2 * ‖B‖) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by unfold R; ring)

end RandomMatrix.IsRegularSaddle

end

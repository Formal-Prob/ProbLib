/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.Spectral.EmpiricalMeasure

import Architect
import ProbLib.Analysis.Stieltjes.Basic
import ProbLib.LinearAlgebra.Resolvent.Ward

/-!
# The self-consistent equation of a deformed Gaussian matrix

Let `H = diagonal V + √t W` with a Gaussian matrix `W`, and let `g` be the normalized trace of its Green
function `G`. Then `G` is close to the diagonal matrix `M = (V - z - t g)⁻¹`. This file defines `M` and
the error `⟨B M⟩ - ⟨B G⟩`, and proves the bounds that hold for every Hermitian matrix `H`.

## Main definitions

* `RandomMatrix.deformedDiag`: the diagonal entries of `(V - z - t m)⁻¹`.
* `RandomMatrix.deformedError`: the error, tested against a diagonal matrix.

## Main statements

* `RandomMatrix.mul_average_norm_sq_le`: the second moment of `M`.

## Tags

random matrix, Green function, deformed semicircle law
-/

@[expose] public section

open Matrix

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- The diagonal matrix, as a function on the index set, that approximates the Green function of
`diagonal V + √t W` with a Gaussian matrix `W`, if `m` approximates the normalized trace. An entry
with vanishing denominator is `0`; this does not happen if `0 < z.im` and `0 ≤ t * m.im`. -/
@[blueprint "def:deformed-diagonal"
  (title := /-- Deterministic approximation of the deformed Green function -/)
  (statement := /-- For $V\in\mathbb R^n$, $t\in\mathbb R$ and $z,m\in\mathbb C$, $M_a(m)=(V_a-z-tm)^{-1}$. -/)]
noncomputable def deformedDiag (V : n → ℝ) (t : ℝ) (z m : ℂ) (a : n) : ℂ :=
  (V a - z - t * m)⁻¹

/-- The error in the self-consistent equation of the Green function `G` of `H`, tested against the
diagonal matrix `B`: the average of `B a * (M a - G a a)`, where `M = (V - z - t g)⁻¹` is formed with
the normalized trace `g` of `G` itself. -/
@[blueprint "def:deformed-error"
  (title := /-- Error in the self-consistent equation -/)
  (statement := /-- For $V\in\mathbb R^n$, $B\in\mathbb C^n$ and an $N\times N$ matrix $H$ with Green function $G$ and $g$ as in \cref{def:green-trace}, $P_B=\frac1N\sum_aB_a\big(M_a(g)-G_{aa}\big)$, with $M_a$ from \cref{def:deformed-diagonal}. -/)]
noncomputable def deformedError (V : n → ℝ) (t : ℝ) (z : ℂ) (B : n → ℂ) (H : Matrix n n ℂ) : ℂ :=
  (Fintype.card n : ℂ)⁻¹ *
    ∑ a, B a * (deformedDiag V t z (greenTrace H z) a - greenFunction H z a a)

variable {V : n → ℝ} {t : ℝ} {z m : ℂ} {B : n → ℂ} {H A : Matrix n n ℂ}

/-! ### Deterministic bounds -/

/-- The imaginary part of the trace in terms of the normalized trace. -/
-- leanbrowse: supporting = trace and normalized trace
@[blueprint "lem:green-trace-unnormalized"
  (title := /-- Trace and normalized trace -/)
  (statement := /-- $\operatorname{Im}\operatorname{tr}G=N\operatorname{Im}g$, with $g$ from \cref{def:green-trace}. For $N=0$ both sides vanish. -/)
  (proof := /-- The definition. -/)
  (latexEnv := "lemma")]
theorem im_trace_greenFunction (H : Matrix n n ℂ) (z : ℂ) :
    (greenFunction H z).trace.im = Fintype.card n * (greenTrace H z).im := by
  cases isEmpty_or_nonempty n
  · simp [trace]
  rw [greenTrace, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- The imaginary part of the normalized trace. -/
-- leanbrowse: supporting = imaginary part of the normalized trace
@[blueprint "lem:green-trace-im"
  (title := /-- Imaginary part of the normalized trace -/)
  (statement := /-- $\operatorname{Im}g=\frac1N\sum_a\operatorname{Im}G_{aa}$, with $g$ from \cref{def:green-trace}. -/)
  (proof := /-- The trace is additive. -/)
  (latexEnv := "lemma")]
theorem im_greenTrace (H : Matrix n n ℂ) (z : ℂ) :
    (greenTrace H z).im = (Fintype.card n : ℝ)⁻¹ * ∑ a, (greenFunction H z a a).im := by
  rw [greenTrace, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul,
    trace, Complex.im_sum]
  rfl

/-- The normalized trace maps the upper half-plane into itself. -/
-- leanbrowse: supporting = positivity of the imaginary part
@[blueprint "lem:green-trace-im-pos"
  (title := /-- The normalised trace of the Green function has positive imaginary part -/)
  (statement := /-- If $H$ is Hermitian, $N\ge1$ and $\operatorname{Im}z>0$, then $\operatorname{Im}g>0$, with $g$ from \cref{def:green-trace}. -/)
  (proof := /-- \cref{lem:green-trace-im} and the positivity of $\operatorname{Im}G_{aa}$. -/)
  (latexEnv := "lemma")]
theorem im_greenTrace_pos [Nonempty n] (hH : H.IsHermitian) (hz : 0 < z.im) :
    0 < (greenTrace H z).im := by
  rw [im_greenTrace]
  have : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have := Finset.sum_pos (fun a (_ : a ∈ Finset.univ) ↦ hH.im_greenFunction_apply_self_pos hz a)
    Finset.univ_nonempty
  positivity

omit [Fintype n] [DecidableEq n] in
/-- The deterministic approximation is the Stieltjes kernel at the point `z + t m`. -/
-- leanbrowse: supporting = the approximation as a kernel
@[blueprint "lem:deformed-diagonal-kernel"
  (title := /-- The approximation as a kernel -/)
  (statement := /-- $M_a(m)=(V_a-(z+tm))^{-1}$, with $M$ from \cref{def:deformed-diagonal}. -/)
  (proof := /-- The definition, and \cref{lem:stieltjes-kernel}. -/)
  (latexEnv := "lemma")]
theorem deformedDiag_eq_resolvent (V : n → ℝ) (t : ℝ) (z m : ℂ) (a : n) :
    deformedDiag V t z m a = resolvent (z + t * m) (V a) := by
  rw [Complex.resolvent_real_eq_inv, deformedDiag, sub_sub]

omit [Fintype n] [DecidableEq n] in
/-- The imaginary part of `deformedDiag` is a Poisson kernel. -/
-- leanbrowse: supporting = the imaginary part is a poisson kernel
@[blueprint "lem:deformed-poisson"
  (title := /-- The imaginary part is a Poisson kernel -/)
  (statement := /-- With $x=\operatorname{Re}z+t\operatorname{Re}g$ and $y=\operatorname{Im}z+t\operatorname{Im}g$, $\operatorname{Im}M_a(g)=\frac y{(V_a-x)^2+y^2}$, with $M$ from \cref{def:deformed-diagonal}. -/)
  (proof := /-- \cref{lem:deformed-diagonal-kernel,lem:stieltjes-kernel-im}. -/)
  (latexEnv := "lemma")]
theorem im_deformedDiag_eq_poisson (V : n → ℝ) (t : ℝ) (z g : ℂ) (a : n) :
    (deformedDiag V t z g a).im = (z.im + t * g.im) /
      ((V a - (z.re + t * g.re)) ^ 2 + (z.im + t * g.im) ^ 2) := by
  rw [deformedDiag_eq_resolvent, Complex.im_resolvent_real]
  simp

omit [Fintype n] [DecidableEq n] in
/-- The imaginary part of `deformedDiag` in terms of its absolute value. -/
-- leanbrowse: supporting = imaginary part of the deterministic approximation
@[blueprint "lem:deformed-diagonal-im"
  (title := /-- Imaginary part of the deterministic approximation -/)
  (statement := /-- $\operatorname{Im}M_a(m)=(\operatorname{Im}z+t\operatorname{Im}m)|M_a(m)|^2$, with $M$ from \cref{def:deformed-diagonal}. -/)
  (proof := /-- The imaginary part of an inverse. -/)
  (latexEnv := "lemma")]
theorem im_deformedDiag (V : n → ℝ) (t : ℝ) (z m : ℂ) (a : n) :
    (deformedDiag V t z m a).im = (z.im + t * m.im) * ‖deformedDiag V t z m a‖ ^ 2 := by
  rw [deformedDiag, Complex.inv_im, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul]
  ring

omit [Fintype n] [DecidableEq n] in
/-- The trivial bound for `deformedDiag`. -/
-- leanbrowse: supporting = size of the deterministic approximation
@[blueprint "lem:deformed-diagonal-norm"
  (title := /-- Size of the deterministic approximation -/)
  (statement := /-- If $b=\operatorname{Im}z+t\operatorname{Im}m>0$, then $|M_a(m)|\le1/b$, with $M$ from \cref{def:deformed-diagonal}. -/)
  (proof := /-- \cref{lem:deformed-diagonal-kernel,lem:stieltjes-kernel-bound}. -/)
  (latexEnv := "lemma")]
theorem norm_deformedDiag_le (V : n → ℝ) (a : n) (h : 0 < z.im + t * m.im) :
    ‖deformedDiag V t z m a‖ ≤ (z.im + t * m.im)⁻¹ := by
  have e : (z + t * m).im = z.im + t * m.im := by simp
  rw [deformedDiag_eq_resolvent]
  exact (Complex.norm_resolvent_real_le (by rw [e]; exact h.ne') _).trans_eq
    (by rw [e, abs_of_pos h])

omit [Fintype n] [DecidableEq n] in
/-- The size of `deformedDiag` in terms of `t`, for `m` away from the real axis. -/
-- leanbrowse: supporting = size of the deterministic approximation, in terms of the time
@[blueprint "lem:deformed-diagonal-time"
  (title := /-- Size of the deterministic approximation, in terms of $t$ -/)
  (statement := /-- If $\operatorname{Im}z>0$, $t>0$ and $\operatorname{Im}m\ge c>0$, then $|M_a(m)|\le\frac1{ct}$, with $M$ from \cref{def:deformed-diagonal}. -/)
  (proof := /-- \cref{lem:deformed-diagonal-norm}. -/)
  (latexEnv := "lemma")]
theorem norm_deformedDiag_le_one_div (V : n → ℝ) (a : n) {c : ℝ} (hz : 0 < z.im) (ht : 0 < t)
    (hc : 0 < c) (hmc : c ≤ m.im) : ‖deformedDiag V t z m a‖ ≤ 1 / (c * t) := by
  have hm : 0 < m.im := hc.trans_le hmc
  refine (norm_deformedDiag_le V a (by positivity)).trans ?_
  rw [one_div]
  gcongr
  nlinarith

omit [Fintype n] [DecidableEq n] in
/-- The denominators of the deterministic approximation do not vanish. -/
-- leanbrowse: supporting = nonzero denominators
@[blueprint "lem:deformed-denominator"
  (title := /-- Nonzero denominators -/)
  (statement := /-- If $\operatorname{Im}(z+tm)>0$, then $V_a-z-tm\ne0$ for $V_a\in\mathbb R$. -/)
  (proof := /-- The imaginary part is not zero. -/)
  (latexEnv := "lemma")]
theorem sub_sub_mul_ne_zero (h : 0 < z.im + t * m.im) (v : ℝ) : (v : ℂ) - z - t * m ≠ 0 := by
  intro h'
  have := congrArg Complex.im h'
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.zero_im] at this
  linarith

omit [Fintype n] [DecidableEq n] in
/-- The difference of two deterministic approximations. -/
-- leanbrowse: supporting = difference of deterministic approximations
@[blueprint "lem:deformed-diagonal-sub"
  (title := /-- Difference of deterministic approximations -/)
  (statement := /-- Let $\operatorname{Im}(z+tm)$ and $\operatorname{Im}(w+tg)$ be positive, and let $M$, $M'$ be as in \cref{def:deformed-diagonal} at $(z,m)$ and $(w,g)$. Then $M'_a-M_a=(w-z+t(g-m))M_aM'_a$. -/)
  (proof := /-- Subtract the fractions; the denominators do not vanish by \cref{lem:deformed-denominator}. -/)
  (latexEnv := "lemma")]
theorem deformedDiag_sub_deformedDiag {w g : ℂ} (hm : 0 < z.im + t * m.im)
    (hg : 0 < w.im + t * g.im) (a : n) :
    deformedDiag V t w g a - deformedDiag V t z m a =
      (w - z + t * (g - m)) * (deformedDiag V t z m a * deformedDiag V t w g a) := by
  simp only [deformedDiag]
  field_simp [sub_sub_mul_ne_zero hm (V a), sub_sub_mul_ne_zero hg (V a)]
  ring

omit [DecidableEq n] in
/-- The imaginary part of the average of `deformedDiag`. -/
-- leanbrowse: supporting = imaginary part of the average
@[blueprint "lem:deformed-average-im"
  (title := /-- Imaginary part of the average -/)
  (statement := /-- $\operatorname{Im}\frac1N\sum_aM_a(g)=(\operatorname{Im}z+t\operatorname{Im}g)\frac1N\sum_a|M_a(g)|^2$, with $M$ from \cref{def:deformed-diagonal}. -/)
  (proof := /-- Average \cref{lem:deformed-diagonal-im}. -/)
  (latexEnv := "lemma")]
theorem im_average_deformedDiag (V : n → ℝ) (t : ℝ) (z g : ℂ) :
    ((Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z g a).im =
      (z.im + t * g.im) * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖deformedDiag V t z g a‖ ^ 2) := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum]
  simp only [im_deformedDiag, ← Finset.mul_sum]
  ring

omit [DecidableEq n] in
/-- If `g` solves the equation up to the error `p`, then `t ⟨|M|²⟩ ≤ 1 + t |p| / Im z`. -/
-- leanbrowse: supporting = second moment for an approximate solution
@[blueprint "lem:deformed-average-sq"
  (title := /-- Second moment for an approximate solution -/)
  (statement := /-- Let $\operatorname{Im}z>0$, $t\ge0$, $\operatorname{Im}g>0$, $y=\operatorname{Im}z+t\operatorname{Im}g$ and $p=\frac1N\sum_aM_a(g)-g$. Then $\frac tN\sum_a|M_a(g)|^2\le\frac{t\operatorname{Im}g}y+\frac{t|p|}y$, with $M$ from \cref{def:deformed-diagonal}. -/)
  (proof := /-- \cref{lem:deformed-average-im}. -/)
  (latexEnv := "lemma")]
theorem mul_average_norm_sq_le {g : ℂ} (hz : 0 < z.im) (ht : 0 ≤ t) (hg : 0 < g.im) :
    t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖deformedDiag V t z g a‖ ^ 2) ≤ t * g.im /
      (z.im + t * g.im) + t * ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z g a - g‖ /
        (z.im + t * g.im) := by
  have hb : 0 < z.im + t * g.im := by positivity
  have h := Complex.abs_im_le_norm ((Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z g a - g)
  rw [Complex.sub_im, im_average_deformedDiag] at h
  rw [← add_div, le_div_iff₀ hb, ← mul_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ht
  linarith [(le_abs_self _).trans h]

/-- The error with `B = 1` is the error of the normalized trace in its equation. -/
-- leanbrowse: supporting = error for the constant weight
@[blueprint "lem:deformed-error-one"
  (title := /-- The error for $B=1$ -/)
  (statement := /-- $P_1=\frac1N\sum_aM_a(g)-g$, with the notation of \cref{def:deformed-error,def:green-trace}. -/)
  (proof := /-- The definitions. -/)
  (latexEnv := "lemma")]
theorem deformedError_one (V : n → ℝ) (t : ℝ) (z : ℂ) (H : Matrix n n ℂ) :
    deformedError V t z 1 H = (Fintype.card n : ℂ)⁻¹ *
      ∑ a, deformedDiag V t z (greenTrace H z) a - greenTrace H z := by
  rw [greenTrace, trace, ← mul_sub, ← Finset.sum_sub_distrib]
  simp [deformedError, greenTrace, trace]

omit [DecidableEq n] in
/-- For a solution of the equation, `t ⟨|M|²⟩ ≤ 1`. -/
-- leanbrowse: supporting = second moment for a solution
@[blueprint "lem:deformed-solution-sq"
  (title := /-- Second moment for a solution -/)
  (statement := /-- Let $\operatorname{Im}z>0$, $t\ge0$, $\operatorname{Im}m>0$ and $m=\frac1N\sum_aM_a(m)$, with $M$ from \cref{def:deformed-diagonal}. Then $\frac tN\sum_a|M_a(m)|^2\le1$. -/)
  (proof := /-- \cref{lem:deformed-average-sq} without error. -/)
  (latexEnv := "lemma")]
theorem mul_average_norm_sq_le_one (hz : 0 < z.im) (ht : 0 ≤ t) (hm : 0 < m.im)
    (h : (Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z m a = m) :
    t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖deformedDiag V t z m a‖ ^ 2) ≤ 1 := by
  refine (mul_average_norm_sq_le hz ht hm).trans ?_
  rw [h, sub_self, norm_zero, mul_zero, zero_div, add_zero, div_le_one (by positivity)]
  linarith

end RandomMatrix

end

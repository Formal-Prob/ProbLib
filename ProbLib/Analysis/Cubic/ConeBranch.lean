/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.EdgeBranch

import Architect
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.Sign
import ProbLib.Analysis.Cubic.CubeRoot

/-!
# The imaginary part of a branch of the cubic equation

Let `Θ` be a branch of the perturbed cubic equation with base value `α ≥ 0`, and `T = Θ + iα`, so that
`(T² + α²) (σ + τ T) = -c w + error`. The imaginary part `α + Im Θ` of `T` is comparable to the size of
the density. If `σ Re w ≥ 0`, or if `‖w‖` is at least a large multiple of `|σ|³`, then it is at least a
multiple of `α + edgeSize (|σ|³) ‖w‖`. No relation between `α` and `σ` is assumed. If `σ` is at most of
the order of `α²`, as at a small minimum of the density, there is no condition on `w`.

In the two regions `Im T` cannot be equal to `√((Re T)² + α²) / 10`, because a linear functional of the two
sides of the equation would then have different signs. The regions are connected and `Im T` is larger at
some point `w = iη` close to zero.

## Main statements

* `CubicEquation.IsBranch.exists_forall_cone`: `|Re Θ|` and `α` are at most `10 (α + Im Θ)` in the
  two regions.
* `CubicEquation.IsBranch.exists_forall_cone_of_abs_sigma_le`: the same everywhere if `|σ| ≤ P α²`.
* `CubicEquation.IsBranch.exists_forall_edgeSize_le`: the lower bound for `α + Im Θ`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Chapter 9. The proof is different from the one in the paper.
-/

public section

noncomputable section

open Set Filter Complex
open scoped Topology

namespace CubicEquation

variable {x y σ τ s C : ℝ}

/-- A linear functional of the cubic on the curve `y = √(x² + α²) / 10`. The number `r` is the square root. -/
@[blueprint "lem:cubic-edge-functional"
  (title := /-- A linear functional of the cubic -/)
  (statement := /-- Let $C\ge1$, $s\in\{1,-1\}$, $s\sigma=|\sigma|$, $|\tau|\le C$, and $\tau\ge(2C)^{-1}$ or $|\sigma|\ge(2C)^{-1}$. Let $r=(x^2+\alpha^2)^{1/2}\le(100C^2)^{-1}$ and $T=x+\frac i{10}r$. Then $X=(T^2+\alpha^2)(\sigma+\tau T)$ satisfies $\operatorname{Im}X+\frac s4\operatorname{Re}X\ge\frac1{100C}r^2(|\sigma|+r)$. -/)
  (proof := /-- Let $u=sx$. The left side is $|\sigma|(\frac{99}{400}r^2+\frac15ur)+\tau(\frac{99}{1000}r^3+\frac15u^2r+\frac{97}{400}ur^2)$, and $|u|\le r$. The first bracket is at least $\frac{19}{400}r^2$. The second one is between $\frac1{40}r^3$ and $\frac{55}{100}r^3$, because its discriminant is negative. If $\tau$ is not bounded below, use $Cr\le\frac1{50}|\sigma|$. -/)
  (latexEnv := "lemma")]
private theorem le_functional {α r : ℝ} (hC : 1 ≤ C) (hs : s = 1 ∨ s = -1) (hsσ : s * σ = |σ|)
    (hτ : |τ| ≤ C) (hd : C⁻¹ / 2 ≤ τ ∨ C⁻¹ / 2 ≤ |σ|) (hr : 0 ≤ r) (hr2 : r ^ 2 = x ^ 2 + α ^ 2)
    (hrs : r ≤ C⁻¹ ^ 2 / 100) (hy : y = r / 10) :
    C⁻¹ / 100 * (r ^ 2 * (|σ| + r)) ≤
      (σ * (2 * x * y) + τ * ((x ^ 2 - y ^ 2 + α ^ 2) * y + 2 * x * y * x)) +
        s / 4 * (σ * (x ^ 2 - y ^ 2 + α ^ 2) +
          τ * ((x ^ 2 - y ^ 2 + α ^ 2) * x - 2 * x * y * y)) := by
  have hC0 : 0 < C := by linarith
  have hi0 : 0 < C⁻¹ := inv_pos.2 hC0
  have hi1 : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨u, hxu⟩ : ∃ u, x = s * u := ⟨s * x, by linear_combination (-x) * hs2⟩
  have hσe : σ = s * |σ| := by rw [← hsσ]; linear_combination (-σ) * hs2
  have hur : |u| ≤ r := by
    refine abs_le_of_sq_le_sq ?_ hr
    rw [hr2, hxu, mul_pow, hs2]
    linarith [sq_nonneg α]
  obtain ⟨hu1, hu2⟩ := abs_le.1 hur
  set v := |σ|
  have hv : 0 ≤ v := abs_nonneg σ
  set k := 99 / 1000 * r ^ 3 + 1 / 5 * (u ^ 2 * r) + 97 / 400 * (u * r ^ 2) with hk
  have e : (σ * (2 * x * y) + τ * ((x ^ 2 - y ^ 2 + α ^ 2) * y + 2 * x * y * x)) +
      s / 4 * (σ * (x ^ 2 - y ^ 2 + α ^ 2) + τ * ((x ^ 2 - y ^ 2 + α ^ 2) * x - 2 * x * y * y)) =
      v * (99 / 400 * r ^ 2 + 1 / 5 * (u * r)) + τ * k := by
    rw [show x ^ 2 - y ^ 2 + α ^ 2 = 99 / 100 * r ^ 2 by rw [hy]; linarith, hy, hσe, hxu]
    linear_combination (1 / 5 * (v * u * r) + 99 / 400 * (v * r ^ 2) + 1 / 5 * (τ * u ^ 2 * r) +
      97 / 400 * (τ * u * r ^ 2)) * hs2
  rw [e]
  have h1 : 19 / 400 * (v * r ^ 2) ≤ v * (99 / 400 * r ^ 2 + 1 / 5 * (u * r)) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hv
  have hk1 : r ^ 3 / 40 ≤ k := by
    have h2 : 0 ≤ r * (1 / 5 * (u + 97 / 160 * r) ^ 2 + 1 / 10 ^ 4 * r ^ 2) := by positivity
    have h3 : 0 ≤ r ^ 3 := by positivity
    linarith [show r * (1 / 5 * (u + 97 / 160 * r) ^ 2 + 1 / 10 ^ 4 * r ^ 2) =
      1 / 5 * (u ^ 2 * r) + 97 / 400 * (u * r ^ 2) + (9409 / 128000 + 1 / 10 ^ 4) * r ^ 3 by ring]
  have hk2 : k ≤ 55 / 100 * r ^ 3 := by
    have h2 : u ^ 2 * r ≤ r ^ 2 * r := mul_le_mul_of_nonneg_right (sq_le_sq' hu1 hu2) hr
    have h3 : u * r ^ 2 ≤ r * r ^ 2 := mul_le_mul_of_nonneg_right hu2 (sq_nonneg r)
    have h4 : 0 ≤ r ^ 3 := by positivity
    linarith [show r ^ 2 * r = r ^ 3 by ring, show r * r ^ 2 = r ^ 3 by ring]
  have hr3 : 0 ≤ r ^ 3 := by positivity
  have hvr : 0 ≤ v * r ^ 2 := by positivity
  have hvi : C⁻¹ * (v * r ^ 2) ≤ v * r ^ 2 := mul_le_of_le_one_left hvr hi1
  rw [show C⁻¹ / 100 * (r ^ 2 * (v + r)) = C⁻¹ * (v * r ^ 2) / 100 + C⁻¹ * r ^ 3 / 100 by ring]
  rcases hd with hd | hd
  · have h2 : C⁻¹ / 2 * (r ^ 3 / 40) ≤ τ * k := mul_le_mul hd hk1 (by positivity) (by linarith)
    have h3 : 0 ≤ C⁻¹ * r ^ 3 := by positivity
    linarith
  · have h2 : C * r ≤ v / 50 := by
      calc C * r ≤ C * (C⁻¹ ^ 2 / 100) := by gcongr
        _ = C⁻¹ / 2 / 50 := by field_simp; norm_num
        _ ≤ v / 50 := by gcongr
    have h3 : |τ * k| ≤ C * (55 / 100 * r ^ 3) := by
      rw [abs_mul, abs_of_nonneg (hk1.trans' (by positivity))]
      exact mul_le_mul hτ hk2 (hk1.trans' (by positivity)) hC0.le
    have h4 : C * r * r ^ 2 ≤ v / 50 * r ^ 2 := by gcongr
    have h5 : C⁻¹ * r * r ^ 2 ≤ C * r * r ^ 2 := by gcongr; exact hi1.trans hC
    linarith [neg_abs_le (τ * k), show C * r * r ^ 2 = C * r ^ 3 by ring,
      show C⁻¹ * r * r ^ 2 = C⁻¹ * r ^ 3 by ring]

namespace IsBranch

variable {Θ : ℂ → ℂ} {α c δ : ℝ} {w : ℂ}

/-- The equation in real and imaginary parts. -/
@[blueprint "lem:cubic-branch-parts"
  (title := /-- The equation in real and imaginary parts -/)
  (statement := /-- Let $\Theta$ be a cubic branch, \cref{def:cubic-branch}, $\operatorname{Im}w\ge0$, $|w|\le\delta$, $n=|\Theta(w)|+\alpha$, $n+|w|\le(10^5C^4)^{-1}$ and $P=|\Theta(w)|n(|\sigma|+n)$. Then $|w|\le6C^2P$, and with $T=\Theta(w)+i\alpha$ there is $e$ with $(T^2+\alpha^2)(\sigma+\tau T)=-cw+e$ and $|e|\le\frac7{10^5C}P$. -/)
  (proof := /-- This is \cref{prop:cubic-branch-error}, and $C^3(n+|w|)\le(10^5C)^{-1}$ by \cref{lem:cubic-branch-constants}. -/)
  (latexEnv := "lemma")]
private theorem exists_parts (h : IsBranch Θ α σ τ c δ C) (hw : 0 ≤ w.im) (hδ : ‖w‖ ≤ δ)
    (hs : ‖Θ w‖ + α + ‖w‖ ≤ C⁻¹ ^ 4 / 10 ^ 5) {x y : ℝ} (hx : x = (Θ w).re)
    (hy : y = α + (Θ w).im) :
    ‖w‖ ≤ 6 * C ^ 2 * (‖Θ w‖ * (‖Θ w‖ + α) * (|σ| + (‖Θ w‖ + α))) ∧ ∃ e : ℂ,
      σ * (2 * x * y) + τ * ((x ^ 2 - y ^ 2 + α ^ 2) * y + 2 * x * y * x) = -(c * w.im) + e.im ∧
      σ * (x ^ 2 - y ^ 2 + α ^ 2) + τ * ((x ^ 2 - y ^ 2 + α ^ 2) * x - 2 * x * y * y) =
        -(c * w.re) + e.re ∧
      ‖e‖ ≤ 7 * (C⁻¹ / 10 ^ 5) * (‖Θ w‖ * (‖Θ w‖ + α) * (|σ| + (‖Θ w‖ + α))) := by
  have hC := h.one_le
  have hα := h.alpha_nonneg
  obtain ⟨hCs, hs2⟩ := pow_mul_le_of_le hC (by positivity) hs
  obtain ⟨h1, e, he, hen⟩ := h.exists_norm_error_le hw hδ hs2
  have hT : Θ w + I * α = x + y * I := by
    rw [hx, hy]; nth_rw 1 [← re_add_im (Θ w)]; push_cast; ring
  have hX : ((Θ w + I * α) ^ 2 + α ^ 2) * (σ + τ * (Θ w + I * α)) =
      ((σ * (x ^ 2 - y ^ 2 + α ^ 2) + τ * ((x ^ 2 - y ^ 2 + α ^ 2) * x - 2 * x * y * y) : ℝ) : ℂ) +
      ((σ * (2 * x * y) + τ * ((x ^ 2 - y ^ 2 + α ^ 2) * y + 2 * x * y * x) : ℝ) : ℂ) * I := by
    rw [hT]; push_cast
    linear_combination (y ^ 2 * (σ + τ * (x + y * I)) + 2 * x * y * τ * y : ℂ) * I_sq
  rw [hX] at he
  have hp (p q : ℝ) : ((p : ℂ) + q * I).re = p ∧ ((p : ℂ) + q * I).im = q := by simp
  refine ⟨h1, e, ?_, ?_, hen.trans (by rw [mul_assoc 7]; gcongr)⟩
  · have := congrArg im he
    rwa [(hp _ _).2, add_im, neg_im, im_ofReal_mul] at this
  · have := congrArg re he
    rwa [(hp _ _).1, add_re, neg_re, re_ofReal_mul] at this

/-- Bounds for the norm on the excluded curve. -/
@[blueprint "lem:cubic-cone-norm"
  (title := /-- The norm on the excluded curve -/)
  (statement := /-- In the setting of \cref{lem:cubic-branch-parts} let $w\ne0$, $x=\operatorname{Re}\Theta(w)$, $r=(x^2+\alpha^2)^{1/2}$ and $\alpha+\operatorname{Im}\Theta(w)=\frac1{10}r$. Then $r>0$ and $P\le18r^2(|\sigma|+r)$. -/)
  (proof := /-- We have $|x|,\alpha\le r$, so $|\Theta|\le2r$ and $n\le3r$. If $r=0$, then $P=0$ and $w=0$. -/)
  (latexEnv := "lemma")]
private theorem cone_norm (h : IsBranch Θ α σ τ c δ C) (hw : 0 ≤ w.im) (hδ : ‖w‖ ≤ δ)
    (hs : ‖Θ w‖ + α + ‖w‖ ≤ C⁻¹ ^ 4 / 10 ^ 5) (hw0 : w ≠ 0) {r : ℝ}
    (hr : r = √((Θ w).re ^ 2 + α ^ 2)) (hy : α + (Θ w).im = r / 10) :
    0 < r ∧ ‖Θ w‖ + α ≤ 3 * r ∧
      ‖Θ w‖ * (‖Θ w‖ + α) * (|σ| + (‖Θ w‖ + α)) ≤ 18 * (r ^ 2 * (|σ| + r)) := by
  have hα := h.alpha_nonneg
  have hr0 : 0 ≤ r := hr ▸ Real.sqrt_nonneg _
  have hx : |(Θ w).re| ≤ r := hr ▸ Real.abs_le_sqrt (by linarith [sq_nonneg α])
  have hαr : α ≤ r := hr ▸ Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (Θ w).re])
  have hn : ‖Θ w‖ ≤ 2 * r := by
    have h1 : |(Θ w).im| ≤ r := abs_le.2 ⟨by linarith, by linarith⟩
    linarith [norm_le_abs_re_add_abs_im (Θ w)]
  have hσ := abs_nonneg σ
  have hP : ‖Θ w‖ * (‖Θ w‖ + α) * (|σ| + (‖Θ w‖ + α)) ≤ 18 * (r ^ 2 * (|σ| + r)) := by
    calc _ ≤ 2 * r * (2 * r + r) * (3 * |σ| + (2 * r + r)) := by gcongr; linarith
      _ = _ := by ring
  refine ⟨hr0.lt_of_ne fun h0 ↦ hw0 ?_, by linarith, hP⟩
  have h1 := (h.exists_parts hw hδ hs rfl rfl).1
  rw [← h0] at hP
  refine norm_le_zero_iff.1 (h1.trans ?_)
  have : 0 ≤ C := by linarith [h.one_le]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- The excluded curve in the quadrant `σ Re w ≥ 0`. -/
@[blueprint "lem:cubic-cone-ne-quadrant"
  (title := /-- The excluded curve in a quadrant -/)
  (statement := /-- In the setting of \cref{lem:cubic-branch-parts} let $w\ne0$, $s\in\{1,-1\}$, $s\sigma=|\sigma|$ and $s\operatorname{Re}w\ge0$. Then $\alpha+\operatorname{Im}\Theta(w)\ne\frac1{10}((\operatorname{Re}\Theta(w))^2+\alpha^2)^{1/2}$. -/)
  (proof := /-- In case of equality apply the functional $X\mapsto\operatorname{Im}X+\frac s4\operatorname{Re}X$ to both sides of the equation. By \cref{lem:cubic-edge-functional}, which applies by \cref{lem:cubic-branch-dichotomy}, the left side gives at least $\frac1{100C}r^2(|\sigma|+r)$, and $r>0$ by \cref{lem:cubic-cone-norm}. The term $-cw$ gives a nonpositive number, and $e$ is too small. -/)
  (latexEnv := "lemma")]
private theorem cone_ne_of_quadrant (h : IsBranch Θ α σ τ c δ C) (hw : 0 ≤ w.im)
    (hδ : ‖w‖ ≤ δ) (hsm : ‖Θ w‖ + α + ‖w‖ ≤ C⁻¹ ^ 4 / 10 ^ 5) (hw0 : w ≠ 0)
    (hs : s = 1 ∨ s = -1) (hsσ : s * σ = |σ|) (hsw : 0 ≤ s * w.re) :
    α + (Θ w).im ≠ √((Θ w).re ^ 2 + α ^ 2) / 10 := by
  intro hy
  have hC := h.one_le
  have hi0 : 0 < C⁻¹ := inv_pos.2 (by linarith)
  have hi1 : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
  have hα := h.alpha_nonneg
  obtain ⟨-, e, him, hre, he⟩ := h.exists_parts hw hδ hsm rfl rfl
  obtain ⟨hr0, -, hP⟩ := h.cone_norm hw hδ hsm hw0 rfl hy
  set r := √((Θ w).re ^ 2 + α ^ 2) with hr
  have hr2 : r ^ 2 = (Θ w).re ^ 2 + α ^ 2 := Real.sq_sqrt (by positivity)
  have hrs : r ≤ C⁻¹ ^ 2 / 100 := by
    have h1 : r ≤ ‖Θ w‖ + α := Real.sqrt_le_iff.2 ⟨by positivity, by
      have h2 := sq_le_sq.2 ((abs_re_le_norm (Θ w)).trans (le_abs_self _))
      nlinarith [mul_nonneg (norm_nonneg (Θ w)) hα]⟩
    have h2 : C⁻¹ ^ 4 ≤ C⁻¹ ^ 2 := pow_le_pow_of_le_one hi0.le hi1 (by norm_num)
    have h3 : 0 ≤ C⁻¹ ^ 2 := by positivity
    linarith [norm_nonneg w]
  have h1 := le_functional hC hs hsσ h.abs_tau_le h.le_tau_or_le_abs_sigma hr0.le hr2 hrs hy
  rw [him, hre] at h1
  have h2 : ‖e‖ ≤ 7 * (C⁻¹ / 10 ^ 5) * (18 * (r ^ 2 * (|σ| + r))) :=
    he.trans (mul_le_mul_of_nonneg_left hP (by positivity))
  have h3 : e.im + s / 4 * e.re ≤ 2 * ‖e‖ := by
    have h4 := (le_abs_self _).trans (abs_im_le_norm e)
    have h5 := abs_le.1 (abs_re_le_norm e)
    rcases hs with rfl | rfl <;> linarith [norm_nonneg e, h5.1, h5.2]
  have hc0 : 0 ≤ c := hi0.le.trans h.inv_le_c
  have h6 : 0 ≤ c * w.im + 1 / 4 * (c * (s * w.re)) := by positivity
  have h7 : 0 < C⁻¹ * (r ^ 2 * (|σ| + r)) := by positivity
  linarith

/-- The excluded curve far from the base point. -/
@[blueprint "lem:cubic-cone-ne-far"
  (title := /-- The excluded curve far from the base point -/)
  (statement := /-- In the setting of \cref{lem:cubic-branch-parts} let $w\ne0$ and $|w|\ge10^5C^5|\sigma|^3$. Then $\alpha+\operatorname{Im}\Theta(w)\ne\frac1{10}((\operatorname{Re}\Theta(w))^2+\alpha^2)^{1/2}$. -/)
  (proof := /-- In case of equality \cref{lem:cubic-cone-norm} applies, and $|\sigma|\le\frac n{20C}$, since otherwise $|w|\le6C^2n^2(|\sigma|+n)<10^5C^5|\sigma|^3$. Hence $\tau\ge(2C)^{-1}$ by \cref{lem:cubic-branch-dichotomy}, and the imaginary part of the left side is at least $\frac1{100C}r^3$. The imaginary part of $-cw$ is nonpositive and $e$ is too small. -/)
  (latexEnv := "lemma")]
private theorem cone_ne_of_far (h : IsBranch Θ α σ τ c δ C) (hw : 0 ≤ w.im)
    (hδ : ‖w‖ ≤ δ) (hsm : ‖Θ w‖ + α + ‖w‖ ≤ C⁻¹ ^ 4 / 10 ^ 5) (hw0 : w ≠ 0)
    (hσw : 10 ^ 5 * C ^ 5 * |σ| ^ 3 ≤ ‖w‖) :
    α + (Θ w).im ≠ √((Θ w).re ^ 2 + α ^ 2) / 10 := by
  intro hy
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hi0 : 0 < C⁻¹ := inv_pos.2 hC0
  have hi1 : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
  have hα := h.alpha_nonneg
  obtain ⟨hwn, e, him, -, he⟩ := h.exists_parts hw hδ hsm rfl rfl
  obtain ⟨hr0, hnr, hP⟩ := h.cone_norm hw hδ hsm hw0 rfl hy
  set r := √((Θ w).re ^ 2 + α ^ 2) with hr
  have hr2 : r ^ 2 = (Θ w).re ^ 2 + α ^ 2 := Real.sq_sqrt (by positivity)
  set n := ‖Θ w‖ + α with hn
  have hn0 : 0 ≤ n := by positivity
  have hΘn : ‖Θ w‖ ≤ n := by linarith
  have hσ := abs_nonneg σ
  have hσn : |σ| ≤ C⁻¹ / 20 * n := by
    by_contra! hlt
    have hσ0 : 0 < |σ| := lt_of_le_of_lt (by positivity) hlt
    have h1 : n ≤ 20 * C * |σ| := by
      rw [show n = 20 * C * (C⁻¹ / 20 * n) by field_simp]; gcongr
    have h2 : 6 * C ^ 2 * (‖Θ w‖ * n * (|σ| + n)) < 10 ^ 5 * C ^ 5 * |σ| ^ 3 := by
      calc 6 * C ^ 2 * (‖Θ w‖ * n * (|σ| + n))
          ≤ 6 * C ^ 2 * (20 * C * |σ| * (20 * C * |σ|) * (C * |σ| + 20 * C * |σ|)) := by
            gcongr
            · exact hΘn.trans h1
            · exact le_mul_of_one_le_left hσ hC
        _ = 50400 * (C ^ 5 * |σ| ^ 3) := by ring
        _ < 10 ^ 5 * (C ^ 5 * |σ| ^ 3) := by gcongr; norm_num
        _ = _ := by ring
    linarith
  have hn1 : n ≤ 1 := by
    have : C⁻¹ ^ 4 ≤ 1 := pow_le_one₀ hi0.le hi1
    linarith [norm_nonneg w]
  have hτ : C⁻¹ / 2 ≤ τ := h.le_tau_or_le_abs_sigma.resolve_right fun h1 ↦ by nlinarith
  have hσr : |σ| ≤ 3 / 20 * C⁻¹ * r := by
    calc |σ| ≤ C⁻¹ / 20 * (3 * r) := hσn.trans (by gcongr)
      _ = _ := by ring
  set x := (Θ w).re
  have hxr : |x| ≤ r := Real.abs_le_sqrt (by linarith [sq_nonneg α])
  rw [hy, show x ^ 2 - (r / 10) ^ 2 + α ^ 2 = 99 / 100 * r ^ 2 by linarith] at him
  have h1 : -(σ * (2 * x * (r / 10))) ≤ 3 / 100 * (C⁻¹ * r ^ 3) := by
    refine (neg_le_abs _).trans ?_
    rw [show σ * (2 * x * (r / 10)) = σ * x * (r / 5) by ring, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ r / 5)]
    calc _ ≤ 3 / 20 * C⁻¹ * r * r * (r / 5) := by gcongr
      _ = _ := by ring
  have h3 : C⁻¹ / 2 * (99 / 1000 * r ^ 3) ≤
      τ * (99 / 100 * r ^ 2 * (r / 10) + 2 * x * (r / 10) * x) := by
    refine mul_le_mul hτ ?_ (by positivity) (by linarith)
    linarith [show 0 ≤ 1 / 5 * (r * x ^ 2) by positivity,
      show 2 * x * (r / 10) * x = 1 / 5 * (r * x ^ 2) by ring]
  have h4 : ‖e‖ ≤ 7 * (C⁻¹ / 10 ^ 5) * (18 * (r ^ 2 * (r + r))) := by
    refine he.trans (mul_le_mul_of_nonneg_left (hP.trans ?_) (by positivity))
    gcongr
    nlinarith
  have h6 := (le_abs_self _).trans (abs_im_le_norm e)
  have h7 : 0 ≤ c * w.im := mul_nonneg (hi0.le.trans h.inv_le_c) hw
  have h8 : 0 < C⁻¹ * r ^ 3 := by positivity
  linarith

/-- The inequality of the cone holds at a point close to the base point. -/
@[blueprint "lem:cubic-cone-start"
  (title := /-- The starting point for all base values -/)
  (statement := /-- Let $\Theta$ be a cubic branch, \cref{def:cubic-branch}, and $r\in(0,\delta]$ such that $|\Theta(w)|+\alpha+|w|\le(10^5C^4)^{-1}$ if $\operatorname{Im}w\ge0$ and $|w|\le r$. There is $\eta\in(0,r]$ such that $\alpha+\operatorname{Im}\Theta(w)>\frac1{10}((\operatorname{Re}\Theta(w))^2+\alpha^2)^{1/2}$ for $w=i\eta$. -/)
  (proof := /-- If $\alpha=0$ this is \cref{lem:cubic-edge-start}. If $\alpha>0$ take the point of \cref{lem:cubic-edge-point} for $\varepsilon=\frac\alpha4$. -/)
  (latexEnv := "lemma")]
private theorem exists_cone_start (h : IsBranch Θ α σ τ c δ C) {r : ℝ} (hr : 0 < r)
    (hrδ : r ≤ δ) (hsm : ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ r → ‖Θ w‖ + α + ‖w‖ ≤ C⁻¹ ^ 4 / 10 ^ 5) :
    ∃ η : ℝ, 0 < η ∧ η ≤ r ∧ √((Θ (η * I)).re ^ 2 + α ^ 2) / 10 < α + (Θ (η * I)).im := by
  rcases h.alpha_nonneg.eq_or_lt with rfl | hα
  · obtain ⟨η, h1, h2, h3⟩ := h.exists_edge_start hr hrδ fun w hw hwr ↦ by
      simpa using hsm w hw hwr
    exact ⟨η, h1, h2, by simpa [Real.sqrt_sq_eq_abs] using h3⟩
  obtain ⟨η, h1, h2, h3⟩ := h.exists_small_point hr hrδ (show 0 < α / 4 by positivity)
  refine ⟨η, h1, h2, ?_⟩
  have h4 := abs_le.1 ((abs_im_le_norm _).trans h3)
  have h5 : √((Θ (η * I)).re ^ 2 + α ^ 2) ≤ 2 * α := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := sq_le_sq.2 (((abs_re_le_norm _).trans h3).trans (le_abs_self _))
    linarith [sq_nonneg α]
  linarith [h4.1]

/-- The inequality in a quadrant. -/
@[blueprint "lem:cubic-cone-quadrant"
  (title := /-- The inequality in a quadrant -/)
  (statement := /-- In the setting of \cref{lem:cubic-cone-start} let $s\in\{1,-1\}$, $s\sigma=|\sigma|$, $w\ne0$, $\operatorname{Im}w\ge0$, $s\operatorname{Re}w\ge0$ and $|w|\le r$. Then $\alpha+\operatorname{Im}\Theta(w)>\frac1{10}((\operatorname{Re}\Theta(w))^2+\alpha^2)^{1/2}$. -/)
  (proof := /-- The set of these $w$ is convex, since within the closed quadrant $w\ne0$ means that $\operatorname{Im}w+s\operatorname{Re}w>0$. The difference of the two sides is continuous on it, has no zero by \cref{lem:cubic-cone-ne-quadrant}, and is positive at the point of \cref{lem:cubic-cone-start}. So it is positive on the whole set. -/)
  (latexEnv := "lemma")]
private theorem cone_of_quadrant (h : IsBranch Θ α σ τ c δ C) {r : ℝ} (hrδ : r ≤ δ)
    (hsm : ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ r → ‖Θ w‖ + α + ‖w‖ ≤ C⁻¹ ^ 4 / 10 ^ 5)
    (hs : s = 1 ∨ s = -1) (hsσ : s * σ = |σ|) (hw : 0 ≤ w.im) (hsw : 0 ≤ s * w.re) (hw0 : w ≠ 0)
    (hwr : ‖w‖ ≤ r) : √((Θ w).re ^ 2 + α ^ 2) / 10 < α + (Θ w).im := by
  have hr : 0 < r := (norm_pos_iff.2 hw0).trans_le hwr
  obtain ⟨η, hη, hηr, hηp⟩ := h.exists_cone_start hr hrδ hsm
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  set K := {v : ℂ | 0 ≤ v.im} ∩ {v : ℂ | 0 ≤ s * v.re} ∩ {v : ℂ | 0 < v.im + s * v.re} ∩
    Metric.closedBall 0 r with hK
  have hlin : IsLinearMap ℝ fun v : ℂ ↦ s * v.re :=
    ⟨fun u v ↦ by rw [add_re]; ring, fun t v ↦ by simp; ring⟩
  have hlin' : IsLinearMap ℝ fun v : ℂ ↦ v.im + s * v.re :=
    ⟨fun u v ↦ by rw [add_re, add_im]; ring, fun t v ↦ by simp; ring⟩
  have hconv : Convex ℝ K := (((convex_halfSpace_im_ge 0).inter (convex_halfSpace_ge hlin 0)).inter
    (convex_halfSpace_gt hlin' 0)).inter (convex_closedBall _ _)
  have hmem (v : ℂ) : v ∈ K ↔ 0 ≤ v.im ∧ 0 ≤ s * v.re ∧ v ≠ 0 ∧ ‖v‖ ≤ r := by
    simp only [hK, mem_inter_iff, mem_ofPred_eq, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, fun h0 ↦ by simp [h0] at h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨h1, h2⟩, ?_⟩, h4⟩
      by_contra! h5
      have h6 : s * v.re = 0 := by linarith
      exact h3 (Complex.ext (by simpa [hs0] using h6) (by rw [zero_im]; linarith))
  have hcont : ContinuousOn (fun v ↦ α + (Θ v).im - √((Θ v).re ^ 2 + α ^ 2) / 10) K := by
    have hΘ : ContinuousOn Θ K := h.continuousOn.mono fun v hv ↦
      ⟨((hmem v).1 hv).1, ((hmem v).1 hv).2.2.2.trans hrδ⟩
    exact (continuousOn_const.add (continuous_im.comp_continuousOn hΘ)).sub
      ((((continuous_re.comp_continuousOn hΘ).pow 2).add continuousOn_const).sqrt.div_const _)
  have hn : ‖(η * I : ℂ)‖ = η := by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hη.le]
  have hη' : (η * I : ℂ) ∈ K := (hmem _).2
    ⟨by simpa using hη.le, by simp, by rw [← norm_pos_iff, hn]; exact hη, hn.trans_le hηr⟩
  refine sub_pos.1 (sign_eq_one_iff.1 ((hconv.isPreconnected.sign_eq_of_continuousOn hcont
    (fun v hv ↦ ?_) ((hmem w).2 ⟨hw, hsw, hw0, hwr⟩) hη').trans (sign_pos (sub_pos.2 hηp))))
  obtain ⟨h1, h2, h3, h4⟩ := (hmem v).1 hv
  exact sub_ne_zero.2 (h.cone_ne_of_quadrant h1 (h4.trans hrδ) (hsm v h1 h4) h3 hs hsσ h2)

/-- The inequality far from the base point. -/
@[blueprint "lem:cubic-cone-far"
  (title := /-- The inequality far from the base point -/)
  (statement := /-- In the setting of \cref{lem:cubic-cone-start} let $w\ne0$, $\operatorname{Im}w\ge0$ and $10^5C^5|\sigma|^3\le|w|\le r$. Then $\alpha+\operatorname{Im}\Theta(w)>\frac1{10}((\operatorname{Re}\Theta(w))^2+\alpha^2)^{1/2}$. -/)
  (proof := /-- Consider the arc $\varphi\mapsto|w|e^{i\varphi}$, $\varphi\in[0,\pi]$. The inequality holds at $\varphi=\frac\pi2$ by \cref{lem:cubic-cone-quadrant}, and there is no equality on the arc by \cref{lem:cubic-cone-ne-far}. So the difference of the two sides keeps its sign. -/)
  (latexEnv := "lemma")]
private theorem cone_of_far (h : IsBranch Θ α σ τ c δ C) {r : ℝ} (hrδ : r ≤ δ)
    (hsm : ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ r → ‖Θ w‖ + α + ‖w‖ ≤ C⁻¹ ^ 4 / 10 ^ 5) (hw : 0 ≤ w.im)
    (hσw : 10 ^ 5 * C ^ 5 * |σ| ^ 3 ≤ ‖w‖) (hw0 : w ≠ 0) (hwr : ‖w‖ ≤ r) :
    √((Θ w).re ^ 2 + α ^ 2) / 10 < α + (Θ w).im := by
  have hn := norm_pos_iff.2 hw0
  set γ : ℝ → ℂ := fun φ ↦ ‖w‖ * exp (φ * I)
  have hγn (φ : ℝ) : ‖γ φ‖ = ‖w‖ := by
    simp only [γ]; rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, norm_norm]
  have hγi {φ : ℝ} (hφ : φ ∈ Icc 0 Real.pi) : 0 ≤ (γ φ).im := by
    simp only [γ]; rw [im_ofReal_mul, exp_ofReal_mul_I_im]
    exact mul_nonneg hn.le (Real.sin_nonneg_of_mem_Icc hφ)
  have hγ : Continuous γ := by fun_prop
  have hcont : ContinuousOn (fun φ ↦ α + (Θ (γ φ)).im - √((Θ (γ φ)).re ^ 2 + α ^ 2) / 10)
      (Icc 0 Real.pi) := by
    have hΘ := h.continuousOn.comp hγ.continuousOn (s := Icc 0 Real.pi)
      fun φ hφ ↦ ⟨hγi hφ, (hγn φ).trans_le (hwr.trans hrδ)⟩
    exact (continuousOn_const.add (continuous_im.comp_continuousOn hΘ)).sub
      ((((continuous_re.comp_continuousOn hΘ).pow 2).add continuousOn_const).sqrt.div_const _)
  have hne (φ : ℝ) : γ φ ≠ 0 := by rw [← norm_pos_iff, hγn]; exact hn
  have hmid : Real.pi / 2 ∈ Icc 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  obtain ⟨s, hs, hsσ⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * σ = |σ| := by
    rcases le_total 0 σ with h1 | h1
    · exact ⟨1, .inl rfl, by rw [abs_of_nonneg h1, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [abs_of_nonpos h1]; ring⟩
  have hstart := h.cone_of_quadrant hrδ hsm hs hsσ (hγi hmid)
    (by simp only [γ]; rw [re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_pi_div_two]; simp)
    (hne _) ((hγn _).trans_le hwr)
  have harg : w.arg ∈ Icc 0 Real.pi := ⟨arg_nonneg_iff.2 hw, arg_le_pi w⟩
  have := isPreconnected_Icc.sign_eq_of_continuousOn hcont (fun φ hφ ↦ sub_ne_zero.2
    (h.cone_ne_of_far (hγi hφ) ((hγn φ).trans_le (hwr.trans hrδ))
      (hsm _ (hγi hφ) ((hγn φ).trans_le hwr)) (hne φ) (hσw.trans_eq (hγn φ).symm)))
    harg hmid
  rw [sign_pos (sub_pos.2 hstart), sign_eq_one_iff] at this
  simp only [γ, norm_mul_exp_arg_mul_I] at this
  exact sub_pos.1 this

/-- **The imaginary part dominates.** Here `α + Im Θ` is the imaginary part of the cubic variable
`Θ + iα`. The radius depends on `C` only. The base value `α` can be zero, and then the base point is an
edge or a cusp. -/
@[blueprint "prop:cubic-cone"
  (title := /-- The imaginary part dominates -/)
  (statement := /-- For every $C$ there is $\delta_0>0$ with the following property. Let $\Theta$ be a cubic branch with constant $C$ and $\alpha\le\delta_0$, \cref{def:cubic-branch}, let $\operatorname{Im}w\ge0$ and $|w|\le\min(\delta,\delta_0)$. Then $|\Theta(w)|+\alpha+|w|\le(10^5C^4)^{-1}$. If $\sigma\operatorname{Re}w\ge0$ or $|w|\ge10^5C^5|\sigma|^3$, then $|\operatorname{Re}\Theta(w)|\le10(\alpha+\operatorname{Im}\Theta(w))$ and $\alpha\le10(\alpha+\operatorname{Im}\Theta(w))$. -/)
  (proof := /-- For $w=0$ this is clear. Otherwise use \cref{lem:cubic-cone-quadrant} or \cref{lem:cubic-cone-far} with the radius of \cref{lem:cubic-branch-small}. If $\sigma=0$, the quadrant is chosen according to the sign of $\operatorname{Re}w$. -/)
  (latexEnv := "proposition")]
theorem exists_forall_cone (C : ℝ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ {Θ : ℂ → ℂ} {α σ τ c δ : ℝ}, IsBranch Θ α σ τ c δ C → α ≤ δ₀ → ∀ w : ℂ, 0 ≤ w.im →
      ‖w‖ ≤ δ → ‖w‖ ≤ δ₀ → ‖Θ w‖ + α + ‖w‖ ≤ C⁻¹ ^ 4 / 10 ^ 5 ∧
      (0 ≤ σ * w.re ∨ 10 ^ 5 * C ^ 5 * |σ| ^ 3 ≤ ‖w‖ →
        |(Θ w).re| ≤ 10 * (α + (Θ w).im) ∧ α ≤ 10 * (α + (Θ w).im)) := by
  rcases lt_or_ge C 1 with hC | hC
  · exact ⟨1, one_pos, fun h ↦ absurd h.one_le (not_le.2 hC)⟩
  have hs0 : 0 < C⁻¹ ^ 4 / 10 ^ 5 / 2 := by have : 0 < C := by linarith
                                            positivity
  obtain ⟨δ₀, hδ₀, hsm⟩ := exists_forall_norm_add_norm_le C hs0
  refine ⟨min δ₀ (C⁻¹ ^ 4 / 10 ^ 5 / 2), lt_min hδ₀ hs0, fun {Θ α σ τ c δ} h hα w hw hδ hw₀ ↦ ?_⟩
  have hsm' (w : ℂ) (hw : 0 ≤ w.im) (hwr : ‖w‖ ≤ min δ δ₀) :
      ‖Θ w‖ + α + ‖w‖ ≤ C⁻¹ ^ 4 / 10 ^ 5 := by
    linarith [hsm h w hw (hwr.trans (min_le_left _ _)) (hwr.trans (min_le_right _ _)),
      hα.trans (min_le_right _ _)]
  have hwr : ‖w‖ ≤ min δ δ₀ := le_min hδ (hw₀.trans (min_le_left _ _))
  refine ⟨hsm' w hw hwr, fun hor ↦ ?_⟩
  by_cases hw0 : w = 0
  · simp only [hw0, h.map_zero, zero_re, zero_im, abs_zero, add_zero]
    constructor <;> linarith [h.alpha_nonneg]
  suffices √((Θ w).re ^ 2 + α ^ 2) / 10 < α + (Θ w).im by
    have h1 : |(Θ w).re| ≤ √((Θ w).re ^ 2 + α ^ 2) :=
      Real.abs_le_sqrt (by linarith [sq_nonneg α])
    have h2 : α ≤ √((Θ w).re ^ 2 + α ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (Θ w).re])
    constructor <;> linarith
  rcases hor with hor | hor
  · obtain ⟨s, hs, hsσ, hsw⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * σ = |σ| ∧ 0 ≤ s * w.re := by
      rcases lt_trichotomy σ 0 with h1 | h1 | h1
      · exact ⟨-1, .inr rfl, by rw [abs_of_neg h1]; ring,
          by have := nonpos_of_mul_nonneg_right hor h1; linarith⟩
      · rcases le_total 0 w.re with h2 | h2
        · exact ⟨1, .inl rfl, by simp [h1], by linarith⟩
        · exact ⟨-1, .inr rfl, by simp [h1], by linarith⟩
      · exact ⟨1, .inl rfl, by rw [abs_of_pos h1, one_mul],
          by have := nonneg_of_mul_nonneg_right hor h1; linarith⟩
    exact h.cone_of_quadrant (min_le_left _ _) hsm' hs hsσ hw hsw hw0 hwr
  · exact h.cone_of_far (min_le_left _ _) hsm' hw hor hw0 hwr

/-- The imaginary part dominates in the whole half-disc if `σ` is at most of the order of `α²`. The radius
depends on `C` and `P` only. The case `α = σ = 0` is included. -/
@[blueprint "cor:cubic-cone-minimum"
  (title := /-- The imaginary part dominates near a minimum -/)
  (statement := /-- For all $C,P$ there is $\delta_0>0$ such that every cubic branch with constant $C$, $\alpha\le\delta_0$ and $|\sigma|\le P\alpha^2$, \cref{def:cubic-branch}, satisfies $|\operatorname{Re}\Theta(w)|\le10(\alpha+\operatorname{Im}\Theta(w))$ and $\alpha\le10(\alpha+\operatorname{Im}\Theta(w))$ if $\operatorname{Im}w\ge0$ and $|w|\le\min(\delta,\delta_0)$. -/)
  (proof := /-- If $|w|\ge10^5C^5|\sigma|^3$ use \cref{prop:cubic-cone}. Otherwise $|w|^{1/3}\le K\alpha^2$, \cref{lem:cube-root-pow}, with $K$ depending only on $C$ and $P$, and $|\Theta(w)|\le C|w|^{1/3}\le\frac\alpha2$ for small $\alpha$. -/)
  (latexEnv := "corollary")]
theorem exists_forall_cone_of_abs_sigma_le (C P : ℝ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ {Θ : ℂ → ℂ} {α σ τ c δ : ℝ}, IsBranch Θ α σ τ c δ C → α ≤ δ₀ → |σ| ≤ P * α ^ 2 →
      ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ δ → ‖w‖ ≤ δ₀ →
        |(Θ w).re| ≤ 10 * (α + (Θ w).im) ∧ α ≤ 10 * (α + (Θ w).im) := by
  rcases lt_or_ge C 1 with hC | hC
  · exact ⟨1, one_pos, fun h ↦ absurd h.one_le (not_le.2 hC)⟩
  have hC0 : 0 < C := by linarith
  obtain ⟨δ₀, hδ₀, hcone⟩ := exists_forall_cone C
  set K := 10 ^ 5 * C ^ 5 * (1 + |P|)
  have hP := abs_nonneg P
  have hK1 : 1 ≤ 10 ^ 5 * C ^ 5 := by linarith [one_le_pow₀ hC (n := 5)]
  have hK : 0 < K := by positivity
  refine ⟨min δ₀ (2 * C * K)⁻¹, by positivity, fun {Θ α σ τ c δ} h hα hσ w hw hδ hw₀ ↦ ?_⟩
  have hα0 := h.alpha_nonneg
  by_cases hfar : 10 ^ 5 * C ^ 5 * |σ| ^ 3 ≤ ‖w‖
  · exact (hcone h (hα.trans (min_le_left _ _)) w hw hδ (hw₀.trans (min_le_left _ _))).2
      (.inr hfar)
  have h1 : ‖w‖ ^ (3⁻¹ : ℝ) ≤ K * α ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    rw [rpow_inv_three_pow (norm_nonneg w)]
    calc ‖w‖ ≤ 10 ^ 5 * C ^ 5 * |σ| ^ 3 := (not_le.1 hfar).le
      _ ≤ (10 ^ 5 * C ^ 5) ^ 3 * ((1 + |P|) * α ^ 2) ^ 3 := by
          gcongr
          · exact le_self_pow₀ hK1 (by norm_num)
          · exact hσ.trans (by gcongr; linarith [le_abs_self P])
      _ = _ := by simp only [K]; ring
  have h2 : ‖Θ w‖ ≤ α / 2 := by
    calc ‖Θ w‖ ≤ C * (K * α ^ 2) := (h.norm_le w hw hδ).trans (by gcongr)
      _ = C * K * α * α := by ring
      _ ≤ C * K * (2 * C * K)⁻¹ * α := by gcongr; exact hα.trans (min_le_right _ _)
      _ = α / 2 := by field_simp
  have h3 := (abs_re_le_norm (Θ w)).trans h2
  have h4 := abs_le.1 ((abs_im_le_norm (Θ w)).trans h2)
  constructor <;> linarith [h4.1]

/-- **Lower bound for the imaginary part.** The constants depend on `C` only. -/
@[blueprint "thm:cubic-edge-lower"
  (title := /-- Lower bound for the imaginary part of a cubic branch -/)
  (statement := /-- For every $C$ there are $\delta_0,\kappa>0$ with the following property. Let $\Theta$ be a cubic branch with constant $C$ and $\alpha\le\delta_0$, \cref{def:cubic-branch}, let $\operatorname{Im}w\ge0$ and $|w|\le\min(\delta,\delta_0)$, and let $\sigma\operatorname{Re}w\ge0$ or $|w|\ge10^5C^5|\sigma|^3$. Then $\alpha+\operatorname{Im}\Theta(w)\ge\kappa(\alpha+\Psi_{|\sigma|^3}(|w|))$, \cref{def:edge-size}. -/)
  (proof := /-- Let $Y=\alpha+\operatorname{Im}\Theta(w)$. By \cref{prop:cubic-cone}, $\alpha\le10Y$ and $|\Theta|\le20Y$. So $|w|\le KY^2(|\sigma|+Y)$ by \cref{lem:cubic-branch-parts}. Use \cref{lem:edge-size-le}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_edgeSize_le (C : ℝ) : ∃ δ₀ κ : ℝ, 0 < δ₀ ∧ 0 < κ ∧
    ∀ {Θ : ℂ → ℂ} {α σ τ c δ : ℝ}, IsBranch Θ α σ τ c δ C → α ≤ δ₀ → ∀ w : ℂ, 0 ≤ w.im →
      ‖w‖ ≤ δ → ‖w‖ ≤ δ₀ → (0 ≤ σ * w.re ∨ 10 ^ 5 * C ^ 5 * |σ| ^ 3 ≤ ‖w‖) →
      κ * (α + edgeSize (|σ| ^ 3) ‖w‖) ≤ α + (Θ w).im := by
  rcases lt_or_ge C 1 with hC | hC
  · exact ⟨1, 1, one_pos, one_pos, fun h ↦ absurd h.one_le (not_le.2 hC)⟩
  obtain ⟨δ₀, hδ₀, hcone⟩ := exists_forall_cone C
  set K := 6 * C ^ 2 * (20 * 30 * 30)
  have hK : 1 ≤ K := by nlinarith [one_le_pow₀ hC (n := 2)]
  refine ⟨δ₀, (10 + 2 * K)⁻¹, hδ₀, by positivity, ?_⟩
  intro Θ α σ τ c δ h hα w hw hδ hw₀ hor
  obtain ⟨hsm, hx⟩ := hcone h hα w hw hδ hw₀
  obtain ⟨hx, hαY⟩ := hx hor
  have hα0 := h.alpha_nonneg
  set Y := α + (Θ w).im with hY
  have hY0 : 0 ≤ Y := by linarith
  have hσ := abs_nonneg σ
  have hn : ‖Θ w‖ ≤ 20 * Y := by
    have h1 : |(Θ w).im| ≤ 10 * Y := abs_le.2 ⟨by linarith, by linarith⟩
    linarith [norm_le_abs_re_add_abs_im (Θ w)]
  have hn' : ‖Θ w‖ + α ≤ 30 * Y := by linarith
  have h1 : ‖w‖ ≤ K * (Y ^ 2 * (|σ| + Y)) := by
    refine (h.exists_parts hw hδ hsm rfl rfl).1.trans ?_
    calc _ ≤ 6 * C ^ 2 * (20 * Y * (30 * Y) * (30 * |σ| + 30 * Y)) := by gcongr; linarith
      _ = _ := by simp only [K]; ring
  have h2 := edgeSize_le_mul hK hσ hY0 (norm_nonneg w) h1
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

end IsBranch

end CubicEquation

end

end

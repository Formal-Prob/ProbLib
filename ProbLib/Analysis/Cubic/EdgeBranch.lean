/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.Branch
public import ProbLib.Analysis.Cubic.EdgeSize

import Architect
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Instances.Sign

/-!
# Branches of the cubic equation at an edge

Let `Θ` be a branch of the perturbed cubic equation with base value `α = 0`, so that
`σ Θ² + τ Θ³ = -c w + error`. The base point is then an edge of the support, or a point where the density
touches zero. The size of the branch is at most `edgeSize (|σ|³) ‖w‖`: like a square root up to the
distance `|σ|³`, and like a cube root beyond it.

This file has the upper bound. It also shows that `Im Θ > |Re Θ| / 10` at some point `w = iη` close
to zero, which is the start of the lower bound in `ProbLib.Analysis.Cubic.ConeBranch`.

## Main statements

* `CubicEquation.IsBranch.exists_forall_norm_le_edgeSize`: the upper bound for `‖Θ‖` in the
  half-disc.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Chapter 9. The proof is different from the one in the paper.
-/

public section

noncomputable section

open Set Filter Complex
open scoped Topology

namespace CubicEquation

variable {x y σ τ C : ℝ}

/-- Real and imaginary part of the square. -/
@[blueprint "lem:square-re-im"
  (title := /-- Parts of a square -/)
  (statement := /-- For $\theta=x+iy$ one has $\operatorname{Re}\theta^2=x^2-y^2$ and $\operatorname{Im}\theta^2=2xy$. -/)
  (proof := /-- Elementary. -/)
  (latexEnv := "lemma")]
private theorem sq_re_im (θ : ℂ) :
    (θ ^ 2).re = θ.re ^ 2 - θ.im ^ 2 ∧ (θ ^ 2).im = 2 * θ.re * θ.im := by
  rw [sq, mul_re, mul_im]
  exact ⟨by ring, by ring⟩

/-- Real and imaginary part of the cube. -/
@[blueprint "lem:cube-re-im"
  (title := /-- Parts of a cube -/)
  (statement := /-- For $\theta=x+iy$ one has $\operatorname{Re}\theta^3=x^3-3xy^2$ and $\operatorname{Im}\theta^3=3x^2y-y^3$. -/)
  (proof := /-- Use \cref{lem:square-re-im}. -/)
  (latexEnv := "lemma")]
private theorem cube_re_im (θ : ℂ) :
    (θ ^ 3).re = θ.re ^ 3 - 3 * θ.re * θ.im ^ 2 ∧
      (θ ^ 3).im = 3 * θ.re ^ 2 * θ.im - θ.im ^ 3 := by
  rw [pow_succ, mul_re, mul_im, (sq_re_im θ).1, (sq_re_im θ).2]
  exact ⟨by ring, by ring⟩

namespace IsBranch

variable {Θ : ℂ → ℂ} {α c δ : ℝ} {w : ℂ}

/-- The equation at an edge in real and imaginary parts. -/
@[blueprint "lem:cubic-edge-equation"
  (title := /-- The equation at an edge -/)
  (statement := /-- Let $\Theta$ be a cubic branch with $\alpha=0$, \cref{def:cubic-branch}, $\operatorname{Im}w\ge0$, $|w|\le\delta$, $\theta=\Theta(w)=x+iy$ and $|\theta|+|w|\le(10^5C^4)^{-1}$. Then $|w|\le6C^2|\theta|^2(|\sigma|+|\theta|)$, and there is $e$ with $\sigma\theta^2+\tau\theta^3=-cw+e$ and $|e|\le\frac7{10^5C}|\theta|^2(|\sigma|+|\theta|)$. -/)
  (proof := /-- This is \cref{prop:cubic-branch-error} with $\alpha=0$, and $C^3(|\theta|+|w|)\le(10^5C)^{-1}$ by \cref{lem:cubic-branch-constants}. The parts are computed in \cref{lem:square-re-im,lem:cube-re-im}. -/)
  (latexEnv := "lemma")]
private theorem edge_equation (h : IsBranch Θ 0 σ τ c δ C) (hw : 0 ≤ w.im) (hδ : ‖w‖ ≤ δ)
    (hs : ‖Θ w‖ + ‖w‖ ≤ C⁻¹ ^ 4 / 10 ^ 5) :
    ‖w‖ ≤ 6 * C ^ 2 * (‖Θ w‖ ^ 2 * (|σ| + ‖Θ w‖)) ∧ ∃ e : ℂ,
      σ * Θ w ^ 2 + τ * Θ w ^ 3 = -(c * w) + e ∧
      σ * (2 * (Θ w).re * (Θ w).im) + τ * (3 * (Θ w).re ^ 2 * (Θ w).im - (Θ w).im ^ 3) =
        -(c * w.im) + e.im ∧
      σ * ((Θ w).re ^ 2 - (Θ w).im ^ 2) + τ * ((Θ w).re ^ 3 - 3 * (Θ w).re * (Θ w).im ^ 2) =
        -(c * w.re) + e.re ∧
      ‖e‖ ≤ 7 * (C⁻¹ / 10 ^ 5) * (‖Θ w‖ ^ 2 * (|σ| + ‖Θ w‖)) := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hi1 : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
  obtain ⟨hCs, hs2⟩ := pow_mul_le_of_le hC (by positivity) hs
  rw [← add_zero ‖Θ w‖] at hs2
  obtain ⟨h1, e, he, hen⟩ := h.exists_norm_error_le hw hδ hs2
  simp only [add_zero, ofReal_zero, mul_zero, ← sq] at h1 he hen
  have he' : σ * Θ w ^ 2 + τ * Θ w ^ 3 = -(c * w) + e := by rw [← he]; ring
  refine ⟨h1, e, he', ?_, ?_, hen.trans ?_⟩
  · have := congrArg im he'
    rwa [add_im, add_im, neg_im, im_ofReal_mul, im_ofReal_mul, im_ofReal_mul, (sq_re_im _).2,
      (cube_re_im _).2] at this
  · have := congrArg re he'
    rwa [add_re, add_re, neg_re, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul, (sq_re_im _).1,
      (cube_re_im _).1] at this
  · rw [mul_assoc 7]
    gcongr

/-- Consequences of `Im Θ = |Re Θ| / 10` for the norm. -/
@[blueprint "lem:cubic-edge-norm"
  (title := /-- The norm on the excluded line -/)
  (statement := /-- If $w\ne0$ in \cref{lem:cubic-edge-equation} and $0\le y\le\frac1{10}|x|$, then $0<|x|\le|\theta|\le\frac{11}{10}|x|$. -/)
  (proof := /-- If $x=0$, then $\theta=0$ and $w=0$. -/)
  (latexEnv := "lemma")]
private theorem edge_norm (h : IsBranch Θ 0 σ τ c δ C) (hw : 0 ≤ w.im) (hδ : ‖w‖ ≤ δ)
    (hs : ‖Θ w‖ + ‖w‖ ≤ C⁻¹ ^ 4 / 10 ^ 5) (hw0 : w ≠ 0) (hy : (Θ w).im ≤ |(Θ w).re| / 10) :
    0 < |(Θ w).re| ∧ |(Θ w).re| ≤ ‖Θ w‖ ∧ ‖Θ w‖ ≤ 11 / 10 * |(Θ w).re| := by
  have hy0 : 0 ≤ (Θ w).im := by have := h.im_nonneg w hw hδ; rwa [zero_add] at this
  have h1 := norm_le_abs_re_add_abs_im (Θ w)
  rw [abs_of_nonneg hy0] at h1
  refine ⟨?_, abs_re_le_norm _, by linarith⟩
  by_contra! h0
  have h2 : ‖Θ w‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  have h3 := (h.edge_equation hw hδ hs).1
  rw [h2] at h3
  exact hw0 (norm_le_zero_iff.1 (h3.trans_eq (by ring)))

/-- A point on the imaginary axis at which the branch is small. -/
-- leanbrowse: supporting = the start of the connectedness argument
@[blueprint "lem:cubic-edge-point"
  (title := /-- A small point -/)
  (statement := /-- Let $\Theta$ be a cubic branch, \cref{def:cubic-branch}, $r\in(0,\delta]$ and $\varepsilon>0$. There is $\eta\in(0,r]$ such that $|\Theta(i\eta)|\le\varepsilon$. -/)
  (proof := /-- The function $\Theta$ is continuous on the half-disc and $\Theta(0)=0$. -/)
  (latexEnv := "lemma")]
theorem exists_small_point (h : IsBranch Θ α σ τ c δ C) {r ε : ℝ} (hr : 0 < r)
    (hrδ : r ≤ δ) (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ η ≤ r ∧ ‖Θ (η * I)‖ ≤ ε := by
  have hc : ContinuousOn (fun η : ℝ ↦ ‖Θ (η * I)‖) (Icc 0 r) := by
    refine (h.continuousOn.comp (by fun_prop) fun η hη ↦ ⟨by simpa using hη.1, ?_⟩).norm
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hη.1]
    exact hη.2.trans hrδ
  have h1 := (hc 0 ⟨le_rfl, hr.le⟩).eventually_lt_const (u := ε) (by simpa [h.map_zero] using hε)
  have h2 : 𝓝[Ioo 0 r] (0 : ℝ) ≤ 𝓝[Icc 0 r] 0 := nhdsWithin_mono _ Ioo_subset_Icc_self
  have : (𝓝[Ioo 0 r] (0 : ℝ)).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT hr]; infer_instance
  obtain ⟨η, h3, h4⟩ := ((h1.filter_mono h2).and self_mem_nhdsWithin).exists
  exact ⟨η, h4.1, h4.2.le, h3.le⟩

/-- The real part of the equation excludes `|Im Θ| ≤ |Re Θ| / 10` at such a point. -/
@[blueprint "lem:cubic-edge-real-part"
  (title := /-- The real part of the equation -/)
  (statement := /-- Let $C\ge1$, $\tau+2\sigma^2\ge C^{-1}$, $|\tau|\le C$, $\theta=x+iy$, $0\le y\le\frac1{10}|x|$, $0<|x|\le|\theta|\le\frac{11}{10}|x|$, and $|\theta|\le\frac{|\sigma|}{4C}$ if $\sigma\ne0$. Then $|\operatorname{Re}(\sigma\theta^2+\tau\theta^3)|>\frac7{10^5C}|\theta|^2(|\sigma|+|\theta|)$. -/)
  (proof := /-- If $\sigma\ne0$, the left side is at least $\frac12|\sigma|x^2$. If $\sigma=0$, then $\tau\ge C^{-1}$, and the left side is at least $\frac{97}{100C}|x|^3$. -/)
  (latexEnv := "lemma")]
private theorem lt_abs_re_cubic {n : ℝ} (hC : 1 ≤ C) (hτC : |τ| ≤ C) (hnd : C⁻¹ ≤ τ + 2 * σ ^ 2)
    (hy0 : 0 ≤ y) (hy : y ≤ |x| / 10) (hx0 : 0 < |x|) (hx1 : |x| ≤ n) (hx2 : n ≤ 11 / 10 * |x|)
    (hnσ : σ ≠ 0 → n ≤ |σ| / (4 * C)) :
    7 * (C⁻¹ / 10 ^ 5) * (n ^ 2 * (|σ| + n)) <
      |σ * (x ^ 2 - y ^ 2) + τ * (x ^ 3 - 3 * x * y ^ 2)| := by
  have hC0 : 0 < C := by linarith
  have hi0 : 0 < C⁻¹ := inv_pos.2 hC0
  have hi1 : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
  set u := |x| with hu
  have hxu : x ^ 2 = u ^ 2 := (sq_abs x).symm
  have hy2 : y ^ 2 ≤ u ^ 2 / 100 := by nlinarith
  have hcub : |x ^ 3 - 3 * x * y ^ 2| = u * (u ^ 2 - 3 * y ^ 2) := by
    rw [show x ^ 3 - 3 * x * y ^ 2 = x * (x ^ 2 - 3 * y ^ 2) by ring, abs_mul, hxu,
      abs_of_nonneg (a := u ^ 2 - 3 * y ^ 2) (by nlinarith [sq_nonneg u])]
  have hn0 : 0 ≤ n := hx0.le.trans hx1
  by_cases hσ : σ = 0
  · have hτ : C⁻¹ ≤ τ := by rw [hσ] at hnd; linarith
    rw [hσ, zero_mul, zero_add, abs_zero, zero_add, abs_mul, hcub,
      abs_of_nonneg (hi0.le.trans hτ)]
    have h1 : C⁻¹ * (97 / 100 * u ^ 3) ≤ τ * (u * (u ^ 2 - 3 * y ^ 2)) := by
      refine mul_le_mul hτ ?_ (by positivity) (hi0.le.trans hτ)
      nlinarith
    have h2 : n ^ 2 * n ≤ 2 * u ^ 3 := by
      calc n ^ 2 * n ≤ (11 / 10 * u) ^ 2 * (11 / 10 * u) := by gcongr
        _ = 1331 / 1000 * u ^ 3 := by ring
        _ ≤ _ := by gcongr; norm_num
    have h3 : 7 * (C⁻¹ / 10 ^ 5) * (n ^ 2 * n) ≤ 7 * (C⁻¹ / 10 ^ 5) * (2 * u ^ 3) := by gcongr
    have h4 : 0 < C⁻¹ * u ^ 3 := by positivity
    linarith
  · have hσ0 := abs_pos.2 hσ
    have h1 : C * u ≤ |σ| / 4 := by
      calc C * u ≤ C * (|σ| / (4 * C)) := by gcongr; exact hx1.trans (hnσ hσ)
        _ = _ := by field_simp
    have h2 : |σ * (x ^ 2 - y ^ 2)| ≥ |σ| * (99 / 100 * u ^ 2) := by
      rw [abs_mul, hxu, abs_of_nonneg (a := u ^ 2 - y ^ 2) (by nlinarith [sq_nonneg u])]
      gcongr
      linarith
    have h3 : |τ * (x ^ 3 - 3 * x * y ^ 2)| ≤ |σ| / 4 * u ^ 2 := by
      rw [abs_mul, hcub]
      calc _ ≤ C * (u * u ^ 2) := by
            exact mul_le_mul hτC (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg y])
              (abs_nonneg x)) (mul_nonneg (abs_nonneg x) (by nlinarith [sq_nonneg u])) hC0.le
        _ = C * u * u ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h4 := abs_sub_abs_le_abs_add (σ * (x ^ 2 - y ^ 2)) (τ * (x ^ 3 - 3 * x * y ^ 2))
    have hnσ' : n ≤ |σ| := (hnσ hσ).trans (div_le_self hσ0.le (by linarith))
    have h5 : n ^ 2 * (|σ| + n) ≤ 3 * (|σ| * u ^ 2) := by
      calc _ ≤ (11 / 10 * u) ^ 2 * (|σ| + |σ|) := by gcongr
        _ = 242 / 100 * (|σ| * u ^ 2) := by ring
        _ ≤ _ := by gcongr; norm_num
    have h6 : 7 * (C⁻¹ / 10 ^ 5) * (n ^ 2 * (|σ| + n)) ≤
        7 * (1 / 10 ^ 5) * (3 * (|σ| * u ^ 2)) := by gcongr
    have h7 : 0 < |σ| * u ^ 2 := by positivity
    linarith

/-- The inequality `|Re Θ| / 10 < Im Θ` holds at a point close to an edge. -/
-- leanbrowse: supporting = the start of the connectedness argument
@[blueprint "lem:cubic-edge-start"
  (title := /-- The starting point -/)
  (statement := /-- Let $\Theta$ be a cubic branch with $\alpha=0$, \cref{def:cubic-branch}, and $r\in(0,\delta]$ such that $|\Theta(w)|+|w|\le(10^5C^4)^{-1}$ if $\operatorname{Im}w\ge0$ and $|w|\le r$. There is $\eta\in(0,r]$ with $\operatorname{Im}\Theta(i\eta)>\frac1{10}|\operatorname{Re}\Theta(i\eta)|$. -/)
  (proof := /-- Take the point of \cref{lem:cubic-edge-point} for $\varepsilon=\frac{|\sigma|}{4C}$ if $\sigma\ne0$. The real part of $-ci\eta$ vanishes, so $|\operatorname{Re}(\sigma\theta^2+\tau\theta^3)|\le|e|$ for $\theta=\Theta(i\eta)$. If the inequality fails, this contradicts \cref{lem:cubic-edge-real-part,lem:cubic-edge-equation,lem:cubic-edge-norm}. -/)
  (latexEnv := "lemma")]
theorem exists_edge_start (h : IsBranch Θ 0 σ τ c δ C) {r : ℝ} (hr : 0 < r)
    (hrδ : r ≤ δ) (hsm : ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ r → ‖Θ w‖ + ‖w‖ ≤ C⁻¹ ^ 4 / 10 ^ 5) :
    ∃ η : ℝ, 0 < η ∧ η ≤ r ∧ |(Θ (η * I)).re| / 10 < (Θ (η * I)).im := by
  obtain ⟨η, hη0, hηr, hησ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ r ∧ (σ ≠ 0 → ‖Θ (η * I)‖ ≤ |σ| / (4 * C)) := by
    by_cases hσ : σ = 0
    · exact ⟨r, hr, le_rfl, fun h1 ↦ absurd hσ h1⟩
    have hσ0 : 0 < |σ| / (4 * C) := div_pos (abs_pos.2 hσ) (by linarith [h.one_le])
    obtain ⟨η, h1, h2, h3⟩ := h.exists_small_point hr hrδ hσ0
    exact ⟨η, h1, h2, fun _ ↦ h3⟩
  refine ⟨η, hη0, hηr, ?_⟩
  by_contra! hy
  have hn : ‖(η * I : ℂ)‖ = η := by
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hη0.le]
  have hw : 0 ≤ (η * I : ℂ).im := by simpa using hη0.le
  have hw0 : (η * I : ℂ) ≠ 0 := by rw [← norm_pos_iff, hn]; exact hη0
  have hs := hsm (η * I) hw (hn.trans_le hηr)
  have hδ' := hn.trans_le (hηr.trans hrδ)
  obtain ⟨-, e, -, -, hre, he⟩ := h.edge_equation hw hδ' hs
  obtain ⟨hx0, hx1, hx2⟩ := h.edge_norm hw hδ' hs hw0 hy
  have hy0 : 0 ≤ (Θ (η * I)).im := by have := h.im_nonneg _ hw hδ'; rwa [zero_add] at this
  rw [show (η * I : ℂ).re = 0 by simp, mul_zero, neg_zero, zero_add] at hre
  exact ((hre ▸ abs_re_le_norm e).trans he).not_gt
    (lt_abs_re_cubic h.one_le h.abs_tau_le h.inv_le hy0 hy hx0 hx1 hx2 hησ)

/-- The size of the branch close to an edge. -/
@[blueprint "lem:cubic-edge-near"
  (title := /-- The size of the branch close to an edge -/)
  (statement := /-- In the setting of \cref{lem:cubic-edge-equation} let $|\theta|\le\frac{|\sigma|}{2C}$. Then $|\theta|^2|\sigma|\le4C|w|$. -/)
  (proof := /-- We have $|\sigma+\tau\theta|\ge\frac12|\sigma|$ and $|e|\le\frac1{100}|\theta|^2|\sigma|$. -/)
  (latexEnv := "lemma")]
private theorem sq_mul_le_of_norm_le (h : IsBranch Θ 0 σ τ c δ C) (hw : 0 ≤ w.im)
    (hδ : ‖w‖ ≤ δ) (hs : ‖Θ w‖ + ‖w‖ ≤ C⁻¹ ^ 4 / 10 ^ 5) (hn : ‖Θ w‖ ≤ |σ| / (2 * C)) :
    ‖Θ w‖ ^ 2 * |σ| ≤ 4 * C * ‖w‖ := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hi1 : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
  have hσ := abs_nonneg σ
  obtain ⟨-, e, heq, -, -, he⟩ := h.edge_equation hw hδ hs
  set n := ‖Θ w‖ with hndef
  have hn0 : 0 ≤ n := norm_nonneg _
  have h1 : |σ| / 2 ≤ ‖(σ : ℂ) + τ * Θ w‖ := by
    have h2 : ‖(τ : ℂ) * Θ w‖ ≤ |σ| / 2 := by
      calc _ ≤ C * (|σ| / (2 * C)) :=
            norm_mul_le_of_le ((norm_real τ).trans_le h.abs_tau_le) hn
        _ = _ := by field_simp
    have h3 := norm_sub_le_norm_add (σ : ℂ) (τ * Θ w)
    rw [norm_real, Real.norm_eq_abs] at h3
    linarith
  have h4 : n ^ 2 * (|σ| / 2) ≤ C * ‖w‖ + ‖e‖ := by
    have h5 : ‖Θ w ^ 2 * (σ + τ * Θ w)‖ ≤ C * ‖w‖ + ‖e‖ := by
      rw [show Θ w ^ 2 * (σ + τ * Θ w) = -(c * w) + e by rw [← heq]; ring]
      refine norm_add_le_of_le ?_ le_rfl
      rw [norm_neg, norm_mul, norm_real, Real.norm_of_nonneg ((inv_pos.2 hC0).le.trans h.inv_le_c)]
      exact mul_le_mul_of_nonneg_right h.c_le (norm_nonneg w)
    refine le_trans ?_ h5
    rw [norm_mul, norm_pow]
    gcongr
  have h6 : n ≤ |σ| := hn.trans (div_le_self hσ (by linarith))
  have h7 : ‖e‖ ≤ 7 * (1 / 10 ^ 5) * (n ^ 2 * (|σ| + |σ|)) := he.trans (by gcongr)
  have h8 : 0 ≤ n ^ 2 * |σ| := by positivity
  linarith

/-- The branch does not leave the neighbourhood of an edge. -/
@[blueprint "lem:cubic-edge-stay"
  (title := /-- The branch stays close to an edge -/)
  (statement := /-- Let $\Theta$ be a cubic branch with $\alpha=0$, \cref{def:cubic-branch}, and $r\in[0,\delta]$ such that $|\Theta(w)|+|w|\le(10^5C^4)^{-1}$ if $\operatorname{Im}w\ge0$ and $|w|\le r$, and $64C^3r<|\sigma|^3$. Then $|\Theta(w)|<\frac{|\sigma|}{2C}$ for these $w$. -/)
  (proof := /-- If $|\Theta(w)|=\frac{|\sigma|}{2C}$, then $\frac{|\sigma|^3}{4C^2}\le4C|w|$ by \cref{lem:cubic-edge-near}, a contradiction. The half-disc is connected and $\Theta(0)=0$, so $|\Theta|-\frac{|\sigma|}{2C}$ keeps its sign. -/)
  (latexEnv := "lemma")]
private theorem norm_lt_of_near (h : IsBranch Θ 0 σ τ c δ C) {r : ℝ} (hrδ : r ≤ δ)
    (hsm : ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ r → ‖Θ w‖ + ‖w‖ ≤ C⁻¹ ^ 4 / 10 ^ 5)
    (hr : 64 * C ^ 3 * r < |σ| ^ 3) (hw : 0 ≤ w.im) (hwr : ‖w‖ ≤ r) :
    ‖Θ w‖ < |σ| / (2 * C) := by
  have hC0 : 0 < C := by linarith [h.one_le]
  have hr0 : 0 ≤ r := (norm_nonneg w).trans hwr
  have hσ : 0 < |σ| := by
    by_contra! h0
    have h1 : |σ| = 0 := le_antisymm h0 (abs_nonneg σ)
    rw [h1] at hr
    have : 0 ≤ 64 * C ^ 3 * r := by positivity
    norm_num at hr
    linarith
  set K := {v : ℂ | 0 ≤ v.im} ∩ Metric.closedBall 0 r
  have hconn : IsPreconnected K :=
    ((convex_halfSpace_im_ge 0).inter (convex_closedBall _ _)).isPreconnected
  have hΘ : ContinuousOn Θ K := h.continuousOn.mono fun v hv ↦
    ⟨hv.1, (mem_closedBall_zero_iff.1 hv.2).trans hrδ⟩
  have hcont : ContinuousOn (fun v ↦ |σ| / (2 * C) - ‖Θ v‖) K := continuousOn_const.sub hΘ.norm
  refine sub_pos.1 (sign_eq_one_iff.1 ((hconn.sign_eq_of_continuousOn hcont (fun v hv h0 ↦ ?_)
    (y := 0) ⟨hw, mem_closedBall_zero_iff.2 hwr⟩ ⟨by simp, by simpa using hr0⟩).trans
    (sign_pos (by rw [h.map_zero, norm_zero, sub_zero]; positivity))))
  have hvr := mem_closedBall_zero_iff.1 hv.2
  have h1 : ‖Θ v‖ = |σ| / (2 * C) := (sub_eq_zero.1 h0).symm
  have h2 := h.sq_mul_le_of_norm_le hv.1 (hvr.trans hrδ) (hsm v hv.1 hvr) h1.le
  rw [h1] at h2
  have h3 : |σ| ^ 3 = 4 * C ^ 2 * ((|σ| / (2 * C)) ^ 2 * |σ|) := by field_simp; norm_num
  have h4 : 4 * C ^ 2 * ((|σ| / (2 * C)) ^ 2 * |σ|) ≤ 4 * C ^ 2 * (4 * C * r) := by
    exact mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left hvr (by positivity))) (by positivity)
  have h5 : 0 ≤ C ^ 3 * r := by positivity
  linarith

/-- **Upper bound at an edge**, in the whole half-disc. The constants depend on `C` only. -/
@[blueprint "thm:cubic-edge-upper"
  (title := /-- Upper bound at an edge -/)
  (statement := /-- For every $C$ there are $\delta_0,K>0$ such that every cubic branch $\Theta$ with constant $C$ and $\alpha=0$, \cref{def:cubic-branch}, satisfies $|\Theta(w)|\le K\Psi_{|\sigma|^3}(|w|)$, \cref{def:edge-size}, for $\operatorname{Im}w\ge0$ and $|w|\le\min(\delta,\delta_0)$. -/)
  (proof := /-- If $64C^3|w|\ge|\sigma|^3$, use $|\Theta|\le C|w|^{1/3}$. Otherwise $|\Theta|<\frac{|\sigma|}{2C}$ by \cref{lem:cubic-edge-stay}, with the radius of \cref{lem:cubic-branch-small}, and $|\sigma||\Theta|^2\le4C|w|$ by \cref{lem:cubic-edge-near}. Conclude with \cref{lem:edge-size-pow}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_le_edgeSize (C : ℝ) : ∃ δ₀ K : ℝ, 0 < δ₀ ∧ 0 < K ∧
    ∀ {Θ : ℂ → ℂ} {σ τ c δ : ℝ}, IsBranch Θ 0 σ τ c δ C → ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ δ →
      ‖w‖ ≤ δ₀ → ‖Θ w‖ ≤ K * edgeSize (|σ| ^ 3) ‖w‖ := by
  rcases lt_or_ge C 1 with hC | hC
  · exact ⟨1, 1, one_pos, one_pos, fun h ↦ absurd h.one_le (not_le.2 hC)⟩
  have hC0 : 0 < C := by linarith
  obtain ⟨δ₀, hδ₀, hsm'⟩ := exists_forall_norm_add_norm_le C (ε := C⁻¹ ^ 4 / 10 ^ 5) (by positivity)
  refine ⟨δ₀, 5 * C ^ 2, hδ₀, by positivity, fun {Θ σ τ c δ} h w hw hδ hw₀ ↦ ?_⟩
  have hsm (v : ℂ) (hv : 0 ≤ v.im) (hvw : ‖v‖ ≤ ‖w‖) :=
    hsm' h v hv (hvw.trans hδ) (hvw.trans hw₀)
  have hσ := abs_nonneg σ
  have hw' := norm_nonneg w
  obtain ⟨h1, h2⟩ := edgeSize_nonneg_and_pow (pow_nonneg hσ 3) hw'
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
  rw [mul_pow, h2, mul_div_assoc', show (5 * C ^ 2) ^ 6 = 15625 * C ^ 12 by ring]
  rcases eq_or_lt_of_le hw' with hw0 | hw0
  · have : w = 0 := norm_eq_zero.1 hw0.symm
    simp [this, h.map_zero]
  rw [le_div_iff₀ (by positivity)]
  have hC3 : C ^ 3 ≤ C ^ 12 := pow_le_pow_right₀ hC (by norm_num)
  have hC9 : C ^ 9 ≤ C ^ 12 := pow_le_pow_right₀ hC (by norm_num)
  have hC6 : C ^ 6 ≤ C ^ 9 := pow_le_pow_right₀ hC (by norm_num)
  rcases lt_or_ge (64 * C ^ 3 * ‖w‖) (|σ| ^ 3) with hlt | hge
  · have h3 := h.sq_mul_le_of_norm_le hw hδ (hsm w hw le_rfl)
      (h.norm_lt_of_near hδ hsm hlt hw le_rfl).le
    have h4 : ‖w‖ ≤ |σ| ^ 3 := by
      have : ‖w‖ ≤ 64 * C ^ 3 * ‖w‖ :=
        le_mul_of_one_le_left hw' (by linarith [one_le_pow₀ hC (n := 3)])
      linarith
    calc ‖Θ w‖ ^ 6 * (|σ| ^ 3 + ‖w‖) ≤ ‖Θ w‖ ^ 6 * (|σ| ^ 3 + |σ| ^ 3) := by gcongr
      _ = 2 * (‖Θ w‖ ^ 2 * |σ|) ^ 3 := by ring
      _ ≤ 2 * (4 * C * ‖w‖) ^ 3 := by gcongr
      _ = 128 * C ^ 3 * ‖w‖ ^ 3 := by ring
      _ ≤ 15625 * C ^ 12 * ‖w‖ ^ 3 := by gcongr; norm_num
  · have h3 : ‖Θ w‖ ^ 6 ≤ C ^ 6 * ‖w‖ ^ 2 := by
      calc _ ≤ (C * ‖w‖ ^ (3⁻¹ : ℝ)) ^ 6 := by gcongr; exact h.norm_le w hw hδ
        _ = C ^ 6 * ((‖w‖ ^ (3⁻¹ : ℝ)) ^ 3) ^ 2 := by ring
        _ = _ := by
          have := Real.rpow_inv_natCast_pow hw' (n := 3) (by norm_num)
          rw [Nat.cast_ofNat] at this
          rw [this]
    calc ‖Θ w‖ ^ 6 * (|σ| ^ 3 + ‖w‖) ≤ C ^ 6 * ‖w‖ ^ 2 * (64 * C ^ 3 * ‖w‖ + ‖w‖) := by gcongr
      _ = (64 * C ^ 9 + C ^ 6) * ‖w‖ ^ 3 := by ring
      _ ≤ 15625 * C ^ 12 * ‖w‖ ^ 3 := by gcongr; linarith [pow_nonneg hC0.le 9]

end IsBranch

end CubicEquation

end

end

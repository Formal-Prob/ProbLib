/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Architect
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Continuous branches of a perturbed cubic equation

Near a point `τ₀` of the support of the density of states with small density, the component `Θ` of
`m(τ₀ + w) - m(τ₀)` in the bad direction is a continuous function of `w` in a closed half-disc and
satisfies `((Θ + iα)² + α²) (σ + τ (Θ + iα)) = -c w + error`. The number `α ≥ 0` is the size of
`Im m(τ₀)`, and `α + Im Θ ≥ 0`. This file collects these properties in a structure and proves the
estimates of the error that are common to all cases.

## Main definitions

* `CubicEquation.IsBranch`: a continuous branch of the perturbed cubic equation.

## Main statements

* `CubicEquation.IsBranch.exists_norm_error_le`: the equation with a relative error, and the size of
  `w`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Chapter 9.
-/

@[expose] public section

noncomputable section

open Set Filter Complex
open scoped Topology

namespace CubicEquation

/-- A continuous function `Θ` on the closed half-disc of radius `δ` with `Θ 0 = 0` and
`α + Im Θ ≥ 0` that satisfies the cubic equation with coefficients `σ` and `τ`, base value `iα`, right
side `-c w` and the error of the quadratic vector equation. All bounds have the constant `C ≥ 1`. The
condition `C⁻¹ ≤ τ + 2 σ²` says that the cubic does not degenerate. -/
@[blueprint "def:cubic-branch"
  (title := /-- Branch of the cubic equation -/)
  (statement := /-- Let $\alpha,\sigma,\tau,c,\delta\in\mathbb R$ and $C\ge1$. A function $\Theta\colon\mathbb C\to\mathbb C$ is a \emph{cubic branch} with these data if $\alpha\ge0$, $|\sigma|,|\tau|\le C$, $\tau+2\sigma^2\ge C^{-1}$, $C^{-1}\le c\le C$, $\Theta(0)=0$, and on the half-disc $\{\operatorname{Im}w\ge0,|w|\le\delta\}$ it is continuous and satisfies $|\Theta|\le C|w|^{1/3}$, $\alpha+\operatorname{Im}\Theta\ge0$ and \[\bigl|\bigl((\Theta+i\alpha)^2+\alpha^2\bigr)\bigl(\sigma+\tau(\Theta+i\alpha)\bigr)+cw\bigr|\le C\bigl(|\Theta|(|\Theta|+\alpha)^3+(\alpha+|\Theta|+|w|)|w|\bigr).\] -/)]
structure IsBranch (Θ : ℂ → ℂ) (α σ τ c δ C : ℝ) : Prop where
  one_le : 1 ≤ C
  alpha_nonneg : 0 ≤ α
  abs_sigma_le : |σ| ≤ C
  abs_tau_le : |τ| ≤ C
  inv_le : C⁻¹ ≤ τ + 2 * σ ^ 2
  inv_le_c : C⁻¹ ≤ c
  c_le : c ≤ C
  map_zero : Θ 0 = 0
  continuousOn : ContinuousOn Θ {w | 0 ≤ w.im ∧ ‖w‖ ≤ δ}
  norm_le : ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ δ → ‖Θ w‖ ≤ C * ‖w‖ ^ (3⁻¹ : ℝ)
  im_nonneg : ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ δ → 0 ≤ α + (Θ w).im
  equation : ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ δ →
    ‖((Θ w + I * α) ^ 2 + α ^ 2) * (σ + τ * (Θ w + I * α)) + c * w‖ ≤
      C * (‖Θ w‖ * (‖Θ w‖ + α) ^ 3 + (α + ‖Θ w‖ + ‖w‖) * ‖w‖)

namespace IsBranch

variable {Θ : ℂ → ℂ} {α σ τ c δ C : ℝ} {w : ℂ}

/-- One of the two coefficients is bounded below. -/
@[blueprint "lem:cubic-branch-dichotomy"
  (title := /-- One of the coefficients is bounded below -/)
  (statement := /-- For a cubic branch, \cref{def:cubic-branch}, $\tau\ge(2C)^{-1}$ or $|\sigma|\ge(2C)^{-1}$. -/)
  (proof := /-- If $|\sigma|<(2C)^{-1}$, then $2\sigma^2\le(2C)^{-1}$ because $C\ge1$. -/)
  (latexEnv := "lemma")]
theorem le_tau_or_le_abs_sigma (h : IsBranch Θ α σ τ c δ C) :
    C⁻¹ / 2 ≤ τ ∨ C⁻¹ / 2 ≤ |σ| := by
  by_contra! hc
  have h1 : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.one_le
  have h0 := abs_nonneg σ
  have h2 : σ ^ 2 ≤ C⁻¹ / 2 * (1 / 2) := by
    rw [← sq_abs, sq]; exact mul_le_mul hc.2.le (by linarith) h0 (by linarith)
  linarith [h.inv_le]

/-- Consequences of the smallness condition of this file. -/
-- leanbrowse: supporting = the choice of constants
@[blueprint "lem:cubic-branch-constants"
  (title := /-- The smallness condition -/)
  (statement := /-- If $C\ge1$ and $0\le s\le(10^5C^4)^{-1}$, then $C^3s\le(10^5C)^{-1}$ and $2C^2s\le1$. -/)
  (proof := /-- Elementary. -/)
  (latexEnv := "lemma")]
theorem pow_mul_le_of_le {s : ℝ} (hC : 1 ≤ C) (hs0 : 0 ≤ s) (hs : s ≤ C⁻¹ ^ 4 / 10 ^ 5) :
    C ^ 3 * s ≤ C⁻¹ / 10 ^ 5 ∧ 2 * C ^ 2 * s ≤ 1 := by
  have hC0 : 0 < C := by linarith
  have hi1 : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
  have hCs : C ^ 3 * s ≤ C⁻¹ / 10 ^ 5 := by
    calc _ ≤ C ^ 3 * (C⁻¹ ^ 4 / 10 ^ 5) := by gcongr
      _ = _ := by field_simp
  have : C ^ 2 * s ≤ C ^ 3 * s :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (by norm_num)) hs0
  exact ⟨hCs, by linarith⟩

/-- The size of the cubic. -/
@[blueprint "lem:cubic-branch-size"
  (title := /-- The size of the cubic -/)
  (statement := /-- Let $C\ge1$, $\alpha\ge0$, $|\tau|\le C$, $\theta\in\mathbb C$ and $r=|\theta|+\alpha$. Then $|((\theta+i\alpha)^2+\alpha^2)(\sigma+\tau(\theta+i\alpha))|\le2C|\theta|r(|\sigma|+r)$. -/)
  (proof := /-- We have $(\theta+i\alpha)^2+\alpha^2=\theta(\theta+2i\alpha)$. -/)
  (latexEnv := "lemma")]
private theorem norm_cubic_le {θ : ℂ} (hC : 1 ≤ C) (hα : 0 ≤ α) (hτ : |τ| ≤ C) :
    ‖((θ + I * α) ^ 2 + α ^ 2) * (σ + τ * (θ + I * α))‖ ≤
      ‖θ‖ * (2 * (‖θ‖ + α)) * (C * (|σ| + (‖θ‖ + α))) := by
  have hn0 : 0 ≤ ‖θ‖ := norm_nonneg _
  have hσ := abs_nonneg σ
  have hα' : ‖I * (α : ℂ)‖ = α := by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hα]
  have h1 : ‖(θ + I * α) ^ 2 + α ^ 2‖ ≤ ‖θ‖ * (2 * (‖θ‖ + α)) := by
    have e : (θ + I * α) ^ 2 + α ^ 2 = θ * (θ + 2 * (I * α)) := by
      linear_combination (α : ℂ) ^ 2 * I_sq
    rw [e]
    refine norm_mul_le_of_le le_rfl ((norm_add_le _ _).trans ?_)
    rw [norm_mul, hα', RCLike.norm_ofNat]
    linarith
  have h2 : ‖(σ : ℂ) + τ * (θ + I * α)‖ ≤ C * (|σ| + (‖θ‖ + α)) := by
    refine (norm_add_le_of_le (norm_real σ).le (norm_mul_le_of_le
      ((norm_real τ).trans_le hτ) (norm_add_le_of_le le_rfl hα'.le))).trans ?_
    rw [Real.norm_eq_abs]
    nlinarith
  exact norm_mul_le_of_le h1 h2

/-- **The equation with a relative error.** -/
@[blueprint "prop:cubic-branch-error"
  (title := /-- The cubic equation with a relative error -/)
  (statement := /-- For a cubic branch, \cref{def:cubic-branch}, let $\operatorname{Im}w\ge0$, $|w|\le\delta$, $r=|\Theta(w)|+\alpha$ and $2C^2(r+|w|)\le1$. Then $|w|\le6C^2|\Theta|r(|\sigma|+r)$, and the left side of the equation is $-cw+e$ with $|e|\le7C^3(r+|w|)|\Theta|r(|\sigma|+r)$. -/)
  (proof := /-- We have $|(\Theta+i\alpha)^2+\alpha^2|=|\Theta||\Theta+2i\alpha|\le2|\Theta|r$. Hence $c|w|\le2C|\Theta|r(|\sigma|+r)+C|\Theta|r^3+C(r+|w|)|w|$, and the last term is at most $\frac12C^{-1}|w|$. Insert the bound for $|w|$ into the error. -/)
  (latexEnv := "proposition")]
theorem exists_norm_error_le (h : IsBranch Θ α σ τ c δ C) (hw : 0 ≤ w.im) (hδ : ‖w‖ ≤ δ)
    (hs : 2 * C ^ 2 * (‖Θ w‖ + α + ‖w‖) ≤ 1) :
    ‖w‖ ≤ 6 * C ^ 2 * (‖Θ w‖ * (‖Θ w‖ + α) * (|σ| + (‖Θ w‖ + α))) ∧
      ∃ e : ℂ, ((Θ w + I * α) ^ 2 + α ^ 2) * (σ + τ * (Θ w + I * α)) = -(c * w) + e ∧
        ‖e‖ ≤ 7 * C ^ 3 * (‖Θ w‖ + α + ‖w‖) *
          (‖Θ w‖ * (‖Θ w‖ + α) * (|σ| + (‖Θ w‖ + α))) := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hα := h.alpha_nonneg
  have heq := h.equation w hw hδ
  set θ := Θ w
  set n := ‖θ‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
  set r := n + α with hr
  have hr0 : 0 ≤ r := by positivity
  have hσ := abs_nonneg σ
  set P := n * r * (|σ| + r)
  have hP0 : 0 ≤ P := by positivity
  have hr1 : r ≤ 1 := by nlinarith [one_le_pow₀ hC (n := 2)]
  have h3 := norm_cubic_le (θ := θ) (σ := σ) hC hα h.abs_tau_le
  have h4 : n * r ^ 3 ≤ P * r := by
    have : 0 ≤ n * r * |σ| * r := by positivity
    nlinarith
  have h5 : ‖(c : ℂ) * w‖ ≤ n * (2 * r) * (C * (|σ| + r)) +
      C * (n * r ^ 3 + (α + n + ‖w‖) * ‖w‖) := by
    have := norm_sub_le_of_le heq h3
    rw [add_sub_cancel_left] at this
    linarith
  have h6 : C⁻¹ * ‖w‖ ≤ ‖(c : ℂ) * w‖ := by
    rw [norm_mul, norm_real]
    exact mul_le_mul_of_nonneg_right (h.inv_le_c.trans (le_abs_self c)) hw0
  have h7 : ‖w‖ ≤ 6 * C ^ 2 * P := by
    have h8 : ‖w‖ = C * (C⁻¹ * ‖w‖) := by field_simp
    have h9 : C * (C⁻¹ * ‖w‖) ≤ C * (2 * C * P + C * (P * r + (r + ‖w‖) * ‖w‖)) := by
      refine mul_le_mul_of_nonneg_left (h6.trans (h5.trans ?_)) hC0.le
      have : (α + n + ‖w‖) = r + ‖w‖ := by rw [hr]; ring
      rw [this]
      have := mul_le_mul_of_nonneg_left h4 hC0.le
      linarith [show n * (2 * r) * (C * (|σ| + r)) = 2 * C * P by simp only [P]; ring]
    have h10 : C ^ 2 * (r + ‖w‖) * ‖w‖ ≤ 1 / 2 * ‖w‖ :=
      mul_le_mul_of_nonneg_right (by linarith) hw0
    have h11 : C ^ 2 * (P * r) ≤ C ^ 2 * P :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hP0 hr1) (by positivity)
    nlinarith
  refine ⟨h7, _, (neg_add_cancel_left _ _).symm, ?_⟩
  rw [add_comm]
  refine heq.trans ?_
  have h12 : (α + n + ‖w‖) * ‖w‖ ≤ (r + ‖w‖) * (6 * C ^ 2 * P) := by
    rw [show α + n = r by rw [hr]; ring]
    exact mul_le_mul_of_nonneg_left h7 (by positivity)
  have h13 : P * r ≤ C ^ 2 * ((r + ‖w‖) * P) := by
    have : P * r ≤ (r + ‖w‖) * P := by nlinarith
    exact this.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC))
  calc C * (n * r ^ 3 + (α + n + ‖w‖) * ‖w‖)
      ≤ C * (C ^ 2 * ((r + ‖w‖) * P) + (r + ‖w‖) * (6 * C ^ 2 * P)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add (h4.trans h13) h12) hC0.le
    _ = _ := by ring

/-- The branch is small near the base point. -/
@[blueprint "lem:cubic-branch-small"
  (title := /-- The branch is small near the base point -/)
  (statement := /-- For all $C\ge0$ and $\varepsilon>0$ there is $\delta_0>0$ such that every cubic branch with constant $C$, \cref{def:cubic-branch}, satisfies $|\Theta(w)|+|w|\le\varepsilon$ if $\operatorname{Im}w\ge0$ and $|w|\le\min(\delta,\delta_0)$. -/)
  (proof := /-- Use $|\Theta(w)|\le C|w|^{1/3}$. -/)
  (latexEnv := "lemma")]
theorem exists_forall_norm_add_norm_le (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {Θ : ℂ → ℂ} {α σ τ c δ : ℝ}, IsBranch Θ α σ τ c δ C →
      ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ δ → ‖w‖ ≤ δ₀ → ‖Θ w‖ + ‖w‖ ≤ ε := by
  have h1 : Continuous fun x : ℝ ↦ |C| * |x| ^ (3⁻¹ : ℝ) + |x| :=
    (continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).comp continuous_abs)).add
      continuous_abs
  have h2 := (h1.tendsto 0).eventually_lt_const (u := ε) (by simpa using hε)
  obtain ⟨d, hd, hdε⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨d / 2, by positivity, fun {Θ α σ τ c δ} h w hw hδ hw0 ↦ ?_⟩
  have h3 := hdε (y := ‖w‖) (by rw [Real.dist_eq, sub_zero, abs_norm]; linarith)
  rw [abs_norm] at h3
  have h4 := (h.norm_le w hw hδ).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  linarith

end IsBranch

end CubicEquation

end

end

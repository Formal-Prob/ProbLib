/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.Branch

import Architect

/-!
# Branches of the cubic equation with a large quadratic coefficient

Let `Θ` be a branch of the cubic equation whose coefficient `σ` is bounded away from zero. Near the base point
the quadratic term dominates the cubic term, and the increment of the branch is bounded by a square root.

## Main statements

* `CubicEquation.IsBranch.exists_forall_norm_sq_le`: `Θ` is Hölder continuous at the base point with
  exponent `1/2`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019]

## Tags

quadratic vector equation, cubic equation, spectral edge, square root
-/

public section

open Complex

namespace CubicEquation

variable {Θ : ℂ → ℂ} {α σ τ c δ C : ℝ}

/-- A point of the upper half-plane `Im θ ≥ -α` is not close to `-2iα`. -/
@[blueprint "lem:norm-add-two-mul-lower"
  (title := /-- Distance to $-2i\alpha$ -/)
  (statement := /-- If $\alpha\ge0$ and $\alpha+\operatorname{Im}\theta\ge0$, then $|\theta|+\alpha\le2|\theta+2i\alpha|$. -/)
  (proof := /-- $|\theta+2i\alpha|^2-|\theta|^2=4\alpha(\alpha+\operatorname{Im}\theta)\ge0$, and $\operatorname{Im}\theta+2\alpha\ge\alpha$. -/)
  (latexEnv := "lemma")]
private theorem norm_add_le_two_mul_norm {θ : ℂ} (hα : 0 ≤ α) (h : 0 ≤ α + θ.im) :
    ‖θ‖ + α ≤ 2 * ‖θ + 2 * I * α‖ := by
  have e : ‖θ + 2 * I * α‖ ^ 2 = θ.re ^ 2 + (θ.im + 2 * α) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
  have e' : ‖θ‖ ^ 2 = θ.re ^ 2 + θ.im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have g1 : ‖θ‖ ≤ ‖θ + 2 * I * α‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [e, e']; nlinarith
  have g2 : α ≤ ‖θ + 2 * I * α‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [e]; nlinarith [sq_nonneg θ.re]
  linarith

/-- **Square root bound for a branch.** If `σ` is bounded below, then a branch of the cubic equation is Hölder
continuous at the base point with exponent `1/2`. -/
-- leanbrowse: supporting = used for densities on one interval
@[blueprint "lem:cubic-branch-sqrt-bound"
  (title := /-- Square root bound for a branch -/)
  (statement := /-- For all $C$ and $c_0>0$ there are $\delta_0>0$ and $K\ge1$ such that every cubic branch $\Theta$, \cref{def:cubic-branch}, with constants $\delta,C$, $\alpha\le\delta_0$ and $|\sigma|\ge c_0$ satisfies $|\Theta(w)|^2\le K|w|$ for $\operatorname{Im}w\ge0$ and $|w|\le\min(\delta,\delta_0)$. -/)
  (proof := /-- With $T=\Theta+i\alpha$ we have $T^2+\alpha^2=\Theta(\Theta+2i\alpha)$, and $|\Theta+2i\alpha|\ge\frac12(|\Theta|+\alpha)$ by \cref{lem:norm-add-two-mul-lower}. For small $w$ and $\alpha$, \cref{lem:cubic-branch-small}, $|\sigma+\tau T|\ge\frac{c_0}2$. So the left side of the equation is at least $\frac{c_0}4|\Theta|(|\Theta|+\alpha)$, and the part $C|\Theta|(|\Theta|+\alpha)^3$ of the error is absorbed. -/)
  (latexEnv := "lemma")]
theorem IsBranch.exists_forall_norm_sq_le (C : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ δ₀ K : ℝ, 0 < δ₀ ∧ 1 ≤ K ∧ ∀ {Θ : ℂ → ℂ} {α σ τ c δ : ℝ}, IsBranch Θ α σ τ c δ C →
      α ≤ δ₀ → c₀ ≤ |σ| → ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ δ → ‖w‖ ≤ δ₀ → ‖Θ w‖ ^ 2 ≤ K * ‖w‖ := by
  rcases lt_or_ge C 1 with hC | hC
  · exact ⟨1, 1, one_pos, le_rfl, fun h ↦ absurd h.one_le hC.not_ge⟩
  have hC0 : 0 < C := by linarith
  set η := min 1 (c₀ / (16 * C))
  have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, hsm⟩ := exists_forall_norm_add_norm_le C (half_pos hη)
  refine ⟨min δ₁ (η / 2), 1 + 16 * C / c₀, by positivity,
    by linarith [show 0 ≤ 16 * C / c₀ by positivity], ?_⟩
  intro Θ α σ τ c δ h hα hσ w hw hδ hwδ
  have h1 := hsm h w hw hδ (hwδ.trans (min_le_left _ _))
  have hα0 := h.alpha_nonneg
  have h2 := h.equation w hw hδ
  have him := h.im_nonneg w hw hδ
  set x := ‖Θ w‖
  have hx : 0 ≤ x := norm_nonneg _
  have hw0 := norm_nonneg w
  set r := x + α
  have hr : 0 ≤ r := by positivity
  have hrη : r + ‖w‖ ≤ η := by linarith [hα.trans (min_le_right _ _)]
  have hr1 : r + ‖w‖ ≤ 1 := hrη.trans (min_le_left _ _)
  have hr2 : 16 * C * r ≤ c₀ := by
    have := (le_add_of_nonneg_right hw0).trans (hrη.trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have h3 : r ≤ 2 * ‖Θ w + 2 * I * α‖ := norm_add_le_two_mul_norm hα0 him
  have h4 : c₀ / 2 ≤ ‖(σ : ℂ) + τ * (Θ w + I * α)‖ := by
    have g1 : ‖(τ : ℂ) * (Θ w + I * α)‖ ≤ C * r := by
      refine norm_mul_le_of_le ((norm_real τ).trans_le h.abs_tau_le) (norm_add_le_of_le le_rfl ?_)
      rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg hα0]
    have g2 := norm_sub_le_norm_add (σ : ℂ) (τ * (Θ w + I * α))
    rw [norm_real, Real.norm_eq_abs] at g2
    linarith
  have h5 : x * (r / 2) * (c₀ / 2) ≤
      ‖((Θ w + I * α) ^ 2 + α ^ 2) * (σ + τ * (Θ w + I * α))‖ := by
    have e : (Θ w + I * α) ^ 2 + (α : ℂ) ^ 2 = Θ w * (Θ w + 2 * I * α) := by
      ring_nf; rw [I_sq]; ring
    rw [e, norm_mul, norm_mul]
    gcongr
    linarith
  have h6 : ‖((Θ w + I * α) ^ 2 + α ^ 2) * (σ + τ * (Θ w + I * α))‖ ≤
      C * (x * r ^ 3 + (α + x + ‖w‖) * ‖w‖) + C * ‖w‖ := by
    have g := norm_sub_le_of_le h2 (norm_mul_le_of_le ((norm_real c).trans_le
      (abs_le.2 ⟨by linarith [(inv_pos.2 hC0).trans_le h.inv_le_c], h.c_le⟩)) (le_refl ‖w‖))
    rwa [add_sub_cancel_right] at g
  have h7 : C * (x * r ^ 3) ≤ x * r * (c₀ / 16) := by
    have : r ^ 3 ≤ r * r := by nlinarith [mul_nonneg hr hr]
    calc C * (x * r ^ 3) ≤ C * (x * (r * r)) := by gcongr
      _ = x * r * (16 * C * r) / 16 := by ring
      _ ≤ x * r * c₀ / 16 := by gcongr
      _ = _ := by ring
  have h8 : C * ((α + x + ‖w‖) * ‖w‖) ≤ C * ‖w‖ := by
    gcongr; exact mul_le_of_le_one_left hw0 (by linarith)
  have h9 : x * r * c₀ ≤ 16 * C * ‖w‖ := by nlinarith
  have h10 : x ^ 2 ≤ x * r := by nlinarith
  calc x ^ 2 ≤ 16 * C / c₀ * ‖w‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
        exact (mul_le_mul_of_nonneg_right h10 hc₀.le).trans h9
    _ ≤ _ := by gcongr; linarith

end CubicEquation

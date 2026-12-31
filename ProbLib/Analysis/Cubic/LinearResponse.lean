/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.Branch

import Architect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import ProbLib.Analysis.Cubic.CubeRoot

/-!
# The slope of a branch of the cubic equation

Let `Θ` be a branch of the perturbed cubic equation with a small base value `α > 0`. For small real
`s`, `Θ s * (2iα (σ + iατ)) = -c s + error`. The imaginary part of `-c s / (2iα (σ + iατ))` has the
sign of `σ s`, so close to `0` the imaginary part of `Θ` increases in the direction of the sign of
`σ` if `|σ|` is at least a large multiple of `α²`.

## Main statements

* `CubicEquation.IsBranch.exists_forall_linear_response`: the slope of the branch.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Chapter 9. The proof is different from the one in the paper.
-/

public section

open Complex

namespace CubicEquation

namespace IsBranch

variable {Θ : ℂ → ℂ} {α σ τ c δ C : ℝ}

/-- The linear part of the equation at a point `s` at which the branch is much smaller than `α`. -/
@[blueprint "lem:linear-response-equation"
  (title := /-- The linear part of the equation -/)
  (statement := /-- Let $\Theta$ be a cubic branch, \cref{def:cubic-branch}, $\alpha\le1$, $s\in\mathbb R$, $|s|\le\min(\delta,\alpha)$ and $|\Theta(s)|\le\alpha^3$. Then $|\Theta(s)\,2i\alpha(\sigma+i\alpha\tau)+cs|\le13C\alpha^3|\Theta(s)|+3C\alpha|s|$. -/)
  (proof := /-- With $\theta=\Theta(s)$ the left side of the equation is $2i\alpha(\sigma+i\alpha\tau)\theta+(\sigma+3i\alpha\tau+\tau\theta)\theta^2+cs$. The terms with $\theta^2$ are at most $5C\alpha^3|\theta|$, and the error of the equation is at most $C(8\alpha^3|\theta|+3\alpha|s|)$. -/)
  (latexEnv := "lemma")]
private theorem norm_linear_le (h : IsBranch Θ α σ τ c δ C) (hα1 : α ≤ 1) {s : ℝ}
    (hδ : |s| ≤ δ) (hsα : |s| ≤ α) (hΘ : ‖Θ s‖ ≤ α ^ 3) :
    ‖Θ s * (2 * I * α * (σ + I * α * τ)) + c * s‖ ≤
      13 * C * α ^ 3 * ‖Θ s‖ + 3 * C * α * |s| := by
  have hα := h.alpha_nonneg
  have hC := h.one_le
  have hC0 : 0 ≤ C := by linarith
  have hn : ‖(s : ℂ)‖ = |s| := norm_real s
  have h1 := h.equation s (by simp) (hn.trans_le hδ)
  rw [hn] at h1
  have hΘα : ‖Θ s‖ ≤ α := hΘ.trans (pow_le_of_le_one hα hα1 (by norm_num))
  have h2 : ‖Θ s ^ 2 * (σ + 3 * I * α * τ + τ * Θ s)‖ ≤
      ‖Θ s‖ * α ^ 3 * (C + 3 * 1 * C + C * 1) := by
    refine norm_mul_le_of_le ?_ (norm_add_le_of_le (norm_add_le_of_le ?_ ?_) ?_)
    · rw [norm_pow, sq]; gcongr
    · rw [norm_real]; exact h.abs_sigma_le
    · rw [norm_mul, norm_mul, norm_mul, norm_I, norm_real, norm_real, Real.norm_of_nonneg hα]
      have := h.abs_tau_le
      norm_num
      gcongr
      linarith
    · exact norm_mul_le_of_le ((norm_real τ).trans_le h.abs_tau_le) (hΘα.trans hα1)
  have e : Θ s * (2 * I * α * (σ + I * α * τ)) + c * s =
      ((Θ s + I * α) ^ 2 + α ^ 2) * (σ + τ * (Θ s + I * α)) + c * s -
        Θ s ^ 2 * (σ + 3 * I * α * τ + τ * Θ s) := by
    linear_combination (-(α ^ 2 * σ) - α ^ 2 * τ * Θ s - I * α ^ 3 * τ : ℂ) * I_sq
  rw [e]
  refine (norm_sub_le_of_le h1 h2).trans ?_
  have h3 : ‖Θ s‖ * (‖Θ s‖ + α) ^ 3 ≤ ‖Θ s‖ * (α + α) ^ 3 := by gcongr
  have h4 : (α + ‖Θ s‖ + |s|) * |s| ≤ (α + α + α) * |s| := by gcongr
  linear_combination C * h3 + C * h4

/-- Bounds for the linear coefficient. -/
@[blueprint "lem:linear-response-coefficient"
  (title := /-- The linear coefficient -/)
  (statement := /-- Let $\Theta$ be a cubic branch, \cref{def:cubic-branch}, $\alpha\le(2C)^{-1}$ and $N=|\sigma|+\alpha$. Then $N^2\le9C^2(\sigma^2+\alpha^2\tau^2)$ and $\sigma^2+\alpha^2\tau^2\le C^2N^2$. -/)
  (proof := /-- By \cref{lem:cubic-branch-dichotomy}, $\tau\ge(2C)^{-1}$ or $|\sigma|\ge(2C)^{-1}\ge\alpha$. -/)
  (latexEnv := "lemma")]
private theorem sq_add_sq_bounds (h : IsBranch Θ α σ τ c δ C) (hα : α ≤ C⁻¹ / 2) :
    (|σ| + α) ^ 2 ≤ 9 * C ^ 2 * (σ ^ 2 + α ^ 2 * τ ^ 2) ∧
      σ ^ 2 + α ^ 2 * τ ^ 2 ≤ C ^ 2 * (|σ| + α) ^ 2 := by
  have hα0 := h.alpha_nonneg
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hC2 := one_le_pow₀ hC (n := 2)
  have hσ := abs_nonneg σ
  have hσ2 : σ ^ 2 ≤ C ^ 2 * σ ^ 2 := le_mul_of_one_le_left (sq_nonneg σ) hC2
  rw [← sq_abs σ] at hσ2 ⊢
  constructor
  · rcases h.le_tau_or_le_abs_sigma with h1 | h1
    · have h2 : 1 ≤ 4 * (C ^ 2 * τ ^ 2) := by
        have : 1 ≤ 2 * (C * τ) := by
          calc (1 : ℝ) = 2 * (C * (C⁻¹ / 2)) := by field_simp
            _ ≤ _ := by gcongr
        nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg α)
      nlinarith [sq_nonneg (|σ| - α)]
    · have h2 : (|σ| + α) ^ 2 ≤ (2 * |σ|) ^ 2 := by gcongr; linarith
      have : 0 ≤ C ^ 2 * (α ^ 2 * τ ^ 2) := by positivity
      linarith [sq_nonneg |σ|]
  · have h1 : τ ^ 2 ≤ C ^ 2 := sq_le_sq.2 (h.abs_tau_le.trans (le_abs_self C))
    have h2 : α ^ 2 * τ ^ 2 ≤ α ^ 2 * C ^ 2 := by gcongr
    have h3 : 0 ≤ C ^ 2 * (|σ| * α) := by positivity
    linarith

/-- The imaginary part of a quotient of complex numbers in real variables. -/
@[blueprint "lem:linear-response-quotient"
  (title := /-- The imaginary part of a quotient -/)
  (statement := /-- Let $\theta\in\mathbb C$ and let $\alpha,\sigma,\tau,r$ be real, and $e=\theta\,2i\alpha(\sigma+i\alpha\tau)+r$. Then $4\alpha^2(\sigma^2+\alpha^2\tau^2)\operatorname{Im}\theta=2\alpha(\sigma r-\sigma\operatorname{Re}e-\alpha\tau\operatorname{Im}e)$. -/)
  (proof := /-- Take real and imaginary parts. -/)
  (latexEnv := "lemma")]
private theorem mul_im_eq {θ e : ℂ} {r : ℝ}
    (he : e = θ * (2 * I * α * (σ + I * α * τ)) + r) :
    4 * α ^ 2 * (σ ^ 2 + α ^ 2 * τ ^ 2) * θ.im =
      2 * α * (σ * r - σ * e.re - α * τ * e.im) := by
  have h1 : e.re = -(2 * α ^ 2 * τ * θ.re) - 2 * α * σ * θ.im + r := by
    rw [he]; simp; ring
  have h2 : e.im = 2 * α * σ * θ.re - 2 * α ^ 2 * τ * θ.im := by
    rw [he]; simp; ring
  rw [h1, h2]
  ring

/-- Consequences of the smallness of `α`. -/
@[blueprint "lem:linear-response-small"
  (title := /-- A small base value -/)
  (statement := /-- If $C\ge1$ and $39C^2\alpha\le1$, then $\alpha\le1$ and $\alpha\le(2C)^{-1}$. -/)
  (proof := /-- Clear. -/)
  (latexEnv := "lemma")]
private theorem le_one_and_le_half (hC : 1 ≤ C) (hα : 39 * C ^ 2 * α ≤ 1) :
    α ≤ 1 ∧ α ≤ C⁻¹ / 2 := by
  have hC0 : 0 < C := by linarith
  have hC1 : C ≤ C ^ 2 := le_self_pow₀ hC (by norm_num)
  constructor
  · nlinarith
  · rw [← mul_le_mul_iff_right₀ (show 0 < 2 * C by positivity),
      show 2 * C * (C⁻¹ / 2) = 1 by field_simp]
    nlinarith

/-- The size of the branch and of the error at one point. -/
@[blueprint "lem:linear-response-size"
  (title := /-- The size of the branch at one point -/)
  (statement := /-- In the setting of \cref{lem:linear-response-equation} let $0<\alpha\le(39C^2)^{-1}$, $N=|\sigma|+\alpha$, and let $e$ be the number whose absolute value is estimated there. Then $\alpha N|\Theta(s)|\le12C^2|s|$ and $N|e|\le159C^3\alpha N|s|$. -/)
  (proof := /-- Let $q=|2\alpha(\sigma+i\alpha\tau)|\ge\frac{2\alpha N}{3C}$, \cref{lem:linear-response-coefficient,lem:linear-response-small}. By \cref{lem:linear-response-equation}, $q|\Theta|\le4C|s|+13C\alpha^3|\Theta|\le4C|s|+\frac q2|\Theta|$. This gives the first bound, and the second one follows from it. -/)
  (latexEnv := "lemma")]
private theorem norm_mul_le (h : IsBranch Θ α σ τ c δ C) (hα0 : 0 < α)
    (hα : 39 * C ^ 2 * α ≤ 1) {s : ℝ} (hδ : |s| ≤ δ) (hsα : |s| ≤ α) (hΘ : ‖Θ s‖ ≤ α ^ 3) :
    ‖Θ s‖ * (α * (|σ| + α)) ≤ 12 * C ^ 2 * |s| ∧
      (|σ| + α) * ‖Θ s * (2 * I * α * (σ + I * α * τ)) + c * s‖ ≤
        159 * C ^ 3 * (α * (|σ| + α)) * |s| := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hC2 := one_le_pow₀ hC (n := 2)
  obtain ⟨hα1, hα2⟩ := le_one_and_le_half hC hα
  have hN1 := (h.sq_add_sq_bounds hα2).1
  have hσ := abs_nonneg σ
  set N := |σ| + α
  have hN : 0 < N := by positivity
  have hαN : α ≤ N := le_add_of_nonneg_left hσ
  set x := ‖Θ s‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hE := h.norm_linear_le hα1 hδ hsα hΘ
  set e := Θ s * (2 * I * α * (σ + I * α * τ)) + c * s with he
  set S := ‖(σ + I * α * τ : ℂ)‖ with hSdef
  have hS2 : S ^ 2 = σ ^ 2 + α ^ 2 * τ ^ 2 := by
    rw [hSdef, ← normSq_eq_norm_sq, normSq_apply]; simp; ring
  have hNS : N ≤ 3 * C * S :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rw [mul_pow, hS2, mul_pow]; linarith)
  have hxS : 2 * α * S * x ≤ C * |s| + (13 * C * α ^ 3 * x + 3 * C * α * |s|) := by
    have h1 : ‖Θ s * (2 * I * α * (σ + I * α * τ))‖ = 2 * α * S * x := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_I, norm_real, Real.norm_of_nonneg hα0.le,
        norm_ofNat]
      ring
    rw [← h1, show Θ s * (2 * I * α * (σ + I * α * τ)) = -(c * s) + e by rw [he]; ring]
    refine norm_add_le_of_le ?_ hE
    rw [norm_neg, norm_mul, norm_real, norm_real, Real.norm_of_nonneg
      ((inv_pos.2 hC0).le.trans h.inv_le_c)]
    exact mul_le_mul_of_nonneg_right h.c_le (abs_nonneg s)
  have hs := abs_nonneg s
  have hx : x * (α * N) ≤ 12 * C ^ 2 * |s| := by
    have h1 : 39 * C ^ 2 * α * (α ^ 2 * x) ≤ 1 * (α * N * x) := by
      gcongr
      rw [sq]; gcongr
    have h2 : α * N * x ≤ 3 * C * (α * S * x) := by
      calc α * N * x ≤ α * (3 * C * S) * x := by gcongr
        _ = _ := by ring
    have h3 := mul_le_mul_of_nonneg_left hxS (show 0 ≤ 3 * C by positivity)
    have h4 : C ^ 2 * α * |s| ≤ C ^ 2 * 1 * |s| := by gcongr
    linarith
  refine ⟨hx, ?_⟩
  have h1 : N * ‖e‖ ≤ N * (13 * C * α ^ 3 * x + 3 * C * α * |s|) := by gcongr
  have h2 : 13 * C * α ^ 2 * (x * (α * N)) ≤ 13 * C * (α * N) * (12 * C ^ 2 * |s|) := by
    gcongr
    rw [sq]; gcongr
  have h3 : C * (α * N * |s|) ≤ C ^ 3 * (α * N * |s|) := by
    gcongr; exact le_self_pow₀ hC (by norm_num)
  linarith

/-- The slope at one point. -/
@[blueprint "lem:linear-response-point"
  (title := /-- The slope at one point -/)
  (statement := /-- In the setting of \cref{lem:linear-response-size} let $i\in\{1,-1\}$, $i\sigma s\ge0$ and $318C^5\alpha N\le|\sigma|$. Then $|\sigma||s|\le4C^3\,i\operatorname{Im}\Theta(s)\,\alpha N^2$. -/)
  (proof := /-- Let $q=|2\alpha(\sigma+i\alpha\tau)|$. By \cref{lem:linear-response-quotient,lem:linear-response-size}, $q^2\,i\operatorname{Im}\Theta\ge2\alpha(C^{-1}|\sigma||s|-CN|e|)\ge\alpha C^{-1}|\sigma||s|$. Use $q^2\le4C^2\alpha^2N^2$, \cref{lem:linear-response-coefficient,lem:linear-response-small}. -/)
  (latexEnv := "lemma")]
private theorem slope_at (h : IsBranch Θ α σ τ c δ C) (hα0 : 0 < α)
    (hα : 39 * C ^ 2 * α ≤ 1) {s : ℝ} (hδ : |s| ≤ δ) (hsα : |s| ≤ α) (hΘ : ‖Θ s‖ ≤ α ^ 3)
    {i : ℝ} (hi : i = 1 ∨ i = -1) (his : 0 ≤ i * (σ * s))
    (hσN : 318 * C ^ 5 * (α * (|σ| + α)) ≤ |σ|) :
    |σ| * |s| ≤ 4 * C ^ 3 * (i * (Θ s).im * (α * (|σ| + α) ^ 2)) := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hN2 := (h.sq_add_sq_bounds (le_one_and_le_half hC hα).2).2
  have hNe := (h.norm_mul_le hα0 hα hδ hsα hΘ).2
  have hσ := abs_nonneg σ
  set N := |σ| + α
  have hN : 0 < N := by positivity
  set e := Θ s * (2 * I * α * (σ + I * α * τ)) + c * s with he
  have hi1 : |i| = 1 := by rcases hi with rfl | rfl <;> norm_num
  have h1 := mul_im_eq (θ := Θ s) (e := e) (r := c * s) (α := α) (σ := σ) (τ := τ)
    (by rw [he]; push_cast; ring)
  have h2 : i * (σ * (c * s)) = c * (|σ| * |s|) := by
    rw [← abs_mul, ← one_mul |σ * s|, ← hi1, ← abs_mul, abs_of_nonneg his]; ring
  have h3 : |i * (σ * e.re + α * τ * e.im)| ≤ C * (N * ‖e‖) := by
    rw [abs_mul, hi1, one_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hα0]
    calc _ ≤ C * |σ| * ‖e‖ + α * C * ‖e‖ := by
          gcongr
          · exact le_mul_of_one_le_left hσ hC
          · exact abs_re_le_norm e
          · exact h.abs_tau_le
          · exact abs_im_le_norm e
      _ = _ := by ring
  have h4 : 0 ≤ |σ| * |s| := by positivity
  have h5 : C⁻¹ * (|σ| * |s|) ≤ c * (|σ| * |s|) := by gcongr; exact h.inv_le_c
  have h6 : C * (N * ‖e‖) ≤ C⁻¹ / 2 * (|σ| * |s|) := by
    calc _ ≤ C * (159 * C ^ 3 * (α * N) * |s|) := by gcongr
      _ = C⁻¹ / 2 * (318 * C ^ 5 * (α * N) * |s|) := by field_simp; ring
      _ ≤ _ := by gcongr
  have h7 : α * (C⁻¹ * (|σ| * |s|)) ≤
      4 * α ^ 2 * (σ ^ 2 + α ^ 2 * τ ^ 2) * (i * (Θ s).im) := by
    have h8 : C⁻¹ / 2 * (|σ| * |s|) ≤ c * (|σ| * |s|) - i * (σ * e.re + α * τ * e.im) := by
      linarith [le_abs_self (i * (σ * e.re + α * τ * e.im))]
    have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 2 * α by positivity)
    linear_combination h9 - i * h1 - 2 * α * h2
  have h8 : 0 ≤ 4 * α ^ 2 * (σ ^ 2 + α ^ 2 * τ ^ 2) * (i * (Θ s).im) :=
    le_trans (by positivity) h7
  have hy : 0 ≤ i * (Θ s).im := by
    by_contra! hy
    have h9 : σ = 0 := by
      by_contra hσ0
      exact absurd h8 (not_le.2 (mul_neg_of_pos_of_neg (by positivity) hy))
    rw [h9, abs_zero] at hσN
    exact absurd hσN (not_le.2 (by positivity))
  have h8 : 4 * α ^ 2 * (σ ^ 2 + α ^ 2 * τ ^ 2) * (i * (Θ s).im) ≤
      4 * α ^ 2 * (C ^ 2 * N ^ 2) * (i * (Θ s).im) := by gcongr
  have h9 := mul_le_mul_of_nonneg_left (h7.trans h8) (show 0 ≤ C * α⁻¹ by positivity)
  calc |σ| * |s| = C * α⁻¹ * (α * (C⁻¹ * (|σ| * |s|))) := by field_simp
    _ ≤ _ := h9
    _ = _ := by field_simp

/-- **The slope of a cubic branch.** The constants depend on `C` only, and `ω₀` depends on the
branch. -/
@[blueprint "prop:linear-response"
  (title := /-- The slope of a cubic branch -/)
  (statement := /-- For every $C$ there are $\alpha_0>0$ and $K\ge1$ with the following property. Let $\Theta$ be a cubic branch with constant $C$, \cref{def:cubic-branch}, $\delta>0$, $0<\alpha\le\alpha_0$ and $N=|\sigma|+\alpha$. There is $\omega_0>0$ such that for real $s$ with $|s|<\omega_0$ one has $|\Theta(s)|\le\alpha$ and $\alpha N|\Theta(s)|\le K|s|$, and if $i\in\{1,-1\}$, $i\sigma s\ge0$ and $K\alpha N\le|\sigma|$, then $|\sigma||s|\le K\,i\operatorname{Im}\Theta(s)\,\alpha N^2$. -/)
  (proof := /-- Since $|\Theta(s)|\le C|s|^{1/3}$, the hypotheses of \cref{lem:linear-response-size,lem:linear-response-point} hold for small $s$, \cref{lem:cube-root-pow}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_linear_response (C : ℝ) : ∃ α₀ K : ℝ, 0 < α₀ ∧ 1 ≤ K ∧
    ∀ {Θ : ℂ → ℂ} {α σ τ c δ : ℝ}, IsBranch Θ α σ τ c δ C → 0 < δ → 0 < α → α ≤ α₀ →
      ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ s : ℝ, |s| < ω₀ →
        ‖Θ s‖ ≤ α ∧ ‖Θ s‖ * (α * (|σ| + α)) ≤ K * |s| ∧
        ∀ i : ℝ, i = 1 ∨ i = -1 → 0 ≤ i * (σ * s) → K * (α * (|σ| + α)) ≤ |σ| →
          |σ| * |s| ≤ K * (i * (Θ s).im * (α * (|σ| + α) ^ 2)) := by
  rcases lt_or_ge C 1 with hC | hC
  · exact ⟨1, 1, one_pos, le_rfl, fun h ↦ absurd h.one_le (not_le.2 hC)⟩
  have hC0 : 0 < C := by linarith
  have hC2 := one_le_pow₀ hC (n := 2)
  have hC5 := one_le_pow₀ hC (n := 5)
  have h25 : C ^ 2 ≤ C ^ 5 := pow_le_pow_right₀ hC (by norm_num)
  have h35 : C ^ 3 ≤ C ^ 5 := pow_le_pow_right₀ hC (by norm_num)
  refine ⟨(39 * C ^ 2)⁻¹, 318 * C ^ 5, by positivity, by linarith, ?_⟩
  intro Θ α σ τ c δ h hδ hα0 hα
  refine ⟨min (min δ α) ((α ^ 3 / C) ^ 3), by positivity, fun s hs ↦ ?_⟩
  have hsδ := hs.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsα := hs.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hn : ‖(s : ℂ)‖ = |s| := norm_real s
  have hΘ : ‖Θ s‖ ≤ α ^ 3 := by
    calc ‖Θ s‖ ≤ C * |s| ^ (3⁻¹ : ℝ) := hn ▸ h.norm_le s (by simp) (hn.trans_le hsδ)
      _ ≤ C * (α ^ 3 / C) := by
        gcongr
        refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
        rw [rpow_inv_three_pow (abs_nonneg s)]
        exact hs.le.trans (min_le_right _ _)
      _ = α ^ 3 := by field_simp
  have hα1 : α ≤ 1 := hα.trans (inv_le_one_of_one_le₀ (by linarith))
  have hαC : 39 * C ^ 2 * α ≤ 1 := by
    calc _ ≤ 39 * C ^ 2 * (39 * C ^ 2)⁻¹ := by gcongr
      _ = 1 := by field_simp
  refine ⟨hΘ.trans (pow_le_of_le_one hα0.le hα1 (by norm_num)),
    (h.norm_mul_le hα0 hαC hsδ hsα hΘ).1.trans ?_,
    fun i hi his hσ ↦ ?_⟩
  · gcongr; linarith
  · have h3 := h.slope_at hα0 hαC hsδ hsα hΘ hi his hσ
    have h4 : 0 ≤ i * (Θ s).im * (α * (|σ| + α) ^ 2) :=
      (mul_nonneg_iff_of_pos_left (show 0 < 4 * C ^ 3 by positivity)).1
        (le_trans (by positivity) h3)
    exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) h4)

end IsBranch

end CubicEquation

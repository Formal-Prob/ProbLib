/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

import Architect

/-!
# Stability of small solutions of a cubic equation

Suppose that `Θ` solves the cubic equation `π₃ Θ³ + π₂ Θ² + π₁ Θ = 0` up to an error `δ`. If one of
the three terms is at least three times as large as each of the other two, then the three terms add up
to at most `5 δ` in absolute value. The linear term dominates when `Θ` is small, the cubic term when
it is large, and the quadratic term in an intermediate range that may be empty.

All constants are numerical. The coefficients are complex numbers and may vanish.

## Main statements

* `CubicEquation.sum_norm_le_of_linear_dominates`,
  `CubicEquation.sum_norm_le_of_quadratic_dominates`,
  `CubicEquation.sum_norm_le_of_cubic_dominates`: the three regimes.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], proof of Theorem 2.12
* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Lemmas 4.4 and 4.5

## Tags

cubic equation, stability
-/

public section

namespace CubicEquation

/-! ### One dominant term -/

/-- If one of three vectors is at least three times as long as each of the other two, then the sum
of the three lengths is at most five times the length of the sum. -/
@[blueprint "lem:cubic-dominant-term"
  (title := /-- One dominant term -/)
  (statement := /-- If $3\|y\|\le\|x\|$ and $3\|z\|\le\|x\|$ in a normed group, then $\|x\|+\|y\|+\|z\|\le5\,\|x+y+z\|$. -/)
  (proof := /-- The sum has length at least $\|x\|-\|y\|-\|z\|\ge\frac13\|x\|$, and $\|x\|+\|y\|+\|z\|\le\frac53\|x\|$. -/)
  (latexEnv := "lemma")]
private theorem norm_add_norm_add_norm_le {E : Type*} [SeminormedAddCommGroup E] {x y z : E}
    (hy : 3 * ‖y‖ ≤ ‖x‖) (hz : 3 * ‖z‖ ≤ ‖x‖) : ‖x‖ + ‖y‖ + ‖z‖ ≤ 5 * ‖x + y + z‖ := by
  have h1 := norm_sub_le (x + y + z) (y + z)
  have h2 := norm_add_le y z
  rw [show x + y + z - (y + z) = x by abel] at h1
  linarith

variable {p₁ p₂ p₃ θ : ℂ} {δ : ℝ}

/-- **Linear regime.** If `Θ` is so small that the linear term is at least three times the quadratic
and the cubic term, then all three terms are bounded by five times the error. -/
@[blueprint "prop:cubic-linear-regime"
  (title := /-- Linear regime -/)
  (statement := /-- Let $\Theta,\pi_1,\pi_2,\pi_3\in\mathbb C$ satisfy $|\pi_3\Theta^3+\pi_2\Theta^2+\pi_1\Theta|\le\delta$. If $3|\pi_2||\Theta|\le|\pi_1|$ and $3|\pi_3||\Theta|^2\le|\pi_1|$, then $|\pi_3||\Theta|^3+|\pi_2||\Theta|^2+|\pi_1||\Theta|\le5\delta$. -/)
  (proof := /-- Multiply the two assumptions by $|\Theta|$ and apply \cref{lem:cubic-dominant-term}. -/)
  (latexEnv := "proposition")]
theorem sum_norm_le_of_linear_dominates (h : ‖p₃ * θ ^ 3 + p₂ * θ ^ 2 + p₁ * θ‖ ≤ δ)
    (h₂ : 3 * (‖p₂‖ * ‖θ‖) ≤ ‖p₁‖) (h₃ : 3 * (‖p₃‖ * ‖θ‖ ^ 2) ≤ ‖p₁‖) :
    ‖p₃‖ * ‖θ‖ ^ 3 + ‖p₂‖ * ‖θ‖ ^ 2 + ‖p₁‖ * ‖θ‖ ≤ 5 * δ := by
  have h0 := norm_nonneg θ
  have key := norm_add_norm_add_norm_le (x := p₁ * θ) (y := p₃ * θ ^ 3) (z := p₂ * θ ^ 2)
    (by rw [norm_mul, norm_mul, norm_pow]; nlinarith)
    (by rw [norm_mul, norm_mul, norm_pow]; nlinarith)
  rw [show p₁ * θ + p₃ * θ ^ 3 + p₂ * θ ^ 2 = p₃ * θ ^ 3 + p₂ * θ ^ 2 + p₁ * θ by ring] at key
  simp only [norm_mul, norm_pow] at key
  linarith

/-- **Quadratic regime.** If the quadratic term is at least three times the linear and the cubic
term, then all three terms are bounded by five times the error. -/
@[blueprint "prop:cubic-quadratic-regime"
  (title := /-- Quadratic regime -/)
  (statement := /-- Let $\Theta,\pi_1,\pi_2,\pi_3\in\mathbb C$ satisfy $|\pi_3\Theta^3+\pi_2\Theta^2+\pi_1\Theta|\le\delta$. If $3|\pi_1|\le|\pi_2||\Theta|$ and $3|\pi_3||\Theta|\le|\pi_2|$, then $|\pi_3||\Theta|^3+|\pi_2||\Theta|^2+|\pi_1||\Theta|\le5\delta$. -/)
  (proof := /-- Multiply the assumptions by $|\Theta|$ and $|\Theta|^2$ and apply \cref{lem:cubic-dominant-term}. -/)
  (latexEnv := "proposition")]
theorem sum_norm_le_of_quadratic_dominates (h : ‖p₃ * θ ^ 3 + p₂ * θ ^ 2 + p₁ * θ‖ ≤ δ)
    (h₁ : 3 * ‖p₁‖ ≤ ‖p₂‖ * ‖θ‖) (h₃ : 3 * (‖p₃‖ * ‖θ‖) ≤ ‖p₂‖) :
    ‖p₃‖ * ‖θ‖ ^ 3 + ‖p₂‖ * ‖θ‖ ^ 2 + ‖p₁‖ * ‖θ‖ ≤ 5 * δ := by
  have h0 := norm_nonneg θ
  have h0' := sq_nonneg ‖θ‖
  have key := norm_add_norm_add_norm_le (x := p₂ * θ ^ 2) (y := p₃ * θ ^ 3) (z := p₁ * θ)
    (by rw [norm_mul, norm_mul, norm_pow, norm_pow]; nlinarith)
    (by rw [norm_mul, norm_mul, norm_pow]; nlinarith)
  rw [show p₂ * θ ^ 2 + p₃ * θ ^ 3 + p₁ * θ = p₃ * θ ^ 3 + p₂ * θ ^ 2 + p₁ * θ by ring] at key
  simp only [norm_mul, norm_pow] at key
  linarith

/-- **Cubic regime.** If the cubic term is at least three times the linear and the quadratic term,
then all three terms are bounded by five times the error. -/
@[blueprint "prop:cubic-cubic-regime"
  (title := /-- Cubic regime -/)
  (statement := /-- Let $\Theta,\pi_1,\pi_2,\pi_3\in\mathbb C$ satisfy $|\pi_3\Theta^3+\pi_2\Theta^2+\pi_1\Theta|\le\delta$. If $3|\pi_1|\le|\pi_3||\Theta|^2$ and $3|\pi_2|\le|\pi_3||\Theta|$, then $|\pi_3||\Theta|^3+|\pi_2||\Theta|^2+|\pi_1||\Theta|\le5\delta$. -/)
  (proof := /-- Multiply the assumptions by $|\Theta|$ and $|\Theta|^2$ and apply \cref{lem:cubic-dominant-term}. -/)
  (latexEnv := "proposition")]
theorem sum_norm_le_of_cubic_dominates (h : ‖p₃ * θ ^ 3 + p₂ * θ ^ 2 + p₁ * θ‖ ≤ δ)
    (h₁ : 3 * ‖p₁‖ ≤ ‖p₃‖ * ‖θ‖ ^ 2) (h₂ : 3 * ‖p₂‖ ≤ ‖p₃‖ * ‖θ‖) :
    ‖p₃‖ * ‖θ‖ ^ 3 + ‖p₂‖ * ‖θ‖ ^ 2 + ‖p₁‖ * ‖θ‖ ≤ 5 * δ := by
  have h0 := norm_nonneg θ
  have h0' := sq_nonneg ‖θ‖
  have key := norm_add_norm_add_norm_le (x := p₃ * θ ^ 3) (y := p₂ * θ ^ 2) (z := p₁ * θ)
    (by rw [norm_mul, norm_mul, norm_pow, norm_pow]; nlinarith)
    (by rw [norm_mul, norm_mul, norm_pow]; nlinarith)
  simp only [norm_mul, norm_pow] at key
  linarith

end CubicEquation

end

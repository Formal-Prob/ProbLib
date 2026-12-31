/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Architect
import Mathlib.Analysis.Complex.Schwarz

/-!
# The rate of a difference quotient

The difference quotient of a bounded holomorphic function converges to the derivative at a rate that
depends only on the bound and on the radius of the disc.

## Main statements

* `Complex.norm_sub_sub_smul_deriv_le`: the estimate, a Schwarz lemma of second order.

## Tags

holomorphic function, derivative, Schwarz lemma
-/

public section

open Metric

namespace Complex

/-- The difference quotient of a bounded holomorphic function converges at a rate that depends only
on the bound and the radius. -/
-- leanbrowse: supporting = the rate of convergence of a difference quotient
@[blueprint "lem:difference-quotient-rate"
  (title := /-- Rate of the difference quotient -/)
  (statement := /-- Let $f$ be holomorphic on the disc of radius $r$ around $c$ with values in a normed space and $|f|\le K$. Then $\|f(z)-f(c)-(z-c)f'(c)\|\le4K(|z-c|/r)^2$ in the disc. -/)
  (proof := /-- Apply the Schwarz lemma of second order to $f(z)-(z-c)f'(c)$, where $\|f'(c)\|\le2K/r$. -/)
  (latexEnv := "lemma")]
theorem norm_sub_sub_smul_deriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {c z : ℂ} {r K : ℝ}
    (hf : DifferentiableOn ℂ f (ball c r)) (hK : ∀ w ∈ ball c r, ‖f w‖ ≤ K) (hz : z ∈ ball c r) :
    ‖f z - f c - (z - c) • deriv f c‖ ≤ 4 * K * (‖z - c‖ / r) ^ 2 := by
  have hr : 0 < r := nonempty_ball.1 ⟨z, hz⟩
  have hc : c ∈ ball c r := mem_ball_self hr
  have h2 (w : ℂ) (hw : w ∈ ball c r) : ‖f w - f c‖ ≤ 2 * K :=
    (norm_sub_le_of_le (hK w hw) (hK c hc)).trans_eq (two_mul K).symm
  have hd : ‖deriv f c‖ ≤ 2 * K / r := Complex.norm_deriv_le_div_of_mapsTo_ball hf
    (fun w hw ↦ mem_closedBall_iff_norm.2 (h2 w hw)) hr
  have h := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := 1) (R₂ := 4 * K)
    (f := fun w ↦ f w - (w - c) • deriv f c)
    (hf.sub ((differentiableOn_id.sub_const c).smul_const _)) (fun w hw ↦ ?_) ?_ hz
  · simpa [dist_eq_norm, sub_right_comm] using h
  · rw [mem_closedBall_iff_norm, sub_self, zero_smul, sub_zero, sub_right_comm]
    refine (norm_sub_le_of_le (h2 w hw) (norm_smul_le _ _)).trans ?_
    have h3 : ‖w - c‖ * ‖deriv f c‖ ≤ r * (2 * K / r) :=
      mul_le_mul (mem_ball_iff_norm.1 hw).le hd (norm_nonneg _) hr.le
    rw [mul_div_cancel₀ _ hr.ne'] at h3
    linarith
  · have h3 := (hf.differentiableAt (ball_mem_nhds c hr)).hasDerivAt.isLittleO
    simpa [sub_right_comm] using h3.norm_right

end Complex

end

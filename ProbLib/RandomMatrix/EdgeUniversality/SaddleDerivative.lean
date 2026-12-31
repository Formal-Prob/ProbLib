/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import ProbLib.RandomMatrix.EdgeUniversality.Saddle

import Architect
import Mathlib.Tactic.Linarith

/-!
# Derivative of the critical value

The critical equation gives a supporting line at each point of an affine path. The slope of
a chord lies between the two supporting slopes. Their continuity suffices to differentiate
the critical value, including at the endpoints of a segment.

## Main statements

* `RandomMatrix.hasDerivAt_saddleValue` gives the derivative along a line.

## Tags

random matrix, critical value, derivative
-/

public section

open Filter Topology

namespace RandomMatrix

variable {N : ℕ} {t : ℝ} {W : ℝ → Fin N → ℝ} {D : Fin N → ℝ} {ξ E : ℝ → ℝ}

/-! ### Supporting slopes -/

/-- The drift at one end of a chord bounds the value increment from below. -/
@[blueprint "lem:edge-saddle-chord"
  (title := /-- Increment along a line -/)
  (statement := /-- For critical pairs along a line of velocity $D$ at a fixed time, the increment from $s$ to $u$ is at least $(u-s)$ times the drift at $s$ of \cref{def:edge-drift,def:edge-saddle}. -/)
  (proof := /-- Apply \cref{lem:edge-saddle-tangent} at the other critical point and factor $u-s$ out of the sum. -/)
  (latexEnv := "lemma")]
private theorem drift_mul_le_sub (h : ∀ s, IsEdgeSaddle (W s) t (ξ s) (E s))
    (hW : ∀ s u k, W u k - W s k = (u - s) * D k) (s u : ℝ) :
    edgeDrift (W s) D t (ξ s) * (u - s) ≤ E u - E s := by
  have bound := (h s).add_drift_le (h u).lt
  rw [← (h u).value] at bound
  simp only [edgeDrift, Pi.sub_apply, hW s u, mul_div_assoc (u - s), ← Finset.mul_sum,
    mul_left_comm (t / N) (u - s)] at bound
  unfold edgeDrift
  linarith only [bound]

/-- **Derivative of the critical value.** Continuity of the critical point suffices. -/
@[blueprint "thm:edge-saddle-derivative"
  (title := /-- Derivative of the critical value -/)
  (statement := /-- Suppose $W(u)-W(s)=(u-s)D$, with a continuous critical point $\xi$ at fixed time as in \cref{def:edge-saddle}. Then $E'(s)$ is the drift of \cref{def:edge-drift}. -/)
  (proof := /-- The drift is continuous since the gaps are positive. By \cref{lem:edge-saddle-chord} applied twice, the slope lies between the two drifts, in either order. -/)
  (latexEnv := "theorem")]
theorem hasDerivAt_saddleValue (h : ∀ s, IsEdgeSaddle (W s) t (ξ s) (E s))
    (hW : ∀ s u k, W u k - W s k = (u - s) * D k)
    (hξ : Continuous ξ) (s : ℝ) :
    HasDerivAt E (edgeDrift (W s) D t (ξ s)) s := by
  let c := fun u ↦ edgeDrift (W u) D t (ξ u)
  have hc (k : Fin N) : Continuous (fun u ↦ W u k) := by
    have heq (u : ℝ) : W u k = (u - 0) * D k + W 0 k := sub_eq_iff_eq_add.mp (hW 0 u k)
    rw [show (fun u ↦ W u k) = _ from funext heq]
    fun_prop
  have hcont : Continuous c := by
    refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦ ?_)
    exact continuous_const.div ((hξ.sub (hc k)).pow 2)
      fun u ↦ pow_ne_zero _ (sub_pos.mpr ((h u).lt k)).ne'
  have htend : Tendsto c (𝓝[≠] s) (𝓝 (c s)) := hcont.continuousWithinAt
  have bounds : ∀ᶠ u in 𝓝[≠] s, min (c s) (c u) ≤ slope E s u ∧
      slope E s u ≤ max (c s) (c u) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [slope_def_field]
    have hl : c s * (u - s) ≤ E u - E s := drift_mul_le_sub h hW s u
    have hr : E u - E s ≤ c u * (u - s) := by
      have rev : c u * (s - u) ≤ E s - E u := drift_mul_le_sub h hW u s
      linarith only [rev]
    rcases lt_or_gt_of_ne (show u ≠ s from hu) with hlt | hgt
    · exact ⟨(min_le_right _ _).trans ((le_div_iff_of_neg (sub_neg.mpr hlt)).2 hr),
        ((div_le_iff_of_neg (sub_neg.mpr hlt)).2 hl).trans (le_max_left _ _)⟩
    · exact ⟨(min_le_left _ _).trans ((le_div_iff₀ (sub_pos.mpr hgt)).2 hl),
        ((div_le_iff₀ (sub_pos.mpr hgt)).2 hr).trans (le_max_right _ _)⟩
  rw [hasDerivAt_iff_tendsto_slope]
  have hconst : Tendsto (fun _ : ℝ ↦ c s) (𝓝[≠] s) (𝓝 (c s)) := tendsto_const_nhds
  have hmin := hconst.min htend
  have hmax := hconst.max htend
  rw [min_self] at hmin
  rw [max_self] at hmax
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax
    (bounds.mono fun _ h ↦ h.1) (bounds.mono fun _ h ↦ h.2)

end RandomMatrix

end

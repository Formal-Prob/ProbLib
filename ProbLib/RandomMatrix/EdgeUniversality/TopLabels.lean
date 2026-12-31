/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Shape.Data

import Architect
import ProbLib.RandomMatrix.LocalLaw.Rigidity

/-!
# Mass and quantiles at the largest support point

Suppose the density at depth `r` below the largest support point is at least of order `√r`. Then the
mass at depth up to `x ^ 2` is at least of order `x ^ 3`. If the mass above depth
`x ^ 2 / 2` is at least `m / N`, the quantile there belongs to a label behind the first `m`.
-/

public section

open MeasureTheory Set

namespace RandomMatrix

variable {V σ : ℂ → ℝ} {μ : Measure ℝ} {δ C e x : ℝ}

/-- The level halfway into the window has at least `m` labels above it. -/
-- leanbrowse: supporting = locating several eigenvalues
@[blueprint "lem:edge-comparison-label"
  (title := /-- A label below the first labels -/)
  (statement := /-- Assume \cref{def:shape-data} for a probability measure, and $V\ge cx$ between $e-x^2$ and $e-x^2/4$, with $c,x>0$. If $N>0$ and $8Cm\le Ncx^3$, there is $m\le k<N$ with $N-k=\lceil NF(e-x^2/2)\rceil$. -/)
  (proof := /-- Apply \cref{lem:label-above-support-point} using the left endpoint. The interval from $e-3x^2/8$ to $e-x^2/4$ has mass at least $cx^3/(8C)$ and lies strictly above the level. -/)
  (latexEnv := "lemma")]
theorem exists_rightEdge_label [IsProbabilityMeasure μ] (h : QVE.IsShapeData V σ μ δ C)
    {N m : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hl : ∀ r ∈ Icc (e - x ^ 2) (e - x ^ 2 / 4), c * x ≤ V r)
    (hm : 8 * C * m ≤ N * c * x ^ 3) :
    ∃ k : Fin N, (N : ℤ) - k = ⌈N * μ.real (Iic (e - x ^ 2 / 2))⌉ ∧ m ≤ k.val := by
  have hs := h.mem_of_ne_zero ((show 0 < c * x by positivity).trans_le
    (hl (e - x ^ 2) ⟨le_rfl, by nlinarith⟩)).ne'
  obtain ⟨k, hk⟩ := exists_label_of_mem_support hN hs (show e - x ^ 2 < e - x ^ 2 / 2 by nlinarith)
  have hmass := h.le_measureReal (e - 3 * x ^ 2 / 8) (e - x ^ 2 / 4) (c * x)
    (by nlinarith) (by positivity) fun r hr ↦ hl r ⟨by nlinarith [hr.1], hr.2⟩
  have hd : Disjoint (Iic (e - x ^ 2 / 2)) (Icc (e - 3 * x ^ 2 / 8) (e - x ^ 2 / 4)) :=
    disjoint_left.2 fun r hr hr' ↦ by nlinarith [mem_Iic.1 hr, hr'.1]
  have hu := measureReal_le_one (μ := μ)
    (s := Iic (e - x ^ 2 / 2) ∪ Icc (e - 3 * x ^ 2 / 8) (e - x ^ 2 / 4))
  rw [measureReal_union hd measurableSet_Icc] at hu
  have hC : 0 < C := by linarith [h.one_le]
  rw [inv_mul_le_iff₀ hC] at hmass
  have hle : (N : ℝ) * μ.real (Iic (e - x ^ 2 / 2)) ≤ N - m := by
    apply le_of_mul_le_mul_left _ hC
    have h₁ := mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (α := ℝ) N)
    have h₂ := mul_le_mul_of_nonneg_left hu (show 0 ≤ C * N by positivity)
    linarith
  have hceil : ⌈N * μ.real (Iic (e - x ^ 2 / 2))⌉ ≤ (N : ℤ) - m :=
    Int.ceil_le.2 (by push_cast; exact hle)
  exact ⟨k, hk, by omega⟩

end RandomMatrix

end

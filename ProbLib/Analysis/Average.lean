/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

import Architect

/-!
# Bounds for averages

## Main statements

* `norm_inv_card_mul_sum_mul_le`: the average of products of bounded numbers.

## Tags

average, triangle inequality
-/

public section

/-- The average of the products of two bounded families is at most the product of the bounds. -/
-- leanbrowse: supporting = the triangle inequality
@[blueprint "lem:average-norm-le"
  (title := /-- Averages of products of bounded numbers -/)
  (statement := /-- Let $N\ge1$. If $|w_a|\le K$ and $|f_a|\le D$ for all $a$, then $|\frac1N\sum_aw_af_a|\le KD$. -/)
  (proof := /-- The triangle inequality. -/)
  (latexEnv := "lemma")]
theorem norm_inv_card_mul_sum_mul_le {n : Type*} [Fintype n] [Nonempty n] {w f : n → ℂ} {K D : ℝ}
    (hw : ∀ a, ‖w a‖ ≤ K) (hf : ∀ a, ‖f a‖ ≤ D) :
    ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, w a * f a‖ ≤ K * D := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hN]
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun a _ ↦ norm_mul_le_of_le (hw a) (hf a)).trans_eq ?_)
  simp

end

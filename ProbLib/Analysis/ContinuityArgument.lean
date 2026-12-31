/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

import Architect
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuity argument for a family of functions

A family of functions that depends continuously on a parameter, uniformly at all points, starts at
`0`, and has no norm between `b` and `2 b`, stays below `b`. For fixed point equations with a stable
solution such a gap in the possible sizes follows from the equation.

## Main statements

* `norm_le_of_forall_norm_le_two_mul`: the continuity argument for the parameter interval `[0, 1]`.

## Tags

continuity argument, bootstrap
-/

public section

open Set

/-- **Continuity argument.** A family of functions that is Lipschitz in the parameter, uniformly at
all points, starts at `0`, and has no norm between `b` and `2 b`, stays below `b`. -/
@[blueprint "lem:continuity-argument"
  (title := /-- Continuity argument -/)
  (statement := /-- Let $u_t\colon X\to E$, $t\in[0,1]$, satisfy $|u_s(x)-u_t(x)|\le K|s-t|$ for all $x$, and $u_0=0$. Let $b>0$, and suppose that $\sup|u_t|\le2b$ implies $\sup|u_t|\le b$ for every $t$. Then $|u_1|\le b$. -/)
  (proof := /-- Let $n\ge K/b$. By induction $|u_{k/n}|\le b$ for $k\le n$, since $u$ changes by at most $b$ in every step. -/)
  (latexEnv := "lemma")]
theorem norm_le_of_forall_norm_le_two_mul {X E : Type*} [SeminormedAddCommGroup E] {u : ℝ → X → E}
    {K b : ℝ} (hb : 0 < b)
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖u s x - u t x‖ ≤ K * |s - t|)
    (h0 : ∀ x, u 0 x = 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (∀ x, ‖u t x‖ ≤ 2 * b) → ∀ x, ‖u t x‖ ≤ b) (x : X) :
    ‖u 1 x‖ ≤ b := by
  obtain ⟨n, hn⟩ := exists_nat_ge (|K| / b)
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have hmem {k : ℕ} (hk : k ≤ n + 1) : (k : ℝ) / (n + 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one₀ hn0]; exact_mod_cast hk⟩
  have key : ∀ k ≤ n + 1, ∀ x, ‖u ((k : ℝ) / (n + 1)) x‖ ≤ b := by
    intro k hk
    induction k with
    | zero => intro x; simpa [h0] using hb.le
    | succ k ih =>
      refine h _ (hmem hk) fun x ↦ ?_
      have h1 := hK _ (hmem hk) _ (hmem (Nat.le_of_succ_le hk)) x
      have h2 : |((k + 1 : ℕ) : ℝ) / (n + 1) - k / (n + 1)| = (n + 1 : ℝ)⁻¹ := by
        rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, one_div, abs_of_pos (inv_pos.2 hn0)]
      have h3 : K * (n + 1 : ℝ)⁻¹ ≤ b := by
        rw [← div_eq_mul_inv, div_le_iff₀ hn0]
        rw [div_le_iff₀ hb] at hn
        nlinarith [le_abs_self K]
      rw [h2] at h1
      linarith [norm_le_norm_add_norm_sub' (u (((k + 1 : ℕ) : ℝ) / (n + 1)) x)
        (u ((k : ℝ) / (n + 1)) x), ih (Nat.le_of_succ_le hk) x]
  simpa [div_self hn0.ne'] using key (n + 1) le_rfl x

end

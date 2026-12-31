/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Architect
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp

/-!
# Cube roots

Elementary facts about `x ^ (3⁻¹ : ℝ)`. Hölder bounds use the exponent `3⁻¹`. The shape functions of
the cubic equation use the form `1 / 3`.

## Main statements

* `CubicEquation.rpow_inv_three_pow`, `CubicEquation.rpow_third_pow`: the cube of the cube root.
* `CubicEquation.continuousWithinAt_of_norm_sub_le`: a Hölder bound at a point gives continuity.
-/

public section

open Filter
open scoped Topology

namespace CubicEquation

/-- The cube of the cube root. -/
-- leanbrowse: supporting = Hölder bounds with exponent 1/3
@[blueprint "lem:cube-root-pow"
  (title := /-- The cube of the cube root -/)
  (statement := /-- If $x\ge0$ then $(x^{1/3})^3=x$. -/)
  (proof := /-- Clear. -/)
  (latexEnv := "lemma")]
theorem rpow_inv_three_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (3⁻¹ : ℝ)) ^ 3 = x := by
  exact_mod_cast Real.rpow_inv_natCast_pow hx three_ne_zero

/-- The cube of the cube root, for the exponent in the form `1 / 3`. The shape functions are written
with this form, next to the exponents `1 / 2` and `2 / 3`. -/
-- leanbrowse: supporting = routine identity
@[blueprint "lem:cubic-real-cbrt"
  (title := /-- Cube of the cube root, written with the exponent $1/3$ -/)
  (statement := /-- $(x^{1/3})^3=x$ for $x\ge0$. -/)
  (proof := /-- This is \cref{lem:cube-root-pow}. -/)
  (latexEnv := "lemma")]
theorem rpow_third_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [one_div, rpow_inv_three_pow hx]

/-- A cube root in the form in which the Hölder bounds are used. -/
-- leanbrowse: supporting = Hölder bounds with exponent 1/3
@[blueprint "lem:cube-root-le"
  (title := /-- A bound for a cube root -/)
  (statement := /-- If $C>0$, $\eta\ge0$ and $0\le d\le(\eta/C)^3$, then $Cd^{1/3}\le\eta$. -/)
  (proof := /-- Take cubes and use \cref{lem:cube-root-pow}. -/)
  (latexEnv := "lemma")]
theorem mul_rpow_le_of_le_pow {C η d : ℝ} (hC : 0 < C) (hη : 0 ≤ η) (hd : 0 ≤ d)
    (h : d ≤ (η / C) ^ 3) : C * d ^ (3⁻¹ : ℝ) ≤ η := by
  calc C * d ^ (3⁻¹ : ℝ) ≤ C * (η / C) := by
        gcongr
        refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
        rwa [rpow_inv_three_pow hd]
    _ = η := by field_simp

/-- A function with a Hölder bound of exponent `1 / 3` at a point is continuous there. -/
-- leanbrowse: supporting = Hölder bounds with exponent 1/3
@[blueprint "lem:continuous-of-cube-root"
  (title := /-- Continuity from a Hölder bound -/)
  (statement := /-- Let $g$ be a map between normed spaces, $s$ a set and $x$ a point. If $|g(y)-g(x)|\le C|y-x|^{1/3}$ for all $y\in s$ close to $x$, then $g$ is continuous at $x$ within $s$. -/)
  (proof := /-- The right side tends to $0$ as $y\to x$. -/)
  (latexEnv := "lemma")]
theorem continuousWithinAt_of_norm_sub_le {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {g : E → F} {s : Set E} {x : E} {C : ℝ}
    (h : ∀ᶠ y in 𝓝[s] x, ‖g y - g x‖ ≤ C * ‖y - x‖ ^ (3⁻¹ : ℝ)) : ContinuousWithinAt g s x := by
  have h1 : Continuous fun y ↦ C * ‖y - x‖ ^ (3⁻¹ : ℝ) :=
    continuous_const.mul ((by fun_prop : Continuous fun y ↦ ‖y - x‖).rpow_const
      fun _ ↦ .inr (by norm_num))
  have h2 := (h1.tendsto x).mono_left (nhdsWithin_le_nhds (s := s))
  rw [sub_self, norm_zero, Real.zero_rpow (by norm_num), mul_zero] at h2
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) h h2)

end CubicEquation

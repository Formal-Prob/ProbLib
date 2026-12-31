/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic

import Architect
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import ProbLib.Analysis.Cubic.CubeRoot

/-!
# Shape functions of cubic singularities

A density whose Stieltjes transform solves a perturbed cubic equation has one of two universal
shapes where it is small. Near an edge of the support that faces a small gap the shape is
`CubicEquation.shapeEdge`. Near a small positive local minimum it is `CubicEquation.shapeMin`. Both
interpolate between a regular behaviour near the origin (square root, parabola) and a cube root at
infinity.

The proofs use the parametrisations `shapeEdge (sinh (t / 2) ^ 2) = sinh (t / 3) / 2` and
`shapeMin (sinh t) = cosh (t / 3) - 1`, which turn the definitions into real cubic equations. All
constants in the bounds are numerical.

## Main definitions

* `CubicEquation.shapeEdge`, `CubicEquation.shapeMin`: the two shape functions.

## Main statements

* `CubicEquation.shapeEdge_cubic`, `CubicEquation.shapeMin_cubic`: the cubic equations.
* `CubicEquation.shapeEdge_le`, `CubicEquation.le_shapeEdge`: `shapeEdge x` is comparable to
  `min (x ^ (1 / 2)) (x ^ (1 / 3))`.
* `CubicEquation.shapeMin_le`, `CubicEquation.le_shapeMin`: `shapeMin x` is comparable to
  `min (x ^ 2) (|x| ^ (1 / 3))`.

The cube root asymptotics are in `ProbLib.Analysis.Cubic.ShapeAsymptotics`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Definition 2.5 and Chapter 9

## Tags

cubic equation, shape function, spectral edge
-/

@[expose] public section

open Set
open Real (sinh cosh)

namespace CubicEquation

/-! ### Definitions and parametrisation -/

/-- The shape function of a density near an edge of its support that faces a small gap. It is meant
for `0 ≤ x`. For `-1 ≤ x < 0` the square root vanishes and the value is `0`. For `x < -1` one of the
powers has a negative base and the value has no meaning. -/
@[blueprint "def:shape-edge"
  (title := /-- Edge shape function -/)
  (statement := /-- $\Psi_{\rm edge}(\lambda)=\dfrac{\sqrt{(1+\lambda)\lambda}}{(1+2\lambda+2\sqrt{(1+\lambda)\lambda})^{2/3}+(1+2\lambda-2\sqrt{(1+\lambda)\lambda})^{2/3}+1}$ for $\lambda\ge0$. -/)]
noncomputable def shapeEdge (x : ℝ) : ℝ :=
  √((1 + x) * x) / ((1 + 2 * x + 2 * √((1 + x) * x)) ^ (2 / 3 : ℝ) +
    (1 + 2 * x - 2 * √((1 + x) * x)) ^ (2 / 3 : ℝ) + 1)

/-- The shape function of a density near a small positive local minimum. The denominator is at least
`1`, so it is defined on the whole real line. -/
@[blueprint "def:shape-min"
  (title := /-- Minimum shape function -/)
  (statement := /-- $\Psi_{\min}(\lambda)=\dfrac{\sqrt{1+\lambda^2}}{(\sqrt{1+\lambda^2}+\lambda)^{2/3}+(\sqrt{1+\lambda^2}-\lambda)^{2/3}-1}-1$ for $\lambda\in\mathbb R$. -/)]
noncomputable def shapeMin (x : ℝ) : ℝ :=
  √(1 + x ^ 2) / ((√(1 + x ^ 2) + x) ^ (2 / 3 : ℝ) + (√(1 + x ^ 2) - x) ^ (2 / 3 : ℝ) - 1) - 1

variable {x t : ℝ}

/-- The parameter of the edge in terms of the hyperbolic cosine. -/
-- leanbrowse: supporting = routine identity
@[blueprint "lem:shape-cosh"
  (title := /-- Half argument formula -/)
  (statement := /-- $1+2\sinh^2(t/2)=\cosh t$ for $t\in\mathbb R$. -/)
  (proof := /-- This is the formula for $\cosh(2s)$. -/)
  (latexEnv := "lemma")]
theorem one_add_two_mul_sinh_sq (t : ℝ) : 1 + 2 * sinh (t / 2) ^ 2 = cosh t := by
  have := Real.cosh_two_mul (t / 2)
  rw [show 2 * (t / 2) = t by ring, Real.cosh_sq] at this
  linarith

/-- Hyperbolic parametrisation of the edge shape function. -/
@[blueprint "prop:shape-edge-sinh"
  (title := /-- Parametrisation of the edge shape -/)
  (statement := /-- For $t\ge0$, $\Psi_{\rm edge}(\sinh^2(t/2))=\frac12\sinh(t/3)$, with \cref{def:shape-edge}. -/)
  (proof := /-- With $\lambda=\sinh^2(t/2)$ one has $1+2\lambda=\cosh t$ by \cref{lem:shape-cosh} and $2\sqrt{(1+\lambda)\lambda}=\sinh t$. Use $\sinh t=\sinh(t/3)(2\cosh(2t/3)+1)$. -/)
  (latexEnv := "proposition")]
theorem shapeEdge_sinh_sq (ht : 0 ≤ t) : shapeEdge (sinh (t / 2) ^ 2) = sinh (t / 3) / 2 := by
  have hs : 0 ≤ sinh (t / 2) := Real.sinh_nonneg_iff.2 (by linarith)
  have hsq : √((1 + sinh (t / 2) ^ 2) * sinh (t / 2) ^ 2) = sinh t / 2 := by
    rw [add_comm, ← Real.cosh_sq, ← mul_pow, Real.sqrt_sq (mul_nonneg (Real.cosh_pos _).le hs)]
    have := Real.sinh_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    linarith
  have h3 : sinh t = sinh (t / 3) * (2 * cosh (2 * (t / 3)) + 1) := by
    have := Real.sinh_three_mul (t / 3)
    rw [show 3 * (t / 3) = t by ring] at this
    rw [this, Real.cosh_two_mul, Real.cosh_sq]
    ring
  have hpos : 0 < 2 * cosh (2 * (t / 3)) + 1 := by linarith [Real.cosh_pos (2 * (t / 3))]
  rw [shapeEdge, hsq, one_add_two_mul_sinh_sq, show 2 * (sinh t / 2) = sinh t by ring,
    Real.cosh_add_sinh, Real.cosh_sub_sinh, ← Real.exp_mul, ← Real.exp_mul,
    show Real.exp (t * (2 / 3)) + Real.exp (-t * (2 / 3)) = 2 * cosh (2 * (t / 3)) by
      rw [Real.cosh_eq]; ring_nf, h3]
  field_simp

/-- Hyperbolic parametrisation of the minimum shape function. -/
@[blueprint "prop:shape-min-sinh"
  (title := /-- Parametrisation of the minimum shape -/)
  (statement := /-- For $t\in\mathbb R$, $\Psi_{\min}(\sinh t)=\cosh(t/3)-1$, with \cref{def:shape-min}. -/)
  (proof := /-- Use $\cosh t=\cosh(t/3)(2\cosh(2t/3)-1)$. -/)
  (latexEnv := "proposition")]
theorem shapeMin_sinh (t : ℝ) : shapeMin (sinh t) = cosh (t / 3) - 1 := by
  have hsq : √(1 + sinh t ^ 2) = cosh t := by
    rw [add_comm, ← Real.cosh_sq, Real.sqrt_sq (Real.cosh_pos _).le]
  have h3 : cosh t = cosh (t / 3) * (2 * cosh (2 * (t / 3)) - 1) := by
    have := Real.cosh_three_mul (t / 3)
    rw [show 3 * (t / 3) = t by ring] at this
    rw [this, Real.cosh_two_mul, Real.sinh_sq]
    ring
  have hpos : 0 < 2 * cosh (2 * (t / 3)) - 1 := by linarith [Real.one_le_cosh (2 * (t / 3))]
  rw [shapeMin, hsq, Real.cosh_add_sinh, Real.cosh_sub_sinh, ← Real.exp_mul, ← Real.exp_mul,
    show Real.exp (t * (2 / 3)) + Real.exp (-t * (2 / 3)) = 2 * cosh (2 * (t / 3)) by
      rw [Real.cosh_eq]; ring_nf, h3, mul_div_cancel_right₀ _ hpos.ne']

/-- Every non-negative number is a squared hyperbolic sine. -/
-- leanbrowse: supporting = parametrisation
@[blueprint "lem:shape-param-edge"
  (title := /-- Parameter for the edge -/)
  (statement := /-- Every $x\ge0$ has the form $\sinh^2(t/2)$ with $t\ge0$. -/)
  (proof := /-- Take $t=2\operatorname{arsinh}\sqrt x$. -/)
  (latexEnv := "lemma")]
theorem exists_eq_sinh_sq (hx : 0 ≤ x) : ∃ t, 0 ≤ t ∧ x = sinh (t / 2) ^ 2 := by
  have h := Real.arsinh_nonneg_iff.2 (Real.sqrt_nonneg x)
  refine ⟨2 * Real.arsinh √x, by linarith, ?_⟩
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh, Real.sq_sqrt hx]

/-- Every real number is a hyperbolic sine. -/
@[blueprint "lem:shape-param-min"
  (title := /-- Parameter for the minimum -/)
  (statement := /-- Every $x\in\mathbb R$ has the form $\sinh t$. -/)
  (proof := /-- Take $t=\operatorname{arsinh}x$. -/)
  (latexEnv := "lemma")]
private theorem exists_eq_sinh (x : ℝ) : ∃ t, x = sinh t :=
  ⟨Real.arsinh x, (Real.sinh_arsinh x).symm⟩

/-- The edge shape function is non-negative. -/
-- leanbrowse: supporting = routine property
@[blueprint "lem:shape-edge-nonneg"
  (title := /-- Non-negativity of the edge shape -/)
  (statement := /-- $\Psi_{\rm edge}(\lambda)\ge0$ for $\lambda\ge0$, with \cref{def:shape-edge}. -/)
  (proof := /-- Use \cref{lem:shape-param-edge} and \cref{prop:shape-edge-sinh}. -/)
  (latexEnv := "lemma")]
theorem shapeEdge_nonneg (hx : 0 ≤ x) : 0 ≤ shapeEdge x := by
  obtain ⟨t, ht, rfl⟩ := exists_eq_sinh_sq hx
  rw [shapeEdge_sinh_sq ht]
  have := Real.sinh_nonneg_iff.2 (show 0 ≤ t / 3 by linarith)
  linarith

/-- The minimum shape function is non-negative. -/
-- leanbrowse: supporting = routine property
@[blueprint "lem:shape-min-nonneg"
  (title := /-- Non-negativity of the minimum shape -/)
  (statement := /-- $\Psi_{\min}(\lambda)\ge0$ for $\lambda\in\mathbb R$, with \cref{def:shape-min}. -/)
  (proof := /-- Use \cref{lem:shape-param-min} and \cref{prop:shape-min-sinh}. -/)
  (latexEnv := "lemma")]
theorem shapeMin_nonneg (x : ℝ) : 0 ≤ shapeMin x := by
  obtain ⟨t, rfl⟩ := exists_eq_sinh x
  rw [shapeMin_sinh]
  linarith [Real.one_le_cosh (t / 3)]

/-- The edge shape function solves a cubic equation. -/
@[blueprint "prop:shape-edge-cubic"
  (title := /-- Cubic equation of the edge shape -/)
  (statement := /-- For $\lambda\ge0$ the number $E=\Psi_{\rm edge}(\lambda)$ of \cref{def:shape-edge} satisfies $16E^3+3E=\sqrt{(1+\lambda)\lambda}$. -/)
  (proof := /-- By \cref{lem:shape-param-edge} and \cref{prop:shape-edge-sinh} this is the formula for $\sinh(3s)$. -/)
  (latexEnv := "proposition")]
theorem shapeEdge_cubic (hx : 0 ≤ x) :
    16 * shapeEdge x ^ 3 + 3 * shapeEdge x = √((1 + x) * x) := by
  obtain ⟨t, ht, rfl⟩ := exists_eq_sinh_sq hx
  have hs : 0 ≤ sinh (t / 2) := Real.sinh_nonneg_iff.2 (by linarith)
  have h2 := Real.sinh_two_mul (t / 2)
  have h3 := Real.sinh_three_mul (t / 3)
  rw [show 2 * (t / 2) = t by ring] at h2
  rw [show 3 * (t / 3) = t by ring] at h3
  rw [shapeEdge_sinh_sq ht, add_comm (1 : ℝ), ← Real.cosh_sq, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (Real.cosh_pos _).le hs)]
  linarith

/-- The minimum shape function solves a cubic equation. -/
@[blueprint "prop:shape-min-cubic"
  (title := /-- Cubic equation of the minimum shape -/)
  (statement := /-- For $\lambda\in\mathbb R$ the number $M=1+\Psi_{\min}(\lambda)$ of \cref{def:shape-min} satisfies $4M^3-3M=\sqrt{1+\lambda^2}$. -/)
  (proof := /-- By \cref{lem:shape-param-min} and \cref{prop:shape-min-sinh} this is the formula for $\cosh(3s)$. -/)
  (latexEnv := "proposition")]
theorem shapeMin_cubic (x : ℝ) :
    4 * (1 + shapeMin x) ^ 3 - 3 * (1 + shapeMin x) = √(1 + x ^ 2) := by
  obtain ⟨t, rfl⟩ := exists_eq_sinh x
  have h3 := Real.cosh_three_mul (t / 3)
  rw [show 3 * (t / 3) = t by ring] at h3
  rw [shapeMin_sinh, add_comm (1 : ℝ) (sinh t ^ 2), ← Real.cosh_sq,
    Real.sqrt_sq (Real.cosh_pos _).le, h3]
  ring

/-- The squared cubic equation of the edge shape function. -/
@[blueprint "lem:shape-edge-sq"
  (title := /-- Squared equation of the edge shape -/)
  (statement := /-- For $\lambda\ge0$ and $E=\Psi_{\rm edge}(\lambda)$, $E^2(3+16E^2)^2=(1+\lambda)\lambda$. -/)
  (proof := /-- Square \cref{prop:shape-edge-cubic}. -/)
  (latexEnv := "lemma")]
private theorem shapeEdge_sq (hx : 0 ≤ x) :
    shapeEdge x ^ 2 * (3 + 16 * shapeEdge x ^ 2) ^ 2 = (1 + x) * x := by
  rw [← Real.sq_sqrt (show 0 ≤ (1 + x) * x by positivity), ← shapeEdge_cubic hx]
  ring

/-- The squared cubic equation of the minimum shape function. -/
-- leanbrowse: supporting = routine identity
@[blueprint "lem:shape-min-sq"
  (title := /-- Squared equation of the minimum shape -/)
  (statement := /-- For $\lambda\in\mathbb R$ and $M=\Psi_{\min}(\lambda)$, $M(M+2)(4(1+M)^2-1)^2=\lambda^2$. -/)
  (proof := /-- Square \cref{prop:shape-min-cubic}. -/)
  (latexEnv := "lemma")]
theorem shapeMin_sq (x : ℝ) :
    shapeMin x * (shapeMin x + 2) * (4 * (1 + shapeMin x) ^ 2 - 1) ^ 2 = x ^ 2 := by
  have h := Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  rw [← shapeMin_cubic x] at h
  linear_combination h

/-- The square of the real square root. -/
-- leanbrowse: supporting = routine identity
@[blueprint "lem:cubic-real-sqrt"
  (title := /-- Square of the square root -/)
  (statement := /-- $(x^{1/2})^2=x$ for $x\ge0$. -/)
  (proof := /-- A property of real powers. -/)
  (latexEnv := "lemma")]
theorem rpow_half_pow (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  simpa using Real.rpow_inv_natCast_pow hx two_ne_zero

/-! ### Size -/

/-- Upper size bound for the edge shape function. -/
@[blueprint "lem:shape-edge-upper"
  (title := /-- Upper bound for the edge shape -/)
  (statement := /-- $\Psi_{\rm edge}(\lambda)\le\min\{\lambda^{1/2},\lambda^{1/3}\}$ for $\lambda\ge0$, with \cref{def:shape-edge}. -/)
  (proof := /-- By \cref{lem:shape-edge-sq} and \cref{lem:shape-edge-nonneg}, $9E^2$, $96E^4$ and $256E^6$ are at most $(1+\lambda)\lambda$. Treat $\lambda\le1$ and $\lambda\ge1$ separately, with \cref{lem:cubic-real-sqrt} and \cref{lem:cubic-real-cbrt}. -/)
  (latexEnv := "lemma")]
theorem shapeEdge_le (hx : 0 ≤ x) : shapeEdge x ≤ min (x ^ (1 / 2 : ℝ)) (x ^ (1 / 3 : ℝ)) := by
  have hE := shapeEdge_nonneg hx
  have h := shapeEdge_sq hx
  set E := shapeEdge x
  have h2 : 9 * E ^ 2 ≤ (1 + x) * x := by
    rw [← h]; nlinarith [sq_nonneg E, pow_nonneg hE 4, pow_nonneg hE 6]
  have h4 : 96 * E ^ 4 ≤ (1 + x) * x := by
    rw [← h]; nlinarith [sq_nonneg E, pow_nonneg hE 4, pow_nonneg hE 6]
  have h6 : 256 * E ^ 6 ≤ (1 + x) * x := by
    rw [← h]; nlinarith [sq_nonneg E, pow_nonneg hE 4, pow_nonneg hE 6]
  have hsq : E ^ 2 ≤ x := by
    rcases le_total x 1 with hx1 | hx1
    · nlinarith
    · exact abs_le_of_sq_le_sq' (by nlinarith) hx |>.2
  refine le_min (le_of_sq_le_sq ?_ (by positivity)) (le_of_pow_le_pow_left₀ three_ne_zero
    (by positivity) ?_)
  · rwa [rpow_half_pow hx]
  · rw [rpow_third_pow hx]
    refine abs_le_of_sq_le_sq' ?_ hx |>.2
    rcases le_total x 1 with hx1 | hx1
    · calc (E ^ 3) ^ 2 = (E ^ 2) ^ 3 := by ring
        _ ≤ x ^ 3 := by gcongr
        _ ≤ x ^ 2 := pow_le_pow_of_le_one hx hx1 (by norm_num)
    · nlinarith

/-- Lower size bound for the edge shape function. -/
@[blueprint "lem:shape-edge-lower"
  (title := /-- Lower bound for the edge shape -/)
  (statement := /-- $\min\{\lambda^{1/2},\lambda^{1/3}\}\le19\,\Psi_{\rm edge}(\lambda)$ for $\lambda\ge0$, with \cref{def:shape-edge}. -/)
  (proof := /-- By \cref{lem:shape-edge-upper} and \cref{lem:shape-edge-nonneg}, $3+16E^2\le19\max\{1,E^2\}$ in the relevant ranges. Insert this into \cref{lem:shape-edge-sq} and use \cref{lem:cubic-real-sqrt} and \cref{lem:cubic-real-cbrt}. -/)
  (latexEnv := "lemma")]
theorem le_shapeEdge (hx : 0 ≤ x) :
    min (x ^ (1 / 2 : ℝ)) (x ^ (1 / 3 : ℝ)) ≤ 19 * shapeEdge x := by
  have hE := shapeEdge_nonneg hx
  have h := shapeEdge_sq hx
  have hu := shapeEdge_le hx
  set E := shapeEdge x
  rcases le_total x 1 with hx1 | hx1
  · refine (min_le_left _ _).trans (le_of_sq_le_sq ?_ (by positivity))
    have hsq : E ^ 2 ≤ x := by
      rw [← rpow_half_pow hx]
      exact pow_le_pow_left₀ hE (hu.trans (min_le_left _ _)) 2
    rw [rpow_half_pow hx]
    have h19 : (3 + 16 * E ^ 2) ^ 2 ≤ 19 ^ 2 := by gcongr; linarith
    nlinarith [mul_le_mul_of_nonneg_left h19 (sq_nonneg E)]
  · refine (min_le_right _ _).trans (le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_)
    rw [rpow_third_pow hx]
    rcases le_total E 1 with hE1 | hE1
    · have h19 : (3 + 16 * E ^ 2) ^ 2 ≤ 19 ^ 2 := by
        have : E ^ 2 ≤ 1 := pow_le_one₀ hE hE1
        gcongr; linarith
      have h1 : x ≤ 19 * E := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        nlinarith [mul_le_mul_of_nonneg_left h19 (sq_nonneg E)]
      calc x ≤ 19 * E := h1
        _ ≤ 19 * E * (19 * E) ^ 2 :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ (hx1.trans h1))
        _ = (19 * E) ^ 3 := by ring
    · have h19 : (3 + 16 * E ^ 2) ^ 2 ≤ (19 * E ^ 2) ^ 2 := by
        have : 1 ≤ E ^ 2 := one_le_pow₀ hE1
        gcongr; linarith
      have h1 : x ≤ 19 * E ^ 3 := by
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        nlinarith [mul_le_mul_of_nonneg_left h19 (sq_nonneg E)]
      nlinarith [pow_nonneg hE 3]

/-- The edge shape function is positive away from the edge. -/
@[blueprint "cor:shape-edge-pos"
  (title := /-- Positivity of the edge shape -/)
  (statement := /-- $\Psi_{\rm edge}(\lambda)>0$ for $\lambda>0$, with \cref{def:shape-edge}. -/)
  (proof := /-- Use \cref{lem:shape-edge-lower}. -/)
  (latexEnv := "corollary")]
theorem shapeEdge_pos (hx : 0 < x) : 0 < shapeEdge x := by
  have h := le_shapeEdge hx.le
  have : 0 < min (x ^ (1 / 2 : ℝ)) (x ^ (1 / 3 : ℝ)) := by positivity
  linarith

/-- Upper size bound for the minimum shape function. -/
@[blueprint "lem:shape-min-upper"
  (title := /-- Upper bound for the minimum shape -/)
  (statement := /-- $\Psi_{\min}(\lambda)\le\min\{\lambda^2,|\lambda|^{1/3}\}$ for $\lambda\in\mathbb R$, with \cref{def:shape-min}. -/)
  (proof := /-- By \cref{lem:shape-min-nonneg}, $(4(1+M)^2-1)^2$ is at least $1$ and at least $M^4$. Insert this into \cref{lem:shape-min-sq} and use \cref{lem:cubic-real-cbrt}. -/)
  (latexEnv := "lemma")]
theorem shapeMin_le (x : ℝ) : shapeMin x ≤ min (x ^ 2) (|x| ^ (1 / 3 : ℝ)) := by
  have hM := shapeMin_nonneg x
  have h := shapeMin_sq x
  set M := shapeMin x
  refine le_min ?_ (le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_)
  · have : 1 ≤ (4 * (1 + M) ^ 2 - 1) ^ 2 := one_le_pow₀ (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ M * (M + 2) by positivity)]
  · rw [rpow_third_pow (abs_nonneg x)]
    refine abs_le_of_sq_le_sq' ?_ (abs_nonneg x) |>.2
    rw [sq_abs, ← h]
    have : (M ^ 2) ^ 2 ≤ (4 * (1 + M) ^ 2 - 1) ^ 2 := by gcongr; nlinarith
    calc (M ^ 3) ^ 2 = M ^ 2 * (M ^ 2) ^ 2 := by ring
      _ ≤ M * (M + 2) * (4 * (1 + M) ^ 2 - 1) ^ 2 := by gcongr; nlinarith

/-- Lower size bound for the minimum shape function. -/
@[blueprint "lem:shape-min-lower"
  (title := /-- Lower bound for the minimum shape -/)
  (statement := /-- $\min\{\lambda^2,|\lambda|^{1/3}\}\le675\,\Psi_{\min}(\lambda)$ for $\lambda\in\mathbb R$, with \cref{def:shape-min}. -/)
  (proof := /-- Let $M\ge0$ be the value, see \cref{lem:shape-min-nonneg}. Bound $4(1+M)^2-1$ by $15$ if $M\le1$ and by $16M^2$ if $M\ge1$ in \cref{lem:shape-min-sq}, and use \cref{lem:cubic-real-cbrt}. -/)
  (latexEnv := "lemma")]
theorem le_shapeMin (x : ℝ) : min (x ^ 2) (|x| ^ (1 / 3 : ℝ)) ≤ 675 * shapeMin x := by
  have hM := shapeMin_nonneg x
  have h := shapeMin_sq x
  set M := shapeMin x
  rcases le_total M 1 with hM1 | hM1
  · refine (min_le_left _ _).trans ?_
    have h15 : (4 * (1 + M) ^ 2 - 1) ^ 2 ≤ 15 ^ 2 := by
      gcongr <;> nlinarith
    rw [← h]
    nlinarith [mul_le_mul_of_nonneg_left h15 (show 0 ≤ M * (M + 2) by positivity)]
  · refine (min_le_right _ _).trans (le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_)
    rw [rpow_third_pow (abs_nonneg x)]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [sq_abs, ← h]
    have h16 : (4 * (1 + M) ^ 2 - 1) ^ 2 ≤ (16 * M ^ 2) ^ 2 := by gcongr <;> nlinarith
    calc M * (M + 2) * (4 * (1 + M) ^ 2 - 1) ^ 2 ≤ M * (M + 2 * M) * (16 * M ^ 2) ^ 2 := by
          gcongr; linarith
      _ ≤ ((675 * M) ^ 3) ^ 2 := by nlinarith [pow_nonneg hM 6]

/-! ### Continuity and monotonicity -/

/-- The edge shape function is continuous on the closed half-line. -/
@[blueprint "lem:shape-edge-continuous"
  (title := /-- Continuity of the edge shape -/)
  (statement := /-- $\Psi_{\rm edge}$ from \cref{def:shape-edge} is continuous on $[0,\infty)$. -/)
  (proof := /-- The denominator is at least $1$, because $2\sqrt{(1+\lambda)\lambda}\le1+2\lambda$. -/)
  (latexEnv := "lemma")]
theorem continuousOn_shapeEdge : ContinuousOn shapeEdge (Ici 0) := by
  have h1 : ContinuousOn (fun x : ℝ ↦ √((1 + x) * x)) (Ici 0) := by fun_prop
  refine h1.div ?_ fun x hx ↦ ?_
  · refine ((ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (by norm_num)).add
      (ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (by norm_num))).add
      continuousOn_const
  · have hx : (0 : ℝ) ≤ x := hx
    have h2 : 2 * √((1 + x) * x) ≤ 1 + 2 * x := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have h3 : 0 ≤ (1 + 2 * x - 2 * √((1 + x) * x)) ^ (2 / 3 : ℝ) :=
      Real.rpow_nonneg (by linarith) _
    positivity

/-- The minimum shape function is continuous. -/
@[blueprint "lem:shape-min-continuous"
  (title := /-- Continuity of the minimum shape -/)
  (statement := /-- $\Psi_{\min}$ from \cref{def:shape-min} is continuous on $\mathbb R$. -/)
  (proof := /-- By \cref{prop:shape-min-sinh} it equals $\cosh(\frac13\operatorname{arsinh}\lambda)-1$. -/)
  (latexEnv := "lemma")]
theorem continuous_shapeMin : Continuous shapeMin := by
  have h : shapeMin = fun x ↦ cosh (Real.arsinh x / 3) - 1 := by
    ext x
    rw [← shapeMin_sinh, Real.sinh_arsinh]
  rw [h]
  exact (Real.continuous_cosh.comp (Real.continuous_arsinh.div_const 3)).sub continuous_const

/-- The edge shape function is strictly increasing on the closed half-line. -/
@[blueprint "lem:shape-edge-mono"
  (title := /-- Monotonicity of the edge shape -/)
  (statement := /-- $\Psi_{\rm edge}$ from \cref{def:shape-edge} is strictly increasing on $[0,\infty)$. -/)
  (proof := /-- Both sides of \cref{prop:shape-edge-cubic} are strictly increasing, and the value is non-negative by \cref{lem:shape-edge-nonneg}. -/)
  (latexEnv := "lemma")]
theorem strictMonoOn_shapeEdge : StrictMonoOn shapeEdge (Ici 0) := by
  intro x hx y hy hxy
  have hx : (0 : ℝ) ≤ x := hx
  have hy : (0 : ℝ) ≤ y := hy
  by_contra h
  have h1 := shapeEdge_nonneg hy
  have h2 : 16 * shapeEdge y ^ 3 + 3 * shapeEdge y ≤ 16 * shapeEdge x ^ 3 + 3 * shapeEdge x := by
    gcongr <;> exact not_lt.1 h
  rw [shapeEdge_cubic hx, shapeEdge_cubic hy] at h2
  exact absurd h2 (not_le.2 (Real.sqrt_lt_sqrt (by positivity) (by gcongr)))

/-- The minimum shape function is even. -/
-- leanbrowse: supporting = routine property
@[blueprint "lem:shape-min-even"
  (title := /-- Symmetry of the minimum shape -/)
  (statement := /-- $\Psi_{\min}(-\lambda)=\Psi_{\min}(\lambda)$ for \cref{def:shape-min}. -/)
  (proof := /-- Use \cref{lem:shape-param-min} and \cref{prop:shape-min-sinh}. -/)
  (latexEnv := "lemma")]
theorem shapeMin_neg (x : ℝ) : shapeMin (-x) = shapeMin x := by
  obtain ⟨t, rfl⟩ := exists_eq_sinh x
  rw [← Real.sinh_neg, shapeMin_sinh, shapeMin_sinh, neg_div, Real.cosh_neg]

/-- The minimum shape function is strictly increasing on the closed half-line. -/
@[blueprint "lem:shape-min-mono"
  (title := /-- Monotonicity of the minimum shape -/)
  (statement := /-- $\Psi_{\min}$ from \cref{def:shape-min} is strictly increasing on $[0,\infty)$. -/)
  (proof := /-- Use \cref{lem:shape-param-min}, \cref{prop:shape-min-sinh} and the monotonicity of $\cosh$. -/)
  (latexEnv := "lemma")]
theorem strictMonoOn_shapeMin : StrictMonoOn shapeMin (Ici 0) := by
  intro x hx y hy hxy
  have hx : (0 : ℝ) ≤ x := hx
  have hy : (0 : ℝ) ≤ y := hy
  obtain ⟨s, rfl⟩ := exists_eq_sinh x
  obtain ⟨t, rfl⟩ := exists_eq_sinh y
  rw [shapeMin_sinh, shapeMin_sinh, sub_lt_sub_iff_right, Real.cosh_lt_cosh,
    abs_of_nonneg (by linarith [Real.sinh_nonneg_iff.1 hx]),
    abs_of_nonneg (by linarith [Real.sinh_nonneg_iff.1 hy])]
  linarith [Real.sinh_lt_sinh.1 hxy]

end CubicEquation

end

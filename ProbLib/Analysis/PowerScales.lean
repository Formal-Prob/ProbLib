/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Architect
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Powers of a large parameter, and grids

Two elementary tools for estimates with a large parameter `x`. A smaller power of `x` is negligible
against a larger one, also after multiplication by a constant. An interval of half-width `ρ` has a
grid of step `η` with at most `3 (ρ + η) / η` points.

## Main statements

* `Real.eventually_mul_rpow_le`: comparison of two powers.
* `Real.rpow_le_mul_of_rpow_neg_one_add_le`: `N * η` dominates a power of `N`.
* `Real.inv_le_of_rpow_neg_one_add_le`: `η` is at least `1 / N`.
* `Real.exists_abs_sub_grid_le`, `Real.grid_bounds`: the grid.

## Tags

power, asymptotics, grid
-/

public section

open Filter Finset

namespace Real

/-- A smaller power is negligible, also after multiplication by a constant. -/
-- leanbrowse: supporting = a smaller power is negligible
@[blueprint "lem:smaller-power-negligible"
  (title := /-- A smaller power is negligible -/)
  (statement := /-- If $a<b$, then $Kx^a\le x^b$ for all large $x$. -/)
  (proof := /-- $x^{b-a}\to\infty$. -/)
  (latexEnv := "lemma")]
theorem eventually_mul_rpow_le {a b : ℝ} (h : a < b) (K : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * x ^ a ≤ x ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 h)).eventually_ge_atTop K, eventually_gt_atTop 0]
    with x hx h0
  calc K * x ^ a ≤ x ^ (b - a) * x ^ a := by gcongr
    _ = x ^ b := by rw [← Real.rpow_add h0, sub_add_cancel]

/-- If `η ≥ N ^ (-1 + γ)`, then `N * η` is at least the power `N ^ γ`. -/
-- leanbrowse: supporting = the size of the local parameter
@[blueprint "lem:power-le-local-parameter"
  (title := /-- $N\eta$ dominates a power of $N$ -/)
  (statement := /-- If $N>0$ and $\eta\ge N^{-1+\gamma}$, then $N\eta\ge N^\gamma$. -/)
  (proof := /-- $N\cdot N^{-1+\gamma}=N^\gamma$. -/)
  (latexEnv := "lemma")]
theorem rpow_le_mul_of_rpow_neg_one_add_le {N γ η : ℝ} (hN : 0 < N) (h : N ^ (-1 + γ) ≤ η) :
    N ^ γ ≤ N * η := by
  calc N ^ γ = N * N ^ (-1 + γ) := by
        rw [Real.rpow_add hN, Real.rpow_neg_one, mul_inv_cancel_left₀ hN.ne']
    _ ≤ N * η := by gcongr

/-- If `η ≥ N ^ (-1 + γ)` with `γ ≥ 0`, then `η` is at least `1 / N`. -/
-- leanbrowse: supporting = the size of the local parameter
@[blueprint "lem:inv-le-local-height"
  (title := /-- Local heights are at least $1/N$ -/)
  (statement := /-- If $N\ge1$, $\gamma\ge0$ and $\eta\ge N^{-1+\gamma}$, then $\eta\ge\frac1N$. -/)
  (proof := /-- $N^{-1}\le N^{-1+\gamma}$. -/)
  (latexEnv := "lemma")]
theorem inv_le_of_rpow_neg_one_add_le {N γ η : ℝ} (hN : 1 ≤ N) (hγ : 0 ≤ γ)
    (h : N ^ (-1 + γ) ≤ η) : N⁻¹ ≤ η := by
  rw [← Real.rpow_neg_one]
  exact (Real.rpow_le_rpow_of_exponent_le hN (by linarith)).trans h

/-- Every point of a window is close to a point of a finite grid. -/
-- leanbrowse: supporting = grids on an interval
@[blueprint "lem:energy-grid-point"
  (title := /-- A point of the grid -/)
  (statement := /-- If $|x-e|\le\rho$ and $\eta>0$, there is an integer $j$ with $|j|\le\lceil\rho/\eta\rceil$ and $|x-(e+j\eta)|\le\eta$. -/)
  (proof := /-- Take the integer part of $(x-e)/\eta$. -/)
  (latexEnv := "lemma")]
theorem exists_abs_sub_grid_le {x e ρ η : ℝ} (hη : 0 < η) (hx : |x - e| ≤ ρ) :
    ∃ j ∈ Icc (-⌈ρ / η⌉) ⌈ρ / η⌉, |x - (e + j * η)| ≤ η := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hx
  refine ⟨⌊(x - e) / η⌋, mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · rw [← Int.floor_neg, ← neg_div]
    exact Int.floor_le_floor (by gcongr)
  · exact (Int.floor_le_ceil _).trans (Int.ceil_le_ceil (by gcongr))
  · have h₃ := Int.floor_le ((x - e) / η)
    have h₄ := (Int.lt_floor_add_one ((x - e) / η)).le
    rw [le_div_iff₀ hη] at h₃
    rw [div_le_iff₀ hη] at h₄
    rw [abs_le]
    constructor <;> linarith

/-- The points of the grid stay near the centre, and there are few of them. -/
-- leanbrowse: supporting = grids on an interval
@[blueprint "lem:energy-grid-size"
  (title := /-- Size of the grid -/)
  (statement := /-- Let $\eta>0$ and $\rho\ge0$. If $|j|\le\lceil\rho/\eta\rceil$, then $|j\eta|\le\rho+\eta$, and there are at most $3\frac{\rho+\eta}\eta$ such integers. -/)
  (proof := /-- $\lceil x\rceil\le x+1$. -/)
  (latexEnv := "lemma")]
theorem grid_bounds {ρ η : ℝ} (hη : 0 < η) (hρ : 0 ≤ ρ) :
    (∀ j ∈ Icc (-⌈ρ / η⌉) ⌈ρ / η⌉, |(j : ℝ) * η| ≤ ρ + η) ∧
      ((Icc (-⌈ρ / η⌉) ⌈ρ / η⌉).card : ℝ) ≤ 3 * (ρ + η) / η := by
  have h : (⌈ρ / η⌉ : ℝ) * η ≤ ρ + η := by
    calc _ ≤ (ρ / η + 1) * η := by gcongr; exact (Int.ceil_lt_add_one _).le
      _ = _ := by field_simp
  have h0 : 0 ≤ ⌈ρ / η⌉ := Int.ceil_nonneg (by positivity)
  constructor
  · intro j hj
    obtain ⟨h₁, h₂⟩ := mem_Icc.1 hj
    rw [abs_mul, abs_of_pos hη]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hη.le) h
    exact_mod_cast abs_le.2 ⟨h₁, h₂⟩
  · rw [Int.card_Icc, le_div_iff₀ hη]
    have : (((⌈ρ / η⌉ + 1 - -⌈ρ / η⌉).toNat : ℤ) : ℝ) = 2 * ⌈ρ / η⌉ + 1 := by
      rw [Int.toNat_of_nonneg (by linarith)]; push_cast; ring
    rw [Int.cast_natCast] at this
    rw [this]
    linarith

end Real

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Airy.Grid

import Architect

/-!
# A uniform form bound for the rough potential

We prove an infinitesimal bound on the noise even for measurable paths with jumps.
Subtracting the interpolant through the integer samples leaves a small oscillation.
Integration by parts replaces the unit interpolant `P` by its slope. The cubic growth hypothesis
lets the position term absorb both contributions.
-/

public section

noncomputable section

open MeasureTheory Set Filter

namespace Airy

variable {A ε : ℝ} {Y f : ℝ → ℝ}

/-! ## Local oscillations -/

/-- Cubic growth of a quantity makes its square smaller than any positive linear rate
up to an additive constant. -/
@[blueprint "lem:tw-cubic"
  (title := /-- Absorption for $\delta>0$ -/)
  (statement := /-- For $x,z\ge0$, $z^3\le A(1+x)\Rightarrow z^2\le\delta x+C(A,\delta)$. -/)
  (proof := /-- Split at $z=|A|/\delta$. -/)
  (latexEnv := "lemma")]
private lemma absorb_square (A δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x z : ℝ, 0 ≤ x → 0 ≤ z → z ^ 3 ≤ A * (1 + x) →
      z ^ 2 ≤ δ * x + C := by
  refine ⟨δ + (|A| / δ) ^ 2, by positivity, fun x z hx hz h ↦ ?_⟩
  rcases le_or_gt z (|A| / δ) with hs | hs
  · linarith [pow_le_pow_left₀ hz hs 2, mul_nonneg hδ.le hx]
  have hp : 0 < z := lt_of_le_of_lt (by positivity) hs
  have ha := (le_abs_self A).trans (div_lt_iff₀ hδ |>.mp hs).le
  have he := h.trans (mul_le_mul_of_nonneg_right ha (by linarith))
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_nonneg hz (sq_nonneg (|A| / δ))]

/-- The chord differs from the path by at most the larger endpoint oscillation. -/
@[blueprint "lem:tw-osc"
  (title := /-- Interpolation error under the growth bound -/)
  (statement := /-- Under \cref{def:tw-growth} the unit interpolant $P$ of \cref{def:tw-grid} satisfies $|Y-P|^3\le A(1+x)$ for $x\ge0$. -/)
  (proof := /-- Bound the convex combination of the endpoint errors. -/)
  (latexEnv := "lemma")]
private lemma Growth.grid_error (h : Growth A Y) {x : ℝ} (hx : 0 ≤ x) :
    |Y x - grid 1 Y x| ^ 3 ≤ A * (1 + x) := by
  let a : ℝ := ⌊x⌋
  have ha : 0 ≤ a := by unfold a; exact_mod_cast Int.floor_nonneg.mpr hx
  have hl : a ≤ x := Int.floor_le x
  have hr : x < a + 1 := Int.lt_floor_add_one x
  have h₁ := h x a hx ha (by rw [abs_lt]; constructor <;> linarith)
  have h₂ := h x (a + 1) hx (by linarith) (by rw [abs_lt]; constructor <;> linarith)
  have he : Y x - grid 1 Y x =
      (a + 1 - x) * (Y x - Y a) + (x - a) * (Y x - Y (a + 1)) := by
    simp only [grid, div_one, mul_one, a]
    ring
  rw [he]
  let B := max |Y x - Y a| |Y x - Y (a + 1)|
  have hb : B ^ 3 ≤ A * (1 + x) := by
    unfold B
    rcases le_total |Y x - Y a| |Y x - Y (a + 1)| with he' | he'
    · rwa [max_eq_right he']
    · rwa [max_eq_left he']
  refine le_trans (pow_le_pow_left₀ (abs_nonneg _) ?_ 3) hb
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr.le), abs_of_nonneg (sub_nonneg.mpr hl)]
  calc
    _ ≤ (a + 1 - x) * B + (x - a) * B :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
    _ = B := by ring

/-- The slope on the cell starting at an integer is controlled at every interior point. -/
@[blueprint "lem:tw-osc-slope"
  (title := /-- Slope estimate under the growth bound -/)
  (statement := /-- Under \cref{def:tw-growth} the unit interpolant of \cref{def:tw-grid} satisfies $|P^\prime|^3\le A(1+x)$ a.e. for $x>0$. -/)
  (proof := /-- Apply \cref{lem:tw-grid-slope} and bound the increment from the left endpoint. -/)
  (latexEnv := "lemma")]
private lemma Growth.grid_slope (h : Growth A Y) :
    ∀ᵐ x ∂volume.restrict (Ioi 0), |deriv (grid 1 Y) x| ^ 3 ≤ A * (1 + x) := by
  have hA : 0 ≤ A := by simpa using h 0 0 le_rfl le_rfl (by norm_num)
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (grid_deriv_ae one_pos Y)] with x hx hc
  obtain ⟨j, ⟨hl, hr⟩, hd⟩ := hc
  simp only [mul_one, div_one] at hl hr hd
  have hj : 0 ≤ (j : ℝ) := by
    have h' : (-1 : ℝ) < j := by linarith [show 0 < x from hx]
    have : (-1 : ℤ) < j := by exact_mod_cast h'
    exact_mod_cast (show (0 : ℤ) ≤ j by omega)
  rw [hd, abs_sub_comm]
  exact (h j (j + 1) hj (by linarith) (by rw [abs_lt]; constructor <;> linarith)).trans
    (mul_le_mul_of_nonneg_left (by linarith) hA)

/-- Growth controls a measurable or discontinuous path on every compact positive interval. -/
@[blueprint "lem:tw-loc-bound"
  (title := /-- Bounded paths -/)
  (statement := /-- A path satisfying \cref{def:tw-growth} is bounded on each $[0,R]$. -/)
  (proof := /-- Use \cref{lem:tw-osc,lem:tw-cubic,lem:tw-cont} (\cref{def:tw-grid}). -/)
  (latexEnv := "lemma")]
private lemma Growth.bounded (h : Growth A Y) (R : ℝ) :
    ∃ B : ℝ, ∀ x ∈ Icc 0 R, ‖Y x‖ ≤ B := by
  obtain ⟨C, _, hc⟩ := absorb_square A 1 one_pos
  obtain ⟨B, hb⟩ := (isCompact_Icc (a := 0) (b := R)).exists_bound_of_continuousOn
    (continuous_grid one_pos Y).continuousOn
  refine ⟨R + C + 1 + B, fun x hx ↦ ?_⟩
  have he := hc x _ hx.1 (abs_nonneg _) (h.grid_error hx.1)
  rw [Real.norm_eq_abs]
  have hi := hb x hx
  rw [Real.norm_eq_abs] at hi
  have ht := abs_add_le (Y x - grid 1 Y x) (grid 1 Y x)
  rw [sub_add_cancel] at ht
  nlinarith [hx.2, sq_nonneg (|Y x - grid 1 Y x| - 1)]

/-! ## The two contributions -/

/-- One constant controls the slope term and the Young remainder for the oscillation. -/
@[blueprint "lem:tw-young"
  (title := /-- Pointwise bounds for $x\ge0$ and $\epsilon>0$ -/)
  (statement := /-- If $|z|^3\le A(1+x)$ then $|z|,z^2/\epsilon\le\epsilon x/2+B(A,\epsilon)$. -/)
  (proof := /-- Apply \cref{lem:tw-cubic} with the smaller rate. -/)
  (latexEnv := "lemma")]
private lemma noise_coefficients (A ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x z : ℝ, 0 ≤ x → |z| ^ 3 ≤ A * (1 + x) →
      |z| ≤ ε / 2 * x + B ∧ z ^ 2 ≤ ε * (ε / 2 * x + B) := by
  obtain ⟨C, hC, hc⟩ := absorb_square A (min (ε / 2) (ε * (ε / 2))) (by positivity)
  refine ⟨C + 1 + C / ε, by positivity, fun x z hx hz ↦ ?_⟩
  have he := hc x _ hx (abs_nonneg _) hz
  constructor
  · have ht := mul_le_mul_of_nonneg_right (min_le_left (ε / 2) (ε * (ε / 2))) hx
    linarith [sq_nonneg (|z| - 1/2), div_nonneg hC hε.le]
  · rw [sq_abs] at he
    have ht := mul_le_mul_of_nonneg_right (min_le_right (ε / 2) (ε * (ε / 2))) hx
    linarith [mul_div_cancel₀ C hε.ne', mul_nonneg hε.le hC]

/-- Young's inequality with a prescribed coefficient of the derivative square. -/
@[blueprint "lem:tw-cross"
  (title := /-- Mixed term -/)
  (statement := /-- For $\epsilon>0$, $z^2\le\epsilon b$ gives $|2zuv|\le\epsilon v^2+bu^2$. -/)
  (proof := /-- Complete the square for each sign. -/)
  (latexEnv := "lemma")]
private lemma cross_le {z b : ℝ} (hε : 0 < ε) (hz : z ^ 2 ≤ ε * b) (u v : ℝ) :
    |2 * z * u * v| ≤ ε * v ^ 2 + b * u ^ 2 := by
  apply le_of_mul_le_mul_left _ hε
  rw [← abs_of_pos hε, ← abs_mul, abs_of_pos hε]
  have hu := mul_le_mul_of_nonneg_right hz (sq_nonneg u)
  exact abs_le.mpr ⟨by linarith [sq_nonneg (ε * v + z * u)],
    by linarith [sq_nonneg (ε * v - z * u)]⟩

/-- The slope of the interpolant and the residual noise each use half of the position budget. -/
@[blueprint "lem:tw-both"
  (title := /-- For growth, $b=\epsilon x/2+B(A,\epsilon)$ with $\epsilon>0$ -/)
  (statement := /-- A.e. $|P'u^2|\le bu^2$ and $|2(Y-P)uv|\le\epsilon v^2+bu^2$ (\cref{def:tw-grid,def:tw-growth}). -/)
  (proof := /-- Use \cref{lem:tw-young,lem:tw-osc,lem:tw-osc-slope,lem:tw-cross}. -/)
  (latexEnv := "lemma")]
private lemma pointwise_noise_bounds (A ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Y : ℝ → ℝ}, Growth A Y →
      ∀ᵐ x ∂volume.restrict (Ioi 0), ∀ u v : ℝ,
        |2 * (Y x - grid 1 Y x) * u * v| ≤ ε * v ^ 2 + (ε / 2 * x + B) * u ^ 2 ∧
        |deriv (grid 1 Y) x * u ^ 2| ≤ (ε / 2 * x + B) * u ^ 2 := by
  obtain ⟨B, hb, hB⟩ := noise_coefficients A ε hε
  refine ⟨B, hb, fun {Y} h ↦ ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi, h.grid_slope] with x hx hd u v
  refine ⟨cross_le hε (hB x _ hx.le (h.grid_error hx.le)).2 u v, ?_⟩
  rw [abs_mul, abs_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right (hB x _ hx.le hd).1 (sq_nonneg _)

/-- A measurable path of controlled growth is locally integrable on the positive ray. -/
-- leanbrowse: supporting = oscillation bounds
@[blueprint "lem:tw-local"
  (title := /-- Local integrability -/)
  (statement := /-- Measurable paths satisfying \cref{def:tw-growth} are locally integrable on $[0,\infty)$. -/)
  (proof := /-- Bound on compact sets by \cref{lem:tw-loc-bound}. -/)
  (latexEnv := "lemma")]
lemma Growth.locallyIntegrable (h : Growth A Y) (hm : Measurable Y) :
    LocallyIntegrable Y (volume.restrict (Ioi 0)) := by
  rw [locallyIntegrable_iff]
  intro K hk
  obtain ⟨R, hr⟩ := hk.bddAbove
  obtain ⟨B, hb⟩ := h.bounded R
  refine Measure.integrableOn_of_bounded hk.measure_lt_top.ne hm.aestronglyMeasurable (M := B) ?_
  filter_upwards [ae_restrict_mem hk.measurableSet,
    ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioi)] with x hx hp
  exact hb x ⟨hp.le, hr hx⟩

/-- Subtract the interpolant and integrate its contribution by parts. -/
@[blueprint "lem:tw-ibp"
  (title := /-- Two noise terms -/)
  (statement := /-- For measurable paths with growth, $\int 2Yff'=\int 2(Y-P)ff'-\int P'f^2$ (\cref{def:tw-grid,def:tw-growth,def:tw-test}). -/)
  (proof := /-- Use \cref{lem:tw-L1,lem:tw-cont,lem:tw-glip,lem:tw-parts,lem:tw-local}. -/)
  (latexEnv := "lemma")]
private lemma split_noise (hf : IsTest f) (hm : Measurable Y) (h : Growth A Y) :
    (∫ x in Ioi (0 : ℝ), 2 * Y x * f x * deriv f x) =
      (∫ x in Ioi (0 : ℝ), 2 * (Y x - grid 1 Y x) * f x * deriv f x) -
      ∫ x in Ioi (0 : ℝ), deriv (grid 1 Y) x * f x ^ 2 := by
  have hi := hf.integrableOn_noise (continuous_grid one_pos Y).locallyIntegrable
  have hp := hf.integral_Ioi_mul_deriv (P := grid 1 Y) 0 fun b hb ↦ by
    obtain ⟨K, hk⟩ := grid_lipschitzOn one_pos Y 0 b
    exact LipschitzOnWith.absolutelyContinuousOnInterval (K := K) (by rwa [uIcc_of_le hb])
  rw [hf.2.2.1 0 le_rfl, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_sub] at hp
  simp only [mul_sub, sub_mul]
  rw [integral_sub (hf.integrableOn_noise (h.locallyIntegrable hm)) hi, hp,
    sub_neg_eq_add, add_sub_cancel_right]

/-- The two pointwise majorants add up to a multiple of the free form plus mass. -/
@[blueprint "lem:tw-cost"
  (title := /-- Integrated majorants -/)
  (statement := /-- For tests the two majorants integrate to $\epsilon Q_0+2BM$ (\cref{def:tw-energy,def:tw-mass,def:tw-test}). -/)
  (proof := /-- Distribute by \cref{lem:tw-K,lem:tw-wt,lem:tw-free-int}. -/)
  (latexEnv := "lemma")]
private lemma cost_identity (hf : IsTest f) (B ε : ℝ) :
    (∫ x in Ioi (0 : ℝ), ε * deriv f x ^ 2 + (ε / 2 * x + B) * f x ^ 2) +
      (∫ x in Ioi (0 : ℝ), (ε / 2 * x + B) * f x ^ 2) =
      ε * energy (fun _ ↦ 0) f + 2 * B * mass f := by
  have hm : Integrable (fun x ↦ f x ^ 2) := by
    simpa using hf.integrable_mul_sq (continuous_const (y := (1 : ℝ)))
  have hi : Integrable (fun x ↦ (ε / 2 * x + B) * f x ^ 2) :=
    hf.integrable_mul_sq (by fun_prop)
  simp only [energy, mass, mul_zero, zero_mul, sub_zero]
  have hsum : Integrable (fun x ↦ ε * deriv f x ^ 2 + (ε / 2 * x + B) * f x ^ 2) :=
    (hf.integrable_deriv_sq.const_mul ε).add hi
  rw [← integral_add hsum.integrableOn hi.integrableOn,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hf.integrable_free.const_mul ε).integrableOn
      (hm.const_mul (2 * B)).integrableOn]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- The noise costs an arbitrarily small fraction of the free energy plus a uniform mass term. -/
@[blueprint "lem:tw-noise"
  (title := /-- Form bound for measurable paths with growth -/)
  (statement := /-- For each $A$ and $\epsilon>0$ one constant $C$ gives $|\int 2Yff^\prime|\le\epsilon Q_0(f)+CM(f)$ for every measurable $Y$ satisfying \cref{def:tw-growth} with bound $A$ and every test (\cref{def:tw-test,def:tw-energy,def:tw-mass}). -/)
  (proof := /-- Use \cref{lem:tw-both,lem:tw-ibp,lem:tw-cost,lem:tw-wt,lem:tw-K} (\cref{def:tw-grid}). -/)
  (latexEnv := "lemma")]
theorem exists_noise_bound (A ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y f : ℝ → ℝ}, Measurable Y → Growth A Y → IsTest f →
      |∫ x in Set.Ioi (0 : ℝ), 2 * Y x * f x * deriv f x| ≤
        ε * energy (fun _ ↦ 0) f + C * mass f := by
  obtain ⟨B, hb, hB⟩ := pointwise_noise_bounds A ε hε
  refine ⟨2 * B, by positivity, fun {Y f} hm h hf ↦ ?_⟩
  have hi : Integrable (fun x ↦ (ε / 2 * x + B) * f x ^ 2) :=
    hf.integrable_mul_sq (by fun_prop)
  rw [split_noise hf hm h, ← cost_identity hf]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le ((hf.integrable_deriv_sq.const_mul ε).add hi).integrableOn
    filter_upwards [hB h] with x hx
    exact (Real.norm_eq_abs _).trans_le (hx (f x) (deriv f x)).1
  · rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le hi.integrableOn
    filter_upwards [hB h] with x hx
    exact (Real.norm_eq_abs _).trans_le (hx (f x) (deriv f x)).2

end Airy

end

end

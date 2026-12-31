/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn

import Architect
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sampling functions on a grid in the unit interval

The unit interval is divided into `N` cells `[i / N, (i + 1) / N]`. The map that sends a point to
the index of its cell takes Lebesgue measure to the uniform probability measure on the indices. If a
bounded function of two variables is continuous at almost every point, then the step functions with
one sample value for every pair of cells converge to it in `L¹`. The samples may be taken at any
points of the cells.

## Main statements

* `unitInterval.exists_measurePreserving_cell`: the index of the cell.
* `unitInterval.tendsto_integral_abs_grid_sub`: convergence of the step functions.

## Tags

Riemann sum, equidistribution
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace unitInterval

/-- **The index of the cell.** A point on the boundary of two cells belongs to one of them. -/
@[blueprint "lem:grid-cell"
  (title := /-- The index of the cell -/)
  (statement := /-- For $N\ge1$ there is a measurable map $\varphi\colon[0,1]\to\{0,\dots,N-1\}$ that takes Lebesgue measure to the uniform probability measure and satisfies $t\in\bigl[\frac{\varphi(t)}N,\frac{\varphi(t)+1}N\bigr]$ for all $t$. -/)
  (proof := /-- Take $\varphi(t)=\min(\lfloor Nt\rfloor,N-1)$. The set $\{\varphi=i\}$ lies between the half-open and the closed interval with end points $\frac iN$ and $\frac{i+1}N$. -/)
  (latexEnv := "lemma")]
theorem exists_measurePreserving_cell (N : ℕ) [NeZero N] : ∃ φ : unitInterval → Fin N,
    MeasurePreserving φ volume (uniformOn univ) ∧
      ∀ t, (t : ℝ) ∈ Icc ((φ t : ℕ) / N : ℝ) (((φ t : ℕ) + 1) / N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  let φ : unitInterval → Fin N := fun t ↦
    ⟨min ⌊N * (t : ℝ)⌋₊ (N - 1), by have := Nat.pos_of_neZero N; lia⟩
  have hφ (t : unitInterval) : (t : ℝ) ∈ Icc ((φ t : ℕ) / N : ℝ) (((φ t : ℕ) + 1) / N) := by
    have h0 : 0 ≤ N * (t : ℝ) := mul_nonneg hN.le t.property.1
    rw [mem_Icc, div_le_iff₀' hN, le_div_iff₀' hN]
    refine ⟨(Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le h0), ?_⟩
    rcases min_choice ⌊N * (t : ℝ)⌋₊ (N - 1) with h | h
    · simpa only [φ, h] using (Nat.lt_floor_add_one _).le
    · simp only [φ, h]
      rw [Nat.cast_pred (Nat.pos_of_neZero N), sub_add_cancel]
      exact mul_le_of_le_one_right hN.le t.property.2
  have hm : Measurable φ := by
    refine measurable_to_countable' fun i ↦ ?_
    have h : Measurable fun t : unitInterval ↦ min ⌊N * (t : ℝ)⌋₊ (N - 1) :=
      (Nat.measurable_floor.comp (measurable_subtypeVal.const_mul (N : ℝ))).min measurable_const
    convert h (measurableSet_singleton (i : ℕ)) using 1
    ext t
    simp [φ, Fin.ext_iff]
  refine ⟨φ, ⟨hm, Measure.ext_of_singleton fun i ↦ ?_⟩, hφ⟩
  have hi : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  let a : unitInterval := ⟨i / N, by positivity, (div_le_one hN).2 (by linarith)⟩
  let b : unitInterval := ⟨(i + 1) / N, by positivity, (div_le_one hN).2 hi⟩
  have hab : (b - a : ℝ) = (N : ℝ)⁻¹ := by simp only [a, b]; field_simp; ring
  rw [Measure.map_apply hm (measurableSet_singleton i), uniformOn_univ, Measure.count_singleton,
    Fintype.card_fin, one_div, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hN, ← hab]
  refine le_antisymm ?_ ?_
  · rw [← volume_Icc]
    refine measure_mono ?_
    rintro t rfl
    exact hφ t
  · rw [← volume_Ico]
    refine measure_mono fun t ht ↦ Fin.ext ?_
    have h1 : (i : ℝ) ≤ N * t := (div_le_iff₀' hN).1 ht.1
    have h2 : N * (t : ℝ) < i + 1 := (lt_div_iff₀' hN).1 ht.2
    have h3 : ⌊N * (t : ℝ)⌋₊ = i :=
      (Nat.floor_eq_iff (mul_nonneg hN.le t.property.1)).2 ⟨h1, h2⟩
    have := i.isLt
    simp only [φ, h3]
    lia

/-- **Step functions on a grid.** The point `x k i` lies in the `i`-th of `N k` cells, and `φ k t`
is the index of a cell that contains `t`. If `S` is bounded and continuous at almost every point of
the unit square, then the step functions converge to `S` in `L¹`. -/
@[blueprint "lem:grid-step-functions"
  (title := /-- Step functions on a grid -/)
  (statement := /-- Let $S\colon[0,1]^2\to\mathbb R$ be bounded, measurable and continuous at almost every point, and let $N_k\to\infty$ along a filter. Let $x_{k,i}\in\bigl[\frac i{N_k},\frac{i+1}{N_k}\bigr]$ for $0\le i<N_k$, and let $\varphi_k\colon[0,1]\to\{0,\dots,N_k-1\}$ be measurable with $t\in\bigl[\frac{\varphi_k(t)}{N_k},\frac{\varphi_k(t)+1}{N_k}\bigr]$ for all $t$. Then $\int_0^1\int_0^1\bigl|S(x_{k,\varphi_k(s)},x_{k,\varphi_k(t)})-S(s,t)\bigr|\,dt\,ds\to0$. -/)
  (proof := /-- The points $x_{k,\varphi_k(t)}$ converge to $t$, so the integrand tends to zero at every point where $S$ is continuous. Apply dominated convergence. It suffices to consider the filter generated by $N_k$, which has a countable basis. -/)
  (latexEnv := "lemma")]
theorem tendsto_integral_abs_grid_sub {S : unitInterval → unitInterval → ℝ}
    (hS : Measurable (Function.uncurry S)) {B : ℝ} (hB : ∀ s t, |S s t| ≤ B)
    (hc : ∀ᵐ p, ContinuousAt (Function.uncurry S) p) {ι : Type*} {l : Filter ι} {N : ι → ℕ}
    (hN : Tendsto N l atTop) {x : ∀ k, Fin (N k) → unitInterval}
    (hx : ∀ k (i : Fin (N k)), (x k i : ℝ) ∈ Icc ((i : ℕ) / N k : ℝ) (((i : ℕ) + 1) / N k))
    {φ : ∀ k, unitInterval → Fin (N k)} (hφm : ∀ k, Measurable (φ k))
    (hφ : ∀ k t, (t : ℝ) ∈ Icc ((φ k t : ℕ) / N k : ℝ) (((φ k t : ℕ) + 1) / N k)) :
    Tendsto (fun k ↦ ∫ p : unitInterval × unitInterval,
      |S (x k (φ k p.1)) (x k (φ k p.2)) - S p.1 p.2|) l (𝓝 0) := by
  have hy (k : ι) : Measurable fun t ↦ x k (φ k t) :=
    (Measurable.of_discrete (f := x k)).comp (hφm k)
  have hlim (t : unitInterval) : Tendsto (fun k ↦ x k (φ k t)) (comap N atTop) (𝓝 t) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_)
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp tendsto_comap))
    have h1 := hx k (φ k t)
    have h2 := hφ k t
    rw [mem_Icc, add_div, one_div] at h1 h2
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    simp only [Function.comp_apply]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hm (k : ι) : AEStronglyMeasurable (fun p : unitInterval × unitInterval ↦
      |S (x k (φ k p.1)) (x k (φ k p.2)) - S p.1 p.2|) :=
    ((hS.comp (((hy k).comp measurable_fst).prodMk ((hy k).comp measurable_snd))).sub
      hS).norm.aestronglyMeasurable
  have hb (k : ι) (p : unitInterval × unitInterval) :
      ‖|S (x k (φ k p.1)) (x k (φ k p.2)) - S p.1 p.2|‖ ≤ B + B := by
    rw [norm_abs_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hB _ _) (hB _ _))
  refine Tendsto.mono_left ?_ hN.le_comap
  rw [← integral_zero (unitInterval × unitInterval) ℝ]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B + B) (.of_forall hm)
    (.of_forall fun k ↦ .of_forall (hb k)) (integrable_const _) ?_
  filter_upwards [hc] with p hp
  have h1 := hp.tendsto.comp ((hlim p.1).prodMk_nhds (hlim p.2))
  simpa [Function.uncurry_def] using (h1.sub_const (S p.1 p.2)).abs

end unitInterval

end

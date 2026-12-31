/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.RightEdge.EdgeBound

import ProbLib.QVE.Boundedness.UnitInterval
import ProbLib.RandomMatrix.EdgeUniversality.GaussianComparison
import ProbLib.RandomMatrix.LocalLaw.WholeSpectrum

/-!
# Variance tests for the largest eigenvalues

The directed row diameter test gives Gaussian comparison from the variances alone.
The test supplies the edge location, and the density determines its scale.
For the sampled profile `1 + x + y` the interval criterion gives a single bound for all grids.
-/

open Matrix MeasureTheory ProbabilityTheory RandomMatrix
open scoped NNReal

/-- **Row test.** A directed row diameter smaller than the least row sum gives an edge bound. -/
public theorem RandomMatrix.exists_edgeBound_of_rowDiameter_lt {C p r D : ℝ}
    (hr : 0 < r) (hD : 0 ≤ D) (hDr : D < r)
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {s : Matrix n n ℝ}
    (hs : IsVarianceProfile s C p 1) (hrow : ∀ i, r ≤ ∑ j, s i j)
    (hd : ∀ i k, Fintype.card n * ∑ j, (max (s i j - s k j) 0) ^ 2 ≤ D ^ 2) :
    ∃ e, EdgeBound s e (√r - D / √r)⁻¹ := by
  have hpos := sub_pos.2 hDr
  rw [show (√r - D / √r)⁻¹ = (r - D)⁻¹ * √r by
    nth_rw 1 [← Real.div_sqrt (x := r)]
    rw [← sub_div, inv_div, div_eq_inv_mul]]
  refine exists_edgeBound_of_concentration hr (inv_pos.2 hpos) hs hrow fun i ↦ ?_
  rw [inv_inv, show (Fintype.card n : ℝ) / r ^ 2 = ∑ _ : n, r⁻¹ ^ 2 by
    simp [div_eq_mul_inv, inv_pow]]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk := Real.sqrt_le_iff.2 ⟨hD, hd i k⟩
  gcongr
  linarith only [hk]

/-- The variances determine a normalization for which Gaussian comparison holds. -/
example (C p r D : ℝ) (μ : ℕ → ℝ) (m : ℕ) (hp : 0 < p)
    (hr : 0 < r) (hD : 0 ≤ D) (hDr : D < r) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ N₀ : ℕ, ∀ {n Ω Ω' : Type} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [MeasurableSpace Ω] [MeasurableSpace Ω']
      {P : Measure Ω} {P' : Measure Ω'} {H : Ω → Matrix n n ℂ} {G : Ω' → Matrix n n ℂ} {β : ℝ},
      IsWignerType H P → IsFlat (varianceMatrix H P) C → HasRelativeMomentBounds H P μ →
      IsFullInClass H P p β →
      (∀ i, r ≤ ∑ j, varianceMatrix H P i j) →
      (∀ i k, Fintype.card n * ∑ j,
        (max (varianceMatrix H P i j - varianceMatrix H P k j) 0) ^ 2 ≤ D ^ 2) →
      IsGaussianEnsemble G P' β → N₀ ≤ Fintype.card n →
      ∃ e γ, IsRightEdge (varianceMatrix H P) e γ ∧ ∀ (hm : m ≤ Fintype.card n)
      {F : (Fin m → ℝ) → ℝ} {K : ℝ≥0} {B : ℝ}, LipschitzWith K F → (∀ x, |F x| ≤ B) →
      |∫ ω, F (edgeVector hm e γ (H ω).sortedEigenvalues) ∂P -
        ∫ ω, F (edgeVector hm 2 1 (G ω).sortedEigenvalues) ∂P'| ≤
        (K + B) * (Fintype.card n : ℝ) ^ (-ν) := by
  obtain ⟨ν, hν, N₀, compare⟩ :=
    exists_forall_abs_integral_edge_sub_le.{0, 0, 0} C p (√r - D / √r)⁻¹ μ m hp
  refine ⟨ν, hν, max N₀ 1, ?_⟩
  intro n Ω Ω' _ _ _ _ _ _ P P' H G β hH hC hμ hfull hrow hdiam hG hN
  have : Nonempty n := Fintype.card_pos_iff.1 (le_of_max_le_right hN)
  have prim := hfull.isPrimitiveWignerType hp hH hC hμ
  have hs := prim.isVarianceProfile
  obtain ⟨e, bound⟩ := exists_edgeBound_of_rowDiameter_lt hr hD hDr hs hrow hdiam
  obtain ⟨b, γ, he⟩ := hs.exists_isRightEdge
  obtain rfl := ((edgeBound_iff hs).mp bound).1.unique he.isGreatest
  exact ⟨e, γ, he, compare hH hC hμ hfull bound he hG (le_of_max_le_left hN)⟩

/-- Sampling `1 + x + y` at the left endpoints gives a bound independent of the grid size. -/
example : ∃ Φ : ℝ, ∀ N : ℕ, SolutionBoundedBy
    (Matrix.of fun i j : Fin N ↦ (N : ℝ)⁻¹ * (1 + (i : ℝ) / N + (j : ℝ) / N)) Φ := by
  obtain ⟨Φ, bound⟩ := QVE.exists_forall_norm_solution_le_sampled 3 1
    (φ := 1) one_pos (ε := 1) one_pos (ℓ := 1) one_pos
  refine ⟨Φ, fun N z _ i ↦ bound (fun x y ↦ 1 + x + y) 0 ?_ ?_ ?_ N z i⟩
  · intro x hx y hy
    norm_num
    exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2], by ring⟩
  · intro x hx y hy _
    norm_num
    linarith [hx.1, hy.1]
  · intro x hx
    refine ⟨Set.Icc 0 1, Set.Subset.rfl, hx, Set.ordConnected_Icc, by simp, ?_⟩
    intro y hy
    refine ⟨by simp, fun w _ ↦ ?_⟩
    have hxy : |x - y| ≤ 1 := abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    simpa using hxy

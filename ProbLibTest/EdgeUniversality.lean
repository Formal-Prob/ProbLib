/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

import ProbLib.QVE.RightEdge.ConstantRows
import ProbLib.RandomMatrix.EdgeUniversality.GaussianComparison

/-!
# The largest eigenvalues of a symmetric matrix of random signs

Every variance is `1 / N`, so both certificate vectors can be taken equal to one.
The unit row sums give the same edge and scale as the semicircle law.
-/

open Matrix MeasureTheory ProbabilityTheory RandomMatrix
open scoped NNReal

/-- The comparison for real Wigner-type matrices whose entries have absolute value `1 / √N`. -/
example (m : ℕ) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ N₀ : ℕ, ∀ {n Ω Ω' : Type} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [MeasurableSpace Ω] [MeasurableSpace Ω']
      {P : Measure Ω} {P' : Measure Ω'} {H : Ω → Matrix n n ℂ} {G : Ω' → Matrix n n ℂ},
      IsWignerType H P → (∀ ω i j, (H ω i j).im = 0) →
      (∀ ω i j, ‖H ω i j‖ = (√(Fintype.card n : ℝ))⁻¹) → IsGOE G P' →
      N₀ ≤ Fintype.card n → ∀ (hm : m ≤ Fintype.card n)
      {F : (Fin m → ℝ) → ℝ} {K : ℝ≥0} {B : ℝ}, LipschitzWith K F → (∀ x, |F x| ≤ B) →
      |∫ ω, F (edgeVector hm 2 1 (H ω).sortedEigenvalues) ∂P -
        ∫ ω, F (edgeVector hm 2 1 (G ω).sortedEigenvalues) ∂P'| ≤
        (K + B) * (Fintype.card n : ℝ) ^ (-ν) := by
  obtain ⟨ν, hν, N₀, compare⟩ :=
    exists_forall_abs_integral_edge_sub_le.{0, 0, 0} 1 1 1 (fun _ ↦ 1) m one_pos
  refine ⟨ν, hν, max N₀ 1, ?_⟩
  intro n Ω Ω' _ _ _ _ _ _ P P' H G hH hre hsign hG hN
  have : Nonempty n := Fintype.card_pos_iff.1 (le_of_max_le_right hN)
  have := hH.isProbabilityMeasure
  have variance (i j : n) : varianceMatrix H P i j = (Fintype.card n : ℝ)⁻¹ := by
    simp [varianceMatrix, hsign, Real.sq_sqrt]
  have flat : IsFlat (varianceMatrix H P) 1 := fun i j ↦ by rw [variance, one_div]
  have full : IsFullInClass H P 1 1 :=
    .inr ⟨rfl, hre, fun i j ↦ by rw [variance, one_div]⟩
  have moments : HasRelativeMomentBounds H P (fun _ ↦ 1) := by
    intro k i j
    simp only [hsign, variance]
    exact ⟨integrable_const _, by simp⟩
  have rows (i : n) : ∑ j, varianceMatrix H P i j = 1 := by simp [variance]
  let cert : EdgeCertificate (varianceMatrix H P) 2 :=
    { u := fun _ ↦ 1
      h := fun _ ↦ 1
      pos := fun _ ↦ one_pos
      weight_pos := fun _ ↦ one_pos
      equation := fun i ↦ by simp [rows, one_add_one_eq_two]
      linear := fun i ↦ by simp [rows] }
  have bound : EdgeBound (varianceMatrix H P) 2 1 := ⟨cert, fun _ ↦ le_rfl⟩
  have edge : IsRightEdge (varianceMatrix H P) 2 1 := by
    simpa using isRightEdge_of_sum_eq one_pos (varianceMatrix_nonneg H P) rows
  exact compare hH flat moments full bound edge (.inl ⟨rfl, hG⟩) (le_of_max_le_left hN)

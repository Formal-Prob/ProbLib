/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

import ProbLib.RandomMatrix.DysonBrownian

/-! Dyson Brownian motion, without local laws. -/

open MeasureTheory ProbabilityTheory RandomMatrix
open scoped NNReal

example {ι Ω : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {W : ℝ≥0 → Ω → ι → ℝ}
    (hW : IsAdaptedBrownian W ℱ P) {x : ι → ℝ} (hx : StrictAnti x) {c : ℝ}
    (hc : c ^ 2 / 2 ≤ (Fintype.card ι : ℝ)⁻¹) :
    ∃ X : ℝ≥0 → Ω → ι → ℝ, (∀ t, Measurable[ℱ t] (X t)) ∧
      ∀ᵐ ω ∂P, IsDysonPath x (fun t ↦ c • W t ω) (X · ω) :=
  exists_isDysonPath hW hx hc

-- At the critical noise strength (β = 1), the particles stay ordered for all times.
example {ι : Type} [Fintype ι] [LinearOrder ι] {x : ι → ℝ} (hx : StrictAnti x) :
    ∃ Ω : Type, ∃ m : MeasurableSpace Ω, ∃ P : Measure Ω, IsProbabilityMeasure P ∧
      ∃ (ℱ : Filtration ℝ≥0 m) (W X : ℝ≥0 → Ω → ι → ℝ), IsAdaptedBrownian W ℱ P ∧
        (∀ t, Measurable[ℱ t] (X t)) ∧ ∀ᵐ ω ∂P,
          IsDysonPath x (fun t ↦ √(2 / (Fintype.card ι : ℝ)) • W t ω) (X · ω) ∧
          ∀ t, StrictAnti (X t ω) := by
  have hc : √(2 / (Fintype.card ι : ℝ)) ^ 2 / 2 ≤ (Fintype.card ι : ℝ)⁻¹ := by
    rw [Real.sq_sqrt (by positivity), div_eq_mul_inv, div_eq_mul_inv]
    exact le_of_eq (by ring)
  obtain ⟨Ω, m, P, hP, ℱ, W, X, hW, hm, hX⟩ := exists_isAdaptedBrownian_isDysonPath hx hc
  refine ⟨Ω, m, P, hP, ℱ, W, X, hW, hm, ?_⟩
  filter_upwards [hX] with ω hω using ⟨hω, hω.strictAnti_apply hx (by simp [hW.apply_zero])⟩

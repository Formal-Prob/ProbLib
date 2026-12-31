/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

import ProbLib.QVE
import ProbLib.RandomMatrix.LocalLaw
import ProbLib.RandomMatrix.Universality

/-! The assumptions of the main theorems are consistent. -/

open Matrix MeasureTheory ProbabilityTheory RandomMatrix

/-- The assumptions of the theorems can hold together: a GUE matrix satisfies all of them, in every dimension
and with the same constants. The last four are those of
`RandomMatrix.exists_forall_abs_integral_gap_sub_le`, at `τ = 0`. -/
example : ∃ μ : ℕ → ℝ, ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
    [MeasurableSpace n] [DiscreteMeasurableSpace n],
    ∃ H : (n × n × Bool → ℝ) → Matrix n n ℂ,
      let s := varianceMatrix H (stdGaussianMeasure (n × n × Bool))
      IsGUE H (stdGaussianMeasure (n × n × Bool)) ∧
      IsWignerType H (stdGaussianMeasure (n × n × Bool)) ∧
      IsPrimitiveWignerType H (stdGaussianMeasure (n × n × Bool)) 1 1 1 μ ∧
      IsVarianceProfileWithBoundedSolution s 1 1 1 1 ∧
      QVE.HasBoundedSolution (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j)
        0 1 0 1 1 1 ∧
      IsFlat s 1 ∧ HasRelativeMomentBounds H (stdGaussianMeasure (n × n × Bool)) μ ∧
      IsFull H (stdGaussianMeasure (n × n × Bool)) (1 / 2) ∧ QVE.IsBulkPoint s (1 / 2) 1 1 0 := by
  obtain ⟨μ, hμ⟩ := exists_hasRelativeMomentBounds_of_isGaussianHermitian
  refine ⟨μ, fun n _ _ _ _ _ ↦ ?_⟩
  obtain ⟨H, hg⟩ := exists_isGUE n
  have hW := hg.isWignerType
  have hF : IsFlat (varianceMatrix H (stdGaussianMeasure (n × n × Bool))) 1 := fun i j ↦ by
    rw [hg.varianceMatrix_eq, one_div]
  have hm := hμ hg.toIsGaussianHermitian
  have hfull : IsFull H (stdGaussianMeasure (n × n × Bool)) (1 / 2) :=
    ((IsGaussianEnsemble.isFullInClass (.inr ⟨rfl, hg⟩)).resolve_right (by norm_num)).2
  have hbulk :
      QVE.IsBulkPoint (varianceMatrix H (stdGaussianMeasure (n × n × Bool))) (1 / 2) 1 1 0 := by
    refine QVE.isBulkPoint_of_sum_eq_one (varianceMatrix_nonneg _ _) (fun i ↦ ?_) (by simp) ?_
      (.inl rfl)
    · simp [hg.varianceMatrix_eq]
    · rw [show (4 : ℝ) - 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]; norm_num
  have hP := IsPrimitiveWignerType.of_div_card_le (p := 1) one_pos hW hF
    (fun i j ↦ by rw [hg.varianceMatrix_eq, one_div]) hm
  have hb : SolutionBoundedBy (varianceMatrix H (stdGaussianMeasure (n × n × Bool))) 1 := by
    intro z _ i
    have mass (j : n) :
        ((varianceMatrix H (stdGaussianMeasure (n × n × Bool))).toKernel j).real Set.univ = 1 := by
      rw [Matrix.measureReal_toKernel_univ (varianceMatrix_nonneg _ _)]
      simp [hg.varianceMatrix_eq]
    simpa using QVE.norm_solution_le_of_const_mass one_pos mass z i
  have hB := hP.isVarianceProfileWithBoundedSolution hb
  exact ⟨H, hg, hW, hP, hB, by simpa using hB.hasBoundedSolution_profile, hF, hm, hfull, hbulk⟩

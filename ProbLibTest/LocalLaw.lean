/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

import ProbLib.RandomMatrix.LocalLaw

/-! Local laws for a matrix whose variances are between `c / N` and `C / N`. -/

open MeasureTheory RandomMatrix Matrix

universe u v

/-- Eigenvectors with eigenvalues in the bulk are delocalised. -/
example (C : ℝ) {c r ε D : ℝ} (hc : 0 < c) (hr : 0 < r) (hε : 0 < ε) (hD : 0 < D)
    (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsWignerType H P → IsFlat (varianceMatrix H P) C →
      (∀ i j, c / Fintype.card n ≤ varianceMatrix H P i j) → HasRelativeMomentBounds H P μ →
      N₀ ≤ Fintype.card n → ∀ {I : Set ℝ}, (∀ τ ∈ I, QVE.IsBulkPoint (varianceMatrix H P) r 1 1 τ) →
      P {ω | ∀ (u : n → ℂ) (E : ℝ), (H ω).mulVec u = (E : ℂ) • u → E ∈ I →
        ∀ k, ‖u k‖ ^ 2 ≤ (Fintype.card n : ℝ) ^ (-1 + ε) * ∑ j, ‖u j‖ ^ 2}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨N₀, law⟩ := exists_forall_norm_sq_eigenvector_le_of_isBulkPoint.{u,v} C c 1 hr one_pos hε hD μ
  refine ⟨N₀, ?_⟩
  intro n Ω _ _ _ _ _ P H hH hC hlow hm hN I hI
  exact law (.of_div_card_le hc hH hC hlow hm) hN hI

/-- All eigenvectors are delocalised if the solution is bounded. -/
example (C Φ : ℝ) {c ε D : ℝ} (hc : 0 < c) (hε : 0 < ε) (hD : 0 < D)
    (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsWignerType H P → IsFlat (varianceMatrix H P) C →
      (∀ i j, c / Fintype.card n ≤ varianceMatrix H P i j) → HasRelativeMomentBounds H P μ →
      SolutionBoundedBy (varianceMatrix H P) Φ → N₀ ≤ Fintype.card n →
      P {ω | ∀ (u : n → ℂ) (E : ℝ), (H ω).mulVec u = (E : ℂ) • u →
        ∀ k, ‖u k‖ ^ 2 ≤ (Fintype.card n : ℝ) ^ (-1 + ε) * ∑ j, ‖u j‖ ^ 2}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨N₀, law⟩ := exists_forall_norm_sq_eigenvector_le_of_bounded_solution.{u,v} C c Φ 1 hε hD μ
  refine ⟨N₀, ?_⟩
  intro n Ω _ _ _ _ _ P H hH hC hlow hm hb hN
  exact law (.of_div_card_le hc hH hC hlow hm) hb hN

/-- The largest eigenvalue is within `N ^ (ε - 2 / 3)` of the right edge of the density of states. -/
example (C Φ : ℝ) {c ε D : ℝ} (hc : 0 < c) (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsWignerType H P → IsFlat (varianceMatrix H P) C →
      (∀ i j, c / Fintype.card n ≤ varianceMatrix H P i j) → HasRelativeMomentBounds H P μ →
      SolutionBoundedBy (varianceMatrix H P) Φ → N₀ ≤ Fintype.card n →
      ∀ (k : Fin (Fintype.card n)), k.val = 0 →
      ∀ e, IsGreatest (densityOfStates (varianceMatrix H P)).support e →
      P {ω | |(H ω).sortedEigenvalues k - e| ≤ (Fintype.card n : ℝ) ^ (ε - 2 / 3)}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨δ, hδ, law⟩ := exists_forall_abs_sortedEigenvalues_sub_le_of_extreme_edge.{u,v} C c Φ 1
  obtain ⟨N₀, bound⟩ := law hε hD μ
  refine ⟨N₀, ?_⟩
  intro n Ω _ _ _ _ _ P H hH hC hlow hm hb hN k hk e he
  have : Nonempty n := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt k.isLt)
  have mass : (densityOfStates (varianceMatrix H P)).real (Set.Iic e) = 1 := by
    have full : Set.Iic e ∈ ae (densityOfStates (varianceMatrix H P)) :=
      Filter.mem_of_superset Measure.support_mem_ae (fun _ hx ↦ he.2 hx)
    rw [measureReal_def, (mem_ae_iff_prob_eq_one measurableSet_Iic).mp full, ENNReal.toReal_one]
  refine le_trans (measure_mono (Set.compl_subset_compl.mpr ?_))
    (bound (.of_div_card_le hc hH hC hlow hm) hb hN)
  intro ω hω
  exact (hω e k (by simp [hk, mass])).1 e he (by linarith) le_rfl

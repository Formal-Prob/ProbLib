/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

import ProbLib.QVE.Basic
import ProbLib.QVE.RightEdge.ConstantRows
import ProbLib.QVE.RightEdge.EdgeBound
import ProbLib.RandomMatrix.LocalLaw.WholeSpectrum
import ProbLib.RandomMatrix.TracyWidom.WignerLimit
import ProbLibTest.EdgeBound

/-!
# Applications of the Tracy–Widom limit

The first example is the limit of the largest eigenvalue alone. The last one has conditions on the
variances only, and none on the solution of the quadratic vector equation.

The second example is a symmetric matrix of random signs. Real Wigner entries of magnitude `1 / √N` have variance `1 / N`. The variance matrix
has row sums one, which gives the solution bound, the edge two and the scale one.
For more general variances a uniform directed row diameter bound gives the edge limit.
-/

open Filter Matrix MeasureTheory ProbabilityTheory RandomMatrix

section

universe u v

variable {n : ℕ → Type u} {Ω : ℕ → Type v} [∀ l, Fintype (n l)] [∀ l, DecidableEq (n l)]
  [∀ l, MeasurableSpace (Ω l)] {P : ∀ l, Measure (Ω l)} [∀ l, IsProbabilityMeasure (P l)]
  [∀ l, MeasurableSpace (n l)] [∀ l, DiscreteMeasurableSpace (n l)]

/-- Project the joint limit for one eigenvalue onto the real line. -/
example [∀ l, Nonempty (n l)]
    {β : ℝ} {C q Φ : ℝ} {μ : ℕ → ℝ}
    {H : ∀ l, Ω l → Matrix (n l) (n l) ℂ} {e γ : ℕ → ℝ} (hq : 0 < q)
    (hN : Tendsto (fun l ↦ Fintype.card (n l)) atTop atTop)
    (hH : ∀ l, IsWignerType (H l) (P l))
    (hC : ∀ l, IsFlat (varianceMatrix (H l) (P l)) C)
    (hμ : ∀ l, HasRelativeMomentBounds (H l) (P l) μ)
    (hsym : ∀ l, IsFullInClass (H l) (P l) q β)
    (hb : ∀ l, EdgeBound (varianceMatrix (H l) (P l)) (e l) Φ)
    (he : ∀ l, IsRightEdge (varianceMatrix (H l) (P l)) (e l) (γ l)) :
    TendstoInDistribution
      (fun l ω ↦ γ l * (Fintype.card (n l) : ℝ) ^ (2 / 3 : ℝ) *
        ((H l ω).sortedEigenvalues ⟨0, Fintype.card_pos⟩ - e l))
      atTop (fun x : Fin 1 → ℝ ↦ x 0) P (tracyWidom β 1) :=
  (tendstoInDistribution_wigner_edge hq hN (fun _ ↦ Fintype.card_pos) hH hC hμ hsym hb he
    (m := 1)).continuous_comp (continuous_apply (0 : Fin 1))

end

/-- The largest eigenvalue of a normalized symmetric sign matrix has the GOE edge limit. -/
example {n Ω : ℕ → Type*} [∀ l, Fintype (n l)] [∀ l, DecidableEq (n l)] [∀ l, Nonempty (n l)]
    [∀ l, MeasurableSpace (n l)] [∀ l, DiscreteMeasurableSpace (n l)]
    [∀ l, MeasurableSpace (Ω l)] {P : ∀ l, Measure (Ω l)} [∀ l, IsProbabilityMeasure (P l)]
    {H : ∀ l, Ω l → Matrix (n l) (n l) ℂ}
    (hN : Tendsto (fun l ↦ Fintype.card (n l)) atTop atTop)
    (hH : ∀ l, IsWignerType (H l) (P l))
    (hre : ∀ l ω i j, (H l ω i j).im = 0)
    (hsign : ∀ l ω i j, ‖H l ω i j‖ = (√(Fintype.card (n l) : ℝ))⁻¹) :
    TendstoInDistribution
      (fun l ω ↦ (Fintype.card (n l) : ℝ) ^ (2 / 3 : ℝ) *
        ((H l ω).sortedEigenvalues ⟨0, Fintype.card_pos⟩ - 2))
      atTop (fun x : Fin 1 → ℝ ↦ x 0) P (tracyWidom 1 1) := by
  have variance (l) (i j : n l) :
      varianceMatrix (H l) (P l) i j = (Fintype.card (n l) : ℝ)⁻¹ := by
    simp [varianceMatrix, hsign, Real.sq_sqrt]
  have rows (l) (i : n l) : ∑ j, varianceMatrix (H l) (P l) i j = 1 := by
    simp [variance]
  have flat (l) : IsFlat (varianceMatrix (H l) (P l)) 1 :=
    fun i j ↦ by rw [variance, one_div]
  have moments (l) : HasRelativeMomentBounds (H l) (P l) (fun _ ↦ 1) := by
    intro k i j
    simp only [hsign, variance]
    exact ⟨integrable_const _, by simp⟩
  have full (l) : IsFullInClass (H l) (P l) 1 1 :=
    .inr ⟨rfl, hre l, fun i j ↦ by rw [variance, one_div]⟩
  have edge (l) : IsRightEdge (varianceMatrix (H l) (P l)) 2 1 := by
    simpa using isRightEdge_of_sum_eq one_pos (varianceMatrix_nonneg _ _) (rows l)
  have bound (l) : EdgeBound (varianceMatrix (H l) (P l)) 2 1 :=
    SolutionBoundedBy.edgeBound
      (fun z _ i ↦ by
        simpa using QVE.norm_solution_le_of_const_mass one_pos
          (fun i ↦ (measureReal_toKernel_univ (varianceMatrix_nonneg _ _) i).trans (rows l i)) z i)
      ⟨varianceMatrix_nonneg _ _, flat l,
        ((full l).isPrimitiveWignerType one_pos (hH l) (flat l) (moments l)).isUniformlyPrimitive,
        (hH l).varianceMatrix_comm⟩
      (edge l).isGreatest
  have joint := tendstoInDistribution_wigner_edge (m := 1) (e := fun _ ↦ 2) (γ := fun _ ↦ 1)
    one_pos hN (fun _ ↦ Fintype.card_pos) hH flat moments full bound edge
  simpa only [Function.comp_def, id_eq, edgeVector, Fin.castLE, Fin.val_zero, one_mul] using
    joint.continuous_comp (continuous_apply (0 : Fin 1))

/-- **Tracy–Widom fluctuations from the variances alone.** There is no hypothesis on the solution
of the quadratic vector equation. All row sums are at least `r`, and the directed row
diameter in the scaled quadratic distance is bounded by one fixed `D < r` across all sizes. -/
example {n Ω : ℕ → Type*} [∀ l, Fintype (n l)] [∀ l, DecidableEq (n l)] [∀ l, Nonempty (n l)]
    [∀ l, MeasurableSpace (n l)] [∀ l, DiscreteMeasurableSpace (n l)]
    [∀ l, MeasurableSpace (Ω l)] {P : ∀ l, Measure (Ω l)} [∀ l, IsProbabilityMeasure (P l)]
    {H : ∀ l, Ω l → Matrix (n l) (n l) ℂ} {C q r D β : ℝ} {μ : ℕ → ℝ} {m : ℕ}
    (hq : 0 < q) (hr : 0 < r) (hD : 0 ≤ D) (hDr : D < r)
    (hN : Tendsto (fun l ↦ Fintype.card (n l)) atTop atTop) (hm : ∀ l, m ≤ Fintype.card (n l))
    (hH : ∀ l, IsWignerType (H l) (P l)) (hC : ∀ l, IsFlat (varianceMatrix (H l) (P l)) C)
    (hμ : ∀ l, HasRelativeMomentBounds (H l) (P l) μ)
    (hsym : ∀ l, IsFullInClass (H l) (P l) q β)
    (hrow : ∀ l i, r ≤ ∑ j, varianceMatrix (H l) (P l) i j)
    (hdist : ∀ l i k, Fintype.card (n l) * ∑ j,
      (max (varianceMatrix (H l) (P l) i j - varianceMatrix (H l) (P l) k j) 0) ^ 2 ≤ D ^ 2) :
    ∃ e γ : ℕ → ℝ, (∀ l, IsRightEdge (varianceMatrix (H l) (P l)) (e l) (γ l)) ∧
      TendstoInDistribution (fun l ω ↦ edgeVector (hm l) (e l) (γ l) (H l ω).sortedEigenvalues)
        atTop id P (tracyWidom β m) := by
  have hs (l) : IsVarianceProfile (varianceMatrix (H l) (P l)) C q 1 :=
    ((hsym l).isPrimitiveWignerType hq (hH l) (hC l) (hμ l)).isVarianceProfile
  choose e bound using fun l ↦
    exists_edgeBound_of_rowDiameter_lt hr hD hDr (hs l) (hrow l) (hdist l)
  choose b γ edge using fun l ↦ (hs l).exists_isRightEdge
  obtain rfl : e = b := funext fun l ↦
    ((edgeBound_iff (hs l)).mp (bound l)).1.unique (edge l).isGreatest
  exact ⟨e, γ, edge, tendstoInDistribution_wigner_edge hq hN hm hH hC hμ hsym bound edge⟩

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

import ProbLib.RandomMatrix.Universality

/-! Universality of the gaps in the bulk. -/

open MeasureTheory ProbabilityTheory RandomMatrix Matrix Filter
open scoped NNReal Topology

/-- The scaled gaps of two sequences of matrices of the same symmetry class are asymptotically equal. Compare both
with the same Gaussian matrix, for labels at the same distance from the centre. -/
example {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ → Type}
    [∀ t, Fintype (n t)] [∀ t, DecidableEq (n t)]
    [∀ t, MeasurableSpace (n t)] [∀ t, DiscreteMeasurableSpace (n t)]
    {H J G : ∀ t, Ω → Matrix (n t) (n t) ℂ}
    {C q r β M : ℝ} {μ : ℕ → ℝ} (hq : 0 < q) (hr : 0 < r)
    (grow : Tendsto (fun t ↦ Fintype.card (n t)) atTop atTop)
    (gauss : ∀ t, IsGaussianEnsemble (G t) P β)
    {m : ℕ} {k : ∀ t, Fin (Fintype.card (n t))}
    {b : ∀ t, Fin m → Fin (Fintype.card (n t))}
    (center : ∀ t, |(Fintype.card (n t) / 2 : ℝ) - k t| ≤ 1)
    {F : (Fin m → ℝ) → ℝ} {K : ℝ≥0} {B : ℝ} (lip : LipschitzWith K F)
    (bounded : ∀ x, |F x| ≤ B)
    {i j : ∀ t, Fin (Fintype.card (n t))}
    {l l' : ∀ t, Fin m → Fin (Fintype.card (n t))} :
    let valid := fun (A : ∀ t, Ω → Matrix (n t) (n t) ℂ)
        (a : ∀ t, Fin (Fintype.card (n t))) (u : ∀ t, Fin m → Fin (Fintype.card (n t))) ↦
      ∀ t, IsWignerType (A t) P ∧ IsFlat (varianceMatrix (A t) P) C ∧
        HasRelativeMomentBounds (A t) P μ ∧ IsFullInClass (A t) P q β ∧
        HasMatchingOffsets (a t) (k t) (u t) (b t) M ∧
        ∃ τ, QVE.IsBulkPoint (varianceMatrix (A t) P) r 1 1 τ ∧
          |Fintype.card (n t) * (densityOfStates (varianceMatrix (A t) P)).real (Set.Iic τ) -
            ((Fintype.card (n t) : ℝ) - (a t).val)| ≤ 1
    let test := fun (A : ∀ t, Ω → Matrix (n t) (n t) ℂ)
        (a : ∀ t, Fin (Fintype.card (n t))) (u : ∀ t, Fin m → Fin (Fintype.card (n t))) (t : ℕ) ↦
      let d := QVE.densityAt (varianceMatrix (A t) P).toKernel 0 (uniformOn Set.univ)
      ∫ ω, F (fun s ↦ Fintype.card (n t) * d ((A t ω).sortedEigenvalues (a t)) *
        ((A t ω).sortedEigenvalues (a t) - (A t ω).sortedEigenvalues (u t s))) ∂P
    valid H i l → valid J j l' →
    Tendsto (fun t ↦ test H i l t - test J j l' t) atTop (𝓝 0) := by
  intro valid test hH hJ
  obtain ⟨c, hc, N, compare⟩ :=
    exists_forall_abs_integral_gap_sub_le.{0,0,0} C q M μ m hq hr
  let ref := fun t ↦ ∫ ω, F (fun s ↦ Fintype.card (n t) * Real.pi⁻¹ *
    ((G t ω).sortedEigenvalues (k t) - (G t ω).sortedEigenvalues (b t s))) ∂P
  have limit : Tendsto (fun t ↦ (K + B) * (Fintype.card (n t) : ℝ) ^ (-c)) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop hc).comp
      (tendsto_natCast_atTop_atTop.comp grow)).const_mul ((K : ℝ) + B))
  have against (A a u) (h : valid A a u) :
      Tendsto (fun t ↦ test A a u t - ref t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ limit
    filter_upwards [grow.eventually (eventually_ge_atTop N)] with t ht
    obtain ⟨w, flat, mom, full, off, τ, bulk, label⟩ := h t
    rw [Real.norm_eq_abs]
    exact compare w flat mom full (gauss t) bulk ht label (center t) off lip bounded
  simpa only [sub_sub_sub_cancel_right, sub_self] using
    (against H i l hH).sub (against J j l' hJ)

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

import ProbLib.RandomMatrix.DeterministicEquivalent

/-! The Marchenko–Pastur law, without local laws. -/

open Filter Matrix MeasureTheory ProbabilityTheory RandomMatrix
open scoped ComplexOrder Matrix.Norms.L2Operator NNReal Topology

example {Ω : ℕ → Type} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} {m n : ℕ → Type}
    [∀ i, Fintype (m i)] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
    {Z : ∀ i, Ω i → Matrix (m i) (n i) ℂ} {K : ℝ}
    (hZm : ∀ i j k, Measurable fun ω ↦ Z i ω j k)
    (hZ : ∀ i, iIndepFun (fun (p : m i × n i) ω ↦ Z i ω p.1 p.2) (P i))
    (h0 : ∀ i j k, ∫ ω, Z i ω j k ∂P i = 0) (h1 : ∀ i j k, ∫ ω, ‖Z i ω j k‖ ^ 2 ∂P i = 1)
    (h4 : ∀ i j k, eLpNorm (fun ω ↦ Z i ω j k) 4 (P i) ≤ ENNReal.ofReal K)
    (hm : Tendsto (fun i ↦ Fintype.card (m i)) atTop atTop) {φ : ℝ≥0} (hφ0 : φ ≠ 0)
    (hφ : Tendsto (fun i ↦ (Fintype.card (n i) / Fintype.card (m i) : ℝ≥0)) atTop (𝓝 φ)) :
    WeaklyAsymptoticInProb P atTop
      (fun i ω ↦ (posSemidef_sampleCovariance (Z i ω)).isHermitian.empiricalSpectralMeasure)
      fun _ _ ↦ ENNReal.ofReal (1 - (φ : ℝ)⁻¹) • Measure.dirac 0 +
        volume.withDensity fun x ↦ ENNReal.ofReal
          (√(((1 + √φ) ^ 2 - x) * (x - (1 - √φ) ^ 2)) / (2 * Real.pi * φ * x)) :=
  weaklyAsymptoticInProb_marchenkoPastur hZm hZ h0 h1 h4 hm hφ0 hφ

/-- Bilinear forms of the resolvent of a sample covariance matrix. -/
example {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ι}
    {m n : ι → Type*} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {X : ∀ i, Ω → Matrix (m i) (n i) ℂ} {S : ∀ i, Matrix (n i) (n i) ℂ} {K M φ : ℝ}
    (hS : ∀ i, (S i).PosSemidef) (hX : ∀ i, IsSampleMatrix (X i) (S i) K P)
    (hM : ∀ i, ‖S i‖ ≤ M) (hφ : ∀ᶠ i in l, (Fintype.card (n i) : ℝ) ≤ φ * Fintype.card (m i))
    (hm : Tendsto (fun i ↦ Fintype.card (m i)) l atTop) {z : ℂ} (hz : -z ∈ Complex.slitPlane)
    {u v : ∀ i, EuclideanSpace ℂ (n i)} (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ 1) :
    VanishInProb (fun _ : ι ↦ P) l (fun i ω ↦ star (u i).ofLp ⬝ᵥ
      ((sampleCovariance (X i ω)).greenFunction z -
        sampleCovarianceResolventEquivalent (hS i).isHermitian (Fintype.card (m i)) z).mulVec (v i).ofLp) := by
  have eqv := asymptoticallyEquivalentInProb_greenFunction_sampleCovariance (P := fun _ ↦ P) (z := fun _ ↦ z)
    hS hX hM hφ hm (isCompact_singleton (x := z)) (by simpa using hz) (fun _ ↦ rfl)
  exact eqv.bilinear hu hv

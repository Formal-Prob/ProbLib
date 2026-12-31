/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

import ProbLib.Probability.Gaussian

/-! Gaussian vectors, without random matrices. -/

open ProbabilityTheory MeasureTheory
open scoped NNReal

/-- The tail of a Lipschitz function of a Gaussian vector. -/
example {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → E} (hX : HasGaussianLaw X P) (h0 : ∀ L : StrongDual ℝ E, ∫ ω, L (X ω) ∂P = 0)
    {σ K : ℝ≥0} (hσ : ∀ L : StrongDual ℝ E, ∫ ω, L (X ω) ^ 2 ∂P ≤ σ * ‖L‖ ^ 2)
    {f : E → ℝ} (hf : LipschitzWith K f) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ f (X ω) - ∫ x, f (X x) ∂P} ≤
      Real.exp (-t ^ 2 / (2 * ↑(σ * K ^ 2))) :=
  (hX.hasSubgaussianMGF_of_lipschitzWith h0 hσ hf).measure_ge_le ht

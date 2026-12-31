/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

import ProbLib.Probability.Concentration

/-! McDiarmid's inequality, without random matrices. -/

open MeasureTheory ProbabilityTheory

example {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ}
    (hX : iIndepFun X P) (hm : ∀ i, Measurable (X i)) {f : (ι → ℝ) → ℝ} (hf : Measurable f)
    {c : ι → NNReal} (hc : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) {ε : ℝ}
    (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |f (X · ω) - ∫ ω', f (X · ω') ∂P|} ≤
      2 * Real.exp (-2 * ε ^ 2 / ∑ i, (c i : ℝ) ^ 2) :=
  hX.measureReal_abs_sub_integral_ge_le_of_bounded_differences hm hf hc hε

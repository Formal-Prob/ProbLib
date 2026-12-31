/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Architect
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals over the fibers of a function with finite range

## Main statements

* `MeasureTheory.sum_setIntegral_fiber`: an integral is the sum of the integrals over the fibers of
  a measurable function with values in a finite type.
-/

public section

open Set

namespace MeasureTheory

variable {X ι E : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integral of an integrable function is the sum of the integrals over the fibers of a
measurable function with values in a finite type. -/
@[blueprint "lem:integral-fibers"
  (title := /-- Integrals over fibers -/)
  (statement := /-- Let $b\colon X\to\iota$ be measurable with $\iota$ finite and let $f$ be integrable. Then $\sum_i\int_{b^{-1}(i)}f\,d\mu=\int f\,d\mu$. -/)
  (proof := /-- The fibers form a finite measurable partition. -/)
  (latexEnv := "lemma")]
theorem sum_setIntegral_fiber {b : X → ι} (hb : Measurable b) {f : X → E} (hf : Integrable f μ) :
    ∑ i, ∫ x in b ⁻¹' {i}, f x ∂μ = ∫ x, f x ∂μ := by
  have hcover : ⋃ i, b ⁻¹' {i} = univ := by
    rw [← preimage_iUnion, iUnion_of_singleton, preimage_univ]
  rw [← setIntegral_univ (f := f) (μ := μ), ← hcover,
    integral_iUnion_fintype (fun i ↦ hb (measurableSet_singleton i))
      (fun i j hij ↦ Disjoint.preimage b (disjoint_singleton.2 hij)) fun i ↦ hf.integrableOn]

end MeasureTheory

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

import ProbLib.Analysis.Stieltjes

/-! Stieltjes transforms, without random matrices. -/

open MeasureTheory

example {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z : ℂ, 0 < z.im → resolventTransform μ z = resolventTransform ν z) : μ = ν :=
  Measure.ext_of_resolventTransform_eq h

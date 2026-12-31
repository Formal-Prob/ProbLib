/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

import ProbLib.QVE

/-! The quadratic vector equation of a finite kernel, without random matrices. -/

open MeasureTheory ProbabilityTheory

example {X : Type*} [MeasurableSpace X] (κ : Kernel X X) [IsFiniteKernel κ] {a : X → ℝ}
    (ha : Measurable a) {z : ℂ} (hz : 0 < z.im) : ∃! m, QVE.IsSolution κ a z m :=
  QVE.existsUnique_isSolution κ ha hz

/-- If every row is the uniform distribution, the solution is the transform of the semicircle distribution. -/
example {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {z : ℂ} (hz : 0 < z.im) (x : X) :
    QVE.solution (Kernel.const X (uniformOn (Set.univ : Set X))) 0 z x =
      resolventTransform (semicircle 0 1) z := by
  rw [← QVE.resolventTransform_spectralMeasure measurable_zero hz, QVE.spectralMeasure_eq_semicircle]

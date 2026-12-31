/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Kernel.Defs

import Architect

/-!
# The total masses of a finite kernel

## Main statements

* `ProbabilityTheory.Kernel.measureReal_univ_le_bound`: a uniform real bound for the total masses.
-/

public section

namespace ProbabilityTheory.Kernel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The total masses of a finite kernel are bounded by the real number `κ.bound.toReal`. -/
-- leanbrowse: supporting = total mass
@[blueprint "lem:qve-kernel-bound"
  (title := /-- Total masses of a finite kernel -/)
  (statement := /-- For a finite kernel $\kappa$ from $X$ to $Y$ the number $M_\kappa=\sup_x\kappa_x(Y)$ is finite, and $\kappa_x(Y)\le M_\kappa$ for all $x$. -/)
  (proof := /-- This is the definition of a finite kernel. -/)
  (latexEnv := "lemma")]
theorem measureReal_univ_le_bound (κ : Kernel X Y) [IsFiniteKernel κ] (x : X) :
    (κ x).real Set.univ ≤ κ.bound.toReal :=
  ENNReal.toReal_mono κ.bound_ne_top (κ.measure_le_bound x Set.univ)

end ProbabilityTheory.Kernel

end

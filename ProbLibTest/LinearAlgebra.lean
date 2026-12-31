/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

import ProbLib.LinearAlgebra

/-! Eigenvalues, Green functions and Sinkhorn's theorem, without probability. -/

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

example {H : Matrix n n ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : n) :
    ∑ j, ‖greenFunction H z i j‖ ^ 2 = (greenFunction H z i i).im / z.im :=
  hH.sum_norm_sq_greenFunction hz i

example {A : Matrix n n ℝ} (h : ∀ i j, 0 ≤ A i j) :
    A.IsUniquelyScalable ↔ A.IsFullyIndecomposable :=
  isUniquelyScalable_iff_isFullyIndecomposable h

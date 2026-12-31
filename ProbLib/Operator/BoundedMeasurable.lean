/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.BoundedMeasurable
public import ProbLib.Operator.Basic

import Architect

/-!
# Integral and integral transform on bounded measurable functions

The integral and the action of a kernel function with rows bounded in `L²` are linear maps on the
algebra of bounded measurable functions. They keep pointwise information that operators on `L²`
lose.

## Main definitions

* `MeasureTheory.integralLinearMap`: the integral.
* `MeasureTheory.integralTransformLinearMap`: the integral transform.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {π : Measure X}

/-- The integral as a linear functional on bounded measurable functions. -/
@[blueprint "def:integral-functional"
  (title := /-- The integral as a functional -/)
  (statement := /-- For a finite measure $\pi$ let $\varphi(u)=\int u\,d\pi$ on $\mathcal B(X)$, \cref{def:bounded-measurable}. -/)]
def integralLinearMap (π : Measure X) [IsFiniteMeasure π] : BoundedMeasurable X →ₗ[ℂ] ℂ where
  toFun u := ∫ x, u x ∂π
  map_add' u v := integral_add ((u.memLp 1).integrable le_rfl)
    ((v.memLp 1).integrable le_rfl)
  map_smul' c _ := integral_const_mul c _

/-- The value of the integral functional. -/
-- leanbrowse: supporting = values
@[blueprint "lem:integral-functional-apply"
  (title := /-- Values of the integral functional -/)
  (statement := /-- The functional of \cref{def:integral-functional} is $u\mapsto\int u\,d\pi$. -/)
  (proof := /-- This is the definition. -/)
  (latexEnv := "lemma")]
theorem integralLinearMap_apply [IsFiniteMeasure π] (u : BoundedMeasurable X) :
    integralLinearMap π u = ∫ x, u x ∂π := rfl

/-- The integral transform of a kernel function with rows bounded in `L²`, as a linear map on
bounded measurable functions. -/
@[blueprint "def:integral-transform-linear-map"
  (title := /-- The integral transform as a linear map -/)
  (statement := /-- Let $\pi$ be a finite measure and $k$ a kernel function with rows bounded in $L^2(\pi)$, \cref{def:l2-rows}. The integral transform $u\mapsto\int k(\cdot,y)u(y)\,\pi(dy)$, \cref{def:integral-transform}, is a linear map from $\mathcal B(X)$, \cref{def:bounded-measurable}, to itself by \cref{def:bounded-measurable-mk}. -/)]
def integralTransformLinearMap [IsFiniteMeasure π] {k : X → X → ℝ} {N : ℝ≥0}
    (hk : HasL2Rows π k N) : BoundedMeasurable X →ₗ[ℂ] BoundedMeasurable X where
  toFun u := .ofFunction (integralTransform π k u)
    (hk.stronglyMeasurable_integralTransform u.measurable.aestronglyMeasurable).measurable
    ⟨_, hk.norm_integralTransform_le (u.memLp 2)⟩
  map_add' u v := by
    ext x
    exact (integral_congr_ae (.of_forall fun y ↦ smul_add _ _ _)).trans
      (integral_add (hk.integrable_smul (u.memLp 2) x)
        (hk.integrable_smul (v.memLp 2) x))
  map_smul' c u := by
    ext x
    exact (integral_congr_ae (.of_forall fun y ↦ smul_comm _ _ _)).trans (integral_smul c _)

/-- The value of the integral transform. -/
@[blueprint "lem:integral-transform-linear-map-apply"
  (title := /-- Values of the integral transform -/)
  (statement := /-- The linear map of \cref{def:integral-transform-linear-map} has the values of \cref{def:integral-transform}. -/)
  (proof := /-- This is the definition. -/)
  (latexEnv := "lemma")]
theorem integralTransformLinearMap_apply [IsFiniteMeasure π] {k : X → X → ℝ} {N : ℝ≥0}
    (hk : HasL2Rows π k N) (u : BoundedMeasurable X) (x : X) :
    integralTransformLinearMap hk u x = integralTransform π k u x := rfl

end MeasureTheory

end

end

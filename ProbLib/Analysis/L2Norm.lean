/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpOrder

import Architect

/-!
# The norm of `L²`

Formulas for the norm and the inner product of `L²(μ)`.

## Main statements

* `MeasureTheory.eLpNorm_two_sq`, `MeasureTheory.Lp.norm_sq_eq_integral`: the square of the norm is
  the integral of the square.
* `MeasureTheory.Lp.norm_sq_eq_re_add_im`: the real and the imaginary part are orthogonal over `ℝ`.
* `MeasureTheory.Lp.inner_nonneg`: non-negative functions have a non-negative inner product.

## Tags

square integrable function, norm, inner product
-/

public section

open scoped ENNReal InnerProductSpace

namespace MeasureTheory

variable {X F 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup F] [RCLike 𝕜]

/-- The square of the `L²` seminorm is the lower integral of the square. -/
-- leanbrowse: supporting = square of the norm
@[blueprint "lem:operator-elpnorm-two-sq"
  (title := /-- Square of the L² seminorm -/)
  (statement := /-- If $f$ is almost everywhere strongly measurable, then $\|f\|_2^2=\int\|f\|^2\,d\mu$ in $[0,\infty]$. -/)
  (proof := /-- Mathlib's formula for the $p$-th power of the $L^p$ seminorm with $p=2$. -/)
  (latexEnv := "lemma")]
theorem eLpNorm_two_sq {f : X → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf
  simpa using h

/-- The square of the `L²` norm as a Bochner integral, for values in any normed group. -/
-- leanbrowse: supporting = square of the norm
@[blueprint "lem:l2-norm-sq-integral"
  (title := /-- Square of the L² norm -/)
  (statement := /-- If $v\in L^2(\mu;F)$, then $\|v\|_2^2=\int\|v\|^2\,d\mu$. -/)
  (proof := /-- This is \cref{lem:operator-elpnorm-two-sq}. -/)
  (latexEnv := "lemma")]
theorem Lp.norm_sq_eq_integral (v : Lp F 2 μ) : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def, ← ENNReal.toReal_pow, eLpNorm_two_sq (Lp.aestronglyMeasurable v),
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      ((Lp.memLp v).integrable_norm_pow (by simp)).aestronglyMeasurable]
  simp [← ofReal_norm, ENNReal.ofReal_pow]

/-- The square of the `L²` norm splits into real and imaginary part. -/
-- leanbrowse: supporting = real and imaginary parts
@[blueprint "lem:l2-norm-re-im"
  (title := /-- Real and imaginary part of the norm -/)
  (statement := /-- For $u\in L^2(\mu;\mathbb K)$, $\|u\|_2^2=\|\operatorname{Re}u\|_2^2+\|\operatorname{Im}u\|_2^2$. -/)
  (proof := /-- Integrate $|u|^2=(\operatorname{Re}u)^2+(\operatorname{Im}u)^2$ with \cref{lem:l2-norm-sq-integral}. -/)
  (latexEnv := "lemma")]
theorem Lp.norm_sq_eq_re_add_im (u : Lp 𝕜 2 μ) :
    ‖u‖ ^ 2 = ‖(RCLike.reCLM (K := 𝕜)).compLp u‖ ^ 2 + ‖(RCLike.imCLM (K := 𝕜)).compLp u‖ ^ 2 := by
  rw [Lp.norm_sq_eq_integral, Lp.norm_sq_eq_integral, Lp.norm_sq_eq_integral,
    ← integral_add ((Lp.memLp _).integrable_norm_pow (by simp))
      ((Lp.memLp _).integrable_norm_pow (by simp))]
  refine integral_congr_ae ?_
  filter_upwards [(RCLike.reCLM (K := 𝕜)).coeFn_compLp u,
    (RCLike.imCLM (K := 𝕜)).coeFn_compLp u] with x h₁ h₂
  rw [h₁, h₂, ← RCLike.normSq_eq_def', RCLike.normSq_apply]
  simp [pow_two]

/-- The inner product of two non-negative functions is non-negative. -/
-- leanbrowse: supporting = positivity
@[blueprint "lem:l2-inner-nonneg"
  (title := /-- Inner product of non-negative functions -/)
  (statement := /-- If $u,v\in L^2(\mu)$ are non-negative, then $\langle u,v\rangle\ge0$. -/)
  (proof := /-- The integrand is non-negative almost everywhere. -/)
  (latexEnv := "lemma")]
theorem Lp.inner_nonneg {u v : Lp ℝ 2 μ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ ⟪u, v⟫_ℝ := by
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [(Lp.coeFn_nonneg u).2 hu, (Lp.coeFn_nonneg v).2 hv] with x h₁ h₂
  exact mul_nonneg h₂ h₁

end MeasureTheory

end

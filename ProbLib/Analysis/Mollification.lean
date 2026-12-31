/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Architect
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Smooth approximation of Lipschitz functions

A bounded Lipschitz function on a finite-dimensional space is within `K h` of a smooth function
whose derivatives up to order `n` are bounded by a multiple of `h ^ (-n)`. The constant depends on
the space and on `n` only. This reduces a comparison of expectations of Lipschitz functions to
smooth functions.

## Main statements

* `LipschitzWith.exists_contDiff_near`: the approximation, with bounds for the derivatives.

## Tags

mollification, convolution, Lipschitz function
-/

public section

open MeasureTheory ContinuousLinearMap
open scoped NNReal ContDiff Convolution

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivatives of the convolution of a smooth function of compact support with a bounded
continuous function are bounded uniformly in the latter. -/
@[blueprint "lem:convolution-derivative-bound"
  (title := /-- Derivatives of a convolution -/)
  (statement := /-- Let $E$ be a finite-dimensional real space, $f$ a smooth function on $E$ of compact support with values in a normed space, $L$ a bounded bilinear map and $n\in\mathbb N$. There is $C\ge0$ such that $\|D^n(f*_LF)(x)\|\le CB$ for every continuous $F\colon E\to\mathbb R$ with $|F|\le B$ and all $x$. -/)
  (proof := /-- Induction on $n$, since $D(f*_LF)=(Df)*_{L^\prime}F$. For $n=0$ take $C=\|L\|\int\|f\|$. -/)
  (latexEnv := "lemma")]
private theorem exists_norm_iteratedFDeriv_convolution_le [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] (n : ℕ) :
    ∀ {W W' : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
      [NormedSpace ℝ W'] (L : W →L[ℝ] ℝ →L[ℝ] W') {f : E → W}, ContDiff ℝ ∞ f →
      HasCompactSupport f → ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : E → ℝ} {B : ℝ}, Continuous F →
        (∀ x, |F x| ≤ B) → ∀ x, ‖iteratedFDeriv ℝ n (f ⋆[L, μ] F) x‖ ≤ C * B := by
  induction n with
  | zero =>
    intro W W' _ _ _ _ L f hf hc
    refine ⟨‖L‖ * ∫ t, ‖f t‖ ∂μ, by positivity, fun {F B} hF hB x ↦ ?_⟩
    have hi := (hf.continuous.integrable_of_hasCompactSupport (μ := μ) hc).norm
    rw [norm_iteratedFDeriv_zero, convolution_def, ← integral_const_mul, ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((hi.const_mul _).mul_const _) (ae_of_all _ fun t ↦ ?_)
    exact (L.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (hB _) (by positivity))
  | succ n ih =>
    intro W W' _ _ _ _ L f hf hc
    obtain ⟨C, hC, h⟩ := ih (L.precompL E) (hf.fderiv_right (m := ∞) (by simp)) (hc.fderiv (𝕜 := ℝ))
    refine ⟨C, hC, fun {F B} hF hB x ↦ ?_⟩
    have hd : fderiv ℝ (f ⋆[L, μ] F) = fderiv ℝ f ⋆[L.precompL E, μ] F := funext fun y ↦
      (hc.hasFDerivAt_convolution_left L (hf.of_le (by simp)) hF.locallyIntegrable y).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hd]
    exact h hF hB x

/-- The bound for scalar functions: `ℝ` is lifted to the universe of `E`. -/
@[blueprint "lem:convolution-derivative-bound-real"
  (title := /-- Derivatives of a convolution of scalar functions -/)
  (statement := /-- Let $E$ be a finite-dimensional real space, $f\colon E\to\mathbb R$ smooth of compact support and $n\in\mathbb N$. There is $C\ge0$ such that $\|D^n(f*F)(x)\|\le CB$ for every continuous $F\colon E\to\mathbb R$ with $|F|\le B$ and all $x$. -/)
  (proof := /-- This is \cref{lem:convolution-derivative-bound} for the multiplication of real numbers. -/)
  (latexEnv := "lemma")]
private theorem exists_norm_iteratedFDeriv_convolution_real_le [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] (n : ℕ) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : E → ℝ} {B : ℝ}, Continuous F → (∀ x, |F x| ≤ B) →
      ∀ x, ‖iteratedFDeriv ℝ n (f ⋆[lsmul ℝ ℝ, μ] F) x‖ ≤ C * B := by
  let e : ℝ ≃ₗᵢ[ℝ] ULift.{u} ℝ := (LinearIsometryEquiv.ulift ℝ ℝ).symm
  let e' : ℝ →L[ℝ] ULift.{u} ℝ := e.toContinuousLinearEquiv
  let L : ULift.{u} ℝ →L[ℝ] ℝ →L[ℝ] ULift.{u} ℝ := (compL ℝ ℝ ℝ (ULift.{u} ℝ) e') ∘L
    (lsmul ℝ ℝ) ∘L (e.symm.toContinuousLinearEquiv : ULift.{u} ℝ →L[ℝ] ℝ)
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_convolution_le μ n L
    (f := e ∘ f) (e'.contDiff.comp hf) (hc.comp_left e.map_zero)
  refine ⟨C, hC, fun {F B} hF hB x ↦ ?_⟩
  have key : (e ∘ f) ⋆[L, μ] F = e ∘ (f ⋆[lsmul ℝ ℝ, μ] F) := by
    ext1 y
    exact e.toContinuousLinearEquiv.integral_comp_comm _
  have := h hF hB x
  rwa [key, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left] at this

/-- **Smooth approximation of a bounded Lipschitz function.** The constant depends only on the space
and on the number `n` of derivatives. For `K = 0` the function is constant and the first bound is an
equality. -/
@[blueprint "lem:lipschitz-approximation-derivatives"
  (title := /-- Smooth approximation of a bounded Lipschitz function -/)
  (statement := /-- Let $E$ be a finite-dimensional real normed space and $n\in\mathbb N$. There is $C>0$ such that for every $K$-Lipschitz $F\colon E\to\mathbb R$ with $|F|\le B$ and every $0<h\le1$ there is a smooth $G$ with $|G-F|\le Kh$ and $\|D^iG\|\le CBh^{-n}$ for all $i\le n$. -/)
  (proof := /-- For $h=1$ take the convolution with a smooth probability density supported in the unit ball and use \cref{lem:convolution-derivative-bound-real}. In general apply this to $x\mapsto F(hx)$ and rescale. -/)
  (latexEnv := "lemma")]
theorem LipschitzWith.exists_contDiff_near (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E → ℝ} {K : ℝ≥0} {B h : ℝ}, LipschitzWith K F → (∀ x, |F x| ≤ B) →
      0 < h → h ≤ 1 → ∃ G : E → ℝ, ContDiff ℝ ∞ G ∧ (∀ x, |G x - F x| ≤ K * h) ∧
        ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i G x‖ ≤ C * B / h ^ n := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let φ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  choose c hc₀ hc using fun i ↦ exists_norm_iteratedFDeriv_convolution_real_le μ i
    (φ.contDiff_normed (μ := μ)) φ.hasCompactSupport_normed
  refine ⟨1 + ∑ i ∈ Finset.range (n + 1), c i,
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ ↦ hc₀ i),
    fun {F K B h} hF hB hh hh1 ↦ ?_⟩
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let F₁ : E → ℝ := fun x ↦ F (h • x)
  let G₁ : E → ℝ := φ.normed μ ⋆[lsmul ℝ ℝ, μ] F₁
  have hF₁ : Continuous F₁ := hF.continuous.comp (continuous_const_smul h)
  have hG₁ : ContDiff ℝ ∞ G₁ := φ.hasCompactSupport_normed.contDiff_convolution_left _
    φ.contDiff_normed hF₁.locallyIntegrable
  have hd (x : E) : |G₁ x - F₁ x| ≤ K * h := by
    refine φ.dist_normed_convolution_le hF₁.aestronglyMeasurable fun y hy ↦
      (hF.dist_le_mul _ _).trans ?_
    rw [dist_smul₀, Real.norm_of_nonneg hh.le]
    have := (Metric.mem_ball.1 hy).le
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh.le this) K.val_nonneg
  refine ⟨fun x ↦ G₁ (h⁻¹ • x), hG₁.comp (contDiff_const_smul _), fun x ↦ ?_, fun i hi x ↦ ?_⟩
  · simpa [F₁, smul_smul, hh.ne'] using hd (h⁻¹ • x)
  · rw [iteratedFDeriv_comp_const_smul _ (hG₁.of_le (by exact_mod_cast le_top)), norm_smul,
      norm_pow, norm_inv, Real.norm_of_nonneg hh.le, div_eq_inv_mul, ← inv_pow]
    have h1 : c i ≤ 1 + ∑ i ∈ Finset.range (n + 1), c i :=
      (Finset.single_le_sum (fun i _ ↦ hc₀ i) (Finset.mem_range_succ_iff.2 hi)).trans (by simp)
    exact mul_le_mul (pow_le_pow_right₀ (one_le_inv_iff₀.2 ⟨hh, hh1⟩) hi)
      ((hc i hF₁ (fun x ↦ hB _) _).trans (mul_le_mul_of_nonneg_right h1 hB₀)) (norm_nonneg _)
      (by positivity)

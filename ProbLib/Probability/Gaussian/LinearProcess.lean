/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Architect
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Linear Gaussian families

Let `g` and `h` be independent standard Gaussian vectors. This file records the joint law, the mean,
the covariance and the increments of the family `⟪a i, g⟫ + ⟪b i, h⟫`. Families of this form are
compared in the proofs of the bounds for Gaussian matrices.

## Main results

* `ProbabilityTheory.hasGaussianLaw_inner_add_inner`: the family is jointly Gaussian.
* `ProbabilityTheory.covariance_inner_add_inner`: the covariance is `⟪a, a'⟫ + ⟪b, b'⟫`.

## Tags

Gaussian vector, covariance
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The family `⟪a i, g⟫ + ⟪b i, h⟫` over a finite index set is jointly Gaussian if `g` and `h` are
independent standard Gaussian vectors. For `b = 0` this covers families `⟪a i, g⟫`. -/
@[blueprint "lem:linear-process"
  (title := /-- Linear Gaussian families -/)
  (statement := /-- Let $g,h$ be independent standard Gaussian vectors in Euclidean spaces $E,F$, and $a_i\in E$, $b_i\in F$ for $i$ in a finite set. The family $\langle a_i,g\rangle+\langle b_i,h\rangle$ is jointly Gaussian. -/)
  (proof := /-- It is the image of $(g,h)$ under a linear map. -/)
  (latexEnv := "lemma")]
theorem hasGaussianLaw_inner_add_inner [Finite ι] (a : ι → E) (b : ι → F) :
    HasGaussianLaw (fun (p : E × F) i ↦ ⟪a i, p.1⟫ + ⟪b i, p.2⟫)
      ((stdGaussian E).prod (stdGaussian F)) := by
  have := Fintype.ofFinite ι
  let L : E × F →L[ℝ] (ι → ℝ) := .pi fun i ↦
    (innerSL ℝ (a i)).comp (.fst ℝ E F) + (innerSL ℝ (b i)).comp (.snd ℝ E F)
  simpa [L] using
    (IsGaussian.hasGaussianLaw_id (μ := (stdGaussian E).prod (stdGaussian F))).map_fun L

private theorem memLp_inner (a : E) : MemLp (fun x ↦ ⟪a, x⟫) 2 (stdGaussian E) :=
  IsGaussian.memLp_dual _ (innerSL ℝ a) 2 (by simp)

private theorem integral_inner (a : E) : ∫ x, ⟪a, x⟫ ∂stdGaussian E = 0 :=
  integral_strongDual_stdGaussian (innerSL ℝ a)

private theorem covariance_inner (a a' : E) :
    cov[fun x ↦ ⟪a, x⟫, fun x ↦ ⟪a', x⟫; stdGaussian E] = ⟪a, a'⟫ := by
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian]
  rfl

/-- The mean of `⟪a, g⟫ + ⟪b, h⟫` is zero. -/
@[blueprint "lem:linear-process-mean"
  (title := /-- The mean of a linear Gaussian family -/)
  (statement := /-- For $g,h$ as in \cref{lem:linear-process}, $\mathbb E(\langle a,g\rangle+\langle b,h\rangle)=0$. -/)
  (proof := /-- Standard Gaussian vectors have mean zero. -/)
  (latexEnv := "lemma")]
theorem integral_inner_add_inner (a : E) (b : F) :
    ∫ p : E × F, ⟪a, p.1⟫ + ⟪b, p.2⟫ ∂(stdGaussian E).prod (stdGaussian F) = 0 := by
  rw [integral_add ((memLp_inner a).integrable one_le_two |>.comp_fst _)
    ((memLp_inner b).integrable one_le_two |>.comp_snd _),
    integral_fun_fst (fun x ↦ ⟪a, x⟫), integral_fun_snd (fun x ↦ ⟪b, x⟫), integral_inner,
    integral_inner]
  simp

/-- The covariance of `⟪a, g⟫ + ⟪b, h⟫` and `⟪a', g⟫ + ⟪b', h⟫`. -/
@[blueprint "lem:linear-process-covariance"
  (title := /-- The covariance of a linear Gaussian family -/)
  (statement := /-- For $g,h$ as in \cref{lem:linear-process}, the covariance of $\langle a,g\rangle+\langle b,h\rangle$ and $\langle a',g\rangle+\langle b',h\rangle$ is $\langle a,a'\rangle+\langle b,b'\rangle$. -/)
  (proof := /-- The covariance of a standard Gaussian vector is the identity, and $g$ and $h$ are independent. -/)
  (latexEnv := "lemma")]
theorem covariance_inner_add_inner (a a' : E) (b b' : F) :
    cov[fun p : E × F ↦ ⟪a, p.1⟫ + ⟪b, p.2⟫, fun p ↦ ⟪a', p.1⟫ + ⟪b', p.2⟫;
      (stdGaussian E).prod (stdGaussian F)] = ⟪a, a'⟫ + ⟪b, b'⟫ := by
  have h₁ (a : E) : MemLp (fun p : E × F ↦ ⟪a, p.1⟫) 2 ((stdGaussian E).prod (stdGaussian F)) :=
    (memLp_inner a).comp_fst _
  have h₂ (b : F) : MemLp (fun p : E × F ↦ ⟪b, p.2⟫) 2 ((stdGaussian E).prod (stdGaussian F)) :=
    (memLp_inner b).comp_snd _
  have e₁ : cov[fun p : E × F ↦ ⟪a, p.1⟫, fun p ↦ ⟪a', p.1⟫;
      (stdGaussian E).prod (stdGaussian F)] = ⟪a, a'⟫ := by
    have := covariance_map_fun (μ := (stdGaussian E).prod (stdGaussian F)) (Z := Prod.fst)
      (X := fun x : E ↦ ⟪a, x⟫) (Y := fun x ↦ ⟪a', x⟫) (by fun_prop) (by fun_prop)
      measurable_fst.aemeasurable
    rw [← this, Measure.map_fst_prod, measure_univ, one_smul, covariance_inner]
  have e₂ : cov[fun p : E × F ↦ ⟪b, p.2⟫, fun p ↦ ⟪b', p.2⟫;
      (stdGaussian E).prod (stdGaussian F)] = ⟪b, b'⟫ := by
    have := covariance_map_fun (μ := (stdGaussian E).prod (stdGaussian F)) (Z := Prod.snd)
      (X := fun x : F ↦ ⟪b, x⟫) (Y := fun x ↦ ⟪b', x⟫) (by fun_prop) (by fun_prop)
      measurable_snd.aemeasurable
    rw [← this, Measure.map_snd_prod, measure_univ, one_smul, covariance_inner]
  have hi (a : E) (b : F) : IndepFun (fun p : E × F ↦ ⟪a, p.1⟫) (fun p ↦ ⟪b, p.2⟫)
      ((stdGaussian E).prod (stdGaussian F)) :=
    indepFun_prod (X := fun x ↦ ⟪a, x⟫) (Y := fun y ↦ ⟪b, y⟫) (by fun_prop) (by fun_prop)
  change cov[(fun p : E × F ↦ ⟪a, p.1⟫) + fun p ↦ ⟪b, p.2⟫,
    (fun p : E × F ↦ ⟪a', p.1⟫) + fun p ↦ ⟪b', p.2⟫; (stdGaussian E).prod (stdGaussian F)] = _
  rw [covariance_add_left (h₁ a) (h₂ b) ((h₁ a').add (h₂ b')),
    covariance_add_right (h₁ a) (h₁ a') (h₂ b'), covariance_add_right (h₂ b) (h₁ a') (h₂ b'),
    e₁, e₂, (hi a b').covariance_eq_zero (h₁ a) (h₂ b'), covariance_comm,
    (hi a' b).covariance_eq_zero (h₁ a') (h₂ b)]
  ring

/-- The mean square of an increment of a linear Gaussian family. -/
@[blueprint "lem:linear-process-increment"
  (title := /-- The increments of a linear Gaussian family -/)
  (statement := /-- For $g,h$ as in \cref{lem:linear-process}, the mean square of $\langle a-a',g\rangle+\langle b-b',h\rangle$ is $\|a-a'\|^2+\|b-b'\|^2$. -/)
  (proof := /-- By \cref{lem:linear-process-mean} it is a variance. Use \cref{lem:linear-process-covariance}. -/)
  (latexEnv := "lemma")]
theorem integral_inner_add_inner_sub_sq (a a' : E) (b b' : F) :
    ∫ p : E × F, (⟪a, p.1⟫ + ⟪b, p.2⟫ - (⟪a', p.1⟫ + ⟪b', p.2⟫)) ^ 2
      ∂(stdGaussian E).prod (stdGaussian F) = ‖a - a'‖ ^ 2 + ‖b - b'‖ ^ 2 := by
  have h := covariance_inner_add_inner (a - a') (a - a') (b - b') (b - b')
  have hm : AEMeasurable (fun p : E × F ↦ ⟪a - a', p.1⟫ + ⟪b - b', p.2⟫)
    ((stdGaussian E).prod (stdGaussian F)) := by fun_prop
  rw [covariance_self hm, variance_of_integral_eq_zero hm (integral_inner_add_inner _ _),
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  simp only [inner_sub_left]
  ring

end ProbabilityTheory

end

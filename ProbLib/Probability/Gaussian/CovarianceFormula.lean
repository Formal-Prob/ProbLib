/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Moments.CovarianceBilinDual

import Architect
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import ProbLib.Probability.Gaussian.IntegrationByParts

/-!
# A covariance formula for Gaussian measures

Let `μ` be a centred Gaussian measure and `X`, `Y` independent with law `μ`. For `C¹` functions `f`
and `g` whose values and first derivatives grow at most exponentially,

`cov[f, g; μ] = ∫ θ in 0..π/2, sin θ * 𝔼[Γ (f' X) (g' (cos θ • X + sin θ • Y))]`,

where `Γ = covarianceBilinDual μ` is the covariance form of `μ` on linear functionals. This follows
from integration by parts along the rotation that takes `X` to `Y`.

## Main statements

* `ProbabilityTheory.IsGaussian.covariance_eq_integral_rotation`: the covariance formula.

## Sources

Adapted from TauCeti, commit 5d07c80, file
`Probability/Distributions/Gaussian/IntegrationByParts/Basic.lean` in `TauCeti/`, which treats the
standard Gaussian law on `ℝ` and bounded functions; modified by the ProbLib contributors.

## References

* [C. Houdré, V. Pérez-Abreu, *Covariance identities and inequalities for functionals on Wiener and
  Poisson spaces*]

## Tags

Gaussian measure, covariance, integration by parts
-/

public section

open MeasureTheory Real Set
open scoped NNReal ENNReal

namespace ProbabilityTheory.IsGaussian

section Covariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]
  {f g : E → ℝ} {A A' b b' : ℝ}

-- leanbrowse: supporting = integrability from exponential growth
/-- Continuous functions of at most exponential growth are integrable for a Gaussian measure. -/
@[blueprint "lem:gaussian-measure-exponential-growth"
  (title := /-- Integrability for a Gaussian measure -/)
  (statement := /-- A continuous function $f$ on a separable Banach space with $\|f(x)\|\le Ae^{b\|x\|}$ is integrable for every Gaussian measure. -/)
  (proof := /-- Apply \cref{lem:gaussian-exponential-growth} to the identity map. -/)
  (latexEnv := "lemma")]
theorem integrable_of_norm_le_exp {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup F] (ν : Measure G) [IsGaussian ν] {h : G → F}
    (hc : Continuous h) (A b : ℝ) (hA : ∀ x, ‖h x‖ ≤ A * exp (b * ‖x‖)) : Integrable h ν :=
  (IsGaussian.hasGaussianLaw_id (μ := ν)).integrable_comp_of_norm_le_exp
    hc.aestronglyMeasurable hA

-- leanbrowse: supporting = square integrability from exponential growth
/-- Continuous functions of at most exponential growth are square integrable for a Gaussian
measure. -/
@[blueprint "lem:gaussian-measure-growth-square-integrable"
  (title := /-- Square integrability for a Gaussian measure -/)
  (statement := /-- A continuous function $f$ on a separable Banach space with $|f(x)|\le Ae^{b\|x\|}$ is square integrable for every Gaussian measure. -/)
  (proof := /-- Apply \cref{lem:gaussian-measure-exponential-growth} to $f^2$, which is at most $A^2e^{2b\|x\|}$. -/)
  (latexEnv := "lemma")]
theorem memLp_two_of_norm_le_exp (μ : Measure E) [IsGaussian μ] (hf : Continuous f)
    (hfA : ∀ x, ‖f x‖ ≤ A * exp (b * ‖x‖)) : MemLp f 2 μ := by
  refine (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 ?_
  refine integrable_of_norm_le_exp μ (hf.pow 2) (A ^ 2) (2 * b) fun x ↦ ?_
  calc ‖f x ^ 2‖ ≤ (A * exp (b * ‖x‖)) ^ 2 := by rw [norm_pow]; gcongr; exact hfA x
    _ = _ := by rw [mul_pow, ← exp_natCast_mul]; congr 2; push_cast; ring

-- leanbrowse: supporting = Gaussian interpolation
omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- The increment of `g` along the quarter circle from `p.1` to `p.2`. -/
@[blueprint "lem:rotation-path"
  (title := /-- Interpolation by rotation -/)
  (statement := /-- For $g\in C^1$, $g(y)-g(x)=\int_0^{\pi/2}g'(x\cos\theta+y\sin\theta)(-x\sin\theta+y\cos\theta)\,d\theta$. -/)
  (proof := /-- Fundamental theorem of calculus along the path $x\cos\theta+y\sin\theta$. -/)
  (latexEnv := "lemma")]
theorem integral_fderiv_rotation (hg : ContDiff ℝ 1 g) (p : E × E) :
    ∫ θ in 0..π / 2, fderiv ℝ g (cos θ • p.1 + sin θ • p.2) (-sin θ • p.1 + cos θ • p.2) =
      g p.2 - g p.1 := by
  have hd (θ : ℝ) : HasDerivAt (fun θ ↦ g (cos θ • p.1 + sin θ • p.2))
      (fderiv ℝ g (cos θ • p.1 + sin θ • p.2) (-sin θ • p.1 + cos θ • p.2)) θ :=
    ((hg.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt θ
      (((hasDerivAt_cos θ).smul_const p.1).add ((hasDerivAt_sin θ).smul_const p.2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hd θ)]
  · simp
  · refine Continuous.intervalIntegrable ?_ _ _
    exact ((hg.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply (by fun_prop)

-- leanbrowse: supporting = Gaussian interpolation
omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- Growth of the integrands along the rotation. -/
@[blueprint "lem:rotation-growth"
  (title := /-- Growth along the rotation -/)
  (statement := /-- If $\|u(x)\|\le Ae^{b\|x\|}$ with $b\ge0$ and $|\alpha|,|\beta|\le1$, then $\|u(\alpha x+\beta y)\|\le Ae^{2b\|(x,y)\|}$. -/)
  (proof := /-- $\|\alpha x+\beta y\|\le\|x\|+\|y\|\le2\|(x,y)\|$. -/)
  (latexEnv := "lemma")]
theorem norm_comp_le_of_norm_le_exp {F : Type*} [NormedAddCommGroup F] {u : E → F} (hb : 0 ≤ b)
    (hu : ∀ x, ‖u x‖ ≤ A * exp (b * ‖x‖)) {α β : ℝ} (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (p : E × E) :
    ‖u (α • p.1 + β • p.2)‖ ≤ A * exp (2 * b * ‖p‖) := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hu 0)
  have h : ‖α • p.1 + β • p.2‖ ≤ 2 * ‖p‖ := by
    calc ‖α • p.1 + β • p.2‖ ≤ |α| * ‖p.1‖ + |β| * ‖p.2‖ := by
          simpa [norm_smul] using norm_add_le (α • p.1) (β • p.2)
      _ ≤ 1 * ‖p‖ + 1 * ‖p‖ := by gcongr; exacts [norm_fst_le p, norm_snd_le p]
      _ = 2 * ‖p‖ := by ring
  refine (hu _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hA)
  calc b * ‖α • p.1 + β • p.2‖ ≤ b * (2 * ‖p‖) := by gcongr
    _ = 2 * b * ‖p‖ := by ring

/-- Integrability of the first integrand in the rotated variables. -/
@[blueprint "lem:rotation-integrable-product"
  (title := /-- Integrability after rotation, products -/)
  (statement := /-- Let $|f|\le Ae^{b\|x\|}$, $\|g'\|\le A'e^{b'\|x\|}$ with $b,b'\ge0$, $f$ and $g'$ continuous, and $|\alpha|,|\beta|\le1$. Then $f(\alpha x+\beta y)\,g'(x)y$ is integrable for two independent copies of a Gaussian measure. -/)
  (proof := /-- By \cref{lem:rotation-growth} it grows at most exponentially, and \cref{lem:gaussian-measure-exponential-growth} applies. -/)
  (latexEnv := "lemma")]
private theorem integrable_mul_fderiv (hf : Continuous f) (hg' : Continuous (fderiv ℝ g))
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (hfA : ∀ x, ‖f x‖ ≤ A * exp (b * ‖x‖))
    (hgA' : ∀ x, ‖fderiv ℝ g x‖ ≤ A' * exp (b' * ‖x‖)) {α β : ℝ} (hα : |α| ≤ 1) (hβ : |β| ≤ 1) :
    Integrable (fun p : E × E ↦ f (α • p.1 + β • p.2) * fderiv ℝ g p.1 p.2) (μ.prod μ) := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hfA 0)
  have hA' : 0 ≤ A' := by simpa using (norm_nonneg _).trans (hgA' 0)
  have hg₁ (p : E × E) : ‖fderiv ℝ g p.1‖ ≤ A' * exp (2 * b' * ‖p‖) := by
    simpa using norm_comp_le_of_norm_le_exp hb' hgA' (α := 1) (β := 0) (by simp) (by simp) p
  refine integrable_of_norm_le_exp _ ((hf.comp (by fun_prop)).mul
    ((hg'.comp continuous_fst).clm_apply continuous_snd)) (A * A') (2 * b + 2 * b' + 1) fun p ↦ ?_
  calc _ ≤ (A * exp (2 * b * ‖p‖)) * (A' * exp (2 * b' * ‖p‖) * exp ‖p‖) := by
        rw [norm_mul]
        refine mul_le_mul (norm_comp_le_of_norm_le_exp hb hfA hα hβ p) ?_
          (norm_nonneg _) (by positivity)
        refine ((fderiv ℝ g p.1).le_opNorm _).trans (mul_le_mul (hg₁ p) ?_ (norm_nonneg _)
          (by positivity))
        exact (norm_snd_le p).trans ((le_add_of_nonneg_right zero_le_one).trans
          (add_one_le_exp _))
    _ = A * A' * exp ((2 * b + 2 * b' + 1) * ‖p‖) := by
        rw [show (2 * b + 2 * b' + 1) * ‖p‖ = 2 * b * ‖p‖ + (2 * b' * ‖p‖ + ‖p‖) by ring,
          exp_add, exp_add]
        ring

/-- Integrability of the second integrand in the rotated variables. -/
@[blueprint "lem:rotation-integrable-covariance"
  (title := /-- Integrability after rotation, covariance form -/)
  (statement := /-- Let $\|f'\|\le Ae^{b\|x\|}$, $\|g'\|\le A'e^{b'\|x\|}$ with $b,b'\ge0$, $f'$ and $g'$ continuous, and $|\alpha|,|\beta|\le1$. Then $\operatorname{Cov}_\mu(f'(\alpha x+\beta y),g'(x))$ is integrable for $\mu\otimes\mu$. -/)
  (proof := /-- The covariance form is a bounded bilinear form, so \cref{lem:rotation-growth,lem:gaussian-measure-exponential-growth} apply. -/)
  (latexEnv := "lemma")]
private theorem integrable_covarianceBilinDual (hf' : Continuous (fderiv ℝ f))
    (hg' : Continuous (fderiv ℝ g)) (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (hfA' : ∀ x, ‖fderiv ℝ f x‖ ≤ A * exp (b * ‖x‖))
    (hgA' : ∀ x, ‖fderiv ℝ g x‖ ≤ A' * exp (b' * ‖x‖)) {α β : ℝ} (hα : |α| ≤ 1) (hβ : |β| ≤ 1) :
    Integrable (fun p : E × E ↦ covarianceBilinDual μ (fderiv ℝ f (α • p.1 + β • p.2))
      (fderiv ℝ g p.1)) (μ.prod μ) := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hfA' 0)
  have hg₁ (p : E × E) : ‖fderiv ℝ g p.1‖ ≤ A' * exp (2 * b' * ‖p‖) := by
    simpa using norm_comp_le_of_norm_le_exp hb' hgA' (α := 1) (β := 0) (by simp) (by simp) p
  obtain ⟨C, hC, hΓ⟩ : ∃ C, 0 ≤ C ∧ ∀ L L', ‖covarianceBilinDual μ L L'‖ ≤ C * ‖L‖ * ‖L'‖ :=
    ⟨_, ContinuousLinearMap.opNorm_nonneg _, (covarianceBilinDual μ).le_opNorm₂⟩
  refine integrable_of_norm_le_exp _ (((covarianceBilinDual μ).continuous.comp
    (hf'.comp (by fun_prop))).clm_apply (hg'.comp continuous_fst)) (C * (A * A'))
    (2 * b + 2 * b') fun p ↦ ?_
  calc _ ≤ C * (A * exp (2 * b * ‖p‖)) * (A' * exp (2 * b' * ‖p‖)) := by
        refine (hΓ _ _).trans ?_
        gcongr
        · exact norm_comp_le_of_norm_le_exp hb hfA' hα hβ p
        · exact hg₁ p
    _ = _ := by rw [add_mul, exp_add]; ring

/-- Change of variables along a rotation of two independent copies. -/
@[blueprint "lem:rotation-change-of-variables"
  (title := /-- Change of variables along a rotation -/)
  (statement := /-- Let $\mu$ be a centred Gaussian measure and $G$ continuous. Then $\int G(x\cos\theta+y\sin\theta,-x\sin\theta+y\cos\theta)\,d\mu(x)d\mu(y)=\int G(x,y)\,d\mu(x)d\mu(y)$. -/)
  (proof := /-- Rotations preserve $\mu\otimes\mu$. -/)
  (latexEnv := "lemma")]
private theorem integral_comp_rotation (hμ : μ[id] = 0) (θ : ℝ) {G : E × E → ℝ}
    (hG : Continuous G) :
    ∫ p, G (cos θ • p.1 + sin θ • p.2, -sin θ • p.1 + cos θ • p.2) ∂μ.prod μ =
      ∫ p, G p ∂μ.prod μ := by
  conv_rhs => rw [← IsGaussian.map_rotation_eq_self hμ θ]
  rw [integral_map (by fun_prop) hG.aestronglyMeasurable]
  simp only [ContinuousLinearMap.rotation_apply]

/-- Exponential growth gives integrability in the second variable at each fixed first argument. -/
@[blueprint "lem:rotation-section"
  (title := /-- Integrability along a rotated slice -/)
  (statement := /-- If $f$ is continuous with $|f(x)|\le Ae^{b\|x\|}$, $b\ge0$, then $y\mapsto f(a\cos\theta-y\sin\theta)$ is Gaussian integrable for fixed $a,\theta$. -/)
  (proof := /-- Bound the argument by $\|a\|+\|y\|$ and use \cref{lem:gaussian-measure-exponential-growth}. -/)
  (latexEnv := "lemma")]
private theorem integrable_comp_angle (hf : Continuous f) (hb : 0 ≤ b)
    (hfA : ∀ x, ‖f x‖ ≤ A * exp (b * ‖x‖)) (θ : ℝ) (a : E) :
    Integrable (fun y ↦ f (cos θ • a + -sin θ • y)) μ := by
  have hs : |-sin θ| ≤ 1 := by rw [abs_neg]; exact abs_sin_le_one θ
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hfA 0)
  refine integrable_of_norm_le_exp μ (hf.comp (by fun_prop))
    (A * exp (b * ‖a‖)) b fun y ↦ (hfA _).trans ?_
  rw [mul_assoc, ← exp_add, ← mul_add]
  gcongr
  calc ‖cos θ • a + -sin θ • y‖ ≤ |cos θ| * ‖a‖ + |-sin θ| * ‖y‖ := by
        simpa [norm_smul] using norm_add_le (cos θ • a) (-sin θ • y)
    _ ≤ 1 * ‖a‖ + 1 * ‖y‖ := by gcongr; exact abs_cos_le_one θ
    _ = ‖a‖ + ‖y‖ := by ring

/-- Integration by parts at a fixed angle of the rotation. -/
@[blueprint "lem:rotation-ibp"
  (title := /-- Integration by parts at a fixed angle -/)
  (statement := /-- Let $X,Y$ be independent with centred Gaussian law $\mu$, let $X_\theta=X\cos\theta+Y\sin\theta$ and $\dot X_\theta=-X\sin\theta+Y\cos\theta$, and let $f,g\in C^1$ have, with their derivatives, at most exponential growth. Then $\mathbb E[f(X)\,g'(X_\theta)\dot X_\theta]=-\sin\theta\;\mathbb E[\operatorname{Cov}_\mu(f'(X),g'(X_\theta))]$. -/)
  (proof := /-- The pair $(X_\theta,\dot X_\theta)$ has the law of $(X,Y)$, \cref{lem:rotation-change-of-variables}, and $X=X_\theta\cos\theta-\dot X_\theta\sin\theta$. For fixed $X_\theta$, apply \cref{thm:gaussian-ibp} in the variable $\dot X_\theta$ to the functional $g'(X_\theta)$, whose covariance vector is given by \cref{lem:gaussian-covariance-vector}. The integrals exist by \cref{lem:rotation-integrable-product,lem:rotation-integrable-covariance,lem:rotation-section}. -/)
  (latexEnv := "lemma")]
private theorem integral_mul_fderiv_rotation (hμ : μ[id] = 0) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (hfA : ∀ x, ‖f x‖ ≤ A * exp (b * ‖x‖)) (hfA' : ∀ x, ‖fderiv ℝ f x‖ ≤ A * exp (b * ‖x‖))
    (hgA' : ∀ x, ‖fderiv ℝ g x‖ ≤ A' * exp (b' * ‖x‖)) (θ : ℝ) :
    ∫ p, f p.1 * fderiv ℝ g (cos θ • p.1 + sin θ • p.2) (-sin θ • p.1 + cos θ • p.2) ∂μ.prod μ =
      -sin θ * ∫ p, covarianceBilinDual μ (fderiv ℝ f p.1)
        (fderiv ℝ g (cos θ • p.1 + sin θ • p.2)) ∂μ.prod μ := by
  have h2 := IsGaussian.memLp_two_id (μ := μ)
  have hf' := hf.continuous_fderiv one_ne_zero
  have hg' := hg.continuous_fderiv one_ne_zero
  have hs : |-sin θ| ≤ 1 := by rw [abs_neg]; exact abs_sin_le_one θ
  -- The two integrands in the rotated variables `(a, b) = (X_θ, X'_θ)`.
  set H : E × E → ℝ := fun p ↦ f (cos θ • p.1 + -sin θ • p.2) * fderiv ℝ g p.1 p.2
  set K : E × E → ℝ := fun p ↦
    covarianceBilinDual μ (fderiv ℝ f (cos θ • p.1 + -sin θ • p.2)) (fderiv ℝ g p.1)
  have hHi : Integrable H (μ.prod μ) :=
    integrable_mul_fderiv hf.continuous hg' hb hb' hfA hgA' (abs_cos_le_one θ) hs
  have hKi : Integrable K (μ.prod μ) :=
    integrable_covarianceBilinDual hf' hg' hb hb' hfA' hgA' (abs_cos_le_one θ) hs
  have hback (p : E × E) : cos θ • (cos θ • p.1 + sin θ • p.2) +
      -sin θ • (-sin θ • p.1 + cos θ • p.2) = p.1 := by
    have h : cos θ • (cos θ • p.1 + sin θ • p.2) + -sin θ • (-sin θ • p.1 + cos θ • p.2) =
        (cos θ ^ 2 + sin θ ^ 2) • p.1 := by module
    rw [h, cos_sq_add_sin_sq, one_smul]
  have h₁ := integral_comp_rotation hμ θ (G := H) ((hf.continuous.comp (by fun_prop)).mul
    ((hg'.comp continuous_fst).clm_apply continuous_snd))
  have h₂ := integral_comp_rotation hμ θ (G := K) (((covarianceBilinDual μ).continuous.comp
    (hf'.comp (by fun_prop))).clm_apply (hg'.comp continuous_fst))
  simp only [H, K, hback] at h₁ h₂
  rw [h₁, h₂]
  -- Integration by parts in the second variable.
  rw [integral_prod _ hHi, integral_prod _ hKi, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hHi.prod_right_ae, hKi.prod_right_ae] with a ha₁ ha₂
  have hid := IsGaussian.hasGaussianLaw_id (μ := μ)
  have h0 : ∫ y, fderiv ℝ g a y ∂μ = 0 := by
    simp only [id_eq] at hμ
    rw [IsGaussian.integral_dual (μ := μ) (fderiv ℝ g a), hμ, map_zero]
  set c := ∫ y, (fderiv ℝ g a (id y) - ∫ y', fderiv ℝ g a (id y') ∂μ) • id y ∂μ
  have hc (L : StrongDual ℝ E) : L c = covarianceBilinDual μ L (fderiv ℝ g a) := by
    rw [covarianceBilinDual_eq_covariance h2]
    exact hid.dual_integral_sub_smul (fderiv ℝ g a) L
  have hd (y : E) : HasFDerivAt (fun y ↦ f (cos θ • a + -sin θ • y))
      ((fderiv ℝ f (cos θ • a + -sin θ • y)).comp (-sin θ • ContinuousLinearMap.id ℝ E)) y :=
    (hf.differentiable one_ne_zero _).hasFDerivAt.comp y
      (((hasFDerivAt_id y).const_smul (-sin θ)).const_add _)
  have hdc (y : E) : fderiv ℝ (fun y ↦ f (cos θ • a + -sin θ • y)) y c = -sin θ * K (a, y) := by
    rw [(hd y).fderiv]
    simp [K, ← hc]
  have hfi := integrable_comp_angle (μ := μ) hf.continuous hb hfA θ a
  have key := hid.integral_dual_sub_smul (fderiv ℝ g a) (c := c)
    (fun L ↦ hid.dual_integral_sub_smul (fderiv ℝ g a) L)
    (f := fun y ↦ f (cos θ • a + -sin θ • y)) (fun y ↦ (hd y).differentiableAt) hfi
    (by simpa only [id_eq, hdc] using ha₂.const_mul (-sin θ))
  simp only [h0, sub_zero, id_eq, hdc, smul_eq_mul, integral_const_mul] at key
  simpa only [mul_comm] using key

/-- The integrand along the rotation is integrable jointly in the angle and the two copies. -/
@[blueprint "lem:rotation-joint-integrability"
  (title := /-- Joint integrability along the rotation -/)
  (statement := /-- Let $|f|\le Ae^{b\|x\|}$, $\|g'\|\le A'e^{b'\|x\|}$ with $b,b'\ge0$, $f$ and $g'$ continuous. Then $f(x)\,g'(x\cos\theta+y\sin\theta)(-x\sin\theta+y\cos\theta)$ is integrable for the product of $\mu\otimes\mu$ and a finite measure in $\theta$. -/)
  (proof := /-- By \cref{lem:rotation-growth} it is bounded by a multiple of $e^{(2b+2b'+2)\|(x,y)\|}$, which is integrable by \cref{lem:gaussian-measure-exponential-growth}. -/)
  (latexEnv := "lemma")]
private theorem integrable_uncurry_rotation (hf : Continuous f) (hg' : Continuous (fderiv ℝ g))
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (hfA : ∀ x, ‖f x‖ ≤ A * exp (b * ‖x‖))
    (hgA' : ∀ x, ‖fderiv ℝ g x‖ ≤ A' * exp (b' * ‖x‖)) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (Function.uncurry fun (p : E × E) (θ : ℝ) ↦
      f p.1 * fderiv ℝ g (cos θ • p.1 + sin θ • p.2) (-sin θ • p.1 + cos θ • p.2))
      ((μ.prod μ).prod ν) := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hfA 0)
  have hA' : 0 ≤ A' := by simpa using (norm_nonneg _).trans (hgA' 0)
  have hdom : Integrable (fun p : E × E ↦ A * A' * exp ((2 * b + 2 * b' + 2) * ‖p‖))
      (μ.prod μ) :=
    integrable_of_norm_le_exp _ (by fun_prop) (A * A') _ fun p ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
  refine (hdom.comp_fst ν).mono' (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun q ↦ ?_)
  · exact (hf.comp (by fun_prop)).mul
      ((hg'.comp (by fun_prop)).clm_apply (by fun_prop))
  obtain ⟨p, θ⟩ := q
  have hr : ‖-sin θ • p.1 + cos θ • p.2‖ ≤ 1 * exp (2 * 1 * ‖p‖) := by
    refine norm_comp_le_of_norm_le_exp (u := id) zero_le_one (fun x ↦ ?_)
      (by rw [abs_neg]; exact abs_sin_le_one θ) (abs_cos_le_one θ) p
    simpa using (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp ‖x‖)
  have hf₁ : ‖f p.1‖ ≤ A * exp (2 * b * ‖p‖) := by
    simpa using norm_comp_le_of_norm_le_exp hb hfA (α := 1) (β := 0) (by simp) (by simp) p
  calc _ ≤ (A * exp (2 * b * ‖p‖)) *
        ((A' * exp (2 * b' * ‖p‖)) * (1 * exp (2 * 1 * ‖p‖))) := by
        rw [Function.uncurry_apply_pair, norm_mul]
        refine mul_le_mul hf₁ (((fderiv ℝ g _).le_opNorm _).trans (mul_le_mul
          (norm_comp_le_of_norm_le_exp hb' hgA' (abs_cos_le_one θ) (abs_sin_le_one θ) p) hr
          (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)
    _ = A * A' * exp ((2 * b + 2 * b' + 2) * ‖p‖) := by
        rw [show (2 * b + 2 * b' + 2) * ‖p‖ = 2 * b * ‖p‖ + (2 * b' * ‖p‖ + 2 * 1 * ‖p‖) by ring,
          exp_add, exp_add]
        ring

/-- **Covariance formula.** Let `μ` be a centred Gaussian measure on a separable Banach space and
let `f`, `g` be `C¹` functions which, together with their derivatives, grow at most exponentially.
Then the covariance of `f` and `g` is an average, along the rotation of two independent copies, of
the covariance under `μ` of the linear functionals `f' x` and `g' (cos θ • x + sin θ • y)`. -/
@[blueprint "thm:gaussian-covariance-formula"
  (title := /-- Covariance formula -/)
  (statement := /-- Let $\mu$ be a centred Gaussian measure on a separable Banach space, let $X,Y$ be independent with law $\mu$, and let $f,g\in C^1$ satisfy $|f|,\|f'\|\le Ae^{b\|x\|}$ and $|g|,\|g'\|\le A'e^{b'\|x\|}$. Then $\operatorname{Cov}_\mu(f,g)=\int_0^{\pi/2}\sin\theta\;\mathbb E\big[\operatorname{Cov}_\mu\big(f'(X),g'(X\cos\theta+Y\sin\theta)\big)\big]\,d\theta$. -/)
  (proof := /-- Write $\operatorname{Cov}_\mu(f,g)=-\mathbb E[f(X)(g(Y)-g(X))]$, insert \cref{lem:rotation-path}, exchange the integrals, which is allowed by \cref{lem:rotation-joint-integrability}, and apply \cref{lem:rotation-ibp}. The functions are square integrable by \cref{lem:gaussian-measure-growth-square-integrable}. -/)
  (latexEnv := "theorem")]
theorem covariance_eq_integral_rotation (hμ : μ[id] = 0) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g)
    (hfA : ∀ x, ‖f x‖ ≤ A * exp (b * ‖x‖)) (hfA' : ∀ x, ‖fderiv ℝ f x‖ ≤ A * exp (b * ‖x‖))
    (hgA : ∀ x, ‖g x‖ ≤ A' * exp (b' * ‖x‖)) (hgA' : ∀ x, ‖fderiv ℝ g x‖ ≤ A' * exp (b' * ‖x‖)) :
    cov[f, g; μ] = ∫ θ in 0..π / 2, sin θ * ∫ p, covarianceBilinDual μ (fderiv ℝ f p.1)
      (fderiv ℝ g (cos θ • p.1 + sin θ • p.2)) ∂μ.prod μ := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hfA 0)
  have hA' : 0 ≤ A' := by simpa using (norm_nonneg _).trans (hgA' 0)
  -- Without loss of generality the exponents are nonnegative.
  wlog hb : 0 ≤ b generalizing b
  · refine this (b := |b|) (fun x ↦ (hfA x).trans ?_) (fun x ↦ (hfA' x).trans ?_) (abs_nonneg b) <;>
    · gcongr; exact le_abs_self b
  wlog hb' : 0 ≤ b' generalizing b'
  · refine this (b' := |b'|) (fun x ↦ (hgA x).trans ?_) (fun x ↦ (hgA' x).trans ?_)
      (abs_nonneg b') <;>
    · gcongr; exact le_abs_self b'
  have hf2 : MemLp f 2 μ := memLp_two_of_norm_le_exp μ hf.continuous hfA
  have hg2 : MemLp g 2 μ := memLp_two_of_norm_le_exp μ hg.continuous hgA
  have hfg : Integrable (fun x ↦ f x * g x) μ := hf2.integrable_mul hg2
  have h₁ : ∫ p : E × E, f p.1 * g p.1 ∂μ.prod μ = ∫ x, f x * g x ∂μ := by
    simpa using integral_fun_fst (μ := μ) (ν := μ) fun x ↦ f x * g x
  set ν : Measure ℝ := volume.restrict (Ioc 0 (π / 2))
  set J : E × E → ℝ → ℝ := fun p θ ↦
    f p.1 * fderiv ℝ g (cos θ • p.1 + sin θ • p.2) (-sin θ • p.1 + cos θ • p.2)
  have hJ : Integrable (Function.uncurry J) ((μ.prod μ).prod ν) :=
    integrable_uncurry_rotation hf.continuous (hg.continuous_fderiv one_ne_zero) hb hb' hfA hgA' ν
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  have hfgp : Integrable (fun p : E × E ↦ f p.1 * g p.2) (μ.prod μ) :=
    (hf2.integrable one_le_two).mul_prod (hg2.integrable one_le_two)
  rw [covariance_eq_sub hf2 hg2]
  calc ∫ x, (f * g) x ∂μ - (∫ x, f x ∂μ) * ∫ x, g x ∂μ
      = -∫ p : E × E, f p.1 * (g p.2 - g p.1) ∂μ.prod μ := by
        simp only [mul_sub, Pi.mul_apply]
        rw [integral_sub hfgp (hfg.comp_fst μ), h₁, integral_prod_mul f g]
        ring
    _ = -∫ p, ∫ θ, J p θ ∂ν ∂μ.prod μ := by
        congr 1
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        simp only [J, ν]
        rw [integral_const_mul, ← intervalIntegral.integral_of_le hπ, integral_fderiv_rotation hg]
    _ = -∫ θ, ∫ p, J p θ ∂μ.prod μ ∂ν := by rw [integral_integral_swap hJ]
    _ = _ := by
        rw [intervalIntegral.integral_of_le hπ, ← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
        simp only [J]
        rw [integral_mul_fderiv_rotation hμ hf hg hb hb' hfA hfA' hgA' θ]
        ring

end Covariance

end ProbabilityTheory.IsGaussian

end

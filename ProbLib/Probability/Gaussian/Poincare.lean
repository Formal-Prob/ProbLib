/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Moments.SubGaussian

import Architect
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.MGFAnalytic
import ProbLib.Probability.Gaussian.CovarianceFormula

/-!
# The Gaussian Poincaré inequality and concentration of Lipschitz functions

Let `μ` be a centred Gaussian measure. The covariance formula
`ProbabilityTheory.IsGaussian.covariance_eq_integral_rotation` for `cov[f, g; μ]` with the choice
`g = f` gives the Poincaré inequality `Var[f; μ] ≤ 𝔼 Var[f' X; μ]`. The choice `g = exp (t f)` gives
a differential inequality for the moment generating function of `f`, hence sub-Gaussian
concentration. Both have the sharp constant.

If the covariance of `μ` is bounded by `σ`, in the sense that `Var[L; μ] ≤ σ * ‖L‖ ^ 2` for every
linear functional `L`, then every `K`-Lipschitz function has variance at most `σ * K ^ 2` and is
sub-Gaussian with this variance proxy. Lipschitz functions need not be differentiable. The norm is
arbitrary; for the standard Gaussian measure of a Euclidean space `σ = 1`.

## Main statements

* `ProbabilityTheory.IsGaussian.variance_le_integral_variance_fderiv`: the Poincaré inequality.
* `ProbabilityTheory.IsGaussian.variance_le_of_lipschitzWith`: the variance of a Lipschitz function.
* `ProbabilityTheory.IsGaussian.hasSubgaussianMGF_of_lipschitzWith`: concentration of a Lipschitz
  function.
* `ProbabilityTheory.HasGaussianLaw.variance_le_of_lipschitzWith`,
  `ProbabilityTheory.HasGaussianLaw.hasSubgaussianMGF_of_lipschitzWith`: the same for random
  vectors.

## Sources

Adapted from TauCeti, commit 5d07c80, files `Probability/Distributions/Gaussian/Poincare.lean` and
`Probability/Distributions/Gaussian/Concentration.lean` in `TauCeti/`; modified by the ProbLib
contributors. The proof of concentration there is that of Maurey and Pisier, with variance proxy
`π ^ 2 / 4 * K ^ 2`; the proof here uses the covariance formula and gives `K ^ 2`.

## References

* [C. Houdré, V. Pérez-Abreu, *Covariance identities and inequalities for functionals on Wiener and
  Poisson spaces*]
* [M. Ledoux, *The concentration of measure phenomenon*, §2.3 and §5.1]

## Tags

Gaussian measure, Poincaré inequality, concentration of measure, sub-Gaussian
-/

public section

open MeasureTheory Real Set
open scoped NNReal ENNReal

namespace ProbabilityTheory.IsGaussian

section Covariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]
  {f g : E → ℝ} {A A' b b' : ℝ}

/-- The arithmetic-geometric inequality for the covariance form. -/
@[blueprint "lem:covariance-form-am-gm"
  (title := /-- Covariance form -/)
  (statement := /-- For a Gaussian measure $\mu$ and $L,L'\in E^*$, $|\operatorname{Cov}_\mu(L,L')|\le\frac12(\operatorname{Var}_\mu L+\operatorname{Var}_\mu L')$. -/)
  (proof := /-- The variances of $L-L'$ and $L+L'$ are nonnegative. -/)
  (latexEnv := "lemma")]
private theorem abs_covarianceBilinDual_le (μ : Measure E) [IsGaussian μ] (L L' : StrongDual ℝ E) :
    |covarianceBilinDual μ L L'| ≤ (Var[L; μ] + Var[L'; μ]) / 2 := by
  have h2 := IsGaussian.memLp_two_id (μ := μ)
  have h (T : StrongDual ℝ E) : 0 ≤ covarianceBilinDual μ T T := by
    rw [covarianceBilinDual_self_eq_variance h2]; exact variance_nonneg _ _
  have hs : covarianceBilinDual μ L' L = covarianceBilinDual μ L L' := by
    rw [covarianceBilinDual_eq_covariance h2, covarianceBilinDual_eq_covariance h2,
      covariance_comm]
  have h₁ := h (L - L')
  have h₂ := h (L + L')
  simp only [map_sub, map_add, sub_apply, add_apply, hs]
    at h₁ h₂
  rw [← covarianceBilinDual_self_eq_variance h2, ← covarianceBilinDual_self_eq_variance h2, abs_le]
  constructor <;> linarith

/-- A point of the rotation of two independent copies of a centred Gaussian vector has the same
law. -/
@[blueprint "lem:rotation-preserves"
  (title := /-- Invariance under rotation -/)
  (statement := /-- If $X,Y$ are independent with centred Gaussian law $\mu$, then $X\cos\theta+Y\sin\theta$ has law $\mu$. -/)
  (proof := /-- It is the first component of a rotation of $(X,Y)$, and rotations preserve $\mu\otimes\mu$. -/)
  (latexEnv := "lemma")]
private theorem measurePreserving_rotation_fst (hμ : μ[id] = 0) (θ : ℝ) :
    MeasurePreserving (fun p : E × E ↦ cos θ • p.1 + sin θ • p.2) (μ.prod μ) μ := by
  have h : MeasurePreserving (ContinuousLinearMap.rotation (E := E) θ) (μ.prod μ) (μ.prod μ) :=
    ⟨by fun_prop, IsGaussian.map_rotation_eq_self hμ θ⟩
  simpa [Function.comp_def, ContinuousLinearMap.rotation_apply] using
    measurePreserving_fst.comp h

/-- A bound for covariances from a bound for the derivatives. -/
@[blueprint "lem:gaussian-covariance-bound"
  (title := /-- Covariance bound -/)
  (statement := /-- In the situation of \cref{thm:gaussian-covariance-formula}, let $W,W'$ be $\mu$-integrable with $|\operatorname{Cov}_\mu(f'(x),g'(y))|\le W(x)+W'(y)$ for all $x,y$. Then $|\operatorname{Cov}_\mu(f,g)|\le\int W\,d\mu+\int W'\,d\mu$. -/)
  (proof := /-- Insert the bound in \cref{thm:gaussian-covariance-formula}, use \cref{lem:rotation-preserves} and $\int_0^{\pi/2}\sin\theta\,d\theta=1$. -/)
  (latexEnv := "lemma")]
private theorem abs_covariance_le (hμ : μ[id] = 0) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfA : ∀ x, ‖f x‖ ≤ A * exp (b * ‖x‖)) (hfA' : ∀ x, ‖fderiv ℝ f x‖ ≤ A * exp (b * ‖x‖))
    (hgA : ∀ x, ‖g x‖ ≤ A' * exp (b' * ‖x‖)) (hgA' : ∀ x, ‖fderiv ℝ g x‖ ≤ A' * exp (b' * ‖x‖))
    {W W' : E → ℝ} (hW : Integrable W μ) (hW' : Integrable W' μ)
    (h : ∀ x y, |covarianceBilinDual μ (fderiv ℝ f x) (fderiv ℝ g y)| ≤ W x + W' y) :
    |cov[f, g; μ]| ≤ ∫ x, W x ∂μ + ∫ x, W' x ∂μ := by
  rw [covariance_eq_integral_rotation hμ hf hg hfA hfA' hgA hgA', ← Real.norm_eq_abs]
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  have key (θ : ℝ) : ‖∫ p, covarianceBilinDual μ (fderiv ℝ f p.1)
      (fderiv ℝ g (cos θ • p.1 + sin θ • p.2)) ∂μ.prod μ‖ ≤ ∫ x, W x ∂μ + ∫ x, W' x ∂μ := by
    have hmp := measurePreserving_rotation_fst hμ θ
    have h₁ : Integrable (fun p : E × E ↦ W p.1) (μ.prod μ) := hW.comp_fst μ
    have h₂ : Integrable (fun p : E × E ↦ W' (cos θ • p.1 + sin θ • p.2)) (μ.prod μ) :=
      hmp.integrable_comp_of_integrable hW'
    refine (norm_integral_le_of_norm_le (h₁.add h₂) (ae_of_all _ fun p ↦ h _ _)).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add h₁ h₂]
    congr 1
    · simpa using integral_fun_fst (μ := μ) (ν := μ) W
    · rw [← hmp.map_eq] at hW' ⊢
      rw [integral_map hmp.aemeasurable hW'.1, hmp.map_eq]
  calc _ ≤ ∫ θ in 0..π / 2, sin θ * (∫ x, W x ∂μ + ∫ x, W' x ∂μ) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hπ (ae_of_all _ fun θ hθ ↦ ?_)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, pi_pos])
        rw [norm_mul, Real.norm_of_nonneg hs]
        exact mul_le_mul_of_nonneg_left (key θ) hs
    _ = _ := by rw [intervalIntegral.integral_mul_const, integral_sin]; simp

/-- **Gaussian Poincaré inequality.** Let `μ` be a centred Gaussian measure on a separable Banach
space and `f` a `C¹` function which, together with its derivative, grows at most exponentially. Then
the variance of `f` is at most the average over `x` of the variance of the linear functional `f' x`.
For the standard Gaussian measure of a Euclidean space the right side is `𝔼 ‖f' X‖ ^ 2`. -/
@[blueprint "thm:gaussian-poincare"
  (title := /-- Gaussian Poincaré inequality -/)
  (statement := /-- Let $\mu$ be a centred Gaussian measure on a separable Banach space, $X\sim\mu$, and $f\in C^1$ with $|f(x)|,\|f'(x)\|\le Ae^{b\|x\|}$. Then $\operatorname{Var}_\mu(f)\le\mathbb E\big[\operatorname{Var}_\mu(f'(X))\big]$, where $f'(x)$ is regarded as a linear functional on the space. -/)
  (proof := /-- Apply \cref{lem:gaussian-covariance-bound} with $g=f$ and $W=W'=\frac12\operatorname{Var}_\mu(f'(\cdot))$, which is allowed by \cref{lem:covariance-form-am-gm} and integrable by \cref{lem:gaussian-measure-exponential-growth}. -/)
  (latexEnv := "theorem")]
theorem variance_le_integral_variance_fderiv (hμ : μ[id] = 0) (hf : ContDiff ℝ 1 f)
    (hfA : ∀ x, ‖f x‖ ≤ A * exp (b * ‖x‖)) (hfA' : ∀ x, ‖fderiv ℝ f x‖ ≤ A * exp (b * ‖x‖)) :
    Var[f; μ] ≤ ∫ x, Var[fderiv ℝ f x; μ] ∂μ := by
  have h2 := IsGaussian.memLp_two_id (μ := μ)
  have hf' := hf.continuous_fderiv one_ne_zero
  obtain ⟨C, hC, hΓ⟩ : ∃ C, 0 ≤ C ∧ ∀ L L', ‖covarianceBilinDual μ L L'‖ ≤ C * ‖L‖ * ‖L'‖ :=
    ⟨_, ContinuousLinearMap.opNorm_nonneg _, (covarianceBilinDual μ).le_opNorm₂⟩
  have hV : Integrable (fun x ↦ Var[fderiv ℝ f x; μ]) μ := by
    simp only [← covarianceBilinDual_self_eq_variance h2]
    refine integrable_of_norm_le_exp μ (((covarianceBilinDual μ).continuous.comp hf').clm_apply hf')
      (C * A ^ 2) (2 * b) fun x ↦ ?_
    calc ‖covarianceBilinDual μ (fderiv ℝ f x) (fderiv ℝ f x)‖
        ≤ C * (A * exp (b * ‖x‖)) * (A * exp (b * ‖x‖)) := by
          have hA : 0 ≤ A * exp (b * ‖x‖) := (norm_nonneg _).trans (hfA' x)
          refine (hΓ _ _).trans ?_
          gcongr <;> exact hfA' x
      _ = _ := by rw [show 2 * b * ‖x‖ = b * ‖x‖ + b * ‖x‖ by ring, exp_add]; ring
  have h := abs_covariance_le hμ hf hf hfA hfA' hfA hfA' (hV.div_const 2) (hV.div_const 2)
    fun x y ↦ (abs_covarianceBilinDual_le μ _ _).trans_eq (add_div _ _ _)
  rw [covariance_self hf.continuous.aemeasurable, integral_div, add_halves] at h
  exact (le_abs_self _).trans h

/-- Growth of a Lipschitz function. -/
@[blueprint "lem:lipschitz-growth"
  (title := /-- Growth of a Lipschitz function -/)
  (statement := /-- A $K$-Lipschitz function satisfies $|f(x)|\le|f(0)|+K\|x\|$. -/)
  (proof := /-- Compare $x$ with $0$. -/)
  (latexEnv := "lemma")]
private theorem _root_.LipschitzWith.abs_le_add {E : Type*} [NormedAddCommGroup E] {f : E → ℝ}
    {K : ℝ≥0} (hK : LipschitzWith K f) (x : E) : |f x| ≤ |f 0| + K * ‖x‖ := by
  have h := hK.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right] at h
  linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]

/-- Exponential growth of a Lipschitz function and of its derivative. -/
@[blueprint "lem:lipschitz-exponential-growth"
  (title := /-- Exponential growth of a Lipschitz function -/)
  (statement := /-- A $K$-Lipschitz function on a real normed space satisfies $|f(x)|,\|f'(x)\|\le(|f(0)|+K)e^{\|x\|}$. -/)
  (proof := /-- Use \cref{lem:lipschitz-growth}, $\|f'\|\le K$ and $1,\|x\|\le e^{\|x\|}$. -/)
  (latexEnv := "lemma")]
private theorem _root_.LipschitzWith.norm_le_mul_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {K : ℝ≥0} (hK : LipschitzWith K f) (x : E) :
    ‖f x‖ ≤ (|f 0| + K) * exp (1 * ‖x‖) ∧ ‖fderiv ℝ f x‖ ≤ (|f 0| + K) * exp (1 * ‖x‖) := by
  have h₁ : 1 ≤ exp ‖x‖ := one_le_exp (norm_nonneg x)
  have h₂ : ‖x‖ ≤ exp ‖x‖ := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  rw [one_mul]
  constructor
  · refine (hK.abs_le_add x).trans ?_
    rw [add_mul]
    gcongr
    exact le_mul_of_one_le_right (abs_nonneg _) h₁
  · exact ((norm_fderiv_le_of_lipschitz ℝ hK).trans (le_add_of_nonneg_left (abs_nonneg _))).trans
      (le_mul_of_one_le_right (by positivity) h₁)

/-- Exponential moments of a Lipschitz function are finite. -/
@[blueprint "lem:lipschitz-exponential-moments"
  (title := /-- Exponential moments of a Lipschitz function -/)
  (statement := /-- If $f$ is Lipschitz and $\mu$ is a Gaussian measure, then $e^{tf}$ is $\mu$-integrable for every $t\in\mathbb R$. -/)
  (proof := /-- Combine \cref{lem:lipschitz-growth,lem:gaussian-measure-exponential-growth}. -/)
  (latexEnv := "lemma")]
private theorem integrable_exp_mul_of_lipschitzWith (μ : Measure E) [IsGaussian μ] {K : ℝ≥0}
    (hK : LipschitzWith K f) (t : ℝ) : Integrable (fun x ↦ exp (t * f x)) μ := by
  refine integrable_of_norm_le_exp μ (by have := hK.continuous; fun_prop) (exp (|t| * |f 0|))
    (|t| * K) fun x ↦ ?_
  rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_add]
  refine exp_le_exp.2 ?_
  calc t * f x ≤ |t| * |f x| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |t| * (|f 0| + K * ‖x‖) := by gcongr; exact hK.abs_le_add x
    _ = _ := by ring

/-- The differential inequality for the moment generating function. -/
@[blueprint "lem:gaussian-herbst"
  (title := /-- Differential inequality for exponential moments -/)
  (statement := /-- Let $\mu$ be a centred Gaussian measure and $f\in C^1$ Lipschitz with $\int f\,d\mu=0$ and $\operatorname{Var}_\mu(f'(x))\le v$ for all $x$. Then $\int fe^{tf}d\mu\le tv\int e^{tf}d\mu$ for $t\ge0$. -/)
  (proof := /-- The left side is $\operatorname{Cov}_\mu(f,e^{tf})$. The derivative of $e^{tf}$ is $te^{tf}f'$, so \cref{lem:covariance-form-am-gm} allows $W=0$ and $W'=tve^{tf}$ in \cref{lem:gaussian-covariance-bound}. The growth conditions hold by \cref{lem:lipschitz-growth,lem:lipschitz-exponential-growth}, and the integrals exist by \cref{lem:lipschitz-exponential-moments,lem:gaussian-measure-growth-square-integrable}. -/)
  (latexEnv := "lemma")]
private theorem integral_mul_exp_le (hμ : μ[id] = 0) (hf : ContDiff ℝ 1 f) {K : ℝ≥0}
    (hK : LipschitzWith K f) {v : ℝ} (hv : ∀ x, Var[fderiv ℝ f x; μ] ≤ v) (h0 : ∫ x, f x ∂μ = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, f x * exp (t * f x) ∂μ ≤ t * v * ∫ x, exp (t * f x) ∂μ := by
  have hfK (x : E) : ‖fderiv ℝ f x‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ hK
  set g : E → ℝ := fun x ↦ exp (t * f x)
  have hg : ContDiff ℝ 1 g := (contDiff_const.mul hf).exp
  have hgd (x : E) : fderiv ℝ g x = (t * g x) • fderiv ℝ f x := by
    have h := ((hf.differentiable one_ne_zero x).hasFDerivAt.const_mul t).exp
    rw [h.fderiv, smul_smul, mul_comm]
  have hg₀ (x : E) : g x ≤ exp (t * |f 0|) * exp (t * K * ‖x‖) := by
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    calc t * f x ≤ t * (|f 0| + K * ‖x‖) := by
          gcongr; exact (le_abs_self _).trans (hK.abs_le_add x)
      _ = _ := by ring
  have hg₁ (x : E) : ‖g x‖ ≤ (1 + t * K) * exp (t * |f 0|) * exp (t * K * ‖x‖) := by
    rw [Real.norm_of_nonneg (exp_pos _).le, mul_assoc]
    exact (hg₀ x).trans (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_right (by positivity)))
  have hg₂ (x : E) : ‖fderiv ℝ g x‖ ≤ (1 + t * K) * exp (t * |f 0|) * exp (t * K * ‖x‖) := by
    have hgp : 0 ≤ g x := (exp_pos _).le
    rw [hgd, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc (1 + t * K)]
    calc t * g x * ‖fderiv ℝ f x‖ ≤ t * (exp (t * |f 0|) * exp (t * K * ‖x‖)) * K := by
          gcongr; exacts [hg₀ x, hfK x]
      _ = t * K * (exp (t * |f 0|) * exp (t * K * ‖x‖)) := by ring
      _ ≤ _ := by gcongr; linarith
  have hgi : Integrable g μ := integrable_exp_mul_of_lipschitzWith μ hK t
  have h := abs_covariance_le hμ hf hg (fun x ↦ (hK.norm_le_mul_exp x).1)
    (fun x ↦ (hK.norm_le_mul_exp x).2) hg₁ hg₂ (integrable_zero E ℝ μ)
    (hgi.const_mul (t * v)) fun x y ↦ by
      have hgp : 0 ≤ t * g y := mul_nonneg ht (exp_pos _).le
      rw [hgd, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hgp, Pi.zero_apply, zero_add]
      calc t * g y * |covarianceBilinDual μ (fderiv ℝ f x) (fderiv ℝ f y)| ≤ t * g y * v := by
            gcongr
            linarith [abs_covarianceBilinDual_le μ (fderiv ℝ f x) (fderiv ℝ f y), hv x, hv y]
        _ = t * v * g y := by ring
  have hf2 : MemLp f 2 μ :=
    memLp_two_of_norm_le_exp μ hf.continuous fun x ↦ (hK.norm_le_mul_exp x).1
  have hg2 : MemLp g 2 μ := memLp_two_of_norm_le_exp μ hg.continuous hg₁
  rw [covariance_eq_sub hf2 hg2, h0, zero_mul, sub_zero] at h
  simpa [integral_const_mul] using (le_abs_self _).trans h

/-- Sub-Gaussian concentration for a differentiable Lipschitz function. -/
@[blueprint "lem:gaussian-concentration-smooth"
  (title := /-- Concentration, differentiable case -/)
  (statement := /-- Let $\mu$ be a centred Gaussian measure on a separable Banach space and $f\in C^1$ Lipschitz with $\operatorname{Var}_\mu(f'(x))\le v$ for all $x$. Then $\int e^{t(f-\int f)}d\mu\le e^{vt^2/2}$ for all $t\in\mathbb R$. -/)
  (proof := /-- Let $M(t)$ be the left side, for centred $f$. By \cref{lem:gaussian-herbst}, $M'\le tvM$ for $t\ge0$, so $M(t)e^{-vt^2/2}$ is nonincreasing there; $M$ is finite and differentiable by \cref{lem:lipschitz-exponential-moments}. For $t<0$ replace $f$ by $-f$. -/)
  (latexEnv := "lemma")]
private theorem hasSubgaussianMGF_of_contDiff (hμ : μ[id] = 0) (hf : ContDiff ℝ 1 f) {K : ℝ≥0}
    (hK : LipschitzWith K f) {v : ℝ≥0} (hv : ∀ x, Var[fderiv ℝ f x; μ] ≤ v) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂μ) v μ := by
  -- The bound for centred functions and `t ≥ 0`.
  have key {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hK : LipschitzWith K f)
      (hv : ∀ x, Var[fderiv ℝ f x; μ] ≤ v) (h0 : ∫ x, f x ∂μ = 0) {t : ℝ} (ht : 0 ≤ t) :
      mgf f μ t ≤ exp (v * t ^ 2 / 2) := by
    have hset : integrableExpSet f μ = univ :=
      eq_univ_of_forall fun t ↦ integrable_exp_mul_of_lipschitzWith μ hK t
    have hM (t : ℝ) : HasDerivAt (mgf f μ) (∫ x, f x * exp (t * f x) ∂μ) t :=
      hasDerivAt_mgf (by simp [hset])
    have hE (t : ℝ) : HasDerivAt (fun t ↦ exp (-(v * t ^ 2 / 2)))
        (exp (-(v * t ^ 2 / 2)) * -(v * t)) t := by
      convert ((((hasDerivAt_id' t).fun_pow 2).const_mul (v : ℝ)).div_const 2).fun_neg.exp using 1
      push_cast; ring
    have hanti : AntitoneOn (fun t ↦ mgf f μ t * exp (-(v * t ^ 2 / 2))) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun t _ ↦ ((hM t).mul (hE t)).continuousAt.continuousWithinAt)
        (fun t _ ↦ ((hM t).mul (hE t)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have h := integral_mul_exp_le hμ hf hK hv h0 (le_of_lt ht)
      rw [((hM t).fun_mul (hE t)).deriv]
      have : mgf f μ t = ∫ x, exp (t * f x) ∂μ := rfl
      rw [this]
      have he := exp_pos (-(v * t ^ 2 / 2) : ℝ)
      nlinarith
    have h := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    simp only [mgf_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, neg_zero, exp_zero, mul_one] at h
    rwa [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at h
  have hfi : Integrable f μ :=
    (memLp_two_of_norm_le_exp μ hf.continuous fun x ↦ (hK.norm_le_mul_exp x).1).integrable
      one_le_two
  set m := ∫ y, f y ∂μ
  have hfm : ContDiff ℝ 1 fun x ↦ f x - m := hf.sub contDiff_const
  have hKm : LipschitzWith K fun x ↦ f x - m := by simpa using hK.sub (LipschitzWith.const m)
  have hm0 : ∫ x, (f x - m) ∂μ = 0 := by
    rw [integral_sub hfi (integrable_const m)]; simp [m]
  refine ⟨integrable_exp_mul_of_lipschitzWith μ hKm, fun t ↦ ?_⟩
  rcases le_total 0 t with ht | ht
  · exact key hfm hKm (fun x ↦ by rw [fderiv_sub_const]; exact hv x) hm0 ht
  · have h := key (f := fun x ↦ -(f x - m)) hfm.neg hKm.neg
      (fun x ↦ by
        rw [fderiv_fun_neg, fderiv_sub_const]
        exact (variance_neg (X := fderiv ℝ f x)).trans_le (hv x))
      (by rw [integral_neg, hm0, neg_zero]) (neg_nonneg.2 ht)
    have h' : mgf (fun x ↦ -(f x - m)) μ (-t) = mgf (fun x ↦ f x - m) μ t := by
      simp only [mgf, neg_mul_neg]
    rwa [h', neg_sq] at h

end Covariance

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Smooth approximation of a Lipschitz function without increasing the Lipschitz constant. -/
@[blueprint "lem:lipschitz-smooth-approximation"
  (title := /-- Smooth approximation of Lipschitz functions -/)
  (statement := /-- Let $f$ be $K$-Lipschitz on a finite-dimensional normed space and $\varepsilon>0$. There is a $K$-Lipschitz $g\in C^1$ with $|g-f|\le\varepsilon$ everywhere. -/)
  (proof := /-- Convolve with a smooth probability density supported in a small ball. -/)
  (latexEnv := "lemma")]
private theorem exists_contDiff_lipschitzWith {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {ε : ℝ} (hε : 0 < ε) : ∃ g : E → ℝ, ContDiff ℝ 1 g ∧ LipschitzWith K g ∧
      ∀ x, |g x - f x| ≤ ε := by
  set ν : Measure E := Measure.addHaar
  have hδ : 0 < ε / (K + 1) := by positivity
  let φ : ContDiffBump (0 : E) := ⟨ε / (K + 1) / 2, ε / (K + 1), by positivity, by linarith⟩
  set g : E → ℝ := MeasureTheory.convolution (φ.normed ν) f (ContinuousLinearMap.lsmul ℝ ℝ) ν
  have hloc : LocallyIntegrable f ν := hf.continuous.locallyIntegrable
  have hint (x : E) : Integrable (fun t ↦ φ.normed ν t * f (x - t)) ν := by
    refine Continuous.integrable_of_hasCompactSupport ?_ φ.hasCompactSupport_normed.mul_right
    exact φ.continuous_normed.mul (hf.continuous.comp (by fun_prop))
  have hg (x : E) : g x = ∫ t, φ.normed ν t * f (x - t) ∂ν := rfl
  refine ⟨g, ?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hloc
  · rw [hg, hg, Real.dist_eq, ← integral_sub (hint x) (hint y), ← Real.norm_eq_abs]
    calc ‖∫ t, (φ.normed ν t * f (x - t) - φ.normed ν t * f (y - t)) ∂ν‖
        ≤ ∫ t, φ.normed ν t * (K * dist x y) ∂ν := by
          refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
            (ae_of_all _ fun t ↦ ?_)
          rw [← mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed t)]
          refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
          simpa [Real.dist_eq] using hf.dist_le_mul (x - t) (y - t)
      _ = K * dist x y := by rw [integral_mul_const, φ.integral_normed, one_mul]
  · rw [← Real.dist_eq]
    refine φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable fun y hy ↦ ?_
    refine (hf.dist_le_mul y x).trans ?_
    calc K * dist y x ≤ K * (ε / (K + 1)) := by gcongr; exact (Metric.mem_ball.1 hy).le
      _ = ε * (K / (K + 1)) := by ring
      _ ≤ ε * 1 := by gcongr; exact (div_le_one (by positivity)).2 (by linarith)
      _ = ε := mul_one ε

variable {μ : Measure E} [IsGaussian μ] {σ K : ℝ≥0} {f : E → ℝ}

/-- Passage to the limit in averages of a sequence that converges uniformly to a Lipschitz
function. -/
@[blueprint "lem:gaussian-uniform-limit"
  (title := /-- Passage to the limit -/)
  (statement := /-- Let $f$ be Lipschitz, $|f_n-f|\le1/(n+1)$, $f_n$ continuous, $\mu$ Gaussian, and $\psi$ continuous with $|\psi(y)|\le Ce^{c|y|}$, $c\ge0$. Then $\int\psi(f_n)\,d\mu\to\int\psi(f)\,d\mu$. -/)
  (proof := /-- Dominated convergence with the bound $Ce^{c(|f|+1)}$, which is integrable by \cref{lem:lipschitz-exponential-moments}. -/)
  (latexEnv := "lemma")]
private theorem tendsto_integral_comp (hf : LipschitzWith K f) {F : ℕ → E → ℝ}
    (hF : ∀ n, Continuous (F n)) (hFf : ∀ n x, |F n x - f x| ≤ 1 / ((n : ℝ) + 1)) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) {C c : ℝ} (hc : 0 ≤ c) (hC : ∀ y, |ψ y| ≤ C * exp (c * |y|)) :
    Filter.Tendsto (fun n ↦ ∫ x, ψ (F n x) ∂μ) Filter.atTop (nhds (∫ x, ψ (f x) ∂μ)) := by
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have hi : Integrable (fun x ↦ C * exp c * (exp (c * f x) + exp (-c * f x))) μ :=
    ((integrable_exp_mul_of_lipschitzWith μ hf c).add
      (integrable_exp_mul_of_lipschitzWith μ hf (-c))).const_mul _
  refine tendsto_integral_of_dominated_convergence _
    (fun n ↦ (hψ.comp (hF n)).aestronglyMeasurable) hi (fun n ↦ ae_of_all _ fun x ↦ ?_)
    (ae_of_all _ fun x ↦ (hψ.tendsto _).comp ?_)
  · have h₁ : |F n x| ≤ |f x| + 1 := by
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
      linarith [abs_sub_abs_le_abs_sub (F n x) (f x), hFf n x]
    have h₂ : exp (c * |f x|) ≤ exp (c * f x) + exp (-c * f x) := by
      rcases abs_cases (f x) with h | h <;> rw [h.1]
      · linarith [exp_pos (-c * f x)]
      · rw [mul_neg, ← neg_mul]; linarith [exp_pos (c * f x)]
    calc ‖ψ (F n x)‖ ≤ C * exp (c * |F n x|) := hC _
      _ ≤ C * exp (c * (|f x| + 1)) := by gcongr
      _ = C * exp c * exp (c * |f x|) := by rw [mul_add, exp_add, mul_one]; ring
      _ ≤ _ := by gcongr
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ hFf n x)
      tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Variance of a Lipschitz function of a Gaussian vector.** Let `μ` be a centred Gaussian measure
on a finite-dimensional normed space such that every linear functional `L` has variance at most
`σ * ‖L‖ ^ 2`. Then a `K`-Lipschitz function has variance at most `σ * K ^ 2`. The function need not
be differentiable. -/
@[blueprint "thm:gaussian-lipschitz-variance"
  (title := /-- Variance of Lipschitz functions -/)
  (statement := /-- Let $\mu$ be a centred Gaussian measure on a finite-dimensional normed space $E$ with $\operatorname{Var}_\mu(L)\le\sigma\|L\|^2$ for all $L\in E^*$, and let $f\colon E\to\mathbb R$ be $K$-Lipschitz. Then $\operatorname{Var}_\mu(f)\le\sigma K^2$. -/)
  (proof := /-- For $f\in C^1$ use \cref{thm:gaussian-poincare} and $\|f'\|\le K$, with the growth bound of \cref{lem:lipschitz-exponential-growth}. In general approximate $f$ by \cref{lem:lipschitz-smooth-approximation} and pass to the limit with \cref{lem:gaussian-uniform-limit}. -/)
  (latexEnv := "theorem")]
theorem variance_le_of_lipschitzWith (hμ : μ[id] = 0)
    (hσ : ∀ L : StrongDual ℝ E, Var[L; μ] ≤ σ * ‖L‖ ^ 2) (hf : LipschitzWith K f) :
    Var[f; μ] ≤ σ * K ^ 2 := by
  have hvar {h : E → ℝ} (hh : LipschitzWith K h) :
      Var[h; μ] = ∫ x, (h x) ^ 2 ∂μ - (∫ x, h x ∂μ) ^ 2 :=
    variance_eq_sub (memLp_two_of_norm_le_exp μ hh.continuous fun x ↦ (hh.norm_le_mul_exp x).1)
  choose F hF hFK hFf using fun n : ℕ ↦ exists_contDiff_lipschitzWith hf
    (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hb (n : ℕ) : Var[F n; μ] ≤ σ * K ^ 2 := by
    have hd (x : E) : ‖fderiv ℝ (F n) x‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ (hFK n)
    refine (variance_le_integral_variance_fderiv hμ (hF n) (fun x ↦ ((hFK n).norm_le_mul_exp x).1)
      fun x ↦ ((hFK n).norm_le_mul_exp x).2).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun x ↦ variance_nonneg _ _)
      (integrable_const (σ * K ^ 2 : ℝ)) (ae_of_all _ fun x ↦ (hσ _).trans ?_)).trans_eq (by simp)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hd x) 2) σ.val_nonneg
  have hlim : Filter.Tendsto (fun n ↦ Var[F n; μ]) Filter.atTop (nhds Var[f; μ]) := by
    simp only [fun n ↦ hvar (hFK n), hvar hf]
    refine (tendsto_integral_comp hf (fun n ↦ (hF n).continuous) hFf (ψ := fun y ↦ y ^ 2)
      (by fun_prop) (C := 1) (c := 2) (by norm_num) fun y ↦ ?_).sub
      ((tendsto_integral_comp hf (fun n ↦ (hF n).continuous) hFf (ψ := id) continuous_id (C := 1)
        (c := 1) (by norm_num) fun y ↦ ?_).pow 2)
    · rw [abs_of_nonneg (sq_nonneg y), one_mul, ← sq_abs, mul_comm, exp_mul, rpow_two]
      gcongr
      exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
    · simpa using (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp |y|)
  exact le_of_tendsto' hlim hb

/-- **Gaussian concentration.** Let `μ` be a centred Gaussian measure on a finite-dimensional normed
space such that every linear functional `L` has variance at most `σ * ‖L‖ ^ 2`. Then a `K`-Lipschitz
function minus its mean is sub-Gaussian with variance proxy `σ * K ^ 2`. The function need not be
differentiable. -/
@[blueprint "thm:gaussian-concentration"
  (title := /-- Gaussian concentration -/)
  (statement := /-- Let $\mu$ be a centred Gaussian measure on a finite-dimensional normed space $E$ with $\operatorname{Var}_\mu(L)\le\sigma\|L\|^2$ for all $L\in E^*$, and let $f\colon E\to\mathbb R$ be $K$-Lipschitz. Then $\int e^{t(f-\int f\,d\mu)}\,d\mu\le e^{\sigma K^2t^2/2}$ for all $t\in\mathbb R$. -/)
  (proof := /-- For $f\in C^1$ this is \cref{lem:gaussian-concentration-smooth} with $v=\sigma K^2$. In general approximate $f$ by \cref{lem:lipschitz-smooth-approximation} and pass to the limit with \cref{lem:gaussian-uniform-limit}. -/)
  (latexEnv := "theorem")]
theorem hasSubgaussianMGF_of_lipschitzWith (hμ : μ[id] = 0)
    (hσ : ∀ L : StrongDual ℝ E, Var[L; μ] ≤ σ * ‖L‖ ^ 2) (hf : LipschitzWith K f) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂μ) (σ * K ^ 2) μ := by
  have hfm : LipschitzWith K fun x ↦ f x - ∫ y, f y ∂μ := by
    simpa using hf.sub (LipschitzWith.const (∫ y, f y ∂μ))
  refine ⟨integrable_exp_mul_of_lipschitzWith μ hfm, fun t ↦ ?_⟩
  choose F hF hFK hFf using fun n : ℕ ↦ exists_contDiff_lipschitzWith hf
    (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hsplit (h : E → ℝ) (m : ℝ) :
      mgf (fun x ↦ h x - m) μ t = (∫ x, exp (t * h x) ∂μ) * exp (-(t * m)) := by
    rw [mgf, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [← exp_add]
    congr 1; ring
  have hb (n : ℕ) : (∫ x, exp (t * F n x) ∂μ) * exp (-(t * ∫ y, F n y ∂μ)) ≤
      exp ((σ * K ^ 2 : ℝ≥0) * t ^ 2 / 2) := by
    rw [← hsplit]
    refine (hasSubgaussianMGF_of_contDiff hμ (hF n) (hFK n) fun x ↦ (hσ _).trans ?_).mgf_le t
    push_cast
    gcongr
    exact norm_fderiv_le_of_lipschitz ℝ (hFK n)
  rw [hsplit]
  refine le_of_tendsto' (x := Filter.atTop) (Filter.Tendsto.mul ?_ ?_) hb
  · refine tendsto_integral_comp hf (fun n ↦ (hF n).continuous) hFf (ψ := fun y ↦ exp (t * y))
      (by fun_prop) (C := 1) (c := |t|) (abs_nonneg t) fun y ↦ ?_
    rw [abs_of_pos (exp_pos _), one_mul, ← abs_mul]
    exact exp_le_exp.2 (le_abs_self _)
  · refine (continuous_exp.tendsto _).comp (Filter.Tendsto.neg (Filter.Tendsto.const_mul t ?_))
    refine tendsto_integral_comp hf (fun n ↦ (hF n).continuous) hFf (ψ := id) continuous_id (C := 1)
      (c := 1) (by norm_num) fun y ↦ ?_
    simpa using (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp |y|)

end Lipschitz

end ProbabilityTheory.IsGaussian

namespace ProbabilityTheory.HasGaussianLaw

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The law of a Gaussian vector `X` is centred, and its linear functionals have variance at most
`σ * ‖L‖ ^ 2`, if this holds for `L X`. -/
private theorem integral_map_and_variance_map {X : Ω → E} (hX : HasGaussianLaw X P)
    (h0 : ∀ L : StrongDual ℝ E, ∫ ω, L (X ω) ∂P = 0) {σ : ℝ≥0}
    (hσ : ∀ L : StrongDual ℝ E, ∫ ω, L (X ω) ^ 2 ∂P ≤ σ * ‖L‖ ^ 2) :
    (P.map X)[id] = 0 ∧ ∀ L : StrongDual ℝ E, Var[L; P.map X] ≤ σ * ‖L‖ ^ 2 := by
  have := hX.isGaussian_map
  have := FiniteDimensional.completeSpace ℝ E
  have hm := hX.aemeasurable
  refine ⟨SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun L ↦ ?_, fun L ↦ ?_⟩
  · rw [← L.integral_comp_comm IsGaussian.integrable_id]
    simp only [id_eq]
    rw [integral_map hm L.continuous.aestronglyMeasurable]
    exact h0 L
  · rw [variance_map L.continuous.aemeasurable hm,
      variance_of_integral_eq_zero (L.continuous.aemeasurable.comp_aemeasurable hm) (h0 L)]
    exact hσ L

/-- **Variance of a Lipschitz function of a centred Gaussian vector.** If every linear functional
`L` of the Gaussian vector `X` is centred with second moment at most `σ * ‖L‖ ^ 2`, then `f X` has
variance at most `σ * K ^ 2` for a `K`-Lipschitz function `f`. -/
@[blueprint "cor:gaussian-vector-lipschitz-variance"
  (title := /-- Variance of a Lipschitz function of a Gaussian vector -/)
  (statement := /-- Let $X$ be a Gaussian vector in a finite-dimensional normed space $E$ with $\mathbb EL(X)=0$ and $\mathbb EL(X)^2\le\sigma\|L\|^2$ for all $L\in E^*$, and let $f\colon E\to\mathbb R$ be $K$-Lipschitz. Then $\operatorname{Var}f(X)\le\sigma K^2$. -/)
  (proof := /-- Apply \cref{thm:gaussian-lipschitz-variance} to the law of $X$. -/)
  (latexEnv := "corollary")]
theorem variance_le_of_lipschitzWith {X : Ω → E} (hX : HasGaussianLaw X P)
    (h0 : ∀ L : StrongDual ℝ E, ∫ ω, L (X ω) ∂P = 0) {σ K : ℝ≥0}
    (hσ : ∀ L : StrongDual ℝ E, ∫ ω, L (X ω) ^ 2 ∂P ≤ σ * ‖L‖ ^ 2) {f : E → ℝ}
    (hf : LipschitzWith K f) : Var[fun ω ↦ f (X ω); P] ≤ σ * K ^ 2 := by
  have := hX.isGaussian_map
  obtain ⟨hμ, hV⟩ := integral_map_and_variance_map hX h0 hσ
  have h1 := IsGaussian.variance_le_of_lipschitzWith hμ hV hf
  rwa [variance_map hf.continuous.aemeasurable hX.aemeasurable] at h1

/-- **Concentration of a Lipschitz function of a centred Gaussian vector.** If every linear
functional `L` of the Gaussian vector `X` is centred with second moment at most `σ * ‖L‖ ^ 2`, then
`f X` is sub-Gaussian about its mean with variance proxy `σ * K ^ 2` for a `K`-Lipschitz function
`f`. The bound for the tail is then `ProbabilityTheory.HasSubgaussianMGF.measure_ge_le`. -/
@[blueprint "thm:gaussian-vector-lipschitz"
  (title := /-- Lipschitz functions of a Gaussian vector -/)
  (statement := /-- Let $X$ be a Gaussian vector in a finite-dimensional normed space $E$ with $\mathbb EL(X)=0$ and $\mathbb EL(X)^2\le\sigma\|L\|^2$ for all $L\in E^*$, and let $f\colon E\to\mathbb R$ be $K$-Lipschitz. Then $f(X)-\mathbb Ef(X)$ is sub-Gaussian with variance proxy $\sigma K^2$. -/)
  (proof := /-- Apply \cref{thm:gaussian-concentration} to the law of $X$. -/)
  (latexEnv := "theorem")]
theorem hasSubgaussianMGF_of_lipschitzWith {X : Ω → E} (hX : HasGaussianLaw X P)
    (h0 : ∀ L : StrongDual ℝ E, ∫ ω, L (X ω) ∂P = 0) {σ K : ℝ≥0}
    (hσ : ∀ L : StrongDual ℝ E, ∫ ω, L (X ω) ^ 2 ∂P ≤ σ * ‖L‖ ^ 2) {f : E → ℝ}
    (hf : LipschitzWith K f) :
    HasSubgaussianMGF (fun ω ↦ f (X ω) - ∫ ω', f (X ω') ∂P) (σ * K ^ 2) P := by
  have := hX.isGaussian_map
  obtain ⟨hμ, hV⟩ := integral_map_and_variance_map hX h0 hσ
  have h1 := IsGaussian.hasSubgaussianMGF_of_lipschitzWith hμ hV hf
  rw [integral_map hX.aemeasurable hf.continuous.aestronglyMeasurable] at h1
  exact h1.of_map hX.aemeasurable

end ProbabilityTheory.HasGaussianLaw

end

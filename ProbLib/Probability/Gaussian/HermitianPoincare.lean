/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Gaussian.EntryDeriv

import Architect
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.CovarianceBilinDual
import ProbLib.LinearAlgebra.HilbertSchmidt
import ProbLib.Probability.Gaussian.HermitianOrnsteinUhlenbeck
import ProbLib.Probability.Gaussian.Poincare

/-!
# The Poincaré inequality for Gaussian Hermitian matrices

The variance of a function `f` of a Gaussian Hermitian matrix is bounded by the expected square sum
of its entry derivatives. The function need only be differentiable at Hermitian matrices, with
bounded and continuous entry derivatives there; entries of resolvents are the main example.

## Main statements

* `ProbabilityTheory.IsGaussianHermitian.integral_norm_sub_integral_sq_le`: the Poincaré inequality.

## Tags

Gaussian measure, Hermitian matrix, Poincaré inequality, random matrix
-/

public section

open MeasureTheory Complex Matrix
open scoped ComplexConjugate NNReal

namespace ProbabilityTheory.IsGaussianHermitian

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {H : Ω → Matrix n n ℂ} {s : Matrix n n ℝ} {t : Matrix n n ℂ} {f : Matrix n n ℂ → ℂ}

/-- The derivative of `f` after the Hermitian part, in terms of the entry derivatives. -/
@[blueprint "lem:derivative-hermitian-part"
  (title := /-- Derivative after the Hermitian part -/)
  (statement := /-- Let $f$ be real-differentiable at Hermitian matrices and let $L$ be a continuous real-linear map with Hermitian values. Then $f\circ L$ is differentiable and $D(f\circ L)(x)B=\sum_{kl}L(B)_{kl}\,\partial_{kl}f(Lx)$, with $\partial_{kl}$ from \cref{def:entry-derivative}. -/)
  (proof := /-- The chain rule and \cref{lem:hermitian-expansion}. -/)
  (latexEnv := "lemma")]
private theorem hasFDerivAt_comp_hermitianPart
    (hf : ∀ A : Matrix n n ℂ, A.IsHermitian → DifferentiableAt ℝ f A)
    {L : (n → n → ℂ) →L[ℝ] (n → n → ℂ)} (hL : ∀ A, (of (L A)).IsHermitian) (x : n → n → ℂ) :
    ∃ D : (n → n → ℂ) →L[ℝ] ℂ, HasFDerivAt (fun y ↦ f (L y)) D x ∧
      ∀ B, D B = ∑ k, ∑ l, L B k l * entryDeriv f (L x) k l := by
  have hd : HasFDerivAt (𝕜 := ℝ) (E := n → n → ℂ) f (fderiv ℝ f (L x)) (L x) :=
    (hf _ (hL x)).hasFDerivAt
  refine ⟨_, hd.comp x L.hasFDerivAt, fun B ↦ ?_⟩
  exact (hL B).map_eq_sum_smul (fderiv ℝ f (L x)).toLinearMap

/-- A bound for the derivative of `f` by the square sum of the entry derivatives. -/
@[blueprint "lem:derivative-hs-bound"
  (title := /-- The derivative in Hilbert--Schmidt norm -/)
  (statement := /-- If $\sum_{ij}|L(B)_{ij}|^2\le\sum_{ij}|B_{ij}|^2$, then $|\sum_{kl}L(B)_{kl}\partial_{kl}f(A)|\le\big(\sum_{ij}|\partial_{ij}f(A)|^2\big)^{1/2}\big(\sum_{ij}|B_{ij}|^2\big)^{1/2}$, with $\partial_{ij}$ from \cref{def:entry-derivative}. -/)
  (proof := /-- \cref{lem:hs-cauchy-schwarz}. -/)
  (latexEnv := "lemma")]
private theorem norm_sum_mul_entryDeriv_le {L : (n → n → ℂ) →L[ℝ] (n → n → ℂ)}
    (hL : ∀ A, ∑ i, ∑ j, ‖L A i j‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2) (A : Matrix n n ℂ)
    (B : n → n → ℂ) :
    ‖∑ k, ∑ l, L B k l * entryDeriv f A k l‖ ≤
      √(∑ i, ∑ j, ‖entryDeriv f A i j‖ ^ 2) * √(∑ i, ∑ j, ‖B i j‖ ^ 2) := by
  refine (norm_sum_le_of_le _ fun k _ ↦ norm_sum_le_of_le _ fun l _ ↦ (norm_mul _ _).le).trans ?_
  refine (sum_sum_norm_mul_norm_le (of (L B)) (of (entryDeriv f A))).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hL B)) (Real.sqrt_nonneg _)

/-- The square sum of the entry derivatives is integrable. -/
-- leanbrowse: supporting = integrability
@[blueprint "lem:entry-derivative-sq-integrable"
  (title := /-- Integrability of the squared derivatives -/)
  (statement := /-- If $H$ is a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, and $f$ has bounded entry derivatives, \cref{def:bounded-entry-derivatives}, then $\sum_{ij}|\partial_{ij}f(H)|^2$ is integrable. -/)
  (proof := /-- It is bounded, and measurable by \cref{lem:bounded-deriv-integrable}. -/)
  (latexEnv := "lemma")]
theorem integrable_sum_norm_entryDeriv_sq (h : IsGaussianHermitian H P s t)
    (hf : HasBoundedEntryDeriv f) :
    Integrable (fun ω ↦ ∑ i, ∑ j, ‖entryDeriv f (H ω) i j‖ ^ 2) P := by
  have := h.isProbabilityMeasure
  obtain ⟨C, hC⟩ := hf.exists_norm_entryDeriv_le
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  refine Integrable.of_bound
    (((h.integrable_of_hasBoundedEntryDeriv hf).2 i j).1.norm.pow 2) (C ^ 2)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC _ (h.isHermitian ω) i j) 2

/-- The variance of the derivative is measurable in the point. -/
@[blueprint "lem:variance-derivative-measurable"
  (title := /-- Measurability of the variance of the derivative -/)
  (statement := /-- Let $\mu$ be the law of a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, and $g$ a real $C^1$ function on $\mathbb C^{n\times n}$. Then $x\mapsto\operatorname{Var}_\mu(Dg(x))$ is measurable. -/)
  (proof := /-- The variance is a continuous quadratic form in $Dg(x)$. -/)
  (latexEnv := "lemma")]
private theorem aestronglyMeasurable_variance_fderiv (h : IsGaussianHermitian H P s t)
    {g : (n → n → ℂ) → ℝ} (hg : ContDiff ℝ 1 g) :
    AEStronglyMeasurable (fun x ↦ Var[fderiv ℝ g x; P.map fun ω i j ↦ H ω i j])
      (P.map fun ω i j ↦ H ω i j) := by
  have := h.isProbabilityMeasure
  have hp : HasGaussianLaw (fun ω i j ↦ H ω i j) P := h.hasGaussianLaw
  have := hp.isGaussian_map
  have h2 := IsGaussian.memLp_two_id (μ := P.map fun ω i j ↦ H ω i j)
  simp only [← covarianceBilinDual_self_eq_variance h2]
  have hc := hg.continuous_fderiv one_ne_zero
  exact (((covarianceBilinDual _).continuous.comp hc).clm_apply hc).aestronglyMeasurable

/-- After the Hermitian part, `f` is continuously differentiable on the whole space. -/
@[blueprint "lem:hermitian-part-c1"
  (title := /-- Continuous differentiability after the Hermitian part -/)
  (statement := /-- Let $f$ have bounded entry derivatives, \cref{def:bounded-entry-derivatives}, continuous on Hermitian matrices, let $L$ be a continuous real-linear map with Hermitian values and $T\colon\mathbb C\to\mathbb R$ real-linear. Then $T\circ f\circ L$ is $C^1$. -/)
  (proof := /-- By \cref{lem:derivative-hermitian-part} the derivative is continuous in the point for every direction, which is enough in finite dimension. -/)
  (latexEnv := "lemma")]
private theorem contDiff_comp_hermitianPart (hf : HasBoundedEntryDeriv f)
    (hf' : ∀ i j, ContinuousOn (fun A ↦ entryDeriv f A i j) {A | A.IsHermitian})
    {L : (n → n → ℂ) →L[ℝ] (n → n → ℂ)} (hL : ∀ A, (of (L A)).IsHermitian) (T : ℂ →L[ℝ] ℝ) :
    ContDiff ℝ 1 fun y ↦ T (f (L y)) := by
  choose D hD hDB using hasFDerivAt_comp_hermitianPart hf.differentiableAt hL
  have hgd (x : n → n → ℂ) : HasFDerivAt (fun y ↦ T (f (L y))) (T.comp (D x)) x :=
    T.hasFDerivAt.comp x (hD x)
  refine contDiff_one_iff_fderiv.2 ⟨fun x ↦ (hgd x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun y ↦ T (f (L y))) = fun x ↦ T.comp (D x) from
    funext fun x ↦ (hgd x).fderiv]
  have hc (B : n → n → ℂ) : Continuous fun x ↦ ∑ k, ∑ l, L B k l * entryDeriv f (L x) k l :=
    continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun l _ ↦
      continuous_const.mul ((hf' k l).comp_continuous L.continuous hL)
  exact continuous_clm_apply.2 fun B ↦ T.continuous.comp ((hc B).congr fun x ↦ (hDB x B).symm)

/-- The Poincaré inequality for a real part or an imaginary part. -/
@[blueprint "lem:hermitian-poincare-real"
  (title := /-- The Poincar\'e inequality for a real part -/)
  (statement := /-- In the situation of \cref{def:gaussian-hermitian} let $|s_{ij}|+|t_{ij}|\le\sigma$, let $f$ have bounded entry derivatives, \cref{def:bounded-entry-derivatives}, continuous on Hermitian matrices, and let $T\colon\mathbb C\to\mathbb R$ be real-linear with $|T(w)|\le|w|$. Then $\operatorname{Var}T(f(H))\le\sigma\,\mathbb E\sum_{ij}|\partial_{ij}f(H)|^2$. -/)
  (proof := /-- Apply \cref{thm:gaussian-poincare} to $T\circ f\circ L$ with $L$ from \cref{lem:hermitian-part-map}; it is $C^1$ by \cref{lem:hermitian-part-c1}. The derivative is estimated by \cref{lem:derivative-hermitian-part,lem:derivative-hs-bound} and its variance by \cref{thm:gaussian-hermitian-functional-variance}; use \cref{lem:gaussian-hermitian-law,lem:variance-derivative-measurable,lem:entry-derivative-sq-integrable}. -/)
  (latexEnv := "lemma")]
private theorem variance_comp_le (h : IsGaussianHermitian H P s t) {σ : ℝ≥0}
    (hσ : ∀ i j, |s i j| + ‖t i j‖ ≤ σ) (hf : HasBoundedEntryDeriv f)
    (hf' : ∀ i j, ContinuousOn (fun A ↦ entryDeriv f A i j) {A | A.IsHermitian})
    {T : ℂ →L[ℝ] ℝ} (hT : ∀ z, |T z| ≤ ‖z‖) :
    Var[fun ω ↦ T (f (H ω)); P] ≤ σ * ∫ ω, ∑ i, ∑ j, ‖entryDeriv f (H ω) i j‖ ^ 2 ∂P := by
  have := h.isProbabilityMeasure
  have hp : HasGaussianLaw (fun ω i j ↦ H ω i j) P := h.hasGaussianLaw
  have := hp.isGaussian_map
  have hX : AEMeasurable (fun ω i j ↦ H ω i j) P := hp.aemeasurable
  obtain ⟨L, hL, hL', hLn⟩ : ∃ L : (n → n → ℂ) →L[ℝ] (n → n → ℂ), (∀ A, (of (L A)).IsHermitian) ∧
      (∀ A : Matrix n n ℂ, A.IsHermitian → L A = A) ∧
      ∀ A, ∑ i, ∑ j, ‖L A i j‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 :=
    exists_continuousLinearMap_hermitianPart (n := n)
  choose D hD hDB using hasFDerivAt_comp_hermitianPart hf.differentiableAt hL
  have hgd (x : n → n → ℂ) : HasFDerivAt (fun y ↦ T (f (L y))) (T.comp (D x)) x :=
    T.hasFDerivAt.comp x (hD x)
  have hg' : fderiv ℝ (fun y ↦ T (f (L y))) = fun x ↦ T.comp (D x) := funext fun x ↦ (hgd x).fderiv
  have hTD (x B : n → n → ℂ) : |T (D x B)| ≤
      √(∑ i, ∑ j, ‖entryDeriv f (L x) i j‖ ^ 2) * √(∑ i, ∑ j, ‖B i j‖ ^ 2) :=
    (hT _).trans (by rw [hDB]; exact norm_sum_mul_entryDeriv_le hLn _ B)
  have hg := contDiff_comp_hermitianPart hf hf' hL T
  obtain ⟨C₁, hC₁⟩ := hf.exists_norm_le
  obtain ⟨C₂, hC₂⟩ := hf.exists_norm_entryDeriv_le
  have hC₂0 : 0 ≤ ∑ _k : n, ∑ _l : n, ‖L‖ * |C₂| := by positivity
  have hD' (x : n → n → ℂ) : ‖T.comp (D x)‖ ≤ ∑ _k : n, ∑ _l : n, ‖L‖ * |C₂| := by
    refine ContinuousLinearMap.opNorm_le_bound _ hC₂0 fun B ↦ (hT _).trans ?_
    refine (congrArg norm (hDB x B)).trans_le ?_
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun l _ ↦ ?_
    have h₁ : ‖L B k l‖ ≤ ‖L‖ * ‖B‖ :=
      ((norm_le_pi_norm _ l).trans (norm_le_pi_norm _ k)).trans (L.le_opNorm B)
    have h₂ := (hC₂ _ (hL x) k l).trans (le_abs_self _)
    calc _ ≤ ‖L‖ * ‖B‖ * |C₂| := by
          rw [norm_mul]; exact mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
      _ = _ := by ring
  set A := max |C₁| (∑ _k : n, ∑ _l : n, ‖L‖ * |C₂|)
  have hμ : (P.map fun ω i j ↦ H ω i j)[id] = 0 := h.isGaussian_map_and_integral.2
  have key := IsGaussian.variance_le_integral_variance_fderiv (A := A) (b := 0) hμ hg
    (fun x ↦ by
      rw [zero_mul, Real.exp_zero, mul_one]
      exact ((hT _).trans (hC₁ _ (hL x))).trans ((le_abs_self _).trans (le_max_left _ _)))
    (fun x ↦ by
      rw [hg', zero_mul, Real.exp_zero, mul_one]
      exact (hD' x).trans (le_max_right _ _))
  rw [variance_map hg.continuous.aemeasurable hX] at key
  have hLH (ω : Ω) : L (fun i j ↦ H ω i j) = H ω := hL' _ (h.isHermitian ω)
  have hV (x : n → n → ℂ) : Var[fderiv ℝ (fun y ↦ T (f (L y))) x; P.map fun ω i j ↦ H ω i j] ≤
      σ * ∑ i, ∑ j, ‖entryDeriv f (L x) i j‖ ^ 2 := by
    rw [variance_map (ContinuousLinearMap.continuous _).aemeasurable hX, hg']
    have h₁ := h.integral_dual_sq_le hσ (T.comp (D x)) (hTD x)
    rw [Real.sq_sqrt (by positivity)] at h₁
    refine (variance_le_expectation_sq ?_).trans h₁.2
    exact ((ContinuousLinearMap.continuous _).comp_aestronglyMeasurable hX.aestronglyMeasurable)
  have hi := (h.integrable_sum_norm_entryDeriv_sq hf).const_mul (σ : ℝ)
  have hm := h.aestronglyMeasurable_variance_fderiv hg
  rw [integral_map hX hm] at key
  refine (le_of_eq ?_).trans (key.trans ((integral_mono_of_nonneg (ae_of_all _ fun ω ↦
    variance_nonneg _ _) hi (ae_of_all _ fun ω ↦ ?_)).trans_eq (integral_const_mul _ _)))
  · simp only [Function.comp_def, hLH]
  · refine (hV _).trans_eq ?_
    simp only [hLH]

/-- **The Poincaré inequality for Gaussian Hermitian matrices.** Here `s` and `t` are the parameters
of the Gaussian matrix, and `σ` bounds `|s i j| + ‖t i j‖`. The factor `2` appears because the real
and the imaginary part of `f` are treated separately; for a complex-linear `f` the constant is `σ`.
-/
@[blueprint "thm:hermitian-poincare"
  (title := /-- Poincar\'e inequality for Gaussian Hermitian matrices -/)
  (statement := /-- Let $H$ be a Gaussian Hermitian matrix with parameters $(s,t)$, \cref{def:gaussian-hermitian}, and $|s_{ij}|+|t_{ij}|\le\sigma$. Let $f$ have bounded entry derivatives, \cref{def:bounded-entry-derivatives}, that are continuous on Hermitian matrices. Then $\mathbb E|f(H)-\mathbb Ef(H)|^2\le2\sigma\,\mathbb E\sum_{ij}|\partial_{ij}f(H)|^2$. -/)
  (proof := /-- Apply \cref{lem:hermitian-poincare-real} to the real part and the imaginary part. -/)
  (latexEnv := "theorem")]
theorem integral_norm_sub_integral_sq_le (h : IsGaussianHermitian H P s t) {σ : ℝ≥0}
    (hσ : ∀ i j, |s i j| + ‖t i j‖ ≤ σ) (hf : HasBoundedEntryDeriv f)
    (hf' : ∀ i j, ContinuousOn (fun A ↦ entryDeriv f A i j) {A | A.IsHermitian}) :
    ∫ ω, ‖f (H ω) - ∫ ω', f (H ω') ∂P‖ ^ 2 ∂P ≤
      2 * σ * ∫ ω, ∑ i, ∑ j, ‖entryDeriv f (H ω) i j‖ ^ 2 ∂P := by
  have := h.isProbabilityMeasure
  have hfi := (h.integrable_of_hasBoundedEntryDeriv hf).1
  obtain ⟨C, hC⟩ := hf.exists_norm_le
  have hL2 : MemLp (fun ω ↦ f (H ω)) 2 P :=
    MemLp.of_bound hfi.1 C (ae_of_all _ fun ω ↦ hC _ (h.isHermitian ω))
  have h₁ := h.variance_comp_le hσ hf hf' (T := reCLM) abs_re_le_norm
  have h₂ := h.variance_comp_le hσ hf hf' (T := imCLM) abs_im_le_norm
  rw [variance_eq_integral (reCLM.continuous.comp_aestronglyMeasurable hfi.1).aemeasurable] at h₁
  rw [variance_eq_integral (imCLM.continuous.comp_aestronglyMeasurable hfi.1).aemeasurable] at h₂
  rw [reCLM.integral_comp_comm hfi] at h₁
  rw [imCLM.integral_comp_comm hfi] at h₂
  have e (ω : Ω) : ‖f (H ω) - ∫ ω', f (H ω') ∂P‖ ^ 2 =
      (reCLM (f (H ω)) - reCLM (∫ ω', f (H ω') ∂P)) ^ 2 +
        (imCLM (f (H ω)) - imCLM (∫ ω', f (H ω') ∂P)) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [reCLM_apply, imCLM_apply, sub_re, sub_im]; ring
  simp only [e]
  have i₁ : Integrable (fun ω ↦ (reCLM (f (H ω)) - reCLM (∫ ω', f (H ω') ∂P)) ^ 2) P :=
    (hL2.re.sub (memLp_const _)).integrable_sq
  have i₂ : Integrable (fun ω ↦ (imCLM (f (H ω)) - imCLM (∫ ω', f (H ω') ∂P)) ^ 2) P :=
    (hL2.im.sub (memLp_const _)).integrable_sq
  rw [integral_add i₁ i₂]
  linarith

end ProbabilityTheory.IsGaussianHermitian

end

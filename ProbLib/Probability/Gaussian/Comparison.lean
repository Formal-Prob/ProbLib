/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Moments.Covariance

import Architect
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import ProbLib.Probability.Gaussian.CovarianceFormula
import ProbLib.Probability.Gaussian.IntegrationByParts

/-!
# Comparison of Gaussian vectors by interpolation

For independent centred Gaussian vectors `X` and `Y`, integration by parts along
`cos θ • X + sin θ • Y` expresses the difference of the expectations of a smooth test function
through its Hessian and the difference of the covariances. Translating the test function gives
Kahane's inequality for vectors with equal means.

The two vectors in the inequality may live on different probability spaces, and their covariances
may be singular.

## Main results

* `ProbabilityTheory.IsGaussian.integral_sub_integral_eq_interpolation`: the formula for the
  difference of two Gaussian integrals.
* `ProbabilityTheory.HasGaussianLaw.integral_comp_le_integral_comp`: Kahane's inequality.

## References

* [J.-P. Kahane, *Une inégalité du type de Slepian et Gordon sur les processus gaussiens*]
* [R. Vershynin, *High-dimensional probability*, Section 7.2]

## Tags

Gaussian vector, interpolation, Kahane's inequality
-/

public section

open MeasureTheory Real Set
open scoped ENNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

section Interpolation

variable {μ ν : Measure (ι → ℝ)} [IsGaussian μ] [IsGaussian ν] {f : (ι → ℝ) → ℝ} {A b : ℝ}

omit [Fintype ι] in
/-- The covariance of a coordinate of the path and a coordinate of its velocity. -/
@[blueprint "lem:rotation-cross-covariance"
  (title := /-- Covariance with the velocity -/)
  (statement := /-- For independent finite Gaussian vectors $X,Y$ and $Z=X\cos\theta+Y\sin\theta$, $\operatorname{Cov}(Z_j,\dot Z_i)=\sin\theta\cos\theta(\Sigma^Y_{ij}-\Sigma^X_{ij})$. -/)
  (proof := /-- Expand by bilinearity. Mixed covariances vanish by independence. -/)
  (latexEnv := "lemma")]
private theorem covariance_rotation [Finite ι] (μ ν : Measure (ι → ℝ)) [IsGaussian μ] [IsGaussian ν]
    (θ : ℝ) (i j : ι) :
    cov[fun p ↦ cos θ * p.1 j + sin θ * p.2 j, fun p ↦ -sin θ * p.1 i + cos θ * p.2 i; μ.prod ν] =
      sin θ * cos θ * (cov[fun x ↦ x i, fun x ↦ x j; ν] - cov[fun x ↦ x i, fun x ↦ x j; μ]) := by
  have := Fintype.ofFinite ι
  have h2 (ρ : Measure (ι → ℝ)) [IsGaussian ρ] (i : ι) : MemLp (fun x : ι → ℝ ↦ x i) 2 ρ :=
    ((IsGaussian.hasGaussianLaw_id (μ := ρ)).eval i).memLp_two
  have h₁ (i : ι) : MemLp (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 i) 2 (μ.prod ν) := (h2 μ i).comp_fst ν
  have h₂ (i : ι) : MemLp (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.2 i) 2 (μ.prod ν) := (h2 ν i).comp_snd μ
  have hind (i j : ι) : IndepFun (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 i) (fun p ↦ p.2 j) (μ.prod ν) :=
    indepFun_prod (μ := μ) (ν := ν) (X := fun x ↦ x i) (Y := fun x ↦ x j)
      (measurable_pi_apply i) (measurable_pi_apply j)
  have e₁ (i j : ι) : cov[fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 i, fun p ↦ p.1 j; μ.prod ν] =
      cov[fun x ↦ x i, fun x ↦ x j; μ] := by
    have := covariance_map_fun (μ := μ.prod ν) (Z := Prod.fst) (X := fun x : ι → ℝ ↦ x i)
      (Y := fun x ↦ x j) (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable measurable_fst.aemeasurable
    rw [← this, Measure.map_fst_prod, measure_univ, one_smul]
  have e₂ (i j : ι) : cov[fun p : (ι → ℝ) × (ι → ℝ) ↦ p.2 i, fun p ↦ p.2 j; μ.prod ν] =
      cov[fun x ↦ x i, fun x ↦ x j; ν] := by
    have := covariance_map_fun (μ := μ.prod ν) (Z := Prod.snd) (X := fun x : ι → ℝ ↦ x i)
      (Y := fun x ↦ x j) (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable measurable_snd.aemeasurable
    rw [← this, Measure.map_snd_prod, measure_univ, one_smul]
  have h0 := (hind i j).covariance_eq_zero (h₁ i) (h₂ j)
  have h0' := (hind j i).covariance_eq_zero (h₁ j) (h₂ i)
  change cov[(fun p ↦ cos θ * p.1 j) + fun p ↦ sin θ * p.2 j,
    (fun p ↦ -sin θ * p.1 i) + fun p ↦ cos θ * p.2 i; μ.prod ν] = _
  rw [covariance_add_left ((h₁ j).const_mul _) ((h₂ j).const_mul _)
      (((h₁ i).const_mul _).add ((h₂ i).const_mul _)),
    covariance_add_right ((h₁ j).const_mul _) ((h₁ i).const_mul _) ((h₂ i).const_mul _),
    covariance_add_right ((h₂ j).const_mul _) ((h₁ i).const_mul _) ((h₂ i).const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, h0']
  rw [covariance_comm (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.2 j) fun p ↦ p.1 i, h0,
    covariance_comm _ fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 i,
    covariance_comm _ fun p : (ι → ℝ) × (ι → ℝ) ↦ p.2 i, e₁, e₂]
  ring

/-- Integration by parts for one coordinate of the velocity of the rotation. -/
@[blueprint "lem:gaussian-velocity"
  (title := /-- Integration by parts along the rotation -/)
  (statement := /-- Let $\mu,\nu$ be centred Gaussian measures on $\mathbb R^I$ with covariances $\Sigma^\mu,\Sigma^\nu$, let $X\sim\mu$ and $Y\sim\nu$ be independent, and $g\in C^1$, where $g,g'$ grow at most exponentially. The velocity times the test function is integrable and $\mathbb E[(-X_i\sin\theta+Y_i\cos\theta)\,g(X\cos\theta+Y\sin\theta)]=\sin\theta\cos\theta\sum_j(\Sigma^\nu_{ij}-\Sigma^\mu_{ij})\,\mathbb E\,\partial_jg(X\cos\theta+Y\sin\theta)$. -/)
  (proof := /-- The vector $(X,Y)$ is Gaussian. Apply \cref{thm:gaussian-ibp} to it. By \cref{lem:rotation-cross-covariance} the covariance of $-X_i\sin\theta+Y_i\cos\theta$ and $X_j\cos\theta+Y_j\sin\theta$ is $\sin\theta\cos\theta\,(\Sigma^\nu_{ij}-\Sigma^\mu_{ij})$. The integrability follows from \cref{lem:rotation-growth,lem:gaussian-measure-exponential-growth}. -/)
  (latexEnv := "lemma")]
private theorem integral_velocity_mul [DecidableEq ι] (hμ : ∀ i, ∫ x, x i ∂μ = 0)
    (hν : ∀ i, ∫ x, x i ∂ν = 0) (hb : 0 ≤ b) {g : (ι → ℝ) → ℝ} (hg : ContDiff ℝ 1 g)
    (h₀ : ∀ x, ‖g x‖ ≤ A * exp (b * ‖x‖)) (h₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ A * exp (b * ‖x‖))
    (θ : ℝ) (i : ι) :
    Integrable (fun p ↦ (-sin θ * p.1 i + cos θ * p.2 i) * g (cos θ • p.1 + sin θ • p.2))
        (μ.prod ν) ∧
      ∫ p, (-sin θ * p.1 i + cos θ * p.2 i) * g (cos θ • p.1 + sin θ • p.2) ∂μ.prod ν =
      sin θ * cos θ * ∑ j, (cov[fun x ↦ x i, fun x ↦ x j; ν] - cov[fun x ↦ x i, fun x ↦ x j; μ]) *
        ∫ p, fderiv ℝ g (cos θ • p.1 + sin θ • p.2) (Pi.single j 1) ∂μ.prod ν := by
  have hg' := hg.continuous_fderiv one_ne_zero
  set ρ := μ.prod ν
  let L : StrongDual ℝ ((ι → ℝ) × (ι → ℝ)) :=
    -sin θ • (ContinuousLinearMap.proj i).comp (.fst ℝ _ _) +
      cos θ • (ContinuousLinearMap.proj i).comp (.snd ℝ _ _)
  let Z : (ι → ℝ) × (ι → ℝ) →L[ℝ] (ι → ℝ) := cos θ • .fst ℝ _ _ + sin θ • .snd ℝ _ _
  have hid := IsGaussian.hasGaussianLaw_id (μ := ρ)
  have hL : ∫ p, L (id p) ∂ρ = 0 := by
    have h1 (m : Measure (ι → ℝ)) [IsGaussian m] : Integrable (fun x ↦ x i) m :=
      ((IsGaussian.hasGaussianLaw_id (μ := m)).eval i).integrable
    calc ∫ p, L (id p) ∂ρ = ∫ p : (ι → ℝ) × (ι → ℝ), -sin θ * p.1 i + cos θ * p.2 i ∂ρ := rfl
      _ = _ := by
        rw [integral_add (((h1 μ).comp_fst ν).const_mul _) (((h1 ν).comp_snd μ).const_mul _),
          integral_const_mul, integral_const_mul, integral_fun_fst (fun x : ι → ℝ ↦ x i),
          integral_fun_snd (fun x : ι → ℝ ↦ x i), hμ, hν]
        simp
  set c := ∫ p, (L (id p) - ∫ p', L (id p') ∂ρ) • id p ∂ρ
  have hc (L' : StrongDual ℝ ((ι → ℝ) × (ι → ℝ))) : L' c = cov[L', L; ρ] :=
    hid.dual_integral_sub_smul L L'
  have hcZ (j : ι) : Z c j = sin θ * cos θ *
      (cov[fun x ↦ x i, fun x ↦ x j; ν] - cov[fun x ↦ x i, fun x ↦ x j; μ]) := by
    rw [← covariance_rotation]
    exact hc ((ContinuousLinearMap.proj j).comp Z)
  have hd (p : (ι → ℝ) × (ι → ℝ)) : HasFDerivAt (fun p ↦ g (Z p)) ((fderiv ℝ g (Z p)).comp Z) p :=
    (hg.differentiable one_ne_zero _).hasFDerivAt.comp p Z.hasFDerivAt
  have hdc (p : (ι → ℝ) × (ι → ℝ)) : fderiv ℝ (fun p ↦ g (Z p)) p c =
      ∑ j, Z c j * fderiv ℝ g (Z p) (Pi.single j 1) := by
    rw [(hd p).fderiv, ContinuousLinearMap.comp_apply]
    exact ContinuousLinearMap.pi_apply_eq_sum_single _ _
  have hi₀ : Integrable (fun p ↦ g (Z p)) ρ := IsGaussian.integrable_of_norm_le_exp ρ
    (hg.continuous.comp Z.continuous) A (2 * b) fun p ↦ IsGaussian.norm_comp_le_of_norm_le_exp hb h₀
      (abs_cos_le_one θ) (abs_sin_le_one θ) p
  have hi₁ : Integrable (fun p ↦ fderiv ℝ g (Z p)) ρ := IsGaussian.integrable_of_norm_le_exp ρ
    (hg'.comp Z.continuous) A (2 * b) fun p ↦ IsGaussian.norm_comp_le_of_norm_le_exp hb h₁
      (abs_cos_le_one θ) (abs_sin_le_one θ) p
  have hi (v : ι → ℝ) : Integrable (fun p ↦ fderiv ℝ g (Z p) v) ρ :=
    (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hi₁
  have hi₂ : Integrable (fun p ↦ fderiv ℝ (fun p ↦ g (Z p)) (id p) c) ρ := by
    simp only [hdc]
    exact integrable_finsetSum _ fun j _ ↦ (hi _).const_mul _
  have k₁ := hid.integrable_dual_sub_smul L hc (f := fun p ↦ g (Z p))
    (fun p ↦ (hd p).differentiableAt) hi₀ hi₂
  have k₂ := hid.integral_dual_sub_smul L hc (f := fun p ↦ g (Z p))
    (fun p ↦ (hd p).differentiableAt) hi₀ hi₂
  simp only [hL, sub_zero] at k₁ k₂
  refine ⟨k₁, k₂.trans ?_⟩
  simp only [id, hdc]
  rw [integral_finsetSum _ fun j _ ↦ (hi _).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, hcZ]
  exact mul_assoc _ _ _

/-- The difference of two integrals as an integral along the rotation. -/
@[blueprint "lem:gaussian-path"
  (title := /-- The rotation from one measure to another -/)
  (statement := /-- Let $\mu,\nu$ be Gaussian measures on $\mathbb R^I$ and $f\in C^1$, where $f$ and $f'$ grow at most exponentially. Then $\int f\,d\nu-\int f\,d\mu=\int_0^{\pi/2}\int\int f'(x\cos\theta+y\sin\theta)(-x\sin\theta+y\cos\theta)\,\mu(dx)\,\nu(dy)\,d\theta$. -/)
  (proof := /-- Apply \cref{lem:rotation-path} pointwise. If $\|f^\prime(x)\|\le Ae^{b\|x\|}$ with $b\ge0$, \cref{lem:rotation-growth} bounds the integrand by $Ae^{(2b+2)\|(x,y)\|}$. Exchange integrals by \cref{lem:gaussian-measure-exponential-growth}. -/)
  (latexEnv := "lemma")]
private theorem integral_sub_integral_eq_integral_path (hf : ContDiff ℝ 1 f) (hb : 0 ≤ b)
    (h₀ : ∀ x, ‖f x‖ ≤ A * exp (b * ‖x‖)) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ A * exp (b * ‖x‖)) :
    ∫ x, f x ∂ν - ∫ x, f x ∂μ = ∫ θ in 0..π / 2, ∫ p, fderiv ℝ f (cos θ • p.1 + sin θ • p.2)
      (-sin θ • p.1 + cos θ • p.2) ∂μ.prod ν := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (h₀ 0)
  set J : (ι → ℝ) × (ι → ℝ) → ℝ → ℝ := fun p θ ↦
    fderiv ℝ f (cos θ • p.1 + sin θ • p.2) (-sin θ • p.1 + cos θ • p.2)
  set τ : Measure ℝ := volume.restrict (Ioc 0 (π / 2))
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  have hJc : Continuous (Function.uncurry J) :=
    ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply (by fun_prop)
  have hJ : Integrable (Function.uncurry J) ((μ.prod ν).prod τ) := by
    have hdom : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦ A * exp ((2 * b + 2) * ‖p‖))
        (μ.prod ν) :=
      IsGaussian.integrable_of_norm_le_exp _ (by fun_prop) A _ fun p ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
    refine (hdom.comp_fst τ).mono' hJc.aestronglyMeasurable (ae_of_all _ fun ⟨p, θ⟩ ↦ ?_)
    have k₁ := IsGaussian.norm_comp_le_of_norm_le_exp hb h₁ (abs_cos_le_one θ) (abs_sin_le_one θ) p
    have k₂ : ‖-sin θ • p.1 + cos θ • p.2‖ ≤ 1 * exp (2 * 1 * ‖p‖) := by
      refine IsGaussian.norm_comp_le_of_norm_le_exp (u := id) zero_le_one (fun x ↦ ?_)
        (by rw [abs_neg]; exact abs_sin_le_one θ) (abs_cos_le_one θ) p
      simpa using (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp ‖x‖)
    refine ((fderiv ℝ f _).le_opNorm _).trans
      ((mul_le_mul k₁ k₂ (norm_nonneg _) (by positivity)).trans_eq ?_)
    rw [add_mul, exp_add, one_mul, mul_one, mul_assoc]
  have hpath (p : (ι → ℝ) × (ι → ℝ)) : ∫ θ, J p θ ∂τ = f p.2 - f p.1 := by
    rw [← intervalIntegral.integral_of_le hπ]
    exact IsGaussian.integral_fderiv_rotation hf p
  have hi (m : Measure (ι → ℝ)) [IsGaussian m] : Integrable f m :=
    IsGaussian.integrable_of_norm_le_exp m hf.continuous A b h₀
  rw [intervalIntegral.integral_of_le hπ]
  calc ∫ x, f x ∂ν - ∫ x, f x ∂μ = ∫ p, ∫ θ, J p θ ∂τ ∂μ.prod ν := by
        simp only [hpath]
        rw [integral_sub ((hi ν).comp_snd μ) ((hi μ).comp_fst ν), integral_fun_fst,
          integral_fun_snd]
        simp
    _ = ∫ θ, ∫ p, J p θ ∂μ.prod ν ∂τ := integral_integral_swap hJ

/-- **Gaussian interpolation.** For centred Gaussian measures `μ` and `ν` on `ι → ℝ`, the difference
of the integrals of `f` is an integral over the angle `θ` of the second derivatives of `f`, weighted
by the entries of `cov ν - cov μ`. Here `p` has the law `μ.prod ν`. The function `f` is `C²`, and it
grows at most exponentially together with its first two derivatives. The covariances may be singular,
and both sides are zero if `ι` is empty. -/
@[blueprint "thm:gaussian-interpolation"
  (title := /-- Gaussian interpolation -/)
  (statement := /-- Let $\mu,\nu$ be centred Gaussian measures on $\mathbb R^I$, $I$ finite, with covariances $\Sigma^\mu,\Sigma^\nu$. Let $f\in C^2$, where $f,f',f''$ grow at most exponentially. If $X\sim\mu$ and $Y\sim\nu$ are independent, then $\mathbb Ef(Y)-\mathbb Ef(X)=\int_0^{\pi/2}\sin\theta\cos\theta\sum_{i,j}(\Sigma^\nu_{ij}-\Sigma^\mu_{ij})\,\mathbb E\,\partial_i\partial_jf(X\cos\theta+Y\sin\theta)\,d\theta$. -/)
  (proof := /-- By \cref{lem:gaussian-path} the difference is the integral over $\theta$ of $\sum_j\mathbb E[(-X_j\sin\theta+Y_j\cos\theta)\,\partial_jf(X\cos\theta+Y\sin\theta)]$. Apply \cref{lem:gaussian-velocity} to $g=\partial_jf$. -/)
  (latexEnv := "theorem")]
theorem IsGaussian.integral_sub_integral_eq_interpolation [DecidableEq ι]
    (hμ : ∀ i, ∫ x, x i ∂μ = 0) (hν : ∀ i, ∫ x, x i ∂ν = 0) (hf : ContDiff ℝ 2 f)
    (h₀ : ∀ x, ‖f x‖ ≤ A * exp (b * ‖x‖)) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ A * exp (b * ‖x‖))
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ A * exp (b * ‖x‖)) :
    ∫ x, f x ∂ν - ∫ x, f x ∂μ = ∫ θ in 0..π / 2, sin θ * cos θ * ∑ i, ∑ j,
      (cov[fun x ↦ x i, fun x ↦ x j; ν] - cov[fun x ↦ x i, fun x ↦ x j; μ]) *
        ∫ p, fderiv ℝ (fderiv ℝ f) (cos θ • p.1 + sin θ • p.2) (Pi.single i 1) (Pi.single j 1)
          ∂μ.prod ν := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (h₀ 0)
  wlog hb : 0 ≤ b generalizing b
  · have hle (x : ι → ℝ) : A * exp (b * ‖x‖) ≤ A * exp (|b| * ‖x‖) := by
      gcongr; exact le_abs_self b
    exact this (fun x ↦ (h₀ x).trans (hle x)) (fun x ↦ (h₁ x).trans (hle x))
      (fun x ↦ (h₂ x).trans (hle x)) (abs_nonneg b)
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hs (i : ι) : ‖(Pi.single i 1 : ι → ℝ)‖ ≤ 1 := by simp [Pi.norm_single]
  have hg (i : ι) : ContDiff ℝ 1 fun x ↦ fderiv ℝ f x (Pi.single i 1) :=
    hf'.clm_apply contDiff_const
  have hdg (i : ι) (x v : ι → ℝ) : fderiv ℝ (fun x ↦ fderiv ℝ f x (Pi.single i 1)) x v =
      fderiv ℝ (fderiv ℝ f) x v (Pi.single i 1) := by
    rw [fderiv_clm_apply (hf'.differentiable one_ne_zero x) (differentiableAt_const _)]
    simp
  have hg₀ (i : ι) (x : ι → ℝ) : ‖fderiv ℝ f x (Pi.single i 1)‖ ≤ A * exp (b * ‖x‖) :=
    ((fderiv ℝ f x).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hs i)).trans (h₁ x))
  have hg₁ (i : ι) (x : ι → ℝ) :
      ‖fderiv ℝ (fun x ↦ fderiv ℝ f x (Pi.single i 1)) x‖ ≤ A * exp (b * ‖x‖) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [hdg]
    calc _ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v‖ * ‖(Pi.single i 1 : ι → ℝ)‖ :=
          (fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ _ _
      _ ≤ A * exp (b * ‖x‖) * ‖v‖ * 1 := by gcongr; exacts [h₂ x, hs i]
      _ = _ := mul_one _
  rw [integral_sub_integral_eq_integral_path (hf.of_le one_le_two) hb h₀ h₁]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have k (j : ι) := integral_velocity_mul hμ hν hb (hg j) (hg₀ j) (hg₁ j) θ j
  have e (p : (ι → ℝ) × (ι → ℝ)) : fderiv ℝ f (cos θ • p.1 + sin θ • p.2)
      (-sin θ • p.1 + cos θ • p.2) = ∑ j, (-sin θ * p.1 j + cos θ * p.2 j) *
        fderiv ℝ f (cos θ • p.1 + sin θ • p.2) (Pi.single j 1) :=
    ContinuousLinearMap.pi_apply_eq_sum_single _ _
  simp only [e]
  rw [integral_finsetSum _ fun j _ ↦ (k j).1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(k j).2]
  simp only [hdg, covariance_comm (fun x : ι → ℝ ↦ x j)]

end Interpolation

section Comparison

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} {X : Ω → ι → ℝ} {Y : Ω' → ι → ℝ}

/-- Kahane's inequality for centred Gaussian measures. -/
@[blueprint "lem:kahane-centred"
  (title := /-- Centred comparison -/)
  (statement := /-- For centred Gaussian laws $\mu,\nu$ on $\mathbb R^I$ with $I$ finite, let $f$ be $C^2$ with at most exponential growth through order two. If $\sum_{ij}(\Sigma^\nu-\Sigma^\mu)_{ij}\partial_{ij}f\ge0$ pointwise, then $\int f\,d\mu\le\int f\,d\nu$. -/)
  (proof := /-- Use \cref{thm:gaussian-interpolation}. The Hessian entries are integrable by \cref{lem:rotation-growth,lem:gaussian-measure-exponential-growth}, and the weight is nonnegative. -/)
  (latexEnv := "lemma")]
private theorem integral_le_integral_of_centred [DecidableEq ι] {μ ν : Measure (ι → ℝ)}
    [IsGaussian μ] [IsGaussian ν] (hμ : ∀ i, ∫ x, x i ∂μ = 0) (hν : ∀ i, ∫ x, x i ∂ν = 0)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) {A b : ℝ}
    (h₀ : ∀ x, ‖f x‖ ≤ A * exp (b * ‖x‖)) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ A * exp (b * ‖x‖))
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ A * exp (b * ‖x‖))
    (h : ∀ x, 0 ≤ ∑ i, ∑ j,
      (cov[fun x ↦ x i, fun x ↦ x j; ν] - cov[fun x ↦ x i, fun x ↦ x j; μ]) *
        fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1)) :
    ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν := by
  rw [← sub_nonneg, IsGaussian.integral_sub_integral_eq_interpolation hμ hν hf h₀ h₁ h₂]
  refine intervalIntegral.integral_nonneg (by positivity) fun θ hθ ↦ ?_
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have hc := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hθ.1, pi_pos]) hθ.2
  refine mul_nonneg (mul_nonneg hs hc) ?_
  have hf' : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (h₀ 0)
  have hs (i : ι) : ‖(Pi.single i 1 : ι → ℝ)‖ ≤ 1 := by simp [Pi.norm_single]
  have hi (i j : ι) : Integrable (fun p : (ι → ℝ) × (ι → ℝ) ↦
      fderiv ℝ (fderiv ℝ f) (cos θ • p.1 + sin θ • p.2) (Pi.single i 1) (Pi.single j 1))
      (μ.prod ν) := by
    refine IsGaussian.integrable_of_norm_le_exp _
      (((hf'.comp (by fun_prop)).clm_apply continuous_const).clm_apply continuous_const) A (2 * |b|)
      fun p ↦ IsGaussian.norm_comp_le_of_norm_le_exp (u := fun x ↦
        fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1)) (abs_nonneg b)
        (fun x ↦ ?_) (abs_cos_le_one θ) (abs_sin_le_one θ) p
    calc _ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖(Pi.single i 1 : ι → ℝ)‖ * ‖(Pi.single j 1 : ι → ℝ)‖ :=
          (fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ _ _
      _ ≤ A * exp (b * ‖x‖) * 1 * 1 := by gcongr; exacts [h₂ x, hs i, hs j]
      _ ≤ A * exp (|b| * ‖x‖) := by rw [mul_one, mul_one]; gcongr; exact le_abs_self b
  simp only [← integral_const_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ (hi i j).const_mul _).symm,
    ← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hi i j).const_mul _]
  exact integral_nonneg fun p ↦ h _

omit [Fintype ι] in
/-- The law of a Gaussian vector minus its mean. -/
@[blueprint "lem:gaussian-translate-mean"
  (title := /-- Removing the mean -/)
  (statement := /-- If $X$ is a finite Gaussian vector of mean $m$, its translate $X-m$ is centred Gaussian with the same covariance. Integrating $f(\cdot+m)$ against its law gives $\mathbb Ef(X)$ for continuous $f$. -/)
  (proof := /-- Push forward by translation and cancel constants in the covariance. -/)
  (latexEnv := "lemma")]
private theorem map_sub_mean [Finite ι] [IsProbabilityMeasure P] (hX : HasGaussianLaw X P)
    {m : ι → ℝ} (hm : ∀ i, m i = ∫ ω, X ω i ∂P) {f : (ι → ℝ) → ℝ}
    (hf : Continuous f) :
    IsGaussian (P.map fun ω ↦ X ω - m) ∧ (∀ i, ∫ x, x i ∂P.map (fun ω ↦ X ω - m) = 0) ∧
      (∀ i j, cov[fun x ↦ x i, fun x ↦ x j; P.map fun ω ↦ X ω - m] =
        cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P]) ∧
      ∫ x, f (x + m) ∂P.map (fun ω ↦ X ω - m) = ∫ ω, f (X ω) ∂P := by
  have := Fintype.ofFinite ι
  have hXm := hX.aemeasurable
  have hc : AEMeasurable (fun ω ↦ X ω - m) P := hXm.sub_const m
  have hi (i : ι) : Integrable (fun ω ↦ X ω i) P := (hX.eval i).integrable
  refine ⟨?_, fun i ↦ ?_, fun i j ↦ ?_, ?_⟩
  · have := hX.isGaussian_map
    have e : P.map (fun ω ↦ X ω - m) = (P.map X).map fun x ↦ x - m := by
      rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hXm]; rfl
    rw [e]
    infer_instance
  · rw [integral_map hc (measurable_pi_apply i).aestronglyMeasurable]
    simp only [Pi.sub_apply]
    rw [integral_sub (hi i) (integrable_const _), ← hm]
    simp
  · rw [covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable hc]
    simp only [Pi.sub_apply]
    rw [covariance_sub_const_left (hi i), covariance_sub_const_right (hi j)]
  · rw [integral_map hc (Continuous.aestronglyMeasurable (by fun_prop))]
    simp

/-- **Kahane's inequality.** Let `X` and `Y` be Gaussian vectors with the same mean, possibly on
different probability spaces, and let `f` be `C²` with at most exponential growth of `f` and its
first two derivatives. If `∑ i, ∑ j, (cov Y - cov X) i j * ∂ᵢ∂ⱼ f ≥ 0` everywhere, then
`𝔼 f(X) ≤ 𝔼 f(Y)`. In particular this holds if `cov Y ≥ cov X` at the entries where
`∂ᵢ∂ⱼ f ≥ 0`, and `cov Y ≤ cov X` at the entries where `∂ᵢ∂ⱼ f ≤ 0`. The covariances may be
singular. -/
@[blueprint "thm:kahane"
  (title := /-- Kahane's inequality -/)
  (statement := /-- Let $X,Y$ be Gaussian vectors in $\mathbb R^I$, $I$ finite, with the same mean and covariances $\Sigma^X,\Sigma^Y$. Let $f\in C^2$, where $f,f',f''$ grow at most exponentially. If $\sum_{i,j}(\Sigma^Y_{ij}-\Sigma^X_{ij})\,\partial_i\partial_jf\ge0$ everywhere, then $\mathbb Ef(X)\le\mathbb Ef(Y)$. -/)
  (proof := /-- Centre both vectors by \cref{lem:gaussian-translate-mean} and translate $f$ by the common mean. Its growth and Hessian sign persist, so \cref{lem:kahane-centred} applies. -/)
  (latexEnv := "theorem")]
theorem HasGaussianLaw.integral_comp_le_integral_comp [DecidableEq ι] (hX : HasGaussianLaw X P)
    (hY : HasGaussianLaw Y P') (hm : ∀ i, ∫ ω, X ω i ∂P = ∫ ω, Y ω i ∂P')
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) {A b : ℝ}
    (h₀ : ∀ x, ‖f x‖ ≤ A * exp (b * ‖x‖)) (h₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ A * exp (b * ‖x‖))
    (h₂ : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ A * exp (b * ‖x‖))
    (h : ∀ x, 0 ≤ ∑ i, ∑ j, (cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P'] -
      cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P]) *
        fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1)) :
    ∫ ω, f (X ω) ∂P ≤ ∫ ω, f (Y ω) ∂P' := by
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  set m : ι → ℝ := fun i ↦ ∫ ω, X ω i ∂P
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (h₀ 0)
  obtain ⟨g₁, m₁, c₁, e₁⟩ := map_sub_mean hX (m := m) (fun _ ↦ rfl) hf.continuous
  obtain ⟨g₂, m₂, c₂, e₂⟩ := map_sub_mean hY (m := m) hm hf.continuous
  have hgr (x : ι → ℝ) : A * exp (b * ‖x + m‖) ≤ A * exp (|b| * ‖m‖) * exp (|b| * ‖x‖) := by
    rw [mul_assoc, ← exp_add]
    gcongr
    calc b * ‖x + m‖ ≤ |b| * (‖x‖ + ‖m‖) := by
          gcongr; exacts [le_abs_self b, norm_add_le x m]
      _ = _ := by ring
  have hd : fderiv ℝ (fun x ↦ f (x + m)) = fun x ↦ fderiv ℝ f (x + m) :=
    funext fun x ↦ fderiv_comp_add_right m
  have hd2 : fderiv ℝ (fderiv ℝ fun x ↦ f (x + m)) = fun x ↦ fderiv ℝ (fderiv ℝ f) (x + m) := by
    rw [hd]; exact funext fun x ↦ fderiv_comp_add_right m
  rw [← e₁, ← e₂]
  refine integral_le_integral_of_centred m₁ m₂ (hf.comp (contDiff_id.add contDiff_const))
    (fun x ↦ (h₀ _).trans (hgr x)) (fun x ↦ ?_) (fun x ↦ ?_) fun x ↦ ?_
  · rw [hd]; exact (h₁ _).trans (hgr x)
  · rw [hd2]; exact (h₂ _).trans (hgr x)
  · simp only [c₁, c₂, hd2]; exact h _

end Comparison

end ProbabilityTheory

end

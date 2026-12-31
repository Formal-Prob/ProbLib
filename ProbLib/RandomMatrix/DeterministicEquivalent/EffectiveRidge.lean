/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import ProbLib.LinearAlgebra.ToComplex
public import ProbLib.RandomMatrix.DeterministicEquivalent.RidgeScale

import Architect
import ProbLib.RandomMatrix.DeterministicEquivalent.RealData
import ProbLib.RandomMatrix.DeterministicEquivalent.TwoResolvent

/-!
# The effective regularization of ridge regression

Let `S = N⁻¹ X* X` be the sample covariance matrix of `N` observations with the second moment matrix
`Σ`, and `λ > 0`. In high dimension the regularized inverse of `S` behaves like that of `Σ` with a
larger regularization parameter:

`λ (S + λ)⁻¹ ≍ κ (Σ + κ)⁻¹`, where `κ (1 - df₁(κ) / N) = λ` and `df₁(κ) = tr Σ (Σ + κ)⁻¹`.

The number `κ = κ(λ)` is the effective regularization, and `df₁(κ)` is the number of degrees of
freedom of ridge regression with the matrix `Σ` and the parameter `κ`. All asymptotic formulas for
the risk are functions of `κ`, see `RandomMatrix.vanishInProb_ridgeRisk_sub`.

In this file the data are real or complex. The matrices have entries in a field `𝕜`, which is `ℝ` or
`ℂ`, while `λ` and `κ` are real numbers.

## Main definitions

* `RandomMatrix.degreesOfFreedom`: the trace of a power of `Σ (Σ + κ)⁻¹`.
* `RandomMatrix.effectiveRidge`: the effective regularization.
* `RandomMatrix.ridgeAsymptoticVariance`, `RandomMatrix.ridgeAsymptoticSqBias`: deterministic
  approximations of the variance and of the squared bias.

## Main statements

* `RandomMatrix.effectiveRidge_pos`, `RandomMatrix.effectiveRidge_equation`,
  `RandomMatrix.eq_effectiveRidge`: `κ` is the only positive solution of its equation.
* `RandomMatrix.le_effectiveRidge`: `κ ≥ λ`.
* `RandomMatrix.asymptoticallyEquivalentInProb_smul_inv_sampleCovariance_add`: the equivalent of
  `λ (S + λ)⁻¹`.
* `RandomMatrix.ridgeAsymptoticVariance_self`, `RandomMatrix.ridgeAsymptoticSqBias_self`: the case
  `M = Σ`.

## References

* [R. Couillet, Z. Liao, *Random Matrix Methods for Machine Learning*][couillet_liao2022]

## Tags

ridge regression, effective regularization, degrees of freedom, deterministic equivalent
-/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.L2Operator Topology

universe u v w

namespace RandomMatrix

section Definitions

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The degrees of freedom `df_k(κ) = tr (Σ (Σ + κ)⁻¹) ^ k` of ridge regression. In terms of the
eigenvalues `s` of `Σ` this is the sum of the numbers `(s / (s + κ)) ^ k`. The cases `k = 1` and
`k = 2` are used. If `Σ + κ` is not invertible, the inverse is read as `0`. -/
@[blueprint "def:degrees-of-freedom"
  (title := /-- Degrees of freedom -/)
  (statement := /-- Let $\Sigma$ be a real or complex $p\times p$ matrix, $\kappa\in\mathbb R$ and $k\in\mathbb N$. The degrees of freedom are $\mathrm{df}_k(\kappa)=\operatorname{tr}\bigl(\Sigma(\Sigma+\kappa)^{-1}\bigr)^k$. -/)]
noncomputable def degreesOfFreedom (k : ℕ) (Sig : Matrix n n 𝕜) (κ : ℝ) : 𝕜 :=
  ((Sig * (Sig + κ • (1 : Matrix n n 𝕜))⁻¹) ^ k).trace

/-- The effective regularization `κ` for the population covariance matrix `Σ`, `N` observations and
the regularization parameter `λ`: the solution `κ > 0` of `κ (1 - df₁(κ) / N) = λ`. For positive
semidefinite `Σ` and `λ > 0` there is exactly one solution, and it is at least `λ`. If there is no
solution, the value is `0`. If `N = 0` and `λ > 0`, then `κ = λ`. -/
@[blueprint "def:effective-ridge"
  (title := /-- Effective regularization -/)
  (statement := /-- Let $\Sigma$ be positive semidefinite, $N\in\mathbb N$ and $\lambda>0$. The effective regularization $\kappa(\lambda)$ is the positive solution of $\kappa\bigl(1-N^{-1}\mathrm{df}_1(\kappa)\bigr)=\lambda$, with the degrees of freedom of \cref{def:degrees-of-freedom}. -/)]
noncomputable def effectiveRidge (Sig : Matrix n n 𝕜) (N : ℕ) (lam : ℝ) : ℝ :=
  sSup {κ : ℝ | 0 < κ ∧ κ • (1 - (N : 𝕜)⁻¹ * degreesOfFreedom 1 Sig κ) = (lam : 𝕜)}

/-- The asymptotic variance of the ridge estimator, measured in the quadratic form of `M`, for noise
of variance one. It is `N⁻¹ tr (Σ R M R) / (1 - df₂(κ) / N)` with `R = (Σ + κ)⁻¹`. If `κ` is the
effective regularization, the denominator is positive, see
`RandomMatrix.one_sub_degreesOfFreedom_two_pos`. If `df₂(κ) = N` or `N = 0`, the value is `0`. -/
@[blueprint "def:ridge-asymptotic-variance"
  (title := /-- Asymptotic variance of ridge regression -/)
  (statement := /-- For $p\times p$ matrices $\Sigma,M$, $N\in\mathbb N$, $\kappa\in\mathbb R$ and $R=(\Sigma+\kappa)^{-1}$ let \[V_M(\kappa)=\frac{N^{-1}\operatorname{tr}\Sigma RMR}{1-N^{-1}\mathrm{df}_2(\kappa)},\] with the degrees of freedom of \cref{def:degrees-of-freedom}. -/)]
noncomputable def ridgeAsymptoticVariance (Sig M : Matrix n n 𝕜) (N : ℕ) (κ : ℝ) : 𝕜 :=
  (N : 𝕜)⁻¹ * (Sig * (Sig + κ • (1 : Matrix n n 𝕜))⁻¹ * M *
    (Sig + κ • (1 : Matrix n n 𝕜))⁻¹).trace / (1 - (N : 𝕜)⁻¹ * degreesOfFreedom 2 Sig κ)

/-- The asymptotic squared bias of the ridge estimator for the coefficients `β`, measured in the
quadratic form of `M`. It is `κ² β* (R M R + V R Σ R) β` with `R = (Σ + κ)⁻¹` and the asymptotic
variance `V`. -/
@[blueprint "def:ridge-asymptotic-sq-bias"
  (title := /-- Asymptotic squared bias of ridge regression -/)
  (statement := /-- For $p\times p$ matrices $\Sigma,M$, a vector $\beta$, $N\in\mathbb N$, $\kappa\in\mathbb R$ and $R=(\Sigma+\kappa)^{-1}$ let $B_M(\kappa)=\kappa^2\beta^*\bigl(RMR+V_M(\kappa)R\Sigma R\bigr)\beta$, with the number $V_M(\kappa)$ of \cref{def:ridge-asymptotic-variance}. -/)]
noncomputable def ridgeAsymptoticSqBias (Sig M : Matrix n n 𝕜) (β : n → 𝕜) (N : ℕ) (κ : ℝ) : 𝕜 :=
  κ ^ 2 • (star β ⬝ᵥ ((Sig + κ • (1 : Matrix n n 𝕜))⁻¹ * M * (Sig + κ • (1 : Matrix n n 𝕜))⁻¹ +
    ridgeAsymptoticVariance Sig M N κ •
      ((Sig + κ • (1 : Matrix n n 𝕜))⁻¹ * Sig * (Sig + κ • (1 : Matrix n n 𝕜))⁻¹)) *ᵥ β)

/-! ### Real matrices as complex matrices -/

/-- The degrees of freedom of the complex matrix. -/
@[blueprint "lem:degrees-of-freedom-complex"
  (title := /-- Degrees of freedom of the complex matrix -/)
  (statement := /-- Let $\iota$ be the embedding of $\mathbb K\in\{\mathbb R,\mathbb C\}$ into $\mathbb C$, \cref{def:to-complex}. The degrees of freedom of \cref{def:degrees-of-freedom} for $\iota(\Sigma)$ are the images under $\iota$ of those for $\Sigma$. -/)
  (proof := /-- The embedding commutes with inverses, products and traces, \cref{lem:to-complex-shift-inv}, \cref{lem:to-complex-trace}. -/)
  (latexEnv := "lemma")]
theorem degreesOfFreedom_map_toComplex (k : ℕ) (Sig : Matrix n n 𝕜) (κ : ℝ) :
    degreesOfFreedom k (Sig.map (RCLike.toComplex 𝕜)) κ =
      RCLike.toComplex 𝕜 (degreesOfFreedom k Sig κ) := by
  rw [degreesOfFreedom, degreesOfFreedom, ← trace_map_toComplex, ← map_toComplex_inv_add_smul_one,
    ← Matrix.map_mul]
  exact congrArg trace (map_pow (RCLike.toComplex 𝕜).mapMatrix _ k).symm

private theorem effectiveRidge_iff_map (Sig : Matrix n n 𝕜) (N : ℕ) (lam κ : ℝ) :
    κ • (1 - (N : ℂ)⁻¹ * degreesOfFreedom 1 (Sig.map (RCLike.toComplex 𝕜)) κ) =
        (RCLike.ofReal lam : ℂ) ↔
      κ • (1 - (N : 𝕜)⁻¹ * degreesOfFreedom 1 Sig κ) = (lam : 𝕜) := by
  rw [← (RCLike.toComplex 𝕜).injective.eq_iff, degreesOfFreedom_map_toComplex]
  simp

/-- The effective regularization for the complex matrix. -/
@[blueprint "lem:effective-ridge-complex"
  (title := /-- Effective regularization of the complex matrix -/)
  (statement := /-- Let $\iota$ be the embedding of $\mathbb K\in\{\mathbb R,\mathbb C\}$ into $\mathbb C$, \cref{def:to-complex}. The matrices $\Sigma$ and $\iota(\Sigma)$ have the same effective regularization, \cref{def:effective-ridge}. -/)
  (proof := /-- The two equations are the same, \cref{lem:degrees-of-freedom-complex}. -/)
  (latexEnv := "lemma")]
theorem effectiveRidge_map_toComplex (Sig : Matrix n n 𝕜) (N : ℕ) (lam : ℝ) :
    effectiveRidge (Sig.map (RCLike.toComplex 𝕜)) N lam = effectiveRidge Sig N lam := by
  simp only [effectiveRidge, effectiveRidge_iff_map]

/-- The asymptotic variance for the complex matrices. -/
@[blueprint "lem:ridge-asymptotic-variance-complex"
  (title := /-- Asymptotic variance of the complex matrices -/)
  (statement := /-- Let $\iota$ be the embedding of $\mathbb K\in\{\mathbb R,\mathbb C\}$ into $\mathbb C$, \cref{def:to-complex}. The asymptotic variance of \cref{def:ridge-asymptotic-variance} for $\iota(\Sigma)$ and $\iota(M)$ is the image under $\iota$ of that for $\Sigma$ and $M$. -/)
  (proof := /-- The embedding commutes with inverses, products and traces, \cref{lem:to-complex-shift-inv}, \cref{lem:to-complex-trace}, \cref{lem:degrees-of-freedom-complex}. -/)
  (latexEnv := "lemma")]
theorem ridgeAsymptoticVariance_map_toComplex (Sig M : Matrix n n 𝕜) (N : ℕ) (κ : ℝ) :
    ridgeAsymptoticVariance (Sig.map (RCLike.toComplex 𝕜)) (M.map (RCLike.toComplex 𝕜)) N κ =
      RCLike.toComplex 𝕜 (ridgeAsymptoticVariance Sig M N κ) := by
  rw [ridgeAsymptoticVariance, ridgeAsymptoticVariance, degreesOfFreedom_map_toComplex,
    ← map_toComplex_inv_add_smul_one, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
    trace_map_toComplex]
  simp

/-- The asymptotic squared bias for the complex matrices. -/
@[blueprint "lem:ridge-asymptotic-sq-bias-complex"
  (title := /-- Asymptotic squared bias of the complex matrices -/)
  (statement := /-- Let $\iota$ be the embedding of $\mathbb K\in\{\mathbb R,\mathbb C\}$ into $\mathbb C$, \cref{def:to-complex}. The asymptotic squared bias of \cref{def:ridge-asymptotic-sq-bias} for $\iota(\Sigma)$, $\iota(M)$ and $\iota(\beta)$ is the image under $\iota$ of that for $\Sigma$, $M$ and $\beta$. -/)
  (proof := /-- The embedding commutes with bilinear forms, \cref{lem:to-complex-form}. Use \cref{lem:ridge-asymptotic-variance-complex}. -/)
  (latexEnv := "lemma")]
theorem ridgeAsymptoticSqBias_map_toComplex (Sig M : Matrix n n 𝕜) (β : n → 𝕜) (N : ℕ) (κ : ℝ) :
    ridgeAsymptoticSqBias (Sig.map (RCLike.toComplex 𝕜)) (M.map (RCLike.toComplex 𝕜))
      (RCLike.toComplex 𝕜 ∘ β) N κ = RCLike.toComplex 𝕜 (ridgeAsymptoticSqBias Sig M β N κ) := by
  rw [ridgeAsymptoticSqBias, ridgeAsymptoticSqBias, ridgeAsymptoticVariance_map_toComplex,
    RCLike.toComplex_smul, ← star_dotProduct_map_toComplex_mulVec,
    ← map_toComplex_inv_add_smul_one, Matrix.map_add _ (map_add _),
    Matrix.map_smul' _ _ _ (map_mul _)]
  simp only [← Matrix.map_mul]

end Definitions

section Complex

variable {n : Type*} [Fintype n] [DecidableEq n] {Sig M : Matrix n n ℂ} {N : ℕ} {lam κ : ℝ}

private theorem isUnit_det_add (hS : Sig.PosSemidef) (hκ : 0 < κ) :
    IsUnit (Sig + κ • (1 : Matrix n n ℂ)).det := by
  exact (Matrix.isUnit_iff_isUnit_det _).1 ((PosDef.one.smul hκ).posSemidef_add hS).isUnit

/-- The two forms of the equivalent. -/
private theorem inv_add_smul_eq (hS : Sig.PosSemidef) (hκ : 0 < κ) (hlam : 0 < lam) :
    ((lam : ℂ) • 1 + ((lam / κ : ℝ) : ℂ) • Sig)⁻¹ = (κ / lam) • (Sig + κ • 1)⁻¹ := by
  refine inv_eq_left_inv ?_
  have h1 : (lam : ℂ) • 1 + ((lam / κ : ℝ) : ℂ) • Sig = (lam / κ) • (Sig + κ • 1) := by
    rw [Complex.coe_smul, Complex.coe_smul, smul_add, smul_smul, div_mul_cancel₀ _ hκ.ne', add_comm]
  rw [h1, Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul _ (isUnit_det_add hS hκ), smul_smul,
    div_mul_div_cancel₀ hlam.ne', div_self hκ.ne', one_smul]

private theorem trace_eq (hS : Sig.PosSemidef) (hκ : 0 < κ) (hlam : 0 < lam) (Q : Matrix n n ℂ) :
    ((lam / κ : ℝ) : ℂ) ^ 2 * ((N : ℂ)⁻¹ * (Sig *
      ((lam : ℂ) • 1 + ((lam / κ : ℝ) : ℂ) • Sig)⁻¹ * Q *
        ((lam : ℂ) • 1 + ((lam / κ : ℝ) : ℂ) • Sig)⁻¹).trace) =
      (N : ℂ)⁻¹ * (Sig * (Sig + κ • 1)⁻¹ * Q * (Sig + κ • 1)⁻¹).trace := by
  have h1 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have h2 : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  rw [inv_add_smul_eq hS hκ hlam]
  simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, Complex.real_smul]
  push_cast
  field_simp

private theorem isRidgeScale_iff (hS : Sig.PosSemidef) (hκ : 0 < κ) (hlam : 0 < lam) :
    IsRidgeScale ((lam : ℂ) • 1) Sig N (lam / κ) ↔
      κ • (1 - (N : ℂ)⁻¹ * degreesOfFreedom 1 Sig κ) = (RCLike.ofReal lam : ℂ) := by
  have h1 : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have h2 : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  have h3 : ((lam / κ : ℝ) : ℂ) * (1 + (N : ℂ)⁻¹ *
      (Sig * ((lam : ℂ) • 1 + ((lam / κ : ℝ) : ℂ) • Sig)⁻¹).trace) =
      lam / κ + (N : ℂ)⁻¹ * degreesOfFreedom 1 Sig κ := by
    rw [inv_add_smul_eq hS hκ hlam, degreesOfFreedom, pow_one, Matrix.mul_smul, trace_smul,
      Complex.real_smul]
    push_cast
    field_simp
  rw [RCLike.ofReal_eq_complex_ofReal, Complex.real_smul]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨div_pos hlam hκ, h3.trans ?_⟩⟩
  · have h4 := h3.symm.trans h.mul_eq_one
    rw [← eq_sub_iff_add_eq] at h4
    rw [← h4, mul_div_cancel₀ _ h1]
  · rw [← h, mul_div_cancel_left₀ _ h1, sub_add_cancel]

end Complex

section Solution

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {Sig : Matrix n n 𝕜} {N : ℕ}
  {lam κ : ℝ}

/-- The equation has exactly one positive solution. -/
private theorem setOf_eq_singleton (hS : Sig.PosSemidef) (N : ℕ) (hlam : 0 < lam) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ {κ : ℝ | 0 < κ ∧
      κ • (1 - (N : 𝕜)⁻¹ * degreesOfFreedom 1 Sig κ) = (lam : 𝕜)} = {κ₀} := by
  have hS' := hS.map_toComplex
  have hA : ((lam : ℂ) • (1 : Matrix n n ℂ)).PosDef := PosDef.one.smul (by exact_mod_cast hlam)
  obtain ⟨a, ha⟩ := exists_isRidgeScale hA hS' N
  have ha' : lam / (lam / a) = a := div_div_cancel₀ hlam.ne'
  refine ⟨lam / a, div_pos hlam ha.pos, Set.eq_singleton_iff_unique_mem.2
    ⟨⟨div_pos hlam ha.pos, ?_⟩, fun κ hκ ↦ ?_⟩⟩
  · rw [← effectiveRidge_iff_map, ← isRidgeScale_iff hS' (div_pos hlam ha.pos) hlam, ha']
    exact ha
  · have h1 := (isRidgeScale_iff hS' hκ.1 hlam).2 ((effectiveRidge_iff_map _ _ _ _).2 hκ.2)
    rw [← h1.unique ha hA hS', div_div_cancel₀ hlam.ne']

private theorem effectiveRidge_mem (hS : Sig.PosSemidef) (N : ℕ) (hlam : 0 < lam) :
    0 < effectiveRidge Sig N lam ∧ effectiveRidge Sig N lam • (1 - (N : 𝕜)⁻¹ *
      degreesOfFreedom 1 Sig (effectiveRidge Sig N lam)) = (lam : 𝕜) := by
  obtain ⟨κ₀, -, h⟩ := setOf_eq_singleton hS N hlam
  have h1 : effectiveRidge Sig N lam = κ₀ := by rw [effectiveRidge, h, csSup_singleton]
  have h2 : κ₀ ∈ ({κ₀} : Set ℝ) := rfl
  rw [← h] at h2
  rw [h1]
  exact h2

/-- The effective regularization is positive. -/
@[blueprint "lem:effective-ridge-positive"
  (title := /-- Positivity -/)
  (statement := /-- If $\Sigma$ is positive semidefinite and $\lambda>0$, then the effective regularization of \cref{def:effective-ridge} is positive. -/)
  (proof := /-- It is a solution chosen among the positive ones, \cref{thm:effective-ridge-equation}. -/)
  (latexEnv := "lemma")]
theorem effectiveRidge_pos (hS : Sig.PosSemidef) (N : ℕ) (hlam : 0 < lam) :
    0 < effectiveRidge Sig N lam :=
  (effectiveRidge_mem hS N hlam).1

/-- The effective regularization solves its equation. -/
@[blueprint "thm:effective-ridge-equation"
  (title := /-- Existence of the effective regularization -/)
  (statement := /-- If $\Sigma$ is positive semidefinite and $\lambda>0$, then the equation in \cref{def:effective-ridge} has a positive solution. -/)
  (proof := /-- With $a=\lambda/\kappa$ it is the equation of \cref{def:ridge-scale} for $(\lambda,\Sigma,N)$, since $(\lambda+a\Sigma)^{-1}=a^{-1}(\Sigma+\kappa)^{-1}$. This has a solution by \cref{thm:ridge-scale-exists}. For a real matrix apply this to the complex matrix, \cref{lem:to-complex-psd,lem:to-complex-inverse}. -/)
  (latexEnv := "theorem")]
theorem effectiveRidge_equation (hS : Sig.PosSemidef) (N : ℕ) (hlam : 0 < lam) :
    effectiveRidge Sig N lam • (1 - (N : 𝕜)⁻¹ *
      degreesOfFreedom 1 Sig (effectiveRidge Sig N lam)) = (lam : 𝕜) :=
  (effectiveRidge_mem hS N hlam).2

/-- The effective regularization is the only positive solution of its equation. -/
@[blueprint "thm:effective-ridge-unique"
  (title := /-- Uniqueness of the effective regularization -/)
  (statement := /-- If $\Sigma$ is positive semidefinite and $\lambda>0$, then the equation in \cref{def:effective-ridge} has only one positive solution. -/)
  (proof := /-- As for \cref{thm:effective-ridge-equation}, with \cref{thm:ridge-scale-unique}. -/)
  (latexEnv := "theorem")]
theorem eq_effectiveRidge (hS : Sig.PosSemidef) (hlam : 0 < lam) (hκ : 0 < κ)
    (h : κ • (1 - (N : 𝕜)⁻¹ * degreesOfFreedom 1 Sig κ) = (lam : 𝕜)) :
    κ = effectiveRidge Sig N lam := by
  obtain ⟨κ₀, -, h0⟩ := setOf_eq_singleton hS N hlam
  have h1 : κ ∈ ({κ₀} : Set ℝ) := h0 ▸ ⟨hκ, h⟩
  have h2 : effectiveRidge Sig N lam ∈ ({κ₀} : Set ℝ) := h0 ▸ effectiveRidge_mem hS N hlam
  exact h1.trans h2.symm

/-- The effective regularization is at least the regularization parameter. -/
@[blueprint "lem:effective-ridge-lower"
  (title := /-- Lower bound -/)
  (statement := /-- If $\Sigma$ is positive semidefinite and $\lambda>0$, then the effective regularization of \cref{def:effective-ridge} satisfies $\kappa(\lambda)\ge\lambda$. -/)
  (proof := /-- $\mathrm{df}_1(\kappa)\ge0$ by \cref{lem:trace-psd-mul}, so $\lambda=\kappa(1-N^{-1}\mathrm{df}_1(\kappa))\le\kappa$ by \cref{thm:effective-ridge-equation}. -/)
  (latexEnv := "lemma")]
theorem le_effectiveRidge (hS : Sig.PosSemidef) (N : ℕ) (hlam : 0 < lam) :
    lam ≤ effectiveRidge Sig N lam := by
  have hκ := effectiveRidge_pos hS N hlam
  have h1 : 0 ≤ (N : 𝕜)⁻¹ * degreesOfFreedom 1 Sig (effectiveRidge Sig N lam) := by
    rw [degreesOfFreedom, pow_one]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
      (hS.trace_mul_nonneg ((PosDef.one.smul hκ).posSemidef_add hS).inv.posSemidef)
  have h2 := congrArg RCLike.re (effectiveRidge_equation hS N hlam)
  rw [RCLike.smul_re, map_sub, RCLike.one_re, RCLike.ofReal_re] at h2
  nlinarith [mul_nonneg hκ.le (RCLike.nonneg_iff.1 h1).1]

end Solution

section Bridge

variable {n : Type*} [Fintype n] [DecidableEq n] {Sig : Matrix n n ℂ} {lam : ℝ}

/-- The solution of the scalar equation of `RandomMatrix.IsRidgeScale` for `A = λ` is the quotient
of the regularization parameter and the effective regularization. -/
-- leanbrowse: supporting = the change of variables
@[blueprint "lem:ridge-scale-effective"
  (title := /-- The two scalar equations -/)
  (statement := /-- If $\Sigma$ is positive semidefinite, $\lambda>0$ and $\kappa$ is the effective regularization, \cref{def:effective-ridge}, then $a=\lambda/\kappa$ solves the equation of \cref{def:ridge-scale} for $(\lambda,\Sigma,N)$. -/)
  (proof := /-- $(\lambda+a\Sigma)^{-1}=a^{-1}(\Sigma+\kappa)^{-1}$. Use \cref{thm:effective-ridge-equation}. -/)
  (latexEnv := "lemma")]
theorem isRidgeScale_div_effectiveRidge (hS : Sig.PosSemidef) (N : ℕ) (hlam : 0 < lam) :
    IsRidgeScale ((lam : ℂ) • 1) Sig N (lam / effectiveRidge Sig N lam) :=
  (isRidgeScale_iff hS (effectiveRidge_pos hS N hlam) hlam).2 (effectiveRidge_equation hS N hlam)

/-- The two forms of the deterministic equivalent. -/
-- leanbrowse: supporting = the change of variables
@[blueprint "lem:ridge-inverse-effective"
  (title := /-- The two forms of the equivalent -/)
  (statement := /-- In the situation of \cref{lem:ridge-scale-effective}, $\lambda(\lambda+a\Sigma)^{-1}=\kappa(\Sigma+\kappa)^{-1}$. -/)
  (proof := /-- $\lambda+a\Sigma=a(\Sigma+\kappa)$. -/)
  (latexEnv := "lemma")]
theorem smul_inv_add_div_effectiveRidge (hS : Sig.PosSemidef) (N : ℕ) (hlam : 0 < lam) :
    lam • ((lam : ℂ) • 1 + ((lam / effectiveRidge Sig N lam : ℝ) : ℂ) • Sig)⁻¹ =
      effectiveRidge Sig N lam • (Sig + effectiveRidge Sig N lam • 1)⁻¹ := by
  rw [inv_add_smul_eq hS (effectiveRidge_pos hS N hlam) hlam, smul_smul,
    mul_div_cancel₀ _ hlam.ne']

/-- The two forms of the variance factor. -/
-- leanbrowse: supporting = the change of variables
@[blueprint "lem:ridge-variance-effective"
  (title := /-- The two forms of the variance -/)
  (statement := /-- In the situation of \cref{lem:ridge-scale-effective} the number $v_M$ of \cref{def:ridge-variance} for $(\lambda,\Sigma,N,a)$ is the asymptotic variance $V_M(\kappa)$ of \cref{def:ridge-asymptotic-variance}. -/)
  (proof := /-- Insert $(\lambda+a\Sigma)^{-1}=a^{-1}(\Sigma+\kappa)^{-1}$. -/)
  (latexEnv := "lemma")]
theorem ridgeVariance_div_effectiveRidge (hS : Sig.PosSemidef) (M : Matrix n n ℂ) (N : ℕ)
    (hlam : 0 < lam) :
    ridgeVariance ((lam : ℂ) • 1) Sig M N (lam / effectiveRidge Sig N lam) =
      ridgeAsymptoticVariance Sig M N (effectiveRidge Sig N lam) := by
  have hκ := effectiveRidge_pos hS N hlam
  rw [ridgeVariance, trace_eq hS hκ hlam, trace_eq hS hκ hlam, ridgeAsymptoticVariance,
    degreesOfFreedom, pow_two (Sig * _), ← Matrix.mul_assoc]

end Bridge

section Prediction

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {Sig : Matrix n n 𝕜} {N : ℕ}
  {lam κ : ℝ}

/-- The denominator in the asymptotic formulas is positive. In particular `df₂(κ) ≠ N`. -/
@[blueprint "lem:degrees-of-freedom-two"
  (title := /-- The second degrees of freedom are less than $N$ -/)
  (statement := /-- If $\Sigma$ is positive semidefinite, $\lambda>0$ and $\kappa$ is the effective regularization, \cref{def:effective-ridge}, then $N^{-1}\mathrm{df}_2(\kappa)<1$. -/)
  (proof := /-- By \cref{lem:ridge-scale-stability,lem:ridge-scale-effective} $1-N^{-1}\mathrm{df}_2(\kappa)\ge\lambda/\kappa$. -/)
  (latexEnv := "lemma")]
theorem one_sub_degreesOfFreedom_two_pos (hS : Sig.PosSemidef) (N : ℕ) (hlam : 0 < lam) :
    0 < 1 - (N : 𝕜)⁻¹ * degreesOfFreedom 2 Sig (effectiveRidge Sig N lam) := by
  have hS' := hS.map_toComplex
  have hA : ((lam : ℂ) • (1 : Matrix n n ℂ)).PosDef := PosDef.one.smul (by exact_mod_cast hlam)
  have ha := isRidgeScale_div_effectiveRidge hS' N hlam
  have h1 := ha.le_one_sub ha hA hA hS'
  rw [← pow_two, trace_eq hS' (effectiveRidge_pos hS' N hlam) hlam, Matrix.mul_assoc _ _ (_)⁻¹,
    ← pow_two, ← degreesOfFreedom, effectiveRidge_map_toComplex, degreesOfFreedom_map_toComplex]
    at h1
  have h2 : 0 < RCLike.toComplex 𝕜
      (1 - (N : 𝕜)⁻¹ * degreesOfFreedom 2 Sig (effectiveRidge Sig N lam)) := by
    simp only [map_sub, map_one, map_mul, map_inv₀, map_natCast]
    exact (Complex.zero_lt_real.2 (div_pos hlam (effectiveRidge_pos hS N hlam))).trans_le h1
  obtain ⟨h3, h4⟩ := RCLike.pos_iff.1 h2
  exact RCLike.pos_iff.2 ⟨h3, h4⟩

/-- **The asymptotic variance of the prediction**, the case `M = Σ`: `df₂ / (N - df₂)`. Both sides
are `0` if `df₂ = N`, by the convention for division by zero. -/
@[blueprint "prop:ridge-asymptotic-variance-prediction"
  (title := /-- Variance of the prediction -/)
  (statement := /-- For $M=\Sigma$ and $N\ge1$ the asymptotic variance of \cref{def:ridge-asymptotic-variance} is $\frac{\mathrm{df}_2(\kappa)}{N-\mathrm{df}_2(\kappa)}$, with \cref{def:degrees-of-freedom}. Both sides are $0$ by convention if $\mathrm{df}_2(\kappa)=N$. -/)
  (proof := /-- The numerator is $N^{-1}\mathrm{df}_2(\kappa)$. -/)
  (latexEnv := "proposition")]
theorem ridgeAsymptoticVariance_self (Sig : Matrix n n 𝕜) (hN : N ≠ 0) (κ : ℝ) :
    ridgeAsymptoticVariance Sig Sig N κ =
      degreesOfFreedom 2 Sig κ / (N - degreesOfFreedom 2 Sig κ) := by
  have hN' : (N : 𝕜) ≠ 0 := by exact_mod_cast hN
  have h1 : (Sig * (Sig + κ • 1)⁻¹ * Sig * (Sig + κ • 1)⁻¹).trace = degreesOfFreedom 2 Sig κ := by
    rw [degreesOfFreedom, pow_two (Sig * _), ← Matrix.mul_assoc]
  rw [ridgeAsymptoticVariance, h1,
    ← mul_div_mul_left _ (N - degreesOfFreedom 2 Sig κ) (inv_ne_zero hN'), mul_sub,
    inv_mul_cancel₀ hN']

/-- **The asymptotic squared bias of the prediction**, the case `M = Σ`:
`κ² β* Σ (Σ + κ)⁻² β / (1 - df₂ / N)`. -/
@[blueprint "prop:ridge-asymptotic-sq-bias-prediction"
  (title := /-- Bias of the prediction -/)
  (statement := /-- Let $\Sigma$ be positive semidefinite, $\kappa>0$ and $\mathrm{df}_2(\kappa)\ne N$. For $M=\Sigma$ the asymptotic squared bias of \cref{def:ridge-asymptotic-sq-bias} is $\frac{\kappa^2\beta^*\Sigma(\Sigma+\kappa)^{-2}\beta}{1-N^{-1}\mathrm{df}_2(\kappa)}$, with \cref{def:degrees-of-freedom}. -/)
  (proof := /-- $\Sigma$ commutes with $(\Sigma+\kappa)^{-1}$, and $1+V_\Sigma(\kappa)=(1-N^{-1}\mathrm{df}_2(\kappa))^{-1}$. -/)
  (latexEnv := "proposition")]
theorem ridgeAsymptoticSqBias_self (hS : Sig.PosSemidef) (hκ : 0 < κ)
    (h : 1 - (N : 𝕜)⁻¹ * degreesOfFreedom 2 Sig κ ≠ 0) (β : n → 𝕜) :
    ridgeAsymptoticSqBias Sig Sig β N κ = κ ^ 2 • (star β ⬝ᵥ (Sig * (Sig + κ • 1)⁻¹ ^ 2) *ᵥ β) /
      (1 - (N : 𝕜)⁻¹ * degreesOfFreedom 2 Sig κ) := by
  have hu : IsUnit (Sig + κ • (1 : Matrix n n 𝕜)).det := by
    have h0 : ((κ : 𝕜) • (1 : Matrix n n 𝕜)).PosDef := PosDef.one.smul (by exact_mod_cast hκ)
    have h1 := (h0.posSemidef_add hS).isUnit
    rwa [← RCLike.real_smul_eq_coe_smul, Matrix.isUnit_iff_isUnit_det] at h1
  have h1 : (Sig + κ • 1)⁻¹ * Sig = Sig * (Sig + κ • 1)⁻¹ := by
    have h2 := (nonsing_inv_mul _ hu).trans (mul_nonsing_inv _ hu).symm
    rwa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, add_left_inj] at h2
  have h3 : (Sig * (Sig + κ • 1)⁻¹ * Sig * (Sig + κ • 1)⁻¹).trace = degreesOfFreedom 2 Sig κ := by
    rw [degreesOfFreedom, pow_two (Sig * _), ← Matrix.mul_assoc]
  have h4 : 1 + ridgeAsymptoticVariance Sig Sig N κ =
      (1 - (N : 𝕜)⁻¹ * degreesOfFreedom 2 Sig κ)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [ridgeAsymptoticVariance, h3, add_mul, one_mul, div_mul_cancel₀ _ h, sub_add_cancel]
  rw [ridgeAsymptoticSqBias, h1, Matrix.mul_assoc, ← pow_two]
  nth_rw 1 [← one_smul 𝕜 (Sig * (Sig + κ • 1)⁻¹ ^ 2)]
  rw [← add_smul, h4, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_comm, ← div_eq_mul_inv,
    smul_div_assoc]

end Prediction

section Equivalent

variable {ι 𝕜 : Type*} [RCLike 𝕜] {l : Filter ι} {Ω : ι → Type u} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} {m : ι → Type v} {n : ι → Type w} [∀ i, Fintype (m i)]
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {X : ∀ i, Ω i → Matrix (m i) (n i) 𝕜}
  {Sig : ∀ i, Matrix (n i) (n i) 𝕜} {K C : ℝ}

/-- **Deterministic equivalent of the regularized inverse**, for real or complex data:
`λ (S + λ)⁻¹ ≍ κ (Σ + κ)⁻¹` with the effective regularization `κ`. -/
@[blueprint "thm:effective-ridge-equivalent"
  (title := /-- The equivalent with the effective regularization -/)
  (statement := /-- Let $X_i$ be real or complex data matrices with $N_i\to\infty$ rows of length $p_i$, second moment matrices $\Sigma_i\ge0$ and a common constant, \cref{def:sample-matrix}, and $S_i=N_i^{-1}X_i^*X_i$. Let $\|\Sigma_i\|\le C$ for all $i$ and $p_i\le CN_i$ eventually, let $\lambda>0$, and let $\kappa_i$ be the effective regularization for $(\Sigma_i,N_i,\lambda)$, \cref{def:effective-ridge}. Then $\lambda(S+\lambda)^{-1}\asymp\kappa(\Sigma+\kappa)^{-1}$ in the sense of \cref{def:asymptotic-equivalent}. -/)
  (proof := /-- For complex data this is \cref{thm:generalized-ridge-equivalent} for $A=\lambda$, by \cref{lem:ridge-scale-effective,lem:ridge-inverse-effective}. The general case follows from \cref{prop:sample-matrix-to-complex,prop:asymptotic-equivalent-of-complex,prop:to-complex-norm}. -/)
  (latexEnv := "theorem")]
theorem asymptoticallyEquivalentInProb_smul_inv_sampleCovariance_add {lam : ℝ} (hlam : 0 < lam)
    (hS : ∀ i, (Sig i).PosSemidef) (hX : ∀ i, IsSampleMatrix (X i) (Sig i) K (P i))
    (hSC : ∀ i, ‖Sig i‖ ≤ C)
    (hφ : ∀ᶠ i in l, (Fintype.card (n i) : ℝ) ≤ C * Fintype.card (m i))
    (hm : Tendsto (fun i ↦ Fintype.card (m i)) l atTop) :
    AsymptoticallyEquivalentInProb P l (fun i ω ↦ lam • (sampleCovariance (X i ω) + lam • 1)⁻¹)
      fun i _ ↦ effectiveRidge (Sig i) (Fintype.card (m i)) lam •
        (Sig i + effectiveRidge (Sig i) (Fintype.card (m i)) lam • 1)⁻¹ := by
  have hS' (i) := (hS i).map_toComplex
  have hX' (i) := ((hX i).mono (le_max_left K 0)).map_toComplex (le_max_right K 0)
  have hA (i : ι) : ((lam : ℂ) • (1 : Matrix (n i) (n i) ℂ)).PosDef :=
    PosDef.one.smul (by exact_mod_cast hlam)
  have h1 := asymptoticallyEquivalentInProb_inv_sampleCovariance_add (κ := max C lam⁻¹) hS' hX'
    (fun i ↦ (l2_opNorm_map_toComplex (Sig i)).trans_le ((hSC i).trans (le_max_left _ _)))
    (hφ.mono fun i hi ↦ hi.trans (by gcongr; exact le_max_left _ _)) hm hA
    (fun i ↦ (norm_inv_smul_one_le hlam).trans (le_max_right _ _))
    fun i ↦ isRidgeScale_div_effectiveRidge (hS' i) _ hlam
  refine .of_map_toComplex ?_
  convert h1.smul (c := fun _ ↦ (lam : ℂ)) (K := lam) (fun _ ↦ by simp [abs_of_pos hlam])
    using 3 with i ω i ω
  · rw [map_toComplex_smul, map_toComplex_inv_add_smul_one, sampleCovariance_map_toComplex,
      Complex.coe_smul, Complex.coe_smul]
  · rw [map_toComplex_smul, map_toComplex_inv_add_smul_one, Complex.coe_smul lam (_)⁻¹,
      smul_inv_add_div_effectiveRidge (hS' i) _ hlam, effectiveRidge_map_toComplex]

end Equivalent

end RandomMatrix

end

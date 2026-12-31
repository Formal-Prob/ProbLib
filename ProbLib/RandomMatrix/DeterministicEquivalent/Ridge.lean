/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.DeterministicEquivalent.EffectiveRidge

import Architect
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import ProbLib.LinearAlgebra.TraceNorm
import ProbLib.RandomMatrix.DeterministicEquivalent.RealData
import ProbLib.RandomMatrix.DeterministicEquivalent.TwoResolvent

/-!
# The asymptotic risk of ridge regression

Let `y = X β + e`, where the `N` rows of `X` are independent observations with the second moment
matrix `Σ`, and the noise `e` has mean zero and uncorrelated components of variance `s²`. The ridge
estimator is `(S + λ)⁻¹ N⁻¹ X* y` with `S = N⁻¹ X* X`. Its conditional risk given `X`, measured in
the quadratic form of a matrix `M`, is an explicit function of the resolvent. If `N → ∞` and the
dimension grows at most proportionally, this risk is close to a deterministic number for every fixed
`λ > 0`: the sum of `RandomMatrix.ridgeAsymptoticSqBias` and `s²` times
`RandomMatrix.ridgeAsymptoticVariance`, at the effective regularization `κ = κ(λ)` of
`RandomMatrix.effectiveRidge`.

For `M = 1` this is the estimation risk. For `M = Σ` it is the excess prediction risk at a new
observation, and the asymptotic value is

`κ² β* Σ (Σ + κ)⁻² β / (1 - df₂ / N) + s² df₂ / (N - df₂)`, where `df₂ = tr (Σ (Σ + κ)⁻¹)²`.

This is the formula of Theorem 5 of Hastie, Montanari, Rosset and Tibshirani, which holds at finite
`N`, `p` with an error bound. Here the assumptions on the data, on `Σ` and on `p / N` are weaker,
`λ` is fixed, and there is no rate. The data are real or complex; `𝕜` is `ℝ` or `ℂ`.

## Main definitions

* `RandomMatrix.ridgeEstimator`: the ridge estimator.
* `RandomMatrix.ridgeRisk`: its conditional risk given the design.

## Main statements

* `RandomMatrix.integral_ridgeEstimator_sub`: the risk for a fixed design.
* `RandomMatrix.vanishInProb_ridgeRisk_sub`: the asymptotic risk.
* `RandomMatrix.vanishInProb_ridgeRisk_self_sub`: the asymptotic prediction risk.

## References

* [R. Couillet, Z. Liao, *Random Matrix Methods for Machine Learning*][couillet_liao2022]
* T. Hastie, A. Montanari, S. Rosset, R. J. Tibshirani, *Surprises in high-dimensional ridgeless
  least squares interpolation*, Ann. Statist. 50 (2022)

## Tags

ridge regression, bias, variance, prediction risk, deterministic equivalent
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator Topology

universe u v w

namespace RandomMatrix

section FixedDesign

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The ridge estimator `(S + λ)⁻¹ N⁻¹ X* y` with the sample covariance matrix `S = N⁻¹ X* X`. For
`λ > 0` it is the minimizer of `N⁻¹ ‖y - X b‖² + λ ‖b‖²`. If `S + λ` is not invertible or if there
are no observations, it is `0`. -/
@[blueprint "def:ridge-estimator"
  (title := /-- The ridge estimator -/)
  (statement := /-- For an $N\times p$ matrix $X$ over $\mathbb K\in\{\mathbb R,\mathbb C\}$, $\lambda\in\mathbb R$ and $y\in\mathbb K^N$ the ridge estimator is $\hat\beta=(S+\lambda)^{-1}N^{-1}X^*y$ with the sample covariance matrix $S$ of \cref{def:sample-covariance}. -/)]
noncomputable def ridgeEstimator (X : Matrix m n 𝕜) (lam : ℝ) (y : m → 𝕜) : n → 𝕜 :=
  (sampleCovariance X + lam • 1)⁻¹ *ᵥ ((Fintype.card m : 𝕜)⁻¹ • Xᴴ *ᵥ y)

/-- The risk of the ridge estimator for a fixed design `X`, coefficients `β` and noise level `s`,
measured in the quadratic form of `M`: the squared bias `λ² β* G M G β` plus the variance
`s² N⁻¹ tr(M G S G)`, where `G = (S + λ)⁻¹`. It is the expected value of `(β̂ - β)* M (β̂ - β)` if
`λ > 0`, see `RandomMatrix.integral_ridgeEstimator_sub`. The value is a real number if `M` is
positive semidefinite. -/
@[blueprint "def:ridge-risk"
  (title := /-- The risk for a fixed design -/)
  (statement := /-- Let $S=N^{-1}X^*X$ and $G=(S+\lambda)^{-1}$. The risk of the ridge estimator with respect to $M$, for the coefficients $\beta$ and the noise level $s$, is $\lambda^2\beta^*GMG\beta+s^2N^{-1}\operatorname{tr}MGSG$. -/)]
noncomputable def ridgeRisk (X : Matrix m n 𝕜) (M : Matrix n n 𝕜) (β : n → 𝕜) (lam s : ℝ) : 𝕜 :=
  lam ^ 2 • (star β ⬝ᵥ ((sampleCovariance X + lam • 1)⁻¹ * M *
    (sampleCovariance X + lam • 1)⁻¹) *ᵥ β) +
  s ^ 2 • ((Fintype.card m : 𝕜)⁻¹ * (M * (sampleCovariance X + lam • 1)⁻¹ *
    sampleCovariance X * (sampleCovariance X + lam • 1)⁻¹).trace)

private theorem isUnit_sampleCovariance_add (X : Matrix m n 𝕜) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (sampleCovariance X + lam • 1) :=
  ((PosDef.one.smul hlam).posSemidef_add (posSemidef_sampleCovariance X)).isUnit

/-- Bias and noise. -/
private theorem ridgeEstimator_sub_eq (X : Matrix m n 𝕜) {lam : ℝ} (hlam : 0 < lam) (β : n → 𝕜)
    (e : m → 𝕜) : ridgeEstimator X lam (X *ᵥ β + e) - β =
      -(lam • (sampleCovariance X + lam • 1)⁻¹ *ᵥ β) +
        ((Fintype.card m : 𝕜)⁻¹ • ((sampleCovariance X + lam • 1)⁻¹ * Xᴴ)) *ᵥ e := by
  have h1 := nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_sampleCovariance_add X hlam))
  set G := (sampleCovariance X + lam • 1)⁻¹
  have h2 : β = G *ᵥ (sampleCovariance X *ᵥ β) + lam • G *ᵥ β := by
    nth_rw 1 [← one_mulVec β, ← h1]
    rw [Matrix.mul_add, add_mulVec, Matrix.mul_smul, Matrix.mul_one, smul_mulVec, mulVec_mulVec]
  have h3 : ridgeEstimator X lam (X *ᵥ β + e) = G *ᵥ (sampleCovariance X *ᵥ β) +
      ((Fintype.card m : 𝕜)⁻¹ • (G * Xᴴ)) *ᵥ e := by
    simp only [ridgeEstimator, mulVec_add, smul_add, sampleCovariance, smul_mulVec, mulVec_smul,
      mulVec_mulVec, G]
  rw [h3]
  nth_rw 2 [h2]
  abel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem integral_const_add_add_add {k : 𝕜} {u v t : Ω → 𝕜} (hu : Integrable u P)
    (hv : Integrable v P) (ht : Integrable t P) :
    ∫ ω, (k + u ω + v ω + t ω) ∂P = k + ∫ ω, u ω ∂P + ∫ ω, v ω ∂P + ∫ ω, t ω ∂P := by
  have h1 : Integrable (fun ω ↦ k + u ω) P := (integrable_const k).add hu
  have h2 : Integrable (fun ω ↦ k + u ω + v ω) P := h1.add hv
  rw [integral_add h2 ht, integral_add h1 hv, integral_add (integrable_const k) hu]
  simp

/-- The expectation of a polynomial of degree two in white noise. -/
private theorem integral_noise [DecidableEq m] {e : Ω → m → 𝕜} {s : ℝ}
    (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0)
    (h2 : ∀ i j, ∫ ω, conj (e ω i) * e ω j ∂P = if i = j then (s : 𝕜) ^ 2 else 0)
    (k : 𝕜) (p q : m → 𝕜) (D : m → m → 𝕜) :
    ∫ ω, (k + ∑ j, p j * e ω j + ∑ i, q i * conj (e ω i) +
      ∑ i, ∑ j, D i j * (conj (e ω i) * e ω j)) ∂P = k + s ^ 2 * ∑ i, D i i := by
  have hi (i) : Integrable (fun ω ↦ e ω i) P := (he i).integrable one_le_two
  have hi' (i) : Integrable (fun ω ↦ conj (e ω i)) P := (he i).star.integrable one_le_two
  have hij (i j) : Integrable (fun ω ↦ conj (e ω i) * e ω j) P :=
    (he i).star.integrable_mul (he j)
  have h0' (i) : ∫ ω, conj (e ω i) ∂P = 0 := by rw [integral_conj, h0, map_zero]
  rw [integral_const_add_add_add (integrable_finsetSum _ fun j _ ↦ (hi j).const_mul _)
    (integrable_finsetSum _ fun i _ ↦ (hi' i).const_mul _) (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hij i j).const_mul _),
    integral_finsetSum _ fun j _ ↦ (hi j).const_mul _,
    integral_finsetSum _ fun i _ ↦ (hi' i).const_mul _,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hij i j).const_mul _]
  simp_rw [integral_finsetSum _ fun j _ ↦ (hij _ j).const_mul _]
  simp only [integral_const_mul, h0, h0', h2]
  simp [Finset.sum_mul, mul_comm]

omit [DecidableEq n] in
/-- The second moment of an affine function of white noise. -/
private theorem integral_affine [DecidableEq m] {e : Ω → m → 𝕜} {s : ℝ}
    (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0)
    (h2 : ∀ i j, ∫ ω, conj (e ω i) * e ω j ∂P = if i = j then (s : 𝕜) ^ 2 else 0)
    (M : Matrix n n 𝕜) (c : n → 𝕜) (B : Matrix n m 𝕜) :
    ∫ ω, star (c + B *ᵥ e ω) ⬝ᵥ M *ᵥ (c + B *ᵥ e ω) ∂P =
      star c ⬝ᵥ M *ᵥ c + s ^ 2 * (Bᴴ * M * B).trace := by
  have h3 (ω : Ω) : star (c + B *ᵥ e ω) ⬝ᵥ M *ᵥ (c + B *ᵥ e ω) = star c ⬝ᵥ M *ᵥ c +
      ∑ j, (star c ᵥ* (M * B)) j * e ω j + ∑ i, ((Bᴴ * M) *ᵥ c) i * conj (e ω i) +
      ∑ i, ∑ j, (Bᴴ * M * B) i j * (conj (e ω i) * e ω j) := by
    have h4 : star c ⬝ᵥ M *ᵥ (B *ᵥ e ω) = ∑ j, (star c ᵥ* (M * B)) j * e ω j := by
      rw [mulVec_mulVec, dotProduct_mulVec]
      rfl
    have h5 : star (B *ᵥ e ω) ⬝ᵥ M *ᵥ c = ∑ i, ((Bᴴ * M) *ᵥ c) i * conj (e ω i) := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, dotProduct_comm]
      rfl
    have h6 : star (B *ᵥ e ω) ⬝ᵥ M *ᵥ (B *ᵥ e ω) =
        ∑ i, ∑ j, (Bᴴ * M * B) i j * (conj (e ω i) * e ω j) := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
      simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, RCLike.star_def,
        Matrix.mul_assoc]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [star_add, add_dotProduct, mulVec_add, dotProduct_add, dotProduct_add, h4, h5, h6]
    ring
  simp_rw [h3]
  exact integral_noise he h0 h2 _ _ _ fun i j ↦ (Bᴴ * M * B) i j

/-- **The risk of the ridge estimator for a fixed design.** The components of the noise only have to
be uncorrelated. -/
@[blueprint "thm:ridge-risk-fixed"
  (title := /-- Risk for a fixed design -/)
  (statement := /-- Let $X$ be deterministic, $\lambda>0$, and let the noise $e$ have square integrable components with mean zero and $\mathbb E\,\overline{e_i}e_j=s^2\delta_{ij}$. Let $\hat\beta$ be the ridge estimator, \cref{def:ridge-estimator}, for $y=X\beta+e$. Then $\mathbb E(\hat\beta-\beta)^*M(\hat\beta-\beta)$ is the risk of \cref{def:ridge-risk}. -/)
  (proof := /-- $\hat\beta-\beta=-\lambda G\beta+N^{-1}GX^*e$. The mixed terms vanish, and the noise contributes $s^2N^{-2}\operatorname{tr}XGMGX^*$. -/)
  (latexEnv := "theorem")]
theorem integral_ridgeEstimator_sub [DecidableEq m] (X : Matrix m n 𝕜) {lam : ℝ} (hlam : 0 < lam)
    (β : n → 𝕜) (M : Matrix n n 𝕜) {e : Ω → m → 𝕜} {s : ℝ}
    (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 P) (h0 : ∀ i, ∫ ω, e ω i ∂P = 0)
    (h2 : ∀ i j, ∫ ω, conj (e ω i) * e ω j ∂P = if i = j then (s : 𝕜) ^ 2 else 0) :
    ∫ ω, star (ridgeEstimator X lam (X *ᵥ β + e ω) - β) ⬝ᵥ M *ᵥ
      (ridgeEstimator X lam (X *ᵥ β + e ω) - β) ∂P = ridgeRisk X M β lam s := by
  simp_rw [ridgeEstimator_sub_eq X hlam]
  rw [integral_affine he h0 h2]
  have hG : ((sampleCovariance X + lam • 1)⁻¹).IsHermitian :=
    ((PosDef.one.smul hlam).posSemidef_add (posSemidef_sampleCovariance X)).inv.isHermitian
  rw [ridgeRisk]
  set G := (sampleCovariance X + lam • 1)⁻¹
  congr 1
  · simp only [star_neg, star_smul, neg_dotProduct, smul_dotProduct, mulVec_neg, mulVec_smul,
      dotProduct_neg, dotProduct_smul, star_trivial]
    rw [star_mulVec, hG.eq, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
      smul_neg, neg_neg, smul_smul, pow_two]
  · have h1 : ((Fintype.card m : 𝕜)⁻¹ • (G * Xᴴ))ᴴ * M * ((Fintype.card m : 𝕜)⁻¹ • (G * Xᴴ)) =
        ((Fintype.card m : 𝕜)⁻¹ * (Fintype.card m : 𝕜)⁻¹) • (X * (G * M * G * Xᴴ)) := by
      simp only [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, hG.eq,
        star_inv₀, star_natCast, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    have h2 : (M * G * sampleCovariance X * G).trace =
        (Fintype.card m : 𝕜)⁻¹ * (X * (G * M * G * Xᴴ)).trace := by
      rw [trace_mul_comm, trace_mul_comm X]
      simp only [sampleCovariance, Matrix.mul_smul, trace_smul, smul_eq_mul, Matrix.mul_assoc]
    rw [h1, trace_smul, h2, smul_eq_mul, RCLike.real_smul_eq_coe_mul]
    push_cast
    ring

/-- The risk of the complex data. -/
private theorem ridgeRisk_map_toComplex (X : Matrix m n 𝕜) (M : Matrix n n 𝕜) (β : n → 𝕜)
    (lam s : ℝ) : ridgeRisk (X.map (RCLike.toComplex 𝕜)) (M.map (RCLike.toComplex 𝕜))
      (RCLike.toComplex 𝕜 ∘ β) lam s = RCLike.toComplex 𝕜 (ridgeRisk X M β lam s) := by
  rw [ridgeRisk, ridgeRisk, sampleCovariance_map_toComplex, ← map_toComplex_inv_add_smul_one]
  simp only [← Matrix.map_mul, star_dotProduct_map_toComplex_mulVec, trace_map_toComplex, map_add,
    map_mul, map_inv₀, map_natCast, RCLike.toComplex_smul]

end FixedDesign

section Asymptotics

/-- The variance in terms of traces. -/
private theorem ridgeVariance_eq {n : Type*} [Fintype n] [DecidableEq n] {Sig M : Matrix n n ℂ}
    {N : ℕ} {a lam : ℝ} (hlam : 0 < lam) (hS : Sig.PosSemidef)
    (ha : IsRidgeScale ((lam : ℂ) • 1) Sig N a) {G : Matrix n n ℂ}
    (hG : G = ((lam : ℂ) • 1 + (a : ℂ) • Sig)⁻¹) :
    (N : ℂ)⁻¹ * (M * G).trace - lam * ((N : ℂ)⁻¹ * (G * M * G +
      ridgeVariance ((lam : ℂ) • 1) Sig M N a • (G * Sig * G)).trace) =
      ridgeVariance ((lam : ℂ) • 1) Sig M N a := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.pos.ne'
  have hA : ((lam : ℂ) • (1 : Matrix n n ℂ)).PosDef := PosDef.one.smul (by exact_mod_cast hlam)
  have h1 := ha.le_one_sub ha hA hA hS
  rw [← hG, ← pow_two] at h1
  have hne : 1 - (a : ℂ) ^ 2 * ((N : ℂ)⁻¹ * (Sig * G * Sig * G).trace) ≠ 0 := fun h0 ↦ by
    rw [h0] at h1
    exact (Complex.zero_lt_real.2 ha.pos).not_ge h1
  have hu : IsUnit ((lam : ℂ) • 1 + (a : ℂ) • Sig) :=
    (hA.add_posSemidef (hS.smul (by exact_mod_cast ha.pos.le))).isUnit
  have h2 : G * ((lam : ℂ) • 1 + (a : ℂ) • Sig) = 1 := by
    rw [hG, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)]
  have h3 (Q : Matrix n n ℂ) : lam * (G * Q * G).trace + a * (Sig * G * Q * G).trace =
      (Q * G).trace := by
    have h4 : (G * Q * G * ((lam : ℂ) • 1 + (a : ℂ) • Sig)).trace = (G * Q).trace := by
      rw [Matrix.mul_assoc, h2, Matrix.mul_one]
    rw [trace_mul_comm Q G, ← h4, Matrix.mul_add, trace_add, Matrix.mul_smul, Matrix.mul_smul,
      trace_smul, trace_smul, Matrix.mul_one, trace_mul_comm _ Sig]
    simp only [smul_eq_mul, Matrix.mul_assoc]
  have h5 := ha.mul_eq_one
  rw [← hG] at h5
  have h6 : ridgeVariance ((lam : ℂ) • 1) Sig M N a *
      (1 - (a : ℂ) ^ 2 * ((N : ℂ)⁻¹ * (Sig * G * Sig * G).trace)) =
      (a : ℂ) ^ 2 * ((N : ℂ)⁻¹ * (Sig * G * M * G).trace) := by
    rw [ridgeVariance, ← hG, div_mul_cancel₀ _ hne]
  rw [trace_add, trace_smul, smul_eq_mul]
  refine mul_left_cancel₀ ha0 ?_
  set v := ridgeVariance ((lam : ℂ) • 1) Sig M N a
  linear_combination (-(a : ℂ) * (N : ℂ)⁻¹) * h3 M - a * v * (N : ℂ)⁻¹ * h3 Sig - v * h5 - h6

/-- The risk is a linear function of `G` and `G M G`. -/
private theorem ridgeRisk_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (X : Matrix m n ℂ) (M : Matrix n n ℂ) (β : n → ℂ) {lam : ℝ} (hlam : 0 < lam) (s : ℝ)
    {G : Matrix n n ℂ} (hG : G = (sampleCovariance X + (lam : ℂ) • 1)⁻¹) :
    ridgeRisk X M β lam s = (lam : ℂ) ^ 2 * (star β ⬝ᵥ (G * M * G) *ᵥ β) +
      (s : ℂ) ^ 2 * ((Fintype.card m : ℂ)⁻¹ * (M * G).trace -
        lam * ((Fintype.card m : ℂ)⁻¹ * (G * M * G).trace)) := by
  rw [Complex.coe_smul] at hG
  have h1 : G * sampleCovariance X = 1 - (lam : ℂ) • G := by
    rw [eq_sub_iff_add_eq, ← nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_sampleCovariance_add X hlam)), ← hG,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Complex.coe_smul]
  have h2 : (M * G * sampleCovariance X * G).trace =
      (M * G).trace - lam * (G * M * G).trace := by
    rw [Matrix.mul_assoc M G, h1, Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc G M G,
      trace_mul_comm G]
  rw [ridgeRisk, ← hG, h2, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

/-- Traces normalized by the sample size. -/
private theorem traceNormLE_inv_smul {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ} {κ : ℝ}
    (hκ : 0 ≤ κ) (hN : (Fintype.card n : ℝ) ≤ κ * N) {M : Matrix n n ℂ} (hM : ‖M‖ ≤ κ) :
    ((N : ℂ)⁻¹ • M).TraceNormLE (κ * κ) := by
  refine ((traceNormLE_card_mul M).smul _).mono ?_
  rw [norm_inv, Complex.norm_natCast]
  rcases N.eq_zero_or_pos with rfl | hN0
  · simpa using mul_nonneg hκ hκ
  · rw [inv_mul_le_iff₀ (by exact_mod_cast hN0)]
    calc _ ≤ κ * N * κ := by gcongr
      _ = _ := by ring

/-- The asymptotic risk in terms of the solution `a` of the scalar equation, for complex data. -/
private theorem vanishInProb_ridgeRisk_sub_aux {ι : Type*} {l : Filter ι} {Ω : ι → Type u}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} {m : ι → Type v} {n : ι → Type w}
    [∀ i, Fintype (m i)] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    {X : ∀ i, Ω i → Matrix (m i) (n i) ℂ} {Sig M : ∀ i, Matrix (n i) (n i) ℂ} {a : ι → ℝ}
    {K κ lam s b : ℝ} (hlam : 0 < lam) (hκ : lam⁻¹ ≤ κ) (hκ1 : 1 ≤ κ)
    (hS : ∀ i, (Sig i).PosSemidef) (hX : ∀ i, IsSampleMatrix (X i) (Sig i) K (P i))
    (hSκ : ∀ i, ‖Sig i‖ ≤ κ) (hφ : ∀ᶠ i in l, (Fintype.card (n i) : ℝ) ≤ κ * Fintype.card (m i))
    (hm : Tendsto (fun i ↦ Fintype.card (m i)) l atTop)
    (ha : ∀ i, IsRidgeScale ((lam : ℂ) • 1) (Sig i) (Fintype.card (m i)) (a i))
    (hM : ∀ i, (M i).PosSemidef) (hMκ : ∀ i, ‖M i‖ ≤ κ) {β : ∀ i, EuclideanSpace ℂ (n i)}
    (hβ : ∀ i, ‖β i‖ ≤ b) :
    VanishInProb P l fun i ω ↦ ridgeRisk (X i ω) (M i) (β i) lam s -
      ((lam : ℂ) ^ 2 * (star ⇑(β i) ⬝ᵥ
        (((lam : ℂ) • 1 + (a i : ℂ) • Sig i)⁻¹ * M i * ((lam : ℂ) • 1 + (a i : ℂ) • Sig i)⁻¹ +
          ridgeVariance ((lam : ℂ) • 1) (Sig i) (M i) (Fintype.card (m i)) (a i) •
            (((lam : ℂ) • 1 + (a i : ℂ) • Sig i)⁻¹ * Sig i *
              ((lam : ℂ) • 1 + (a i : ℂ) • Sig i)⁻¹)) *ᵥ ⇑(β i)) +
      (s : ℂ) ^ 2 * ridgeVariance ((lam : ℂ) • 1) (Sig i) (M i) (Fintype.card (m i)) (a i)) := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ1
  have hA (i : ι) : ((lam : ℂ) • (1 : Matrix (n i) (n i) ℂ)).PosDef :=
    PosDef.one.smul (by exact_mod_cast hlam)
  have hAκ (i : ι) := (norm_inv_smul_one_le (n := n i) hlam).trans hκ
  have h1 := asymptoticallyEquivalentInProb_inv_sampleCovariance_add hS hX hSκ hφ hm hA hAκ ha
  have h2 := asymptoticallyEquivalentInProb_inv_mul_mul_inv hS hX hSκ hφ hm hA hAκ ha hM hMκ
  have h3 := (h2.quadForm hβ).const_mul ((lam : ℂ) ^ 2)
  -- the traces are taken over the indices for which the dimensions are comparable
  have h4 : VanishInProb P l fun i ω ↦ (((Fintype.card (m i) : ℂ)⁻¹ • M i) *
      ((sampleCovariance (X i ω) + (lam : ℂ) • 1)⁻¹ -
        ((lam : ℂ) • 1 + (a i : ℂ) • Sig i)⁻¹)).trace :=
    h1.trace_mul_of_eventually (hφ.mono fun i hi ↦ traceNormLE_inv_smul hκ0 hi (hMκ i))
  have h5 := h2.trace_mul_of_eventually (C := fun i ↦ (Fintype.card (m i) : ℂ)⁻¹ • 1)
    (hφ.mono fun i hi ↦ traceNormLE_inv_smul hκ0 hi
      ((CStarRing.norm_le_one_of_mem_unitary (one_mem _)).trans hκ1))
  refine (h3.add ((h4.sub (h5.const_mul (lam : ℂ))).const_mul ((s : ℂ) ^ 2))).mono
    (.of_forall fun i ↦ .of_forall fun ω ↦ le_of_eq (congrArg norm ?_))
  have h6 := ridgeVariance_eq (M := M i) hlam (hS i) (ha i) rfl
  rw [ridgeRisk_eq (X i ω) (M i) (β i) hlam s rfl]
  simp only [Matrix.smul_mul, trace_smul, Matrix.mul_sub, trace_sub, Matrix.one_mul, smul_eq_mul,
    sub_mulVec, dotProduct_sub]
  linear_combination (s : ℂ) ^ 2 * h6

/-- The two forms of the asymptotic risk. -/
private theorem asymptoticRisk_eq {n : Type*} [Fintype n] [DecidableEq n] {Sig : Matrix n n ℂ}
    (hS : Sig.PosSemidef) (M : Matrix n n ℂ) (β : n → ℂ) (N : ℕ) {lam : ℝ} (hlam : 0 < lam) (s : ℝ)
    {G : Matrix n n ℂ} {v : ℂ}
    (hG : G = ((lam : ℂ) • 1 + ((lam / effectiveRidge Sig N lam : ℝ) : ℂ) • Sig)⁻¹)
    (hv : v = ridgeVariance ((lam : ℂ) • 1) Sig M N (lam / effectiveRidge Sig N lam)) :
    (lam : ℂ) ^ 2 * (star β ⬝ᵥ (G * M * G + v • (G * Sig * G)) *ᵥ β) + (s : ℂ) ^ 2 * v =
      ridgeAsymptoticSqBias Sig M β N (effectiveRidge Sig N lam) +
        s ^ 2 • ridgeAsymptoticVariance Sig M N (effectiveRidge Sig N lam) := by
  rw [ridgeVariance_div_effectiveRidge hS M N hlam] at hv
  have h1 := smul_inv_add_div_effectiveRidge hS N hlam
  rw [← hG] at h1
  have h2 (Q : Matrix n n ℂ) : lam ^ 2 • (G * Q * G) = (lam • G) * Q * (lam • G) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  have h3 (κ : ℝ) (R Q : Matrix n n ℂ) : (κ • R) * Q * (κ • R) = κ ^ 2 • (R * Q * R) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]
  have h4 : lam ^ 2 • (G * M * G + v • (G * Sig * G)) = effectiveRidge Sig N lam ^ 2 •
      ((Sig + effectiveRidge Sig N lam • 1)⁻¹ * M * (Sig + effectiveRidge Sig N lam • 1)⁻¹ +
        v • ((Sig + effectiveRidge Sig N lam • 1)⁻¹ * Sig *
          (Sig + effectiveRidge Sig N lam • 1)⁻¹)) := by
    rw [smul_add, smul_comm _ v, h2, h2, h1, h3, h3, smul_add, smul_comm _ v]
  rw [ridgeAsymptoticSqBias, ← hv, ← dotProduct_smul, ← smul_mulVec, ← h4, smul_mulVec,
    dotProduct_smul, Complex.real_smul, Complex.real_smul]
  push_cast
  rfl

variable {ι 𝕜 : Type*} [RCLike 𝕜] {l : Filter ι} {Ω : ι → Type u} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} {m : ι → Type v} {n : ι → Type w} [∀ i, Fintype (m i)]
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {X : ∀ i, Ω i → Matrix (m i) (n i) 𝕜}
  {Sig M : ∀ i, Matrix (n i) (n i) 𝕜} {K C : ℝ}

/-- **The asymptotic risk of ridge regression**, for real or complex data. For fixed `λ > 0` the
conditional risk given the design is close in probability to the sum of the asymptotic squared bias
and `s²` times the asymptotic variance, at the effective regularization. Neither the population
covariance matrix nor the coefficients have to converge. -/
@[blueprint "thm:ridge-risk"
  (title := /-- Asymptotic risk of ridge regression -/)
  (statement := /-- Let $X_i$ be real or complex data matrices with $N_i\to\infty$ rows of length $p_i$, $p_i\le CN_i$ eventually, second moment matrices $\Sigma_i\ge0$ and a common constant, \cref{def:sample-matrix}. Let $\lambda>0$, let $M_i$ be positive semidefinite, $\|\Sigma_i\|,\|M_i\|\le C$ and $\|\beta_i\|\le b$. Let $\kappa_i$ be the effective regularization for $(\Sigma_i,N_i,\lambda)$, \cref{def:effective-ridge}. The difference of the risk of \cref{def:ridge-risk} and $B_M(\kappa)+s^2V_M(\kappa)$ tends to zero in probability, \cref{def:vanish-in-prob}, with the asymptotic bias and variance of \cref{def:ridge-asymptotic-sq-bias,def:ridge-asymptotic-variance}. -/)
  (proof := /-- By \cref{prop:sample-matrix-to-complex,prop:to-complex-norm,lem:to-complex-psd} we may assume that the data are complex. The variance is $s^2N^{-1}(\operatorname{tr}MG-\lambda\operatorname{tr}GMG)$ with $G=(S+\lambda)^{-1}$. Apply \cref{thm:generalized-ridge-equivalent,thm:two-resolvent} with the test matrices $\beta\beta^*$, $N^{-1}M$ and $N^{-1}$, \cref{cor:asymptotic-equivalent-quadratic,lem:asymptotic-equivalent-eventual-test}. With $a=\lambda/\kappa$ and $\bar G=(\lambda+a\Sigma)^{-1}$ the scalar equation gives $N^{-1}(\operatorname{tr}M\bar G-\lambda\operatorname{tr}(\bar GM\bar G+v_M\bar G\Sigma\bar G))=v_M$. Change the variables by \cref{lem:ridge-scale-effective,lem:ridge-inverse-effective,lem:ridge-variance-effective}. -/)
  (latexEnv := "theorem")]
theorem vanishInProb_ridgeRisk_sub {lam s b : ℝ} (hlam : 0 < lam)
    (hS : ∀ i, (Sig i).PosSemidef) (hX : ∀ i, IsSampleMatrix (X i) (Sig i) K (P i))
    (hSC : ∀ i, ‖Sig i‖ ≤ C) (hφ : ∀ᶠ i in l, (Fintype.card (n i) : ℝ) ≤ C * Fintype.card (m i))
    (hm : Tendsto (fun i ↦ Fintype.card (m i)) l atTop) (hM : ∀ i, (M i).PosSemidef)
    (hMC : ∀ i, ‖M i‖ ≤ C) {β : ∀ i, EuclideanSpace 𝕜 (n i)} (hβ : ∀ i, ‖β i‖ ≤ b) :
    VanishInProb P l fun i ω ↦ ridgeRisk (X i ω) (M i) (β i) lam s -
      (ridgeAsymptoticSqBias (Sig i) (M i) (β i) (Fintype.card (m i))
          (effectiveRidge (Sig i) (Fintype.card (m i)) lam) +
        s ^ 2 • ridgeAsymptoticVariance (Sig i) (M i) (Fintype.card (m i))
          (effectiveRidge (Sig i) (Fintype.card (m i)) lam)) := by
  set κ := max C (max lam⁻¹ 1)
  have hCκ : C ≤ κ := le_max_left _ _
  have hS' (i) := (hS i).map_toComplex
  have h1 := vanishInProb_ridgeRisk_sub_aux (κ := κ) (s := s) (b := b) hlam
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) hS'
    (fun i ↦ ((hX i).mono (le_max_left K 0)).map_toComplex (le_max_right K 0))
    (fun i ↦ (l2_opNorm_map_toComplex (Sig i)).trans_le ((hSC i).trans hCκ))
    (hφ.mono fun i hi ↦ hi.trans (by gcongr)) hm
    (fun i ↦ isRidgeScale_div_effectiveRidge (hS' i) _ hlam) (fun i ↦ (hM i).map_toComplex)
    (fun i ↦ (l2_opNorm_map_toComplex (M i)).trans_le ((hMC i).trans hCκ))
    (β := fun i ↦ WithLp.toLp 2 (RCLike.toComplex 𝕜 ∘ ⇑(β i)))
    fun i ↦ (norm_toLp_toComplex_comp (β i)).trans_le (hβ i)
  refine h1.mono (.of_forall fun i ↦ .of_forall fun ω ↦ le_of_eq ?_)
  rw [asymptoticRisk_eq (hS' i) _ _ _ hlam s rfl rfl, ridgeRisk_map_toComplex,
    effectiveRidge_map_toComplex, ridgeAsymptoticSqBias_map_toComplex,
    ridgeAsymptoticVariance_map_toComplex, ← RCLike.toComplex_smul, ← map_add, ← map_sub,
    RCLike.norm_toComplex]

/-- **The asymptotic prediction risk of ridge regression**, for real or complex data. The excess
risk at a new observation is close in probability to
`κ² β* Σ (Σ + κ)⁻² β / (1 - df₂ / N) + s² df₂ / (N - df₂)`. -/
@[blueprint "cor:ridge-prediction-risk"
  (title := /-- Asymptotic prediction risk -/)
  (statement := /-- In the situation of \cref{thm:ridge-risk} the difference of the risk of \cref{def:ridge-risk} for $M=\Sigma$ and \[\frac{\kappa^2\beta^*\Sigma(\Sigma+\kappa)^{-2}\beta}{1-N^{-1}\mathrm{df}_2(\kappa)}+s^2\,\frac{\mathrm{df}_2(\kappa)}{N-\mathrm{df}_2(\kappa)}\] tends to zero in probability, \cref{def:vanish-in-prob}, with the degrees of freedom of \cref{def:degrees-of-freedom}. -/)
  (proof := /-- \Cref{thm:ridge-risk,prop:ridge-asymptotic-sq-bias-prediction,prop:ridge-asymptotic-variance-prediction}, with \cref{lem:degrees-of-freedom-two}. -/)
  (latexEnv := "corollary")]
theorem vanishInProb_ridgeRisk_self_sub {lam s b : ℝ} (hlam : 0 < lam)
    (hS : ∀ i, (Sig i).PosSemidef) (hX : ∀ i, IsSampleMatrix (X i) (Sig i) K (P i))
    (hSC : ∀ i, ‖Sig i‖ ≤ C) (hφ : ∀ᶠ i in l, (Fintype.card (n i) : ℝ) ≤ C * Fintype.card (m i))
    (hm : Tendsto (fun i ↦ Fintype.card (m i)) l atTop) {β : ∀ i, EuclideanSpace 𝕜 (n i)}
    (hβ : ∀ i, ‖β i‖ ≤ b) {κ : ι → ℝ}
    (hκ : ∀ i, κ i = effectiveRidge (Sig i) (Fintype.card (m i)) lam) :
    VanishInProb P l fun i ω ↦ ridgeRisk (X i ω) (Sig i) (β i) lam s -
      (κ i ^ 2 • (star ⇑(β i) ⬝ᵥ (Sig i * (Sig i + κ i • 1)⁻¹ ^ 2) *ᵥ ⇑(β i)) /
          (1 - (Fintype.card (m i) : 𝕜)⁻¹ * degreesOfFreedom 2 (Sig i) (κ i)) +
        s ^ 2 • (degreesOfFreedom 2 (Sig i) (κ i) /
          (Fintype.card (m i) - degreesOfFreedom 2 (Sig i) (κ i)))) := by
  refine (vanishInProb_ridgeRisk_sub (s := s) hlam hS hX hSC hφ hm hS hSC hβ).mono ?_
  filter_upwards [hm.eventually_ne_atTop 0] with i hi
  refine .of_forall fun ω ↦ le_of_eq ?_
  rw [← hκ i, ridgeAsymptoticVariance_self _ hi, ridgeAsymptoticSqBias_self (hS i)
    (hκ i ▸ effectiveRidge_pos (hS i) _ hlam)
    (hκ i ▸ (one_sub_degreesOfFreedom_two_pos (hS i) _ hlam).ne')]

end Asymptotics

end RandomMatrix

end

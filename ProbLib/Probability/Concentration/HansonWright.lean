/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Moments.SubGaussian

import Architect
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import ProbLib.LinearAlgebra.OperatorNorm
import ProbLib.Probability.Concentration.Freezing
import ProbLib.Probability.Concentration.QuadraticMoment
import ProbLib.Probability.Concentration.SubExponential

/-!
# The Hanson–Wright inequality

Let `X` be a vector of independent sub-Gaussian real random variables with common variance proxy
`K`, and let `A` be a real square matrix. The quadratic form `X ⬝ᵥ A *ᵥ X` differs from its
expectation by at least `t` with probability at most
`2 * exp (-c * min (t ^ 2 / (K ^ 2 * ‖A‖_F ^ 2)) (t / (K * ‖A‖)))`, where `c = 1 / 5600` and `t ≥ 0`.

The off-diagonal part is four times the average over subsets `S` of the sum of terms
with first index in `S` and second index outside `S`.

## Main statements

* `ProbabilityTheory.iIndepFun.lintegral_exp_quadraticForm_sub_le`: exponential moments.
* `ProbabilityTheory.iIndepFun.measureReal_le_abs_quadraticForm_sub_le`: the inequality.

## References

* [M. Rudelson, R. Vershynin, *Hanson–Wright inequality and sub-Gaussian concentration*]
  [rudelson_vershynin2013]
* [R. Vershynin, *High-Dimensional Probability*][vershynin2018], §6.2

## Sources

Adapted from TauCeti, commit 5d07c80, files `HansonWright.lean` and
`SubGaussian/ExponentialMoments.lean` in `TauCeti/Probability/Moments/`; modified by the ProbLib
contributors. This concerns the comparison with Gaussian vectors and the form of the statements. The
off-diagonal part is treated differently here. The diagonal part uses
`ProbLib/Probability/Concentration/SubExponential.lean`.
-/

public section

open Finset MeasureTheory Real
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Gaussian vectors -/

/-- The exponential moment of the square of a standard Gaussian variable. -/
@[blueprint "lem:hw-normal-square"
  (title := /-- Small Gaussian square moments -/)
  (statement := /-- For a standard normal $g$ and $0\le d\le1/4$, $e^{dg^2}$ is integrable with expectation at most $e^{2d}$. -/)
  (proof := /-- Use \cref{lem:subgaussian-square-integrable,thm:subgaussian-square-moment} and $(1-2d)e^{4d}\ge(1-2d)(1+4d)\ge1$. -/)
  (latexEnv := "lemma")]
private lemma integral_exp_mul_sq_gaussianReal_le {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 4) :
    Integrable (fun x ↦ exp (d * x ^ 2)) (gaussianReal 0 1) ∧
      ∫ x, exp (d * x ^ 2) ∂gaussianReal 0 1 ≤ exp (2 * d) := by
  have h : HasSubgaussianMGF (fun x ↦ x) 1 (gaussianReal 0 1) :=
    ⟨integrable_exp_mul_gaussianReal, fun t ↦ by simp [mgf_fun_id_gaussianReal]⟩
  have hd' : 2 * ((1 : ℝ≥0) : ℝ) * d < 1 := by push_cast; linarith
  refine ⟨h.integrable_exp_mul_sq hd', (h.integral_exp_mul_sq_le hd0 hd').trans ?_⟩
  rw [NNReal.coe_one, mul_one, ← sqrt_inv, sqrt_le_left (exp_pos _).le, ← exp_natCast_mul,
    inv_le_iff_one_le_mul₀ (by linarith)]
  have h3 := add_one_le_exp ((2 : ℕ) * (2 * d))
  push_cast at h3 ⊢
  nlinarith

variable {γ ι : Type*} [Fintype γ] [Fintype ι]

/-- The Laplace transform of a standard Gaussian vector. -/
@[blueprint "lem:hw-gaussian-laplace"
  (title := /-- Gaussian Laplace transform -/)
  (statement := /-- For a standard Gaussian vector $g$ and fixed $w$, $\mathbb Ee^{g\cdot w}=e^{\|w\|^2/2}$. -/)
  (proof := /-- Factor the exponential and integrate each coordinate. -/)
  (latexEnv := "lemma")]
private lemma lintegral_exp_sum_mul_pi (w : γ → ℝ) :
    ∫⁻ g, ENNReal.ofReal (exp (∑ l, g l * w l)) ∂Measure.pi (fun _ : γ ↦ gaussianReal 0 1) =
      ENNReal.ofReal (exp ((∑ l, w l ^ 2) / 2)) := by
  have h1 (l : γ) : Integrable (fun x ↦ exp (x * w l)) (gaussianReal 0 1) := by
    simpa only [mul_comm] using integrable_exp_mul_gaussianReal (w l)
  simp only [exp_sum]
  rw [← ofReal_integral_eq_lintegral_ofReal (.fintype_prod h1)
      (.of_forall fun g ↦ prod_nonneg fun l _ ↦ (exp_pos _).le),
    integral_fintype_prod_eq_prod (f := fun l x ↦ exp (x * w l)), sum_div, exp_sum]
  congr 2
  ext l
  have h2 := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (w l)
  simp only [mgf, mul_comm (w l)] at h2
  simp [h2]

/-- The exponential moment of `‖N g‖ ^ 2` for a standard Gaussian vector `g`. The law of `g` is
invariant under rotations, which reduces the claim to one variable in an eigenbasis of `Nᵀ N`. -/
@[blueprint "lem:hw-gaussian-image"
  (title := /-- Squared norm of a Gaussian image -/)
  (statement := /-- For standard Gaussian $g$, real $N$, $t\ge0$ and $t\|N\|^2\le1/4$, $\mathbb Ee^{t\|Ng\|^2}\le e^{2t\|N\|_F^2}$. -/)
  (proof := /-- Rotate to an eigenbasis of $N^{\mathsf T}N$. Apply \cref{lem:hw-normal-square} to each eigenvalue times $t$ and sum the eigenvalues by the trace. -/)
  (latexEnv := "lemma")]
private lemma lintegral_exp_norm_sq_mulVec_pi_le [DecidableEq γ]
    (N : Matrix ι γ ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t * ‖N‖ ^ 2 ≤ 1 / 4) :
    ∫⁻ g, ENNReal.ofReal (exp (t * ∑ i, (∑ l, N i l * g l) ^ 2))
        ∂Measure.pi (fun _ : γ ↦ gaussianReal 0 1) ≤
      ENNReal.ofReal (exp (2 * t * ∑ i, ∑ l, N i l ^ 2)) := by
  classical
  have hH : (Nᵀ * N).IsHermitian := by
    simpa using Matrix.isHermitian_conjTranspose_mul_self N
  let b := hH.eigenvectorBasis
  let d := hH.eigenvalues
  let Φ : EuclideanSpace ℝ γ → ℝ := fun x ↦ ∑ i, ((N *ᵥ x.ofLp) i) ^ 2
  have hΦ (x : EuclideanSpace ℝ γ) : Φ x = x.ofLp ⬝ᵥ (Nᵀ * N) *ᵥ x.ofLp := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [Φ, dotProduct, sq]
  have hΦb (x : γ → ℝ) : Φ (∑ l, x l • b l) = ∑ l, d l * x l ^ 2 := by
    have h1 : (Nᵀ * N) *ᵥ (∑ l, x l • b l).ofLp = (∑ l, (x l * d l) • b l).ofLp := by
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul, b, d,
        hH.mulVec_eigenvectorBasis, smul_smul]
    have h2 := b.orthonormal.inner_sum x (fun l ↦ x l * d l) univ
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h2
    rw [hΦ, h1, h2]
    exact sum_congr rfl fun l _ ↦ by simp; ring
  have hd (l : γ) : 0 ≤ d l ∧ d l ≤ ‖N‖ ^ 2 := by
    have h1 : d l = Φ (b l) := by rw [hΦ]; simpa using hH.eigenvalues_eq l
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec N (b l)) 2
    rw [b.orthonormal.1 l, mul_one, EuclideanSpace.real_norm_sq_eq] at h2
    exact ⟨h1 ▸ sum_nonneg fun i _ ↦ sq_nonneg _, h1.trans_le h2⟩
  have hsum : ∑ l, d l = ∑ i, ∑ l, N i l ^ 2 := by
    have h1 : (Nᵀ * N).trace = ∑ l, d l := by simpa using hH.trace_eq_sum_eigenvalues
    rw [← h1, sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  have h1 (l : γ) := integral_exp_mul_sq_gaussianReal_le (d := t * d l)
    (mul_nonneg ht0 (hd l).1) ((mul_le_mul_of_nonneg_left (hd l).2 ht0).trans ht)
  have hΦm : Measurable fun x ↦ ENNReal.ofReal (exp (t * Φ x)) := by
    have : Continuous Φ := by unfold Φ Matrix.mulVec dotProduct; fun_prop
    fun_prop
  calc ∫⁻ g, ENNReal.ofReal (exp (t * ∑ i, (∑ l, N i l * g l) ^ 2))
        ∂Measure.pi (fun _ : γ ↦ gaussianReal 0 1)
      = ∫⁻ x, ENNReal.ofReal (exp (t * Φ x)) ∂stdGaussian (EuclideanSpace ℝ γ) := by
        rw [← map_pi_eq_stdGaussian, lintegral_map hΦm (by fun_prop)]
        rfl
    _ = ∫⁻ g, ENNReal.ofReal (∏ l, exp (t * d l * g l ^ 2))
          ∂Measure.pi (fun _ : γ ↦ gaussianReal 0 1) := by
        rw [stdGaussian_eq_map_pi_orthonormalBasis b, lintegral_map hΦm (by fun_prop)]
        refine lintegral_congr fun g ↦ ?_
        rw [hΦb, mul_sum, exp_sum]
        simp only [mul_assoc]
    _ = ENNReal.ofReal (∏ l, ∫ x, exp (t * d l * x ^ 2) ∂gaussianReal 0 1) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
            (.fintype_prod (f := fun l x ↦ exp (t * d l * x ^ 2)) fun l ↦ (h1 l).1)
            (.of_forall fun g ↦ prod_nonneg fun l _ ↦ (exp_pos _).le),
          integral_fintype_prod_eq_prod (f := fun l x ↦ exp (t * d l * x ^ 2))]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ((prod_le_prod₀
          (fun l _ ↦ integral_nonneg fun x ↦ (exp_pos _).le) fun l _ ↦ (h1 l).2).trans_eq ?_)
        rw [← exp_sum, ← mul_sum, ← mul_sum, hsum, ← mul_assoc]

/-! ### Sub-Gaussian vectors -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ} {K : ℝ≥0}

/-- The Laplace transform of a vector with independent sub-Gaussian components. -/
@[blueprint "lem:hw-linear"
  (title := /-- Independent linear forms -/)
  (statement := /-- For independent real $X_i$ with sub-Gaussian proxy $K$, $\mathbb Ee^{c\cdot X}\le e^{K\|c\|^2/2}$. -/)
  (proof := /-- The weighted sum has proxy $K\sum_i c_i^2$. Evaluate its moment generating function at one. -/)
  (latexEnv := "lemma")]
private lemma lintegral_exp_sum_mul_le (hX : iIndepFun X P)
    (hK : ∀ i, HasSubgaussianMGF (X i) K P) (c : ι → ℝ) :
    ∫⁻ ω, ENNReal.ofReal (exp (∑ i, c i * X i ω)) ∂P ≤
      ENNReal.ofReal (exp (K * (∑ i, c i ^ 2) / 2)) := by
  have h := HasSubgaussianMGF.sum_of_iIndepFun (s := univ)
    (hX.comp (fun i x ↦ c i * x) fun i ↦ measurable_const_mul (c i))
    fun i _ ↦ (hK i).const_mul (c i)
  have h1 := h.integrable_exp_mul 1
  have h2 := h.mgf_le 1
  simp only [mgf, one_mul, Function.comp_apply] at h1 h2
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun ω ↦ (exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal (h2.trans_eq ?_)
  rw [one_pow, mul_one, NNReal.coe_sum, mul_sum]
  congr 2
  exact sum_congr rfl fun i _ ↦ mul_comm (c i ^ 2) (K : ℝ)

/-- The exponential moment of `‖M X‖ ^ 2` for a vector `X` with independent sub-Gaussian components.
Write the exponential of the square as a Gaussian integral and exchange the two expectations. -/
@[blueprint "lem:hw-image"
  (title := /-- Squared norm of a sub-Gaussian image -/)
  (statement := /-- For $X$ as in \cref{lem:hw-linear}, real $M$, $t\ge0$ and $tK\|M\|^2\le1/4$, $\mathbb Ee^{t\|MX\|^2}\le e^{2tK\|M\|_F^2}$. -/)
  (proof := /-- Introduce $g$ by \cref{lem:hw-gaussian-laplace} with $w=\sqrt{2t}MX$. Apply Tonelli, \cref{lem:hw-linear} and then \cref{lem:hw-gaussian-image} to $M^{\mathsf T}g$. -/)
  (latexEnv := "lemma")]
private lemma lintegral_exp_sum_sq_le [DecidableEq ι] (hX : iIndepFun X P)
    (hK : ∀ i, HasSubgaussianMGF (X i) K P) (M : Matrix γ ι ℝ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t * K * ‖M‖ ^ 2 ≤ 1 / 4) :
    ∫⁻ ω, ENNReal.ofReal (exp (t * ∑ l, (∑ i, M l i * X i ω) ^ 2)) ∂P ≤
      ENNReal.ofReal (exp (2 * (t * K) * ∑ l, ∑ i, M l i ^ 2)) := by
  classical
  have := hX.isProbabilityMeasure
  let ν : Measure (γ → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let r := √(2 * t)
  have hr : r ^ 2 = 2 * t := sq_sqrt (by positivity)
  let F : Ω → (γ → ℝ) → ℝ≥0∞ := fun ω g ↦
    ENNReal.ofReal (exp (∑ l, g l * (r * ∑ i, M l i * X i ω)))
  have hF : AEMeasurable (Function.uncurry F) (P.prod ν) := by
    have h1 (i : ι) : AEMeasurable (fun q : Ω × (γ → ℝ) ↦ X i q.1) (P.prod ν) :=
      (hK i).aemeasurable.comp_fst
    exact (aemeasurable_fun_sum _ fun l _ ↦ ((measurable_pi_apply l).comp
      measurable_snd).aemeasurable.mul ((aemeasurable_fun_sum _ fun i _ ↦
        (h1 i).const_mul (M l i)).const_mul r)).exp.ennreal_ofReal
  have h1 (ω : Ω) : ENNReal.ofReal (exp (t * ∑ l, (∑ i, M l i * X i ω) ^ 2)) =
      ∫⁻ g, F ω g ∂ν := by
    rw [lintegral_exp_sum_mul_pi, mul_sum, sum_div]
    congr 3
    ext l
    rw [mul_pow, hr]
    ring
  have h2 (g : γ → ℝ) : ∫⁻ ω, F ω g ∂P ≤
      ENNReal.ofReal (exp (t * K * ∑ i, (∑ l, Mᵀ i l * g l) ^ 2)) := by
    have h3 (ω : Ω) : ∑ l, g l * (r * ∑ i, M l i * X i ω) =
        ∑ i, (r * ∑ l, Mᵀ i l * g l) * X i ω := by
      simp only [mul_sum, sum_mul, Matrix.transpose_apply]
      rw [sum_comm]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun l _ ↦ by ring
    simp only [F, h3]
    refine (lintegral_exp_sum_mul_le hX hK _).trans_eq ?_
    congr 2
    simp only [mul_pow, hr, ← mul_sum]
    ring
  have h4 : ‖Mᵀ‖ = ‖M‖ := by simpa using Matrix.l2_opNorm_conjTranspose M
  simp only [h1]
  rw [lintegral_lintegral_swap hF]
  refine (lintegral_mono h2).trans ((lintegral_exp_norm_sq_mulVec_pi_le Mᵀ (by positivity)
    (by rwa [h4])).trans_eq ?_)
  rw [sum_comm]
  rfl

/-! ### The off-diagonal part -/

variable [DecidableEq ι]

/-- The part of a quadratic form that joins `s` to its complement. Freeze the variables outside
`s`. -/
@[blueprint "lem:hw-cut"
  (title := /-- One directed cut -/)
  (statement := /-- For independent real $X_i$ with sub-Gaussian proxy $K$, real $A$, $K|\theta|\|A\|\le1/6$ and any $s$, $\mathbb E\exp(4\theta\sum_{i\in s,j\notin s}A_{ij}X_iX_j)\le e^{16K^2\theta^2\|A\|_F^2}$. -/)
  (proof := /-- Freeze the variables outside $s$ by \cref{lem:freeze-lintegral-le}. Apply \cref{lem:hw-linear} inside $s$, then \cref{lem:hw-image} to the rectangular block whose two norms are bounded by those of $A$ using \cref{lem:opnorm-submatrix} and inclusion of entries. -/)
  (latexEnv := "lemma")]
private lemma lintegral_exp_cut_le (hX : iIndepFun X P) (hK : ∀ i, HasSubgaussianMGF (X i) K P)
    (A : Matrix ι ι ℝ) {θ : ℝ} (hθ : K * |θ| * ‖A‖ ≤ 1 / 6) (s : Finset ι) :
    ∫⁻ ω, ENNReal.ofReal (exp (4 * θ * ∑ i : s, ∑ j : ↥sᶜ, A i j * X i ω * X j ω)) ∂P ≤
      ENNReal.ofReal (exp (16 * K ^ 2 * θ ^ 2 * ∑ i, ∑ j, A i j ^ 2)) := by
  have := hX.isProbabilityMeasure
  have hm (i : ι) := (hK i).aemeasurable
  have hXs : iIndepFun (fun i : s ↦ X i) P := hX.precomp Subtype.val_injective
  have hXc : iIndepFun (fun i : ↥sᶜ ↦ X i) P := hX.precomp Subtype.val_injective
  let M : Matrix s ↥sᶜ ℝ := A.submatrix Subtype.val Subtype.val
  have hM : ‖M‖ ≤ ‖A‖ := Matrix.l2_opNorm_submatrix_le A Subtype.val_injective Subtype.val_injective
  have h1 (y : ↥sᶜ → ℝ) : ∫⁻ ω, ENNReal.ofReal
      (exp (∑ i : s, (4 * θ * ∑ j, M i j * y j) * X i ω)) ∂P ≤
      ENNReal.ofReal (exp (8 * K * θ ^ 2 * ∑ i, (∑ j, M i j * y j) ^ 2)) := by
    refine (lintegral_exp_sum_mul_le hXs (fun i ↦ hK i) _).trans_eq ?_
    congr 2
    simp only [mul_pow, ← mul_sum]
    ring
  have h2 (ω : Ω) : 4 * θ * ∑ i : s, ∑ j : ↥sᶜ, A i j * X i ω * X j ω =
      ∑ i : s, (4 * θ * ∑ j : ↥sᶜ, M i j * X j ω) * X i ω := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc (4 * θ) (∑ j : ↥sᶜ, M i j * X j ω), sum_mul]
    congr 1
    exact sum_congr rfl fun j _ ↦ mul_right_comm _ _ _
  simp only [h2]
  refine ((hX.indepFun_finset₀ s sᶜ disjoint_compl_right hm).lintegral_comp_prodMk_le
    (.of_eval fun i ↦ hm i) (.of_eval fun i ↦ hm i)
    (f := fun x y ↦ ENNReal.ofReal (exp (∑ i : s, (4 * θ * ∑ j, M i j * y j) * x i)))
    (by unfold Function.uncurry; fun_prop) h1).trans ?_
  have h3 : 8 * K * θ ^ 2 * K * ‖M‖ ^ 2 ≤ 1 / 4 := by
    have h4 : K * |θ| * ‖M‖ ≤ 1 / 6 := (by gcongr : _ ≤ K * |θ| * ‖A‖).trans hθ
    have h5 := pow_le_pow_left₀ (by positivity) h4 2
    rw [mul_pow, mul_pow, sq_abs] at h5
    nlinarith
  refine (lintegral_exp_sum_sq_le hXc (fun i ↦ hK i) M (by positivity) h3).trans
    (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
  have h6 : ∑ i, ∑ j, M i j ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 := by
    have h7 (i : ι) : ∑ j : ↥sᶜ, A i j ^ 2 ≤ ∑ j, A i j ^ 2 := by
      rw [sum_coe_sort sᶜ fun j ↦ A i j ^ 2]
      exact sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _
    refine (sum_le_sum fun (i : s) _ ↦ h7 i).trans ?_
    rw [sum_coe_sort s fun i ↦ ∑ j, A i j ^ 2]
    exact sum_le_univ_sum_of_nonneg fun i ↦ sum_nonneg fun j _ ↦ sq_nonneg _
  calc 2 * (8 * K * θ ^ 2 * K) * ∑ i, ∑ j, M i j ^ 2
      ≤ 2 * (8 * K * θ ^ 2 * K) * ∑ i, ∑ j, A i j ^ 2 := by gcongr
    _ = _ := by ring

/-- The off-diagonal part is four times the average over directed cuts. -/
@[blueprint "lem:hw-off-diagonal"
  (title := /-- Off-diagonal exponential moment -/)
  (statement := /-- For independent real $X_i$ with sub-Gaussian proxy $K$ and $K|\theta|\|A\|\le1/6$, $\mathbb E\exp(\theta\sum_{i\ne j} A_{ij}X_iX_j)\le e^{16K^2\theta^2\|A\|_F^2}$. -/)
  (proof := /-- Use \cref{lem:cut-average}, convexity of the exponential and \cref{lem:hw-cut}. -/)
  (latexEnv := "lemma")]
private lemma lintegral_exp_offDiag_le (hX : iIndepFun X P)
    (hK : ∀ i, HasSubgaussianMGF (X i) K P) (A : Matrix ι ι ℝ) {θ : ℝ}
    (hθ : K * |θ| * ‖A‖ ≤ 1 / 6) :
    ∫⁻ ω, ENNReal.ofReal (exp (θ * ∑ i, ∑ j ∈ {i}ᶜ, A i j * X i ω * X j ω)) ∂P ≤
      ENNReal.ofReal (exp (16 * K ^ 2 * θ ^ 2 * ∑ i, ∑ j, A i j ^ 2)) := by
  have hm (i : ι) := (hK i).aemeasurable
  let T : Finset ι → Ω → ℝ := fun s ω ↦ 4 * θ * ∑ i : s, ∑ j : ↥sᶜ, A i j * X i ω * X j ω
  set n : ℝ := (Fintype.card (Finset ι) : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hT (s : Finset ι) : AEMeasurable (T s) P := by fun_prop
  have h1 (ω : Ω) : exp (θ * ∑ i, ∑ j ∈ {i}ᶜ, A i j * X i ω * X j ω) ≤
      ∑ s, n⁻¹ * exp (T s ω) := by
    have h2 := convexOn_exp.map_sum_le (t := univ) (w := fun _ : Finset ι ↦ n⁻¹)
      (p := fun s ↦ T s ω) (fun _ _ ↦ by positivity)
      (by simp only [sum_const, card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ hn0.ne')
      fun _ _ ↦ Set.mem_univ _
    simp only [smul_eq_mul] at h2
    refine le_of_eq_of_le ?_ h2
    have h3 := four_mul_sum_cut fun i j ↦ A i j * X i ω * X j ω
    simp only [T]
    rw [← mul_sum, ← mul_sum, mul_comm 4 θ, mul_assoc θ, h3, mul_left_comm,
      inv_mul_cancel_left₀ hn0.ne']
  refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (h1 ω)).trans ?_
  simp only [ENNReal.ofReal_sum_of_nonneg fun (s : Finset ι) _ ↦
    mul_nonneg (inv_nonneg.2 hn0.le) (exp_pos _).le, ENNReal.ofReal_mul (inv_nonneg.2 hn0.le)]
  rw [lintegral_finsetSum' _ fun s _ ↦ ((hT s).exp.ennreal_ofReal).const_mul _]
  simp only [lintegral_const_mul'' _ (hT _).exp.ennreal_ofReal]
  refine (sum_le_sum fun s _ ↦ mul_le_mul_right (lintegral_exp_cut_le hX hK A hθ s) _).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← hn, mul_inv_cancel₀ hn0.ne', ENNReal.ofReal_one,
    one_mul]

/-! ### The diagonal part -/

/-- Bound the centred diagonal by summing independent centred squares. -/
@[blueprint "lem:hw-diagonal"
  (title := /-- Diagonal exponential moment -/)
  (statement := /-- For independent real $X_i$ with sub-Gaussian proxy $K$ and $K|\theta|\|A\|\le1/4$, $\mathbb E\exp(\theta\sum_i A_{ii}(X_i^2-\mathbb EX_i^2))\le e^{7K^2\theta^2\|A\|_F^2}$. -/)
  (proof := /-- Apply \cref{thm:subgaussian-product} to each square. Scale and sum by \cref{lem:subexponential-mul,lem:subexponential-mono,lem:subexponential-sum}, using $|A_{ii}|\le\|A\|$. -/)
  (latexEnv := "lemma")]
private lemma lintegral_exp_diag_le (hX : iIndepFun X P) (hK : ∀ i, HasSubgaussianMGF (X i) K P)
    (A : Matrix ι ι ℝ) {θ : ℝ} (hθ : K * |θ| * ‖A‖ ≤ 1 / 4) :
    ∫⁻ ω, ENNReal.ofReal (exp (θ * ∑ i, A i i * (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P))) ∂P ≤
      ENNReal.ofReal (exp (7 * K ^ 2 * θ ^ 2 * ∑ i, ∑ j, A i j ^ 2)) := by
  have := hX.isProbabilityMeasure
  have hA (i : ι) : ‖A i i‖₊ ≤ ‖A‖₊ := A.norm_apply_le_l2_opNorm i i
  have hsq (i : ι) : HasSubexponentialMGF (fun ω ↦ X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P)
      (14 * K ^ 2) (4 * K) P := by
    simpa only [← sq, NNReal.sqrt_sq] using (hK i).hasSubexponentialMGF_mul_sub_integral (hK i)
  have h := HasSubexponentialMGF.sum_of_iIndepFun (s := univ) (b := ‖A‖₊ * (4 * K))
    (hX.comp (fun i x ↦ A i i * (x ^ 2 - ∫ ω', X i ω' ^ 2 ∂P)) fun _ ↦ by fun_prop)
    fun i _ ↦ ((hsq i).const_mul (A i i)).mono le_rfl
      (by gcongr; exact hA i)
  have hθ' : (‖A‖₊ * (4 * K) : ℝ≥0) * |θ| ≤ 1 := by
    push_cast
    linarith
  have h1 := h.integrable_exp_mul θ hθ'
  have h2 := h.mgf_le θ hθ'
  simp only [mgf, Function.comp_apply] at h1 h2
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun ω ↦ (exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal (h2.trans (exp_le_exp.2 ?_))
  push_cast
  simp only [norm_eq_abs, sq_abs]
  rw [← sum_mul]
  have h3 : ∑ i, A i i ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 := sum_le_sum fun i _ ↦
    single_le_sum (f := fun j ↦ A i j ^ 2) (fun j _ ↦ sq_nonneg _) (mem_univ i)
  calc (∑ i, A i i ^ 2) * (14 * (K : ℝ) ^ 2) * θ ^ 2 / 2
      = 7 * K ^ 2 * θ ^ 2 * ∑ i, A i i ^ 2 := by ring
    _ ≤ _ := by gcongr

/-! ### Conclusion -/

/-- **Exponential moments of quadratic forms** in independent sub-Gaussian variables. The bound also
says that the exponential is integrable. -/
@[blueprint "thm:quadratic-form-mgf"
  (title := /-- Exponential moments of quadratic forms -/)
  (statement := /-- Let $X=(X_i)_{i\in I}$ be finitely many independent sub-Gaussian random variables with variance proxy $K$, and let $A$ be a real $I\times I$ matrix. If $16K\|A\||\theta|\le1$, then $\mathbb E\exp\bigl(\theta(X^{\mathsf T}AX-\sum_iA_{ii}\mathbb EX_i^2)\bigr)\le\exp\bigl(1400K^2\|A\|_F^2\theta^2\bigr)$. -/)
  (proof := /-- For diagonal and off-diagonal parts $D,O$, convexity gives $e^{\theta(D+O)}\le(e^{2\theta D}+e^{2\theta O})/2$. Apply \cref{lem:hw-diagonal,lem:hw-off-diagonal} at $2\theta$. -/)
  (latexEnv := "theorem")]
theorem iIndepFun.lintegral_exp_quadraticForm_sub_le (hX : iIndepFun X P)
    (hK : ∀ i, HasSubgaussianMGF (X i) K P) (A : Matrix ι ι ℝ) {θ : ℝ}
    (hθ : 16 * (K * ‖A‖) * |θ| ≤ 1) :
    ∫⁻ ω, ENNReal.ofReal (exp (θ * ((X · ω) ⬝ᵥ A *ᵥ (X · ω) -
        ∑ i, A i i * ∫ ω', X i ω' ^ 2 ∂P))) ∂P ≤
      ENNReal.ofReal (exp (1400 * K ^ 2 * (∑ i, ∑ j, A i j ^ 2) * θ ^ 2)) := by
  have h2 : K * |2 * θ| * ‖A‖ ≤ 1 / 8 := by
    rw [abs_mul, abs_two]
    linarith
  have hD := lintegral_exp_diag_le hX hK A (h2.trans (by norm_num))
  have hO := lintegral_exp_offDiag_le hX hK A (h2.trans (by norm_num))
  set D : Ω → ℝ := fun ω ↦ ∑ i, A i i * (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P)
  set O : Ω → ℝ := fun ω ↦ ∑ i, ∑ j ∈ {i}ᶜ, A i j * X i ω * X j ω
  set F := ∑ i, ∑ j, A i j ^ 2
  have hF : 0 ≤ F := sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ sq_nonneg _
  have hsplit (ω : Ω) : (X · ω) ⬝ᵥ A *ᵥ (X · ω) - ∑ i, A i i * ∫ ω', X i ω' ^ 2 ∂P = D ω + O ω := by
    simp only [D, O, dotProduct, Matrix.mulVec, mul_sub, sum_sub_distrib, mul_sum]
    rw [sub_add_eq_add_sub, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_eq_add_sum_compl i]
    congr 1
    · ring
    · exact sum_congr rfl fun j _ ↦ by ring
  have hpt (ω : Ω) : exp (θ * (D ω + O ω)) ≤
      1 / 2 * exp (2 * θ * D ω) + 1 / 2 * exp (2 * θ * O ω) := by
    have h := convexOn_exp.2 (Set.mem_univ (2 * θ * D ω)) (Set.mem_univ (2 * θ * O ω))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    exact (by congr 1; ring : exp (θ * (D ω + O ω)) = _).trans_le h
  have hOm : AEMeasurable (fun ω ↦ ENNReal.ofReal (1 / 2 * exp (2 * θ * O ω))) P := by
    have hm (i : ι) := (hK i).aemeasurable
    fun_prop
  simp only [hsplit]
  refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hpt ω)).trans ?_
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  simp only [ENNReal.ofReal_add (mul_nonneg h0 (exp_pos _).le) (mul_nonneg h0 (exp_pos _).le)]
  rw [lintegral_add_right' _ hOm]
  simp only [ENNReal.ofReal_mul h0]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add (mul_le_mul_right hD _) (mul_le_mul_right hO _)).trans ?_
  rw [← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : exp (7 * K ^ 2 * (2 * θ) ^ 2 * F) ≤ exp (1400 * K ^ 2 * F * θ ^ 2) := by
    rw [exp_le_exp]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (K : ℝ)) hF) (sq_nonneg θ)]
  have h4 : exp (16 * K ^ 2 * (2 * θ) ^ 2 * F) ≤ exp (1400 * K ^ 2 * F * θ ^ 2) := by
    rw [exp_le_exp]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (K : ℝ)) hF) (sq_nonneg θ)]
  linarith

/-- A centred quadratic form is sub-exponential. -/
@[blueprint "lem:hw-subexponential"
  (title := /-- Sub-exponential quadratic form -/)
  (statement := /-- For $X,A,K$ of \cref{thm:quadratic-form-mgf} the form minus $\sum_iA_{ii}\mathbb EX_i^2$ satisfies \cref{def:subexponential} with parameters $(2800K^2\|A\|_F^2,16K\|A\|)$. -/)
  (proof := /-- The finite nonnegative integral in \cref{thm:quadratic-form-mgf} gives integrability and the required bound. -/)
  (latexEnv := "lemma")]
private lemma hasSubexponentialMGF_quadraticForm_sub (hX : iIndepFun X P)
    (hK : ∀ i, HasSubgaussianMGF (X i) K P) (A : Matrix ι ι ℝ) :
    HasSubexponentialMGF
      (fun ω ↦ (X · ω) ⬝ᵥ A *ᵥ (X · ω) - ∑ i, A i i * ∫ ω', X i ω' ^ 2 ∂P)
      (2800 * K ^ 2 * ∑ i, ∑ j, ‖A i j‖₊ ^ 2) (16 * (K * ‖A‖₊)) P := by
  have key (θ : ℝ) (hθ : (16 * (K * ‖A‖₊) : ℝ≥0) * |θ| ≤ 1) :=
    hX.lintegral_exp_quadraticForm_sub_le hK A (by simpa using hθ)
  have hi (θ : ℝ) (hθ : (16 * (K * ‖A‖₊) : ℝ≥0) * |θ| ≤ 1) : Integrable (fun ω ↦
      exp (θ * ((X · ω) ⬝ᵥ A *ᵥ (X · ω) - ∑ i, A i i * ∫ ω', X i ω' ^ 2 ∂P))) P := by
    have hm (i : ι) := (hK i).aemeasurable
    refine ⟨AEMeasurable.aestronglyMeasurable ?_, (hasFiniteIntegral_iff_ofReal
      (.of_forall fun ω ↦ (exp_pos _).le)).2 ((key θ hθ).trans_lt ENNReal.ofReal_lt_top)⟩
    unfold dotProduct Matrix.mulVec dotProduct
    fun_prop
  refine ⟨hi, fun θ hθ ↦ ?_⟩
  have h := key θ hθ
  rw [← ofReal_integral_eq_lintegral_ofReal (hi θ hθ) (.of_forall fun ω ↦ (exp_pos _).le),
    ENNReal.ofReal_le_ofReal_iff (exp_pos _).le] at h
  refine h.trans_eq ?_
  push_cast
  simp only [norm_eq_abs, sq_abs]
  congr 1
  ring

/-- **Hanson–Wright inequality.** `K` is the common variance proxy and `‖A‖` the operator norm on
`ℓ²`. If `K = 0` or `A = 0`, the minimum is `0` by the convention `x / 0 = 0`, and the bound is
trivial. -/
@[blueprint "thm:hanson-wright"
  (title := /-- Hanson--Wright inequality -/)
  (statement := /-- Let $X=(X_i)_{i\in I}$ be finitely many independent sub-Gaussian random variables with variance proxy $K\ge0$, and let $A$ be a real $I\times I$ matrix with operator norm $\|A\|$ and Frobenius norm $\|A\|_F$. For every $t\ge0$, with $x/0=0$, $\mathbb P\bigl(|X^{\mathsf T}AX-\mathbb E[X^{\mathsf T}AX]|\ge t\bigr)\le2\exp\Bigl(-\frac1{5600}\min\Bigl(\frac{t^2}{K^2\|A\|_F^2},\frac t{K\|A\|}\Bigr)\Bigr)$. -/)
  (proof := /-- Centre by \cref{lem:quadratic-form-mean,lem:subgaussian-subexponential,lem:subexponential-centred} and apply \cref{cor:subexponential-tail-min-abs} to \cref{lem:hw-subexponential}. -/)
  (latexEnv := "theorem")]
theorem iIndepFun.measureReal_le_abs_quadraticForm_sub_le (hX : iIndepFun X P)
    (hK : ∀ i, HasSubgaussianMGF (X i) K P) (A : Matrix ι ι ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |(X · ω) ⬝ᵥ A *ᵥ (X · ω) - ∫ ω', (X · ω') ⬝ᵥ A *ᵥ (X · ω') ∂P|} ≤
      2 * exp (-(1 / 5600) *
        min (t ^ 2 / (K ^ 2 * ∑ i, ∑ j, A i j ^ 2)) (t / (K * ‖A‖))) := by
  have := hX.isProbabilityMeasure
  rw [hX.integral_quadraticForm (fun i ↦ by simpa using (hK i).memLp 2)
    (fun i ↦ ((hK i).hasSubexponentialMGF 0).integral_eq_zero)]
  refine ((hasSubexponentialMGF_quadraticForm_sub hX hK A).measureReal_abs_ge_le_exp_neg_min
    ht).trans ?_
  push_cast
  simp only [norm_eq_abs, sq_abs]
  set F := ∑ i, ∑ j, A i j ^ 2
  rw [neg_mul]
  gcongr
  refine le_min ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq ?_
    rw [show 2 * (2800 * (K : ℝ) ^ 2 * F) = 5600 * (K ^ 2 * F) by ring, ← div_div, div_right_comm]
    ring
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans ?_
    rw [show 2 * (16 * (K * ‖A‖)) = K * ‖A‖ * 32 by ring, div_mul_eq_div_div t (K * ‖A‖)]
    have : 0 ≤ t / (K * ‖A‖) := by positivity
    linarith

end ProbabilityTheory

end

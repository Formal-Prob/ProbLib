/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import ProbLib.RandomMatrix.Model.Covariance

import Architect
import Mathlib.Analysis.Complex.ExponentialBounds
import ProbLib.Probability.Concentration.MatrixNet
import ProbLib.Probability.Concentration.SubExponential

/-!
# Sample covariance matrices of sub-Gaussian vectors

Let `A` be a random real `m × n` matrix with `m ≥ 1` independent sub-Gaussian rows of common
proxy `c` and second moment matrix `Σ`. For `u ≥ 0` and `ρ = (n + u) / m`, the operator norm error
of `m⁻¹ Aᵀ A` is at most `c (40 √ρ + 104 ρ)` except with probability at most `exp (-u)`.
For `Σ = 1` we obtain simultaneous two-sided bounds on `‖A x‖` for all `x`.

The scalar products of one row with two fixed vectors are sub-Gaussian, so their centred product
is sub-exponential, and Bernstein's inequality applies to the bilinear form of the sample covariance
matrix. The constants are numerical. Only real matrices are treated.

## Main statements

* `RandomMatrix.measureReal_lt_l2_opNorm_sampleCovariance_sub_le`: independent rows.
* `RandomMatrix.measureReal_lt_l2_opNorm_sampleCovariance_sub_le_mul_norm`: an error proportional to
  `‖Σ‖`.
* `RandomMatrix.measureReal_lt_l2_opNorm_sampleCovariance_mul_sqrt_sub_le`: rows `√Σ z`, where the
  coordinates of `z` are independent.
* `RandomMatrix.measureReal_max_lt_l2_opNorm_sampleCovariance_sub_one_le`: isotropic rows.
* `RandomMatrix.measureReal_exists_lt_abs_norm_sub_le`: the bounds for `‖A x‖`.

## References

* [R. Vershynin, *High-Dimensional Probability*][vershynin2018], §4.6 and §4.7

## Tags

sample covariance matrix, sub-Gaussian, singular value, isotropic
-/

public section

open Finset Matrix MeasureTheory Module ProbabilityTheory Real
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder NNReal

namespace RandomMatrix

variable {Ω m n : Type*} [Fintype m] [Fintype n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {A : Ω → Matrix m n ℝ} {Sig : Matrix n n ℝ} {c : ℝ≥0}

/-! ### Independent rows -/

omit [Fintype m] in
/-- The second moments of the scalar products of a row with two vectors. -/
@[blueprint "lem:row-second-moment"
  (title := /-- Products of row projections -/)
  (statement := /-- For a real row $a$ with sub-Gaussian unit projections and $\mathbb E a_j a_k=\Sigma_{jk}$, $\mathbb E[(a\cdot x)(a\cdot y)]=x^{\mathsf T}\Sigma y$. -/)
  (proof := /-- The coordinate products are integrable by Cauchy--Schwarz. Expand and integrate the finite sum. -/)
  (latexEnv := "lemma")]
private theorem integral_dotProduct_mul_dotProduct {i : m}
    (hc : ∀ y : EuclideanSpace ℝ n, ‖y‖ = 1 → HasSubgaussianMGF (fun ω ↦ A ω i ⬝ᵥ y) c P)
    (hS : ∀ j k, ∫ ω, A ω i j * A ω i k ∂P = Sig j k) (x y : n → ℝ) :
    ∫ ω, (A ω i ⬝ᵥ x) * (A ω i ⬝ᵥ y) ∂P = x ⬝ᵥ Sig *ᵥ y := by
  classical
  have h2 (j : n) : MemLp (fun ω ↦ A ω i j) 2 P := by
    simpa using (hc (EuclideanSpace.single j 1) (by simp)).memLp 2
  have hi (j k : n) : Integrable (fun ω ↦ A ω i j * A ω i k * (x j * y k)) P :=
    ((h2 j).integrable_mul (h2 k)).mul_const _
  have h3 (ω : Ω) : (A ω i ⬝ᵥ x) * (A ω i ⬝ᵥ y) =
      ∑ j, ∑ k, A ω i j * A ω i k * (x j * y k) := by
    simp only [dotProduct, sum_mul_sum]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
  simp_rw [h3]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hi j k]
  simp_rw [integral_finsetSum _ fun k _ ↦ hi _ k, integral_mul_const, hS]
  simp only [dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring

/-- The bilinear form of the error of the sample covariance matrix is sub-exponential. -/
@[blueprint "lem:covariance-bilinear"
  (title := /-- Covariance error in fixed directions -/)
  (statement := /-- For $m\ge1$ independent real rows with common second moment matrix $\Sigma$ and proxy $c$ in all unit directions, $x^{\mathsf T}(S-\Sigma)y$ satisfies \cref{def:subexponential} with parameters $(14c^2/m,4c/m)$ for unit $x,y$ and sample covariance $S$ of \cref{def:sample-covariance}. -/)
  (proof := /-- Centre the products using \cref{lem:row-second-moment}, then apply \cref{thm:subgaussian-product,lem:subexponential-sum,lem:subexponential-mul} to their average. -/)
  (latexEnv := "lemma")]
private theorem hasSubexponentialMGF_inner_sampleCovariance_sub [DecidableEq n] [Nonempty m]
    (hA : iIndepFun (fun i ω ↦ A ω i) P)
    (hc : ∀ i (y : EuclideanSpace ℝ n), ‖y‖ = 1 → HasSubgaussianMGF (fun ω ↦ A ω i ⬝ᵥ y) c P)
    (hS : ∀ i j k, ∫ ω, A ω i j * A ω i k ∂P = Sig j k) {x y : EuclideanSpace ℝ n} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) :
    HasSubexponentialMGF (fun ω ↦ ⟪x, (sampleCovariance (A ω) - Sig).toEuclideanLin y⟫_ℝ)
      (14 * c ^ 2 / Fintype.card m) (4 * c / Fintype.card m) P := by
  have := hA.isProbabilityMeasure
  have hm : (Fintype.card m : ℝ≥0) ≠ 0 := by simp
  have h1 := HasSubexponentialMGF.sum_of_iIndepFun (s := univ) (b := 4 * c)
    (hA.comp (fun i r ↦ (r ⬝ᵥ x) * (r ⬝ᵥ y) - x ⬝ᵥ Sig *ᵥ y) fun i ↦ by
      unfold dotProduct; fun_prop) (v := fun _ ↦ 14 * c ^ 2) fun i _ ↦ by
    have h := (hc i x hx).hasSubexponentialMGF_mul_sub_integral (hc i y hy)
    rw [integral_dotProduct_mul_dotProduct (hc i) (hS i)] at h
    rw [← sq, NNReal.sqrt_sq] at h
    exact h
  have h2 := h1.const_mul (Fintype.card m : ℝ)⁻¹
  convert h2 using 1
  · ext ω
    have h3 : (sampleCovariance (A ω)) *ᵥ y.ofLp =
        (Fintype.card m : ℝ)⁻¹ • ((A ω)ᵀ *ᵥ (A ω *ᵥ y.ofLp)) := by
      simp [sampleCovariance, smul_mulVec, mulVec_mulVec]
    have h4 : ∑ i, (A ω i ⬝ᵥ x) * (A ω i ⬝ᵥ y) = x ⬝ᵥ (A ω)ᵀ *ᵥ (A ω *ᵥ y.ofLp) := by
      rw [dotProduct_mulVec, vecMul_transpose]
      rfl
    have h5 : (Fintype.card m : ℝ) ≠ 0 := by simp
    simp only [Function.comp_apply, sum_sub_distrib, h4, sum_const, card_univ, nsmul_eq_mul]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, ofLp_toLpLin,
      sub_mulVec, h3, dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ h5]
  · rw [sum_const, card_univ, nsmul_eq_mul]
    simp only [nnNorm_inv, nnNorm_natCast]
    field_simp
  · simp only [nnNorm_inv, nnNorm_natCast]
    field_simp

/-- **Covariance estimation for sub-Gaussian vectors.** Let the rows of the real `m × n` matrix `A` be
independent with second moment matrix `Sig`, and let their scalar products with unit vectors be
sub-Gaussian with variance proxy `c`. Then the sample covariance matrix differs from `Sig` in
operator norm by at most `c * (40 * √ρ + 104 * ρ)`, where `ρ = (|n| + u) / |m|`, outside an event of
probability at most `exp (-u)` for `u ≥ 0`. The rows need not have the same law. There must be at least one row. -/
@[blueprint "thm:covariance-estimation"
  (title := /-- Covariance estimation for sub-Gaussian vectors -/)
  (statement := /-- Let $A$ be a random real $m\times n$ matrix, $m\ge1$, with independent rows $a_1,\dots,a_m$ such that $\mathbb E\,a_{ij}a_{ik}=\Sigma_{jk}$ for all $i,j,k$ and $\langle a_i,y\rangle$ is sub-Gaussian with variance proxy $c$ for every $i$ and every unit vector $y$. Let $S$ be the sample covariance matrix, \cref{def:sample-covariance}. For $u\ge0$ and $\rho=\frac{n+u}m$, $\mathbb P\bigl(\|S-\Sigma\|>c(40\sqrt\rho+104\rho)\bigr)\le e^{-u}$. -/)
  (proof := /-- By \cref{lem:covariance-bilinear} the error in two fixed unit directions has parameters $(14c^2/m,4c/m)$. Let $s=\frac{13}4n+u$ and $\tau=c\sqrt{28s/m}+8cs/m$. By \cref{cor:subexponential-tail-inverse} the form exceeds $\tau$ with probability at most $e^{-s}$. Apply \cref{thm:matrix-norm-union-rclike}, $25\le e^{13/4}$, and $4\tau\le c(40\sqrt\rho+104\rho)$. -/)
  (latexEnv := "theorem")]
theorem measureReal_lt_l2_opNorm_sampleCovariance_sub_le [DecidableEq n] [Nonempty m]
    (hA : iIndepFun (fun i ω ↦ A ω i) P)
    (hc : ∀ i (y : EuclideanSpace ℝ n), ‖y‖ = 1 → HasSubgaussianMGF (fun ω ↦ A ω i ⬝ᵥ y) c P)
    (hS : ∀ i j k, ∫ ω, A ω i j * A ω i k ∂P = Sig j k) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | c * (40 * √((Fintype.card n + u) / Fintype.card m) +
      104 * ((Fintype.card n + u) / Fintype.card m)) < ‖sampleCovariance (A ω) - Sig‖} ≤
      exp (-u) := by
  have := hA.isProbabilityMeasure
  have hm : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  have hc0 : (0 : ℝ) ≤ c := c.val_nonneg
  set d : ℝ := (Fintype.card n : ℝ)
  have hd : 0 ≤ d := by positivity
  set ρ : ℝ := (d + u) / Fintype.card m with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set s : ℝ := 13 / 4 * d + u with hs
  have hs0 : 0 ≤ s := by positivity
  have hsρ : s / Fintype.card m ≤ 13 / 4 * ρ := by
    rw [hρ, ← mul_div_assoc]
    gcongr
    linarith
  set τ : ℝ := √(2 * (14 * c ^ 2 / Fintype.card m : ℝ≥0) * s) +
    2 * (4 * c / Fintype.card m : ℝ≥0) * s with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have h4τ : 4 * τ ≤ c * (40 * √ρ + 104 * ρ) := by
    have h1 : √(2 * (14 * c ^ 2 / Fintype.card m : ℝ≥0) * s) ≤ c * (10 * √ρ) := by
      refine (Real.sqrt_le_left (by positivity)).2 ?_
      rw [mul_pow, mul_pow, sq_sqrt hρ0]
      push_cast
      calc 2 * (14 * (c : ℝ) ^ 2 / Fintype.card m) * s
          = c ^ 2 * (28 * (s / Fintype.card m)) := by ring
        _ ≤ c ^ 2 * (28 * (13 / 4 * ρ)) := by gcongr
        _ ≤ c ^ 2 * (10 ^ 2 * ρ) := by gcongr ?_ * ?_; linarith
    have h2 : 2 * (4 * c / Fintype.card m : ℝ≥0) * s ≤ c * (26 * ρ) := by
      push_cast
      calc 2 * (4 * (c : ℝ) / Fintype.card m) * s = c * (8 * (s / Fintype.card m)) := by ring
        _ ≤ c * (8 * (13 / 4 * ρ)) := by gcongr
        _ = _ := by ring
    rw [hτ]
    linarith
  have h25 : (5 : ℝ) ^ (finrank ℝ ℝ * (Fintype.card n + Fintype.card n)) ≤ exp (13 / 4 * d) := by
    have h5 : (5 : ℝ) ^ 2 ≤ exp (13 / 4) := by
      refine le_of_pow_le_pow_left₀ four_ne_zero (exp_pos _).le ?_
      calc ((5 : ℝ) ^ 2) ^ 4 ≤ (2.7182818283 : ℝ) ^ 13 := by norm_num
        _ ≤ exp 1 ^ 13 := by gcongr; exact exp_one_gt_d9.le
        _ = exp (13 / 4) ^ 4 := by rw [← exp_natCast_mul, ← exp_natCast_mul]; norm_num
    calc (5 : ℝ) ^ (finrank ℝ ℝ * (Fintype.card n + Fintype.card n))
        = (5 ^ 2) ^ Fintype.card n := by rw [finrank_self, one_mul, ← two_mul, pow_mul]
      _ ≤ exp (13 / 4) ^ Fintype.card n := by gcongr
      _ = exp (13 / 4 * d) := by rw [← exp_natCast_mul, mul_comm]
  calc _ ≤ P.real {ω | 4 * τ < ‖sampleCovariance (A ω) - Sig‖} :=
        measureReal_mono fun ω hω ↦ h4τ.trans_lt hω
    _ ≤ _ := measureReal_lt_l2_opNorm_le_of_re_inner hτ0 (exp_pos (-s)).le fun x y hx hy ↦
        (hasSubexponentialMGF_inner_sampleCovariance_sub hA hc hS hx hy).measureReal_sqrt_add_lt_le
          hs0
    _ ≤ exp (13 / 4 * d) * exp (-s) := by gcongr
    _ = exp (-u) := by rw [← exp_add, hs]; congr 1; ring

/-- The variance proxy of a sub-Gaussian variable may be enlarged. -/
@[blueprint "lem:row-proxy-mono"
  (title := /-- Increasing a variance proxy -/)
  (statement := /-- A sub-Gaussian proxy $c$ can be replaced by any $c'\ge c$. -/)
  (proof := /-- Apply \cref{lem:subgaussian-subexponential,lem:subexponential-mono,lem:subexponential-zero} at scale zero. -/)
  (latexEnv := "lemma")]
private theorem hasSubgaussianMGF_mono {X : Ω → ℝ} {c' : ℝ≥0} (h : HasSubgaussianMGF X c P)
    (hc : c ≤ c') : HasSubgaussianMGF X c' P :=
  hasSubexponentialMGF_zero_iff.1 ((h.hasSubexponentialMGF 0).mono hc le_rfl)

/-- **Covariance estimation with an error proportional to `‖Σ‖`.** Let the rows of the real `m × n`
matrix `A` be independent with second moment matrix `Sig`, and let the scalar product of a row with
any vector `y` be sub-Gaussian with a variance proxy that is `κ` times its second moment. Then the
error is at most `κ * ‖Sig‖ * (40 * √ρ + 104 * ρ)`, where `ρ = (|n| + u) / |m|`, outside an event of
probability at most `exp (-u)` for `u ≥ 0`. There must be at least one row. -/
@[blueprint "thm:covariance-estimation-norm"
  (title := /-- Covariance estimation with general population covariance -/)
  (statement := /-- Let $A$ be a random real $m\times n$ matrix, $m\ge1$, with independent rows $a_1,\dots,a_m$ such that $\mathbb E\,a_{ij}a_{ik}=\Sigma_{jk}$ for all $i,j,k$ and $\langle a_i,y\rangle$ is sub-Gaussian with variance proxy $\kappa\langle y,\Sigma y\rangle$ for every $i$ and every $y\in\mathbb R^n$. For $u\ge0$ and $\rho=\frac{n+u}m$ the sample covariance matrix $S$ satisfies $\mathbb P\bigl(\|S-\Sigma\|>\kappa\|\Sigma\|(40\sqrt\rho+104\rho)\bigr)\le e^{-u}$. -/)
  (proof := /-- For a unit vector $y$ we have $\langle y,\Sigma y\rangle\le\|\Sigma\|$. Apply \cref{lem:row-proxy-mono,thm:covariance-estimation} with $c=\kappa\|\Sigma\|$. -/)
  (latexEnv := "theorem")]
theorem measureReal_lt_l2_opNorm_sampleCovariance_sub_le_mul_norm [DecidableEq n] [Nonempty m]
    {κ : ℝ≥0} (hA : iIndepFun (fun i ω ↦ A ω i) P)
    (hc : ∀ i (y : n → ℝ),
      HasSubgaussianMGF (fun ω ↦ A ω i ⬝ᵥ y) (κ * (y ⬝ᵥ Sig *ᵥ y).toNNReal) P)
    (hS : ∀ i j k, ∫ ω, A ω i j * A ω i k ∂P = Sig j k) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | κ * ‖Sig‖ * (40 * √((Fintype.card n + u) / Fintype.card m) +
      104 * ((Fintype.card n + u) / Fintype.card m)) < ‖sampleCovariance (A ω) - Sig‖} ≤
      exp (-u) := by
  refine measureReal_lt_l2_opNorm_sampleCovariance_sub_le (c := κ * ‖Sig‖₊) hA (fun i y hy ↦
    hasSubgaussianMGF_mono (hc i y) ?_) hS hu
  gcongr
  refine Real.toNNReal_le_iff_le_coe.2 ?_
  have h1 := real_inner_le_norm (WithLp.toLp 2 (Sig *ᵥ y.ofLp)) y
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hy, mul_one] at h1
  refine h1.trans ((l2_opNorm_mulVec Sig y).trans_eq ?_)
  rw [hy, mul_one, coe_nnNorm]

omit [Fintype m] in
/-- The rows of `Z √Σ` are sub-Gaussian if the entries of `Z` are independent and sub-Gaussian. -/
@[blueprint "lem:covariance-sqrt-proxy"
  (title := /-- Linear images of independent entries -/)
  (statement := /-- For real $Z$ with independent sub-Gaussian entries of proxy $c$ and $\Sigma$ positive semidefinite, each unit projection of each row of $Z\sqrt\Sigma$ has proxy $c\|\Sigma\|$. -/)
  (proof := /-- For a unit vector $y$, sum the independent entries with weights $\sqrt\Sigma y$. Use $\|\sqrt\Sigma y\|^2\le\|\sqrt\Sigma\|^2=\|\Sigma\|$ and \cref{lem:row-proxy-mono}. -/)
  (latexEnv := "lemma")]
private theorem hasSubgaussianMGF_mul_sqrt_dotProduct [DecidableEq n] {Z : Ω → Matrix m n ℝ}
    (hZ : iIndepFun (fun (p : m × n) ω ↦ Z ω p.1 p.2) P)
    (hc : ∀ i j, HasSubgaussianMGF (fun ω ↦ Z ω i j) c P) (hS : Sig.PosSemidef) (i : m)
    {y : EuclideanSpace ℝ n} (hy : ‖y‖ = 1) :
    HasSubgaussianMGF (fun ω ↦ (Z ω * CFC.sqrt Sig) i ⬝ᵥ y) (c * ‖Sig‖₊) P := by
  set w : EuclideanSpace ℝ n := WithLp.toLp 2 (CFC.sqrt Sig *ᵥ y.ofLp) with hw
  have h1 := HasSubgaussianMGF.sum_of_iIndepFun (s := univ)
    ((hZ.precomp (g := fun j ↦ (i, j)) (Prod.mk_right_injective i)).comp (fun j z ↦ w j * z)
      fun j ↦ measurable_const_mul _) fun j _ ↦ (hc i j).const_mul (w j)
  have h2 (ω : Ω) : (Z ω * CFC.sqrt Sig) i ⬝ᵥ y = ∑ j, w j * Z ω i j := by
    have h3 : (Z ω * CFC.sqrt Sig) i = Z ω i ᵥ* CFC.sqrt Sig := rfl
    rw [h3, ← dotProduct_mulVec]
    exact sum_congr rfl fun j _ ↦ mul_comm _ _
  simp only [h2]
  refine hasSubgaussianMGF_mono h1 ?_
  have h4 : (CFC.sqrt Sig)ᴴ * CFC.sqrt Sig = Sig := by
    rw [(CFC.sqrt_nonneg Sig).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self Sig hS.nonneg]
  have h5 : ‖w‖ ^ 2 ≤ ‖Sig‖ := by
    have h6 := l2_opNorm_mulVec (CFC.sqrt Sig) y
    rw [hy, mul_one] at h6
    calc ‖w‖ ^ 2 ≤ ‖CFC.sqrt Sig‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h6 2
      _ = ‖Sig‖ := by rw [sq, ← l2_opNorm_conjTranspose_mul_self, h4]
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  calc ∑ j, w j ^ 2 * (c : ℝ) = c * ‖w‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, ← sum_mul, mul_comm]
    _ ≤ c * ‖Sig‖ := by gcongr

/-- **Covariance estimation in the standard model.** The observations are the rows of `Z √Sig`, where
the entries of the real `m × n` matrix `Z` are independent and sub-Gaussian with variance one and
variance proxy `c`. The error of the sample covariance matrix is at most
`c * ‖Sig‖ * (40 * √ρ + 104 * ρ)`, where `ρ = (|n| + u) / |m|`, outside an event of probability
at most `exp (-u)` for `u ≥ 0`. There must be at least one row. -/
@[blueprint "cor:covariance-estimation-sqrt"
  (title := /-- Covariance estimation in the standard model -/)
  (statement := /-- Let $Z$ be a random real $m\times n$ matrix, $m\ge1$, whose entries are independent and sub-Gaussian with variance one and variance proxy $c$. Let $\Sigma$ be positive semidefinite, and let $S$ be the sample covariance matrix of $Z\Sigma^{1/2}$. For $u\ge0$ and $\rho=\frac{n+u}m$, $\mathbb P\bigl(\|S-\Sigma\|>c\|\Sigma\|(40\sqrt\rho+104\rho)\bigr)\le e^{-u}$. -/)
  (proof := /-- Replace the entries by measurable versions. Independence and moments are unchanged, and both sample covariances agree almost surely. The fourth moments are finite and the means vanish by \cref{lem:subgaussian-subexponential,lem:subexponential-centred}. Apply \cref{cor:sample-matrix-sqrt,lem:covariance-sqrt-proxy,thm:covariance-estimation}. -/)
  (latexEnv := "corollary")]
theorem measureReal_lt_l2_opNorm_sampleCovariance_mul_sqrt_sub_le [DecidableEq n] [Nonempty m]
    {Z : Ω → Matrix m n ℝ}
    (hZ : iIndepFun (fun (p : m × n) ω ↦ Z ω p.1 p.2) P)
    (hc : ∀ i j, HasSubgaussianMGF (fun ω ↦ Z ω i j) c P) (h1 : ∀ i j, ∫ ω, Z ω i j ^ 2 ∂P = 1)
    (hS : Sig.PosSemidef) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | c * ‖Sig‖ * (40 * √((Fintype.card n + u) / Fintype.card m) +
      104 * ((Fintype.card n + u) / Fintype.card m)) <
        ‖sampleCovariance (Z ω * CFC.sqrt Sig) - Sig‖} ≤ exp (-u) := by
  have := hZ.isProbabilityMeasure
  let Y : Ω → Matrix m n ℝ := fun ω ↦ Matrix.of fun i j ↦ (hc i j).aemeasurable.mk _ ω
  have he (i : m) (j : n) : (fun ω ↦ Z ω i j) =ᵐ[P] fun ω ↦ Y ω i j :=
    (hc i j).aemeasurable.ae_eq_mk
  have hY : iIndepFun (fun (p : m × n) ω ↦ Y ω p.1 p.2) P :=
    hZ.congr fun p ↦ he p.1 p.2
  have hy (i : m) (j : n) := (hc i j).congr (he i j)
  have hY1 (i : m) (j : n) : ∫ ω, Y ω i j ^ 2 ∂P = 1 :=
    (integral_congr_ae ((he i j).symm.pow_const 2)).trans (h1 i j)
  have hZY : Z =ᵐ[P] Y := by
    filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (he i)] with ω hω
    exact Matrix.ext fun i j ↦ hω i j
  have h4 (i : m) (j : n) : eLpNorm (fun ω ↦ Y ω i j) 4 P ≤
      ENNReal.ofReal (∑ i, ∑ j, (eLpNorm (fun ω ↦ Y ω i j) 4 P).toReal) := by
    have h5 : eLpNorm (fun ω ↦ Y ω i j) 4 P ≠ ⊤ := ((hy i j).memLp 4).eLpNorm_ne_top
    refine (ENNReal.le_ofReal_iff_toReal_le h5 (by positivity)).2 ?_
    exact (single_le_sum (f := fun j ↦ (eLpNorm (fun ω ↦ Y ω i j) 4 P).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (mem_univ j)).trans
      (single_le_sum (f := fun i ↦ ∑ j, (eLpNorm (fun ω ↦ Y ω i j) 4 P).toReal)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (mem_univ i))
  have h := isSampleMatrix_mul_sqrt (Z := Y)
    (fun i j ↦ (hc i j).aemeasurable.measurable_mk) hY
    (fun i j ↦ ((hy i j).hasSubexponentialMGF 0).integral_eq_zero)
    (by simpa using hY1) h4 hS
  refine le_trans (measureReal_congr ?_).le
    (measureReal_lt_l2_opNorm_sampleCovariance_sub_le (c := c * ‖Sig‖₊) h.iIndepFun
      (fun i y hy' ↦ hasSubgaussianMGF_mul_sqrt_dotProduct hY hy hS i hy')
      (by simpa using h.integral_mul) hu)
  filter_upwards [hZY] with ω hω
  simp [hω]

/-! ### Isotropic rows -/

/-- **Two-sided bound for a matrix with independent isotropic sub-Gaussian rows.** Let the rows of the
real `m × n` matrix `A` be independent with second moment matrix `1`, and let their scalar products
with unit vectors be sub-Gaussian with variance proxy `c`. With
`δ = 43 * c * (√|n| + t) / √|m|` we have `‖(card m)⁻¹ Aᵀ A - 1‖ ≤ max δ (δ ^ 2)` outside an event of
probability at most `exp (-t ^ 2)` for `t ≥ 0`. There must be at least one row. -/
@[blueprint "thm:isotropic-two-sided"
  (title := /-- Matrices with independent isotropic sub-Gaussian rows -/)
  (statement := /-- Let $A$ be a random real $m\times n$ matrix, $m\ge1$, with independent rows $a_1,\dots,a_m$ such that $\mathbb E\,a_{ij}a_{ik}=\delta_{jk}$ and $\langle a_i,y\rangle$ is sub-Gaussian with variance proxy $c$ for every $i$ and every unit vector $y$. For $t\ge0$ let $\delta=43c\,\frac{\sqrt n+t}{\sqrt m}$. Then $\mathbb P\bigl(\|\tfrac1mA^{\mathsf T}A-1\|>\max(\delta,\delta^2)\bigr)\le e^{-t^2}$. -/)
  (proof := /-- Let $q=(\sqrt n+t)/\sqrt m$. In \cref{thm:covariance-estimation} with $u=t^2$ we have $\sqrt\rho\le q$. If $n\ge1$, then $c\ge1$ by \cref{lem:subgaussian-subexponential,lem:subexponential-variance}. Since $43^2\ge40\cdot43+104$, the bound $c(40q+104q^2)$ is at most $\max(\delta,\delta^2)$. For $n=0$ the norm is $0$. -/)
  (latexEnv := "theorem")]
theorem measureReal_max_lt_l2_opNorm_sampleCovariance_sub_one_le [DecidableEq n] [Nonempty m]
    (hA : iIndepFun (fun i ω ↦ A ω i) P)
    (hc : ∀ i (y : EuclideanSpace ℝ n), ‖y‖ = 1 → HasSubgaussianMGF (fun ω ↦ A ω i ⬝ᵥ y) c P)
    (hI : ∀ i j k, ∫ ω, A ω i j * A ω i k ∂P = (1 : Matrix n n ℝ) j k) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | max (43 * c * (√(Fintype.card n) + t) / √(Fintype.card m))
      ((43 * c * (√(Fintype.card n) + t) / √(Fintype.card m)) ^ 2) <
        ‖sampleCovariance (A ω) - 1‖} ≤ exp (-t ^ 2) := by
  have := hA.isProbabilityMeasure
  have hc0 : (0 : ℝ) ≤ c := c.val_nonneg
  rcases isEmpty_or_nonempty n with hn | ⟨⟨j⟩⟩
  · have h0 (ω : Ω) : sampleCovariance (A ω) - 1 = 0 := Subsingleton.elim _ _
    simp only [h0, norm_zero, not_lt.2 (le_max_of_le_right (sq_nonneg _)), Set.ofPred_false,
      measureReal_empty]
    exact (exp_pos _).le
  have hc1 : (1 : ℝ) ≤ c := by
    obtain ⟨i⟩ := ‹Nonempty m›
    have h1 := ((hc i (EuclideanSpace.single j 1) (by simp)).hasSubexponentialMGF 0).integral_sq_le
    simpa [sq, hI] using h1
  set q := (√(Fintype.card n) + t) / √(Fintype.card m) with hq
  have hq0 : 0 ≤ q := by positivity
  have hρ : (Fintype.card n + t ^ 2) / Fintype.card m ≤ q ^ 2 := by
    rw [hq, div_pow, sq_sqrt (Nat.cast_nonneg _)]
    gcongr
    have h1 := sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card n))
    have h2 : 0 ≤ √(Fintype.card n) * t := by positivity
    linarith [add_sq √(Fintype.card n) t]
  have hle : c * (40 * √((Fintype.card n + t ^ 2) / Fintype.card m) +
      104 * ((Fintype.card n + t ^ 2) / Fintype.card m)) ≤
      max (43 * c * q) ((43 * c * q) ^ 2) := by
    have h1 : √((Fintype.card n + t ^ 2) / Fintype.card m) ≤ q := (sqrt_le_left hq0).2 hρ
    refine (by gcongr : _ ≤ c * (40 * q + 104 * q ^ 2)).trans ?_
    have hcq : 0 ≤ c * q := by positivity
    have h2 : c * q ^ 2 ≤ (c * q) ^ 2 := by
      rw [mul_pow, sq (c : ℝ)]
      gcongr
      exact le_mul_of_one_le_left hc0 hc1
    have h3 : c * (40 * q + 104 * q ^ 2) ≤ 40 * (c * q) + 104 * (c * q) ^ 2 := by linarith
    refine h3.trans ?_
    rw [mul_assoc]
    rcases le_total (43 * (c * q)) 1 with h4 | h4
    · refine le_max_of_le_left ?_
      nlinarith
    · refine le_max_of_le_right ?_
      nlinarith
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_lt_l2_opNorm_sampleCovariance_sub_le hA hc hI (sq_nonneg t))
  simp only [mul_div_assoc, Set.mem_ofPred_eq] at hω ⊢
  exact hle.trans_lt hω

/-- If the sample covariance matrix is close to the identity, then `A` is close to `√|m|` times an
isometry: from `‖(card m)⁻¹ Aᵀ A - 1‖ ≤ max δ (δ ^ 2)` follows
`|‖A x‖ - √|m| * ‖x‖| ≤ √|m| * δ * ‖x‖` for all `x`. Without rows both sides are `0`. -/
@[blueprint "lem:approximate-isometry"
  (title := /-- Approximate isometries -/)
  (statement := /-- Let $A$ be a real $m\times n$ matrix and $\delta\ge0$ with $\|\frac1mA^{\mathsf T}A-1\|\le\max(\delta,\delta^2)$. Then $\bigl|\|Ax\|-\sqrt m\|x\|\bigr|\le\sqrt m\,\delta\|x\|$ for all $x\in\mathbb R^n$. -/)
  (proof := /-- For $m=0$ both sides vanish. Otherwise let $z=\|Ax\|/\sqrt m$ and $s=\|x\|$. Then $|z^2-s^2|\le\max(\delta,\delta^2)s^2$. If $|z-s|>\delta s$, then $z+s\ge\max(s,|z-s|)$ gives $|z^2-s^2|>\max(\delta,\delta^2)s^2$. -/)
  (latexEnv := "lemma")]
theorem abs_norm_toEuclideanLin_sub_le [DecidableEq n] {B : Matrix m n ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hB : ‖sampleCovariance B - 1‖ ≤ max δ (δ ^ 2)) (x : EuclideanSpace ℝ n) :
    |‖B.toEuclideanLin x‖ - √(Fintype.card m) * ‖x‖| ≤ √(Fintype.card m) * δ * ‖x‖ := by
  rcases isEmpty_or_nonempty m with hm | hm
  · simp [EuclideanSpace.norm_eq]
  have hm0 : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  set r := √(Fintype.card m : ℝ) with hr
  have hr0 : 0 < r := sqrt_pos.2 hm0
  have hr2 : r ^ 2 = Fintype.card m := sq_sqrt hm0.le
  set z := ‖B.toEuclideanLin x‖ / r with hz
  have hz0 : 0 ≤ z := by positivity
  set s := ‖x‖
  have hs0 : 0 ≤ s := norm_nonneg _
  have hzr : ‖B.toEuclideanLin x‖ = r * z := by rw [hz]; field_simp
  -- the quadratic form of the error
  have h1 : ⟪x, (sampleCovariance B - 1).toEuclideanLin x⟫_ℝ = z ^ 2 - s ^ 2 := by
    have h2 : ‖B.toEuclideanLin x‖ ^ 2 = x.ofLp ⬝ᵥ Bᵀ *ᵥ (B *ᵥ x.ofLp) := by
      rw [dotProduct_mulVec, vecMul_transpose, EuclideanSpace.real_norm_sq_eq]
      exact sum_congr rfl fun i _ ↦ sq _
    have h3 : s ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact sum_congr rfl fun i _ ↦ sq _
    rw [hz, div_pow, h2, h3, hr2, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm, ofLp_toLpLin, sub_mulVec, one_mulVec, dotProduct_sub]
    simp [sampleCovariance, smul_mulVec, mulVec_mulVec, div_eq_inv_mul]
  have h4 : |z ^ 2 - s ^ 2| ≤ max δ (δ ^ 2) * s ^ 2 := by
    rw [← h1]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc s * ‖(sampleCovariance B - 1).toEuclideanLin x‖
        ≤ s * (‖sampleCovariance B - 1‖ * s) := by gcongr; exact l2_opNorm_mulVec _ x
      _ ≤ s * (max δ (δ ^ 2) * s) := by gcongr
      _ = _ := by ring
  have h5 : |z - s| ≤ δ * s := by
    by_contra! h6
    have h7 : |z - s| ≤ z + s := abs_le.2 ⟨by linarith, by linarith⟩
    have h8 : 0 < |z - s| := (by positivity : 0 ≤ δ * s).trans_lt h6
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ z + s), max_mul_of_nonneg _ _
      (sq_nonneg s)] at h4
    rcases le_max_iff.1 h4 with h9 | h9
    · rcases hs0.eq_or_lt with h10 | h10
      · rw [← h10, sub_zero, abs_of_nonneg hz0] at h8 h9
        nlinarith
      · nlinarith [mul_nonneg hz0 h8.le, mul_lt_mul_of_pos_left h6 h10]
    · nlinarith [mul_nonneg hδ hs0]
  rw [hzr, ← mul_sub, abs_mul, abs_of_pos hr0, mul_assoc]
  gcongr

/-- **Bounds for `‖A x‖`, uniformly in `x`.** For a real `m × n` matrix `A` with independent isotropic
sub-Gaussian rows with variance proxy `c`, all `x` satisfy
`(√|m| - 43 * c * (√|n| + t)) * ‖x‖ ≤ ‖A x‖ ≤ (√|m| + 43 * c * (√|n| + t)) * ‖x‖`, outside an event of
probability at most `exp (-t ^ 2)` for `t ≥ 0`. For `m = 0` the event is empty. -/
@[blueprint "cor:isotropic-singular-values"
  (title := /-- Two-sided bound for the values of a sub-Gaussian matrix -/)
  (statement := /-- Let $A$ be a random real $m\times n$ matrix with independent rows $a_1,\dots,a_m$ such that $\mathbb E\,a_{ij}a_{ik}=\delta_{jk}$ and $\langle a_i,y\rangle$ is sub-Gaussian with variance proxy $c$ for every $i$ and every unit vector $y$. For every $t\ge0$, outside an event of probability at most $e^{-t^2}$, all $x\in\mathbb R^n$ satisfy $\bigl(\sqrt m-43c(\sqrt n+t)\bigr)\|x\|\le\|Ax\|\le\bigl(\sqrt m+43c(\sqrt n+t)\bigr)\|x\|$. -/)
  (proof := /-- \Cref{thm:isotropic-two-sided,lem:approximate-isometry} with $\sqrt m\,\delta=43c(\sqrt n+t)$. If $m=0$, then $Ax=0$, and the event is empty. -/)
  (latexEnv := "corollary")]
theorem measureReal_exists_lt_abs_norm_sub_le [DecidableEq n] (hA : iIndepFun (fun i ω ↦ A ω i) P)
    (hc : ∀ i (y : EuclideanSpace ℝ n), ‖y‖ = 1 → HasSubgaussianMGF (fun ω ↦ A ω i ⬝ᵥ y) c P)
    (hI : ∀ i j k, ∫ ω, A ω i j * A ω i k ∂P = (1 : Matrix n n ℝ) j k) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ¬∀ x : EuclideanSpace ℝ n,
      (√(Fintype.card m) - 43 * c * (√(Fintype.card n) + t)) * ‖x‖ ≤ ‖(A ω).toEuclideanLin x‖ ∧
      ‖(A ω).toEuclideanLin x‖ ≤ (√(Fintype.card m) + 43 * c * (√(Fintype.card n) + t)) * ‖x‖} ≤
      exp (-t ^ 2) := by
  have := hA.isProbabilityMeasure
  set η : ℝ := 43 * c * (√(Fintype.card n) + t) with hη
  have hη0 : 0 ≤ η := by positivity
  rcases isEmpty_or_nonempty m with hm | hm
  · have h0 (ω : Ω) (x : EuclideanSpace ℝ n) : ‖(A ω).toEuclideanLin x‖ = 0 := by
      simp [EuclideanSpace.norm_eq]
    have h1 (x : EuclideanSpace ℝ n) : 0 ≤ η * ‖x‖ := by positivity
    simp only [h0, Fintype.card_eq_zero, Nat.cast_zero, sqrt_zero, zero_sub, zero_add, neg_mul,
      Left.neg_nonpos_iff, h1, and_self, implies_true, not_true_eq_false, Set.ofPred_false,
      measureReal_empty]
    exact (exp_pos _).le
  have hr : 0 < √(Fintype.card m : ℝ) := sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  refine (measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_max_lt_l2_opNorm_sampleCovariance_sub_one_le hA hc hI ht)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! h1
  refine hω fun x ↦ ?_
  have h2 := abs_le.1 (abs_norm_toEuclideanLin_sub_le (by positivity) h1 x)
  rw [← hη, mul_div_cancel₀ _ hr.ne'] at h2
  constructor <;> linarith [h2.1, h2.2]

end RandomMatrix

end

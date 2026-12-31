/-
Copyright (c) 2026 Kei Tsukamoto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kei Tsukamoto, The ProbLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Architect
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The mean norm of a Gaussian vector

Let `g` be a standard Gaussian vector in a Euclidean space of dimension `k`. Then `𝔼 ‖g‖ ≤ √k`, and
`√k - 𝔼 ‖g‖` does not increase for `k ≥ 1`. The second fact gives the exact constants in the bound
`√m - √n` for the expected smallest singular value of a standard Gaussian matrix with `n ≥ 1`.

For `k ≥ 1` the positive means `c k` satisfy `c k * c (k + 1) = k`, by polar coordinates and the recursion of the Gamma
function. The monotonicity follows from this recursion and `c k ≤ √k` alone, by a comparison of
`c k ^ 2` with `k - 1 / 2 + 3 / (20 * k)`.

## Main results

* `ProbabilityTheory.integral_norm_sq_clm_stdGaussian`,
  `ProbabilityTheory.integral_norm_clm_stdGaussian_le`: the mean square and an upper bound for the mean of `‖T g‖` for
  a linear map `T`.
* `ProbabilityTheory.sqrt_finrank_sub_sqrt_finrank_le`: `√(dim F) - √(dim E)` is at most the
  difference of the mean norms if `1 ≤ dim E ≤ dim F`.

## Sources

The density, the polar coordinates, the recursion and the comparison of the sequences are ported
from StatsMLlib, commit edcd310, files `Probability/Gaussian/ChiMean.lean` and
`Analysis/ChiMeanSequence.lean` in `StatsMLlib/`. Changes by the ProbLib contributors: the two files
are one file, all auxiliary results are private, and the bounds for linear maps and the main
statement for two Euclidean spaces are new.

## References

* [Y. Gordon, *Some inequalities for Gaussian processes and applications*]

## Tags

Gaussian vector, chi distribution, norm
-/

public section

open MeasureTheory Module Real Set
open scoped RealInnerProductSpace ENNReal

namespace ProbabilityTheory

/-! ### Sequences -/

/-- The comparison value `x - 1 / 2 + 3 / (20 * x)` for `c k ^ 2`. -/
@[blueprint "def:chi-comparison"
  (title := /-- Comparison function -/)
  (statement := /-- Set $B(x)=x-1/2+3/(20x)$ for the comparison at $x\ge1$. -/)]
private noncomputable def bsq (x : ℝ) : ℝ := x - 1 / 2 + 3 / (20 * x)

/-- The correction to `x - 1 / 2` is nonnegative for `x ≥ 1`. -/
private theorem bsq_ge {x : ℝ} (hx : 1 ≤ x) : x - 1 / 2 ≤ bsq x := by
  unfold bsq
  have : 0 < 3 / (20 * x) := by positivity
  linarith

/-- The comparison value is positive for `x ≥ 1`. -/
private theorem bsq_pos {x : ℝ} (hx : 1 ≤ x) : 0 < bsq x := by
  have := bsq_ge hx
  linarith

/-- The polynomial inequality behind the monotonicity of `c k ^ 2 / bsq k` along `k + 2 * m`. -/
@[blueprint "lem:chi-comparison-step"
  (title := /-- Two-step comparison -/)
  (statement := /-- For $x\ge1$, $x^2 B(x+2)\le(x+1)^2B(x)$ for \cref{def:chi-comparison}. -/)
  (proof := /-- The difference is $(2x^2-5x+6)/(20x(x+2))$, positive by completing the square. -/)
  (latexEnv := "lemma")]
private theorem bsq_add_two {x : ℝ} (hx : 1 ≤ x) :
    x ^ 2 * bsq (x + 2) ≤ (x + 1) ^ 2 * bsq x := by
  unfold bsq
  have hx0 : 0 < x := by linarith
  rw [← sub_nonneg]
  have h : (x + 1) ^ 2 * (x - 1 / 2 + 3 / (20 * x)) -
      x ^ 2 * (x + 2 - 1 / 2 + 3 / (20 * (x + 2))) =
      (2 * x ^ 2 - 5 * x + 6) / (20 * x * (x + 2)) := by
    field_simp
    ring
  rw [h]
  apply div_nonneg _ (by positivity)
  nlinarith [sq_nonneg (x - 5 / 4)]

/-- The polynomial inequality behind the final increment estimate. -/
@[blueprint "lem:chi-polynomial"
  (title := /-- Increment polynomial -/)
  (statement := /-- For $x\ge1$, $B(x)\le(x-B(x))^2(8x^2+8x+1)/(2x+1)$ for \cref{def:chi-comparison}. -/)
  (proof := /-- Clearing denominators gives $320x^3-228x^2-48x+9\ge0$ since $x^3\ge x^2\ge x$. -/)
  (latexEnv := "lemma")]
private theorem bsq_le_sub_sq_mul {x : ℝ} (hx : 1 ≤ x) :
    bsq x ≤ (x - bsq x) ^ 2 * ((8 * x ^ 2 + 8 * x + 1) / (2 * x + 1)) := by
  unfold bsq
  have hx0 : 0 < x := by linarith
  rw [← sub_nonneg]
  have h : (x - (x - 1 / 2 + 3 / (20 * x))) ^ 2 * ((8 * x ^ 2 + 8 * x + 1) / (2 * x + 1)) -
      (x - 1 / 2 + 3 / (20 * x)) =
      (320 * x ^ 3 - 228 * x ^ 2 - 48 * x + 9) / (400 * x ^ 2 * (2 * x + 1)) := by
    field_simp
    ring
  rw [h]
  apply div_nonneg _ (by positivity)
  nlinarith [mul_nonneg (mul_nonneg hx0.le hx0.le) (sub_nonneg.mpr hx)]

/-- If `1 ≤ K`, `0 < x` and `x ^ 2 ≤ bsq K`, then `K / x - x ≥ √(K + 1) - √K`. -/
@[blueprint "lem:chi-increment-bound"
  (title := /-- Comparison with the square-root increment -/)
  (statement := /-- For $k\ge1$, $x>0$, $x^2\le B(k)$ in \cref{def:chi-comparison}, $\sqrt{k+1}-\sqrt k\le k/x-x$. -/)
  (proof := /-- It suffices to take $x=\sqrt{B(k)}$. Rationalize the difference and use \cref{lem:chi-polynomial} with $\sqrt{k(k+1)}\ge2k(k+1)/(2k+1)$. -/)
  (latexEnv := "lemma")]
private theorem sqrt_succ_sub_sqrt_le_div_sub {K x : ℝ} (hK : 1 ≤ K) (hx : 0 < x)
    (hx2 : x ^ 2 ≤ bsq K) :
    √(K + 1) - √K ≤ K / x - x := by
  have hK0 : 0 < K := by linarith
  have hb := bsq_pos hK
  have hB : 0 < √(bsq K) := Real.sqrt_pos.mpr hb
  have hB2 : √(bsq K) ^ 2 = bsq K := Real.sq_sqrt hb.le
  have hxB : x ≤ √(bsq K) := Real.le_sqrt_of_sq_le hx2
  have h1 : K / √(bsq K) - √(bsq K) ≤ K / x - x := by
    have : K / √(bsq K) ≤ K / x := div_le_div_of_nonneg_left hK0.le hx hxB
    linarith
  refine le_trans ?_ h1
  have hu : √K ^ 2 = K := Real.sq_sqrt hK0.le
  have hv : √(K + 1) ^ 2 = K + 1 := Real.sq_sqrt (by linarith)
  have hu0 : 0 < √K := Real.sqrt_pos.mpr hK0
  have hv0 : 0 < √(K + 1) := Real.sqrt_pos.mpr (by linarith)
  -- `√K * √(K + 1) ≥ 2K(K + 1) / (2K + 1)`
  have hw : 2 * K * (K + 1) ≤ √K * √(K + 1) * (2 * K + 1) := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
    have h : (√K * √(K + 1) * (2 * K + 1)) ^ 2 = √K ^ 2 * √(K + 1) ^ 2 * (2 * K + 1) ^ 2 := by
      ring
    rw [h, hu, hv]
    nlinarith
  have hs : (8 * K ^ 2 + 8 * K + 1) / (2 * K + 1) ≤ (√K + √(K + 1)) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have ha : 0 ≤ K - bsq K := by
    have : 3 / (20 * K) ≤ 3 / 20 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith)
    unfold bsq
    linarith
  have hkey : √(bsq K) ≤ (K - bsq K) * (√K + √(K + 1)) := by
    rw [← pow_le_pow_iff_left₀ hB.le (by positivity) two_ne_zero, hB2, mul_pow]
    calc bsq K ≤ (K - bsq K) ^ 2 * ((8 * K ^ 2 + 8 * K + 1) / (2 * K + 1)) :=
          bsq_le_sub_sq_mul hK
      _ ≤ (K - bsq K) ^ 2 * (√K + √(K + 1)) ^ 2 := by gcongr
  have hdiff : (√(K + 1) - √K) * (√K + √(K + 1)) = 1 := by
    nlinarith
  have hvu : 0 ≤ √(K + 1) - √K := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  rw [le_sub_iff_add_le, le_div_iff₀ hB]
  nlinarith [mul_le_mul_of_nonneg_left hkey hvu]

variable {c : ℕ → ℝ}

/-- Solve the product recursion for the next term. -/
private theorem succ_eq_div (hpos : ∀ k, 1 ≤ k → 0 < c k)
    (hmul : ∀ k, 1 ≤ k → c k * c (k + 1) = k) {k : ℕ} (hk : 1 ≤ k) :
    c (k + 1) = k / c k := by
  rw [eq_div_iff (hpos k hk).ne', mul_comm]
  exact hmul k hk

/-- Two steps of the recursion give a linear relation. -/
@[blueprint "lem:chi-two-steps"
  (title := /-- Recursion over two indices -/)
  (statement := /-- If $c_k>0$ and $c_kc_{k+1}=k$ for $k\ge1$, then $c_{k+2}=(k+1)c_k/k$. -/)
  (proof := /-- Divide consecutive identities. -/)
  (latexEnv := "lemma")]
private theorem add_two_eq (hpos : ∀ k, 1 ≤ k → 0 < c k)
    (hmul : ∀ k, 1 ≤ k → c k * c (k + 1) = k) {k : ℕ} (hk : 1 ≤ k) :
    c (k + 2) = (k + 1) / k * c k := by
  have h1 := succ_eq_div hpos hmul hk
  have h2 := succ_eq_div hpos hmul (k := k + 1) (by omega)
  have hck := (hpos k hk).ne'
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [h2, h1]
  push_cast
  field_simp

/-- The ratio of the square to its comparison value increases weakly in steps of two. -/
@[blueprint "lem:chi-ratio"
  (title := /-- Monotonicity of the ratio -/)
  (statement := /-- Under \cref{lem:chi-two-steps}, $c_k^2/B(k)\le c_{k+2}^2/B(k+2)$ for $k\ge1$. -/)
  (proof := /-- Substitute \cref{lem:chi-two-steps} and apply \cref{lem:chi-comparison-step}. -/)
  (latexEnv := "lemma")]
private theorem ratio_le_ratio_add_two (hpos : ∀ k, 1 ≤ k → 0 < c k)
    (hmul : ∀ k, 1 ≤ k → c k * c (k + 1) = k) {k : ℕ} (hk : 1 ≤ k) :
    c k ^ 2 / bsq k ≤ c (k + 2) ^ 2 / bsq ((k + 2 : ℕ) : ℝ) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  rw [add_two_eq hpos hmul hk, div_le_div_iff₀ (bsq_pos hk1) (bsq_pos (by push_cast; linarith))]
  push_cast
  have h := bsq_add_two hk1
  calc c k ^ 2 * bsq (k + 2) = c k ^ 2 / k ^ 2 * (k ^ 2 * bsq (k + 2)) := by
        field_simp
    _ ≤ c k ^ 2 / k ^ 2 * ((k + 1) ^ 2 * bsq k) := by gcongr
    _ = ((k + 1) / k * c k) ^ 2 * bsq k := by
        field_simp

/-- Iterate the ratio bound along either parity class. -/
@[blueprint "lem:chi-parity"
  (title := /-- Comparison along a parity class -/)
  (statement := /-- Under \cref{lem:chi-two-steps}, $c_k^2/B(k)\le c_{k+2m}^2/B(k+2m)$ for $k\ge1$, $m\ge0$ integral. -/)
  (proof := /-- Iterate \cref{lem:chi-ratio}. -/)
  (latexEnv := "lemma")]
private theorem ratio_le_ratio_add_two_mul (hpos : ∀ k, 1 ≤ k → 0 < c k)
    (hmul : ∀ k, 1 ≤ k → c k * c (k + 1) = k) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    c k ^ 2 / bsq k ≤ c (k + 2 * m) ^ 2 / bsq ((k + 2 * m : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine ih.trans ?_
    have h := ratio_le_ratio_add_two hpos hmul (k := k + 2 * m) (by omega)
    rwa [show k + 2 * m + 2 = k + 2 * (m + 1) by ring] at h

/-- The square of the sequence is bounded by the comparison value. -/
@[blueprint "lem:chi-upper"
  (title := /-- An improved upper bound -/)
  (statement := /-- Under \cref{lem:chi-two-steps}, if $c_k\le\sqrt k$ for every $k\ge1$, then $c_k^2\le B(k)$. -/)
  (proof := /-- A ratio above one would persist by \cref{lem:chi-parity}, contradicting $c_j^2/B(j)\le j/(j-1/2)$ at large indices of that parity. -/)
  (latexEnv := "lemma")]
private theorem sq_le_bsq (hpos : ∀ k, 1 ≤ k → 0 < c k)
    (hmul : ∀ k, 1 ≤ k → c k * c (k + 1) = k)
    (hle : ∀ k, 1 ≤ k → c k ≤ √k) {k : ℕ} (hk : 1 ≤ k) :
    c k ^ 2 ≤ bsq k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  by_contra h
  rw [not_le] at h
  have hq : 1 < c k ^ 2 / bsq k := by rwa [one_lt_div (bsq_pos hk1)]
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (c k ^ 2 / bsq k - 1))
  have hN' : 1 < N * (c k ^ 2 / bsq k - 1) := by
    rwa [div_lt_iff₀ (by linarith)] at hN
  have hj : 1 ≤ k + 2 * N := by omega
  have hj1 : (1 : ℝ) ≤ ((k + 2 * N : ℕ) : ℝ) := by exact_mod_cast hj
  have hqj := ratio_le_ratio_add_two_mul hpos hmul hk N
  have hcj : c (k + 2 * N) ^ 2 ≤ ((k + 2 * N : ℕ) : ℝ) := by
    calc c (k + 2 * N) ^ 2 ≤ √((k + 2 * N : ℕ) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (hpos _ hj).le (hle _ hj) 2
      _ = _ := Real.sq_sqrt (by positivity)
  have hbj := bsq_ge hj1
  have hbj0 := bsq_pos hj1
  have hqj' : c (k + 2 * N) ^ 2 / bsq ((k + 2 * N : ℕ) : ℝ) * bsq ((k + 2 * N : ℕ) : ℝ) =
      c (k + 2 * N) ^ 2 := div_mul_cancel₀ _ hbj0.ne'
  have hcast : ((k + 2 * N : ℕ) : ℝ) = k + 2 * N := by push_cast; ring
  rw [hcast] at hbj hcj hqj' hqj
  set q := c k ^ 2 / bsq k
  set r := c (k + 2 * N) ^ 2 / bsq ((k : ℝ) + 2 * N)
  nlinarith [mul_le_mul_of_nonneg_right hqj (show (0 : ℝ) ≤ k + 2 * N - 1 / 2 by linarith),
    mul_le_mul_of_nonneg_left hbj (show (0 : ℝ) ≤ r by linarith)]

/-- Let `c : ℕ → ℝ` be positive on `k ≥ 1` with `c k * c (k + 1) = k` and `c k ≤ √k`. Then
`c (k + 1) - c k ≥ √(k + 1) - √k` for `k ≥ 1`. -/
@[blueprint "lem:chi-increment"
  (title := /-- One increment of the sequence -/)
  (statement := /-- Under \cref{lem:chi-upper}, $c_{k+1}-c_k\ge\sqrt{k+1}-\sqrt k$ for $k\ge1$. -/)
  (proof := /-- Write $c_{k+1}=k/c_k$ and apply \cref{lem:chi-increment-bound,lem:chi-upper}. -/)
  (latexEnv := "lemma")]
private theorem sqrt_succ_sub_sqrt_le_sub_of_mul_succ_eq (c : ℕ → ℝ)
    (hpos : ∀ k, 1 ≤ k → 0 < c k)
    (hmul : ∀ k, 1 ≤ k → c k * c (k + 1) = k)
    (hle : ∀ k, 1 ≤ k → c k ≤ √k) (k : ℕ) (hk : 1 ≤ k) :
    √(k + 1 : ℝ) - √k ≤ c (k + 1) - c k := by
  rw [succ_eq_div hpos hmul hk]
  exact sqrt_succ_sub_sqrt_le_div_sub (by exact_mod_cast hk) (hpos k hk)
    (sq_le_bsq hpos hmul hle hk)

/-- Let `c : ℕ → ℝ` be positive on `k ≥ 1` with `c k * c (k + 1) = k` and `c k ≤ √k`. Then
`k ↦ √k - c k` is antitone on `k ≥ 1`: `√n - √d ≤ c n - c d` whenever `1 ≤ d ≤ n`. -/
@[blueprint "lem:chi-sequence"
  (title := /-- Sequences with products of consecutive terms -/)
  (statement := /-- Let $c_k>0$ for $k\ge1$ with $c_kc_{k+1}=k$ and $c_k\le\sqrt k$. Then $\sqrt n-\sqrt d\le c_n-c_d$ for $1\le d\le n$. -/)
  (proof := /-- Sum the successive bounds of \cref{lem:chi-increment} by induction. -/)
  (latexEnv := "lemma")]
private theorem sqrt_sub_sqrt_le_sub_of_mul_succ_eq (c : ℕ → ℝ)
    (hpos : ∀ k, 1 ≤ k → 0 < c k)
    (hmul : ∀ k, 1 ≤ k → c k * c (k + 1) = k)
    (hle : ∀ k, 1 ≤ k → c k ≤ √k) {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    √(n : ℝ) - √d ≤ c n - c d := by
  induction n, hdn using Nat.le_induction with
  | base => simp
  | succ n hdn ih =>
    have h := sqrt_succ_sub_sqrt_le_sub_of_mul_succ_eq c hpos hmul hle n (by omega)
    push_cast
    linarith

/-! ### The density -/

section Density

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The density `(2π)^(-dim E / 2) exp (-‖x‖² / 2)` of the standard Gaussian measure on `E`. -/
@[blueprint "def:chi-density"
  (title := /-- Gaussian density function -/)
  (statement := /-- On a real Euclidean space of dimension $d$ set $p(x)=(2\pi)^{-d/2}e^{-\|x\|^2/2}$, including $p(0)=1$ in dimension zero. -/)]
private noncomputable def stdGaussianPDFReal (x : E) : ℝ :=
  ((2 * π) ^ ((finrank ℝ E : ℝ) / 2))⁻¹ * rexp (-‖x‖ ^ 2 / 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Gaussian density is nonnegative. -/
private theorem stdGaussianPDFReal_nonneg (x : E) : 0 ≤ stdGaussianPDFReal E x := by
  unfold stdGaussianPDFReal
  positivity

omit [FiniteDimensional ℝ E] in
/-- The Gaussian density is measurable. -/
private theorem measurable_stdGaussianPDFReal : Measurable (stdGaussianPDFReal E) := by
  unfold stdGaussianPDFReal
  fun_prop

/-- The Gaussian density integrates to one. -/
@[blueprint "lem:chi-density-mass"
  (title := /-- Normalization of the density -/)
  (statement := /-- The integral of \cref{def:chi-density} against volume is one. -/)
  (proof := /-- Evaluate the Gaussian integral with coefficient $1/2$. -/)
  (latexEnv := "lemma")]
private theorem integral_stdGaussianPDFReal : ∫ x, stdGaussianPDFReal E x = 1 := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (b := 1 / 2) (by norm_num)
  have hπ : π / (1 / 2) = 2 * π := by ring
  simp_rw [hπ] at h
  unfold stdGaussianPDFReal
  rw [integral_const_mul]
  simp_rw [neg_div, div_eq_inv_mul (‖_‖ ^ 2), ← neg_mul, one_div] at h ⊢
  rw [h, inv_mul_cancel₀ (by positivity)]

/-- The Gaussian density is integrable. -/
private theorem integrable_stdGaussianPDFReal : Integrable (stdGaussianPDFReal E) :=
  Integrable.of_integral_ne_zero (by rw [integral_stdGaussianPDFReal]; exact one_ne_zero)

/-- The standard Gaussian measure has density `stdGaussianPDFReal E` with respect to `volume`. -/
@[blueprint "lem:chi-gaussian-law"
  (title := /-- Density of the standard Gaussian measure -/)
  (statement := /-- The standard Gaussian law has density \cref{def:chi-density} with respect to volume. -/)
  (proof := /-- By \cref{lem:chi-density-mass} this gives a probability measure. The Gaussian Fourier integral gives the same characteristic function as the standard Gaussian. -/)
  (latexEnv := "lemma")]
private theorem stdGaussian_eq_withDensity :
    stdGaussian E = volume.withDensity (fun x ↦ ENNReal.ofReal (stdGaussianPDFReal E x)) := by
  have : IsProbabilityMeasure
      (volume.withDensity (fun x ↦ ENNReal.ofReal (stdGaussianPDFReal E x))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_stdGaussianPDFReal E)
        (ae_of_all _ (stdGaussianPDFReal_nonneg E)), integral_stdGaussianPDFReal,
      ENNReal.ofReal_one]
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_stdGaussian, charFun_apply, integral_withDensity_eq_integral_toReal_smul
    (measurable_stdGaussianPDFReal E).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) (b := 1 / 2)
    (by norm_num) Complex.I t
  have hC : ∀ x : E, (ENNReal.ofReal (stdGaussianPDFReal E x)).toReal •
      Complex.exp (⟪x, t⟫ * Complex.I) =
      (((2 * π) ^ ((finrank ℝ E : ℝ) / 2))⁻¹ : ℝ) *
        Complex.exp (-(1 / 2) * ‖x‖ ^ 2 + Complex.I * ⟪t, x⟫) := by
    intro x
    rw [ENNReal.toReal_ofReal (stdGaussianPDFReal_nonneg E x), Complex.real_smul,
      stdGaussianPDFReal, Complex.ofReal_mul, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add,
      real_inner_comm]
    congr 2
    push_cast
    ring
  simp_rw [hC]
  rw [integral_const_mul, h]
  have h2 : (π : ℂ) / (1 / 2) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
  rw [h2, show ((finrank ℝ E : ℂ) / 2) = (((finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (by positivity), ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_mul, Complex.I_sq]
  congr 1
  ring

variable {E}

/-- Integrals against `stdGaussian E` are integrals against `volume` weighted by the density. -/
@[blueprint "lem:chi-integral"
  (title := /-- Weighted Gaussian integral -/)
  (statement := /-- For real $f$ on a Euclidean space, $\int f\,d\gamma=\int p(x)f(x)\,dx$ with standard Gaussian law $\gamma$ and \cref{def:chi-density}. -/)
  (proof := /-- Use \cref{lem:chi-gaussian-law} and the integration formula for a density. -/)
  (latexEnv := "lemma")]
private theorem integral_stdGaussian_eq_integral_mul (f : E → ℝ) :
    ∫ x, f x ∂stdGaussian E = ∫ x, stdGaussianPDFReal E x * f x := by
  rw [stdGaussian_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    (measurable_stdGaussianPDFReal E).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (stdGaussianPDFReal_nonneg E _), smul_eq_mul]

end Density

/-! ### Radial moments -/

/-- The radial moment `∫_{r > 0} r ^ j exp (-r² / 2) dr`. -/
@[blueprint "def:chi-radial"
  (title := /-- Radial integrals -/)
  (statement := /-- Put $J_j=\int_0^\infty r^j e^{-r^2/2}\,dr$, used for $j>-1$. -/)]
private noncomputable def radialMoment (j : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ j * rexp (-(1 / 2) * r ^ (2 : ℝ))

/-- Evaluate the radial integral by the Gamma function. -/
@[blueprint "lem:chi-gamma"
  (title := /-- Gamma evaluation -/)
  (statement := /-- For $j>-1$, \cref{def:chi-radial} gives $J_j=2^{(j-1)/2}\Gamma((j+1)/2)$. -/)
  (proof := /-- Use the Gamma integral with substitution $r^2/2$. -/)
  (latexEnv := "lemma")]
private theorem radialMoment_eq {j : ℝ} (hj : -1 < j) :
    radialMoment j = (1 / 2) ^ (-(j + 1) / 2) * (1 / 2) * Gamma ((j + 1) / 2) :=
  integral_rpow_mul_exp_neg_mul_rpow two_pos hj (by norm_num)

/-- Radial moments are positive for exponents greater than `-1`. -/
@[blueprint "lem:chi-radial-pos"
  (title := /-- Positive radial integrals -/)
  (statement := /-- For $j>-1$, $J_j>0$ in \cref{def:chi-radial}. -/)
  (proof := /-- Use positivity of the Gamma function in \cref{lem:chi-gamma}. -/)
  (latexEnv := "lemma")]
private theorem radialMoment_pos {j : ℝ} (hj : -1 < j) : 0 < radialMoment j := by
  rw [radialMoment_eq hj]
  have : 0 < Gamma ((j + 1) / 2) := Gamma_pos_of_pos (by linarith)
  positivity

/-- Increasing the radial exponent by two multiplies the moment by `j + 1`. -/
@[blueprint "lem:chi-radial-recursion"
  (title := /-- Radial recursion -/)
  (statement := /-- For $j>-1$, $J_{j+2}=(j+1)J_j$ in \cref{def:chi-radial}. -/)
  (proof := /-- Apply the Gamma recurrence to \cref{lem:chi-gamma}. -/)
  (latexEnv := "lemma")]
private theorem radialMoment_add_two {j : ℝ} (hj : -1 < j) :
    radialMoment (j + 2) = (j + 1) * radialMoment j := by
  have hj' : (0 : ℝ) < (j + 1) / 2 := by linarith
  rw [radialMoment_eq hj, radialMoment_eq (by linarith),
    show (j + 2 + 1) / 2 = (j + 1) / 2 + 1 by ring, Gamma_add_one hj'.ne',
    show -(j + 2 + 1) / 2 = -(j + 1) / 2 + -1 by ring,
    rpow_add (by norm_num), rpow_neg_one]
  ring

section Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Polar coordinates: `𝔼 ‖g‖ * J (dim E - 1) = J (dim E)`. -/
@[blueprint "lem:chi-polar"
  (title := /-- Gaussian mean in polar coordinates -/)
  (statement := /-- For standard Gaussian $g$ in dimension $d\ge1$, $\mathbb E\|g\| J_{d-1}=J_d$ with \cref{def:chi-radial}. -/)
  (proof := /-- Apply polar coordinates to \cref{lem:chi-integral} for the norm and the constant one. The angular factor is the same. -/)
  (latexEnv := "lemma")]
private theorem integral_norm_stdGaussian_mul_radialMoment (hE : 1 ≤ finrank ℝ E) :
    (∫ x, ‖x‖ ∂stdGaussian E) * radialMoment ((finrank ℝ E : ℝ) - 1) =
      radialMoment (finrank ℝ E) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set d := finrank ℝ E with hd
  set C : ℝ := ((2 * π) ^ ((d : ℝ) / 2))⁻¹ with hC
  have hpow : ∀ y : ℝ, 0 < y → y ^ (d - 1) = y ^ ((d : ℝ) - 1) := by
    intro y _
    rw [← rpow_natCast, Nat.cast_sub hE, Nat.cast_one]
  have hexp : ∀ y : ℝ, rexp (-y ^ 2 / 2) = rexp (-(1 / 2) * y ^ (2 : ℝ)) := by
    intro y
    rw [rpow_two]
    ring_nf
  have h1 : (1 : ℝ) = d * volume.real (Metric.ball (0 : E) 1) *
      (C * radialMoment ((d : ℝ) - 1)) := by
    have h := integral_fun_norm_addHaar (volume : Measure E) (fun r ↦ C * rexp (-r ^ 2 / 2))
    refine (integral_stdGaussianPDFReal E).symm.trans ?_
    simp only [stdGaussianPDFReal, ← hd, ← hC] at h ⊢
    have hI : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • (C * rexp (-y ^ 2 / 2)) =
        C * radialMoment ((d : ℝ) - 1) := by
      rw [radialMoment, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      simp only [smul_eq_mul, hpow y hy, hexp]
      ring
    rw [h, hI, nsmul_eq_mul, smul_eq_mul, mul_assoc]
  have hc : ∫ x, ‖x‖ ∂stdGaussian E = d * volume.real (Metric.ball (0 : E) 1) *
      (C * radialMoment d) := by
    have h := integral_fun_norm_addHaar (volume : Measure E) (fun r ↦ C * rexp (-r ^ 2 / 2) * r)
    rw [integral_stdGaussian_eq_integral_mul]
    simp only [stdGaussianPDFReal, ← hd, ← hC] at h ⊢
    have hI : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • (C * rexp (-y ^ 2 / 2) * y) =
        C * radialMoment d := by
      rw [radialMoment, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      have hy' : y ^ (d : ℝ) = y ^ (d - 1) * y := by
        rw [rpow_natCast, ← pow_succ, Nat.sub_add_cancel hE]
      simp only [smul_eq_mul, hy', hexp]
      ring
    rw [h, hI, nsmul_eq_mul, smul_eq_mul, mul_assoc]
  linear_combination radialMoment ((d : ℝ) - 1) * hc - radialMoment d * h1

/-- The mean of the chi distribution is positive in positive dimension. -/
@[blueprint "lem:chi-positive"
  (title := /-- Positive mean norm -/)
  (statement := /-- In positive dimension the mean norm of a standard Gaussian is positive. -/)
  (proof := /-- Use \cref{lem:chi-polar,lem:chi-radial-pos}. -/)
  (latexEnv := "lemma")]
private theorem integral_norm_stdGaussian_pos (hE : 1 ≤ finrank ℝ E) :
    0 < ∫ x, ‖x‖ ∂stdGaussian E := by
  have h := integral_norm_stdGaussian_mul_radialMoment hE
  have hE' : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hE
  have h1 : 0 < radialMoment ((finrank ℝ E : ℝ) - 1) := radialMoment_pos (by linarith)
  have h2 : 0 < radialMoment (finrank ℝ E) := radialMoment_pos (by linarith)
  rw [← h] at h2
  exact pos_of_mul_pos_left h2 h1.le

/-- The means of consecutive chi distributions multiply to the smaller dimension. -/
@[blueprint "lem:chi-recursion"
  (title := /-- The recursion of the mean norms -/)
  (statement := /-- Let $g_k$ be a standard Gaussian vector in $\mathbb R^k$. Then $\mathbb E\|g_k\|\,\mathbb E\|g_{k+1}\|=k$ for $k\ge1$. -/)
  (proof := /-- Use \cref{lem:chi-polar} in both dimensions and cancel the positive radial moments by \cref{lem:chi-radial-pos,lem:chi-radial-recursion}. -/)
  (latexEnv := "lemma")]
private theorem integral_norm_stdGaussian_mul_of_finrank_eq_add_one {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F]
    (hE : 1 ≤ finrank ℝ E) (hF : finrank ℝ F = finrank ℝ E + 1) :
    (∫ x, ‖x‖ ∂stdGaussian E) * (∫ y, ‖y‖ ∂stdGaussian F) = finrank ℝ E := by
  have hE' : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hE
  have hcE := integral_norm_stdGaussian_mul_radialMoment hE
  have hcF := integral_norm_stdGaussian_mul_radialMoment (E := F) (by omega)
  have hrec := radialMoment_add_two (j := (finrank ℝ E : ℝ) - 1) (by linarith)
  rw [hF] at hcF
  push_cast at hcF
  rw [add_sub_cancel_right] at hcF
  rw [show (finrank ℝ E : ℝ) - 1 + 2 = finrank ℝ E + 1 by ring, sub_add_cancel] at hrec
  have h1 : 0 < radialMoment ((finrank ℝ E : ℝ) - 1) := radialMoment_pos (by linarith)
  have h2 : 0 < radialMoment (finrank ℝ E) := radialMoment_pos (by linarith)
  have key : ((∫ x, ‖x‖ ∂stdGaussian E) * (∫ y, ‖y‖ ∂stdGaussian F)) *
      (radialMoment ((finrank ℝ E : ℝ) - 1) * radialMoment (finrank ℝ E)) =
      finrank ℝ E * (radialMoment ((finrank ℝ E : ℝ) - 1) * radialMoment (finrank ℝ E)) := by
    linear_combination (∫ y, ‖y‖ ∂stdGaussian F) * radialMoment (finrank ℝ E) * hcE +
      radialMoment (finrank ℝ E) * hcF + radialMoment (finrank ℝ E) * hrec
  exact mul_right_cancel₀ (by positivity) key

end Polar

/-! ### Norms of Gaussian vectors -/

section Norm

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [Fintype ι]

/-- The mean square of `‖T g‖` for a standard Gaussian vector `g` and a linear map `T` is the sum of
the squared norms of the rows of `T` in an orthonormal basis `e`. -/
@[blueprint "lem:gaussian-linear-mean-square"
  (title := /-- The mean square of a linear image -/)
  (statement := /-- Let $g$ be a standard Gaussian vector in a Euclidean space $E$, let $T:E\to F$ be linear and $(e_i)$ a finite orthonormal basis of $F$. Then $\mathbb E\|Tg\|^2=\sum_i\|T^*e_i\|^2$. -/)
  (proof := /-- $\|Tg\|^2=\sum_i\langle e_i,Tg\rangle^2$, and $\langle T^*e_i,g\rangle$ has mean zero and variance $\|T^*e_i\|^2$. -/)
  (latexEnv := "lemma")]
theorem integral_norm_sq_clm_stdGaussian (T : E →L[ℝ] F) (e : OrthonormalBasis ι ℝ F) :
    ∫ x, ‖T x‖ ^ 2 ∂stdGaussian E = ∑ i, ‖(innerSL ℝ (e i)).comp T‖ ^ 2 := by
  have h (L : StrongDual ℝ E) : Integrable (fun x ↦ L x ^ 2) (stdGaussian E) ∧
      ∫ x, L x ^ 2 ∂stdGaussian E = ‖L‖ ^ 2 := by
    have hL : MemLp L 2 (stdGaussian E) := IsGaussian.memLp_dual _ L 2 (by simp)
    refine ⟨hL.integrable_sq, ?_⟩
    rw [← variance_dual_stdGaussian, variance_of_integral_eq_zero hL.aemeasurable
      (integral_strongDual_stdGaussian L)]
  have e' (x : E) : ‖T x‖ ^ 2 = ∑ i, ((innerSL ℝ (e i)).comp T) x ^ 2 := by
    rw [← e.sum_sq_norm_inner_right (T x)]
    simp
  simp only [e']
  rw [integral_finsetSum _ fun i _ ↦ (h _).1]
  exact Finset.sum_congr rfl fun i _ ↦ (h _).2

/-- The mean of `‖T g‖` for a standard Gaussian vector `g` is at most the Hilbert–Schmidt norm
of `T`. -/
@[blueprint "lem:gaussian-linear-mean"
  (title := /-- The mean norm of a linear image -/)
  (statement := /-- Under the assumptions of \cref{lem:gaussian-linear-mean-square}, $\mathbb E\|Tg\|\le(\sum_i\|T^*e_i\|^2)^{1/2}$. -/)
  (proof := /-- \cref{lem:gaussian-linear-mean-square} and $(\mathbb E\|Tg\|)^2\le\mathbb E\|Tg\|^2$. -/)
  (latexEnv := "lemma")]
theorem integral_norm_clm_stdGaussian_le (T : E →L[ℝ] F) (e : OrthonormalBasis ι ℝ F) :
    ∫ x, ‖T x‖ ∂stdGaussian E ≤ √(∑ i, ‖(innerSL ℝ (e i)).comp T‖ ^ 2) := by
  rw [← integral_norm_sq_clm_stdGaussian]
  refine Real.le_sqrt_of_sq_le ?_
  have hT : MemLp (fun x ↦ ‖T x‖) 2 (stdGaussian E) :=
    (T.comp_memLp' IsGaussian.memLp_two_id).norm
  have := variance_nonneg (fun x ↦ ‖T x‖) (stdGaussian E)
  rw [variance_eq_sub hT] at this
  simpa using this

/-- The mean norm of a standard Gaussian vector is at most the square root of the dimension. In
dimension zero both sides are zero. -/
@[blueprint "lem:gaussian-norm-mean"
  (title := /-- The mean norm of a standard Gaussian vector -/)
  (statement := /-- If $g$ is a standard Gaussian vector in a Euclidean space of dimension $k$, then $\mathbb E\|g\|\le\sqrt k$. -/)
  (proof := /-- \cref{lem:gaussian-linear-mean} for the identity map. -/)
  (latexEnv := "lemma")]
private theorem integral_norm_stdGaussian_le : ∫ x, ‖x‖ ∂stdGaussian E ≤ √(finrank ℝ E) := by
  have h := integral_norm_clm_stdGaussian_le (.id ℝ E) (stdOrthonormalBasis ℝ E)
  simpa using h

/-- `𝔼 ‖g‖` only depends on the dimension. -/
@[blueprint "lem:chi-isometry"
  (title := /-- Dependence on dimension -/)
  (statement := /-- The standard Gaussian mean norm in dimension $d$ equals that on $\mathbb R^d$. -/)
  (proof := /-- An orthonormal basis identifies the measures by a linear isometry. -/)
  (latexEnv := "lemma")]
private theorem integral_norm_stdGaussian_eq :
    ∫ x, ‖x‖ ∂stdGaussian E = ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin (finrank ℝ E))) := by
  rw [← stdGaussian_map (stdOrthonormalBasis ℝ E).repr, integral_map (by fun_prop) (by fun_prop)]
  simp

/-- **Growth of the mean norm.** The mean norm of a standard Gaussian vector grows with the dimension
at least as fast as the square root of the dimension. The smaller dimension has to be positive: from
dimension `0` to dimension `1` the mean norm grows by `√(2 / π) < 1`. -/
@[blueprint "prop:gaussian-norm-growth"
  (title := /-- Growth of the mean norm -/)
  (statement := /-- Let $g,h$ be standard Gaussian vectors in Euclidean spaces of dimensions $k$ and $l$ with $1\le l\le k$. Then $\sqrt k-\sqrt l\le\mathbb E\|g\|-\mathbb E\|h\|$. -/)
  (proof := /-- The mean norm $c_k$ depends only on the dimension. It satisfies the assumptions of \cref{lem:chi-sequence} by \cref{lem:chi-isometry,lem:chi-positive,lem:chi-recursion,lem:gaussian-norm-mean}. -/)
  (latexEnv := "proposition")]
theorem sqrt_finrank_sub_sqrt_finrank_le [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (hE : 1 ≤ finrank ℝ E) (hEF : finrank ℝ E ≤ finrank ℝ F) :
    √(finrank ℝ F) - √(finrank ℝ E) ≤ ∫ y, ‖y‖ ∂stdGaussian F - ∫ x, ‖x‖ ∂stdGaussian E := by
  rw [integral_norm_stdGaussian_eq (E := E), integral_norm_stdGaussian_eq (E := F)]
  refine sqrt_sub_sqrt_le_sub_of_mul_succ_eq
    (fun k ↦ ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin k)))
    (fun k hk ↦ integral_norm_stdGaussian_pos (by simpa using hk)) (fun k hk ↦ ?_)
    (fun k _ ↦ by simpa using integral_norm_stdGaussian_le (E := EuclideanSpace ℝ (Fin k))) hE hEF
  simpa using integral_norm_stdGaussian_mul_of_finrank_eq_add_one
    (E := EuclideanSpace ℝ (Fin k)) (F := EuclideanSpace ℝ (Fin (k + 1)))
    (by simpa using hk) (by simp)

end Norm

end ProbabilityTheory

end

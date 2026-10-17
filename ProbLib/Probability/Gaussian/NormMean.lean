/-
Copyright (c) 2026 Kei Tsukamoto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kei Tsukamoto
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Increments of sequences with `c k * c (k + 1) = k`

Let `c : ℕ → ℝ` be positive on `k ≥ 1`, satisfy `c k * c (k + 1) = k` and `c k ≤ √k` for
`k ≥ 1`. Such a sequence grows at least as fast as `√k`: every increment `c (k + 1) - c k` is at
least `√(k + 1) - √k`, so `k ↦ √k - c k` is antitone on `k ≥ 1`.

The motivating example is `c k = 𝔼 ‖g‖` for a standard Gaussian vector `g` in `ℝ^k`; the
statements here are purely real-analytic.

## Main statements

* `sqrt_succ_sub_sqrt_le_sub_of_mul_succ_eq`: `√(k + 1) - √k ≤ c (k + 1) - c k` for `k ≥ 1`.
* `sqrt_sub_sqrt_le_sub_of_mul_succ_eq`: `√n - √d ≤ c n - c d` for `1 ≤ d ≤ n`.

## Implementation notes

The proof compares `c k ^ 2` with `B k = k - 1 / 2 + 3 / (20 * k)`. The ratio `c k ^ 2 / B k`
is nondecreasing along `k, k + 2, k + 4, …` and its limsup is at most `1`, so `c k ^ 2 ≤ B k`.
The increment `c (k + 1) - c k = k / c k - c k` is decreasing in `c k`, and the value at
`c k = √(B k)` already dominates `√(k + 1) - √k`.
-/

namespace ChiMeanSequence

/-- The comparison value `x - 1 / 2 + 3 / (20 * x)` for `c k ^ 2`. -/
private noncomputable def bsq (x : ℝ) : ℝ := x - 1 / 2 + 3 / (20 * x)

private lemma bsq_ge {x : ℝ} (hx : 1 ≤ x) : x - 1 / 2 ≤ bsq x := by
  unfold bsq
  have : 0 < 3 / (20 * x) := by positivity
  linarith

private lemma bsq_pos {x : ℝ} (hx : 1 ≤ x) : 0 < bsq x := by
  have := bsq_ge hx
  linarith

/-- The polynomial inequality behind the monotonicity of `c k ^ 2 / bsq k` along `k + 2 * m`. -/
private lemma bsq_add_two {x : ℝ} (hx : 1 ≤ x) :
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
private lemma bsq_le_sub_sq_mul {x : ℝ} (hx : 1 ≤ x) :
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

/-- If `0 < x` and `x ^ 2 ≤ bsq K`, then `K / x - x ≥ √(K + 1) - √K`. -/
private lemma sqrt_succ_sub_sqrt_le_div_sub {K x : ℝ} (hK : 1 ≤ K) (hx : 0 < x)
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

private lemma succ_eq_div (hpos : ∀ k, 1 ≤ k → 0 < c k)
    (hmul : ∀ k, 1 ≤ k → c k * c (k + 1) = k) {k : ℕ} (hk : 1 ≤ k) :
    c (k + 1) = k / c k := by
  rw [eq_div_iff (hpos k hk).ne', mul_comm]
  exact hmul k hk

private lemma add_two_eq (hpos : ∀ k, 1 ≤ k → 0 < c k)
    (hmul : ∀ k, 1 ≤ k → c k * c (k + 1) = k) {k : ℕ} (hk : 1 ≤ k) :
    c (k + 2) = (k + 1) / k * c k := by
  have h1 := succ_eq_div hpos hmul hk
  have h2 := succ_eq_div hpos hmul (k := k + 1) (by omega)
  have hck := (hpos k hk).ne'
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [h2, h1]
  push_cast
  field_simp

private lemma ratio_le_ratio_add_two (hpos : ∀ k, 1 ≤ k → 0 < c k)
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

private lemma ratio_le_ratio_add_two_mul (hpos : ∀ k, 1 ≤ k → 0 < c k)
    (hmul : ∀ k, 1 ≤ k → c k * c (k + 1) = k) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    c k ^ 2 / bsq k ≤ c (k + 2 * m) ^ 2 / bsq ((k + 2 * m : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine ih.trans ?_
    have h := ratio_le_ratio_add_two hpos hmul (k := k + 2 * m) (by omega)
    rwa [show k + 2 * m + 2 = k + 2 * (m + 1) by ring] at h

private lemma sq_le_bsq (hpos : ∀ k, 1 ≤ k → 0 < c k)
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

end ChiMeanSequence

open ChiMeanSequence

/-- Let `c : ℕ → ℝ` be positive on `k ≥ 1` with `c k * c (k + 1) = k` and `c k ≤ √k`. Then
every increment of `c` dominates the corresponding increment of `√k`. -/
theorem sqrt_succ_sub_sqrt_le_sub_of_mul_succ_eq (c : ℕ → ℝ)
    (hpos : ∀ k, 1 ≤ k → 0 < c k)
    (hmul : ∀ k, 1 ≤ k → c k * c (k + 1) = k)
    (hle : ∀ k, 1 ≤ k → c k ≤ √k) (k : ℕ) (hk : 1 ≤ k) :
    √(k + 1 : ℝ) - √k ≤ c (k + 1) - c k := by
  rw [succ_eq_div hpos hmul hk]
  exact sqrt_succ_sub_sqrt_le_div_sub (by exact_mod_cast hk) (hpos k hk)
    (sq_le_bsq hpos hmul hle hk)

/-- Let `c : ℕ → ℝ` be positive on `k ≥ 1` with `c k * c (k + 1) = k` and `c k ≤ √k`. Then
`k ↦ √k - c k` is antitone on `k ≥ 1`: `√n - √d ≤ c n - c d` whenever `1 ≤ d ≤ n`. -/
theorem sqrt_sub_sqrt_le_sub_of_mul_succ_eq (c : ℕ → ℝ)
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

/-
Copyright (c) 2026 Kei Tsukamoto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kei Tsukamoto
-/
import StatsMLlib.Analysis.ChiMeanSequence
import StatsMLlib.Probability.Gaussian.NormMoment
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# The mean of the chi distribution

For a standard Gaussian vector `g` in a real inner product space `E` of dimension `k`, the
expectation `𝔼 ‖g‖` is the mean of the chi distribution with `k` degrees of freedom. This file
proves that these means satisfy `𝔼 ‖g_k‖ * 𝔼 ‖g_{k+1}‖ = k`, and deduces that `k ↦ √k - 𝔼 ‖g_k‖`
is antitone on `k ≥ 1`.

## Main definitions

* `ProbabilityTheory.stdGaussianPDFReal E`: the density `(2π)^(-k/2) exp (-‖x‖² / 2)` of
  `stdGaussian E` with respect to `volume`.

## Main results

* `ProbabilityTheory.stdGaussian_eq_withDensity`: `stdGaussian E` has density
  `stdGaussianPDFReal E` with respect to `volume`.
* `ProbabilityTheory.integral_norm_stdGaussian_pos`: `0 < 𝔼 ‖g‖` when `dim E ≥ 1`.
* `ProbabilityTheory.integral_norm_stdGaussian_mul_of_finrank_eq_add_one`:
  `𝔼 ‖g_E‖ * 𝔼 ‖g_F‖ = dim E` when `dim F = dim E + 1` and `dim E ≥ 1`.
* `ProbabilityTheory.sqrt_sub_sqrt_le_integral_norm_stdGaussian_sub`:
  `√n - √d ≤ 𝔼 ‖g_n‖ - 𝔼 ‖g_d‖` for `1 ≤ d ≤ n`.
* `ProbabilityTheory.antitoneOn_sqrt_sub_integral_norm_stdGaussian`: `k ↦ √k - 𝔼 ‖g_k‖` is
  antitone on `k ≥ 1`.
* `ProbabilityTheory.sqrt_finrank_sub_sqrt_finrank_le_integral_norm_stdGaussian_sub`: the same
  increment bound for arbitrary finite-dimensional spaces `E`, `F` with `1 ≤ dim E ≤ dim F`.

## Implementation notes

The density is identified through characteristic functions. Polar coordinates
(`MeasureTheory.integral_fun_norm_addHaar`) express `𝔼 ‖g‖` as `J k / J (k - 1)` with
`J j = ∫_{r > 0} r ^ j exp (-r² / 2) dr`, and the Gamma function recursion gives
`J (j + 2) = (j + 1) * J j`.
-/

open MeasureTheory Module Real Set
open scoped RealInnerProductSpace ENNReal

namespace ProbabilityTheory

/-! ### The density of the standard Gaussian measure -/

section Density

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The density `(2π)^(-dim E / 2) exp (-‖x‖² / 2)` of the standard Gaussian measure on `E`. -/
noncomputable def stdGaussianPDFReal (x : E) : ℝ :=
  ((2 * π) ^ ((finrank ℝ E : ℝ) / 2))⁻¹ * rexp (-‖x‖ ^ 2 / 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma stdGaussianPDFReal_nonneg (x : E) : 0 ≤ stdGaussianPDFReal E x := by
  unfold stdGaussianPDFReal
  positivity

omit [FiniteDimensional ℝ E] in
@[fun_prop]
lemma measurable_stdGaussianPDFReal : Measurable (stdGaussianPDFReal E) := by
  unfold stdGaussianPDFReal
  fun_prop

lemma integral_stdGaussianPDFReal : ∫ x, stdGaussianPDFReal E x = 1 := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (b := 1 / 2) (by norm_num)
  have hπ : π / (1 / 2) = 2 * π := by ring
  simp_rw [hπ] at h
  unfold stdGaussianPDFReal
  rw [integral_const_mul]
  simp_rw [neg_div, div_eq_inv_mul (‖_‖ ^ 2), ← neg_mul, one_div] at h ⊢
  rw [h, inv_mul_cancel₀ (by positivity)]

lemma integrable_stdGaussianPDFReal : Integrable (stdGaussianPDFReal E) :=
  Integrable.of_integral_ne_zero (by rw [integral_stdGaussianPDFReal]; exact one_ne_zero)

/-- The standard Gaussian measure has density `stdGaussianPDFReal E` with respect to `volume`. -/
theorem stdGaussian_eq_withDensity :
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
    (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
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
lemma integral_stdGaussian_eq_integral_mul (f : E → ℝ) :
    ∫ x, f x ∂stdGaussian E = ∫ x, stdGaussianPDFReal E x * f x := by
  rw [stdGaussian_eq_withDensity, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (stdGaussianPDFReal_nonneg E _), smul_eq_mul]

end Density

/-! ### Radial moments -/

/-- The radial moment `∫_{r > 0} r ^ j exp (-r² / 2) dr`. -/
private noncomputable def radialMoment (j : ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ j * rexp (-(1 / 2) * r ^ (2 : ℝ))

private lemma radialMoment_eq {j : ℝ} (hj : -1 < j) :
    radialMoment j = (1 / 2) ^ (-(j + 1) / 2) * (1 / 2) * Gamma ((j + 1) / 2) :=
  integral_rpow_mul_exp_neg_mul_rpow two_pos hj (by norm_num)

private lemma radialMoment_pos {j : ℝ} (hj : -1 < j) : 0 < radialMoment j := by
  rw [radialMoment_eq hj]
  have : 0 < Gamma ((j + 1) / 2) := Gamma_pos_of_pos (by linarith)
  positivity

private lemma radialMoment_add_two {j : ℝ} (hj : -1 < j) :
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
private lemma integral_norm_stdGaussian_mul_radialMoment (hE : 1 ≤ finrank ℝ E) :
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
theorem integral_norm_stdGaussian_pos (hE : 1 ≤ finrank ℝ E) :
    0 < ∫ x, ‖x‖ ∂stdGaussian E := by
  have h := integral_norm_stdGaussian_mul_radialMoment hE
  have hE' : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hE
  have h1 : 0 < radialMoment ((finrank ℝ E : ℝ) - 1) := radialMoment_pos (by linarith)
  have h2 : 0 < radialMoment (finrank ℝ E) := radialMoment_pos (by linarith)
  rw [← h] at h2
  exact pos_of_mul_pos_left h2 h1.le

/-- The means of consecutive chi distributions multiply to the smaller dimension. -/
theorem integral_norm_stdGaussian_mul_of_finrank_eq_add_one {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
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

/-! ### Euclidean spaces -/

section Euclidean

/-- The mean of the chi distribution with `k ≥ 1` degrees of freedom is positive. -/
theorem integral_norm_stdGaussian_euclideanSpace_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin k)) :=
  integral_norm_stdGaussian_pos (by simpa using hk)

/-- `c k * c (k + 1) = k` for the chi means `c k = 𝔼 ‖g_k‖`. -/
theorem integral_norm_stdGaussian_euclideanSpace_mul_succ {k : ℕ} (hk : 1 ≤ k) :
    (∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin k))) *
      (∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin (k + 1)))) = k := by
  simpa using integral_norm_stdGaussian_mul_of_finrank_eq_add_one
    (E := EuclideanSpace ℝ (Fin k)) (F := EuclideanSpace ℝ (Fin (k + 1)))
    (by simpa using hk) (by simp)

/-- `√(k + 1) - √k ≤ 𝔼 ‖g_{k+1}‖ - 𝔼 ‖g_k‖` for `k ≥ 1`. -/
theorem sqrt_succ_sub_sqrt_le_integral_norm_stdGaussian_sub {k : ℕ} (hk : 1 ≤ k) :
    √(k + 1 : ℝ) - √k ≤ ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin (k + 1))) -
      ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin k)) :=
  _root_.sqrt_succ_sub_sqrt_le_sub_of_mul_succ_eq
    (fun k ↦ ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin k)))
    (fun _ hk ↦ integral_norm_stdGaussian_euclideanSpace_pos hk)
    (fun _ hk ↦ integral_norm_stdGaussian_euclideanSpace_mul_succ hk)
    (fun k _ ↦ by simpa using integral_norm_stdGaussian_euclideanSpace_le (ι := Fin k)) k hk

/-- `√n - √d ≤ 𝔼 ‖g_n‖ - 𝔼 ‖g_d‖` for `1 ≤ d ≤ n`. -/
theorem sqrt_sub_sqrt_le_integral_norm_stdGaussian_sub {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    √(n : ℝ) - √d ≤ ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) -
      ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
  _root_.sqrt_sub_sqrt_le_sub_of_mul_succ_eq
    (fun k ↦ ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin k)))
    (fun _ hk ↦ integral_norm_stdGaussian_euclideanSpace_pos hk)
    (fun _ hk ↦ integral_norm_stdGaussian_euclideanSpace_mul_succ hk)
    (fun k _ ↦ by simpa using integral_norm_stdGaussian_euclideanSpace_le (ι := Fin k)) hd hdn

/-- `k ↦ √k - 𝔼 ‖g_k‖` is antitone on `k ≥ 1`. -/
theorem antitoneOn_sqrt_sub_integral_norm_stdGaussian :
    AntitoneOn (fun k : ℕ ↦ √(k : ℝ) - ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin k)))
      (Ici 1) := by
  intro d hd n _ hdn
  have := sqrt_sub_sqrt_le_integral_norm_stdGaussian_sub hd hdn
  simp only
  linarith

end Euclidean

/-! ### General finite-dimensional spaces -/

section General

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- `𝔼 ‖g‖` only depends on the dimension of `E`. -/
lemma integral_norm_stdGaussian_eq_euclideanSpace :
    ∫ x, ‖x‖ ∂stdGaussian E = ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin (finrank ℝ E))) := by
  rw [← stdGaussian_map (stdOrthonormalBasis ℝ E).repr, integral_map (by fun_prop) (by fun_prop)]
  simp

/-- `√(dim F) - √(dim E) ≤ 𝔼 ‖g_F‖ - 𝔼 ‖g_E‖` for `1 ≤ dim E ≤ dim F`. -/
theorem sqrt_finrank_sub_sqrt_finrank_le_integral_norm_stdGaussian_sub
    (hE : 1 ≤ finrank ℝ E) (hEF : finrank ℝ E ≤ finrank ℝ F) :
    √(finrank ℝ F : ℝ) - √(finrank ℝ E : ℝ) ≤
      ∫ y, ‖y‖ ∂stdGaussian F - ∫ x, ‖x‖ ∂stdGaussian E := by
  rw [integral_norm_stdGaussian_eq_euclideanSpace (E := E),
    integral_norm_stdGaussian_eq_euclideanSpace (E := F)]
  exact sqrt_sub_sqrt_le_integral_norm_stdGaussian_sub hE hEF

end General

end ProbabilityTheory

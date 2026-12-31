/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, The ProbLib contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian

import Architect
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Sub-exponential random variables

For `b * |t| ≤ 1` a sub-exponential variable `X` has `exp (t * X)` integrable with expectation
at most `exp (v * t ^ 2 / 2)`. The case `b = 0` gives `ProbabilityTheory.HasSubgaussianMGF`.
On a probability space, centring a product of two sub-Gaussian variables gives a sub-exponential
variable even if the factors are dependent. We use Lean's convention `x / 0 = 0` in tail bounds.

## Main definitions

* `ProbabilityTheory.HasSubexponentialMGF`: sub-exponential variables with parameters `v` and `b`.

## Main statements

* `ProbabilityTheory.HasSubexponentialMGF.measureReal_ge_le`: the tail bound
  `exp (-ε ^ 2 / (2 * (v + b * ε)))`.
* `ProbabilityTheory.HasSubexponentialMGF.measureReal_ge_le_exp_neg_min`: the tail bound
  `exp (-min (ε ^ 2 / (2 * v)) (ε / (2 * b)))`.
* `ProbabilityTheory.HasSubexponentialMGF.measureReal_abs_sum_mul_ge_le_of_iIndepFun`:
  Bernstein's inequality for weighted sums.
* `ProbabilityTheory.hasSubexponentialMGF_sub_integral_of_integral_exp_le`: variables with a finite
  exponential moment.
* `ProbabilityTheory.HasSubgaussianMGF.hasSubexponentialMGF_mul_sub_integral`: products of
  sub-Gaussian variables.

## References

* [R. Vershynin, *High-Dimensional Probability*][vershynin2018], §2.7 and §2.8

## Sources

The bound for the exponential moment of the square of a sub-Gaussian variable, by comparison with a
Gaussian variable, is adapted from TauCeti, commit 5d07c80, file
`TauCeti/Probability/Moments/SubGaussian/ExponentialMoments.lean`; modified by the ProbLib
contributors. The other proofs were written for this library.

## Tags

sub-exponential, Bernstein inequality, sub-Gaussian, concentration
-/

@[expose] public section

open MeasureTheory Real
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X Y : Ω → ℝ} {v v' b b' c : ℝ≥0}

/-- A real random variable `X` is **sub-exponential** with parameters `v` and `b` if
`E exp (t X) ≤ exp (v t² / 2)` for all `t` with `b |t| ≤ 1`, where the exponential is integrable. On a
probability space this implies `E X = 0`. For `b = 0` this is `HasSubgaussianMGF X v μ`. At `t = 0`
the definition forces `μ` to have mass at most `1`. -/
@[blueprint "def:subexponential"
  (title := /-- Sub-exponential random variable -/)
  (statement := /-- Let $v,b\ge0$. A real random variable $X$ is sub-exponential with parameters $(v,b)$ if $e^{tX}$ is integrable and $\mathbb Ee^{tX}\le e^{vt^2/2}$ for all $t\in\mathbb R$ with $b|t|\le1$. For $b=0$ this means that $X$ is sub-Gaussian with variance proxy $v$. -/)]
structure HasSubexponentialMGF (X : Ω → ℝ) (v b : ℝ≥0) (μ : Measure Ω := by volume_tac) :
    Prop where
  /-- The exponentials are integrable in the range of parameters. -/
  integrable_exp_mul : ∀ t : ℝ, b * |t| ≤ 1 → Integrable (fun ω ↦ exp (t * X ω)) μ
  /-- The bound for the moment generating function. -/
  mgf_le : ∀ t : ℝ, b * |t| ≤ 1 → mgf X μ t ≤ exp (v * t ^ 2 / 2)

/-- A sub-Gaussian variable is sub-exponential for every value of the second parameter. -/
@[blueprint "lem:subgaussian-subexponential"
  (title := /-- Sub-Gaussian variables are sub-exponential -/)
  (statement := /-- A sub-Gaussian random variable with variance proxy $v$ is sub-exponential, \cref{def:subexponential}, with parameters $(v,b)$ for every $b\ge0$. -/)
  (proof := /-- The bound for the moment generating function holds for all $t$. -/)
  (latexEnv := "lemma")]
theorem HasSubgaussianMGF.hasSubexponentialMGF (h : HasSubgaussianMGF X v μ) (b : ℝ≥0) :
    HasSubexponentialMGF X v b μ :=
  ⟨fun t _ ↦ h.integrable_exp_mul t, fun t _ ↦ h.mgf_le t⟩

/-- For `b = 0` the sub-exponential variables are the sub-Gaussian ones. -/
@[blueprint "lem:subexponential-zero"
  (title := /-- Second parameter zero -/)
  (statement := /-- A random variable is sub-exponential, \cref{def:subexponential}, with parameters $(v,0)$ if and only if it is sub-Gaussian with variance proxy $v$. -/)
  (proof := /-- The condition $0\cdot|t|\le1$ holds for all $t$. -/)
  (latexEnv := "lemma")]
theorem hasSubexponentialMGF_zero_iff :
    HasSubexponentialMGF X v 0 μ ↔ HasSubgaussianMGF X v μ :=
  ⟨fun h ↦ ⟨fun t ↦ h.integrable_exp_mul t (by simp), fun t ↦ h.mgf_le t (by simp)⟩,
    fun h ↦ h.hasSubexponentialMGF 0⟩

namespace HasSubexponentialMGF

/-- A sub-exponential variable is almost everywhere measurable. -/
-- leanbrowse: supporting = routine properties
@[blueprint "lem:subexponential-measurable"
  (title := /-- Measurability -/)
  (statement := /-- A sub-exponential random variable, \cref{def:subexponential}, is almost everywhere measurable. -/)
  (proof := /-- It is a multiple of the logarithm of an integrable function. -/)
  (latexEnv := "lemma")]
theorem aemeasurable (h : HasSubexponentialMGF X v b μ) : AEMeasurable X μ := by
  have hb : (0 : ℝ) ≤ b := b.val_nonneg
  refine aemeasurable_of_aemeasurable_exp_mul (t := ((b : ℝ) + 1)⁻¹) (by positivity)
    (h.integrable_exp_mul _ ?_).aemeasurable
  rw [abs_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_one (by positivity)]
  linarith

/-- The measure is finite. -/
-- leanbrowse: supporting = routine properties
@[blueprint "lem:subexponential-finite"
  (title := /-- The measure is finite -/)
  (statement := /-- If there is a sub-exponential random variable, \cref{def:subexponential}, for a measure, then the measure is finite. -/)
  (proof := /-- At $t=0$ the constant $1$ is integrable and the bound gives total mass at most $1$. -/)
  (latexEnv := "lemma")]
theorem isFiniteMeasure (h : HasSubexponentialMGF X v b μ) : IsFiniteMeasure μ := by
  have h0 := h.integrable_exp_mul 0 (by simp)
  simp only [zero_mul, exp_zero] at h0
  exact (integrable_const_iff.1 h0).resolve_left one_ne_zero

/-- The parameters may be enlarged. -/
-- leanbrowse: supporting = routine properties
@[blueprint "lem:subexponential-mono"
  (title := /-- Larger parameters -/)
  (statement := /-- If $X$ is sub-exponential, \cref{def:subexponential}, with parameters $(v,b)$, and $v\le v'$, $b\le b'$, then it is sub-exponential with parameters $(v',b')$. -/)
  (proof := /-- The range of $t$ becomes smaller and the bound larger. -/)
  (latexEnv := "lemma")]
theorem mono (h : HasSubexponentialMGF X v b μ) (hv : v ≤ v') (hb : b ≤ b') :
    HasSubexponentialMGF X v' b' μ := by
  have ht {t : ℝ} (ht : b' * |t| ≤ 1) : b * |t| ≤ 1 :=
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hb) (abs_nonneg t)).trans ht
  refine ⟨fun t h1 ↦ h.integrable_exp_mul t (ht h1), fun t h1 ↦ (h.mgf_le t (ht h1)).trans ?_⟩
  gcongr

/-- Multiples of a sub-exponential variable. -/
-- leanbrowse: supporting = routine properties
@[blueprint "lem:subexponential-mul"
  (title := /-- Multiples -/)
  (statement := /-- If $X$ is sub-exponential, \cref{def:subexponential}, with parameters $(v,b)$ and $r\in\mathbb R$, then $rX$ is sub-exponential with parameters $(r^2v,|r|b)$. -/)
  (proof := /-- Replace $t$ by $rt$. -/)
  (latexEnv := "lemma")]
protected theorem const_mul (h : HasSubexponentialMGF X v b μ) (r : ℝ) :
    HasSubexponentialMGF (fun ω ↦ r * X ω) (‖r‖₊ ^ 2 * v) (‖r‖₊ * b) μ := by
  have ht {t : ℝ} (ht : (‖r‖₊ * b : ℝ≥0) * |t| ≤ 1) : b * |t * r| ≤ 1 := by
    rw [NNReal.coe_mul, coe_nnNorm, norm_eq_abs] at ht
    rw [abs_mul]
    linarith
  refine ⟨fun t h1 ↦ ?_, fun t h1 ↦ ?_⟩
  · simpa only [mul_assoc] using h.integrable_exp_mul (t * r) (ht h1)
  · have h2 := h.mgf_le (t * r) (ht h1)
    simp only [mgf, mul_assoc] at h2 ⊢
    refine h2.trans_eq ?_
    simp only [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm, norm_eq_abs, sq_abs]
    congr 1
    ring

/-- The negative of a sub-exponential variable. -/
-- leanbrowse: supporting = routine properties
@[blueprint "lem:subexponential-neg"
  (title := /-- Change of sign -/)
  (statement := /-- If $X$ is sub-exponential, \cref{def:subexponential}, then $-X$ is sub-exponential with the same parameters. -/)
  (proof := /-- \Cref{lem:subexponential-mul} with $r=-1$. -/)
  (latexEnv := "lemma")]
protected theorem neg (h : HasSubexponentialMGF X v b μ) :
    HasSubexponentialMGF (fun ω ↦ -X ω) v b μ := by
  simpa using h.const_mul (-1)

/-- Sums of independent sub-exponential variables with a common second parameter. -/
@[blueprint "lem:subexponential-sum"
  (title := /-- Independent sums -/)
  (statement := /-- Let $X_1,\dots,X_n$ be independent, and $X_i$ sub-exponential, \cref{def:subexponential}, with parameters $(v_i,b)$. Then $\sum_iX_i$ is sub-exponential with parameters $(\sum_iv_i,b)$. -/)
  (proof := /-- The moment generating function of the sum is the product of the moment generating functions. -/)
  (latexEnv := "lemma")]
theorem sum_of_iIndepFun {ι : Type*} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {v : ι → ℝ≥0}
    {s : Finset ι} (h : ∀ i ∈ s, HasSubexponentialMGF (X i) (v i) b μ) :
    HasSubexponentialMGF (fun ω ↦ ∑ i ∈ s, X i ω) (∑ i ∈ s, v i) b μ := by
  have hi : iIndepFun (fun i : s ↦ X i) μ := h_indep.precomp Subtype.val_injective
  have hm (i : s) : AEMeasurable (X i) μ := (h i i.property).aemeasurable
  have hsum (ω : Ω) : ∑ i ∈ s, X i ω = (∑ i : s, X i) ω := by
    rw [Finset.sum_apply, Finset.sum_coe_sort s fun i ↦ X i ω]
  have hmgf (t : ℝ) := hi.mgf_sum₀ (t := t) hm Finset.univ
  have := h_indep.isProbabilityMeasure
  simp only [hsum]
  refine ⟨fun t ht ↦ mgf_pos_iff.1 (hmgf t ▸ Finset.prod_pos fun (i : s) _ ↦
    mgf_pos ((h i i.property).integrable_exp_mul t ht)), fun t ht ↦ ?_⟩
  refine (hmgf t).trans_le ((Finset.prod_le_prod₀ (fun i _ ↦ mgf_nonneg)
    fun (i : s) _ ↦ (h i i.property).mgf_le t ht).trans_eq ?_)
  rw [← exp_sum, NNReal.coe_sum, Finset.sum_mul, Finset.sum_div,
    Finset.sum_coe_sort s fun i ↦ (v i : ℝ) * t ^ 2 / 2]

/-- **Tail of a sub-exponential variable.** For `ε ≥ 0` the measure of `X ≥ ε` is at most
`exp (-ε ^ 2 / (2 * (v + b * ε)))`. If `v = 0` and `b * ε = 0`, the bound is `1`. -/
@[blueprint "thm:subexponential-tail"
  (title := /-- Tail of a sub-exponential variable -/)
  (statement := /-- Let $X$ be sub-exponential, \cref{def:subexponential}, with parameters $(v,b)$. Then $\mathbb P(X\ge\varepsilon)\le\exp\bigl(-\frac{\varepsilon^2}{2(v+b\varepsilon)}\bigr)$ for every $\varepsilon\ge0$, using $x/0=0$ throughout. -/)
  (proof := /-- Chernoff's bound with $t=\varepsilon/(v+b\varepsilon)$, which satisfies $bt\le1$. The measure is finite by \cref{lem:subexponential-finite}. -/)
  (latexEnv := "theorem")]
theorem measureReal_ge_le (h : HasSubexponentialMGF X v b μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ X ω} ≤ exp (-ε ^ 2 / (2 * (v + b * ε))) := by
  have := h.isFiniteMeasure
  have hD : 0 ≤ v + b * ε := by positivity
  have hb : b * |ε / (v + b * ε)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), ← mul_div_assoc]
    exact div_le_one_of_le₀ (le_add_of_nonneg_left v.val_nonneg) hD
  refine (measure_ge_le_exp_mul_mgf ε (t := ε / (v + b * ε)) (by positivity)
    (h.integrable_exp_mul _ hb)).trans
    ((mul_le_mul_of_nonneg_left (h.mgf_le _ hb) (exp_pos _).le).trans ?_)
  rw [← exp_add, exp_le_exp]
  rcases hD.eq_or_lt with h0 | h0
  · simp [← h0]
  have h1 : v * (ε / (v + b * ε)) ^ 2 ≤ ε ^ 2 / (v + b * ε) := by
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) h0]
    have : (v : ℝ) ≤ v + b * ε := le_add_of_nonneg_right (by positivity)
    calc v * ε ^ 2 * (v + b * ε) ≤ (v + b * ε) * ε ^ 2 * (v + b * ε) := by gcongr
      _ = _ := by ring
  have h2 : -ε ^ 2 / (2 * (v + b * ε)) = -(ε ^ 2 / (v + b * ε)) / 2 := by
    rw [mul_comm, ← div_div, neg_div]
  have h3 : -(ε / (v + b * ε)) * ε = -(ε ^ 2 / (v + b * ε)) := by ring
  rw [h2, h3]
  linarith

/-- **Two-sided tail of a sub-exponential variable.** If `v = 0` and `b * ε = 0`, the bound is
`2`. -/
@[blueprint "cor:subexponential-tail-abs"
  (title := /-- Two-sided tail of a sub-exponential variable -/)
  (statement := /-- In the situation of \cref{thm:subexponential-tail}, $\mathbb P(|X|\ge\varepsilon)\le2\exp\bigl(-\frac{\varepsilon^2}{2(v+b\varepsilon)}\bigr)$. -/)
  (proof := /-- Apply \cref{thm:subexponential-tail} to $X$ and to $-X$, \cref{lem:subexponential-neg}. -/)
  (latexEnv := "corollary")]
theorem measureReal_abs_ge_le (h : HasSubexponentialMGF X v b μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |X ω|} ≤ 2 * exp (-ε ^ 2 / (2 * (v + b * ε))) := by
  have := h.isFiniteMeasure
  calc μ.real {ω | ε ≤ |X ω|} ≤ μ.real {ω | ε ≤ X ω} + μ.real {ω | ε ≤ -X ω} :=
        (measureReal_mono fun ω hω ↦ by simpa [le_abs] using hω).trans (measureReal_union_le _ _)
    _ ≤ _ := by rw [two_mul]; exact add_le_add (h.measureReal_ge_le hε) (h.neg.measureReal_ge_le hε)

/-- **Tail of a sub-exponential variable with two regimes.** For `ε ≥ 0` the measure of `X ≥ ε` is at most
`exp (-min (ε ^ 2 / (2 * v)) (ε / (2 * b)))`. For `v`, `b` and `ε` positive this improves
`measureReal_ge_le`. If any is zero the bound is `1`. -/
@[blueprint "thm:subexponential-tail-min"
  (title := /-- Two regimes of the tail -/)
  (statement := /-- Let $X$ be sub-exponential, \cref{def:subexponential}, with parameters $v,b\ge0$. With $x/0=0$, $\mathbb P(X\ge\varepsilon)\le\exp\bigl(-\min\bigl(\frac{\varepsilon^2}{2v},\frac{\varepsilon}{2b}\bigr)\bigr)$ for every $\varepsilon\ge0$. -/)
  (proof := /-- Chernoff's bound with $t=\varepsilon/v$ if $b\varepsilon\le v$, and with $t=1/b$ otherwise. The measure is finite by \cref{lem:subexponential-finite}. -/)
  (latexEnv := "theorem")]
theorem measureReal_ge_le_exp_neg_min (h : HasSubexponentialMGF X v b μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ X ω} ≤ exp (-min (ε ^ 2 / (2 * v)) (ε / (2 * b))) := by
  have := h.isFiniteMeasure
  have key (t : ℝ) (h0 : 0 ≤ t) (h1 : b * t ≤ 1) :
      μ.real {ω | ε ≤ X ω} ≤ exp (-t * ε + v * t ^ 2 / 2) := by
    have h2 : b * |t| ≤ 1 := by rwa [abs_of_nonneg h0]
    rw [exp_add]
    exact (measure_ge_le_exp_mul_mgf ε h0 (h.integrable_exp_mul t h2)).trans
      (mul_le_mul_of_nonneg_left (h.mgf_le t h2) (exp_pos _).le)
  rcases eq_or_ne v 0 with rfl | hv
  · refine (key 0 le_rfl (by simp)).trans (exp_le_exp.2 ?_)
    simp
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  rcases le_total (b * ε) v with hc | hc
  · refine (key (ε / v) (by positivity) ?_).trans (exp_le_exp.2 ?_)
    · rwa [← mul_div_assoc, div_le_one hv0]
    refine le_trans (le_of_eq ?_) (neg_le_neg (min_le_left _ _))
    field_simp
    ring
  · have hb0 : (0 : ℝ) < b := pos_of_mul_pos_left (hv0.trans_le hc) hε
    refine (key (b : ℝ)⁻¹ (by positivity) (mul_inv_cancel₀ hb0.ne').le).trans (exp_le_exp.2 ?_)
    refine le_trans ?_ (neg_le_neg (min_le_right _ _))
    have h2 : v * (b : ℝ)⁻¹ ^ 2 ≤ ε / b := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hb0]
      nlinarith
    have h3 : ε / (2 * b) = ε / b / 2 := by rw [mul_comm, div_div]
    have h4 : -(b : ℝ)⁻¹ * ε = -(ε / b) := by ring
    rw [h3, h4]
    linarith

/-- **Two-sided tail with two regimes.** If `v = 0` or `b = 0`, the bound is `2`. -/
@[blueprint "cor:subexponential-tail-min-abs"
  (title := /-- Two regimes of the two-sided tail -/)
  (statement := /-- In the situation of \cref{thm:subexponential-tail-min}, $\mathbb P(|X|\ge\varepsilon)\le2\exp\bigl(-\min\bigl(\frac{\varepsilon^2}{2v},\frac{\varepsilon}{2b}\bigr)\bigr)$. -/)
  (proof := /-- Apply \cref{thm:subexponential-tail-min} to $X$ and to $-X$, \cref{lem:subexponential-neg}. -/)
  (latexEnv := "corollary")]
theorem measureReal_abs_ge_le_exp_neg_min (h : HasSubexponentialMGF X v b μ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |X ω|} ≤ 2 * exp (-min (ε ^ 2 / (2 * v)) (ε / (2 * b))) := by
  have := h.isFiniteMeasure
  calc μ.real {ω | ε ≤ |X ω|} ≤ μ.real {ω | ε ≤ X ω} + μ.real {ω | ε ≤ -X ω} :=
        (measureReal_mono fun ω hω ↦ by simpa [le_abs] using hω).trans (measureReal_union_le _ _)
    _ ≤ _ := by
        rw [two_mul]
        exact add_le_add (h.measureReal_ge_le_exp_neg_min hε)
          (h.neg.measureReal_ge_le_exp_neg_min hε)

/-- For `u ≥ 0` the set where `X` exceeds `√(2 * v * u) + 2 * b * u` has measure at most `exp (-u)`. -/
@[blueprint "cor:subexponential-tail-inverse"
  (title := /-- Quantiles of a sub-exponential variable -/)
  (statement := /-- Let $X$ be sub-exponential, \cref{def:subexponential}, with parameters $(v,b)$. Then $\mathbb P\bigl(X>\sqrt{2vu}+2bu\bigr)\le e^{-u}$ for every $u\ge0$. -/)
  (proof := /-- For $\varepsilon=\sqrt{2vu}+2bu$ we have $\varepsilon^2\ge2u(v+b\varepsilon)$, so \cref{thm:subexponential-tail} applies if $v+b\varepsilon>0$. The case $u=0$ is trivial. If $u>0$ and $v+b\varepsilon=0$, then $v=b=0$, and $X=0$ almost surely by \cref{lem:subexponential-zero}. -/)
  (latexEnv := "corollary")]
theorem measureReal_sqrt_add_lt_le (h : HasSubexponentialMGF X v b μ) {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | √(2 * v * u) + 2 * b * u < X ω} ≤ exp (-u) := by
  have := h.isFiniteMeasure
  set ε := √(2 * v * u) + 2 * b * u with hεd
  have hε : 0 ≤ ε := by positivity
  rcases hu.eq_or_lt with rfl | hu'
  · refine (measureReal_mono (Set.ofPred_subset_ofPred.2 fun ω hω ↦ hω.le)).trans
      ((h.measureReal_ge_le hε).trans ?_)
    simp [hεd]
  rcases (by positivity : 0 ≤ v + b * ε).eq_or_lt with h0 | h0
  · have h1 : 0 ≤ b * ε := by positivity
    have hv : (v : ℝ) = 0 := le_antisymm (by linarith) v.val_nonneg
    have h2 : (b : ℝ) * (2 * b * u) = 0 := by
      rw [hv, zero_add, hεd, hv, mul_zero, zero_mul, sqrt_zero, zero_add] at h0
      exact h0.symm
    obtain rfl : v = 0 := by exact_mod_cast hv
    obtain rfl : b = 0 := by simpa [hu'.ne'] using h2
    have h3 := (hasSubexponentialMGF_zero_iff.1 h).ae_eq_zero_of_hasSubgaussianMGF_zero
    have h4 : μ {ω | ε < X ω} = 0 :=
      measure_mono_null (fun ω hω ↦ (hε.trans_lt hω).ne') (ae_iff.1 h3)
    rw [measureReal_def, h4]
    exact (exp_pos _).le
  · refine (measureReal_mono (Set.ofPred_subset_ofPred.2 fun ω hω ↦ hω.le)).trans
      ((h.measureReal_ge_le hε).trans (exp_le_exp.2 ?_))
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    have h1 : √(2 * v * u) ^ 2 = 2 * v * u := sq_sqrt (by positivity)
    have h2 : 0 ≤ b * u * √(2 * v * u) := by positivity
    have h3 : 0 ≤ (b * u : ℝ) ^ 2 := by positivity
    rw [hεd]
    nlinarith

/-- **Bernstein's inequality for weighted sums** of independent sub-exponential variables. The
number `B` is a bound for `|a i| * b i`. If all proxies `v i` with `a i ≠ 0` and `B * ε` vanish,
the bound is `2`. -/
@[blueprint "thm:bernstein-subexponential"
  (title := /-- Bernstein's inequality for sub-exponential variables -/)
  (statement := /-- Let $X_1,\dots,X_n$ be independent, and $X_i$ sub-exponential, \cref{def:subexponential}, with parameters $(v_i,b_i)$. Let $a\in\mathbb R^n$ and $|a_i|b_i\le B$ for all $i$. For every $\varepsilon\ge0$ (with $x/0=0$), $\mathbb P\Bigl(\Bigl|\sum_ia_iX_i\Bigr|\ge\varepsilon\Bigr)\le2\exp\Bigl(-\frac{\varepsilon^2}{2(\sum_ia_i^2v_i+B\varepsilon)}\Bigr)$. -/)
  (proof := /-- By \cref{lem:subexponential-mul,lem:subexponential-mono,lem:subexponential-sum} the sum is sub-exponential with parameters $(\sum_ia_i^2v_i,B)$. Apply \cref{cor:subexponential-tail-abs}. -/)
  (latexEnv := "theorem")]
theorem measureReal_abs_sum_mul_ge_le_of_iIndepFun {ι : Type*} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {v b : ι → ℝ≥0} {s : Finset ι}
    (h : ∀ i ∈ s, HasSubexponentialMGF (X i) (v i) (b i) μ) {a : ι → ℝ} {B : ℝ≥0}
    (hB : ∀ i ∈ s, |a i| * b i ≤ B) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ s, a i * X i ω|} ≤
      2 * exp (-ε ^ 2 / (2 * (∑ i ∈ s, a i ^ 2 * v i + B * ε))) := by
  have h1 := sum_of_iIndepFun (h_indep.comp (fun i x ↦ a i * x) fun i ↦ measurable_const_mul (a i))
    (s := s) fun i hi ↦ ((h i hi).const_mul (a i)).mono le_rfl
      (NNReal.coe_le_coe.1 (by simpa using hB i hi) : ‖a i‖₊ * b i ≤ B)
  simpa using h1.measureReal_abs_ge_le hε

/-- Sub-exponential variables are integrable. -/
-- leanbrowse: supporting = routine properties
@[blueprint "lem:subexponential-integrable"
  (title := /-- Integrability -/)
  (statement := /-- Sub-exponential variables, \cref{def:subexponential}, are integrable. -/)
  (proof := /-- For $s=1/(b+1)$ we have $s|X|\le e^{sX}+e^{-sX}$. -/)
  (latexEnv := "lemma")]
theorem integrable (h : HasSubexponentialMGF X v b μ) : Integrable X μ := by
  set s : ℝ := ((b : ℝ) + 1)⁻¹
  have hs : 0 < s := by positivity
  have hbs : b * |s| ≤ 1 := by
    rw [abs_of_pos hs, ← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have hi := (h.integrable_exp_mul s hbs).add (h.integrable_exp_mul (-s) (by rwa [abs_neg]))
  refine (hi.const_mul s⁻¹).mono' h.aemeasurable.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  rw [norm_eq_abs, le_inv_mul_iff₀ hs, ← abs_of_pos hs, ← abs_mul, abs_of_pos hs, Pi.add_apply]
  refine abs_le'.2 ⟨?_, ?_⟩
  · linarith [add_one_le_exp (s * X ω), exp_pos (-s * X ω)]
  · linarith [add_one_le_exp (-s * X ω), exp_pos (s * X ω)]

/-- On a probability space the mean is nonpositive. -/
@[blueprint "lem:subexp-mean-nonpos"
  (title := /-- Sign of the mean -/)
  (statement := /-- Under a probability measure, \cref{def:subexponential} implies $\mathbb EX\le0$. -/)
  (proof := /-- If $m=\mathbb EX>0$, take $t=\min(1/(b+1),m/(v+1))$. By \cref{lem:subexponential-integrable} and Jensen, $tm\le vt^2/2$, contradicting $(v+1)t\le m$. -/)
  (latexEnv := "lemma")]
private theorem integral_nonpos [IsProbabilityMeasure μ] (h : HasSubexponentialMGF X v b μ) :
    ∫ ω, X ω ∂μ ≤ 0 := by
  by_contra! hm
  set m := ∫ ω, X ω ∂μ
  have hv : (0 : ℝ) ≤ v := v.val_nonneg
  set t : ℝ := min ((b : ℝ) + 1)⁻¹ (m / (v + 1))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have hbt : b * |t| ≤ 1 := by
    rw [abs_of_pos ht]
    calc (b : ℝ) * t ≤ (b + 1) * ((b : ℝ) + 1)⁻¹ := by
          gcongr
          · linarith
          · exact min_le_left _ _
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have h1 := convexOn_exp.map_integral_le (μ := μ) (f := fun ω ↦ t * X ω)
    continuous_exp.continuousOn isClosed_univ (.of_forall fun _ ↦ Set.mem_univ _)
    (h.integrable.const_mul t) (h.integrable_exp_mul t hbt)
  rw [integral_const_mul] at h1
  have h2 : t * m ≤ v * t ^ 2 / 2 := exp_le_exp.1 (h1.trans (h.mgf_le t hbt))
  have h3 : m ≤ v * t / 2 := le_of_mul_le_mul_left (by linarith) ht
  have h4 : (v + 1) * t ≤ m := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  linarith

/-- Sub-exponential variables on probability spaces are centred. -/
@[blueprint "lem:subexponential-centred"
  (title := /-- Sub-exponential variables are centred -/)
  (statement := /-- If $X$ is sub-exponential for a probability measure, \cref{def:subexponential}, then $\mathbb EX=0$. -/)
  (proof := /-- Apply \cref{lem:subexp-mean-nonpos} to $X$ and to $-X$ using \cref{lem:subexponential-neg}. -/)
  (latexEnv := "lemma")]
theorem integral_eq_zero [IsProbabilityMeasure μ] (h : HasSubexponentialMGF X v b μ) :
    ∫ ω, X ω ∂μ = 0 := by
  have h1 := h.neg.integral_nonpos
  rw [integral_neg] at h1
  exact le_antisymm h.integral_nonpos (by linarith)

/-- A symmetric exponential majorant for the square. -/
@[blueprint "lem:symmetric-exp-square"
  (title := /-- A symmetric exponential bound -/)
  (statement := /-- For real $x$, $x^2\le e^x+e^{-x}-2$. -/)
  (proof := /-- Use $|x/2|\le|\sinh(x/2)|$ and $\cosh x=1+2\sinh^2(x/2)$. -/)
  (latexEnv := "lemma")]
private theorem sq_le_exp_add_exp_neg_sub_two (x : ℝ) : x ^ 2 ≤ exp x + exp (-x) - 2 := by
  have h1 : |x / 2| ≤ |sinh (x / 2)| := by
    rw [abs_sinh]
    exact self_le_sinh_iff.2 (abs_nonneg _)
  have h2 := sq_le_sq.2 h1
  have h3 : cosh x = 2 * sinh (x / 2) ^ 2 + 1 := by
    rw [show cosh x = cosh (2 * (x / 2)) by ring_nf, cosh_two_mul, cosh_sq]
    ring
  rw [cosh_eq] at h3
  linarith

/-- The square of a sub-exponential variable is integrable, and there is a bound for its expectation
which is not yet optimal. -/
@[blueprint "lem:subexp-square-error"
  (title := /-- Second moment at a positive scale -/)
  (statement := /-- Under \cref{def:subexponential}, for $t>0$, $bt\le1$, $vt^2\le2$, $X^2$ is integrable and $\int X^2\,d\mu\le v+v^2t^2/2+2(1-\mu(\Omega))/t^2$. -/)
  (proof := /-- Integrate \cref{lem:symmetric-exp-square} at $tX$ and use $e^u\le1+u+u^2$ for $0\le u\le1$. -/)
  (latexEnv := "lemma")]
private theorem integral_sq_le_add (h : HasSubexponentialMGF X v b μ) {t : ℝ} (ht0 : 0 < t)
    (ht : b * t ≤ 1) (hvt : v * t ^ 2 / 2 ≤ 1) :
    Integrable (fun ω ↦ X ω ^ 2) μ ∧ ∫ ω, X ω ^ 2 ∂μ ≤
      v + v ^ 2 / 2 * t ^ 2 + 2 * (1 - μ.real Set.univ) / t ^ 2 := by
  have := h.isFiniteMeasure
  have hX := h.aemeasurable
  have ht1 : b * |t| ≤ 1 := by rwa [abs_of_pos ht0]
  have ht2 : b * |(-t)| ≤ 1 := by rwa [abs_neg]
  have hi1 := h.integrable_exp_mul t ht1
  have hi2 := h.integrable_exp_mul (-t) ht2
  have hpt (ω : Ω) : t ^ 2 * X ω ^ 2 ≤ exp (t * X ω) + exp (-t * X ω) - 2 := by
    rw [← mul_pow, neg_mul]
    exact sq_le_exp_add_exp_neg_sub_two _
  have hi3 := (hi1.add hi2).sub (integrable_const (2 : ℝ))
  have hi : Integrable (fun ω ↦ t ^ 2 * X ω ^ 2) μ :=
    hi3.mono' (by fun_prop) (.of_forall fun ω ↦ by
      rw [norm_of_nonneg (by positivity)]; exact hpt ω)
  have ht3 : t ^ 2 ≠ 0 := by positivity
  refine ⟨(integrable_const_mul_iff (IsUnit.mk0 _ ht3) _).1 hi, ?_⟩
  have h1 := integral_mono hi hi3 hpt
  simp only [Pi.sub_apply, Pi.add_apply] at h1
  rw [integral_const_mul, integral_sub (f := fun ω ↦ exp (t * X ω) + exp (-t * X ω))
    (hi1.add hi2) (integrable_const _), integral_add hi1 hi2, integral_const, smul_eq_mul] at h1
  have h2 := h.mgf_le t ht1
  have h3 := h.mgf_le (-t) ht2
  rw [neg_sq] at h3
  simp only [mgf] at h2 h3
  have hs : (0 : ℝ) ≤ v * t ^ 2 / 2 := by positivity
  have h4 := (abs_le.1 (abs_exp_sub_one_sub_id_le (abs_le.2 ⟨by linarith, hvt⟩))).2
  have h5 : t ^ 2 * ∫ ω, X ω ^ 2 ∂μ ≤
      t ^ 2 * (v + v ^ 2 / 2 * t ^ 2 + 2 * (1 - μ.real Set.univ) / t ^ 2) := by
    have h6 : t ^ 2 * (2 * (1 - μ.real Set.univ) / t ^ 2) = 2 * (1 - μ.real Set.univ) :=
      mul_div_cancel₀ _ ht3
    rw [mul_add, h6]
    nlinarith
  exact le_of_mul_le_mul_left h5 (by positivity)

/-- The square of a sub-exponential variable is integrable. -/
-- leanbrowse: supporting = routine properties
@[blueprint "lem:subexponential-square-integrable"
  (title := /-- Square integrability -/)
  (statement := /-- Sub-exponential variables, \cref{def:subexponential}, are square integrable. -/)
  (proof := /-- Use \cref{lem:subexp-square-error} with $t=1/(b+v+1)$. -/)
  (latexEnv := "lemma")]
theorem integrable_sq (h : HasSubexponentialMGF X v b μ) : Integrable (fun ω ↦ X ω ^ 2) μ := by
  have hv : (0 : ℝ) ≤ v := v.val_nonneg
  have hb : (0 : ℝ) ≤ b := b.val_nonneg
  have hD : (0 : ℝ) < b + v + 1 := by positivity
  refine (h.integral_sq_le_add (t := (b + v + 1 : ℝ)⁻¹) (by positivity) ?_ ?_).1
  · rw [← div_eq_mul_inv, div_le_one hD]
    linarith
  · rw [inv_pow, ← div_eq_mul_inv, div_div, div_le_one (by positivity)]
    nlinarith [mul_nonneg hv hb]

/-- On a probability space the second moment is at most `v`. -/
@[blueprint "lem:subexponential-variance"
  (title := /-- Variance of a sub-exponential variable -/)
  (statement := /-- If $X$ is sub-exponential for a probability measure, \cref{def:subexponential}, with parameters $(v,b)$, then $\mathbb EX^2\le v$. -/)
  (proof := /-- In \cref{lem:subexp-square-error} the mass term vanishes. Let $t$ decrease to zero. -/)
  (latexEnv := "lemma")]
theorem integral_sq_le [IsProbabilityMeasure μ] (h : HasSubexponentialMGF X v b μ) :
    ∫ ω, X ω ^ 2 ∂μ ≤ v := by
  have h1 : Filter.Tendsto (fun t : ℝ ↦ v + v ^ 2 / 2 * t ^ 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (v : ℝ)) := by
    have : Continuous fun t : ℝ ↦ v + (v : ℝ) ^ 2 / 2 * t ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hb : ∀ᶠ t : ℝ in nhds 0, b * t < 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ (b : ℝ) * t).tendsto 0 |>.eventually_lt_const (by simp)
  have hv : ∀ᶠ t : ℝ in nhds 0, v * t ^ 2 / 2 < 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ (v : ℝ) * t ^ 2 / 2).tendsto 0
      |>.eventually_lt_const (by simp)
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hb, nhdsWithin_le_nhds hv] with t h2 h3 h4
  simpa using (h.integral_sq_le_add h2 h3.le h4.le).2

end HasSubexponentialMGF

/-! ### Variables with a finite exponential moment -/

/-- The exponential series gives a bound with the first two terms split off. -/
@[blueprint "lem:exp-linear-remainder"
  (title := /-- Exponential remainder -/)
  (statement := /-- For $|\theta|\le1$, $e^{\theta y}\le1+\theta y+\theta^2(e^{|y|}-1)$. -/)
  (proof := /-- Compare the exponential series term by term from degree two onward. -/)
  (latexEnv := "lemma")]
private theorem exp_mul_le_one_add {θ : ℝ} (hθ : |θ| ≤ 1) (y : ℝ) :
    exp (θ * y) ≤ 1 + θ * y + θ ^ 2 * (exp |y| - 1) := by
  have hs (x : ℝ) : HasSum (fun n : ℕ ↦ x ^ n / n.factorial) (exp x) := by
    rw [exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have h1 := ((hs |y|).mul_left (θ ^ 2)).sub (hs (θ * y))
  have h2 := sum_le_hasSum (Finset.range 2) (fun n hn ↦ ?_) h1
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add,
      Nat.factorial, Nat.cast_one, div_one, mul_one] at h2
    nlinarith [mul_nonneg (sq_nonneg θ) (abs_nonneg y)]
  · have hn' : 2 ≤ n := by simpa [Nat.succ_le_iff] using hn
    have h3 : (θ * y) ^ n ≤ θ ^ 2 * |y| ^ n := by
      calc (θ * y) ^ n ≤ |θ| ^ n * |y| ^ n := by
            rw [← abs_pow, ← abs_pow, ← abs_mul, ← mul_pow]; exact le_abs_self _
        _ ≤ |θ| ^ 2 * |y| ^ n := by
            gcongr ?_ * _
            exact pow_le_pow_of_le_one (abs_nonneg θ) hθ hn'
        _ = _ := by rw [sq_abs]
    rw [← mul_div_assoc, ← sub_div]
    exact div_nonneg (sub_nonneg.2 h3) (by positivity)

/-- **Finite exponential moment.** On a probability space let `X` be a.e. measurable and
`exp (|X| / K)` integrable with mean at most `M` for `K > 0`. Then `X - E X` is sub-exponential
with parameters `2 * K ^ 2 * (M - 1)` and `K`. -/
@[blueprint "thm:exponential-moment-subexponential"
  (title := /-- Finite exponential moment -/)
  (statement := /-- On a probability space let $K>0$, $X$ be a.e. measurable and $e^{|X|/K}$ integrable with mean at most $M$. Then $X-\mathbb EX$ is sub-exponential, \cref{def:subexponential}, with parameters $(2K^2(M-1),K)$. -/)
  (proof := /-- For $|\theta|\le1$ \cref{lem:exp-linear-remainder} gives $e^{\theta y}\le1+\theta y+\theta^2(e^{|y|}-1)$. Take $y=X/K$ and $\theta=tK$. The expectation is at most $1+t\mathbb EX+t^2K^2(M-1)\le\exp(t\mathbb EX+t^2K^2(M-1))$. -/)
  (latexEnv := "theorem")]
theorem hasSubexponentialMGF_sub_integral_of_integral_exp_le [IsProbabilityMeasure μ] {K M : ℝ≥0}
    (hK : K ≠ 0) (hX : AEMeasurable X μ) (hi : Integrable (fun ω ↦ exp (|X ω| / K)) μ)
    (hM : ∫ ω, exp (|X ω| / K) ∂μ ≤ M) :
    HasSubexponentialMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂μ) (2 * K ^ 2 * (M - 1)) K μ := by
  have hK0 : (0 : ℝ) < K := by positivity
  have hXi : Integrable X μ := by
    refine (hi.const_mul K).mono' hX.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [norm_eq_abs, ← div_le_iff₀' hK0]
    linarith [add_one_le_exp (|X ω| / K)]
  have hM1 : 1 ≤ M := by
    have h := integral_mono (integrable_const (1 : ℝ)) hi fun ω ↦
      one_le_exp (by positivity : 0 ≤ |X ω| / K)
    simpa using h.trans hM
  set m := ∫ ω, X ω ∂μ with hm
  have hpt {t : ℝ} (ht : K * |t| ≤ 1) (ω : Ω) :
      exp (t * X ω) ≤ 1 + t * X ω + (t * K) ^ 2 * (exp (|X ω| / K) - 1) := by
    have h := exp_mul_le_one_add (θ := t * K) (by rwa [abs_mul, NNReal.abs_eq, mul_comm])
      (X ω / K)
    rwa [mul_assoc, mul_div_cancel₀ _ hK0.ne', abs_div, NNReal.abs_eq] at h
  have hg (t : ℝ) : Integrable
      (fun ω ↦ 1 + t * X ω + (t * K) ^ 2 * (exp (|X ω| / K) - 1)) μ :=
    ((integrable_const 1).add (hXi.const_mul t)).add ((hi.sub (integrable_const 1)).const_mul _)
  have hint {t : ℝ} (ht : K * |t| ≤ 1) : Integrable (fun ω ↦ exp (t * X ω)) μ :=
    (hg t).mono' (by fun_prop) (.of_forall fun ω ↦ by
      rw [norm_of_nonneg (exp_pos _).le]; exact hpt ht ω)
  have hsplit (t : ℝ) (ω : Ω) : exp (t * (X ω - m)) = exp (-(t * m)) * exp (t * X ω) := by
    rw [← exp_add]; congr 1; ring
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simp only [hsplit]
    exact (hint ht).const_mul _
  · simp only [mgf, hsplit]
    rw [integral_const_mul]
    have h1 : ∫ ω, exp (t * X ω) ∂μ ≤ 1 + t * m + (t * K) ^ 2 * (M - 1) := by
      refine (integral_mono (hint ht) (hg t) (hpt ht)).trans ?_
      rw [integral_add (f := fun ω ↦ 1 + t * X ω) ((integrable_const 1).add (hXi.const_mul t))
        (g := fun ω ↦ (t * K) ^ 2 * (exp (|X ω| / K) - 1))
        ((hi.sub (integrable_const 1)).const_mul _), integral_add (integrable_const 1)
        (hXi.const_mul t), integral_const_mul, integral_const_mul, integral_sub hi
        (integrable_const 1)]
      simp only [integral_const, probReal_univ, one_smul]
      gcongr
    have h2 := add_one_le_exp (t * m + (t * K) ^ 2 * (M - 1))
    calc exp (-(t * m)) * ∫ ω, exp (t * X ω) ∂μ
        ≤ exp (-(t * m)) * exp (t * m + (t * K) ^ 2 * (M - 1)) := by gcongr; linarith
      _ = _ := by
        rw [← exp_add]
        congr 1
        push_cast [hM1]
        ring

/-! ### Squares and products of sub-Gaussian variables -/

/-- The exponential moment of the square of a standard Gaussian variable. -/
@[blueprint "lem:gaussian-square-transform"
  (title := /-- Gaussian square transform -/)
  (statement := /-- For a standard normal $g$ and $2d<1$, $e^{dg^2}$ is integrable with mean $(1-2d)^{-1/2}$. -/)
  (proof := /-- Combine the two exponents in the density integral and integrate the Gaussian kernel. -/)
  (latexEnv := "lemma")]
private theorem integral_exp_mul_sq_gaussianReal {d : ℝ} (hd : 2 * d < 1) :
    Integrable (fun x ↦ exp (d * x ^ 2)) (gaussianReal 0 1) ∧
      ∫ x, exp (d * x ^ 2) ∂gaussianReal 0 1 = (√(1 - 2 * d))⁻¹ := by
  have hb : 0 < 1 / 2 - d := by linarith
  have hf (x : ℝ) : gaussianPDFReal 0 1 x * exp (d * x ^ 2) =
      (√(2 * π))⁻¹ * exp (-(1 / 2 - d) * x ^ 2) := by
    rw [gaussianPDFReal_def, NNReal.coe_one, mul_one, mul_assoc, ← exp_add]
    congr 2
    ring
  have hi : Integrable fun x ↦ gaussianPDFReal 0 1 x * exp (d * x ^ 2) := by
    simp only [hf]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  constructor
  · rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    refine (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (.of_forall fun x ↦ gaussianPDF_lt_top)).2 (hi.congr (.of_forall fun x ↦ ?_))
    simp [toReal_gaussianPDF]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, hf]
  rw [integral_const_mul, integral_gaussian, ← sqrt_inv, ← sqrt_mul (by positivity), ← sqrt_inv]
  congr 1
  have h2 : 1 - 2 * d ≠ 0 := by linarith
  field_simp

/-- The exponential moment of the square of a sub-Gaussian variable, for the lower integral. -/
@[blueprint "lem:subgaussian-square-tonelli"
  (title := /-- Gaussian comparison for squares -/)
  (statement := /-- For $X$ sub-Gaussian with proxy $c$, $t\ge0$ and $2ct<1$, the nonnegative integral of $e^{tX^2}$ is at most $(1-2ct)^{-1/2}$. -/)
  (proof := /-- Write $e^{tX^2}=\mathbb E_g e^{\sqrt{2t}gX}$ with $g$ standard normal. Tonelli and the proxy bound reduce the claim to \cref{lem:gaussian-square-transform} with $d=ct$. -/)
  (latexEnv := "lemma")]
private theorem HasSubgaussianMGF.lintegral_exp_mul_sq_le [IsProbabilityMeasure μ]
    (h : HasSubgaussianMGF X c μ) {t : ℝ} (ht0 : 0 ≤ t) (ht : 2 * c * t < 1) :
    ∫⁻ ω, ENNReal.ofReal (exp (t * X ω ^ 2)) ∂μ ≤ ENNReal.ofReal (√(1 - 2 * c * t))⁻¹ := by
  have hX := h.aemeasurable
  have h1 (ω : Ω) : ENNReal.ofReal (exp (t * X ω ^ 2)) =
      ∫⁻ g, ENNReal.ofReal (exp (√(2 * t) * g * X ω)) ∂gaussianReal 0 1 := by
    have h2 := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (√(2 * t) * X ω)
    have h3 (g : ℝ) : √(2 * t) * g * X ω = √(2 * t) * X ω * g := by ring
    simp only [h3]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal _)
      (.of_forall fun g ↦ (exp_pos _).le)]
    simp only [mgf] at h2
    rw [h2, mul_pow, sq_sqrt (by positivity)]
    congr 2
    push_cast
    ring
  have h4 (g : ℝ) : ∫⁻ ω, ENNReal.ofReal (exp (√(2 * t) * g * X ω)) ∂μ ≤
      ENNReal.ofReal (exp (c * t * g ^ 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable_exp_mul _)
      (.of_forall fun g ↦ (exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ((h.mgf_le _).trans_eq ?_)
    rw [mul_pow, sq_sqrt (by positivity)]
    congr 1
    ring
  have h5 := integral_exp_mul_sq_gaussianReal (d := c * t) (by linarith)
  simp only [h1]
  rw [lintegral_lintegral_swap (by
    have : AEMeasurable (fun p : Ω × ℝ ↦ X p.1) (μ.prod (gaussianReal 0 1)) := hX.comp_fst
    unfold Function.uncurry
    fun_prop)]
  refine (lintegral_mono h4).trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal h5.1 (.of_forall fun g ↦ (exp_pos _).le), h5.2,
    mul_assoc]

/-- For `2ct < 1` the exponential `exp (t X²)` is integrable. -/
@[blueprint "lem:subgaussian-square-integrable"
  (title := /-- Integrability of the exponential of the square -/)
  (statement := /-- Let $X$ be sub-Gaussian with variance proxy $c$ and $2ct<1$. Then $e^{tX^2}$ is integrable. -/)
  (proof := /-- For $t\le0$ the exponential is bounded by one. For $t>0$ use \cref{lem:subgaussian-square-tonelli}. -/)
  (latexEnv := "lemma")]
theorem HasSubgaussianMGF.integrable_exp_mul_sq [IsProbabilityMeasure μ]
    (h : HasSubgaussianMGF X c μ) {t : ℝ} (ht : 2 * c * t < 1) :
    Integrable (fun ω ↦ exp (t * X ω ^ 2)) μ := by
  have hX := h.aemeasurable
  rcases le_total t 0 with ht0 | ht0
  · refine .of_bound (by fun_prop) 1 (.of_forall fun ω ↦ ?_)
    rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg ht0 (sq_nonneg _)
  · exact ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun ω ↦ (exp_pos _).le)).2
      ((h.lintegral_exp_mul_sq_le ht0 ht).trans_lt ENNReal.ofReal_lt_top)⟩

/-- On a probability space `E exp (t X²) ≤ 1 / √(1 - 2ct)` for `t ≥ 0` and `2ct < 1`. -/
@[blueprint "thm:subgaussian-square-moment"
  (title := /-- Exponential moment of the square -/)
  (statement := /-- On a probability space let $X$ be sub-Gaussian with variance proxy $c$. If $t\ge0$ and $2ct<1$, then $\mathbb Ee^{tX^2}\le(1-2ct)^{-1/2}$. -/)
  (proof := /-- Convert \cref{lem:subgaussian-square-tonelli} to an ordinary integral using \cref{lem:subgaussian-square-integrable}. -/)
  (latexEnv := "theorem")]
theorem HasSubgaussianMGF.integral_exp_mul_sq_le [IsProbabilityMeasure μ]
    (h : HasSubgaussianMGF X c μ) {t : ℝ} (ht0 : 0 ≤ t) (ht : 2 * c * t < 1) :
    ∫ ω, exp (t * X ω ^ 2) ∂μ ≤ (√(1 - 2 * c * t))⁻¹ := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω ↦ (exp_pos _).le)
    (h.integrable_exp_mul_sq ht).1]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h.lintegral_exp_mul_sq_le ht0 ht)

/-- The exponential moment of the square at `t = 1 / (4 * c)`. -/
@[blueprint "lem:subgaussian-square-scale"
  (title := /-- Exponential moment at the product scale -/)
  (statement := /-- For $X$ sub-Gaussian with proxy $c>0$, $e^{X^2/(4c)}$ is integrable with mean at most $\sqrt2$. -/)
  (proof := /-- Take $t=1/(4c)$ in \cref{lem:subgaussian-square-integrable,thm:subgaussian-square-moment}. -/)
  (latexEnv := "lemma")]
private theorem HasSubgaussianMGF.integral_exp_inv_mul_sq_le [IsProbabilityMeasure μ]
    (h : HasSubgaussianMGF X c μ) (hc : (0 : ℝ) < c) :
    Integrable (fun ω ↦ exp ((4 * c : ℝ)⁻¹ * X ω ^ 2)) μ ∧
      ∫ ω, exp ((4 * c : ℝ)⁻¹ * X ω ^ 2) ∂μ ≤ √2 := by
  have h1 : 2 * c * (4 * c : ℝ)⁻¹ = 1 / 2 := by field_simp; norm_num
  refine ⟨h.integrable_exp_mul_sq (by rw [h1]; norm_num),
    (h.integral_exp_mul_sq_le (by positivity) (by rw [h1]; norm_num)).trans_eq ?_⟩
  rw [h1, ← sqrt_inv]
  norm_num

/-- On a probability space, if `X` and `Y` are sub-Gaussian with variance proxies `c`
and `c'`, then `X * Y - E (X * Y)` is sub-exponential with parameters `14 * c * c'` and
`4 * √(c * c')`. The variables need not be independent. -/
@[blueprint "thm:subgaussian-product"
  (title := /-- Products of sub-Gaussian variables -/)
  (statement := /-- On a probability space let $X$ and $Y$ be sub-Gaussian with variance proxies $c$ and $c'$, not necessarily independent. Then $XY-\mathbb E[XY]$ is sub-exponential, \cref{def:subexponential}, with parameters $(14cc',4\sqrt{cc'})$. -/)
  (proof := /-- Let $K=4\sqrt{cc'}>0$. Then $|XY|/K\le\frac12\bigl(\frac{X^2}{4c}+\frac{Y^2}{4c'}\bigr)$, and by convexity and \cref{lem:subgaussian-square-scale}, $\mathbb Ee^{|XY|/K}\le\sqrt2$. Apply \cref{thm:exponential-moment-subexponential} and $32(\sqrt2-1)\le14$. If $cc'=0$, the product vanishes almost surely. -/)
  (latexEnv := "theorem")]
theorem HasSubgaussianMGF.hasSubexponentialMGF_mul_sub_integral [IsProbabilityMeasure μ]
    {c' : ℝ≥0} (hX : HasSubgaussianMGF X c μ) (hY : HasSubgaussianMGF Y c' μ) :
    HasSubexponentialMGF (fun ω ↦ X ω * Y ω - ∫ ω', X ω' * Y ω' ∂μ) (14 * (c * c'))
      (4 * NNReal.sqrt (c * c')) μ := by
  rcases eq_or_ne (c * c') 0 with h0 | h0
  · have h1 : (fun ω ↦ X ω * Y ω) =ᵐ[μ] fun _ ↦ 0 := by
      rcases mul_eq_zero.1 h0 with rfl | rfl
      · filter_upwards [hX.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω using by simp [hω]
      · filter_upwards [hY.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω using by simp [hω]
    rw [integral_congr_ae h1, h0]
    simp only [integral_zero, sub_zero, mul_zero, NNReal.sqrt_zero, hasSubexponentialMGF_zero_iff]
    exact HasSubgaussianMGF.fun_zero.congr h1.symm
  have hc : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (left_ne_zero_of_mul h0))
  have hc' : (0 : ℝ) < c' := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (right_ne_zero_of_mul h0))
  set K : ℝ≥0 := 4 * NNReal.sqrt (c * c') with hK
  have hK0 : K ≠ 0 := mul_ne_zero four_ne_zero (by simpa using h0)
  have hKr : (K : ℝ) = 4 * (√c * √c') := by simp [hK]
  have hpt (ω : Ω) : exp (|X ω * Y ω| / K) ≤
      1 / 2 * exp ((4 * c : ℝ)⁻¹ * X ω ^ 2) + 1 / 2 * exp ((4 * c' : ℝ)⁻¹ * Y ω ^ 2) := by
    have h1 := convexOn_exp.2 (Set.mem_univ ((4 * c : ℝ)⁻¹ * X ω ^ 2))
      (Set.mem_univ ((4 * c' : ℝ)⁻¹ * Y ω ^ 2)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    refine (exp_le_exp.2 ?_).trans h1
    have h2 := sq_nonneg (|X ω| / √c - |Y ω| / √c')
    have h3 : |X ω * Y ω| / K = |X ω| / √c * (|Y ω| / √c') / 4 := by
      rw [abs_mul, hKr]; field_simp
    have h4 : (4 * c : ℝ)⁻¹ * X ω ^ 2 = (|X ω| / √c) ^ 2 / 4 := by
      rw [div_pow, sq_abs, sq_sqrt hc.le]; field_simp
    have h5 : (4 * c' : ℝ)⁻¹ * Y ω ^ 2 = (|Y ω| / √c') ^ 2 / 4 := by
      rw [div_pow, sq_abs, sq_sqrt hc'.le]; field_simp
    simp only [smul_eq_mul]
    rw [h3, h4, h5]
    linarith
  obtain ⟨hXi, hXe⟩ := hX.integral_exp_inv_mul_sq_le hc
  obtain ⟨hYi, hYe⟩ := hY.integral_exp_inv_mul_sq_le hc'
  have hg := (hXi.const_mul (1 / 2)).add (hYi.const_mul (1 / 2))
  have hm : AEMeasurable (fun ω ↦ X ω * Y ω) μ := hX.aemeasurable.mul hY.aemeasurable
  have hi : Integrable (fun ω ↦ exp (|X ω * Y ω| / K)) μ :=
    hg.mono' (measurable_exp.comp_aemeasurable
      (((measurable_norm (α := ℝ)).comp_aemeasurable hm).div_const _)).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [norm_of_nonneg (exp_pos _).le]; exact hpt ω)
  refine (hasSubexponentialMGF_sub_integral_of_integral_exp_le (M := NNReal.sqrt 2) hK0 hm hi
    ?_).mono ?_ le_rfl
  · refine (integral_mono hi hg hpt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hXi.const_mul _) (hYi.const_mul _), integral_const_mul, integral_const_mul,
      Real.coe_sqrt]
    push_cast
    linarith
  · have h1 : NNReal.sqrt 2 - 1 ≤ 14 / 32 := by
      rw [tsub_le_iff_right, NNReal.sqrt_le_iff_le_sq, ← NNReal.coe_le_coe]
      push_cast
      norm_num
    calc 2 * K ^ 2 * (NNReal.sqrt 2 - 1) ≤ 2 * K ^ 2 * (14 / 32) := by gcongr
      _ = 14 * (c * c') := by
        rw [hK, mul_pow, NNReal.sq_sqrt, ← NNReal.coe_inj]
        push_cast
        ring

end ProbabilityTheory

end

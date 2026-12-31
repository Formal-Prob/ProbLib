/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Probability.Moments.SubGaussian

import Architect
import Mathlib.MeasureTheory.Integral.Prod
import ProbLib.Probability.IndependentBlocks

/-!
# The bounded differences inequality

Let `X i` be finitely many independent random variables with values in arbitrary measurable spaces
and let `f` be a function that changes by at most `c i` if only its argument `i` is changed. Then
`f(X) - E f(X)` is sub-Gaussian with parameter `∑ i, (c i / 2) ^ 2`. This is **McDiarmid's
inequality**.

## Main statements

* `ProbabilityTheory.iIndepFun.hasSubgaussianMGF_of_bounded_differences`: the bound for the moment
  generating function.
* `ProbabilityTheory.iIndepFun.measureReal_abs_sub_integral_ge_le_of_bounded_differences`: the
  bound for the tails.
* `ProbabilityTheory.iIndepFun.measureReal_norm_sub_integral_ge_le_of_bounded_differences`: the
  bound for the tails of complex-valued functions.

## References

* [C. McDiarmid, *On the method of bounded differences*][mcdiarmid1989]

## Tags

concentration, bounded differences, McDiarmid inequality, sub-Gaussian
-/

public section

open Finset MeasureTheory Real
open scoped NNReal

namespace ProbabilityTheory

/-- A function with bounded differences has bounded oscillation. -/
@[blueprint "lem:bounded-differences-oscillation"
  (title := /-- Bounded differences give bounded oscillation -/)
  (statement := /-- Let $f$ be a real function on a finite product with $|f(x)-f(y)|\le c_i$ whenever $x$ and $y$ differ at most in the coordinate $i$. Then $|f(x)-f(y)|\le\sum_ic_i$ for all $x,y$. -/)
  (proof := /-- Change one coordinate at a time. -/)
  (latexEnv := "lemma")]
theorem abs_sub_le_sum_of_bounded_differences {ι : Type*} [Fintype ι] {𝓧 : ι → Type*}
    {f : (∀ i, 𝓧 i) → ℝ} {c : ι → ℝ≥0}
    (hc : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) (x y : ∀ i, 𝓧 i) :
    |f x - f y| ≤ ∑ i, (c i : ℝ) := by
  classical
  suffices h : ∀ s : Finset ι, |f (s.piecewise x y) - f y| ≤ ∑ i ∈ s, (c i : ℝ) by
    simpa using h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi]
    refine (abs_sub_le _ (f (s.piecewise x y)) _).trans (add_le_add (hc i _ _ fun j hj ↦ ?_) ih)
    simp [Finset.piecewise, hj]

/-- **Tensorization of sub-Gaussian bounds.** If `f (x, ·)` is sub-Gaussian about its mean with
parameter `c` for every `x`, and `f` changes by at most `d` when only its first argument is changed,
then `f` is sub-Gaussian about its mean with parameter `(d / 2) ^ 2 + c` under the product measure.
This is one step of the martingale argument for McDiarmid's inequality. -/
-- leanbrowse: supporting = bounded differences
@[blueprint "lem:subgaussian-product-step"
  (title := /-- Sub-Gaussian bounds on a product -/)
  (statement := /-- Let $\mu,\nu$ be probability measures and $f$ a bounded measurable function of two variables. If $|f(x,y)-f(x',y)|\le d$, and for every $x$ the function $f(x,\cdot)-\int f(x,\cdot)\,d\nu$ is sub-Gaussian with parameter $c$ under $\nu$, then $f-\int f\,d(\mu\otimes\nu)$ is sub-Gaussian with parameter $(d/2)^2+c$. -/)
  (proof := /-- The function $g(x)=\int f(x,\cdot)\,d\nu$ takes values in an interval of length $d$, so $g-\int g$ is sub-Gaussian with parameter $(d/2)^2$ by Hoeffding's lemma. Integrate $e^{t(f-g)}$ over the second variable first. -/)
  (latexEnv := "lemma")]
theorem hasSubgaussianMGF_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α × β → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ p, |f p| ≤ B) {c d : ℝ≥0}
    (hc : ∀ x, HasSubgaussianMGF (fun y ↦ f (x, y) - ∫ y', f (x, y') ∂ν) c ν)
    (hd : ∀ x x' y, |f (x, y) - f (x', y)| ≤ d) :
    HasSubgaussianMGF (fun p ↦ f p - ∫ p', f p' ∂μ.prod ν) ((d / 2) ^ 2 + c) (μ.prod ν) := by
  have hi (x : α) : Integrable (fun y ↦ f (x, y)) ν :=
    .of_bound (hf.comp measurable_prodMk_left).aestronglyMeasurable B (.of_forall fun y ↦ hB _)
  let g : α → ℝ := fun x ↦ ∫ y, f (x, y) ∂ν
  have hgm : Measurable g := (hf.stronglyMeasurable.integral_prod_right').measurable
  have hgB (x : α) : |g x| ≤ B := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := fun y ↦ f (x, y)) (C := B)
      (.of_forall fun y ↦ hB (x, y))
  have hgd (x x' : α) : g x - g x' ≤ d := by
    rw [← integral_sub (hi x) (hi x')]
    refine (le_abs_self _).trans ?_
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := fun y ↦ f (x, y) - f (x', y))
      (C := d) (.of_forall fun y ↦ hd x x' y)
  have hbdd : BddBelow (Set.range g) := ⟨-B, by rintro _ ⟨x, rfl⟩; exact (abs_le.1 (hgB x)).1⟩
  have hgs : HasSubgaussianMGF (fun x ↦ g x - ∫ x', g x' ∂μ) ((d / 2) ^ 2) μ := by
    have : Nonempty α := nonempty_of_isProbabilityMeasure μ
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := g) (a := ⨅ x, g x) (b := (⨅ x, g x) + d)
      hgm.aemeasurable (.of_forall fun x ↦ ⟨ciInf_le hbdd x, by
        linarith [le_ciInf (f := g) (c := g x - d) fun x' ↦ by linarith [hgd x x']]⟩)
    simpa using h
  have hfg : ∫ p, f p ∂μ.prod ν = ∫ x, g x ∂μ :=
    integral_prod _ (.of_bound hf.aestronglyMeasurable B (.of_forall hB))
  have hint (t : ℝ) : Integrable (fun p ↦ exp (t * (f p - ∫ p', f p' ∂μ.prod ν))) (μ.prod ν) := by
    refine .of_bound (by fun_prop) (exp (|t| * (B + |∫ p', f p' ∂μ.prod ν|)))
      (.of_forall fun p ↦ ?_)
    rw [norm_of_nonneg (exp_pos _).le, exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by gcongr; exact hB p)) (abs_nonneg t)
  refine ⟨hint, fun t ↦ ?_⟩
  have he (x : α) : ∫ y, exp (t * (f (x, y) - ∫ p', f p' ∂μ.prod ν)) ∂ν ≤
      exp (c * t ^ 2 / 2) * exp (t * (g x - ∫ x', g x' ∂μ)) := by
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right ((hc x).mgf_le t) (exp_pos _).le)
    rw [mgf, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [← exp_add, hfg]
    exact congrArg exp (by ring)
  rw [mgf, integral_prod _ (hint t)]
  refine (integral_mono (hint t).integral_prod_left ((hgs.integrable_exp_mul t).const_mul _)
    he).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (hgs.mgf_le t) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  push_cast
  exact congrArg exp (by ring)

/-- The bounded differences inequality on a finite product of probability spaces. -/
@[blueprint "lem:bounded-differences-pi"
  (title := /-- Bounded differences on a product space -/)
  (statement := /-- Let $\mu_1,\dots,\mu_n$ be probability measures and $f$ a measurable function on the product with $|f(x)-f(y)|\le c_i$ whenever $x,y$ differ at most in the coordinate $i$. Then $f-\int f$ is sub-Gaussian with parameter $\sum_i(c_i/2)^2$ under the product measure. -/)
  (proof := /-- Induction on $n$ with \cref{lem:subgaussian-product-step}. The function is bounded by \cref{lem:bounded-differences-oscillation}. -/)
  (latexEnv := "lemma")]
private theorem hasSubgaussianMGF_pi_fin {n : ℕ} {𝓧 : Fin n → Type*}
    [∀ i, MeasurableSpace (𝓧 i)] {μ : ∀ i, Measure (𝓧 i)} [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, 𝓧 i) → ℝ} (hf : Measurable f) {c : Fin n → ℝ≥0}
    (hc : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi μ) (∑ i, (c i / 2) ^ 2)
      (Measure.pi μ) := by
  induction n with
  | zero =>
    have h0 (x : ∀ i, 𝓧 i) : f x - ∫ y, f y ∂Measure.pi μ = 0 := by
      simp [Subsingleton.elim _ x]
    simp [h0]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove 𝓧 0
    have he : MeasurePreserving e (Measure.pi μ) ((μ 0).prod _) :=
      measurePreserving_piFinSuccAbove μ 0
    have hes (p) : e.symm p = Fin.insertNth 0 p.1 p.2 := rfl
    obtain ⟨x₀⟩ : Nonempty (∀ i, 𝓧 i) := nonempty_of_isProbabilityMeasure (Measure.pi μ)
    have hB (x : ∀ i, 𝓧 i) : |f x| ≤ |f x₀| + ∑ i, (c i : ℝ) := by
      linarith [abs_sub_abs_le_abs_sub (f x) (f x₀), abs_sub_le_sum_of_bounded_differences hc x x₀]
    have h := hasSubgaussianMGF_prod (μ := μ 0) (ν := Measure.pi fun j ↦ μ (Fin.succAbove 0 j))
      (hf.comp e.symm.measurable) (fun p ↦ hB (e.symm p)) (d := c 0)
      (c := ∑ i, (c (Fin.succAbove 0 i) / 2) ^ 2)
      (fun x ↦ ih (hf.comp (e.symm.measurable.comp measurable_prodMk_left)) fun i y y' hy ↦
        hc _ _ _ fun j hj ↦ ?_) fun x x' y ↦ hc _ _ _ fun j hj ↦ ?_
    · rw [← Fin.sum_univ_succAbove (fun i ↦ (c i / 2) ^ 2) 0, ← he.map_eq] at h
      refine (h.of_map he.measurable.aemeasurable).congr (.of_forall fun x ↦ ?_)
      simp only [Function.comp_apply, e.symm_apply_apply, e.measurableEmbedding.integral_map]
    · rcases Fin.eq_self_or_eq_succAbove 0 j with rfl | ⟨k, rfl⟩
      · simp only [Function.comp_apply, hes, Fin.insertNth_apply_same]
      · simpa only [Function.comp_apply, hes, Fin.insertNth_apply_succAbove] using
          hy k fun h ↦ hj (by rw [h])
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [hes, Fin.insertNth_apply_succAbove]

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] {𝓧 : ι → Type*}
  [∀ i, MeasurableSpace (𝓧 i)] {X : ∀ i, Ω → 𝓧 i} {f : (∀ i, 𝓧 i) → ℝ} {c : ι → ℝ≥0}

/-- **McDiarmid's inequality**, for the moment generating function. If the `X i` are independent and
`f` changes by at most `c i` when only its argument `i` is changed, then `f(X) - E f(X)` is
sub-Gaussian with parameter `∑ i, (c i / 2) ^ 2`. -/
@[blueprint "thm:bounded-differences"
  (title := /-- McDiarmid's inequality, exponential moments -/)
  (statement := /-- Let $X_1,\dots,X_n$ be independent random variables with values in measurable spaces and let $f$ be a measurable function with $|f(x)-f(y)|\le c_i$ whenever $x,y$ differ at most in the coordinate $i$. Then $\mathbb E\,e^{t(f(X)-\mathbb Ef(X))}\le\exp\bigl(\tfrac{t^2}{2}\sum_i(c_i/2)^2\bigr)$ for every real $t$. -/)
  (proof := /-- The law of $(X_i)_i$ is the product of the laws. Enumerate the indices by \cref{lem:independent-fin-product} and apply \cref{lem:bounded-differences-pi}. -/)
  (latexEnv := "theorem")]
theorem iIndepFun.hasSubgaussianMGF_of_bounded_differences (hX : iIndepFun X P)
    (hm : ∀ i, Measurable (X i)) (hf : Measurable f)
    (hc : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) :
    HasSubgaussianMGF (fun ω ↦ f (X · ω) - ∫ ω', f (X · ω') ∂P) (∑ i, (c i / 2) ^ 2) P := by
  obtain ⟨e, μ, F, hp, hY, hF, hchange⟩ := hX.exists_fin_product hm
  have h := hasSubgaussianMGF_pi_fin (μ := μ) (hf.comp F.measurable) (c := fun k ↦ c (e k))
    fun k x y hxy ↦ hc _ _ _ (hchange k x y hxy)
  rw [← hY.map_eq, e.sum_comp fun i ↦ (c i / 2) ^ 2] at h
  refine (h.of_map hY.measurable.aemeasurable).congr (.of_forall fun ω ↦ ?_)
  rw [integral_map hY.measurable.aemeasurable (hf.comp F.measurable).aestronglyMeasurable]
  simp only [Function.comp_apply, hF]

/-- **McDiarmid's inequality.** If the `X i` are independent and `f` changes by at most `c i` when
only its argument `i` is changed, then `f(X)` is within `ε` of its expectation, up to an event of
probability at most `2 exp (-2 ε ^ 2 / ∑ i, c i ^ 2)`. If all `c i` vanish the right side is `2`. -/
@[blueprint "thm:mcdiarmid"
  (title := /-- McDiarmid's inequality -/)
  (statement := /-- In the setting of \cref{thm:bounded-differences}, $\mathbb P(|f(X)-\mathbb Ef(X)|\ge\varepsilon)\le2\exp\bigl(-2\varepsilon^2/\sum_ic_i^2\bigr)$ for every $\varepsilon\ge0$. -/)
  (proof := /-- Markov's inequality for the exponential moments of $f(X)-\mathbb Ef(X)$ and its negative, \cref{thm:bounded-differences}. -/)
  (latexEnv := "theorem")]
theorem iIndepFun.measureReal_abs_sub_integral_ge_le_of_bounded_differences (hX : iIndepFun X P)
    (hm : ∀ i, Measurable (X i)) (hf : Measurable f)
    (hc : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |f (X · ω) - ∫ ω', f (X · ω') ∂P|} ≤
      2 * exp (-2 * ε ^ 2 / ∑ i, (c i : ℝ) ^ 2) := by
  have := hX.isProbabilityMeasure
  have h := hX.hasSubgaussianMGF_of_bounded_differences hm hf hc
  simp_rw [le_abs, Set.ofPred_or]
  refine (measureReal_union_le _ _).trans ((add_le_add (h.measure_ge_le hε)
    (h.neg.measure_ge_le hε)).trans_eq ?_)
  rw [← two_mul]
  congr 2
  push_cast
  simp_rw [div_pow, ← sum_div]
  rcases eq_or_ne (∑ i, (c i : ℝ) ^ 2) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- **McDiarmid's inequality for complex-valued functions.** The constant in the exponent is half of
the constant for real functions. -/
@[blueprint "cor:mcdiarmid-complex"
  (title := /-- McDiarmid's inequality for complex functions -/)
  (statement := /-- Let $X_1,\dots,X_n$ be independent and let $f$ be a measurable complex-valued function with $|f(x)-f(y)|\le c_i$ whenever $x,y$ differ at most in the coordinate $i$. Then $\mathbb P(|f(X)-\mathbb Ef(X)|\ge\varepsilon)\le4\exp\bigl(-\varepsilon^2/\sum_ic_i^2\bigr)$ for every $\varepsilon\ge0$. -/)
  (proof := /-- If $|w|\ge\varepsilon$, then $|\operatorname{Re}w|$ or $|\operatorname{Im}w|$ is at least $\varepsilon/\sqrt2$. Apply \cref{thm:mcdiarmid} to the real and the imaginary part. The function is bounded by \cref{lem:bounded-differences-oscillation}. -/)
  (latexEnv := "corollary")]
theorem iIndepFun.measureReal_norm_sub_integral_ge_le_of_bounded_differences (hX : iIndepFun X P)
    (hm : ∀ i, Measurable (X i)) {f : (∀ i, 𝓧 i) → ℂ} (hf : Measurable f)
    (hc : ∀ i x y, (∀ j, j ≠ i → x j = y j) → ‖f x - f y‖ ≤ c i) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ ‖f (X · ω) - ∫ ω', f (X · ω') ∂P‖} ≤
      4 * exp (-ε ^ 2 / ∑ i, (c i : ℝ) ^ 2) := by
  have := hX.isProbabilityMeasure
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hr : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |(f x).re - (f y).re| ≤ c i := fun i x y h ↦ by
    simpa using (Complex.abs_re_le_norm _).trans (hc i x y h)
  have hi : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |(f x).im - (f y).im| ≤ c i := fun i x y h ↦ by
    simpa using (Complex.abs_im_le_norm _).trans (hc i x y h)
  have hint : Integrable (fun ω ↦ f (X · ω)) P := by
    refine .of_bound (hf.comp (measurable_pi_iff.2 hm)).aestronglyMeasurable
      (‖f (X · ω₀)‖ + (∑ i, (c i : ℝ) + ∑ i, (c i : ℝ))) (.of_forall fun ω ↦ ?_)
    have h1 := abs_sub_le_sum_of_bounded_differences hr (X · ω) (X · ω₀)
    have h2 := abs_sub_le_sum_of_bounded_differences hi (X · ω) (X · ω₀)
    have h3 := Complex.norm_le_abs_re_add_abs_im (f (X · ω) - f (X · ω₀))
    rw [Complex.sub_re, Complex.sub_im] at h3
    linarith [norm_sub_norm_le (f (X · ω)) (f (X · ω₀))]
  have h1 := hX.measureReal_abs_sub_integral_ge_le_of_bounded_differences hm
    (Complex.measurable_re.comp hf) hr (ε := ε / √2) (by positivity)
  have h2 := hX.measureReal_abs_sub_integral_ge_le_of_bounded_differences hm
    (Complex.measurable_im.comp hf) hi (ε := ε / √2) (by positivity)
  simp only [Function.comp_apply] at h1 h2
  rw [show ∫ ω, (f (X · ω)).re ∂P = (∫ ω, f (X · ω) ∂P).re from integral_re hint] at h1
  rw [show ∫ ω, (f (X · ω)).im ∂P = (∫ ω, f (X · ω) ∂P).im from integral_im hint] at h2
  refine le_trans ?_ ((measureReal_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_))
  · refine measureReal_mono fun ω hω ↦ ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hn hω
    rw [← Complex.sub_re, ← Complex.sub_im] at hn
    have hmax := max_lt hn.1 hn.2
    exact (not_lt_of_ge hω) ((Complex.norm_le_sqrt_two_mul_max _).trans_lt
      ((lt_div_iff₀' (by positivity : 0 < √2)).1 hmax))
  · rw [div_pow, Real.sq_sqrt zero_le_two, show -2 * (ε ^ 2 / 2) = -ε ^ 2 by ring]
    ring

end ProbabilityTheory

end

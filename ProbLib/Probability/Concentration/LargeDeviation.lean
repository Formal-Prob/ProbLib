/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import ProbLib.Probability.StochasticDomination.Moment

import Architect
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import ProbLib.Analysis.LpNormBound
import ProbLib.Probability.Concentration.QuadraticMoment

/-!
# Large deviation bounds in terms of stochastic domination

For independent centred random variables whose moments of every order are controlled by scales `σ`,
linear and quadratic forms are stochastically dominated by the square root of their variance proxy.
The coefficients may be random, as long as they are independent of the variables. No bound on the
coefficients is needed, because the inequality compares two random quantities.

The families are indexed by an arbitrary type `ι`. For each index `i` there is a finite set `κ i` of
variables. The constants in the hypothesis on the moments depend on the exponent only, not on the
index; this is what makes the conclusion uniform.

## Main statements

* `ProbabilityTheory.stochDominated_norm_sum_mul`: linear forms.
* `ProbabilityTheory.stochDominated_norm_sum_sum_mul`: bilinear forms in two independent families.
* `ProbabilityTheory.stochDominated_norm_diag`: centred diagonal quadratic forms.
* `ProbabilityTheory.stochDominated_norm_quadratic_sub`: centred quadratic forms.
* `ProbabilityTheory.stochDominated_norm_sum_mul_norm_sq_sub`: the diagonal part of a Hermitian form.

## References

* [F. Benaych-Georges, A. Knowles, *Lectures on the local semicircle law for Wigner matrices*]
  [benaych-georges_knowles2017], Theorem C.1
* [L. Erdős, A. Knowles, H.-T. Yau, J. Yin, *The local semicircle law for a general class of random
  matrices*][erdos_knowles_yau_yin2013], Appendix C
-/

public section

open ComplexConjugate Filter Finset MeasureTheory

namespace ProbabilityTheory

variable {ι 𝕜 : Type*} [RCLike 𝕜] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} (size : ι → ℕ) {κ κ' : ι → Type*} [∀ i, Fintype (κ i)]
  [∀ i, Fintype (κ' i)]

/-- Bounds on the norms with even exponents suffice for stochastic domination, and a constant in
front of the scales may be moved into the exponent-dependent constant. -/
private lemma stochDominated_of_forall_two_mul {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} {size : ι → ℕ} {Z : ∀ i, Ω i → 𝕜}
    {Y : ι → ℝ} (hY : ∀ i, 0 ≤ Y i)
    (h : ∀ p : ℕ, p ≠ 0 → ∃ C : ℝ, ∀ i, eLpNorm (Z i) ↑(2 * p) (P i) ≤ ENNReal.ofReal (C * Y i)) :
    StochDominated P size (fun i ω ↦ ‖Z i ω‖) fun i _ ↦ Y i :=
  .of_eLpNorm_le hY <| frequently_atTop.2 fun m ↦ by
    obtain ⟨C, hC⟩ := h (m + 1) (by lia)
    exact ⟨2 * (m + 1), by lia, C, .of_forall hC⟩

/-- **Large deviation bound for linear forms.** The variables `X i k`, `k : κ i`, are independent
and centred, and their moments of every order are controlled by the scales `σ i k`. The coefficients
`A i k` are random and independent of the variables. -/
@[blueprint "thm:large-deviation-linear"
  (title := /-- Large deviations of linear forms -/)
  (statement := /-- For every $i\in I$ let $(X_{i,k})_{k\in K_i}$ be a finite family of independent centred real or complex random variables. Suppose that for every integer $p\ge1$ there is $C_p$ with $\|X_{i,k}\|_p\le C_p\sigma_{i,k}$ for all $i$ and $k$. Let $(A_{i,k})_{k\in K_i}$ be random coefficients independent of $(X_{i,k})_{k\in K_i}$. Then $\bigl|\sum_kA_{i,k}X_{i,k}\bigr|\prec\Bigl(\sum_k|A_{i,k}|^2\sigma_{i,k}^2\Bigr)^{1/2}$, in the sense of \cref{def:stoch-dominated}. -/)
  (proof := /-- For deterministic coefficients use \cref{thm:linear-moment} and \cref{lem:stoch-dominated-of-moments}, uniformly in the coefficients. Then replace them by random ones with \cref{lem:stoch-dominated-freeze}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_norm_sum_mul {X A : ∀ i, κ i → Ω i → 𝕜} {σ : ∀ i, κ i → ℝ}
    (hX : ∀ i, iIndepFun (X i) (P i)) (hX0 : ∀ i k, ∫ ω, X i k ω ∂P i = 0)
    (hσ : ∀ p : ℕ, p ≠ 0 → ∃ C : ℝ, ∀ i k, eLpNorm (X i k) p (P i) ≤ ENNReal.ofReal (C * σ i k))
    (hA : ∀ i k, AEMeasurable (A i k) (P i))
    (hXA : ∀ i, IndepFun (fun ω k ↦ X i k ω) (fun ω k ↦ A i k ω) (P i)) :
    StochDominated P size (fun i ω ↦ ‖∑ k, A i k ω * X i k ω‖)
      fun i ω ↦ √(∑ k, ‖A i k ω‖ ^ 2 * σ i k ^ 2) := by
  have (i : ι) : IsProbabilityMeasure (P i) := (hX i).isProbabilityMeasure
  obtain ⟨C₁, hC₁⟩ := hσ 1 one_ne_zero
  refine StochDominated.of_indepFun (α := fun i ↦ κ i → 𝕜) (β := fun i ↦ κ i → 𝕜)
    (F := fun i x a ↦ ‖∑ k, a k * x k‖) (G := fun i _ a ↦ √(∑ k, ‖a k‖ ^ 2 * σ i k ^ 2))
    (fun i ↦ .of_eval fun k ↦ aemeasurable_of_eLpNorm_le (hC₁ i k)) (fun i ↦ .of_eval (hA i)) hXA
    (fun i ↦ by unfold Function.uncurry; fun_prop) (fun i ↦ by unfold Function.uncurry; fun_prop) ?_
  refine stochDominated_of_forall_two_mul (fun q ↦ by positivity) fun p hp ↦ ?_
  obtain ⟨C, hC⟩ := hσ (2 * p) (by lia)
  refine ⟨4 ^ p * |C|, fun ⟨i, a⟩ ↦ ((hX i).eLpNorm_sum_mul_le (hX0 i) (hC i) a univ).trans_eq ?_⟩
  have hS : ∑ k, ‖a k‖ ^ 2 * (C * σ i k) ^ 2 = C ^ 2 * ∑ k, ‖a k‖ ^ 2 * σ i k ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [hS, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, ← mul_assoc]

/-- The scales in a quadratic variance proxy are homogeneous. -/
private lemma sqrt_sum_sum_mul_eq {α β : Type*} (s : Finset α) (t : α → Finset β) (w : α → β → ℝ)
    (σ : α → ℝ) (τ : β → ℝ) (C D : ℝ) :
    √(∑ k ∈ s, ∑ l ∈ t k, w k l ^ 2 * (C * σ k) ^ 2 * (D * τ l) ^ 2) =
      |C| * |D| * √(∑ k ∈ s, ∑ l ∈ t k, w k l ^ 2 * σ k ^ 2 * τ l ^ 2) := by
  have hS : ∑ k ∈ s, ∑ l ∈ t k, w k l ^ 2 * (C * σ k) ^ 2 * (D * τ l) ^ 2 =
      (C * D) ^ 2 * ∑ k ∈ s, ∑ l ∈ t k, w k l ^ 2 * σ k ^ 2 * τ l ^ 2 := by
    simp only [mul_sum]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring
  rw [hS, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_mul]

/-- **Large deviation bound for bilinear forms** in two independent families of independent centred
variables, with random coefficients that are independent of both families. -/
@[blueprint "thm:large-deviation-bilinear"
  (title := /-- Large deviations of bilinear forms -/)
  (statement := /-- For every $i\in I$ let $X_i=(X_{i,k})_{k\in K_i}$ and $Y_i=(Y_{i,l})_{l\in K'_i}$ be finite families of independent centred real or complex random variables, $X_i$ and $Y_i$ independent of each other, with $\|X_{i,k}\|_p\le C_p\sigma_{i,k}$ and $\|Y_{i,l}\|_p\le C_p\tau_{i,l}$ for every integer $p\ge1$. Let $(A_{i,kl})$ be random coefficients independent of $(X_i,Y_i)$. Then $\bigl|\sum_{k,l}A_{i,kl}X_{i,k}Y_{i,l}\bigr|\prec\Bigl(\sum_{k,l}|A_{i,kl}|^2\sigma_{i,k}^2\tau_{i,l}^2\Bigr)^{1/2}$, in the sense of \cref{def:stoch-dominated}. -/)
  (proof := /-- For deterministic coefficients \cref{thm:bilinear-moment} bounds every moment, with constants that depend on the exponent only, and \cref{lem:stoch-dominated-of-moments} gives the domination uniformly in the coefficients. By \cref{lem:stoch-dominated-freeze} they may be replaced by random coefficients that are independent of the variables. -/)
  (latexEnv := "theorem")]
theorem stochDominated_norm_sum_sum_mul {X : ∀ i, κ i → Ω i → 𝕜} {Y : ∀ i, κ' i → Ω i → 𝕜}
    {A : ∀ i, κ i → κ' i → Ω i → 𝕜} {σ : ∀ i, κ i → ℝ} {τ : ∀ i, κ' i → ℝ}
    (hX : ∀ i, iIndepFun (X i) (P i)) (hY : ∀ i, iIndepFun (Y i) (P i))
    (hXY : ∀ i, IndepFun (fun ω k ↦ X i k ω) (fun ω l ↦ Y i l ω) (P i))
    (hX0 : ∀ i k, ∫ ω, X i k ω ∂P i = 0) (hY0 : ∀ i l, ∫ ω, Y i l ω ∂P i = 0)
    (hσ : ∀ p : ℕ, p ≠ 0 → ∃ C : ℝ, ∀ i k, eLpNorm (X i k) p (P i) ≤ ENNReal.ofReal (C * σ i k))
    (hτ : ∀ p : ℕ, p ≠ 0 → ∃ C : ℝ, ∀ i l, eLpNorm (Y i l) p (P i) ≤ ENNReal.ofReal (C * τ i l))
    (hA : ∀ i k l, AEMeasurable (A i k l) (P i))
    (hXYA : ∀ i, IndepFun (fun ω ↦ (fun k ↦ X i k ω, fun l ↦ Y i l ω)) (fun ω k l ↦ A i k l ω)
      (P i)) :
    StochDominated P size (fun i ω ↦ ‖∑ k, ∑ l, A i k l ω * X i k ω * Y i l ω‖)
      fun i ω ↦ √(∑ k, ∑ l, ‖A i k l ω‖ ^ 2 * σ i k ^ 2 * τ i l ^ 2) := by
  have (i : ι) : IsProbabilityMeasure (P i) := (hX i).isProbabilityMeasure
  obtain ⟨C₁, hC₁⟩ := hσ 1 one_ne_zero
  obtain ⟨D₁, hD₁⟩ := hτ 1 one_ne_zero
  refine StochDominated.of_indepFun (α := fun i ↦ (κ i → 𝕜) × (κ' i → 𝕜))
    (β := fun i ↦ κ i → κ' i → 𝕜) (F := fun i x a ↦ ‖∑ k, ∑ l, a k l * x.1 k * x.2 l‖)
    (G := fun i _ a ↦ √(∑ k, ∑ l, ‖a k l‖ ^ 2 * σ i k ^ 2 * τ i l ^ 2))
    (fun i ↦ (AEMeasurable.of_eval fun k ↦ aemeasurable_of_eLpNorm_le (hC₁ i k)).prodMk
      (.of_eval fun l ↦ aemeasurable_of_eLpNorm_le (hD₁ i l)))
    (fun i ↦ .of_eval fun k ↦ .of_eval (hA i k)) hXYA
    (fun i ↦ by unfold Function.uncurry; fun_prop) (fun i ↦ by unfold Function.uncurry; fun_prop) ?_
  refine stochDominated_of_forall_two_mul (fun q ↦ by positivity) fun p hp ↦ ?_
  obtain ⟨C, hC⟩ := hσ (2 * p) (by lia)
  obtain ⟨D, hD⟩ := hτ (2 * p) (by lia)
  refine ⟨16 ^ p * (|C| * |D|), fun ⟨i, a⟩ ↦
    ((hX i).eLpNorm_sum_sum_mul_le (hY i) (hXY i) (hX0 i) (hY0 i) hp (hC i) (hD i) a).trans_eq ?_⟩
  rw [sqrt_sum_sum_mul_eq univ (fun _ ↦ univ) (fun k l ↦ ‖a k l‖), ← mul_assoc]

/-- **Large deviation bound for diagonal quadratic forms**, centred by the expectation of the
products `X i k * Y i k`. The pairs `(X i k, Y i k)`, `k : κ i`, are independent; `X i k` and
`Y i k` may depend on each other and need not be centred. -/
@[blueprint "thm:large-deviation-diag"
  (title := /-- Large deviations of diagonal quadratic forms -/)
  (statement := /-- For every $i\in I$ let $(X_{i,k},Y_{i,k})_{k\in K_i}$ be a finite family of independent pairs of real or complex random variables with $\|X_{i,k}\|_p\le C_p\sigma_{i,k}$ and $\|Y_{i,k}\|_p\le C_p\tau_{i,k}$ for every integer $p\ge1$. Let $(A_{i,k})_k$ be random coefficients independent of the pairs. Then $\bigl|\sum_kA_{i,k}(X_{i,k}Y_{i,k}-\mathbb E[X_{i,k}Y_{i,k}])\bigr|\prec\Bigl(\sum_k|A_{i,k}|^2\sigma_{i,k}^2\tau_{i,k}^2\Bigr)^{1/2}$, in the sense of \cref{def:stoch-dominated}. -/)
  (proof := /-- For deterministic coefficients \cref{thm:diag-moment} bounds every moment, with constants that depend on the exponent only, and \cref{lem:stoch-dominated-of-moments} gives the domination uniformly in the coefficients. By \cref{lem:stoch-dominated-freeze} they may be replaced by random coefficients that are independent of the variables. -/)
  (latexEnv := "theorem")]
theorem stochDominated_norm_diag {X Y A : ∀ i, κ i → Ω i → 𝕜} {σ τ : ∀ i, κ i → ℝ}
    (hXY : ∀ i, iIndepFun (fun k ω ↦ (X i k ω, Y i k ω)) (P i))
    (hσ : ∀ p : ℕ, p ≠ 0 → ∃ C : ℝ, ∀ i k, eLpNorm (X i k) p (P i) ≤ ENNReal.ofReal (C * σ i k))
    (hτ : ∀ p : ℕ, p ≠ 0 → ∃ C : ℝ, ∀ i k, eLpNorm (Y i k) p (P i) ≤ ENNReal.ofReal (C * τ i k))
    (hA : ∀ i k, AEMeasurable (A i k) (P i))
    (hXYA : ∀ i, IndepFun (fun ω k ↦ (X i k ω, Y i k ω)) (fun ω k ↦ A i k ω) (P i)) :
    StochDominated P size
      (fun i ω ↦ ‖∑ k, A i k ω * (X i k ω * Y i k ω - ∫ ω', X i k ω' * Y i k ω' ∂P i)‖)
      fun i ω ↦ √(∑ k, ‖A i k ω‖ ^ 2 * σ i k ^ 2 * τ i k ^ 2) := by
  have (i : ι) : IsProbabilityMeasure (P i) := (hXY i).isProbabilityMeasure
  obtain ⟨C₁, hC₁⟩ := hσ 1 one_ne_zero
  obtain ⟨D₁, hD₁⟩ := hτ 1 one_ne_zero
  refine StochDominated.of_indepFun (α := fun i ↦ κ i → 𝕜 × 𝕜) (β := fun i ↦ κ i → 𝕜)
    (F := fun i x a ↦ ‖∑ k, a k * ((x k).1 * (x k).2 - ∫ ω', X i k ω' * Y i k ω' ∂P i)‖)
    (G := fun i _ a ↦ √(∑ k, ‖a k‖ ^ 2 * σ i k ^ 2 * τ i k ^ 2))
    (fun i ↦ .of_eval fun k ↦
      (aemeasurable_of_eLpNorm_le (hC₁ i k)).prodMk (aemeasurable_of_eLpNorm_le (hD₁ i k)))
    (fun i ↦ .of_eval (hA i)) hXYA
    (fun i ↦ by unfold Function.uncurry; fun_prop) (fun i ↦ by unfold Function.uncurry; fun_prop) ?_
  refine stochDominated_of_forall_two_mul (fun q ↦ by positivity) fun p hp ↦ ?_
  obtain ⟨C, hC⟩ := hσ (2 * (2 * p)) (by lia)
  obtain ⟨D, hD⟩ := hτ (2 * (2 * p)) (by lia)
  refine ⟨2 * 4 ^ p * (|C| * |D|), fun ⟨i, a⟩ ↦
    ((hXY i).eLpNorm_diag_le hp (hC i) (hD i) a).trans_eq ?_⟩
  have h := sqrt_sum_sum_mul_eq univ (fun k ↦ {k}) (fun k _ ↦ ‖a k‖) (σ i) (τ i) C D
  simp only [sum_singleton] at h
  rw [h, ← mul_assoc]

/-- **Large deviation bound for the diagonal part of a Hermitian form**, with real or complex
variables and centring `E |X i k| ^ 2`. The variables need not be centred. -/
@[blueprint "cor:large-deviation-norm-sq"
  (title := /-- Large deviations of weighted sums of squares -/)
  (statement := /-- For every $i\in I$ let $(X_{i,k})_{k\in K_i}$ be a finite family of independent real or complex random variables with $\|X_{i,k}\|_p\le C_p\sigma_{i,k}$ for every integer $p\ge1$. Let $(A_{i,k})_k$ be random coefficients independent of $(X_{i,k})_k$. Then $\bigl|\sum_kA_{i,k}(|X_{i,k}|^2-\mathbb E|X_{i,k}|^2)\bigr|\prec\Bigl(\sum_k|A_{i,k}|^2\sigma_{i,k}^4\Bigr)^{1/2}$, in the sense of \cref{def:stoch-dominated}. -/)
  (proof := /-- \cref{thm:large-deviation-diag} with $Y=\overline X$. -/)
  (latexEnv := "corollary")]
theorem stochDominated_norm_sum_mul_norm_sq_sub {X A : ∀ i, κ i → Ω i → 𝕜} {σ : ∀ i, κ i → ℝ}
    (hX : ∀ i, iIndepFun (X i) (P i))
    (hσ : ∀ p : ℕ, p ≠ 0 → ∃ C : ℝ, ∀ i k, eLpNorm (X i k) p (P i) ≤ ENNReal.ofReal (C * σ i k))
    (hA : ∀ i k, AEMeasurable (A i k) (P i))
    (hXA : ∀ i, IndepFun (fun ω k ↦ X i k ω) (fun ω k ↦ A i k ω) (P i)) :
    StochDominated P size
      (fun i ω ↦ ‖∑ k, A i k ω * ((‖X i k ω‖ ^ 2 - ∫ ω', ‖X i k ω'‖ ^ 2 ∂P i : ℝ) : 𝕜)‖)
      fun i ω ↦ √(∑ k, ‖A i k ω‖ ^ 2 * σ i k ^ 4) := by
  have h := stochDominated_norm_diag size (Y := fun i k ω ↦ conj (X i k ω)) (τ := σ)
    (fun i ↦ (hX i).comp (fun _ x ↦ (x, conj x)) fun _ ↦
      measurable_id.prodMk RCLike.continuous_conj.measurable) hσ
    (fun p hp ↦ (hσ p hp).imp fun C hC i k ↦ (eLpNorm_star).trans_le (hC i k)) hA
    fun i ↦ (hXA i).comp (φ := fun (x : κ i → 𝕜) k ↦ (x k, conj (x k)))
      (.of_eval fun k ↦ (measurable_pi_apply k).prodMk
        (RCLike.continuous_conj.measurable.comp (measurable_pi_apply k))) measurable_id
  convert h using 5 with i ω k _ i ω k _
  · rw [RCLike.mul_conj, RCLike.ofReal_sub, RCLike.ofReal_pow, ← integral_ofReal]
    simp only [RCLike.mul_conj, RCLike.ofReal_pow]
  · ring

/-- **Large deviation bound for centred quadratic forms.** The pairs `(X i k, Y i k)`, `k : κ i`,
are independent and centred; `X i k` and `Y i k` may depend on each other. -/
@[blueprint "thm:large-deviation-quadratic"
  (title := /-- Large deviations of quadratic forms -/)
  (statement := /-- For every $i\in I$ let $(X_{i,k},Y_{i,k})_{k\in K_i}$ be a finite family of independent pairs of centred real or complex random variables with $\|X_{i,k}\|_p\le C_p\sigma_{i,k}$ and $\|Y_{i,k}\|_p\le C_p\tau_{i,k}$ for every integer $p\ge1$. Let $(A_{i,kl})$ be random coefficients independent of the pairs. Then $\bigl|\sum_{k,l}A_{i,kl}X_{i,k}Y_{i,l}-\sum_kA_{i,kk}\mathbb E[X_{i,k}Y_{i,k}]\bigr|\prec\Bigl(\sum_{k,l}|A_{i,kl}|^2\sigma_{i,k}^2\tau_{i,l}^2\Bigr)^{1/2}$, in the sense of \cref{def:stoch-dominated}. -/)
  (proof := /-- For deterministic coefficients \cref{thm:quadratic-moment} bounds every moment, with constants that depend on the exponent only, and \cref{lem:stoch-dominated-of-moments} gives the domination uniformly in the coefficients. By \cref{lem:stoch-dominated-freeze} they may be replaced by random coefficients that are independent of the variables. -/)
  (latexEnv := "theorem")]
theorem stochDominated_norm_quadratic_sub {X Y : ∀ i, κ i → Ω i → 𝕜}
    {A : ∀ i, κ i → κ i → Ω i → 𝕜} {σ τ : ∀ i, κ i → ℝ}
    (hXY : ∀ i, iIndepFun (fun k ω ↦ (X i k ω, Y i k ω)) (P i))
    (hX0 : ∀ i k, ∫ ω, X i k ω ∂P i = 0) (hY0 : ∀ i k, ∫ ω, Y i k ω ∂P i = 0)
    (hσ : ∀ p : ℕ, p ≠ 0 → ∃ C : ℝ, ∀ i k, eLpNorm (X i k) p (P i) ≤ ENNReal.ofReal (C * σ i k))
    (hτ : ∀ p : ℕ, p ≠ 0 → ∃ C : ℝ, ∀ i k, eLpNorm (Y i k) p (P i) ≤ ENNReal.ofReal (C * τ i k))
    (hA : ∀ i k l, AEMeasurable (A i k l) (P i))
    (hXYA : ∀ i, IndepFun (fun ω k ↦ (X i k ω, Y i k ω)) (fun ω k l ↦ A i k l ω) (P i)) :
    StochDominated P size
      (fun i ω ↦ ‖∑ k, ∑ l, A i k l ω * X i k ω * Y i l ω -
        ∑ k, A i k k ω * ∫ ω', X i k ω' * Y i k ω' ∂P i‖)
      fun i ω ↦ √(∑ k, ∑ l, ‖A i k l ω‖ ^ 2 * σ i k ^ 2 * τ i l ^ 2) := by
  have (i : ι) : IsProbabilityMeasure (P i) := (hXY i).isProbabilityMeasure
  obtain ⟨C₁, hC₁⟩ := hσ 1 one_ne_zero
  obtain ⟨D₁, hD₁⟩ := hτ 1 one_ne_zero
  refine StochDominated.of_indepFun (α := fun i ↦ κ i → 𝕜 × 𝕜) (β := fun i ↦ κ i → κ i → 𝕜)
    (F := fun i x a ↦ ‖∑ k, ∑ l, a k l * (x k).1 * (x l).2 -
      ∑ k, a k k * ∫ ω', X i k ω' * Y i k ω' ∂P i‖)
    (G := fun i _ a ↦ √(∑ k, ∑ l, ‖a k l‖ ^ 2 * σ i k ^ 2 * τ i l ^ 2))
    (fun i ↦ .of_eval fun k ↦
      (aemeasurable_of_eLpNorm_le (hC₁ i k)).prodMk (aemeasurable_of_eLpNorm_le (hD₁ i k)))
    (fun i ↦ .of_eval fun k ↦ .of_eval (hA i k)) hXYA
    (fun i ↦ by unfold Function.uncurry; fun_prop) (fun i ↦ by unfold Function.uncurry; fun_prop) ?_
  refine stochDominated_of_forall_two_mul (fun q ↦ by positivity) fun p hp ↦ ?_
  obtain ⟨C, hC⟩ := hσ (2 * (2 * p)) (by lia)
  obtain ⟨D, hD⟩ := hτ (2 * (2 * p)) (by lia)
  refine ⟨6 * 16 ^ p * (|C| * |D|), fun ⟨i, a⟩ ↦ ((hXY i).eLpNorm_quadratic_sub_integral_le
    (hX0 i) (hY0 i) hp (hC i) (hD i) a).trans_eq ?_⟩
  rw [sqrt_sum_sum_mul_eq univ (fun _ ↦ univ) (fun k l ↦ ‖a k l‖), ← mul_assoc]

end ProbabilityTheory

end

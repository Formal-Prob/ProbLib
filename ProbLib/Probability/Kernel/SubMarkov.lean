/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Kernel.Composition.Comp

import Architect
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import ProbLib.Probability.Kernel.Doeblin

/-!
# Kernels with total mass at most one

For a kernel `P` with total masses at most one, this file bounds the solution `f` of `f x + ∫ f d(P
x) = g x` by `g` in the supremum norm. The operator `1 + P` need not be invertible: the obstruction
is the eigenvalue `-1` of `P`, that is, periodicity. It is excluded by a common lower bound for two
consecutive powers of `P`, in the spirit of Doeblin.

## Main statements

* `ProbabilityTheory.Kernel.pow_apply_univ_le_one`: the powers have total mass at most one.
* `ProbabilityTheory.Kernel.norm_le_of_norm_add_integral_le`: the bound for `f`.

## Tags

sub-Markov kernel, Doeblin condition, aperiodicity
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory.Kernel

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Kernel X X}

/-- The powers of a kernel with total mass at most one have total mass at most one. -/
-- leanbrowse: supporting = mass of powers
@[blueprint "lem:sub-markov-pow"
  (title := /-- Powers of a sub-Markov kernel -/)
  (statement := /-- Let $P$ be a kernel on $X$ with $P_x(X)\le1$ for all $x$. Then $P^k_x(X)\le1$ for all $k\in\mathbb N$ and $x\in X$. -/)
  (proof := /-- Induction on $k$, since $P^{k+1}_x(X)=\int P_y(X)\,P^k_x(dy)$. -/)
  (latexEnv := "lemma")]
theorem pow_apply_univ_le_one (hP : ∀ x, P x Set.univ ≤ 1) (k : ℕ) (x : X) :
    (P ^ k) x Set.univ ≤ 1 := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact (measure_univ (μ := Kernel.id x)).le
  | succ k ih =>
    rw [pow_succ_apply_eq_lintegral _ _ _ .univ]
    calc ∫⁻ b, P b Set.univ ∂(P ^ k) x ≤ ∫⁻ _, 1 ∂(P ^ k) x := lintegral_mono hP
      _ ≤ 1 := by simpa using ih

/-- If `f + P f` is bounded by `G`, then `f` and `(-1) ^ k P ^ k f` differ by at most `k G`. -/
-- leanbrowse: supporting = iteration
@[blueprint "lem:sub-markov-iterate"
  (title := /-- Iteration of the equation -/)
  (statement := /-- Let $P$ be a kernel with $P_x(X)\le1$ and let $f$ be bounded and strongly measurable with $\|f(x)+\int f\,dP_x\|\le G$ for all $x$. Then $\|f(x)-(-1)^k\int f\,dP^k_x\|\le kG$. -/)
  (proof := /-- Integrate the hypothesis against $P^k_x$, whose mass is at most one by \cref{lem:sub-markov-pow}, and use induction on $k$. -/)
  (latexEnv := "lemma")]
private theorem norm_sub_integral_pow_le [CompleteSpace E] (hP : ∀ x, P x Set.univ ≤ 1)
    {f : X → E} (hf : StronglyMeasurable f) {F G : ℝ} (hF : ∀ x, ‖f x‖ ≤ F)
    (hG : ∀ x, ‖f x + ∫ y, f y ∂P x‖ ≤ G) (k : ℕ) (x : X) :
    ‖f x - (-1 : ℝ) ^ k • ∫ y, f y ∂(P ^ k) x‖ ≤ k * G := by
  have hfin : ∀ k, IsFiniteKernel (P ^ k) := fun k ↦
    ⟨⟨1, ENNReal.one_lt_top, pow_apply_univ_le_one hP k⟩⟩
  have hP1 : IsFiniteKernel P := ⟨⟨1, ENNReal.one_lt_top, hP⟩⟩
  have hi : ∀ k x, Integrable f ((P ^ k) x) := fun k x ↦
    .of_bound hf.aestronglyMeasurable F (.of_forall hF)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG x)
  induction k with
  | zero =>
    have h1 : (P ^ 0) x = Measure.dirac x := Kernel.id_apply x
    rw [h1, integral_dirac' f x hf]
    simp
  | succ k ih =>
    have hcomp : ∫ y, f y ∂(P ^ (k + 1)) x = ∫ y, ∫ w, f w ∂P y ∂(P ^ k) x := by
      have h1 : P ^ (k + 1) = P ∘ₖ (P ^ k) := pow_succ' P k
      rw [h1]
      exact integral_comp (h1 ▸ hi (k + 1) x)
    have hPf : Integrable (fun y ↦ ∫ w, f w ∂P y) ((P ^ k) x) := by
      refine .of_bound (hf.integral_kernel (κ := P)).aestronglyMeasurable (F * 1)
        (.of_forall fun y ↦ (norm_integral_le_of_norm_le_const (.of_forall hF)).trans ?_)
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.one_ne_top (hP y))
        ((norm_nonneg _).trans (hF x))
    have hsum : ‖∫ y, f y ∂(P ^ k) x + ∫ y, f y ∂(P ^ (k + 1)) x‖ ≤ G := by
      rw [hcomp, ← integral_add (hi k x) hPf]
      refine (norm_integral_le_of_norm_le_const (.of_forall hG)).trans ?_
      exact mul_le_of_le_one_right hG0
        (ENNReal.toReal_mono ENNReal.one_ne_top (pow_apply_univ_le_one hP k x))
    calc _ = ‖(f x - (-1 : ℝ) ^ k • ∫ y, f y ∂(P ^ k) x) +
          (-1 : ℝ) ^ k • (∫ y, f y ∂(P ^ k) x + ∫ y, f y ∂(P ^ (k + 1)) x)‖ := by
          congr 1; rw [pow_succ (-1 : ℝ)]; module
      _ ≤ k * G + G := (norm_add_le _ _).trans (add_le_add ih
        (by rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact hsum))
      _ = _ := by push_cast; ring

/-- **Bound for `(1 + P)⁻¹`.** Let `P` be a kernel with total masses at most one such that the
powers `P ^ L` and `P ^ (L + 1)` both dominate `ε • ν` at every point, for a probability measure `ν`
and `ε > 0`. If `f` is bounded and `f + P f` is bounded by `G`, then `f` is bounded by
`(L + 1) / ε * G`. If all total masses are equal to one, the condition on `P ^ (L + 1)` follows from
the one on `P ^ L`. -/
@[blueprint "prop:sub-markov-one-add"
  (title := /-- Inverting one plus a sub-Markov kernel -/)
  (statement := /-- Let $P$ be a kernel on $X$ with $P_x(X)\le1$ for all $x$, let $\nu$ be a probability measure, $\varepsilon>0$ and $L\in\mathbb N$ with $P^L_x\ge\varepsilon\nu$ and $P^{L+1}_x\ge\varepsilon\nu$ for all $x$. Let $f$ be a bounded strongly measurable function with values in a real Banach space, and $\|f(x)+\int f\,dP_x\|\le G$ for all $x$. Then $\|f(x)\|\le\frac{L+1}\varepsilon G$ for all $x$. -/)
  (proof := /-- By \cref{lem:sub-markov-iterate} for $L$ and $L+1$, $2f(x)$ differs from $(-1)^L\left(\int f\,dP^L_x-\int f\,dP^{L+1}_x\right)$ by at most $(2L+1)G$. By \cref{lem:sub-markov-pow,lem:sub-markov-difference} the difference of the integrals is at most $2(1-\varepsilon)\sup\|f\|$. Take the supremum over $x$. -/)
  (latexEnv := "proposition")]
theorem norm_le_of_norm_add_integral_le [CompleteSpace E] (hP : ∀ x, P x Set.univ ≤ 1)
    {ν : Measure X} [IsProbabilityMeasure ν] {ε : ℝ≥0} (hε : 0 < ε) {L : ℕ}
    (h₁ : ∀ x, ε • ν ≤ (P ^ L) x) (h₂ : ∀ x, ε • ν ≤ (P ^ (L + 1)) x) {f : X → E}
    (hf : StronglyMeasurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) {G : ℝ}
    (hG : ∀ x, ‖f x + ∫ y, f y ∂P x‖ ≤ G) (x : X) : ‖f x‖ ≤ (L + 1) / ε * G := by
  obtain ⟨C, hC⟩ := hb
  have hbdd : BddAbove (Set.range fun x ↦ ‖f x‖) := ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩
  set F := ⨆ x, ‖f x‖
  have hF : ∀ x, ‖f x‖ ≤ F := le_ciSup hbdd
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG x)
  have hle : ∀ x, ‖f x‖ ≤ (L + 1) * G + (1 - ε) * F := fun x ↦ by
    have hd := norm_integral_sub_integral_le_of_smul_le (pow_apply_univ_le_one hP L x)
      (pow_apply_univ_le_one hP (L + 1) x) (h₁ x) (h₂ x) hf hF
    have ha := norm_sub_integral_pow_le hP hf hF hG L x
    have hb := norm_sub_integral_pow_le hP hf hF hG (L + 1) x
    set p := ∫ y, f y ∂(P ^ L) x
    set q := ∫ y, f y ∂(P ^ (L + 1)) x
    have h2 : (2 : ℝ) • f x = (f x - (-1 : ℝ) ^ L • p) + (f x - (-1 : ℝ) ^ (L + 1) • q) +
        (-1 : ℝ) ^ L • (p - q) := by
      rw [pow_succ (-1 : ℝ)]; module
    have h3 : 2 * ‖f x‖ ≤ L * G + (L + 1 : ℕ) * G + 2 * (1 - ε) * F := by
      calc 2 * ‖f x‖ = ‖(2 : ℝ) • f x‖ := by simp [norm_smul]
        _ ≤ _ := by
          rw [h2]
          refine (norm_add₃_le).trans (add_le_add (add_le_add ha hb) ?_)
          simpa [norm_smul] using hd
    push_cast at h3
    nlinarith
  have : Nonempty X := ⟨x⟩
  have hFle : F ≤ (L + 1) * G + (1 - ε) * F := ciSup_le hle
  have hε' : (0 : ℝ) < ε := hε
  rw [div_mul_eq_mul_div, le_div_iff₀ hε']
  nlinarith [hF x]

end ProbabilityTheory.Kernel

end

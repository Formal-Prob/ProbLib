/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Architect
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Sub

/-!
# Doeblin contraction

## Main statements

* `MeasureTheory.norm_integral_sub_integral_le_of_smul_le`: averages of a bounded function with values in a
  normed space against two measures of mass at most one with a common part `ε ν` differ by at most
  `2 (1 - ε)` times its bound.
* `MeasureTheory.abs_integral_sub_integral_le_of_smul_le`: for probability measures and a real function, the
  averages differ by at most `1 - ε` times its oscillation.
-/

public section

open scoped NNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- Two measures of mass at most one with a common part integrate a bounded function to nearby
values. -/
@[blueprint "lem:sub-markov-difference"
  (title := /-- Integrals against measures with a common part -/)
  (statement := /-- Let $p,q$ be measures of mass at most one, $\nu$ a probability measure and $\varepsilon\ge0$ with $\varepsilon\nu\le p$ and $\varepsilon\nu\le q$. If $f$ is strongly measurable with $\|f\|\le F$, then $\left\|\int f\,dp-\int f\,dq\right\|\le2(1-\varepsilon)F$. -/)
  (proof := /-- Subtract $\varepsilon\nu$ from both measures. The remainders have mass at most $1-\varepsilon$. -/)
  (latexEnv := "lemma")]
theorem norm_integral_sub_integral_le_of_smul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p q ν : Measure X} [IsProbabilityMeasure ν] {ε : ℝ≥0}
    (hp₁ : p Set.univ ≤ 1) (hq₁ : q Set.univ ≤ 1) (hp : ε • ν ≤ p) (hq : ε • ν ≤ q) {f : X → E}
    (hf : StronglyMeasurable f) {F : ℝ} (hF : ∀ x, ‖f x‖ ≤ F) :
    ‖∫ x, f x ∂p - ∫ x, f x ∂q‖ ≤ 2 * (1 - ε) * F := by
  have key : ∀ r : Measure X, r Set.univ ≤ 1 → ε • ν ≤ r →
      ‖∫ x, f x ∂r - ∫ x, f x ∂(ε • ν)‖ ≤ (1 - ε) * F := fun r hr₁ hr ↦ by
    have : IsFiniteMeasure r := ⟨hr₁.trans_lt ENNReal.one_lt_top⟩
    have hadd := Measure.sub_add_cancel_of_le hr
    have hi : ∀ μ : Measure X, [IsFiniteMeasure μ] → Integrable f μ := fun μ _ ↦
      .of_bound hf.aestronglyMeasurable F (.of_forall hF)
    conv_lhs => rw [← hadd, integral_add_measure (hi _) (hi _), add_sub_cancel_right]
    have hmass : (r - ε • ν).real Set.univ ≤ 1 - ε := by
      have h1 : (r - ε • ν).real Set.univ + (ε • ν).real Set.univ = r.real Set.univ := by
        rw [← measureReal_add_apply, hadd]
      have h2 : r.real Set.univ ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top hr₁
      have h3 : (ε • ν).real Set.univ = ε := by simp [measureReal_nnreal_smul_apply]
      linarith
    refine (norm_integral_le_of_norm_le_const (.of_forall hF)).trans ?_
    rw [mul_comm]
    obtain ⟨x⟩ : Nonempty X := ν.nonempty_of_neZero
    exact mul_le_mul_of_nonneg_right hmass ((norm_nonneg _).trans (hF x))
  calc _ = ‖(∫ x, f x ∂p - ∫ x, f x ∂(ε • ν)) - (∫ x, f x ∂q - ∫ x, f x ∂(ε • ν))‖ := by
        congr 1; abel
    _ ≤ (1 - ε) * F + (1 - ε) * F := (norm_sub_le _ _).trans
        (add_le_add (key p hp₁ hp) (key q hq₁ hq))
    _ = _ := by ring

/-- **Doeblin contraction**: two probability measures with a common part `ε ν` integrate a function
with values in `[a, b]` to numbers at distance at most `(1 - ε) (b - a)`. -/
-- leanbrowse: supporting = classical form for probability measures, not used in the library
@[blueprint "prop:doeblin-contraction"
  (title := /-- Doeblin contraction -/)
  (statement := /-- Let $p,q,\nu$ be probability measures with $\varepsilon\nu\le p$ and $\varepsilon\nu\le q$. If $u$ is measurable with values in $[a,b]$, then $\bigl|\int u\,dp-\int u\,dq\bigr|\le(1-\varepsilon)(b-a)$. -/)
  (proof := /-- Apply \cref{lem:sub-markov-difference} to $u-\frac{a+b}2$, which is at most $\frac{b-a}2$ in absolute value. -/)
  (latexEnv := "proposition")]
theorem abs_integral_sub_integral_le_of_smul_le {p q ν : Measure X} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure ν] {ε : ℝ≥0} (hp : ε • ν ≤ p) (hq : ε • ν ≤ q)
    {u : X → ℝ} (hu : Measurable u) {a b : ℝ} (hab : ∀ x, u x ∈ Set.Icc a b) :
    |∫ x, u x ∂p - ∫ x, u x ∂q| ≤ (1 - ε) * (b - a) := by
  have hi (m : Measure X) [IsProbabilityMeasure m] : Integrable u m :=
    .of_mem_Icc a b hu.aemeasurable (.of_forall hab)
  have h := norm_integral_sub_integral_le_of_smul_le prob_le_one prob_le_one hp hq
    (hu.sub_const ((a + b) / 2)).stronglyMeasurable (F := (b - a) / 2) fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hab x).1, (hab x).2]
  rw [integral_sub (hi p) (integrable_const _), integral_sub (hi q) (integrable_const _)] at h
  simp only [integral_const, probReal_univ, one_smul, sub_sub_sub_cancel_right,
    Real.norm_eq_abs] at h
  linarith

end MeasureTheory

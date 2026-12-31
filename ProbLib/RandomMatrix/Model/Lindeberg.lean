/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Architect
import ProbLib.Analysis.LpNormBound

/-!
# Lindeberg's condition for random matrices

The quantity in Lindeberg's condition is the average over the rows of the part of the second moments
that comes from entries larger than `a`. The condition says that it tends to zero along a sequence of
matrices for every fixed `a > 0`.

## Main definitions

* `RandomMatrix.lindebergSum`: the average for one matrix.

## Main statements

* `RandomMatrix.lindebergSum_le_of_eLpNorm_four_le`: a bound for entries with fourth moments.

## Tags

Lindeberg condition, random matrix
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace RandomMatrix

variable {n Ω : Type*} [Fintype n] [MeasurableSpace Ω]

/-- The average over the rows of the second moments of the entries, restricted to the event that the
entry is larger than `a` in modulus. It is `0` in dimension zero. For an entry that is not square
integrable the corresponding term may be `0` by convention. -/
@[blueprint "def:lindeberg-sum"
  (title := /-- Lindeberg sum of a random matrix -/)
  (statement := /-- For a random $N\times N$ matrix $H$ and $a\in\mathbb R$ put $L_H(a)=\frac1N\sum_{i,j}\mathbb E|h_{ij}|^2\mathbf 1(|h_{ij}|>a)$. -/)]
noncomputable def lindebergSum (H : Ω → Matrix n n ℂ) (P : Measure Ω) (a : ℝ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * ∑ i, ∑ j, ∫ ω in {ω | a < ‖H ω i j‖}, ‖H ω i j‖ ^ 2 ∂P

variable {H : Ω → Matrix n n ℂ} {P : Measure Ω} {a : ℝ}

/-- The Lindeberg sum is non-negative. -/
@[blueprint "lem:lindeberg-sum-nonneg"
  (title := /-- The Lindeberg sum is non-negative -/)
  (statement := /-- The quantity $L_H(a)$ of \cref{def:lindeberg-sum} is non-negative. -/)
  (proof := /-- All terms are integrals of non-negative functions. -/)
  (latexEnv := "lemma")]
theorem lindebergSum_nonneg (H : Ω → Matrix n n ℂ) (P : Measure Ω) (a : ℝ) :
    0 ≤ lindebergSum H P a :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    integral_nonneg fun _ ↦ by positivity)

/-- The second moment on the event of large values, in terms of the fourth moment. -/
private theorem setIntegral_norm_sq_le {f : Ω → ℂ} (hf : Measurable f) (ha : 0 < a) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : eLpNorm f 4 P ≤ ENNReal.ofReal B) :
    ∫ ω in {ω | a < ‖f ω‖}, ‖f ω‖ ^ 2 ∂P ≤ B ^ 4 / a ^ 2 := by
  have h4 : ∫⁻ ω, ‖f ω‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (B ^ 4) := by
    have h := eLpNorm_natCast_pow_eq_lintegral (P := P) four_ne_zero hf.aestronglyMeasurable
    rw [← h, ENNReal.ofReal_pow hB0]
    exact pow_le_pow_left (by exact_mod_cast hB) 4
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω ↦ by positivity)
    (hf.norm.pow_const 2).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have hle : ∫⁻ ω in {ω | a < ‖f ω‖}, ENNReal.ofReal (‖f ω‖ ^ 2) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (a ^ 2)⁻¹ * ‖f ω‖ₑ ^ 4 ∂P := by
    refine (setLIntegral_mono_ae' (measurableSet_lt measurable_const hf.norm)
      (.of_forall fun ω hω ↦ ?_)).trans (setLIntegral_le_lintegral _ _)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hω' : a < ‖f ω‖ := hω
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), show 4 = 2 + 2 from rfl, pow_add]
    gcongr
  refine hle.trans ?_
  rw [lintegral_const_mul _ (hf.eNorm.pow_const 4), div_eq_inv_mul,
    ENNReal.ofReal_mul (by positivity)]
  gcongr

/-- **Fourth moments control the Lindeberg sum.** If all entries have norm at most `B / √N` in `L⁴`,
then the Lindeberg sum at level `a` is at most `B ^ 4 / (N * a ^ 2)`. -/
@[blueprint "lem:lindeberg-fourth-moment"
  (title := /-- Fourth moments control the Lindeberg sum -/)
  (statement := /-- Let $H$ be a random $N\times N$ matrix with measurable entries and $\|h_{ij}\|_4\le B/\sqrt N$ for all $i,j$, and let $a>0$. Then the quantity of \cref{def:lindeberg-sum} satisfies $L_H(a)\le\frac{B^4}{Na^2}$. -/)
  (proof := /-- $|h|^2\mathbf 1(|h|>a)\le a^{-2}|h|^4$. -/)
  (latexEnv := "lemma")]
theorem lindebergSum_le_of_eLpNorm_four_le (hm : ∀ i j, Measurable fun ω ↦ H ω i j) {B : ℝ}
    (hB0 : 0 ≤ B)
    (hB : ∀ i j, eLpNorm (fun ω ↦ H ω i j) 4 P ≤ ENNReal.ofReal (B / √(Fintype.card n)))
    (ha : 0 < a) : lindebergSum H P a ≤ B ^ 4 / (Fintype.card n * a ^ 2) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [lindebergSum]
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h (i j : n) := setIntegral_norm_sq_le (hm i j) ha (by positivity) (hB i j)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ h i j)
    (by positivity)).trans_eq ?_
  have h4 : √(Fintype.card n : ℝ) ^ 4 = (Fintype.card n : ℝ) ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hN.le]
  simp only [sum_const, card_univ, nsmul_eq_mul, div_pow, h4]
  field_simp

end RandomMatrix

end

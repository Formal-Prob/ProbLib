/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Architect
import Mathlib.MeasureTheory.Measure.Real

/-!
# Simultaneous tests on an interval

A pointwise probability bound gives simultaneous tests bracketing every point of an interval.
The grid has spacing at most the inverse square of the sample size.
-/

public section

namespace MeasureTheory

/-- Two events that hold with large probability hold together with large probability. -/
-- leanbrowse: supporting = finite unions
@[blueprint "lem:two-likely-properties"
  (title := /-- Two likely events -/)
  (statement := /-- If $a,b\ge0$, $\mathbb P(A^c)\le a$, $\mathbb P(B^c)\le b$ and $a+b\le c$, then $\mathbb P((A\cap B)^c)\le c$. -/)
  (proof := /-- Union bound. -/)
  (latexEnv := "lemma")]
theorem measure_compl_inter_le_ofReal {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    {A B : Set Ω} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : P Aᶜ ≤ ENNReal.ofReal a)
    (hB : P Bᶜ ≤ ENNReal.ofReal b) (h : a + b ≤ c) : P (A ∩ B)ᶜ ≤ ENNReal.ofReal c := by
  rw [Set.compl_inter]
  refine (measure_union_le _ _).trans ((add_le_add hA hB).trans ?_)
  rw [← ENNReal.ofReal_add ha hb]
  exact ENNReal.ofReal_le_ofReal h

/-- A polynomial tail bound survives intersection at the cost of one power. -/
-- leanbrowse: supporting = finite unions
@[blueprint "lem:two-power-exceptions"
  (title := /-- Two exceptional sets -/)
  (statement := /-- For $N\ge2$, two exceptions of size $N^{-D-1}$ cost at most $N^{-D}$. -/)
  (proof := /-- Use \cref{lem:two-likely-properties} and $2/N\le1$. -/)
  (latexEnv := "lemma")]
theorem measure_compl_inter_le_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B : Set Ω}
    {N D : ℝ} (hN : 2 ≤ N) (hA : P Aᶜ ≤ ENNReal.ofReal (N ^ (-(D + 1))))
    (hB : P Bᶜ ≤ ENNReal.ofReal (N ^ (-(D + 1)))) : P (A ∩ B)ᶜ ≤ ENNReal.ofReal (N ^ (-D)) := by
  have hN0 : 0 < N := by linarith
  refine measure_compl_inter_le_ofReal (by positivity) (by positivity) hA hB ?_
  rw [show -(D + 1) = -D - 1 by ring, Real.rpow_sub hN0, Real.rpow_one, ← add_div,
    div_le_iff₀ hN0, ← two_mul, mul_comm]
  gcongr

/-- Every point has successful tests on both sides within one step with high probability. -/
@[blueprint "lem:interval-grid-tests"
  (title := /-- Bracketing by successful tests -/)
  (statement := /-- On $[a,b]$ of length at most $N\ge2$, pointwise exceptions of size $N^{-D-4}$ allow simultaneous bracketing by successful tests at distance at most $N^{-2}$ with exception $N^{-D}$. -/)
  (proof := /-- Clip the grid $a+j/N^2$ at $b$ and sum over $0\le j\le N^3+1$. -/)
  (latexEnv := "lemma")]
theorem measure_compl_bracket_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {a b D : ℝ} {T : ℝ → Set Ω} (hN : 2 ≤ (N : ℝ)) (hab : a ≤ b) (hlen : b - a ≤ N)
    (h : ∀ y ∈ Set.Icc a b, P (T y)ᶜ ≤ ENNReal.ofReal ((N : ℝ) ^ (-(D + 4)))) :
    P {ω | ∀ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc a b, ∃ z ∈ Set.Icc a b,
      y ≤ x ∧ x ≤ z ∧ z - y ≤ ((N : ℝ) ^ 2)⁻¹ ∧ ω ∈ T y ∧ ω ∈ T z}ᶜ ≤
      ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
  have hn : (0 : ℝ) < N := by linarith
  let f (j : ℕ) := min b (a + j / (N : ℝ) ^ 2)
  have hf (j) : f j ∈ Set.Icc a b :=
    ⟨le_min hab (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩
  let S := Finset.range (N ^ 3 + 2)
  refine le_trans (b := P (⋃ j ∈ S, (T (f j))ᶜ)) (measure_mono ?_) ?_
  · intro ω hω
    by_contra hbad
    have good (j : ℕ) (hj : j < N ^ 3 + 2) : ω ∈ T (f j) := by
      by_contra hh
      exact hbad (Set.mem_biUnion (Finset.mem_range.mpr hj) hh)
    apply hω
    rintro x ⟨hx, hx'⟩
    let j := ⌊(x - a) * (N : ℝ) ^ 2⌋₊
    have hj : (j : ℝ) ≤ (x - a) * (N : ℝ) ^ 2 :=
      Nat.floor_le (mul_nonneg (sub_nonneg.mpr hx) (by positivity))
    have hj' : j ≤ N ^ 3 := by
      have hpow : (j : ℝ) ≤ (N : ℝ) ^ 3 :=
        hj.trans ((mul_le_mul_of_nonneg_right (by linarith : x - a ≤ N)
          (sq_nonneg _)).trans_eq (by ring))
      exact_mod_cast hpow
    have hy := (div_le_iff₀ (by positivity : 0 < (N : ℝ) ^ 2)).mpr hj
    have hz := (lt_div_iff₀ (by positivity : 0 < (N : ℝ) ^ 2)).mpr
      (Nat.lt_floor_add_one ((x - a) * (N : ℝ) ^ 2))
    have heq : f j = a + j / (N : ℝ) ^ 2 := min_eq_right (by linarith)
    refine ⟨_, hf j, _, hf (j + 1), heq.trans_le (by linarith), le_min hx' ?_, ?_,
      good _ (by omega), good _ (by omega)⟩
    · push_cast
      linarith
    rw [heq]
    apply le_trans (sub_le_sub (min_le_right _ _) le_rfl)
    push_cast
    exact le_of_eq (by ring)
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
    (fun j _ ↦ h _ (hf j))).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hcard : (S.card : ℝ) ≤ (N : ℝ) ^ 4 := by
    simp only [S, Finset.card_range, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hN 3,
      mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ (N : ℝ) ^ 3)]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_add hn]
  push_cast
  ring_nf

end MeasureTheory

end

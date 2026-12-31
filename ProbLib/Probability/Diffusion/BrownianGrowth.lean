/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Airy.Defs
public import ProbLib.Probability.Diffusion.WienerReal

import Architect
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import ProbLib.Probability.Concentration.PartialSums

/-!
# Oscillations of Brownian motion

Almost surely Brownian motion starts at zero and its local oscillations grow at most
as the cube root of time. On each interval we pass from finite grids to continuous time
using a countable dense set. The fourth moment bound on overlapping intervals of length
three gives summable failure probabilities, so Borel–Cantelli controls all late intervals.

## Tags

Brownian motion, maximal inequality, Borel–Cantelli
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Finite grids -/

/-- A prefix of consecutive differences telescopes at the last included vertex. -/
@[blueprint "lem:tw-prefix"
  (title := /-- Telescoping a prefix -/)
  (statement := /-- The first $k$ consecutive differences of $f$ sum to $f(k)-f(0)$. -/)
  (proof := /-- Sum the differences of $i\mapsto f(\min(i,k))$. -/)
  (latexEnv := "lemma")]
private theorem sum_prefix_sub {n : ℕ} (f : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    (∑ i : Fin n, if i.val < k.val then f i.succ - f i.castSucc else 0) = f k - f 0 := by
  let g (i : Fin (n + 1)) := f (min i k)
  calc
    _ = ∑ i : Fin n, (g i.succ - g i.castSucc) := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with h
      · have hs : i.succ ≤ k := h
        have hc : i.castSucc ≤ k := le_of_lt h
        simp only [g, min_eq_left hs, min_eq_left hc]
      · have hc : k ≤ i.castSucc := le_of_not_gt h
        have hs := hc.trans (Fin.castSucc_le_succ i)
        simp [g, min_eq_right hs, min_eq_right hc]
    _ = g (Fin.last n) - g 0 := by
      rw [Finset.sum_sub_distrib]
      linarith only [Fin.sum_univ_succ g, Fin.sum_univ_castSucc g]
    _ = _ := by simp [g, min_eq_right (Fin.le_last k)]

/-- On an ordered grid the terminal Gaussian moment controls the largest displacement. -/
@[blueprint "lem:tw-grid"
  (title := /-- Ordered times, $X_k=B_{t_k}-B_{t_0}$, integer $p\ge1$, $u>0$ -/)
  (statement := /-- For \cref{def:tw-wiener}, $u^pP(\max_{k\le n}|X_k|\ge u)\le E|X_n|^p$. -/)
  (proof := /-- Use \cref{lem:tw-brownian-coordinate,lem:tw-wiener-prob,lem:tw-prefix,lem:tw-maximal}. -/)
  (latexEnv := "lemma")]
private theorem measureReal_grid_le {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t)
    {p : ℕ} (hp : 1 ≤ p) {u : ℝ} (hu : 0 < u) :
    u ^ p * wienerReal.real {b | ∃ k, u ≤ |b (t k) - b (t 0)|} ≤
      ∫ b, |b (t (Fin.last n)) - b (t 0)| ^ p ∂wienerReal := by
  have hB := isPreBrownianReal_wienerReal
  have hi := hB.hasIndepIncrements n t ht
  have h := hi.measureReal_max_partialSum_le
    (fun i ↦ (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _))
    (fun i ↦ by
      rw [integral_sub (hB.integrable_eval _) (hB.integrable_eval _),
        hB.integral_eval, hB.integral_eval, sub_zero])
    hp (fun i ↦ by
      simpa using! (hB.hasLaw_sub (t i.succ) (t i.castSucc)).memLp (memLp_id_gaussianReal p)) hu
  have hsum (b : C(ℝ≥0, ℝ)) :
      (∑ i : Fin n, (b (t i.succ) - b (t i.castSucc))) = b (t (Fin.last n)) - b (t 0) := by
    simpa using sum_prefix_sub (fun i ↦ b (t i)) (Fin.last n)
  simp_rw [hsum] at h
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)) h
  rintro b ⟨k, hk⟩
  exact ⟨k.val, by omega, by rwa [sum_prefix_sub (fun i ↦ b (t i))]⟩

/-! ### Passage to continuous time -/

/-- The maximal moment bound on a compact interval of Brownian time. -/
@[blueprint "lem:tw-interval"
  (title := /-- $X_t=B_t-B_a$ on $[a,c]$, integer $p\ge1$, $u>0$ -/)
  (statement := /-- Under \cref{def:tw-wiener}, $P(\max_t|X_t|>u)\le E|X_c|^p/u^p$. -/)
  (proof := /-- Use \cref{lem:tw-grid,lem:tw-wiener-prob} on growing dense grids. -/)
  (latexEnv := "lemma")]
private theorem wienerReal_measure_max_sub_le {a c : ℝ≥0} (hac : a ≤ c) {p : ℕ} (hp : 1 ≤ p)
    {u : ℝ} (hu : 0 < u) :
    wienerReal {b | ∃ t ∈ Set.Icc a c, u < |b t - b a|} ≤
      ENNReal.ofReal ((∫ b, |b c - b a| ^ p ∂wienerReal) / u ^ p) := by
  have : Nonempty (Set.Icc a c) := ⟨⟨a, le_rfl, hac⟩⟩
  let q := TopologicalSpace.denseSeq (Set.Icc a c)
  let E (i : ℕ) := {b : C(ℝ≥0, ℝ) | u < |b (q i) - b a|}
  have hsub : {b : C(ℝ≥0, ℝ) | ∃ t ∈ Set.Icc a c, u < |b t - b a|} ⊆ ⋃ i, E i := by
    rintro b ⟨t, ht, hbt⟩
    by_contra hn
    apply hbt.not_ge
    exact (TopologicalSpace.denseRange_denseSeq (Set.Icc a c)).induction_on ⟨t, ht⟩
      (p := fun x ↦ |b x - b a| ≤ u) (isClosed_le (by fun_prop) continuous_const)
      (fun i ↦ le_of_not_gt fun h ↦ hn (Set.mem_iUnion.mpr ⟨i, h⟩))
  refine le_trans (measure_mono hsub) ?_
  rw [measure_iUnion_eq_iSup_accumulate]
  refine iSup_le fun l ↦ ?_
  let S := insert a (insert c ((Finset.range (l + 1)).image fun i ↦ (q i).val))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_ne_zero.mpr (show S.Nonempty from ⟨a, by simp [S]⟩))
  let t := S.orderEmbOfFin hn
  have hmem (i) : t i ∈ Set.Icc a c := by
    have h := S.orderEmbOfFin_mem hn i
    simp only [S, Finset.mem_insert, Finset.mem_image] at h
    rcases h with h | h | ⟨j, _, h⟩
    · exact h.symm ▸ Set.left_mem_Icc.mpr hac
    · exact h.symm ▸ Set.right_mem_Icc.mpr hac
    · exact h ▸ (q j).property
  have hrange : Set.range t = S := S.range_orderEmbOfFin hn
  have ha : t 0 = a := by
    obtain ⟨i, hi⟩ : a ∈ Set.range t := by rw [hrange]; simp [S]
    exact le_antisymm ((t.monotone (Fin.zero_le i)).trans_eq hi) (hmem 0).1
  have hc : t (Fin.last n) = c := by
    obtain ⟨i, hi⟩ : c ∈ Set.range t := by rw [hrange]; simp [S]
    exact le_antisymm (hmem _).2 (hi.symm.trans_le (t.monotone (Fin.le_last i)))
  have h := measureReal_grid_le t.monotone hp hu
  rw [ha, hc] at h
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity), le_div_iff₀'
    (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)) h
  intro b hb
  obtain ⟨i, hi, hbi⟩ := Set.mem_accumulate.mp hb
  obtain ⟨k, hk⟩ : (q i).val ∈ Set.range t := by
    rw [hrange]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr (by omega), rfl⟩))
  exact ⟨k, by rw [hk]; exact le_of_lt hbi⟩

/-! ### Growth on overlapping intervals -/

/-- Eventually the displacement on each block `[j, j+3]` is at most `(j+1)^(1/3)`. -/
@[blueprint "lem:tw-blocks"
  (title := /-- Almost sure bound for all large integers $j$ -/)
  (statement := /-- Under \cref{def:tw-wiener}, $|b_t-b_j|^3\le j+1$ on $[j,j+3]$. -/)
  (proof := /-- Use \cref{lem:tw-brownian-coordinate,lem:tw-interval} at $p=4$ and Borel--Cantelli. -/)
  (latexEnv := "lemma")]
private theorem ae_eventually_block :
    ∀ᵐ b ∂wienerReal, ∀ᶠ j : ℕ in atTop, ∀ x : ℝ, (j : ℝ) ≤ x → x ≤ j + 3 →
      |b x.toNNReal - b j| ^ 3 ≤ (j : ℝ) + 1 := by
  let u (j : ℕ) := ((j : ℝ) + 1) ^ (1 / 3 : ℝ)
  let E (j : ℕ) := {b : C(ℝ≥0, ℝ) | ∃ t ∈ Set.Icc (j : ℝ≥0) (j + 3), u j < |b t - b j|}
  let M := ∫ x : ℝ, |x| ^ 4 ∂gaussianReal 0 3
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ by positivity
  have hprob (j : ℕ) : wienerReal (E j) ≤
      ENNReal.ofReal (M * (1 / |(j : ℝ) + 1| ^ (4 / 3 : ℝ))) := by
    have hB := isPreBrownianReal_wienerReal
    have hv : nnDist ((j : ℝ≥0) + 3).val (j : ℝ≥0).val = 3 := by
      ext
      simp
    have hm := (hB.hasLaw_sub (j + 3) j).integral_comp
      (f := fun x ↦ |x| ^ 4) (by fun_prop)
    rw [hv] at hm
    change (∫ b, |b ((j : ℝ≥0) + 3) - b j| ^ 4 ∂wienerReal) = M at hm
    have hu : u j ^ 4 = |(j : ℝ) + 1| ^ (4 / 3 : ℝ) := by
      unfold u
      rw [← Real.rpow_mul_natCast (by positivity), abs_of_pos (by positivity)]
      norm_num
    have h := wienerReal_measure_max_sub_le (a := j) (c := j + 3)
      (le_add_of_nonneg_right (by positivity)) (p := 4) (by decide)
      (u := u j) (by unfold u; positivity)
    rwa [hm, hu, ← mul_one_div] at h
  have hs := ((Real.summable_one_div_nat_add_rpow 1 (4 / 3)).mpr (by norm_num)).mul_left M
  have hfin : (∑' j, wienerReal (E j)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum hprob)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with b hb
  filter_upwards [hb] with j hj
  intro x hx hx'
  have ht : x.toNNReal ∈ Set.Icc (j : ℝ≥0) (j + 3) := by
    constructor
    · simpa using Real.toNNReal_le_toNNReal hx
    · simpa [Real.toNNReal_le_iff_le_coe] using hx'
  have hle : |b x.toNNReal - b j| ≤ u j := le_of_not_gt fun h ↦ hj ⟨_, ht, h⟩
  refine (pow_le_pow_left₀ (abs_nonneg _) hle 3).trans_eq ?_
  unfold u
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- The block at the integer part of the smaller time covers both arguments. -/
@[blueprint "lem:tw-cover"
  (title := /-- Continuous paths with the eventual block bound -/)
  (statement := /-- If eventually $|b_t-b_j|^3\le j+1$ on $[j,j+3]$, \cref{def:tw-growth} holds. -/)
  (proof := /-- Bound an initial compact interval separately and use the triangle inequality. -/)
  (latexEnv := "lemma")]
private theorem growth_of_eventually_block {b : C(ℝ≥0, ℝ)}
    (hb : ∀ᶠ j : ℕ in atTop, ∀ x : ℝ, (j : ℝ) ≤ x → x ≤ j + 3 →
      |b x.toNNReal - b j| ^ 3 ≤ (j : ℝ) + 1) :
    ∃ A : ℝ, Airy.Growth A (fun x ↦ b x.toNNReal) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := N + 3)).exists_bound_of_continuousOn
    (b.continuous.comp continuous_real_toNNReal).continuousOn
  refine ⟨max 8 ((D + D) ^ 3), ?_⟩
  intro x y hx hy hxy
  let j := ⌊min x y⌋₊
  have hj : (j : ℝ) ≤ min x y := Nat.floor_le (le_min hx hy)
  obtain ⟨hjx, hjy⟩ := le_min_iff.mp hj
  have hmax : max x y ≤ (j : ℝ) + 3 := by
    have hl : min x y < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hl, hxy, max_sub_min_eq_abs' x y]
  obtain ⟨hx', hy'⟩ := max_le_iff.mp hmax
  by_cases hn : N ≤ j
  · let d := max |b x.toNNReal - b j| |b y.toNNReal - b j|
    have hd : d ^ 3 ≤ (j : ℝ) + 1 := by
      unfold d
      rcases max_choice |b x.toNNReal - b j| |b y.toNNReal - b j| with h | h
      · exact h.symm ▸ hN j hn x hjx hx'
      · exact h.symm ▸ hN j hn y hjy hy'
    have hle : |b x.toNNReal - b y.toNNReal| ≤ 2 * d := by
      refine (abs_sub_le _ (b j) _).trans ?_
      rw [abs_sub_comm (b j), two_mul]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    refine (pow_le_pow_left₀ (abs_nonneg _) hle 3).trans ?_
    rw [mul_pow]
    norm_num
    exact mul_le_mul (le_max_left _ _) (hd.trans (by linarith)) (by positivity)
      (le_max_of_le_left (by norm_num))
  · have hjN : (j : ℝ) ≤ N := by exact_mod_cast le_of_not_ge hn
    have hle : |b x.toNNReal - b y.toNNReal| ≤ D + D := by
      simpa using (norm_sub_le _ _).trans (add_le_add (hD x ⟨hx, by linarith⟩)
        (hD y ⟨hy, by linarith⟩))
    refine (pow_le_pow_left₀ (abs_nonneg _) hle 3).trans ((le_max_right 8 _).trans ?_)
    exact le_mul_of_one_le_right (le_max_of_le_left (by norm_num)) (by linarith)

/-- The Brownian path satisfies the deterministic oscillation bound almost surely. -/
@[blueprint "lem:tw-ae-growth"
  (title := /-- Brownian oscillations -/)
  (statement := /-- Under \cref{def:tw-wiener}, $b_0=0$ and \cref{def:tw-growth} holds a.s. -/)
  (proof := /-- Combine \cref{lem:tw-brownian-coordinate,lem:tw-blocks,lem:tw-cover}. -/)
  (latexEnv := "lemma")]
theorem ae_growth_wienerReal :
    ∀ᵐ b ∂wienerReal, b 0 = 0 ∧ ∃ A : ℝ, Airy.Growth A (fun x ↦ b x.toNNReal) := by
  have hB := isPreBrownianReal_wienerReal
  filter_upwards [hB.eval_zero_ae_eq_zero, ae_eventually_block] with b hzero hb
  exact ⟨hzero, growth_of_eventually_block hb⟩

end ProbabilityTheory

end

end

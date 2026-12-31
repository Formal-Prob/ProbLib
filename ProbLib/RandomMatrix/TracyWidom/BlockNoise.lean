/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Concentration.PartialSums

import Architect
import Mathlib.Analysis.PSeries

/-!
# Partial sums on the edge mesh

We bound short increments of independent sums on a grid when the fourth norms are uniformly
bounded and the means decay like the inverse square root of the remaining site count.
Summing the means from the right bounds the bias even near the last site. Applying the block
maximal inequality on overlapping intervals gives a summable bound for large oscillations.

## Tags

partial sums, maximal inequality, soft edge
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace RandomMatrix.HermiteCoupling

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N n a k p : ℕ} {X : ℕ → Ω → ℝ}

/-! ### Bias near the last site -/

/-- The reciprocal root is bounded by twice the next root increment. -/
@[blueprint "lem:tw-root-step"
  (title := /-- Root increment -/)
  (statement := /-- For natural $n$, $1/\sqrt{n+1}\le2(\sqrt{n+1}-\sqrt n)$. -/)
  (proof := /-- Clear the denominator and use $2ab\le a^2+b^2$. -/)
  (latexEnv := "lemma")]
private lemma root_step (n : ℕ) :
    1 / √((n : ℝ) + 1) ≤ 2 * (√((n : ℝ) + 1) - √(n : ℝ)) := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (√((n : ℝ) + 1) - √(n : ℝ)), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
    Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)]

/-- The sum of the bias bounds is largest for a block ending at the last site. -/
@[blueprint "lem:tw-block-bias"
  (title := /-- Summed bias -/)
  (statement := /-- If $\lvert m_i\rvert\le C/\sqrt{N-i}$ for $i<N$ and $C\ge0$, then $\lvert\sum_{i<n}m_{a+i}\rvert\le 2C\sqrt n$ for $a+n\le N$. -/)
  (proof := /-- Remove the leftmost term and use \cref{lem:tw-root-step}. -/)
  (latexEnv := "lemma")]
private lemma block_bias {C : ℝ} (hC : 0 ≤ C) {m : ℕ → ℝ}
    (hb : ∀ i < N, |m i| ≤ C / √((N - i : ℕ) : ℝ)) (han : a + n ≤ N) :
    |∑ i ∈ range n, m (a + i)| ≤ 2 * C * √(n : ℝ) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ', Nat.add_zero, Nat.cast_succ]
    refine (abs_add_le _ _).trans ?_
    have hfirst : |m a| ≤ C * (2 * (√((n : ℝ) + 1) - √(n : ℝ))) := by
      refine (hb a (by omega)).trans ?_
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (root_step n)) hC
      have : (n : ℝ) + 1 ≤ ↑(N - a) := by exact_mod_cast (show n + 1 ≤ N - a by omega)
      gcongr
    have hrest := ih (a := a + 1) (by omega)
    rw [show (∑ i ∈ range n, m (a + (i + 1))) = ∑ i ∈ range n, m (a + 1 + i) from
      sum_congr rfl fun i _ ↦ congrArg m (by omega)]
    linarith

/-! ### Windows of three units -/

/-- Number of sites reached, clipped to the row. At zero mesh it is zero. -/
@[blueprint "def:tw-sites"
  (title := /-- Sites reached -/)
  (statement := /-- Write $K(x)=\min(N,\lfloor x/h\rfloor_+)$. -/)]
def sites (N : ℕ) (h x : ℝ) : ℕ := min N ⌊x / h⌋₊

/-- Starting one site early costs at most two extra mesh widths including rounding. -/
@[blueprint "lem:tw-window-length"
  (title := /-- Window length -/)
  (statement := /-- For $0<h\le1$, $j\ge0$, \cref{def:tw-sites} gives $a=K(j)-1$ truncated at zero and $b=K(j+3)$ with $a\le b\le N$ and $(b-a)h\le5$. -/)
  (proof := /-- Before saturation use the two floor bounds. After saturation at most one site remains. -/)
  (latexEnv := "lemma")]
private lemma window_length {h j : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hj : 0 ≤ j) :
    let a := sites N h j - 1
    let b := sites N h (j + 3)
    a ≤ b ∧ b ≤ N ∧ ((b - a : ℕ) : ℝ) * h ≤ 5 := by
  dsimp [sites]
  have hmono : ⌊j / h⌋₊ ≤ ⌊(j + 3) / h⌋₊ := Nat.floor_mono (by gcongr; linarith)
  refine ⟨by omega, by omega, ?_⟩
  by_cases hN : N ≤ ⌊j / h⌋₊
  · have hle : (min N ⌊(j + 3) / h⌋₊ - (min N ⌊j / h⌋₊ - 1) : ℕ) ≤ 1 := by omega
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le_one.mpr hle) hh.le).trans (by linarith)
  rw [min_eq_right (le_of_not_ge hN), Nat.cast_sub (by omega), sub_mul]
  have htop := (le_div_iff₀ hh).mp ((Nat.cast_le.mpr (min_le_right N _)).trans
    (Nat.floor_le (show 0 ≤ (j + 3) / h by positivity)))
  have hlow := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (j / h))
  have hround : (⌊j / h⌋₊ : ℝ) ≤ ↑(⌊j / h⌋₊ - 1 : ℕ) + 1 := by
    exact_mod_cast (show ⌊j / h⌋₊ ≤ ⌊j / h⌋₊ - 1 + 1 by omega)
  linarith [mul_le_mul_of_nonneg_right hround hh.le]

/-- A single bound covers windows of prefixes and their one-site shifts.
For an empty row it requires only a nonnegative bound. -/
@[blueprint "def:tw-window"
  (title := /-- Window control -/)
  (statement := /-- For every integer $j\ge0$ and $K(j)-1\le k\le K(j+3)$ with truncated subtraction, require $\sqrt h\lvert S_X(k)-S_X(K(j)-1)\rvert\le A(j+1)^{1/3}$ using \cref{def:tw-sites,def:tw-prefix}. The empty row imposes only nonnegativity. -/)]
def Windows (N : ℕ) (h A : ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) : Prop :=
  ∀ j : ℕ, ∀ k ∈ Set.Icc (sites N h j - 1) (sites N h (j + 3)),
    √h * |prefixSum X k ω - prefixSum X (sites N h j - 1) ω| ≤
      A * ((j : ℝ) + 1) ^ (1 / 3 : ℝ)

/-- The fourth moment bound gives a summable tail over the windows. -/
@[blueprint "lem:tw-window-tail"
  (title := /-- One window tail -/)
  (statement := /-- Under independence, measurability, $L^4$ norms at most $C\ge0$ and absolute means at most $C/\sqrt{N-i}$, for $0<h\le1$, $D>0$, the bound $\sqrt h\lvert S_X(k)-S_X(a)\rvert\le(D+2C\sqrt5)(j+1)^{1/3}$ over $a=K(j)-1\le k\le K(j+3)$ in \cref{def:tw-prefix,def:tw-sites} for fixed integer $j\ge0$ fails with probability at most $(32\sqrt5 C/D)^4(j+1)^{-4/3}$. -/)
  (proof := /-- Combine \cref{lem:tw-window-length,lem:tw-block-bias,lem:tw-block-max}. -/)
  (latexEnv := "lemma")]
private lemma window_tail {h C D : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hC : 0 ≤ C) (hD : 0 < D)
    (hi : iIndepFun (fun i : Fin N ↦ X i.val) P) (hm : ∀ i < N, Measurable (X i))
    (hX : ∀ i < N, MemLp (X i) 4 P ∧ lpNorm (X i) 4 P ≤ C)
    (hb : ∀ i < N, |∫ ω, X i ω ∂P| ≤ C / √((N - i : ℕ) : ℝ)) (j : ℕ) :
    P.real {ω | ¬ ∀ k ∈ Set.Icc (sites N h j - 1) (sites N h (j + 3)),
      √h * |prefixSum X k ω - prefixSum X (sites N h j - 1) ω| ≤
        (D + 2 * C * √5) * ((j : ℝ) + 1) ^ (1 / 3 : ℝ)} ≤
      (32 * √5 * C / D) ^ 4 * (1 / ((j : ℝ) + 1) ^ (4 / 3 : ℝ)) := by
  let a := sites N h j - 1
  let b := sites N h (j + 3)
  let w := ((j : ℝ) + 1) ^ (1 / 3 : ℝ)
  obtain ⟨hab, hbN, hn⟩ := window_length (N := N) hh hh' (Nat.cast_nonneg j)
  have he : a + (b - a) = b := Nat.add_sub_of_le hab
  have hw : 1 ≤ w := Real.one_le_rpow (by simp) (by norm_num)
  have bias (l : ℕ) (hl : l ≤ b - a) :
      √h * |∑ i ∈ range l, ∫ ω, X (a + i) ω ∂P| ≤ 2 * C * √5 := by
    refine (mul_le_mul_of_nonneg_left (block_bias hC hb
      ((Nat.add_le_add_left hl a).trans (he.le.trans hbN))) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_left_comm, mul_comm (√h), ← Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hh.le).trans hn)) (by positivity)
  have hmax := iIndepFun.measureReal_max_block_le (p := 2) (by decide) hi hm
    (he.le.trans hbN) hh hn hC
    (mul_pos hD (zero_lt_one.trans_le hw)) (fun i hi ↦ by
      simpa using hX (a + i) (lt_of_lt_of_le (Nat.add_lt_add_left hi a) (he.le.trans hbN))) bias
  rw [he] at hmax
  refine le_trans (measureReal_mono ?_) (hmax.trans_eq ?_)
  · intro ω hω
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨k, hk, hbad⟩ := hω
    refine ⟨k, hk, le_trans ?_ hbad.le⟩
    change D * w + _ ≤ _ * w
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hw)
  · have hw4 : w ^ 4 = ((j : ℝ) + 1) ^ (4 / 3 : ℝ) := by
      rw [show (4 / 3 : ℝ) = 1 / 3 * ↑(4 : ℕ) by norm_num,
        Real.rpow_mul_natCast (by positivity)]
    rw [← hw4, ← div_div, div_pow _ w, mul_one_div]
    norm_num

/-- One constant controls all windows, uniformly in the number and width of the sites. -/
-- leanbrowse: supporting = summation of window bounds
@[blueprint "lem:tw-windows-tight"
  (title := /-- All windows -/)
  (statement := /-- Given $C\ge0$ and $\varepsilon>0$, some $A>0$ makes failure of \cref{def:tw-window} less likely than $\varepsilon$ for every $N$, $0<h\le1$ and independent measurable sequence with $L^4$ norms at most $C$ and absolute means at most $C/\sqrt{N-i}$ for $i<N$. -/)
  (proof := /-- Sum \cref{lem:tw-window-tail} over the windows of \cref{def:tw-sites,def:tw-prefix} using convergence of the $4/3$ series. -/)
  (latexEnv := "lemma")]
lemma windows_tight {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ {N : ℕ} {h : ℝ} {X : ℕ → Ω → ℝ}, 0 < h → h ≤ 1 →
      iIndepFun (fun i : Fin N ↦ X i.val) P → (∀ i < N, Measurable (X i)) →
      (∀ i < N, MemLp (X i) 4 P ∧ lpNorm (X i) 4 P ≤ C) →
      (∀ i < N, |∫ ω, X i ω ∂P| ≤ C / √((N - i : ℕ) : ℝ)) →
      P.real {ω | ¬ Windows N h A X ω} < ε := by
  let f (j : ℕ) := 1 / ((j : ℝ) + 1) ^ (4 / 3 : ℝ)
  have hf : Summable f := by
    simpa [f] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (show (1 : ℝ) < 4 / 3 by norm_num))
  have ht : Tendsto (fun D : ℝ ↦ (32 * √5 * C / D) ^ 4 * ∑' j, f j) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := 32 * √5 * C)).div_atTop
      (tendsto_id (α := ℝ))).pow 4 |>.mul_const (∑' j, f j)
  obtain ⟨D, hD, hsmall⟩ := ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds hε))).exists
  refine ⟨D + 2 * C * √5, by positivity, ?_⟩
  intro N h X hh hh' hi hm hX hb
  let K := (32 * √5 * C / D) ^ 4
  have hn (j : ℕ) : 0 ≤ K * f j := by unfold K f; positivity
  refine lt_of_le_of_lt ?_ hsmall
  change _ ≤ K * ∑' j, f j
  rw [← tsum_mul_left, ← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hn),
    ofReal_measureReal, ENNReal.ofReal_tsum_of_nonneg hn (hf.mul_left K)]
  simp only [Windows, not_forall, Set.ofPred_exists]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun j ↦ ?_)
  have htj := ENNReal.ofReal_le_ofReal (window_tail hh hh' hC hD hi hm hX hb j)
  rw [ofReal_measureReal] at htj
  simpa only [not_forall, Set.ofPred_exists] using htj

omit [MeasurableSpace Ω] in
/-- One three-unit window captures both arguments, also after a one-site shift. -/
-- leanbrowse: supporting = differences of prefixes
@[blueprint "lem:tw-window-diff"
  (title := /-- Two nearby prefixes -/)
  (statement := /-- Under \cref{def:tw-window} for $A,h\ge0$, $x,y\ge0$, $\lvert x-y\rvert<2$, the prefixes at $K(x)-s,K(y)-s$ for $s\le1$ differ after scaling by $\sqrt h$ by at most $2A(1+x)^{1/3}$, with \cref{def:tw-prefix,def:tw-sites}. -/)
  (proof := /-- Take the window starting at the floor of the smaller argument. -/)
  (latexEnv := "lemma")]
lemma Windows.diff {ω : Ω} {A h x y : ℝ} (hw : Windows N h A X ω) (hA : 0 ≤ A)
    (hh : 0 ≤ h) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : |x - y| < 2) (s : ℕ) (hs : s ≤ 1) :
    √h * |prefixSum X (sites N h x - s) ω - prefixSum X (sites N h y - s) ω| ≤
      2 * A * (1 + x) ^ (1 / 3 : ℝ) := by
  let j := ⌊min x y⌋₊
  have hj : (j : ℝ) ≤ min x y := Nat.floor_le (le_min hx hy)
  have hj' : min x y < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hxy
  have hsite : Monotone (sites N h) :=
    fun _ _ e ↦ min_le_min le_rfl (Nat.floor_mono (div_le_div_of_nonneg_right e hh))
  have hwin (z : ℝ) (hz : (j : ℝ) ≤ z) (hz' : z ≤ (j : ℝ) + 3) :=
    hw j (sites N h z - s) ⟨tsub_le_tsub (hsite hz) hs,
      (Nat.sub_le _ _).trans (hsite hz')⟩
  have h1 := hwin x (hj.trans (min_le_left _ _))
    (by rcases min_lt_iff.mp hj' with e | e <;> linarith)
  have h2 := hwin y (hj.trans (min_le_right _ _))
    (by rcases min_lt_iff.mp hj' with e | e <;> linarith)
  have htri := abs_sub_le (prefixSum X (sites N h x - s) ω)
    (prefixSum X (sites N h j - 1) ω) (prefixSum X (sites N h y - s) ω)
  rw [abs_sub_comm (prefixSum X (sites N h j - 1) ω) (prefixSum X (sites N h y - s) ω)] at htri
  refine (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg h)).trans ?_
  rw [mul_add]
  refine (add_le_add h1 h2).trans ?_
  rw [← two_mul, ← mul_assoc]
  gcongr 2 * A * ?_ ^ (1 / 3 : ℝ)
  linarith [hj.trans (min_le_left _ _)]

end RandomMatrix.HermiteCoupling

end

end

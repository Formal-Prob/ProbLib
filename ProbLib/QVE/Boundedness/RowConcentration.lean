/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import Architect
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Outliers among the rows of a profile

Let `S` be a profile over `(X, π)` and `a` a shift. The function

`Γ²(t) = inf_x ∫ (1 / t + |a x - a y| + ‖S x - S y‖₂) ^ (-2) π(dy)`

is large if every pair `(a x, S x)` has many others nearby. It is the square of the auxiliary
function `Γ` of Ajanki, Erdős and Krüger, and it converts bounds for the solution of the quadratic
vector equation in `L²` into bounds at every point, see `ProbLib.QVE.Boundedness.Criterion`. That
file needs one value of `t` at which `Γ²` exceeds a given number.

This file proves lower bounds for `Γ²`. They are explicit, so they are uniform over all profiles
that satisfy the hypotheses with the same constants:

* If the rows and the shift are constant on blocks of mass at least `c`, then `Γ²(t) ≥ c t²`.
* If for every `x` and small `r` the pairs at distance at most `r` from `(a x, S x)` have mass at
  least `c r²`, then `Γ²(t)` grows at least like `log t`. On an interval this holds if the rows are
  piecewise Hölder continuous with exponent `1/2`.

## Main definitions

* `QVE.rowConcentration`: the function `Γ²`.

## Main statements

* `QVE.mul_sq_inv_le_rowConcentration`: a lower bound from one scale.
* `QVE.mul_div_le_rowConcentration`: a logarithmic lower bound from all scales.
* `QVE.exists_tendsto_le_rowConcentration_of_holder`: rows that are Hölder continuous on pieces.
* `QVE.tendsto_rowConcentration_iff`: the condition `Γ²(t) → ∞` in the form (2.22) of the reference.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Section 2.3 and Chapter 6

## Tags

quadratic vector equation, variance profile, Hölder continuity
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace QVE

variable {X : Type*} [MeasurableSpace X] {π : Measure X} {a : X → ℝ} {S : X → X → ℝ}

/-- The square of the auxiliary function `Γ` of Ajanki, Erdős and Krüger,
`Γ²(t) = inf_x ∫ (1 / t + |a x - a y| + ‖S x - S y‖₂) ^ (-2) π(dy)`. It increases with `t`. For
`t = 0` it is `0`, unless `X` is empty; for empty `X` it is infinite. -/
@[blueprint "def:qve-row-concentration"
  (title := /-- Concentration of the rows -/)
  (statement := /-- For a measure $\pi$ on $X$, $a\colon X\to\mathbb R$, $S\colon X\times X\to\mathbb R$ and $t\ge0$ let $\Gamma^2(t)=\inf_{x\in X}\int\left(\frac1t+|a_x-a_y|+\|S_x-S_y\|_{L^2(\pi)}\right)^{-2}\pi(dy)\in[0,\infty]$, where $S_x=S(x,\cdot)$. -/)]
noncomputable def rowConcentration (π : Measure X) (a : X → ℝ) (S : X → X → ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ⨅ x, ∫⁻ y, ((t : ℝ≥0∞)⁻¹ + ‖a x - a y‖ₑ + eLpNorm (S x - S y) 2 π)⁻¹ ^ 2 ∂π

/-- The function `Γ²` is increasing. -/
-- leanbrowse: supporting = monotonicity
@[blueprint "lem:qve-row-concentration-mono"
  (title := /-- Monotonicity of the row concentration -/)
  (statement := /-- The function $\Gamma^2$ of \cref{def:qve-row-concentration} is increasing in $t$. -/)
  (proof := /-- The integrand is increasing in $t$ for every $x$ and $y$. -/)
  (latexEnv := "lemma")]
theorem monotone_rowConcentration : Monotone (rowConcentration π a S) := fun s t hst ↦ by
  refine iInf_mono fun x ↦ lintegral_mono fun y ↦ ?_
  gcongr

/-! ### Lower bounds -/

/-- **One scale.** If every `x` has a measurable set of mass at least `c` on which the pairs
`(a y, S y)` are at distance at most `r` from `(a x, S x)`, then `Γ²(t) ≥ c (1 / t + r) ^ (-2)`. For
rows and shifts that are constant on blocks take `r = 0`. -/
@[blueprint "prop:qve-row-concentration-one-scale"
  (title := /-- Lower bound from one scale -/)
  (statement := /-- Suppose that for every $x\in X$ there is a measurable $A$ with $\pi(A)\ge c$ and $|a_x-a_y|+\|S_x-S_y\|_{L^2(\pi)}\le r$ for all $y\in A$. Then $\Gamma^2(t)\ge c\left(\frac1t+r\right)^{-2}$ for the function of \cref{def:qve-row-concentration}. -/)
  (proof := /-- Restrict the integral to $A$. -/)
  (latexEnv := "proposition")]
theorem mul_sq_inv_le_rowConcentration {c r : ℝ≥0∞}
    (h : ∀ x, ∃ A, MeasurableSet A ∧ c ≤ π A ∧
      ∀ y ∈ A, ‖a x - a y‖ₑ + eLpNorm (S x - S y) 2 π ≤ r) (t : ℝ≥0) :
    c * ((t : ℝ≥0∞)⁻¹ + r)⁻¹ ^ 2 ≤ rowConcentration π a S t := by
  refine le_iInf fun x ↦ ?_
  obtain ⟨A, hA, hc, hr⟩ := h x
  calc c * ((t : ℝ≥0∞)⁻¹ + r)⁻¹ ^ 2 ≤ ∫⁻ _ in A, ((t : ℝ≥0∞)⁻¹ + r)⁻¹ ^ 2 ∂π := by
        rw [setLIntegral_const, mul_comm]
        gcongr
    _ ≤ ∫⁻ y in A, ((t : ℝ≥0∞)⁻¹ + ‖a x - a y‖ₑ + eLpNorm (S x - S y) 2 π)⁻¹ ^ 2 ∂π := by
        refine setLIntegral_mono' hA fun y hy ↦ ?_
        rw [add_assoc]
        gcongr
        exact hr y hy
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- Among the powers of `4`, those at most `Y` have sum at most `2 Y`. -/
-- leanbrowse: supporting = geometric sum
@[blueprint "lem:sum-pow-four"
  (title := /-- Powers of four below a threshold -/)
  (statement := /-- For $Y\in[0,\infty]$ and $n\in\mathbb N$, $\sum_{k<n,\,4^k\le Y}4^k\le2Y$. -/)
  (proof := /-- If $k$ is the largest index in the sum, the sum is at most $\sum_{j\le k}4^j\le2\cdot4^k$. -/)
  (latexEnv := "lemma")]
private theorem sum_pow_four_le (Y : ℝ≥0∞) (n : ℕ) :
    ∑ k ∈ Finset.range n, (if (4 : ℝ≥0∞) ^ k ≤ Y then (4 : ℝ≥0∞) ^ k else 0) ≤ 2 * Y := by
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (4 : ℝ≥0∞) ^ k ≤ 2 * 4 ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      calc _ ≤ 2 * 4 ^ n + (4 : ℝ≥0∞) ^ (n + 1) := by gcongr
        _ ≤ 4 * 4 ^ n + (4 : ℝ≥0∞) ^ (n + 1) := by gcongr; norm_num
        _ = _ := by ring
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : (4 : ℝ≥0∞) ^ n ≤ Y
    · refine (Finset.sum_le_sum fun k _ ↦ ?_).trans ((hgeom n).trans (by gcongr))
      split_ifs <;> simp
    · rwa [Finset.sum_range_succ, ite_eq_right hn, add_zero]

/-- The comparison of scales in the logarithmic lower bound. -/
-- leanbrowse: supporting = geometric sum
@[blueprint "lem:four-pow-le-sq"
  (title := /-- Comparison of scales -/)
  (statement := /-- Let $r_0>0$, $u\in[0,\infty]$ and $u\le2r_02^{-k}$. Then $4^k\le(2r_0u^{-1})^2$. -/)
  (proof := /-- Multiply by $2^ku^{-1}$ and square. -/)
  (latexEnv := "lemma")]
private theorem four_pow_le_sq {r₀ : ℝ≥0} (hr₀ : r₀ ≠ 0) {u : ℝ≥0∞} {k : ℕ}
    (hu : u ≤ 2 * r₀ * (2 ^ k)⁻¹) : (4 : ℝ≥0∞) ^ k ≤ (2 * r₀ * u⁻¹) ^ 2 := by
  have h2 : (2 : ℝ≥0∞) * r₀ ≠ 0 := by simp [hr₀]
  have h2' : (2 : ℝ≥0∞) * r₀ ≠ ∞ := by finiteness
  rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, pow_right_comm]
  gcongr
  rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inr h2) (.inr h2')]
  calc (2 : ℝ≥0∞) ^ k * u ≤ 2 ^ k * (2 * r₀ * (2 ^ k)⁻¹) := by gcongr
    _ = 2 * r₀ * (2 ^ k * (2 ^ k)⁻¹) := by ring
    _ = 2 * r₀ := by rw [ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

/-- **All scales.** Suppose that for every `x` and every `r ∈ (0, r₀]` there is a measurable set of
mass at least `c r²` on which the pairs `(a y, S y)` are at distance at most `r` from `(a x, S x)`.
Then `Γ²(t) ≥ c n / 8` as soon as `2 ^ n ≤ r₀ t`. In particular `Γ²(t)` is at least of order `log
t`. -/
@[blueprint "prop:qve-row-concentration-log"
  (title := /-- Logarithmic lower bound -/)
  (statement := /-- Let $c\ge0$, $r_0>0$, and suppose that for every $x\in X$ and $r\in(0,r_0]$ there is a measurable $A$ with $\pi(A)\ge cr^2$ and $|a_x-a_y|+\|S_x-S_y\|_{L^2(\pi)}\le r$ for all $y\in A$. If $2^n\le r_0t$, then $\Gamma^2(t)\ge cn/8$ for the function of \cref{def:qve-row-concentration}. -/)
  (proof := /-- Fix $x$, let $r_k=2^{-k}r_0$ for $k<n$ and choose $A_k$ for $r_k$. Let $u(y)=\frac1t+|a_x-a_y|+\|S_x-S_y\|$. On $A_k$, $u\le2r_k$, that is, $4^k\le4r_0^2u^{-2}$ by \cref{lem:four-pow-le-sq}. By \cref{lem:sum-pow-four}, $\sum_k4^k\mathbf 1_{A_k}\le8r_0^2u^{-2}$. Integrate and use $4^k\pi(A_k)\ge cr_0^2$. -/)
  (latexEnv := "proposition")]
theorem mul_div_le_rowConcentration {c r₀ : ℝ≥0} (hr₀ : 0 < r₀)
    (h : ∀ x, ∀ r : ℝ≥0, 0 < r → r ≤ r₀ → ∃ A, MeasurableSet A ∧ (c * r ^ 2 : ℝ≥0) ≤ π A ∧
      ∀ y ∈ A, ‖a x - a y‖ₑ + eLpNorm (S x - S y) 2 π ≤ r)
    {n : ℕ} {t : ℝ≥0} (hn : 2 ^ n ≤ r₀ * t) :
    c * n / 8 ≤ rowConcentration π a S t := by
  refine le_iInf fun x ↦ ?_
  have ht : 0 < t := pos_of_mul_pos_right ((by positivity : (0 : ℝ≥0) < 2 ^ n).trans_le hn)
    r₀.val_nonneg
  set u : X → ℝ≥0∞ := fun y ↦ (t : ℝ≥0∞)⁻¹ + ‖a x - a y‖ₑ + eLpNorm (S x - S y) 2 π with hu
  choose A hAm hAc hAr using fun k : ℕ ↦ h x (r₀ / 2 ^ k) (by positivity)
    (div_le_self r₀.val_nonneg (one_le_pow₀ one_le_two))
  have hpt : ∀ y, ∑ k ∈ Finset.range n, (A k).indicator (fun _ ↦ (4 : ℝ≥0∞) ^ k) y ≤
      8 * r₀ ^ 2 * (u y)⁻¹ ^ 2 := fun y ↦ by
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
      ((sum_pow_four_le ((2 * r₀ * (u y)⁻¹) ^ 2) n).trans_eq (by ring))
    by_cases hy : y ∈ A k
    · rw [indicator_of_mem hy, ite_eq_left]
      have htk : (t : ℝ≥0∞)⁻¹ ≤ (r₀ / 2 ^ k : ℝ≥0) := by
        rw [← ENNReal.coe_inv ht.ne', ENNReal.coe_le_coe, inv_le_iff_one_le_mul₀ ht,
          div_mul_eq_mul_div, one_le_div (by positivity)]
        exact (pow_le_pow_right₀ one_le_two (Finset.mem_range.1 hk).le).trans hn
      have huk : u y ≤ 2 * r₀ * (2 ^ k)⁻¹ := by
        simp only [hu, add_assoc]
        refine (add_le_add htk (hAr k y hy)).trans_eq ?_
        rw [ENNReal.coe_div (by positivity), div_eq_mul_inv]
        push_cast
        ring
      exact four_pow_le_sq hr₀.ne' huk
    · simp [indicator_of_notMem hy]
  have hsum : (n : ℝ≥0∞) * (c * r₀ ^ 2) ≤ 8 * r₀ ^ 2 * ∫⁻ y, (u y)⁻¹ ^ 2 ∂π := by
    calc (n : ℝ≥0∞) * (c * r₀ ^ 2) = ∑ k ∈ Finset.range n, (c * r₀ ^ 2 : ℝ≥0∞) := by simp
      _ ≤ ∑ k ∈ Finset.range n, 4 ^ k * π (A k) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          calc (c * r₀ ^ 2 : ℝ≥0∞) = 4 ^ k * (c * (r₀ / 2 ^ k) ^ 2 : ℝ≥0) := by
                rw [show (4 : ℝ≥0∞) ^ k = ((4 : ℝ≥0) ^ k : ℝ≥0) by push_cast; rfl,
                  ← ENNReal.coe_mul, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ENNReal.coe_inj,
                  show (4 : ℝ≥0) = 2 ^ 2 by norm_num, pow_right_comm]
                field_simp
            _ ≤ _ := by gcongr; exact hAc k
      _ = ∫⁻ y, ∑ k ∈ Finset.range n, (A k).indicator (fun _ ↦ (4 : ℝ≥0∞) ^ k) y ∂π := by
          rw [lintegral_finsetSum _ fun k _ ↦ measurable_const.indicator (hAm k)]
          simp [lintegral_indicator_const (hAm _)]
      _ ≤ ∫⁻ y, 8 * r₀ ^ 2 * (u y)⁻¹ ^ 2 ∂π := lintegral_mono hpt
      _ = _ := lintegral_const_mul' _ _ (by finiteness)
  have hr2 : (r₀ : ℝ≥0∞) ^ 2 ≠ 0 := by simp [hr₀.ne']
  refine ENNReal.div_le_of_le_mul ?_
  refine (ENNReal.mul_le_mul_iff_right hr2 (by finiteness)).1 (le_trans (le_of_eq ?_)
    (hsum.trans_eq ?_)) <;> ring

/-- Under the hypotheses of the logarithmic lower bound with `c > 0`, `Γ²` is bounded below by a
function that tends to infinity and depends only on `c` and `r₀`, not on the space or the rows. -/
@[blueprint "cor:qve-row-concentration-uniform"
  (title := /-- Quadratic growth of the mass, uniform version -/)
  (statement := /-- For all $c,r_0>0$ there is $G\colon[0,\infty)\to[0,\infty]$ with $G(t)\to\infty$ as $t\to\infty$ such that $\Gamma^2\ge G$ for the function of \cref{def:qve-row-concentration}, for all $\pi$, $a$ and $S$ that satisfy the hypotheses of \cref{prop:qve-row-concentration-log} with $c$ and $r_0$. -/)
  (proof := /-- Let $G(t)=\sup\{cn/8:2^n\le r_0t\}$. The lower bound is \cref{prop:qve-row-concentration-log}. For the limit choose $n$ large and then $t\ge2^n/r_0$. -/)
  (latexEnv := "corollary")]
theorem exists_tendsto_le_rowConcentration {c r₀ : ℝ≥0} (hc : 0 < c) (hr₀ : 0 < r₀) :
    ∃ G : ℝ≥0 → ℝ≥0∞, Tendsto G atTop (𝓝 ∞) ∧ ∀ {X : Type*} [MeasurableSpace X] (π : Measure X)
      (a : X → ℝ) (S : X → X → ℝ), (∀ x, ∀ r : ℝ≥0, 0 < r → r ≤ r₀ → ∃ A, MeasurableSet A ∧
        (c * r ^ 2 : ℝ≥0) ≤ π A ∧ ∀ y ∈ A, ‖a x - a y‖ₑ + eLpNorm (S x - S y) 2 π ≤ r) →
      ∀ t, G t ≤ rowConcentration π a S t := by
  refine ⟨fun t ↦ ⨆ n : ℕ, ⨆ _ : 2 ^ n ≤ r₀ * t, (c * n / 8 : ℝ≥0∞), ?_, fun π a S h t ↦
    iSup₂_le fun n hn ↦ mul_div_le_rowConcentration hr₀ h hn⟩
  refine ENNReal.tendsto_nhds_top_iff_nnreal.2 fun M ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (8 * M / c)
  filter_upwards [eventually_ge_atTop (2 ^ n / r₀)] with t ht
  refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun (n : ℕ) (_ : 2 ^ n ≤ r₀ * t) ↦
    (c * n / 8 : ℝ≥0∞)) n ((div_le_iff₀' hr₀).1 ht))
  rw [ENNReal.lt_div_iff_mul_lt (.inl (by simp)) (.inl (by simp))]
  rw [div_lt_iff₀ hc] at hn
  rw [mul_comm, mul_comm (n : ℝ≥0)] at hn
  exact_mod_cast hn

/-- **Hölder continuous rows, uniform version.** Let `X` be a metric space such that every `x` has a
measurable set `I` with `π (I ∩ closedBall x r) ≥ c r` for `r ≤ r₀`, on which `|a x - a y| + ‖S x -
S y‖₂ ≤ C dist(x, y) ^ (1/2)`. Then `Γ²` is bounded below by a function that tends to infinity and
depends only on `c`, `r₀` and `C`. For the uniform measure on `[0, 1]` the sets `I` can be the
intervals of a finite partition. -/
@[blueprint "cor:qve-row-concentration-holder-uniform"
  (title := /-- Hölder continuous rows, uniform version -/)
  (statement := /-- For all $c,r_0,C>0$ there is $G\colon[0,\infty)\to[0,\infty]$ with $G(t)\to\infty$ as $t\to\infty$ such that the following holds. Let $X$ be a metric space whose open sets are measurable. Suppose that for every $x\in X$ there is a measurable $I$ with $\pi(I\cap B(x,r))\ge cr$ for $0<r\le r_0$, where $B(x,r)$ is the closed ball, and $|a_x-a_y|+\|S_x-S_y\|_{L^2(\pi)}\le C\,d(x,y)^{1/2}$ for all $y\in I$. Then $\Gamma^2\ge G$ for the function of \cref{def:qve-row-concentration}. -/)
  (proof := /-- Apply \cref{cor:qve-row-concentration-uniform} with the sets $I\cap B(x,r^2/C^2)$, which have mass at least $cr^2/C^2$. -/)
  (latexEnv := "corollary")]
theorem exists_tendsto_le_rowConcentration_of_holder {c r₀ C : ℝ≥0} (hc : 0 < c) (hr₀ : 0 < r₀)
    (hC : 0 < C) : ∃ G : ℝ≥0 → ℝ≥0∞, Tendsto G atTop (𝓝 ∞) ∧ ∀ {X : Type*} [PseudoMetricSpace X]
      [MeasurableSpace X] [OpensMeasurableSpace X] (π : Measure X) (a : X → ℝ) (S : X → X → ℝ),
      (∀ x, ∃ I, MeasurableSet I ∧
        (∀ r : ℝ≥0, 0 < r → r ≤ r₀ → (c * r : ℝ≥0) ≤ π (I ∩ Metric.closedBall x r)) ∧
        ∀ y ∈ I, ‖a x - a y‖ₑ + eLpNorm (S x - S y) 2 π ≤ C * edist x y ^ (1 / 2 : ℝ)) →
      ∀ t, G t ≤ rowConcentration π a S t := by
  obtain ⟨G, hG, hle⟩ := exists_tendsto_le_rowConcentration (c := c / C ^ 2)
    (r₀ := C * NNReal.sqrt r₀) (by positivity) (by positivity)
  refine ⟨G, hG, fun π a S h ↦ hle π a S fun x r hr hr' ↦ ?_⟩
  obtain ⟨I, hI, hmass, hhol⟩ := h x
  have hle : (r / C) ^ 2 ≤ r₀ := by
    rw [← NNReal.le_sqrt_iff_sq_le]
    exact (div_le_iff₀' hC).2 hr'
  refine ⟨I ∩ Metric.closedBall x ((r / C) ^ 2 : ℝ≥0),
    hI.inter Metric.isClosed_closedBall.measurableSet,
    le_of_eq_of_le ?_ (hmass _ (by positivity) hle), fun y hy ↦ (hhol y hy.1).trans ?_⟩
  · congr 1; field_simp
  · have hd : edist x y ≤ ((r / C) ^ 2 : ℝ≥0) := by
      rw [edist_comm, eDist_nnDist, ENNReal.coe_le_coe]
      exact hy.2
    calc (C : ℝ≥0∞) * edist x y ^ (1 / 2 : ℝ) ≤ C * (((r / C) ^ 2 : ℝ≥0) : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
          gcongr
      _ = r := by
          rw [← ENNReal.coe_rpow_of_nonneg _ (by norm_num), ← NNReal.sqrt_eq_rpow, NNReal.sqrt_sq,
            ← ENNReal.coe_mul, mul_div_cancel₀ _ hC.ne']

/-! ### The qualitative condition -/

/-- The condition `Γ²(t) → ∞` is condition (2.22) of Ajanki, Erdős and Krüger:
`inf_x ∫ (ε + (a x - a y)² + ‖S x - S y‖₂²)⁻¹ π(dy) → ∞` as `ε ↓ 0`. -/
@[blueprint "lem:qve-row-concentration-iff"
  (title := /-- The condition without outliers -/)
  (statement := /-- The function of \cref{def:qve-row-concentration} satisfies $\Gamma^2(t)\to\infty$ as $t\to\infty$ if and only if $\inf_x\int\frac{\pi(dy)}{\varepsilon+(a_x-a_y)^2+\|S_x-S_y\|_{L^2(\pi)}^2}\to\infty$ as $\varepsilon\downarrow0$. -/)
  (proof := /-- Let $\varepsilon=t^{-2}$. Since $p^2+q^2+r^2\le(p+q+r)^2\le3(p^2+q^2+r^2)$ for $p,q,r\ge0$, the two infima differ at most by a factor $3$. Both are monotone, \cref{lem:qve-row-concentration-mono}. -/)
  (latexEnv := "lemma")]
theorem tendsto_rowConcentration_iff : Tendsto (rowConcentration π a S) atTop (𝓝 ∞) ↔
    Tendsto (fun ε : ℝ≥0 ↦ ⨅ x, ∫⁻ y,
      (ε + ‖a x - a y‖ₑ ^ 2 + eLpNorm (S x - S y) 2 π ^ 2)⁻¹ ∂π) (𝓝[>] 0) (𝓝 ∞) := by
  set G : ℝ≥0 → ℝ≥0∞ := fun ε ↦ ⨅ x, ∫⁻ y,
      (ε + ‖a x - a y‖ₑ ^ 2 + eLpNorm (S x - S y) 2 π ^ 2)⁻¹ ∂π with hG
  have h1 : ∀ p q r : ℝ≥0∞, p ^ 2 + q ^ 2 + r ^ 2 ≤ (p + q + r) ^ 2 := fun p q r ↦ by
    calc _ ≤ p ^ 2 + q ^ 2 + r ^ 2 + 2 * (p * q + p * r + q * r) := le_self_add
      _ = _ := by ring
  have h2 : ∀ p q r : ℝ≥0∞, (p + q + r) ^ 2 ≤ 3 * (p ^ 2 + q ^ 2 + r ^ 2) := fun p q r ↦ by
    by_cases hp : p = ∞; · simp [hp]
    by_cases hq : q = ∞; · simp [hq]
    by_cases hr : r = ∞; · simp [hr]
    lift p to ℝ≥0 using hp
    lift q to ℝ≥0 using hq
    lift r to ℝ≥0 using hr
    norm_cast
    rw [← NNReal.coe_le_coe]
    push_cast
    nlinarith [sq_nonneg (p - q : ℝ), sq_nonneg (p - r : ℝ), sq_nonneg (q - r : ℝ)]
  have hle : ∀ t : ℝ≥0, 0 < t → rowConcentration π a S t ≤ G (t⁻¹ ^ 2) := fun t ht ↦ by
    refine iInf_mono fun x ↦ lintegral_mono fun y ↦ ?_
    rw [← ENNReal.inv_pow, ENNReal.inv_le_inv, ENNReal.coe_pow, ENNReal.coe_inv ht.ne']
    exact h1 _ _ _
  have hge : ∀ t : ℝ≥0, 0 < t → G (t⁻¹ ^ 2) ≤ 3 * rowConcentration π a S t := fun t ht ↦ by
    simp only [rowConcentration, ENNReal.mul_iInf_of_ne three_ne_zero ENNReal.ofNat_ne_top]
    refine iInf_mono fun x ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine lintegral_mono fun y ↦ ?_
    rw [← ENNReal.inv_pow, ENNReal.coe_pow, ENNReal.coe_inv ht.ne', ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (.inr three_ne_zero) (.inr ENNReal.ofNat_ne_top)]
    refine (mul_le_mul_right (h2 _ _ _) _).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right' (by rw [mul_comm]; exact ENNReal.mul_inv_le_one _)
  have hanti : Antitone G := fun ε ε' hε ↦ iInf_mono fun x ↦ lintegral_mono fun y ↦ by gcongr
  simp only [ENNReal.tendsto_nhds_top_iff_nnreal]
  constructor
  · intro h M
    obtain ⟨t, ht, ht0⟩ := ((h M).and (eventually_gt_atTop 0)).exists
    filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < t⁻¹ ^ 2)] with ε hε
    exact ht.trans_le ((hle t ht0).trans (hanti hε.2))
  · intro h M
    obtain ⟨ε, hε, hε0⟩ := ((h (3 * M)).and self_mem_nhdsWithin).exists
    have hε0' : 0 < NNReal.sqrt ε := NNReal.sqrt_pos.2 hε0
    filter_upwards [eventually_ge_atTop (NNReal.sqrt ε)⁻¹] with t ht
    refine lt_of_lt_of_le ?_ (monotone_rowConcentration ht)
    have := hε.trans_le (le_of_eq_of_le ?_ (hge _ (inv_pos.2 hε0')))
    · push_cast at this
      exact lt_of_mul_lt_mul_left' this
    · rw [inv_inv, NNReal.sq_sqrt]

end QVE

end

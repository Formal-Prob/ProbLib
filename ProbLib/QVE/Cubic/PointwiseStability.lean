/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import ProbLib.Analysis.BoundedMeasurable
public import ProbLib.QVE.Profile

import Architect
import Mathlib.Topology.MetricSpace.Contracting
import ProbLib.QVE.Bounds
import ProbLib.QVE.Cubic.DualOperator
import ProbLib.QVE.Regularity.Continuation
import ProbLib.QVE.Stability

/-!
# The scale of the stability estimate, and its proof where the equation is linearly stable

Let `m` solve the quadratic vector equation at `z`, and let `g` solve it up to an error `d`. Near small minima
and edges of the density of states the difference `g - m` is of order
`Υ = min {δ / q², δ / ϖ ^ (2 / 3), δ ^ (1 / 3)}`, where `q` is the average of `Im m` at `Re z`, `ϖ` the distance
of `z` to the support and `δ` a quadratic expression in `d`. This file defines `Υ` and states the estimate at one point. It proves the
estimate for large `z`, and where the average of `Im m` is bounded from below. In both cases the linearised
equation is invertible.

## Main definitions

* `QVE.stabilityScale`: the number `Υ`.
* `QVE.IsStableAt`: the stability estimate at one point.

## Main statements

* `QVE.exists_forall_isStableAt_of_large`: the estimate for large spectral parameters.
* `QVE.exists_forall_isStableAt_of_le`: the estimate where the average of `Im m` is bounded from below.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.12

## Tags

quadratic vector equation, stability, cubic equation
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal

namespace QVE

universe u

/-- The scale `min {δ / q², δ / ϖ ^ (2 / 3), δ ^ (1 / 3)}`, written as `δ` over the largest of `q²`,
`ϖ ^ (2 / 3)` and `δ ^ (2 / 3)`. So a quotient with denominator `0` does not count in the minimum. If `δ = 0`,
the value is `0`. See `QVE.stabilityScale_eq_min`. -/
@[blueprint "def:qve-stability-scale"
  (title := /-- The scale of the stability estimate -/)
  (statement := /-- For $q\in\mathbb R$ and $\varpi,\delta\ge0$ let $\Upsilon(q,\varpi,\delta)=\delta/\max\{q^2,\varpi^{2/3},\delta^{2/3}\}$, with $\Upsilon=0$ for $\delta=0$. This is $\min\{\delta/q^2,\delta/\varpi^{2/3},\delta^{1/3}\}$ if quotients with denominator $0$ are $+\infty$. -/)]
def stabilityScale (q ϖ δ : ℝ) : ℝ := δ / max (max (q ^ 2) (ϖ ^ (2 / 3 : ℝ))) (δ ^ (2 / 3 : ℝ))

/-- The scale as a minimum, for positive arguments. -/
@[blueprint "lem:qve-stability-scale-min"
  (title := /-- The scale as a minimum -/)
  (statement := /-- For $q,\varpi,\delta>0$ the scale of \cref{def:qve-stability-scale} is $\min\{\delta/q^2,\delta/\varpi^{2/3},\delta^{1/3}\}$. -/)
  (proof := /-- Division by the largest number gives the smallest quotient, and $\delta/\delta^{2/3}=\delta^{1/3}$. -/)
  (latexEnv := "lemma")]
theorem stabilityScale_eq_min {q ϖ δ : ℝ} (hq : 0 < q) (hϖ : 0 < ϖ) (hδ : 0 < δ) :
    stabilityScale q ϖ δ =
      min (min (δ / q ^ 2) (δ / ϖ ^ (2 / 3 : ℝ))) (δ ^ (1 / 3 : ℝ)) := by
  have h {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : δ / max x y = min (δ / x) (δ / y) := by
    rcases le_total x y with hc | hc
    · rw [max_eq_right hc, min_eq_right (by gcongr)]
    · rw [max_eq_left hc, min_eq_left (by gcongr)]
  have e : δ / δ ^ (2 / 3 : ℝ) = δ ^ (1 / 3 : ℝ) := by
    nth_rw 1 [← Real.rpow_one δ]
    rw [← Real.rpow_sub hδ]
    norm_num
  rw [stabilityScale, h (by positivity) (by positivity), h (by positivity) (by positivity), e]

/-- The scale is the largest number that satisfies three inequalities, up to a constant. -/
@[blueprint "lem:qve-le-stability-scale"
  (title := /-- Numbers below the scale -/)
  (statement := /-- Let $\Theta,\delta\ge0$, $K\ge1$, $\Theta q^2\le K\delta$, $\Theta\varpi^{2/3}\le K\delta$ and $\Theta^3\le K\delta$. Then $\Theta\le K\Upsilon(q,\varpi,\delta)$, \cref{def:qve-stability-scale}. -/)
  (proof := /-- The third inequality gives $\Theta\delta^{2/3}\le K\delta$. If the denominator is $0$, then $\delta=0$ and $\Theta=0$. -/)
  (latexEnv := "lemma")]
theorem le_mul_stabilityScale {q ϖ δ Θ K : ℝ} (hΘ : 0 ≤ Θ) (hδ : 0 ≤ δ) (hK : 1 ≤ K)
    (h₁ : Θ * q ^ 2 ≤ K * δ) (h₂ : Θ * ϖ ^ (2 / 3 : ℝ) ≤ K * δ) (h₃ : Θ ^ 3 ≤ K * δ) :
    Θ ≤ K * stabilityScale q ϖ δ := by
  rcases hδ.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero] at h₃
    have : Θ = 0 := pow_eq_zero_iff three_ne_zero |>.1 (h₃.antisymm (by positivity))
    rw [this, ← h0, stabilityScale, zero_div, mul_zero]
  set y := δ ^ (1 / 3 : ℝ)
  have hy : 0 < y := by positivity
  have e₁ : y ^ 3 = δ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hδ]; norm_num
  have e₂ : δ ^ (2 / 3 : ℝ) = y ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hδ]; norm_num
  have h₄ : Θ ≤ K * y := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (h₃.trans ?_)
    rw [mul_pow, e₁]
    gcongr
    exact le_self_pow₀ hK three_ne_zero
  have h₅ : Θ * δ ^ (2 / 3 : ℝ) ≤ K * δ := by
    calc Θ * δ ^ (2 / 3 : ℝ) ≤ K * y * y ^ 2 := by rw [e₂]; gcongr
      _ = K * δ := by rw [← e₁]; ring
  have hp : 0 < max (max (q ^ 2) (ϖ ^ (2 / 3 : ℝ))) (δ ^ (2 / 3 : ℝ)) :=
    lt_max_of_lt_right (by positivity)
  rw [stabilityScale, ← mul_div_assoc, le_div_iff₀ hp]
  rcases max_choice (max (q ^ 2) (ϖ ^ (2 / 3 : ℝ))) (δ ^ (2 / 3 : ℝ)) with h | h <;> rw [h]
  · rcases max_choice (q ^ 2) (ϖ ^ (2 / 3 : ℝ)) with h' | h' <;> rw [h'] <;> assumption
  · exact h₅

/-- The stability estimate at one point `z`, before the choice of the scale. Here `q` and `P` are numbers; in the
application they are the average of `Im m` at `Re z` and `ϖ ^ (2 / 3)`. The number `Θ` bounds the part of `g - m` that is
not bounded by the error. The operator `T` and the functions `t₁`, `t₂` do not depend on `g`, `d` and `w`. If
`P + q = 0` or `lam = 0`, only `g = m` is allowed. -/
@[blueprint "def:qve-stable-at"
  (title := /-- The stability estimate at one point -/)
  (statement := /-- Let $\pi$ be a measure, $S$ a real function on $X\times X$, $a\colon X\to\mathbb R$, $z\in\mathbb C$, $m\colon X\to\mathbb C$ and $q,P,\lambda,K\in\mathbb R$. The equation is \emph{stable at $z$} if there are a bounded linear operator $T$ on $\mathcal B(X)$, \cref{def:bounded-measurable}, and $t_1,t_2\in\mathcal B(X)$ with $\|Tw\|\le K\|w\|$ and $\|t_1\|,\|t_2\|\le K$ such that the following holds for all $d\in\mathcal B(X)$ and all $g$ that solve the equation at $z$ with error $d$, \cref{def:qve-perturbed}, and satisfy $|g-m|\le\lambda(P+q)$. With $\delta=\|d\|^2+|\int t_1d\,d\pi|+|\int t_2d\,d\pi|$ there is $\Theta\ge0$ with $\Theta q^2,\Theta P,\Theta^3\le K\delta$, $|g-m|\le K(\Theta+\|d\|)$ and $|\int w(g-m)\,d\pi|\le K(\Theta\|w\|+|\int(Tw)d\,d\pi|)$ for all $w\in\mathcal B(X)$. -/)]
def IsStableAt {X : Type*} [MeasurableSpace X] (π : Measure X) [SFinite π] (S : X → X → ℝ)
    (a : X → ℝ) (z : ℂ) (m : X → ℂ) (q P lam K : ℝ) : Prop :=
  ∃ (T : BoundedMeasurable X →L[ℂ] BoundedMeasurable X) (t₁ t₂ : BoundedMeasurable X),
    (∀ w, ‖T w‖ ≤ K * ‖w‖) ∧ ‖t₁‖ ≤ K ∧ ‖t₂‖ ≤ K ∧ ∀ (g : X → ℂ) (d : BoundedMeasurable X),
      IsPerturbedSolution (profileKernel π S) a z d g → (∀ x, ‖g x - m x‖ ≤ lam * (P + q)) →
      ∃ Θ δ : ℝ, δ = ‖d‖ ^ 2 + ‖∫ x, t₁ x * d x ∂π‖ + ‖∫ x, t₂ x * d x ∂π‖ ∧
        0 ≤ Θ ∧ Θ * q ^ 2 ≤ K * δ ∧ Θ * P ≤ K * δ ∧ Θ ^ 3 ≤ K * δ ∧
        (∀ x, ‖g x - m x‖ ≤ K * (Θ + ‖d‖)) ∧ ∀ w : BoundedMeasurable X,
          ‖∫ x, w x * (g x - m x) ∂π‖ ≤ K * (Θ * ‖w‖ + ‖∫ x, T w x * d x ∂π‖)

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ}
  {M : ℝ≥0} {a : X → ℝ} {z : ℂ} {m : X → ℂ} {q P lam K Φ : ℝ}

/-- The stability at a point for a larger constant and a smaller neighbourhood. -/
@[blueprint "lem:qve-stable-at-mono"
  (title := /-- Stability at a point with weaker constants -/)
  (statement := /-- If $P+q\ge0$ and the estimate of \cref{def:qve-stable-at} holds with $\lambda,K$, then it holds with all $\lambda'\le\lambda$ and $K'\ge K$. -/)
  (proof := /-- All bounds are increasing in $K$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = change of constants
theorem IsStableAt.mono (h : IsStableAt π S a z m q P lam K) (hq : 0 ≤ P + q)
    {lam' K' : ℝ} (hl : lam' ≤ lam) (hK : K ≤ K') : IsStableAt π S a z m q P lam' K' := by
  obtain ⟨T, t₁, t₂, hT, h₁, h₂, h⟩ := h
  refine ⟨T, t₁, t₂, fun w ↦ (hT w).trans (by gcongr), h₁.trans hK, h₂.trans hK,
    fun g d hg hgm ↦ ?_⟩
  obtain ⟨Θ, δ, hδ, hΘ, c₁, c₂, c₃, c₄, c₅⟩ := h g d hg fun x ↦ (hgm x).trans (by gcongr)
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  exact ⟨Θ, δ, hδ, hΘ, c₁.trans (by gcongr), c₂.trans (by gcongr), c₃.trans (by gcongr),
    fun x ↦ (c₄ x).trans (by gcongr), fun w ↦ (c₅ w).trans (by gcongr)⟩

/-- If the error is not small, there is nothing to prove: the bound of `g - m` in the hypothesis is enough. The
parameter `s` is `1` for bounded `z` and `‖z‖ ^ (1 / 3)` for large `z`. -/
private theorem large_error_bounds {q P s B D δ H : ℝ} (hs : 1 ≤ s) (hB : 1 ≤ B) (hq : 0 ≤ q)
    (hqB : q ≤ B) (hP : 0 ≤ P) (hPB : P ≤ B * s ^ 2) (hD : s ^ 3 ≤ B * D) (hδ : D ^ 2 ≤ δ)
    (hH : H ≤ P + q) :
    0 ≤ P + q ∧ (P + q) * q ^ 2 ≤ 8 * B ^ 5 * δ ∧ (P + q) * P ≤ 8 * B ^ 5 * δ ∧
      (P + q) ^ 3 ≤ 8 * B ^ 5 * δ ∧ H ≤ 8 * B ^ 5 * (P + q) := by
  have hB0 : 0 < B := by linarith
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs
  have h₁ : P + q ≤ 2 * B * s ^ 2 := by nlinarith
  have h₂ : s ^ 6 ≤ B ^ 2 * δ := by
    calc s ^ 6 = (s ^ 3) ^ 2 := by ring
      _ ≤ (B * D) ^ 2 := by gcongr
      _ = B ^ 2 * D ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hu : (P + q) ^ 3 ≤ 8 * B ^ 5 * δ := by
    calc (P + q) ^ 3 ≤ (2 * B * s ^ 2) ^ 3 := by gcongr
      _ = 8 * B ^ 3 * s ^ 6 := by ring
      _ ≤ 8 * B ^ 3 * (B ^ 2 * δ) := by gcongr
      _ = _ := by ring
  have key {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 4 * B ^ 2 * s ^ 4) : (P + q) * y ≤ 8 * B ^ 5 * δ := by
    calc (P + q) * y ≤ (2 * B * s ^ 2) * (4 * B ^ 2 * s ^ 4) := by gcongr
      _ = 8 * B ^ 3 * s ^ 6 := by ring
      _ ≤ 8 * B ^ 3 * (B ^ 2 * δ) := by gcongr
      _ = _ := by ring
  have h₃ : B ≤ B ^ 2 := le_self_pow₀ hB two_ne_zero
  have h₄ : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
  have h₅ : 1 ≤ 8 * B ^ 5 := by linarith [one_le_pow₀ hB (n := 5)]
  refine ⟨by positivity, key (by positivity) ?_, key hP (hPB.trans ?_), hu,
    hH.trans (le_mul_of_one_le_left (by positivity) h₅)⟩
  · calc q ^ 2 ≤ B ^ 2 := by gcongr
      _ = 1 * B ^ 2 * 1 := by ring
      _ ≤ 4 * B ^ 2 * s ^ 4 := by gcongr <;> linarith
  · calc B * s ^ 2 ≤ B ^ 2 * s ^ 4 := by gcongr
      _ = 1 * B ^ 2 * s ^ 4 := by ring
      _ ≤ _ := by gcongr; norm_num

/-- An average of `g - m` is bounded by the bound of `g - m`. -/
private theorem norm_integral_mul_sub_le_of_le {g : X → ℂ} {H : ℝ}
    (hH : ∀ x, ‖g x - m x‖ ≤ H) (w : BoundedMeasurable X) :
    ‖∫ x, w x * (g x - m x) ∂π‖ ≤ ‖w‖ * H := by
  have := norm_integral_le_of_norm_le_const (μ := π) (f := fun x ↦ w x * (g x - m x))
    (.of_forall fun x ↦ norm_mul_le_of_le (w.norm_apply_le x) (hH x))
  rwa [probReal_univ, mul_one] at this

/-- The stability at a point follows from the case of small errors. If the error is large, the hypothesis on
`g - m` is already the estimate. -/
@[blueprint "lem:qve-stable-at-small-error"
  (title := /-- Reduction to small errors -/)
  (statement := /-- Let $s,B\ge1$, $0\le q\le B$, $0\le P\le Bs^2$ and $\lambda\le1$. Suppose that $T,t_1,t_2$ are as in \cref{def:qve-stable-at} with constant $K$, and that the estimates there hold for all $g,d$ with $B\|d\|<s^3$. Then the equation is stable at $z$ with constant $K+8B^5$. -/)
  (proof := /-- If $B\|d\|\ge s^3$, take $\Theta=P+q\le2Bs^2$. Then $\Theta^3$, $\Theta P$ and $\Theta q^2$ are at most $8B^3s^6\le8B^5\|d\|^2$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = reduction to small errors
theorem isStableAt_of_small_error {s B : ℝ} (hs : 1 ≤ s) (hB : 1 ≤ B) (hq : 0 ≤ q)
    (hqB : q ≤ B) (hP : 0 ≤ P) (hPB : P ≤ B * s ^ 2) (hl : lam ≤ 1)
    (T : BoundedMeasurable X →L[ℂ] BoundedMeasurable X) (t₁ t₂ : BoundedMeasurable X)
    (hT : ∀ w, ‖T w‖ ≤ K * ‖w‖) (h₁ : ‖t₁‖ ≤ K) (h₂ : ‖t₂‖ ≤ K)
    (h : ∀ (g : X → ℂ) (d : BoundedMeasurable X), B * ‖d‖ < s ^ 3 →
      IsPerturbedSolution (profileKernel π S) a z d g → (∀ x, ‖g x - m x‖ ≤ lam * (P + q)) →
      ∃ Θ δ : ℝ, δ = ‖d‖ ^ 2 + ‖∫ x, t₁ x * d x ∂π‖ + ‖∫ x, t₂ x * d x ∂π‖ ∧
        0 ≤ Θ ∧ Θ * q ^ 2 ≤ K * δ ∧ Θ * P ≤ K * δ ∧ Θ ^ 3 ≤ K * δ ∧
        (∀ x, ‖g x - m x‖ ≤ K * (Θ + ‖d‖)) ∧ ∀ w : BoundedMeasurable X,
          ‖∫ x, w x * (g x - m x) ∂π‖ ≤ K * (Θ * ‖w‖ + ‖∫ x, T w x * d x ∂π‖)) :
    IsStableAt π S a z m q P lam (K + 8 * B ^ 5) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans h₁
  have hB0 : 0 < B := by linarith
  have hKB : 8 * B ^ 5 ≤ K + 8 * B ^ 5 := by linarith
  have hKK : K ≤ K + 8 * B ^ 5 := by linarith [pow_pos hB0 5]
  refine ⟨T, t₁, t₂, fun w ↦ (hT w).trans (by gcongr), h₁.trans hKK, h₂.trans hKK,
    fun g d hg hgm ↦ ?_⟩
  rcases lt_or_ge (B * ‖d‖) (s ^ 3) with hd | hd
  · obtain ⟨Θ, δ, hδ, hΘ, c₁, c₂, c₃, c₄, c₅⟩ := h g d hd hg hgm
    have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
    exact ⟨Θ, δ, hδ, hΘ, c₁.trans (by gcongr), c₂.trans (by gcongr), c₃.trans (by gcongr),
      fun x ↦ (c₄ x).trans (by gcongr), fun w ↦ (c₅ w).trans (by gcongr)⟩
  set δ := ‖d‖ ^ 2 + ‖∫ x, t₁ x * d x ∂π‖ + ‖∫ x, t₂ x * d x ∂π‖ with hδ
  have hδ' : ‖d‖ ^ 2 ≤ δ := by
    linarith [norm_nonneg (∫ x, t₁ x * d x ∂π), norm_nonneg (∫ x, t₂ x * d x ∂π)]
  have hδ0 : 0 ≤ δ := (sq_nonneg _).trans hδ'
  have hgm' (x) : ‖g x - m x‖ ≤ P + q :=
    (hgm x).trans (mul_le_of_le_one_left (by positivity) hl)
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := large_error_bounds hs hB hq hqB hP hPB hd hδ' le_rfl
  refine ⟨P + q, δ, hδ, c₀, c₁.trans (by gcongr), c₂.trans (by gcongr), c₃.trans (by gcongr),
    fun x ↦ (hgm' x).trans (c₄.trans ?_), fun w ↦
      (norm_integral_mul_sub_le_of_le hgm' w).trans ?_⟩
  · exact mul_le_mul hKB (le_add_of_nonneg_right (norm_nonneg d)) c₀ (by positivity)
  · calc ‖w‖ * (P + q) ≤ ‖w‖ * (8 * B ^ 5 * (P + q)) := by gcongr
      _ = 8 * B ^ 5 * ((P + q) * ‖w‖ + 0) := by ring
      _ ≤ _ := by gcongr; exact norm_nonneg _

/-! ### Large spectral parameters -/

/-- The linearised equation for a small solution is solvable with a bound. -/
@[blueprint "lem:qve-linear-small-solution"
  (title := /-- The linearised equation at a small solution -/)
  (statement := /-- Let $S$ be a profile with bound $M$ and kernel $\kappa$, \cref{def:qve-profile}, and $m$ measurable with $|m|\le\Phi$ and $\Phi^2M\le\frac12$. For every $y\in\mathcal B(X)$, \cref{def:bounded-measurable}, there is $t\in\mathcal B(X)$ with $t-m^2\kappa t=y$, and $\|t\|\le2W$ for all $t\in\mathcal B(X)$ with $|t-m^2\kappa t|\le W$. -/)
  (proof := /-- The map $t\mapsto y+m^2\kappa t$ is a contraction with constant $\frac12$, \cref{lem:profile-kernel-operator}, on a complete space, \cref{lem:bounded-measurable-complete}. The bound is \cref{lem:qve-linearised-small}. -/)
  (latexEnv := "lemma")]
private theorem exists_and_norm_le_of_small (hS : IsProfile π S M) (hm : Measurable m)
    (hΦ : ∀ x, ‖m x‖ ≤ Φ) (hΦM : Φ ^ 2 * M ≤ 1 / 2) :
    (∀ y : BoundedMeasurable X, ∃ t : BoundedMeasurable X,
      ∀ x, t x - m x ^ 2 * ∫ y, t y ∂profileKernel π S x = y x) ∧
    ∀ (t : BoundedMeasurable X) (W : ℝ), 0 ≤ W →
      (∀ x, ‖t x - m x ^ 2 * ∫ y, t y ∂profileKernel π S x‖ ≤ W) → ‖t‖ ≤ 2 * W := by
  obtain ⟨T, hT, -⟩ := hS.exists_continuousLinearMap_integral
  have hmb := (toBounded_apply hm hΦ).1
  have hle (t : BoundedMeasurable X) (x : X) :
      ‖m x ^ 2 * ∫ y, t y ∂profileKernel π S x‖ ≤ 1 / 2 * ‖t‖ := by
    calc _ ≤ Φ ^ 2 * (‖t‖ * M) := norm_mul_le_of_le (by rw [norm_pow]; gcongr; exact hΦ x)
          (hS.norm_integral_profileKernel_le t.norm_apply_le x)
      _ = Φ ^ 2 * M * ‖t‖ := by ring
      _ ≤ _ := by gcongr
  refine ⟨fun y ↦ ?_, fun t W hW h ↦ ?_⟩
  · have hc : ContractingWith (1 / 2) fun t : BoundedMeasurable X ↦ y + toBounded m ^ 2 * T t := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun t u ↦ ?_⟩
      rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← mul_sub, ← map_sub]
      refine BoundedMeasurable.norm_le_of_forall_le (by positivity) fun x ↦ ?_
      rw [BoundedMeasurable.mul_apply, BoundedMeasurable.pow_apply, hmb, hT]
      exact (hle (t - u) x).trans_eq (by norm_num)
    refine ⟨hc.fixedPoint, fun x ↦ sub_eq_iff_eq_add.2 ?_⟩
    have ht := congrArg (fun u : BoundedMeasurable X ↦ u x) hc.fixedPoint_isFixedPt
    simpa [Function.IsFixedPt, hmb, hT] using ht.symm
  · exact norm_le_two_mul_of_small hS hΦ hΦM hW h

/-- A solution with a moderate error at a large spectral parameter is small, and so is its distance to the
solution without error. -/
private theorem norm_le_of_large (hS : IsProfile π S M) {A s B C : ℝ} (ha : ∀ x, |a x| ≤ A)
    (hm : IsPerturbedSolution (profileKernel π S) a z 0 m) (hs : 1 ≤ s) (hz : s ^ 3 ≤ ‖z‖)
    (hC : 1 ≤ C) (hmC : ∀ x, ‖m x‖ ≤ C / s ^ 3) (h₁ : 4 * (A + (C + 2 * B) * M) ≤ s)
    (h₂ : 4 * C ^ 2 * M ≤ s) {g : X → ℂ} {d : BoundedMeasurable X} (hd : 4 * ‖d‖ < s ^ 3)
    (hg : IsPerturbedSolution (profileKernel π S) a z d g)
    (hgm : ∀ x, ‖g x - m x‖ ≤ 2 * B * s ^ 2) :
    (∀ x, ‖g x‖ ≤ 2 / s ^ 3) ∧ ∀ x, ‖g x - m x‖ ≤ 4 * C / s ^ 6 * ‖d‖ := by
  have := hS.isFiniteKernel
  have hs0 : 0 < s := by linarith
  have hC0 : 0 < C := by linarith
  have hdn := d.norm_apply_le
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs
  have hs3 : 1 ≤ s ^ 3 := one_le_pow₀ hs
  have hgb (x : X) : ‖g x‖ ≤ (C + 2 * B) * s ^ 2 := by
    calc ‖g x‖ = ‖m x + (g x - m x)‖ := by rw [add_sub_cancel]
      _ ≤ C * s ^ 2 + 2 * B * s ^ 2 := norm_add_le_of_le ((hmC x).trans ?_) (hgm x)
      _ = _ := by ring
    exact (div_le_self hC0.le hs3).trans (le_mul_of_one_le_right hC0.le hs2)
  have hg2 (x : X) : ‖g x‖ ≤ 2 / s ^ 3 := by
    have hA : 0 ≤ A := (abs_nonneg _).trans (ha x)
    have e := hg.neg_inv_eq x
    have e₁ : ‖(a x : ℂ)‖ ≤ A * s ^ 2 := by
      rw [norm_real]; exact (ha x).trans (le_mul_of_one_le_right hA hs2)
    have e₂ := hS.norm_integral_profileKernel_le hgb x
    have e₃ : ‖z‖ ≤ ‖(g x)⁻¹‖ + ‖(a x : ℂ)‖ + ‖∫ y, g y ∂profileKernel π S x‖ + ‖d x‖ := by
      have : z = -(g x)⁻¹ - a x - ∫ y, g y ∂profileKernel π S x - d x := by rw [e]; ring
      nth_rw 1 [this]
      refine (norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le _ _) le_rfl) le_rfl).trans ?_
      rw [norm_neg]
    have e₄ : (A + (C + 2 * B) * M) * s ^ 2 ≤ s / 4 * s ^ 2 := by gcongr; linarith
    have e₅ : s ^ 3 / 2 ≤ ‖(g x)⁻¹‖ := by
      have : s / 4 * s ^ 2 = s ^ 3 / 4 := by ring
      linarith [hdn x]
    rw [norm_inv] at e₅
    have := inv_anti₀ (by positivity) e₅
    rwa [inv_inv, inv_div] at this
  refine ⟨hg2, ?_⟩
  have hhb := toBounded_apply (hg.measurable.sub hm.measurable) hgm
  set u : BoundedMeasurable X := toBounded (g - m)
  have hu (x : X) : u x = g x - m x := hhb.1 x
  have key : ‖u‖ ≤ 2 * C / s ^ 6 * (‖u‖ * M + ‖d‖) := by
    refine BoundedMeasurable.norm_le_of_forall_le (by positivity) fun x ↦ ?_
    have e := hm.sub_div_sub_eq hg x
    simp only [Pi.zero_apply, sub_zero, sub_self, zero_add] at e
    have e₁ : g x - m x = m x * g x * (∫ y, (g y - m y) ∂profileKernel π S x + d x) := by
      rw [← e, add_sub_cancel, mul_div_cancel₀ _ (mul_ne_zero (hm.ne_zero x) (hg.ne_zero x))]
    rw [hu, e₁]
    calc _ ≤ C / s ^ 3 * (2 / s ^ 3) * (‖u‖ * M + ‖d‖) :=
          norm_mul_le_of_le (norm_mul_le_of_le (hmC x) (hg2 x)) (norm_add_le_of_le
            (hS.norm_integral_profileKernel_le (fun y ↦ (hu y) ▸
              u.norm_apply_le y) x) (hdn x))
      _ = _ := by field_simp
  have hsm : 2 * C / s ^ 6 * M ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have e₁ : C * M ≤ C ^ 2 * M := by gcongr; exact le_self_pow₀ hC two_ne_zero
    linarith [le_self_pow₀ hs (show 6 ≠ 0 by norm_num)]
  have h₃ : ‖u‖ ≤ 4 * C / s ^ 6 * ‖d‖ := by
    have e₁ : 2 * C / s ^ 6 * (‖u‖ * M + ‖d‖) =
        2 * C / s ^ 6 * M * ‖u‖ + 2 * C / s ^ 6 * ‖d‖ := by ring
    have e₂ : 2 * C / s ^ 6 * M * ‖u‖ ≤ 1 / 2 * ‖u‖ := by gcongr
    have e₃ : 4 * C / s ^ 6 * ‖d‖ = 2 * (2 * C / s ^ 6 * ‖d‖) := by ring
    linarith
  exact fun x ↦ (hu x) ▸ (u.norm_apply_le x).trans h₃

/-- The numbers for large spectral parameters, with `Θ = D ^ 2 / s ^ 9`. -/
private theorem large_param_bounds {s B D : ℝ} (hs : 1 ≤ s) (hB : 1 ≤ B) (hq : 0 ≤ q) (hqB : q ≤ B)
    (hPB : P ≤ B * s ^ 2) (hD0 : 0 ≤ D) (hD : D ≤ s ^ 3) :
    D ^ 2 / s ^ 9 * q ^ 2 ≤ B ^ 2 * D ^ 2 ∧ D ^ 2 / s ^ 9 * P ≤ B ^ 2 * D ^ 2 ∧
      (D ^ 2 / s ^ 9) ^ 3 ≤ B ^ 2 * D ^ 2 := by
  have hs0 : 0 < s := by linarith
  have hB2 : B ≤ B ^ 2 := le_self_pow₀ hB two_ne_zero
  have h9 : 1 ≤ s ^ 9 := one_le_pow₀ hs
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ D ^ 2 * B ^ 2 := by gcongr; exact div_le_self (sq_nonneg D) h9
      _ = _ := mul_comm _ _
  · calc _ ≤ D ^ 2 / s ^ 9 * (B ^ 2 * s ^ 9) := by
          gcongr
          exact hPB.trans (mul_le_mul hB2 (pow_le_pow_right₀ hs (by norm_num)) (by positivity)
            (by positivity))
      _ = _ := by field_simp
  · calc (D ^ 2 / s ^ 9) ^ 3 = D ^ 2 * (D ^ 4 / s ^ 27) := by field_simp
      _ ≤ D ^ 2 * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          calc D ^ 4 ≤ (s ^ 3) ^ 4 := by gcongr
            _ = s ^ 12 := by ring
            _ ≤ s ^ 27 := pow_le_pow_right₀ hs (by norm_num)
      _ ≤ D ^ 2 * B ^ 2 := by gcongr; exact one_le_pow₀ hB
      _ = _ := mul_comm _ _

/-- **The stability estimate for large spectral parameters.** In the application `s = ‖z‖ ^ (1 / 3)`. -/
@[blueprint "prop:qve-stable-at-large"
  (title := /-- Stability for large spectral parameters -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ and $B\ge4$ there are $s_0,K\ge1$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$, \cref{def:qve-profile}, whose kernel is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, $|a|\le A$, and $m$ a bounded solution at $z$ with bound $\Phi$, \cref{def:qve-bounded-solution}. If $|z|=s^3$ with $s\ge s_0$, $0\le q\le B$ and $0\le P\le Bs^2$, then the estimate of \cref{def:qve-stable-at} holds with $\lambda=1$ and $K$. -/)
  (proof := /-- By \cref{prop:qve-bounds}, $|m|\le Cs^{-3}$. By \cref{lem:qve-stable-at-small-error} let $4\|d\|<s^3$. Then the equation gives $|g|\le2s^{-3}$ and $|g-m|\le4Cs^{-6}\|d\|$. Take $t_1=t_2=0$ and the operator $T$ of \cref{lem:qve-dual-operator,lem:qve-linear-small-solution}, which has norm of order $s^{-6}$. By \cref{lem:qve-average-dual} the quadratic error is of order $\Theta=s^{-9}\|d\|^2$. -/)
  (latexEnv := "proposition")]
theorem exists_forall_isStableAt_of_large (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) {B : ℝ}
    (hB : 4 ≤ B) :
    ∃ s₀ K : ℝ, 1 ≤ s₀ ∧ 1 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ} {q P s : ℝ},
      IsProfile π S M → (profileKernel π S).IsUniformlyPrimitive π ρ L → (∀ x, |a x| ≤ A) →
      IsBoundedSolution (profileKernel π S) a Φ z m → s₀ ≤ s → ‖z‖ = s ^ 3 → 0 ≤ q → q ≤ B →
      0 ≤ P → P ≤ B * s ^ 2 → IsStableAt π S a z m q P 1 K := by
  obtain ⟨C, hC, hbd⟩ := exists_forall_isBoundedSolution_bounds.{u} M A Φ ρ L
  have hB1 : 1 ≤ B := by linarith
  have hC0 : 0 < C := by linarith
  set K₀ := 4 * C ^ 2 * (4 * C * M + 1) ^ 2 + 4 * C + B ^ 2 with hK₀
  have p₁ : 0 ≤ 4 * C ^ 2 * (4 * C * M + 1) ^ 2 := by positivity
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB1
  have p₂ : B ^ 2 ≤ K₀ := by linarith
  have p₃ : 2 * C ^ 2 ≤ K₀ := by
    have : 1 ≤ (4 * C * (M : ℝ) + 1) ^ 2 := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
    nlinarith [sq_nonneg C]
  have hK₀0 : 1 ≤ K₀ := hB2.trans p₂
  refine ⟨1 + 4 * (|A| + (C + 2 * B) * M) + 4 * C ^ 2 * M, K₀ + 8 * B ^ 5,
    by linarith [show 0 ≤ 4 * (|A| + (C + 2 * B) * M) + 4 * C ^ 2 * M by positivity],
    by linarith [pow_nonneg (zero_le_one.trans hB1) 5], ?_⟩
  intro X _ π _ S a z m q P s hS hp ha hm hs hz hq hqB hP hPB
  have q₁ : 0 ≤ 4 * (|A| + (C + 2 * B) * M) := by positivity
  have q₂ : 0 ≤ 4 * C ^ 2 * (M : ℝ) := by positivity
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hmC (x : X) : ‖m x‖ ≤ C / s ^ 3 := by
    rw [le_div_iff₀ (by positivity), ← hz]
    nlinarith [(hbd hS hp ha hm x).2.1, norm_nonneg (m x)]
  have hCM : (C / s ^ 3) ^ 2 * M ≤ 1 / 2 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [le_self_pow₀ hs1 (show 3 * 2 ≠ 0 by norm_num), pow_mul s 3 2]
  obtain ⟨hex, hle⟩ := exists_and_norm_le_of_small hS hm.measurable hmC hCM
  obtain ⟨T, hT, hTe⟩ := exists_dual_operator hS hm.measurable hmC hex hle
  have hTs (w : BoundedMeasurable X) : ‖T w‖ ≤ 2 * C ^ 2 / s ^ 6 * ‖w‖ :=
    (hT w).trans_eq (by field_simp)
  have hs6 : 1 ≤ s ^ 6 := one_le_pow₀ hs1
  refine isStableAt_of_small_error hs1 hB1 hq hqB hP hPB le_rfl T 0 0 (fun w ↦ (hTs w).trans ?_)
    (by rw [norm_zero]; linarith) (by rw [norm_zero]; linarith) fun g d hd hg hgm ↦ ?_
  · gcongr
    exact (div_le_self (by positivity) hs6).trans p₃
  obtain ⟨hgs, hgh⟩ := norm_le_of_large (B := B) hS (fun x ↦ (ha x).trans (le_abs_self A))
    hm.toIsPerturbedSolution
    hs1 hz.ge hC hmC (by linarith) (by linarith) (by nlinarith [norm_nonneg d]) hg fun x ↦
      (hgm x).trans (by nlinarith [one_le_pow₀ hs1 (n := 2)])
  have hgh' (x : X) : ‖g x - m x‖ ≤ 4 * C * ‖d‖ := (hgh x).trans (by
    gcongr; exact div_le_self (by positivity) hs6)
  obtain ⟨c₁, c₂, c₃⟩ := large_param_bounds hs1 hB1 hq hqB hPB (norm_nonneg d)
    (by nlinarith [norm_nonneg d])
  have hδ : ‖d‖ ^ 2 ≤ ‖d‖ ^ 2 + ‖∫ x, (0 : BoundedMeasurable X) x * d x ∂π‖ +
      ‖∫ x, (0 : BoundedMeasurable X) x * d x ∂π‖ := by
    linarith [norm_nonneg (∫ x, (0 : BoundedMeasurable X) x * d x ∂π)]
  have up {y : ℝ} (h : y ≤ B ^ 2 * ‖d‖ ^ 2) := h.trans (mul_le_mul p₂ hδ (sq_nonneg _)
    (zero_le_one.trans hK₀0))
  refine ⟨‖d‖ ^ 2 / s ^ 9, _, rfl, by positivity, up c₁, up c₂, up c₃, fun x ↦ (hgh' x).trans ?_,
    fun w ↦ (norm_integral_mul_sub_le_of_dual hS hm.toIsPerturbedSolution hg hgs hgh'
      (hTe w)).trans ?_⟩
  · refine mul_le_mul (by linarith) (le_add_of_nonneg_left (by positivity)) (norm_nonneg d)
      (by linarith)
  · have e₁ : ‖T w‖ * (2 / s ^ 3) * (4 * C * ‖d‖ * M + ‖d‖) ^ 2 ≤ K₀ * (‖d‖ ^ 2 / s ^ 9 * ‖w‖) := by
      calc _ ≤ 2 * C ^ 2 / s ^ 6 * ‖w‖ * (2 / s ^ 3) * (4 * C * ‖d‖ * M + ‖d‖) ^ 2 := by
            gcongr; exact hTs w
        _ = 4 * C ^ 2 * (4 * C * M + 1) ^ 2 * (‖d‖ ^ 2 / s ^ 9 * ‖w‖) := by field_simp; ring
        _ ≤ _ := by gcongr; linarith [sq_nonneg B]
    rw [mul_add]
    linarith [le_mul_of_one_le_left (norm_nonneg (∫ x, T w x * d x ∂π)) hK₀0]

/-! ### Points where the average of the imaginary part is not small -/

/-- **The stability estimate where the average of `Im m` is bounded from below.** -/
@[blueprint "prop:qve-stable-at-bulk"
  (title := /-- Stability where the average is not small -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$, $B\ge1$ and $\varepsilon>0$ there are $\lambda\in(0,1]$ and $K\ge1$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$, \cref{def:qve-profile}, whose kernel is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, $|a|\le A$, and $m$ a bounded solution at $z$ with bound $\Phi$, \cref{def:qve-bounded-solution}, and $\int\operatorname{Im}m\,d\pi\ge\varepsilon$. If $q,P\in[0,B]$, then the estimate of \cref{def:qve-stable-at} holds with $\lambda$ and $K$. -/)
  (proof := /-- By \cref{lem:qve-stable-at-small-error} let $\|d\|\le1$. Then $|g-m|\le C\|d\|$ by \cref{thm:qve-bulk-stability}. Take $\Theta=\|d\|^2$, $t_1=t_2=0$ and the operator $T$ of \cref{thm:qve-dual-operator-average}. The averages follow from \cref{lem:qve-average-dual}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_isStableAt_of_le (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) {B ε : ℝ}
    (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ lam K : ℝ, 0 < lam ∧ lam ≤ 1 ∧ 1 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ} {q P : ℝ},
      IsProfile π S M → (profileKernel π S).IsUniformlyPrimitive π ρ L → (∀ x, |a x| ≤ A) →
      IsBoundedSolution (profileKernel π S) a Φ z m → ε ≤ ∫ x, (m x).im ∂π → 0 ≤ q → q ≤ B →
      0 ≤ P → P ≤ B → IsStableAt π S a z m q P lam K := by
  obtain ⟨lam₀, C₁, hlam₀, hC₁, h₁⟩ :=
    exists_forall_norm_sub_le_of_isPerturbedSolution.{u} M A Φ ρ L
  obtain ⟨C₂, hC₂, h₂⟩ := exists_forall_dual_operator_of_average_pos.{u} M A Φ ρ L
  have hB0 : 0 < B := by linarith
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  set Q₁ := C₁ / ε ^ 2
  set Q₂ := C₂ / ε ^ 2
  have hQ₂ : 0 ≤ Q₂ := by positivity
  have hQ₁ : 0 ≤ Q₁ := by positivity
  set G := |Φ| + 2 * B
  have hG : 0 ≤ G := by positivity
  set K₀ := B ^ 2 + Q₁ + Q₂ + Q₂ * G * (Q₁ * M + 1) ^ 2 with hK₀
  have p₁ : 0 ≤ Q₂ * G * (Q₁ * M + 1) ^ 2 := by positivity
  have hK₀1 : 1 ≤ K₀ := by linarith
  refine ⟨min 1 (lam₀ * ε / (2 * B)), K₀ + 8 * B ^ 5, by positivity, min_le_left _ _,
    by linarith [pow_pos hB0 5], ?_⟩
  intro X _ π _ S a z m q P hS hp ha hm hv hq hqB hP hPB
  have hmΦ (x : X) : ‖m x‖ ≤ |Φ| := (hm.norm_le x).trans (le_abs_self Φ)
  have hv0 : 0 < ∫ x, (m x).im ∂π := hε.trans_le hv
  obtain ⟨T, hT, hTe⟩ := h₂ hS hp ha hm hε hv
  refine isStableAt_of_small_error le_rfl hB hq hqB hP (by linarith) (min_le_left _ _) T 0 0
    (fun w ↦ (hT w).trans (by gcongr; linarith)) (by rw [norm_zero]; linarith)
    (by rw [norm_zero]; linarith) fun g d hd hg hgm ↦ ?_
  have hD0 := norm_nonneg d
  have hD1 : ‖d‖ ≤ 1 := by nlinarith
  have hgh (x : X) : ‖g x - m x‖ ≤ Q₁ * ‖d‖ := by
    refine (h₁ hS hp ha hm hv0 hg d.norm_apply_le (fun y ↦ (hgm y).trans ?_)
      x).trans (mul_le_mul_of_nonneg_right (by simp only [Q₁]; gcongr) hD0)
    calc _ ≤ lam₀ * ε / (2 * B) * (B + B) := by gcongr; exact min_le_right _ _
      _ = lam₀ * ε := by field_simp; ring
      _ ≤ _ := by gcongr
  have hgG (x : X) : ‖g x‖ ≤ G := by
    calc ‖g x‖ = ‖m x + (g x - m x)‖ := by rw [add_sub_cancel]
      _ ≤ |Φ| + 2 * B := norm_add_le_of_le (hmΦ x) ((hgm x).trans ?_)
    exact (mul_le_of_le_one_left (by positivity) (min_le_left _ _)).trans (by linarith)
  have hδ : ‖d‖ ^ 2 ≤ ‖d‖ ^ 2 + ‖∫ x, (0 : BoundedMeasurable X) x * d x ∂π‖ +
      ‖∫ x, (0 : BoundedMeasurable X) x * d x ∂π‖ := by
    linarith [norm_nonneg (∫ x, (0 : BoundedMeasurable X) x * d x ∂π)]
  have up {y : ℝ} (h : y ≤ ‖d‖ ^ 2 * B ^ 2) := h.trans ((mul_comm _ _).trans_le
    (mul_le_mul (show B ^ 2 ≤ K₀ by linarith) hδ (sq_nonneg _) (zero_le_one.trans hK₀1)))
  refine ⟨‖d‖ ^ 2, _, rfl, sq_nonneg _, up (by gcongr),
    up (by gcongr; exact hPB.trans (le_self_pow₀ hB two_ne_zero)), up ?_, fun x ↦
      (hgh x).trans (mul_le_mul (by linarith) (le_add_of_nonneg_left (sq_nonneg _)) hD0
        (by linarith)), fun w ↦
      (norm_integral_mul_sub_le_of_dual hS hm.toIsPerturbedSolution hg hgG hgh (hTe w)).trans ?_⟩
  · calc (‖d‖ ^ 2) ^ 3 ≤ (‖d‖ ^ 2) ^ 1 := pow_le_pow_of_le_one (sq_nonneg _)
          (pow_le_one₀ hD0 hD1) (by norm_num)
      _ = ‖d‖ ^ 2 * 1 := by ring
      _ ≤ _ := by gcongr
  · have e₁ : ‖T w‖ * G * (Q₁ * ‖d‖ * M + ‖d‖) ^ 2 ≤ K₀ * (‖d‖ ^ 2 * ‖w‖) := by
      calc _ ≤ Q₂ * ‖w‖ * G * (Q₁ * ‖d‖ * M + ‖d‖) ^ 2 := by gcongr; exact hT w
        _ = Q₂ * G * (Q₁ * M + 1) ^ 2 * (‖d‖ ^ 2 * ‖w‖) := by ring
        _ ≤ _ := by gcongr; linarith [sq_nonneg B]
    rw [mul_add]
    linarith [le_mul_of_one_le_left (norm_nonneg (∫ x, T w x * d x ∂π)) hK₀1]

end QVE

end

end

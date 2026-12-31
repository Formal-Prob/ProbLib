/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Finite

import Architect
import ProbLib.Probability.Kernel.MatrixReversible
import ProbLib.QVE.Basic
import ProbLib.QVE.Bounds
import ProbLib.QVE.Regularity.Bulk

/-!
# The solution above the points of the bulk

Let `s` be a symmetric matrix of size `N × N` with entries between `0` and `C / N` that is uniformly
primitive, and let `m` be the solution of the quadratic vector equation for `s`. Above a point of
the bulk, the solution is bounded and the average of `Im m` is bounded
below, with constants that do not depend on `N`.

## Main definitions

* `QVE.IsBulkPoint`: the points of the real axis above which the average of `Im m` does not vanish.

## Main statements

* `QVE.IsBulkPoint.abs_le`: the bulk lies in `[-2 √C, 2 √C]`.
* `QVE.exists_forall_isBulkPoint_bounds`: the bounds for the solution.

## Tags

quadratic vector equation, bulk, density of states
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace QVE

universe u

section Defs

variable {n : Type*} [Fintype n] [MeasurableSpace n] [DiscreteMeasurableSpace n] {s : Matrix n n ℝ}

/-- **Points of the bulk.** The average of `Im m` above the point `τ` of the real axis is at least
`r` for arbitrarily small heights, where `m` is the solution for the variance matrix `s`. For a
variance matrix that is uniformly primitive with an exponent `L ≠ 1` we also ask for `δ ≤ |τ|`,
since then the solution can be unbounded at `0`. For `L = 1` there is no condition on `δ`. If
`r ≤ 0`, the first condition is void. -/
@[blueprint "def:qve-bulk-point"
  (title := /-- Points of the bulk -/)
  (statement := /-- Let $s$ be an $N\times N$ matrix and $m$ the solution of \cref{def:qve-the-solution} for its kernel without shift. Let $r,\delta\in\mathbb R$ and $L\in\mathbb N$. A point $\tau\in\mathbb R$ is in the bulk with constants $r,\delta,L$ if $\frac1N\sum_i\operatorname{Im}m_i(\tau+i\eta)\ge r$ for arbitrarily small $\eta>0$, and $L=1$ or $|\tau|\ge\delta$. -/)]
structure IsBulkPoint (s : Matrix n n ℝ) (r δ : ℝ) (L : ℕ) (τ : ℝ) : Prop where
  /-- The average of `Im m` is at least `r` for arbitrarily small heights. -/
  frequently_le : ∃ᶠ η : ℝ in 𝓝[>] 0, r ≤
    (Fintype.card n : ℝ)⁻¹ * ∑ i, (solution s.toKernel 0 (τ + η * Complex.I) i).im
  /-- The point is away from `0`, unless `L = 1`. -/
  eq_one_or_le_abs : L = 1 ∨ δ ≤ |τ|

/-- A matrix with a point in the bulk is not empty. -/
@[blueprint "lem:qve-bulk-point-nonempty"
  (title := /-- A matrix with a point in the bulk is not empty -/)
  (statement := /-- If $r>0$ and there is a point in the bulk in the sense of \cref{def:qve-bulk-point}, then $N\ge1$. -/)
  (proof := /-- For $N=0$ the average is $0$. -/)
  (latexEnv := "lemma")]
theorem IsBulkPoint.nonempty {r δ τ : ℝ} {L : ℕ} (h : IsBulkPoint s r δ L τ) (hr : 0 < r) :
    Nonempty n := by
  by_contra hn
  rw [not_nonempty_iff] at hn
  obtain ⟨η, hη⟩ := h.frequently_le.exists
  simp at hη
  linarith

/-- The points of the bulk lie in `[-2 √C, 2 √C]`, if the row sums of `s` are at most `C`. -/
@[blueprint "lem:bulk-energy-bound"
  (title := /-- Location of the bulk -/)
  (statement := /-- Let $s$ be a matrix with non-negative entries and row sums at most $C$, let $r>0$, and let $\tau$ be in the bulk with constants $r,\delta,L$, \cref{def:qve-bulk-point}. Then $|\tau|\le2\sqrt C$. -/)
  (proof := /-- Apply \cref{lem:qve-average-in-support} with zero shift. -/)
  (latexEnv := "lemma")]
theorem IsBulkPoint.abs_le {C r δ τ : ℝ} {L : ℕ} (h : IsBulkPoint s r δ L τ) (hr : 0 < r)
    (h0 : ∀ i j, 0 ≤ s i j) (hC : ∀ i, ∑ j, s i j ≤ C) : |τ| ≤ 2 * √C := by
  classical
  simpa using abs_le_add_two_mul_sqrt_of_frequently_le_average_im (a := 0) (a₀ := 0) h0 hC (by simp)
    hr h.frequently_le

/-- The points of an interval of positive density are in the bulk. -/
@[blueprint "lem:qve-bulk-point-of-density"
  (title := /-- Intervals of positive density are in the bulk -/)
  (statement := /-- Let the density of states of $s$, \cref{def:density-of-states}, be at least $\rho\,dt$ on $[a,b]$, where $a<b$, and let $\tau\in[a,b]$. If $L=1$ or $|\tau|\ge\delta$, then $\tau$ is in the bulk with constants $\frac\rho2,\delta,L$, \cref{def:qve-bulk-point}. -/)
  (proof := /-- This is \cref{lem:qve-average-of-density}. -/)
  (latexEnv := "lemma")]
theorem IsBulkPoint.of_smul_volume_le {ρ a b δ τ : ℝ} {L : ℕ} (hab : a < b)
    (h : ENNReal.ofReal ρ • volume.restrict (Icc a b) ≤
      densityOfStates s.toKernel 0 (uniformOn univ)) (hτ : τ ∈ Icc a b) (hL : L = 1 ∨ δ ≤ |τ|) :
    IsBulkPoint s (ρ / 2) δ L τ :=
  ⟨(eventually_half_le_average_im_solution hab h hτ).frequently, hL⟩

end Defs

/-- Bounds for the solution on a vertical segment above a point of the bulk. For `L = 1` they hold
everywhere, otherwise away from `0`. -/
private theorem exists_forall_bounds_vertical (C p : ℝ) (L : ℕ) {r δ Y : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hY : 0 < Y) :
    ∃ r₁ Φ : ℝ, 0 < r₁ ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {τ : ℝ},
      (∀ i j, 0 ≤ s i j) → s.IsUniformlyPrimitive p L → (∀ i j, s i j ≤ C / Fintype.card n) →
      (∀ i j, s i j = s j i) → IsBulkPoint s r δ L τ → |τ| ≤ 2 * √C → ∀ η ∈ Ioc (0 : ℝ) Y,
      r₁ ≤ ∫ y, (solution s.toKernel 0 (τ + η * Complex.I) y).im ∂uniformOn univ ∧
        ∀ x, ‖solution s.toKernel 0 (τ + η * Complex.I) x‖ ≤ Φ := by
  obtain ⟨r₁, Φ, hr₁, h⟩ := exists_forall_le_integral_im_of_primitive.{u} C.toNNReal 0
    (2 / δ) (ENNReal.ofReal p) L (2 * √C) hr hY
  refine ⟨r₁, Φ, hr₁, fun {n _ _ _ _ _ s τ} hs hp hC hsymm hb hτ ↦ ?_⟩
  have h1 := h (a := 0) (τ := τ) (isProfile_card_mul_of_le_div_card hs hC hsymm)
  simp only [profileKernel_uniformOn] at h1
  refine h1 ((Matrix.isUniformlyPrimitive_toKernel_iff hs).2 hp) measurable_zero (by simp)
    hτ (hb.eq_one_or_le_abs.imp_right fun hτ' η _ ↦ ENNReal.toReal_le_of_le_ofReal
      (by positivity) ((eLpNorm_solution_zero_le (Matrix.isReversible_toKernel hsymm) _).trans ?_))
    (by simpa [integral_uniformOn_univ] using hb.frequently_le)
  gcongr
  refine hτ'.trans ?_
  simpa using Complex.abs_re_le_norm ((τ : ℂ) + η * Complex.I)

/-- **The solution above a point of the bulk.** For heights at most `Y`, the solution is bounded and the
average of `Im m` is bounded below. The constants do not depend on the dimension, on the matrix or on
the point. -/
@[blueprint "prop:qve-bulk-point-bounds"
  (title := /-- The solution above a point of the bulk -/)
  (statement := /-- For all $C,p\in\mathbb R$, $L\in\mathbb N$ and $r,\delta,Y>0$ there are $r_1>0$ and $\Phi$ with the following property. Let $s$ be a symmetric $N\times N$ matrix with $0\le s_{ij}\le C/N$ that is uniformly primitive with constants $p,L$, \cref{def:matrix-uniformly-primitive}, let $0<\operatorname{Im}z\le Y$, and let $\operatorname{Re}z$ be in the bulk with constants $r,\delta,L$, \cref{def:qve-bulk-point}. Then $|z|\le2\sqrt C+Y$, and the solution $m$ of \cref{def:qve-the-solution} for the kernel of $s$ is a bounded solution at $z$ with $|m_i(z)|\le\Phi$ for all $i$, \cref{def:qve-bounded-solution}, and $\frac1N\sum_i\operatorname{Im}m_i(z)\ge r_1$. -/)
  (proof := /-- The matrix $Ns$ is a profile, \cref{lem:flat-matrix-profile}, and its kernel is uniformly primitive, \cref{lem:uniformly-primitive-iff}. By \cref{lem:bulk-energy-bound} $|\operatorname{Re}z|\le2\sqrt C$. Apply \cref{thm:qve-bulk-primitive}, using \cref{cor:qve-l2-centered} when $L\ne1$. -/)
  (latexEnv := "proposition")]
theorem exists_forall_isBulkPoint_bounds (C p : ℝ) (L : ℕ) {r δ Y : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hY : 0 < Y) :
    ∃ r₁ Φ : ℝ, 0 < r₁ ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {z : ℂ},
      (∀ i j, 0 ≤ s i j) → s.IsUniformlyPrimitive p L → (∀ i j, s i j ≤ C / Fintype.card n) →
      (∀ i j, s i j = s j i) → 0 < z.im → z.im ≤ Y → IsBulkPoint s r δ L z.re →
      ‖z‖ ≤ 2 * √C + Y ∧ IsBoundedSolution s.toKernel 0 Φ z (solution s.toKernel 0 z) ∧
      r₁ ≤ ∫ y, (solution s.toKernel 0 z y).im ∂uniformOn univ := by
  obtain ⟨r₁, Φ, hr₁, h⟩ := exists_forall_bounds_vertical.{u} C p L hr hδ hY
  refine ⟨r₁, Φ, hr₁, fun {n _ _ _ _ s z} hs hp hC hsymm hz hzY hb ↦ ?_⟩
  have hne := hb.nonempty hr
  have hsum (i : n) : ∑ j, s i j ≤ C := by
    refine (Finset.sum_le_sum fun j _ ↦ hC i j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)]
  have hτ := hb.abs_le hr hs hsum
  obtain ⟨hv, hΦ⟩ := h hs hp hC hsymm hb hτ z.im ⟨hz, hzY⟩
  rw [Complex.re_add_im] at hv hΦ
  refine ⟨(Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hτ ?_),
    (isSolution_solution s.toKernel (a := 0) measurable_zero hz).isBoundedSolution hz hΦ, hv⟩
  rwa [abs_of_pos hz]

end QVE

end

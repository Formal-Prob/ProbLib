/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import ProbLib.QVE.Cubic.Regularity

import Architect
import ProbLib.Analysis.Cubic.CubeRoot
import ProbLib.Analysis.Cubic.EdgeSize
import ProbLib.QVE.Shape.Data

/-!
# Gaps of the support

Let `(a, b)` be an interval that does not meet the support of the density of states, let `v (z)` be the
average of the imaginary part of the solution and `q = min 1 (b - a) ^ (1/3)`. A gap in the sense of the
literature is a maximal such interval, but the statements do not use maximality. The numbers `a` and `b`
may be beyond the extreme edges of the support, and then `b - a` can be larger than one.

## Main statements

* `QVE.exists_forall_integral_im_le_of_mem_gap`: the size of `v` above an interval outside the support.
* `QVE.exists_forall_min_rpow_le`: near such an interval `q` is at most a multiple of
  `√(Im z / v) + v + |σ|`.
* `QVE.exists_forall_gap_length_comparable`: the length of a short gap is comparable to `|σ|³` at both
  edges.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.6 and Section 9.
* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Theorem 1.7 and Appendix A.
-/

public section

open CubicEquation MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal

namespace QVE

universe u

/-- The first point of a closed set on the way from `x` to `t`. -/
@[blueprint "lem:first-point-closed"
  (title := /-- The first point of a closed set -/)
  (statement := /-- Let $K\subseteq\mathbb R$ be closed, $t\in K$ and $x\in\mathbb R$. There is a point $e\in K$ between $t$ and $x$ such that $K$ has no point strictly between $e$ and $x$. -/)
  (proof := /-- The part of $K$ between $t$ and $x$ is compact. -/)
  (latexEnv := "lemma")]
private theorem exists_mem_uIcc_forall_uIoo {K : Set ℝ} (hK : IsClosed K) {t x : ℝ} (ht : t ∈ K) :
    ∃ e ∈ K, e ∈ uIcc t x ∧ ∀ r ∈ uIoo e x, r ∉ K := by
  have hc : IsCompact (K ∩ uIcc t x) := isCompact_uIcc.inter_left hK
  have hne : (K ∩ uIcc t x).Nonempty := ⟨t, ht, left_mem_uIcc⟩
  rcases le_total t x with h | h
  · rw [uIcc_of_le h] at hc hne ⊢
    obtain ⟨e, ⟨heK, he⟩, hmax⟩ := hc.exists_isGreatest hne
    refine ⟨e, heK, he, fun r hr hrK ↦ ?_⟩
    rw [uIoo_of_le he.2] at hr
    exact absurd (hmax ⟨hrK, he.1.trans hr.1.le, hr.2.le⟩) (not_le.2 hr.1)
  · rw [uIcc_of_ge h] at hc hne ⊢
    obtain ⟨e, ⟨heK, he⟩, hmin⟩ := hc.exists_isLeast hne
    refine ⟨e, heK, he, fun r hr hrK ↦ ?_⟩
    rw [uIoo_of_ge he.1] at hr
    exact absurd (hmin ⟨hrK, hr.1.le, hr.2.le.trans he.2⟩) (not_le.2 hr.2)

namespace IsShapeData

variable {V σ : ℂ → ℝ} {μ : Measure ℝ} {δ C : ℝ}

/-- The edge between a point `t` of the support and a point `x` of an interval outside the support. -/
@[blueprint "lem:shape-data-edge-gap"
  (title := /-- The edge of an interval outside the support -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $(a,b)$ be an interval that does not meet $\operatorname{supp}\mu$, $x\in(a,b)$ and $t\in\operatorname{supp}\mu$. There is $e\in\operatorname{supp}\mu$ between $t$ and $x$ with $V(e)=0$, without points of the support strictly between $e$ and $x$, with $\sigma(e)(x-e)<0$ and $\min(1,b-a)\le\frac{2C}\delta|\sigma(e)|^3$. -/)
  (proof := /-- Take $e$ from \cref{lem:first-point-closed}. Then $V(e)=0$ by \cref{lem:shape-data-continuous}. Apply \cref{lem:shape-data-short-gap} to a zero of $V$ at distance $\frac\delta2\min(1,b-a)$ from $e$, on the side of $x$. -/)
  (latexEnv := "lemma")]
private theorem exists_edge (h : IsShapeData V σ μ δ C) {a b x t : ℝ}
    (hab : ∀ r ∈ Ioo a b, r ∉ μ.support) (hx : x ∈ Ioo a b) (ht : t ∈ μ.support) :
    ∃ e ∈ μ.support, V e = 0 ∧ e ∈ uIcc t x ∧ (∀ r ∈ uIoo e x, r ∉ μ.support) ∧
      σ e * (x - e) < 0 ∧ min 1 (b - a) ≤ 2 * C / δ * |σ e| ^ 3 := by
  obtain ⟨e, he, hex, hfree⟩ := exists_mem_uIcc_forall_uIoo μ.isClosed_support (x := x) ht
  have hδ := h.delta_pos
  have hne : e ≠ x := fun h1 ↦ hab x hx (h1 ▸ he)
  have hv : V e = 0 := by
    have h1 : closure (uIoo e x) ⊆ {r : ℝ | V r = 0} :=
      closure_minimal (fun r hr ↦ h.eq_zero r (hfree r hr))
        (isClosed_eq h.continuous continuous_const)
    rw [closure_uIoo hne] at h1
    exact h1 left_mem_uIcc
  set m := min 1 (b - a)
  have hm : 0 < m := lt_min one_pos (by linarith [hx.1, hx.2])
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmb : m ≤ b - a := min_le_right _ _
  set s := m * δ / 2
  have hs : 0 < s := by positivity
  have hsδ : s ≤ δ := by
    have : m * δ ≤ 1 * δ := by gcongr
    simp only [s]; linarith
  have hsm : s < m := by
    have : m * δ ≤ m * 1 := by gcongr; exact h.delta_le_one
    simp only [s]; linarith
  have hconv {c : ℝ} (hc : |s| < C * c) : m ≤ 2 * C / δ * c := by
    rw [abs_of_pos hs] at hc
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    simp only [s] at hc
    linarith
  refine ⟨e, he, hv, hex, hfree, ?_⟩
  rcases hne.lt_or_gt with h1 | h1
  · have hea : e ≤ a := not_lt.1 fun h2 ↦ hab e ⟨h2, h1.trans hx.2⟩ he
    have hz : V (e + s) = 0 := by
      have h3 : e + s ∉ μ.support := by
        rcases lt_or_ge (e + s) x with h2 | h2
        · exact hfree _ (by rw [uIoo_of_le h1.le]; exact ⟨by linarith, h2⟩)
        · exact hab _ ⟨hx.1.trans_le h2, by linarith⟩
      exact_mod_cast h.eq_zero _ h3
    obtain ⟨h2, h3⟩ := h.sigma_mul_neg_and_abs_lt he hv hs.ne' (by rwa [abs_of_pos hs]) hz
    exact ⟨mul_neg_of_neg_of_pos (neg_of_mul_neg_left h2 hs.le) (by linarith), hconv h3⟩
  · have hea : b ≤ e := not_lt.1 fun h2 ↦ hab e ⟨hx.1.trans h1, h2⟩ he
    have hz : V (e + (-s : ℝ)) = 0 := by
      have h3 : e + -s ∉ μ.support := by
        rcases lt_or_ge x (e + -s) with h2 | h2
        · exact hfree _ (by rw [uIoo_of_ge h1.le]; exact ⟨h2, by linarith⟩)
        · exact hab _ ⟨by linarith, h2.trans_lt hx.2⟩
      exact_mod_cast h.eq_zero _ h3
    obtain ⟨h2, h3⟩ := h.sigma_mul_neg_and_abs_lt he hv (neg_ne_zero.2 hs.ne')
      (by rwa [abs_neg, abs_of_pos hs]) hz
    have h4 : 0 < σ e := by
      rw [mul_neg, neg_lt_zero] at h2
      exact (pos_iff_pos_of_mul_pos h2).2 hs
    exact ⟨mul_neg_of_pos_of_neg h4 (by linarith), hconv (by rwa [abs_neg] at h3)⟩

/-- The point of the support that is closest to a point above an interval outside the support. -/
@[blueprint "lem:shape-data-nearest"
  (title := /-- The nearest point of the support -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $(a,b)$ be an interval that does not meet $\operatorname{supp}\mu$, and $\operatorname{Re}z\in(a,b)$. There is a point $e$ of $\operatorname{supp}\mu$ at minimal distance from $z$ with $V(e)=0$ and $\min(1,b-a)\le\frac{2C}\delta|\sigma(e)|^3$. -/)
  (proof := /-- Apply \cref{lem:shape-data-edge-gap} to a point of the support at minimal distance. -/)
  (latexEnv := "lemma")]
private theorem exists_nearest (h : IsShapeData V σ μ δ C) {a b : ℝ} {z : ℂ}
    (hab : ∀ r ∈ Ioo a b, r ∉ μ.support) (hx : z.re ∈ Ioo a b) :
    ∃ e ∈ μ.support, V e = 0 ∧ ‖z - e‖ = Metric.infDist z (ofReal '' μ.support) ∧
      min 1 (b - a) ≤ 2 * C / δ * |σ e| ^ 3 := by
  have hc : IsCompact (ofReal '' μ.support) :=
    (isCompact_Icc.of_isClosed_subset μ.isClosed_support h.support_subset).image continuous_ofReal
  obtain ⟨_, ⟨t, ht, rfl⟩, hd⟩ := hc.exists_infDist_eq_dist (h.support_nonempty.image _) z
  obtain ⟨e, he, hv, hex, -, -, hq⟩ := h.exists_edge hab hx ht
  refine ⟨e, he, hv, le_antisymm ?_ ?_, hq⟩
  · rw [hd, dist_eq_norm]
    have h1 := sq_le_sq.2 (abs_sub_right_of_mem_uIcc hex)
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    linarith
  · rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem ⟨e, he, rfl⟩

/-- Pointwise bounds on the line, seen from a point above an interval outside the support. -/
@[blueprint "lem:shape-data-line-bounds"
  (title := /-- Bounds on the line seen from a gap -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $(a,b)$ be an interval that does not meet $\operatorname{supp}\mu$, $\operatorname{Re}z\in(a,b)$, $q>0$ and $q^3=\min(1,b-a)$. Then $V(t)\le\frac{2C^2}\delta q^{-1/2}|t-z|^{1/2}$ and $V(t)\le C|t-z|^{1/3}$ for all real $t$. -/)
  (proof := /-- Outside the support $V=0$. For $t$ in the support take $e$ from \cref{lem:shape-data-edge-gap}, so that $|t-e|\le|t-z|$. Use the upper bound at the edge $e$ with \cref{lem:edge-size-upper-near}, and the Hölder bound. -/)
  (latexEnv := "lemma")]
private theorem le_rpow_of_mem_gap (h : IsShapeData V σ μ δ C) {a b q : ℝ} {z : ℂ}
    (hab : ∀ r ∈ Ioo a b, r ∉ μ.support) (hx : z.re ∈ Ioo a b) (hq : 0 < q)
    (hq3 : q ^ 3 = min 1 (b - a)) (t : ℝ) :
    V t ≤ C * (2 * C / δ) * q ^ (-(1 / 2) : ℝ) * ‖(t : ℂ) - z‖ ^ (1 / 2 : ℝ) ∧
      V t ≤ C * ‖(t : ℂ) - z‖ ^ (3⁻¹ : ℝ) := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hδ := h.delta_pos
  have hδ1 := h.delta_le_one
  by_cases ht : t ∈ μ.support
  swap
  · rw [h.eq_zero t ht]
    exact ⟨by positivity, by positivity⟩
  obtain ⟨e, he, hv, hex, -, -, hσ⟩ := h.exists_edge hab hx ht
  have hte : |t - e| ≤ ‖(t : ℂ) - z‖ := by
    have h1 := abs_sub_left_of_mem_uIcc hex
    rw [abs_sub_comm t e]
    refine h1.trans ?_
    rw [abs_sub_comm]
    simpa using abs_re_le_norm ((t : ℂ) - z)
  have hK : δ⁻¹ ≤ 2 * C / δ := by
    rw [inv_eq_one_div]; gcongr; linarith
  constructor
  · suffices V t ≤ C * (2 * C / δ) * q ^ (-(1 / 2) : ℝ) * |t - e| ^ (1 / 2 : ℝ) from
      this.trans (by gcongr)
    rcases le_total |t - e| δ with h1 | h1
    · have hn : ‖((t - e : ℝ) : ℂ)‖ = |t - e| := norm_real _
      have h2 := (h.edge e he hv ((t - e : ℝ) : ℂ) (by simp) (hn.trans_le h1)).1
      rw [hn, ← ofReal_add, add_sub_cancel] at h2
      rw [← hq3] at hσ
      have h3 := edgeSize_le_mul_rpow hq (hK.trans' (one_le_inv₀ hδ |>.2 hδ1))
        (abs_nonneg (t - e)) hσ
      calc V t ≤ C * (2 * C / δ * (q ^ (-(1 / 2) : ℝ) * |t - e| ^ (1 / 2 : ℝ))) :=
            h2.trans (by gcongr)
        _ = _ := by ring
    · have h2 : δ ≤ |t - e| ^ (1 / 2 : ℝ) := by
        calc δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
          _ ≤ δ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num)
          _ ≤ _ := by gcongr
      have hq1 : q ≤ 1 := by
        refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) zero_le_one ?_
        rw [hq3, one_pow]; exact min_le_left _ _
      have h3 : 1 ≤ q ^ (-(1 / 2) : ℝ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hq hq1 (by norm_num)
      calc V t ≤ C * δ⁻¹ * 1 * δ := by
            rw [mul_one, inv_mul_cancel_right₀ hδ.ne']; exact h.le t (by simp)
        _ ≤ _ := by gcongr
  · have h1 := h.abs_sub_le t e (by simp) (by simp)
    rw [hv, sub_zero, ← ofReal_sub, norm_real, Real.norm_eq_abs] at h1
    exact ((le_abs_self _).trans h1).trans (by gcongr)

/-- Two bounds for the function above an interval outside the support. -/
@[blueprint "lem:shape-data-gap-powers"
  (title := /-- Two bounds above a gap -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $(a,b)$ be an interval that does not meet $\operatorname{supp}\mu$, $\operatorname{Im}z>0$, $\operatorname{Re}z\in(a,b)$, $q>0$ and $q^3=\min(1,b-a)$. Let $d$ be the distance of $z$ from $\operatorname{supp}\mu$. Then $d>0$, $V(z)^2qd\le(\frac{2C^3}\delta\operatorname{Im}z)^2$ and $V(z)^3d\le(C^3\operatorname{Im}z)^2$. -/)
  (proof := /-- Insert the bounds of \cref{lem:shape-data-line-bounds} in the bound for the Poisson integral, with $p=\frac12$ and $p=\frac13$. For the second bound use also $V(z)\le Cd^{1/3}$, which holds by \cref{lem:shape-data-nearest} and the Hölder bound. -/)
  (latexEnv := "lemma")]
private theorem sq_mul_le_and_pow_mul_le (h : IsShapeData V σ μ δ C) {a b q d : ℝ} {z : ℂ}
    (hz : 0 < z.im) (hab : ∀ r ∈ Ioo a b, r ∉ μ.support) (hx : z.re ∈ Ioo a b) (hq : 0 < q)
    (hq3 : q ^ 3 = min 1 (b - a)) (hd : d = Metric.infDist z (ofReal '' μ.support)) :
    0 < d ∧ V z ^ 2 * (q * d) ≤ (C * (C * (2 * C / δ)) * z.im) ^ 2 ∧
      V z ^ 3 * d ≤ (C ^ 3 * z.im) ^ 2 := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hδ := h.delta_pos
  have hV := h.nonneg z hz.le
  obtain ⟨e, he, hv, hed, -⟩ := h.exists_nearest hab hx
  rw [← hd] at hed
  have hd0 : 0 < d := by
    rw [← hed, norm_pos_iff]
    intro h1
    have h2 : z.im = 0 := by simpa using congrArg im h1
    exact hz.ne' h2
  have hdt (t : ℝ) (ht : V t ≠ 0) : d ≤ ‖(t : ℂ) - z‖ := by
    rw [hd, norm_sub_rev, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem ⟨t, not_not.1 fun h1 ↦ ht (h.eq_zero t h1), rfl⟩
  have hp := h.le_rpow_of_mem_gap hab hx hq hq3
  have h1 := h.poisson_le (1 / 2) _ d z hz (by norm_num) le_rfl (by positivity) hd0
    (fun t ↦ (hp t).1) hdt
  have h2 := h.poisson_le 3⁻¹ C d z hz (by norm_num) (by norm_num) hC0.le hd0
    (fun t ↦ (hp t).2) hdt
  have h3 : V z ≤ C * d ^ (3⁻¹ : ℝ) := by
    have := h.abs_sub_le z e hz.le (by simp)
    rw [hv, sub_zero, hed] at this
    exact (le_abs_self _).trans this
  have hqs : (q ^ (-(1 / 2) : ℝ)) ^ 2 = q⁻¹ := by
    rw [← Real.rpow_mul_natCast hq.le, ← Real.rpow_neg_one q]; norm_num
  have hds : (d ^ ((1 / 2 : ℝ) - 1)) ^ 2 = d⁻¹ := by
    rw [← Real.rpow_mul_natCast hd0.le, ← Real.rpow_neg_one d]; norm_num
  have hdt : d ^ (3⁻¹ : ℝ) * (d ^ ((3⁻¹ : ℝ) - 1)) ^ 2 = d⁻¹ := by
    rw [← Real.rpow_mul_natCast hd0.le, ← Real.rpow_add hd0, ← Real.rpow_neg_one d]; norm_num
  refine ⟨hd0, ?_, ?_⟩
  · calc V z ^ 2 * (q * d)
        ≤ (C * (C * (2 * C / δ) * q ^ (-(1 / 2) : ℝ) * (z.im * d ^ ((1 / 2 : ℝ) - 1)))) ^ 2 *
          (q * d) := by gcongr
      _ = (C * (C * (2 * C / δ)) * z.im) ^ 2 * ((q ^ (-(1 / 2) : ℝ)) ^ 2 * q) *
          ((d ^ ((1 / 2 : ℝ) - 1)) ^ 2 * d) := by ring
      _ = _ := by rw [hqs, hds, inv_mul_cancel₀ hq.ne', inv_mul_cancel₀ hd0.ne', mul_one, mul_one]
  · calc V z ^ 3 * d = V z * V z ^ 2 * d := by ring
      _ ≤ C * d ^ (3⁻¹ : ℝ) * (C * (C * (z.im * d ^ ((3⁻¹ : ℝ) - 1)))) ^ 2 * d := by gcongr
      _ = C ^ 5 * z.im ^ 2 * (d ^ (3⁻¹ : ℝ) * (d ^ ((3⁻¹ : ℝ) - 1)) ^ 2 * d) := by ring
      _ = C ^ 5 * z.im ^ 2 := by rw [hdt, inv_mul_cancel₀ hd0.ne', mul_one]
      _ ≤ C ^ 6 * z.im ^ 2 := by gcongr; norm_num
      _ = _ := by ring

/-- The size of the function above an interval outside the support. -/
@[blueprint "lem:shape-data-above-gap"
  (title := /-- The size above a gap -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $(a,b)$ be an interval that does not meet $\operatorname{supp}\mu$, $\operatorname{Im}z>0$, $\operatorname{Re}z\in(a,b)$, $q>0$ and $q^3=\min(1,b-a)$. With the distance $d$ of $z$ from $\operatorname{supp}\mu$ one has $V(z)\le(\frac{2C^3}\delta+C^3)\operatorname{Im}(z)((q+V(z))d)^{-1/2}$. -/)
  (proof := /-- Add the two bounds of \cref{lem:shape-data-gap-powers}. -/)
  (latexEnv := "lemma")]
private theorem le_div_sqrt (h : IsShapeData V σ μ δ C) {a b q : ℝ} {z : ℂ}
    (hz : 0 < z.im) (hab : ∀ r ∈ Ioo a b, r ∉ μ.support) (hx : z.re ∈ Ioo a b) (hq : 0 < q)
    (hq3 : q ^ 3 = min 1 (b - a)) :
    V z ≤ (C * (C * (2 * C / δ)) + C ^ 3) *
      (z.im / √((q + V z) * Metric.infDist z (ofReal '' μ.support))) := by
  obtain ⟨hd, h1, h2⟩ := h.sq_mul_le_and_pow_mul_le hz hab hx hq hq3 rfl
  have hC0 : 0 < C := by linarith [h.one_le]
  have hδ := h.delta_pos
  have hV := h.nonneg z hz.le
  set d := Metric.infDist z (ofReal '' μ.support)
  have hX : 0 < (q + V z) * d := by positivity
  rw [mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.2 hX)]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt hX.le]
  have h3 : 0 ≤ C * (C * (2 * C / δ)) * z.im * (C ^ 3 * z.im) := by positivity
  calc V z ^ 2 * ((q + V z) * d) = V z ^ 2 * (q * d) + V z ^ 3 * d := by ring
    _ ≤ (C * (C * (2 * C / δ)) * z.im) ^ 2 + (C ^ 3 * z.im) ^ 2 := add_le_add h1 h2
    _ ≤ (C * (C * (2 * C / δ)) * z.im) ^ 2 + (C ^ 3 * z.im) ^ 2 +
        2 * (C * (C * (2 * C / δ)) * z.im * (C ^ 3 * z.im)) := by linarith
    _ = _ := by ring

/-- Comparison of cubes. -/
@[blueprint "lem:cube-comparison"
  (title := /-- Comparison of cubes -/)
  (statement := /-- If $K\ge1$, $s\ge0$ and $q^3\le Ks^3$, then $q\le Ks$. -/)
  (proof := /-- $K\le K^3$. -/)
  (latexEnv := "lemma")]
private theorem le_mul_of_cube_le {q s K : ℝ} (hK : 1 ≤ K) (hs : 0 ≤ s) (h : q ^ 3 ≤ K * s ^ 3) :
    q ≤ K * s := by
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) (h.trans ?_)
  rw [mul_pow]
  gcongr
  exact le_self_pow₀ hK (by norm_num)

/-- The lower bound for the three sizes above an interval outside the support. -/
@[blueprint "lem:shape-data-lower-in-gap"
  (title := /-- The lower bound above a gap -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $(a,b)$ be an interval that does not meet $\operatorname{supp}\mu$, $\operatorname{Im}z>0$, $\operatorname{Re}z\in(a,b)$, $q>0$ and $q^3=\min(1,b-a)$. Then $q\le D|\sigma(z)|$ or $q\le D(\operatorname{Im}z/V(z))^{1/2}$, where $D$ depends only on $C$ and $\delta$. -/)
  (proof := /-- Take the nearest point $e$ of \cref{lem:shape-data-nearest} and $d=|z-e|$. Then $q\le\frac{2C}\delta|\sigma(e)|$ by \cref{lem:cube-comparison}. If $d^{1/3}\le cq$ use the Hölder bound for $\sigma$ at $e$. Otherwise use the first bound of \cref{lem:shape-data-gap-powers}. -/)
  (latexEnv := "lemma")]
private theorem le_of_mem_gap (h : IsShapeData V σ μ δ C) {a b q : ℝ} {z : ℂ}
    (hz : 0 < z.im) (hab : ∀ r ∈ Ioo a b, r ∉ μ.support) (hx : z.re ∈ Ioo a b) (hq : 0 < q)
    (hq3 : q ^ 3 = min 1 (b - a)) :
    q ≤ 2 * (2 * C / δ) * |σ z| ∨
      q ≤ (2 * C * (2 * C / δ)) ^ 2 * (C * (C * (2 * C / δ))) * √(z.im / V z) := by
  obtain ⟨hd0, h1, -⟩ := h.sq_mul_le_and_pow_mul_le hz hab hx hq hq3 rfl
  obtain ⟨e, he, hv, hed, hσ⟩ := h.exists_nearest hab hx
  set d := Metric.infDist z (ofReal '' μ.support)
  have hC := h.one_le
  have hδ := h.delta_pos
  have hC0 : 0 < C := by linarith
  have hV := h.pos z hz
  have hK : 1 ≤ 2 * C / δ := by rw [one_le_div₀ hδ]; linarith [h.delta_le_one]
  set K := 2 * C / δ
  have hE : 1 ≤ C * (C * K) := one_le_mul_of_one_le_of_one_le hC
    (one_le_mul_of_one_le_of_one_le hC hK)
  set E := C * (C * K)
  have hN : 1 ≤ 2 * C * K := one_le_mul_of_one_le_of_one_le (by linarith) hK
  set N := 2 * C * K with hNdef
  have hN0 : 0 < N := by linarith
  set r := d ^ (3⁻¹ : ℝ)
  have hr : 0 ≤ r := by positivity
  have hr3 : r ^ 3 = d := rpow_inv_three_pow hd0.le
  have hq1 : q ≤ 1 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) zero_le_one ?_
    rw [hq3, one_pow]; exact min_le_left _ _
  rw [← hq3] at hσ
  have hσ' := le_mul_of_cube_le hK (abs_nonneg _) hσ
  rcases le_or_gt (N * r) q with h2 | h2
  · refine .inl ?_
    have h3 : r ≤ 1 := (le_mul_of_one_le_left hr hN).trans (h2.trans hq1)
    have h4 := h.abs_sigma_sub_le e he z hz.le (by rw [hed, ← hr3]; exact pow_le_one₀ hr h3)
    rw [hed, abs_sub_comm] at h4
    change _ ≤ C * r at h4
    have h5 := (abs_sub_abs_le_abs_sub (σ e) (σ z)).trans h4
    have h6 : 2 * K * |σ e| ≤ 2 * K * (|σ z| + C * r) := by gcongr; linarith
    linarith [show 2 * K * (|σ z| + C * r) = 2 * K * |σ z| + N * r by rw [hNdef]; ring]
  · refine .inr ?_
    have h3 : q ^ 3 ≤ N ^ 3 * d := by rw [← hr3, ← mul_pow]; gcongr
    have h4 : q ^ 2 * V z ≤ N ^ 2 * E * z.im := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      calc (q ^ 2 * V z) ^ 2 = q ^ 3 * (V z ^ 2 * q) := by ring
        _ ≤ N ^ 3 * d * (V z ^ 2 * q) := by gcongr
        _ = N ^ 3 * (V z ^ 2 * (q * d)) := by ring
        _ ≤ N ^ 4 * (E * z.im) ^ 2 := by gcongr; norm_num
        _ = _ := by ring
    have h5 : 1 ≤ N ^ 2 * E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN) hE
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc q ^ 2 ≤ N ^ 2 * E * z.im / V z := (le_div_iff₀ hV).2 h4
      _ = N ^ 2 * E * (z.im / V z) := mul_div_assoc _ _ _
      _ ≤ (N ^ 2 * E) ^ 2 * (z.im / V z) := by gcongr; exact le_self_pow₀ h5 two_ne_zero

/-- The lower bound for the three sizes on the side of an edge where the density is positive. -/
@[blueprint "lem:shape-data-lower-at-edge"
  (title := /-- The lower bound next to an edge -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $\operatorname{Im}z>0$, $e\in\operatorname{supp}\mu$, $V(e)=0$, $\sigma(e)(\operatorname{Re}z-e)\ge0$, $|\operatorname{Re}z-e|\le\frac\delta2$, $q\le1$ and $q^3\le\frac{2C}\delta|\sigma(e)|^3$. Then $q\le D|\sigma(z)|$, $q\le D(\operatorname{Im}z/V(z))^{1/2}$ or $q\le DV(z)$, where $D$ depends only on $C$ and $\delta$. -/)
  (proof := /-- If $\operatorname{Im}z>\frac\delta2$ use $V(z)\le C$. Otherwise $q\le\frac{2C}\delta|\sigma(e)|$ by \cref{lem:cube-comparison}. If $2C|z-e|^{1/3}\le|\sigma(e)|$ use the Hölder bound for $\sigma$, and if not, the lower bound at an edge with \cref{lem:edge-size-lower-far}. -/)
  (latexEnv := "lemma")]
private theorem le_of_side (h : IsShapeData V σ μ δ C) {e q : ℝ} {z : ℂ}
    (hz : 0 < z.im) (he : e ∈ μ.support) (hv : V e = 0) (hx : 0 ≤ σ e * (z.re - e))
    (hxe : |z.re - e| ≤ δ / 2) (hq1 : q ≤ 1) (hσ : q ^ 3 ≤ 2 * C / δ * |σ e| ^ 3) :
    q ≤ 2 * (2 * C / δ) * |σ z| ∨ q ≤ 2 * C / δ * √(z.im / V z) ∨
      q ≤ 2 * C / δ * (8 * C ^ 3) * V z := by
  have hC := h.one_le
  have hδ := h.delta_pos
  have hC0 : 0 < C := by linarith
  have hV := h.pos z hz
  have hK : 1 ≤ 2 * C / δ := by rw [one_le_div₀ hδ]; linarith [h.delta_le_one]
  rcases lt_or_ge (δ / 2) z.im with h1 | h1
  · refine .inr (.inl (hq1.trans ?_))
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow]
    calc (1 : ℝ) ≤ 2 * C / δ := hK
      _ = (2 * C / δ) ^ 2 * (δ / 2 / C) := by field_simp
      _ ≤ _ := by gcongr; exact h.le z hz.le
  set K := 2 * C / δ
  have hσ' := le_mul_of_cube_le hK (abs_nonneg _) hσ
  have hzw : (e : ℂ) + (z - e) = z := by ring
  have hw : ‖z - e‖ ≤ δ := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero, abs_of_pos hz]
    linarith
  have h2 := h.edge e he hv (z - e) (by simpa using hz.le) hw
  rw [hzw] at h2
  have h3 := h2.2 (.inl (by simpa using hx))
  set s := ‖z - e‖ ^ (3⁻¹ : ℝ)
  have hs : 0 ≤ s := by positivity
  have hs3 : s ^ 3 = ‖z - e‖ := rpow_inv_three_pow (norm_nonneg _)
  rcases le_total (2 * C * s) |σ e| with h4 | h4
  · refine .inl ?_
    have h5 := h.abs_sigma_sub_le e he z hz.le (hw.trans h.delta_le_one)
    rw [abs_sub_comm] at h5
    change _ ≤ C * s at h5
    have h6 := (abs_sub_abs_le_abs_sub (σ e) (σ z)).trans h5
    calc q ≤ K * |σ e| := hσ'
      _ ≤ K * (2 * |σ z|) := by gcongr; linarith
      _ = _ := by ring
  · refine .inr (.inr (hσ'.trans ?_))
    have h5 := mul_le_edgeSize (Δ := |σ e| ^ 3) (k := (2 * C)⁻¹) (by positivity) hs (by positivity)
      (inv_le_one_of_one_le₀ (by linarith)) (by
        rw [← mul_pow]
        gcongr
        rwa [inv_mul_le_iff₀ (by positivity)])
    rw [hs3] at h5
    have h6 : (2 * C)⁻¹ / 2 * s ≤ C * V z :=
      h5.trans (by rwa [inv_mul_le_iff₀ hC0] at h3)
    rw [mul_assoc]
    gcongr
    calc |σ e| ≤ 2 * C * s := h4
      _ = 8 * C ^ 2 * ((2 * C)⁻¹ / 2 * s) := by field_simp; ring
      _ ≤ 8 * C ^ 2 * (C * V z) := by gcongr
      _ = _ := by ring

/-- An interval outside the support and a point near it: either the point is in an interval outside the
support that is at least as long, or it is next to an edge, on the side where the density is positive. -/
@[blueprint "lem:shape-data-near-gap"
  (title := /-- Points near a gap -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $(a,b)$ be an interval that does not meet $\operatorname{supp}\mu$, $a<b$ and $a-\frac\delta2\le x\le b+\frac\delta2$. Either $x$ is in an interval $(a^\prime,b^\prime)$ outside the support with $\min(1,b-a)\le\min(1,b^\prime-a^\prime)$, or there is $e\in\operatorname{supp}\mu$ with $V(e)=0$, $\sigma(e)(x-e)\ge0$, $|x-e|\le\frac\delta2$ and $\min(1,b-a)\le\frac{2C}\delta|\sigma(e)|^3$. -/)
  (proof := /-- If $x\le a$ and the support has a point in $(-\infty,a]$, take $e$ from \cref{lem:shape-data-edge-gap} for the centre of $(a,b)$ and distinguish $x\le e$ and $x>e$. If there is no such point, the interval can be extended to the left. The case $x\ge b$ is similar. -/)
  (latexEnv := "lemma")]
private theorem mem_or_side (h : IsShapeData V σ μ δ C) {a b x : ℝ} (hlt : a < b)
    (hab : ∀ r ∈ Ioo a b, r ∉ μ.support) (hxa : a - δ / 2 ≤ x) (hxb : x ≤ b + δ / 2) :
    (∃ a' b', x ∈ Ioo a' b' ∧ (∀ r ∈ Ioo a' b', r ∉ μ.support) ∧
      min 1 (b - a) ≤ min 1 (b' - a')) ∨
    ∃ e ∈ μ.support, V e = 0 ∧ 0 ≤ σ e * (x - e) ∧ |x - e| ≤ δ / 2 ∧
      min 1 (b - a) ≤ 2 * C / δ * |σ e| ^ 3 := by
  have hy : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  rcases le_or_gt x a with h1 | h1
  · by_cases ht : ∃ t ∈ μ.support, t ≤ a
    · obtain ⟨t, ht, hta⟩ := ht
      obtain ⟨e, he, hv, hex, hfree, hs, hq⟩ := h.exists_edge hab hy ht
      rw [uIcc_of_le (hta.trans hy.1.le)] at hex
      rw [uIoo_of_le hex.2] at hfree
      have hea : e ≤ a := not_lt.1 fun h2 ↦ hab e ⟨h2, hex.2.trans_lt hy.2⟩ he
      rcases le_or_gt x e with h2 | h2
      · refine .inr ⟨e, he, hv, ?_, ?_, hq⟩
        · exact mul_nonneg_of_nonpos_of_nonpos (neg_of_mul_neg_left hs (by linarith [hy.1])).le
            (by linarith)
        · rw [abs_le]; constructor <;> linarith
      · refine .inl ⟨e, b, ⟨h2, by linarith⟩, fun r hr ↦ ?_, min_le_min le_rfl (by linarith)⟩
        rcases lt_or_ge r ((a + b) / 2) with h3 | h3
        · exact hfree r ⟨hr.1, h3⟩
        · exact hab r ⟨by linarith [hy.1], hr.2⟩
    · push Not at ht
      refine .inl ⟨x - 1, b, ⟨by linarith, by linarith⟩, fun r hr hrs ↦ ?_, ?_⟩
      · exact hab r ⟨ht r hrs, hr.2⟩ hrs
      · exact (min_le_left _ _).trans (le_min le_rfl (by linarith))
  rcases le_or_gt b x with h1' | h1'
  · by_cases ht : ∃ t ∈ μ.support, b ≤ t
    · obtain ⟨t, ht, hta⟩ := ht
      obtain ⟨e, he, hv, hex, hfree, hs, hq⟩ := h.exists_edge hab hy ht
      rw [uIcc_of_ge (hy.2.le.trans hta)] at hex
      rw [uIoo_of_ge hex.1] at hfree
      have hea : b ≤ e := not_lt.1 fun h2 ↦ hab e ⟨hy.1.trans_le hex.1, h2⟩ he
      rcases le_or_gt e x with h2 | h2
      · refine .inr ⟨e, he, hv, ?_, ?_, hq⟩
        · exact mul_nonneg (pos_of_mul_neg_left hs (by linarith [hy.2])).le (by linarith)
        · rw [abs_le]; constructor <;> linarith
      · refine .inl ⟨a, e, ⟨h1, h2⟩, fun r hr ↦ ?_, min_le_min le_rfl (by linarith)⟩
        rcases lt_or_ge ((a + b) / 2) r with h3 | h3
        · exact hfree r ⟨h3, hr.2⟩
        · exact hab r ⟨hr.1, by linarith [hy.2]⟩
    · push Not at ht
      refine .inl ⟨a, x + 1, ⟨by linarith, by linarith⟩, fun r hr hrs ↦ ?_, ?_⟩
      · exact hab r ⟨hr.1, ht r hrs⟩ hrs
      · exact (min_le_left _ _).trans (le_min le_rfl (by linarith))
  exact .inl ⟨a, b, ⟨h1, h1'⟩, hab, le_rfl⟩

/-- The lower bound near an interval outside the support. -/
@[blueprint "lem:shape-data-near-gap-lower"
  (title := /-- The lower bound near a gap -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $(a,b)$ be an interval that does not meet $\operatorname{supp}\mu$, $a<b$, $\operatorname{Im}z>0$ and $a-\frac\delta2\le\operatorname{Re}z\le b+\frac\delta2$. Then $\min(1,b-a)^{1/3}\le D((\operatorname{Im}z/V(z))^{1/2}+V(z)+|\sigma(z)|)$, where $D$ depends only on $C$ and $\delta$. -/)
  (proof := /-- Use \cref{lem:shape-data-lower-in-gap,lem:shape-data-lower-at-edge} in the two cases of \cref{lem:shape-data-near-gap}. -/)
  (latexEnv := "lemma")]
private theorem min_rpow_le (h : IsShapeData V σ μ δ C) {a b : ℝ} {z : ℂ} (hz : 0 < z.im)
    (hlt : a < b) (hab : ∀ r ∈ Ioo a b, r ∉ μ.support) (hxa : a - δ / 2 ≤ z.re)
    (hxb : z.re ≤ b + δ / 2) {D : ℝ} (hD1 : 2 * (2 * C / δ) ≤ D)
    (hD2 : (2 * C * (2 * C / δ)) ^ 2 * (C * (C * (2 * C / δ))) ≤ D)
    (hD3 : 2 * C / δ * (8 * C ^ 3) ≤ D) :
    min 1 (b - a) ^ (3⁻¹ : ℝ) ≤ D * (√(z.im / V z) + V z + |σ z|) := by
  have hδ := h.delta_pos
  have hC0 : 0 < C := by linarith [h.one_le]
  have hV := (h.pos z hz).le
  have hK : 0 < 2 * C / δ := by positivity
  have hfin {c y : ℝ} (hc : c ≤ D) (hy : 0 ≤ y) (hy1 : y ≤ √(z.im / V z) + V z + |σ z|) :
      c * y ≤ D * (√(z.im / V z) + V z + |σ z|) :=
    mul_le_mul hc hy1 hy (by linarith)
  have hs := Real.sqrt_nonneg (z.im / V z)
  have hσ := abs_nonneg (σ z)
  have hm : 0 < min 1 (b - a) := lt_min one_pos (by linarith)
  rcases h.mem_or_side hlt hab hxa hxb with ⟨a', b', hx, hab', hle⟩ | ⟨e, he, hv, hx, hxe, hle⟩
  · have hm' := hm.trans_le hle
    refine (Real.rpow_le_rpow hm.le hle (by norm_num)).trans ?_
    rcases h.le_of_mem_gap hz hab' hx (Real.rpow_pos_of_pos hm' _)
      (rpow_inv_three_pow hm'.le) with h1 | h1
    · exact h1.trans (hfin hD1 hσ (by linarith))
    · exact h1.trans (hfin hD2 hs (by linarith))
  · rcases h.le_of_side hz he hv hx hxe (Real.rpow_le_one hm.le (min_le_left _ _) (by norm_num))
      ((rpow_inv_three_pow hm.le).trans_le hle) with h1 | h1 | h1
    · exact h1.trans (hfin hD1 hσ (by linarith))
    · exact h1.trans (hfin (by linarith) hs (by linarith))
    · exact h1.trans (hfin hD3 hV (by linarith))

end IsShapeData

/-- **The solution above a gap.** Let `(a', b')` be an interval outside the support of the density of
states and `q = min 1 (b' - a') ^ (1/3)`. Above the interval the average `v` of the imaginary part is at
most a multiple of `Im z / √((q + v) d)`, where `d > 0` is the distance of `z` from the support. -/
@[blueprint "thm:solution-above-gap"
  (title := /-- The solution above a gap -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $D\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let the interval $(a',b')$ not meet the support $K$ of the density of states, \cref{def:density-of-states}, and let $q=\min(1,b'-a')^{1/3}$. If $\operatorname{Im}z>0$ and $a'<\operatorname{Re}z<b'$, then $v=\int\operatorname{Im}m(z)\,d\pi$ satisfies $v\le D\operatorname{Im}z\,\bigl((q+v)\operatorname{dist}(z,K)\bigr)^{-1/2}$. -/)
  (proof := /-- By \cref{thm:shape-data-exists} the properties of \cref{def:shape-data} hold, so this is \cref{lem:shape-data-above-gap}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_integral_im_le_of_mem_gap (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ (a' b' : ℝ) (z : ℂ), (∀ t ∈ Ioo a' b',
          t ∉ (densityOfStates (profileKernel π S) a π).support) → 0 < z.im → z.re ∈ Ioo a' b' →
        ∫ x, (solution (profileKernel π S) a z x).im ∂π ≤
          D * (z.im / √((min 1 (b' - a') ^ (3⁻¹ : ℝ) +
              ∫ x, (solution (profileKernel π S) a z x).im ∂π) *
            Metric.infDist z (ofReal '' (densityOfStates (profileKernel π S) a π).support))) := by
  obtain ⟨δ, C, -, -, hd⟩ := exists_forall_isShapeData.{u} M A Φ ρ L
  refine ⟨max 1 (C * (C * (2 * C / δ)) + C ^ 3), le_max_left _ _, ?_⟩
  intro X _ π _ S a hQ a' b' z hab hz hx
  have := hQ.isProfile.isFiniteKernel
  have hm : 0 < min 1 (b' - a') := lt_min one_pos (by linarith [hx.1, hx.2])
  have h1 := (hd hQ).le_div_sqrt hz hab hx
    (q := min 1 (b' - a') ^ (3⁻¹ : ℝ)) (by positivity)
    (rpow_inv_three_pow hm.le)
  rw [extendedSolution_of_im_pos hQ.measurable hz] at h1
  exact h1.trans (by gcongr; exact le_max_right _ _)

/-- **Lower bound near a gap.** Let `(a', b')` be an interval outside the support of the density of
states. If `Re z` is in this interval or at distance at most `δ` from it, then `min 1 (b' - a') ^ (1/3)`
is at most a multiple of `√(Im z / v) + v + |σ (z)|`, where `v` is the average of the imaginary part of the
solution at `z` and `σ` is `QVE.shapeSigma`. -/
@[blueprint "thm:lower-bound-near-gap"
  (title := /-- Lower bound near a gap -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there are $\delta>0$ and $D\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $a'<b'$ and let $(a',b')$ not meet the support of the density of states, \cref{def:density-of-states}. If $\operatorname{Im}z>0$ and $a'-\delta\le\operatorname{Re}z\le b'+\delta$, then with $v=\int\operatorname{Im}m(z)\,d\pi$ and $\sigma$ of \cref{def:shape-sigma}, $\min(1,b'-a')^{1/3}\le D\bigl((\operatorname{Im}z/v)^{1/2}+v+|\sigma(z)|\bigr)$. -/)
  (proof := /-- By \cref{thm:shape-data-exists} the properties of \cref{def:shape-data} hold, so this is \cref{lem:shape-data-near-gap-lower}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_min_rpow_le (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ (a' b' : ℝ) (z : ℂ), a' < b' → (∀ t ∈ Ioo a' b',
          t ∉ (densityOfStates (profileKernel π S) a π).support) → 0 < z.im →
        a' - δ ≤ z.re → z.re ≤ b' + δ →
        min 1 (b' - a') ^ (3⁻¹ : ℝ) ≤
          D * (√(z.im / ∫ x, (solution (profileKernel π S) a z x).im ∂π) +
            ∫ x, (solution (profileKernel π S) a z x).im ∂π + |shapeSigma π S a z|) := by
  obtain ⟨δ, C, hδ, hC, hd⟩ := exists_forall_isShapeData.{u} M A Φ ρ L
  have hC0 : 0 < C := by linarith
  have h1 : 0 ≤ 2 * (2 * C / δ) := by positivity
  have h2 : 0 ≤ (2 * C * (2 * C / δ)) ^ 2 * (C * (C * (2 * C / δ))) := by positivity
  have h3 : 0 ≤ 2 * C / δ * (8 * C ^ 3) := by positivity
  refine ⟨δ / 2, 1 + 2 * (2 * C / δ) + (2 * C * (2 * C / δ)) ^ 2 * (C * (C * (2 * C / δ))) +
    2 * C / δ * (8 * C ^ 3), by positivity, by linarith, ?_⟩
  intro X _ π _ S a hQ a' b' z hlt hab hz hxa hxb
  have := hQ.isProfile.isFiniteKernel
  have h4 := (hd hQ).min_rpow_le hz hlt hab hxa hxb (D := 1 + 2 * (2 * C / δ) +
    (2 * C * (2 * C / δ)) ^ 2 * (C * (C * (2 * C / δ))) + 2 * C / δ * (8 * C ^ 3))
    (by linarith) (by linarith) (by linarith)
  rwa [extendedSolution_of_im_pos hQ.measurable hz] at h4

/-- **The length of a short gap.** Let the density vanish at two points `s < t` of the support at distance at
most `δ`. Then `σ (s) < 0 < σ (t)`, and `t - s` is comparable to `|σ (s)|³` and to `|σ (t)|³`. The density
is not assumed to vanish between the two points. -/
@[blueprint "thm:gap-length"
  (title := /-- The length of a short gap -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there are $\delta>0$ and $D\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $V(z)=\int\operatorname{Im}\hat m(z)\,d\pi$, \cref{def:qve-extended-solution}. Let $s<t\le s+\delta$ be points of the support of the density of states, \cref{def:density-of-states}, with $V(s)=V(t)=0$. Then $\sigma(s)<0<\sigma(t)$ for $\sigma$ of \cref{def:shape-sigma}, $t-s\le D|\sigma(s)|^3$, $t-s\le D|\sigma(t)|^3$ and $|\sigma(s)|+|\sigma(t)|\le D(t-s)^{1/3}$. -/)
  (proof := /-- Use the properties of \cref{def:shape-data}, which hold by \cref{thm:shape-data-exists}. The signs and the first two bounds are \cref{lem:shape-data-short-gap} at $s$ and at $t$. Because of the signs, $|\sigma(s)|+|\sigma(t)|=\sigma(t)-\sigma(s)$, which is at most $C(t-s)^{1/3}$ by Hölder continuity. -/)
  (latexEnv := "theorem")]
theorem exists_forall_gap_length_comparable (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ s t : ℝ, s < t → t - s ≤ δ → s ∈ (densityOfStates (profileKernel π S) a π).support →
        t ∈ (densityOfStates (profileKernel π S) a π).support →
        ∫ x, (extendedSolution (profileKernel π S) a s x).im ∂π = 0 →
        ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π = 0 →
        shapeSigma π S a s < 0 ∧ 0 < shapeSigma π S a t ∧
          t - s ≤ D * |shapeSigma π S a s| ^ 3 ∧ t - s ≤ D * |shapeSigma π S a t| ^ 3 ∧
          |shapeSigma π S a s| + |shapeSigma π S a t| ≤ D * (t - s) ^ (3⁻¹ : ℝ) := by
  obtain ⟨δ, C, hδ, hC, hd⟩ := exists_forall_isShapeData.{u} M A Φ ρ L
  refine ⟨δ, C, hδ, hC, fun {X _ π _ S a} hQ s t hst htδ hs ht hvs hvt ↦ ?_⟩
  have h := hd hQ
  have hpos : 0 < t - s := sub_pos.2 hst
  have hts : |t - s| = t - s := abs_of_pos hpos
  have hst' : |s - t| = t - s := by rw [abs_sub_comm, hts]
  obtain ⟨h1, h2⟩ := h.sigma_mul_neg_and_abs_lt hs hvs hpos.ne' (hts.trans_le htδ)
    (by rw [← ofReal_add, add_sub_cancel]; exact hvt)
  obtain ⟨h3, h4⟩ := h.sigma_mul_neg_and_abs_lt ht hvt (sub_neg.2 hst).ne (hst'.trans_le htδ)
    (by rw [← ofReal_add, add_sub_cancel]; exact hvs)
  have hσs : shapeSigma π S a s < 0 := neg_of_mul_neg_left h1 hpos.le
  have hσt : 0 < shapeSigma π S a t := pos_of_mul_neg_left h3 (sub_neg.2 hst).le
  have hn : ‖(t : ℂ) - s‖ = t - s := by rw [← ofReal_sub, norm_real, Real.norm_eq_abs, hts]
  have h5 := h.abs_sigma_sub_le s hs t (by simp) (hn.trans_le (htδ.trans h.delta_le_one))
  rw [hn] at h5
  refine ⟨hσs, hσt, (hts.symm.trans_lt h2).le, (hst'.symm.trans_lt h4).le, ?_⟩
  rw [abs_of_neg hσs, abs_of_pos hσt]
  linarith [le_abs_self (shapeSigma π S a t - shapeSigma π S a s)]

end QVE

end

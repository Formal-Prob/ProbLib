/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.EdgeSize
public import ProbLib.QVE.Cubic.Regularity

import Architect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import ProbLib.Analysis.Cubic.CubeRoot
import ProbLib.QVE.Shape.Zeros

/-!
# The mass of short intervals

Let `V` be the average of the imaginary part of the extended solution on the line and `σ` the
coefficient of the quadratic term. If the interval between `t` and `t + s` is contained in the
support of the density of states and is short, then its mass is at least a multiple of
`|s| (V(t) + Ψ(|s|))`, where `Ψ` is the function `CubicEquation.edgeSize` for `|σ(t)|³`. The point
`t` is arbitrary: it can be an edge, a cusp, a small minimum, or any other point, and `V(t)` does
not have to be small. The interval can be on both sides of `t`.

The hypothesis that the interval is contained in the support cannot be omitted, since there can be a gap
close to `t`.

## Main statements

* `QVE.exists_forall_le_measureReal_uIcc`: the mass of an interval in the support.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Chapter 9. The proof is different from the one in the paper.
-/

public section

open CubicEquation MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal

namespace QVE

universe u

namespace IsShapeData

variable {V σ : ℂ → ℝ} {μ : Measure ℝ} {δ C : ℝ}

/-- The mass from a lower bound on a part of the interval. -/
@[blueprint "lem:shape-data-part-mass"
  (title := /-- The mass from a part of the interval -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $\mu$ be finite, $b\ge0$, $0\le p\le q\le1$, and let $V(t+rs)\ge b$ for $p\le r\le q$. Then the mass of the interval between $t$ and $t+s$ is at least $C^{-1}b(q-p)|s|$. -/)
  (proof := /-- Apply the bound for the measure of an interval to the part between $t+ps$ and $t+qs$. -/)
  (latexEnv := "lemma")]
private theorem le_measureReal_part (h : IsShapeData V σ μ δ C) [IsFiniteMeasure μ]
    {t s b p q : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hV : ∀ r ∈ Icc p q, b ≤ V (t + r * s : ℝ)) :
    C⁻¹ * (b * ((q - p) * |s|)) ≤ μ.real (uIcc t (t + s)) := by
  have hm {c d : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ uIcc t (t + s)) (hl : d - c = (q - p) * |s|)
      (hV' : ∀ r ∈ Icc c d, b ≤ V r) : C⁻¹ * (b * ((q - p) * |s|)) ≤ μ.real (uIcc t (t + s)) := by
    rw [← hl]
    exact (h.le_measureReal c d b hcd hb hV').trans (measureReal_mono hsub)
  have hmem {x : ℝ} (hs : s ≠ 0) (h1 : p ≤ (x - t) / s) (h2 : (x - t) / s ≤ q) : b ≤ V x := by
    have := hV _ ⟨h1, h2⟩
    rwa [div_mul_cancel₀ _ hs, add_sub_cancel] at this
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · refine hm (c := t + q * s) (d := t + p * s) (by nlinarith) ?_
      (by rw [abs_of_neg hs]; ring) fun r hr ↦ hmem hs.ne ?_ ?_
    · rw [uIcc_of_ge (by linarith)]
      exact Icc_subset_Icc (by nlinarith) (by nlinarith)
    · rw [le_div_iff_of_neg hs]; linarith [hr.2]
    · rw [div_le_iff_of_neg hs]; linarith [hr.1]
  · simp
  · refine hm (c := t + p * s) (d := t + q * s) (by nlinarith) ?_
      (by rw [abs_of_pos hs]; ring) fun r hr ↦ hmem hs.ne' ?_ ?_
    · rw [uIcc_of_le (by linarith)]
      exact Icc_subset_Icc (by nlinarith) (by nlinarith)
    · rw [le_div_iff₀ hs]; linarith [hr.1]
    · rw [div_le_iff₀ hs]; linarith [hr.2]

/-- The mass if the function is at least a multiple of `V t` on a part of the interval next to `t`, and
the edge size is at most a multiple of `V t`. -/
@[blueprint "lem:shape-data-inner-mass"
  (title := /-- The mass from the part next to the base point -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $\mu$ be finite, $v=V(t)$, $0\le\kappa$, $0\le\vartheta\le1$, $V(t+rs)\ge\kappa v$ for $0\le r\le\vartheta$, and $\Psi\le Pv$. If $C(1+P)\le D\kappa\vartheta$, then the mass of the interval between $t$ and $t+s$ is at least $D^{-1}|s|(v+\Psi)$. -/)
  (proof := /-- By \cref{lem:shape-data-part-mass} the mass is at least $C^{-1}\kappa v\vartheta|s|$. -/)
  (latexEnv := "lemma")]
private theorem le_measureReal_inner (h : IsShapeData V σ μ δ C) [IsFiniteMeasure μ]
    {t s κ ϑ P D E : ℝ} (hκ : 0 ≤ κ) (hϑ : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (hD : 0 < D) (hE : E ≤ P * V t)
    (hP : C * (1 + P) ≤ D * (κ * ϑ)) (hV : ∀ r ∈ Icc 0 ϑ, κ * V t ≤ V (t + r * s : ℝ)) :
    D⁻¹ * (|s| * (V t + E)) ≤ μ.real (uIcc t (t + s)) := by
  have hC0 : 0 < C := by linarith [h.one_le]
  have hv := h.nonneg t (by simp)
  refine le_trans ?_ (h.le_measureReal_part (mul_nonneg hκ hv) le_rfl hϑ hϑ1 hV)
  have hs := abs_nonneg s
  rw [inv_mul_le_iff₀ hD, sub_zero]
  calc |s| * (V t + E) ≤ |s| * (V t + P * V t) := by gcongr
    _ = C⁻¹ * (C * (1 + P)) * (|s| * V t) := by field_simp
    _ ≤ C⁻¹ * (D * (κ * ϑ)) * (|s| * V t) := by gcongr
    _ = _ := by ring

/-- The mass from the outer half of the interval. -/
@[blueprint "lem:shape-data-outer-mass"
  (title := /-- The mass from the outer half -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $\mu$ be finite, $t\in\operatorname{supp}\mu$, $V(t)\le\delta$, $|s|\le\delta$, and $\sigma(t)s\ge0$ or $2C|\sigma(t)|^3\le|s|$. Then the mass of the interval between $t$ and $t+s$ is at least $(4C^2)^{-1}|s|(V(t)+\Psi(|s|))$, with $\Psi$ of \cref{def:edge-size} for $\Delta=|\sigma(t)|^3$. -/)
  (proof := /-- On the outer half $V\ge C^{-1}(V(t)+\frac12\Psi(|s|))$ by \cref{lem:edge-size-half,lem:edge-size-pow}. Use \cref{lem:shape-data-part-mass}. -/)
  (latexEnv := "lemma")]
private theorem le_measureReal_outer (h : IsShapeData V σ μ δ C) [IsFiniteMeasure μ] {t s : ℝ}
    (ht : t ∈ μ.support) (hv : V t ≤ δ) (hs : |s| ≤ δ)
    (hσ : 0 ≤ σ t * s ∨ 2 * C * |σ t| ^ 3 ≤ |s|) :
    (4 * C ^ 2)⁻¹ * (|s| * (V t + edgeSize (|σ t| ^ 3) |s|)) ≤ μ.real (uIcc t (t + s)) := by
  have hC0 : 0 < C := by linarith [h.one_le]
  have hv0 := h.nonneg t (by simp)
  have hE := (edgeSize_nonneg_and_pow (pow_nonneg (abs_nonneg (σ t)) 3) (abs_nonneg s)).1
  refine le_trans (le_of_eq ?_) (h.le_measureReal_part (p := 1 / 2) (q := 1) (t := t) (s := s)
    (b := C⁻¹ * (2⁻¹ * (V t + edgeSize (|σ t| ^ 3) |s|))) (by positivity) (by norm_num)
    (by norm_num) le_rfl fun r hr ↦ ?_)
  · field_simp; ring
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have hs0 := abs_nonneg s
  have hn : ‖((r * s : ℝ) : ℂ)‖ = r * |s| := by rw [norm_real, norm_mul, Real.norm_of_nonneg hr0,
    Real.norm_eq_abs]
  have h1 : r * |s| ≤ |s| := mul_le_of_le_one_left hs0 hr.2
  have h2 : |s| / 2 ≤ r * |s| := by nlinarith [hr.1]
  have h3 := h.le_add t ht hv (r * s : ℝ) (by simp) (by rw [hn]; linarith) (hσ.imp
    (fun h4 ↦ by
      rw [ofReal_re, show σ t * (r * s) = r * (σ t * s) by ring]
      exact mul_nonneg hr0 h4)
    fun h4 ↦ by rw [hn]; linarith)
  rw [hn, ← ofReal_add] at h3
  refine le_trans ?_ h3
  gcongr
  linarith [half_mul_edgeSize_le (pow_nonneg (abs_nonneg (σ t)) 3) hs0 h2 h1]

/-- The function close to a point at which it is positive. -/
@[blueprint "lem:shape-data-half-value"
  (title := /-- The function close to a point -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $|x|\le(\frac{V(t)}{2C})^3$. Then $V(t+x)\ge\frac12V(t)$. -/)
  (proof := /-- Use the Hölder bound and \cref{lem:cube-root-pow}. -/)
  (latexEnv := "lemma")]
private theorem half_le (h : IsShapeData V σ μ δ C) {t x : ℝ} (hx : |x| ≤ (V t / (2 * C)) ^ 3) :
    2⁻¹ * V t ≤ V (t + x : ℝ) := by
  have hC0 : 0 < C := by linarith [h.one_le]
  have hv := h.nonneg t (by simp)
  have h1 := h.abs_sub_le t (t + x : ℝ) (by simp) (by simp)
  rw [← ofReal_sub, norm_real, Real.norm_eq_abs, sub_add_cancel_left, abs_neg] at h1
  have h2 : C * |x| ^ (3⁻¹ : ℝ) ≤ C * (V t / (2 * C)) := by
    gcongr
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) ?_
    rwa [rpow_inv_three_pow (abs_nonneg x)]
  rw [show C * (V t / (2 * C)) = 2⁻¹ * V t by field_simp] at h2
  linarith [(abs_le.1 (h1.trans h2)).2]

/-- The zero of the function close to `t` is not in the interior of an interval in the support. -/
@[blueprint "lem:shape-data-zero-beyond"
  (title := /-- The near zero and an interval of the support -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $V(t)>0$, $36C^3V(t)\le\delta$, $17C^2V(t)\le|\sigma(t)|$, $\sigma(t)s<0$, and let the interval between $t$ and $t+s$ be contained in $\operatorname{supp}\mu$. There is $p\ge1$ such that $e=t+ps\in\operatorname{supp}\mu$, $V(e)=0$, $\sigma(e)s<0$, $p|s|\le36CV(t)^2|\sigma(t)|$ and $p|s|\le\delta$. -/)
  (proof := /-- Let $e$ be the zero of \cref{lem:shape-data-nearest-zero}. Then $e=t+ps$ with $p>0$, and $\sigma(e)$ has the sign of $t-e$. So $p<1$ is impossible by \cref{lem:shape-data-zero-sign}. -/)
  (latexEnv := "lemma")]
private theorem exists_zero_beyond (h : IsShapeData V σ μ δ C) {t s : ℝ}
    (hv : 0 < V t) (hvδ : 36 * C ^ 3 * V t ≤ δ) (hvσ : 17 * C ^ 2 * V t ≤ |σ t|)
    (hσ : σ t * s < 0) (hK : uIcc t (t + s) ⊆ μ.support) :
    ∃ p : ℝ, 1 ≤ p ∧ t + p * s ∈ μ.support ∧ V (t + p * s : ℝ) = 0 ∧
      σ (t + p * s : ℝ) * s < 0 ∧ p * |s| ≤ 36 * C * (V t ^ 2 * |σ t|) ∧ p * |s| ≤ δ := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hC23 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
  have hC3 := one_le_pow₀ hC (n := 3)
  have hts := hK left_mem_uIcc
  obtain ⟨e, he, hve, h1, h2, h3, -⟩ := h.exists_nearest_zero hv
    (le_trans (by gcongr) hvδ) hvσ
  have hv1 : V t ≤ 1 := by nlinarith [h.delta_le_one]
  have hs0 : s ≠ 0 := by rintro rfl; simp at hσ
  obtain ⟨p, hp⟩ : ∃ p : ℝ, e = t + p * s := ⟨(e - t) / s, by field_simp; ring⟩
  have hte : t - e = -(p * s) := by rw [hp]; ring
  have hp0 : 0 < p := by
    rw [hte] at h2
    by_contra! h4
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h4 hσ.le]
  have h6 : 0 < σ e * -s := by
    rw [hte] at h1
    exact (mul_pos_iff_of_pos_left hp0).1 (by linarith)
  have hp1 : 1 ≤ p := by
    by_contra! h4
    have h5 := h.sigma_mul_nonneg (s := (1 - p) * s) hve (by
      rw [show e + (1 - p) * s = t + s by rw [hp]; ring]
      refine (uIcc_subset_uIcc ?_ right_mem_uIcc).trans hK
      rw [← segment_eq_uIcc]
      exact ⟨1 - p, p, by linarith, hp0.le, by ring, by simp only [smul_eq_mul, hp]; ring⟩)
    nlinarith
  have hd : |t - e| = p * |s| := by rw [hte, abs_neg, abs_mul, abs_of_pos hp0]
  subst hp
  refine ⟨p, hp1, he, hve, by linarith, hd ▸ h3, ?_⟩
  rw [← hd]
  calc _ ≤ 36 * C * (V t * C) := h3.trans (by
        gcongr
        · exact pow_le_of_le_one hv.le hv1 two_ne_zero
        · exact h.abs_sigma_le t hts)
    _ = 36 * C ^ 2 * V t := by ring
    _ ≤ δ := le_trans (by gcongr) hvδ


/-- The mass on the side opposite to the sign of `σ` if there is a zero of the function close to `t`. -/
@[blueprint "lem:shape-data-opposite-mass"
  (title := /-- The mass on the side of a near zero -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $\mu$ be finite, $V(t)>0$, $36C^3V(t)\le\delta$, $17C^2V(t)\le|\sigma(t)|$, $\sigma(t)s<0$, and let the interval between $t$ and $t+s$ be contained in $\operatorname{supp}\mu$. If $D\ge4C^3(1+36C)$, then the mass of the interval is at least $D^{-1}|s|(V(t)+\Psi(|s|))$, with $\Psi$ of \cref{def:edge-size} for $\Delta=|\sigma(t)|^3$. -/)
  (proof := /-- Let $e=t+ps$ be the zero of \cref{lem:shape-data-zero-beyond}. Then $|s|\le p|s|\le36CV(t)^2|\sigma(t)|$, and $\Psi(|s|)\le36CV(t)$ by \cref{lem:edge-size-le-of-le}. By the two bounds at the edge $e$ and \cref{lem:edge-size-half}, $V\ge\frac1{2C^2}V(t)$ on the half of the interval next to $t$. Use \cref{lem:shape-data-inner-mass}. -/)
  (latexEnv := "lemma")]
private theorem le_measureReal_opposite (h : IsShapeData V σ μ δ C) [IsFiniteMeasure μ]
    {t s D : ℝ} (hv : 0 < V t) (hvδ : 36 * C ^ 3 * V t ≤ δ) (hvσ : 17 * C ^ 2 * V t ≤ |σ t|)
    (hσ : σ t * s < 0) (hK : uIcc t (t + s) ⊆ μ.support) (hD : 4 * C ^ 3 * (1 + 36 * C) ≤ D) :
    D⁻¹ * (|s| * (V t + edgeSize (|σ t| ^ 3) |s|)) ≤ μ.real (uIcc t (t + s)) := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  obtain ⟨p, hp1, he, hve, h1, h3, hdδ⟩ := h.exists_zero_beyond hv hvδ hvσ hσ hK
  have hsa := abs_nonneg s
  set e := t + p * s with he'
  have hΔ := pow_nonneg (abs_nonneg (σ e)) 3
  have hps : 0 ≤ p * |s| := by positivity
  -- the upper bound at the edge
  have h4 : V t ≤ C * edgeSize (|σ e| ^ 3) (p * |s|) := by
    have hn : ‖((t - e : ℝ) : ℂ)‖ = p * |s| := by rw [norm_real, Real.norm_eq_abs, he',
      sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg (by linarith)]
    have := (h.edge e he hve (t - e : ℝ) (by simp) (hn.trans_le hdδ)).1
    rwa [hn, ← ofReal_add, add_sub_cancel] at this
  refine h.le_measureReal_inner (κ := (2 * C ^ 2)⁻¹) (ϑ := 1 / 2) (P := 36 * C) (by positivity)
    (by norm_num) (by norm_num) (lt_of_lt_of_le (by positivity) hD)
    (edgeSize_le_of_le (abs_nonneg _) hsa hv.le (by linarith) (.inr ?_)) ?_ fun r hr ↦ ?_
  · exact (le_mul_of_one_le_left hsa hp1).trans (h3)
  · calc C * (1 + 36 * C) = 4 * C ^ 3 * (1 + 36 * C) * ((2 * C ^ 2)⁻¹ * (1 / 2)) := by
          field_simp; norm_num
      _ ≤ _ := by gcongr
  · have hq : 0 ≤ p - r := by linarith [hr.2]
    have hn : ‖((-((p - r) * s) : ℝ) : ℂ)‖ = (p - r) * |s| := by
      rw [norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hq]
    have hle : (p - r) * |s| ≤ p * |s| := by gcongr; linarith [hr.1]
    have h5 := (h.edge e he hve (-((p - r) * s) : ℝ) (by simp)
      (by rw [hn]; linarith)).2 (.inl (by
        rw [ofReal_re]
        nlinarith [mul_nonneg hq (show 0 ≤ σ e * -s by linarith)]))
    rw [hn, ← ofReal_add, show e + -((p - r) * s) = t + r * s by rw [he']; ring] at h5
    refine le_trans ?_ h5
    have h6 := half_mul_edgeSize_le hΔ hps (ω' := (p - r) * |s|)
      (by nlinarith [hr.2, mul_nonneg (sub_nonneg.2 hp1) hsa,
        mul_nonneg (sub_nonneg.2 hr.2) hsa]) hle
    calc (2 * C ^ 2)⁻¹ * V t ≤
          (2 * C ^ 2)⁻¹ * (C * edgeSize (|σ e| ^ 3) (p * |s|)) := by gcongr
      _ = C⁻¹ * (2⁻¹ * edgeSize (|σ e| ^ 3) (p * |s|)) := by field_simp
      _ ≤ _ := by gcongr

/-- The mass of a short interval in the support. -/
@[blueprint "lem:shape-data-mass"
  (title := /-- The mass of a short interval -/)
  (statement := /-- For all $\delta>0$ and $C\ge1$ there are $\delta^\prime>0$ and $D\ge1$ such that for all shape data with $\delta$ and $C$ and finite $\mu$, \cref{def:shape-data}, the following holds. If $|s|\le\delta^\prime$ and the interval between $t$ and $t+s$ is contained in $\operatorname{supp}\mu$, then its mass is at least $D^{-1}|s|(V(t)+\Psi(|s|))$, with $\Psi$ of \cref{def:edge-size} for $\Delta=|\sigma(t)|^3$. -/)
  (proof := /-- Let $\varepsilon=\delta/(36C^3)$ and $K=17C^2$, $v=V(t)$. If $v>\varepsilon$, then $V\ge\frac v2$ on the interval by \cref{lem:shape-data-half-value}, and $\Psi(|s|)\le v$ by \cref{lem:edge-size-le-of-le}. Let $v\le\varepsilon$. If $\sigma(t)s\ge0$ or $|s|\ge2C|\sigma(t)|^3$ use \cref{lem:shape-data-outer-mass}. In the other case $\sigma(t)s<0$, so $v>0$ by \cref{lem:shape-data-zero-sign}, because the interval is contained in the support. If $|\sigma(t)|\ge Kv>0$ use \cref{lem:shape-data-opposite-mass}. If $|\sigma(t)|\le Kv$, then $|s|\le2CK^3v^3$, so $\Psi(|s|)\le2CKv$ by \cref{lem:edge-size-le-of-le}, and $V\ge\frac v2$ on a fixed part of the interval by \cref{lem:shape-data-half-value}. Use \cref{lem:shape-data-inner-mass}. The function $\Psi$ is non-negative by \cref{lem:edge-size-pow}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_le_measureReal (δ C : ℝ) (hδ : 0 < δ) (hC : 1 ≤ C) :
    ∃ δ' D : ℝ, 0 < δ' ∧ 1 ≤ D ∧ ∀ {V σ : ℂ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ],
      IsShapeData V σ μ δ C → ∀ t s : ℝ, uIcc t (t + s) ⊆ μ.support → |s| ≤ δ' →
        D⁻¹ * (|s| * (V t + edgeSize (|σ t| ^ 3) |s|)) ≤ μ.real (uIcc t (t + s)) := by
  have hC0 : 0 < C := by linarith
  have hC2 := one_le_pow₀ hC (n := 2)
  set K := 17 * C ^ 2 with hKdef
  have hK1 : 1 ≤ K := by linarith
  set ε := δ / (36 * C ^ 3) with hε
  have hε0 : 0 < ε := by positivity
  set D₁ := 4 * C ^ 2
  set D₂ := 4 * C
  set D₃ := 4 * C ^ 3 * (1 + 36 * C)
  set D₄ := 32 * C ^ 5 * K ^ 3 * (1 + 2 * C * K)
  obtain ⟨hD₁, hD₂, hD₃, hD₄⟩ : 1 ≤ D₁ ∧ 0 ≤ D₂ ∧ 0 ≤ D₃ ∧ 0 ≤ D₄ :=
    ⟨by linarith, by positivity, by positivity, by positivity⟩
  refine ⟨min δ ((ε / (2 * C)) ^ 3), D₁ + D₂ + D₃ + D₄, by positivity, by linarith, ?_⟩
  intro V σ μ _ h t s hK hs
  have hts := hK left_mem_uIcc
  have hv := h.nonneg t (by simp)
  have hsa := abs_nonneg s
  have hD : 0 < D₁ + D₂ + D₃ + D₄ := by linarith
  rcases lt_or_ge ε (V t) with h1 | h1
  · have h2 : |s| ≤ (V t / (2 * C)) ^ 3 := (hs.trans (min_le_right _ _)).trans (by gcongr)
    have h3 : V t / (2 * C) ≤ 1 * V t := by rw [one_mul]; exact div_le_self hv (by linarith)
    refine h.le_measureReal_inner (κ := 2⁻¹) (ϑ := 1) (P := 1) (by norm_num) zero_le_one le_rfl hD
      (edgeSize_le_of_le (abs_nonneg _) hsa hv le_rfl (.inl (h2.trans (by gcongr)))) ?_
      fun r hr ↦ h.half_le ?_
    · linarith
    · rw [abs_mul, abs_of_nonneg hr.1]
      exact (mul_le_of_le_one_left hsa hr.2).trans h2
  have hvδ : 36 * C ^ 3 * V t ≤ δ := by
    calc _ ≤ 36 * C ^ 3 * ε := by gcongr
      _ = δ := by rw [hε]; field_simp
  by_cases h2 : 0 ≤ σ t * s ∨ 2 * C * |σ t| ^ 3 ≤ |s|
  · have hvδ' : V t ≤ δ := by nlinarith [one_le_pow₀ hC (n := 3)]
    refine le_trans ?_ (h.le_measureReal_outer hts hvδ' (hs.trans (min_le_left _ _)) h2)
    have hE := (edgeSize_nonneg_and_pow (pow_nonneg (abs_nonneg (σ t)) 3) hsa).1
    gcongr
    linarith
  push Not at h2
  rcases le_total (K * V t) |σ t| with h3 | h3
  · rcases hv.eq_or_lt with h4 | h4
    · exact absurd (h.sigma_mul_nonneg h4.symm hK) (not_le.2 h2.1)
    · exact h.le_measureReal_opposite h4 hvδ h3 h2.1 hK (by linarith)
  · have h4 : |s| ≤ 2 * C * (K * V t) ^ 3 := h2.2.le.trans (by gcongr)
    refine h.le_measureReal_inner (κ := 2⁻¹) (ϑ := (16 * C ^ 4 * K ^ 3)⁻¹) (P := 2 * C * K)
      (by norm_num) (by positivity) (inv_le_one_of_one_le₀ ?_) hD
      (edgeSize_le_of_le (abs_nonneg _) hsa hv ?_ (.inl (h4.trans ?_))) ?_ fun r hr ↦ h.half_le ?_
    · linarith [one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC (n := 4))
        (one_le_pow₀ hK1 (n := 3))]
    · nlinarith [one_le_mul_of_one_le_of_one_le hC hK1]
    · rw [show (2 * C * K * V t) ^ 3 = (2 * C) ^ 3 * (K * V t) ^ 3 by ring]
      gcongr
      exact le_self_pow₀ (by linarith) (by norm_num)
    · calc C * (1 + 2 * C * K) = D₄ * (2⁻¹ * (16 * C ^ 4 * K ^ 3)⁻¹) := by
            simp only [D₄]; field_simp; norm_num
        _ ≤ _ := by gcongr; linarith
    · rw [abs_mul, abs_of_nonneg hr.1]
      calc r * |s| ≤ (16 * C ^ 4 * K ^ 3)⁻¹ * (2 * C * (K * V t) ^ 3) := by
            gcongr
            exact hr.2
        _ = _ := by field_simp; norm_num

end IsShapeData

/-- **The mass of a short interval in the support.** Let the interval between `t` and `t + s` be contained
in the support of the density of states, which means that `t` and `t + s` are in the same component. If it is
short, then its mass is at least a multiple of `|s| (V(t) + edgeSize (|σ(t)|³) |s|)`. The number `V(t)` can
be zero or large, and there is no condition on the signs of `s` and `σ(t)`. -/
@[blueprint "thm:mass-two-sided"
  (title := /-- The mass of a short interval in the support -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there are $\delta>0$ and $D\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. For $\operatorname{Im}z\ge0$ let $V(z)=\int\operatorname{Im}\hat m(z)\,d\pi$, \cref{def:qve-extended-solution}, let $\sigma$ be the function of \cref{def:shape-sigma}, and let $\bar\rho$ be the density of states, \cref{def:density-of-states}. Let $|s|\le\delta$ and let the interval between $t$ and $t+s$ be contained in $\operatorname{supp}\bar\rho$. Then its mass under $\bar\rho$ is at least $D^{-1}|s|(V(t)+\Psi(|s|))$, where $\Psi$ is the function of \cref{def:edge-size} for $\Delta=|\sigma(t)|^3$. -/)
  (proof := /-- This is \cref{lem:shape-data-mass} with \cref{thm:shape-data-exists}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_le_measureReal_uIcc (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ t s : ℝ, uIcc t (t + s) ⊆ (densityOfStates (profileKernel π S) a π).support → |s| ≤ δ →
        D⁻¹ * (|s| * (∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π +
            edgeSize (|shapeSigma π S a t| ^ 3) |s|)) ≤
          (densityOfStates (profileKernel π S) a π).real (uIcc t (t + s)) := by
  obtain ⟨δ, C, hδ, hC, hd⟩ := exists_forall_isShapeData.{u} M A Φ ρ L
  obtain ⟨δ', D, hδ', hD, h⟩ := IsShapeData.exists_forall_le_measureReal δ C hδ hC
  exact ⟨δ', D, hδ', hD, fun hQ ↦ h (hd hQ)⟩

end QVE

end

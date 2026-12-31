/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.MatrixStability
public import ProbLib.QVE.RightEdge.Defs

import Architect
import ProbLib.QVE.Shape.SingleInterval

/-!
# Square-root expansion at the right edge

For a primitive variance matrix with bounded solution, each component has a square-root
expansion at the largest support point. We average the leading coefficients and take the
two-thirds power to obtain the scale.

## Main statements

* `RandomMatrix.exists_forall_rightEdge` gives the edge, scale and uniform error.
* `RandomMatrix.IsRightEdge.unique` identifies any two choices.

## Tags

quadratic vector equation, density of states, right edge
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix Topology
open scoped NNReal

namespace RandomMatrix

/-- Both the location and the positive scale are unique. -/
@[blueprint "prop:right-edge-unique"
  (title := /-- Uniqueness of the right edge -/)
  (statement := /-- Two right edges of the same matrix in \cref{def:right-edge} have the same location and scale. -/)
  (proof := /-- The greatest point and the limit are unique, and the positive power is injective. -/)
  (latexEnv := "proposition")]
theorem IsRightEdge.unique {n : Type*} [Fintype n] [MeasurableSpace n]
    [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {e γ b g : ℝ}
    (he : IsRightEdge s e γ) (hb : IsRightEdge s b g) : e = b ∧ γ = g := by
  obtain rfl := he.isGreatest.unique hb.isGreatest
  exact ⟨rfl, (Real.strictMonoOn_rpow_Ici_of_exponent_pos (by norm_num : (0 : ℝ) < 3 / 2)).injOn
    he.pos.le hb.pos.le (tendsto_nhds_unique he.tendsto_densityAt hb.tendsto_densityAt)⟩

/-- Dividing a linear remainder by the square root gives a vanishing error. -/
-- leanbrowse: supporting = limits of component expansions
@[blueprint "lem:right-edge-sqrt-limit"
  (title := /-- Limit of the square-root quotient -/)
  (statement := /-- If $\lvert f(x)-a\sqrt x\rvert\le Cx$ for all sufficiently small $x>0$, then $f(x)/\sqrt x\to a$ from the right. -/)
  (proof := /-- The error is bounded by $C\sqrt x$. -/)
  (latexEnv := "lemma")]
theorem tendsto_div_sqrt_of_abs_sub_le {f : ℝ → ℝ} {a C : ℝ}
    (h : ∀ᶠ x in 𝓝[>] 0, |f x - a * √x| ≤ C * x) :
    Tendsto (fun x ↦ f x / √x) (𝓝[>] 0) (𝓝 a) := by
  have ht : Tendsto (fun x : ℝ ↦ C * √x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).sqrt.const_mul C
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ ht)
  filter_upwards [self_mem_nhdsWithin, h] with x (hx : 0 < x) hx'
  have hpos := Real.sqrt_pos.2 hx
  rw [Real.norm_eq_abs, div_sub' hpos.ne', mul_comm (√x) a, abs_div, abs_of_pos hpos,
    div_le_iff₀ hpos, mul_assoc, Real.mul_self_sqrt hx.le]
  exact hx'

/-- The component estimates hold at any greatest support point. -/
-- leanbrowse: supporting = also used for the critical vector
@[blueprint "lem:right-edge-components"
  (title := /-- Component coefficients -/)
  (statement := /-- Fix $C,p,\Phi,L$ with $p\ge0$. There is $A\ge1$ such that for every nonempty matrix of \cref{def:matrix-bounded-solution} with greatest support point $e$ there are coefficients $A^{-1}\le h_i\le A$ with $\lvert\Im m_i(e-x)-h_i\sqrt x\rvert\le Ax$ for $x\ge0$. -/)
  (proof := /-- Apply \cref{prop:edge-square-root} to the profile of \cref{lem:matrix-global-profile,lem:profile-finite} with sign $-1$. -/)
  (latexEnv := "lemma")]
theorem exists_forall_rightEdge_components.{u} (C : ℝ) (p : ℝ≥0) (Φ : ℝ) (L : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [Nonempty n] {s : Matrix n n ℝ} {e : ℝ},
      IsVarianceProfileWithBoundedSolution s C p L Φ → IsGreatest (densityOfStates s).support e →
      ∃ h : n → ℝ, (∀ i, A⁻¹ ≤ h i ∧ h i ≤ A) ∧ ∀ i, ∀ x : ℝ, 0 ≤ x →
        |(QVE.extendedSolution s.toKernel 0 (e - x : ℝ) i).im - h i * √x| ≤ A * x := by
  obtain ⟨A, hA, h⟩ := QVE.exists_forall_abs_im_sub_mul_sqrt_le.{u} C.toNNReal 0 Φ
    (ENNReal.ofReal p) L
  refine ⟨A, hA, fun {n _ _ _ _ _ s e} hs he ↦ ?_⟩
  have h' := h hs.hasBoundedSolution_profile e (-1) (by simp)
  simp only [QVE.profileKernel_uniformOn, neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg] at h'
  exact h' he.1 fun r hr hm ↦ (not_le.mpr (lt_add_of_pos_right e hr)) (he.2 hm)

/-- Existence, uniform slope and the first error term at the outer edge. -/
@[blueprint "thm:right-edge-existence"
  (title := /-- Uniform expansion at the right edge -/)
  (statement := /-- Fix $C,p,\Phi$ with $p>0$. Every nonempty matrix of \cref{def:matrix-bounded-solution} with $L=1$ has a right edge as in \cref{def:right-edge}, with $A^{-1}\le\gamma\le A$ and $\lvert\pi\rho(e-x)-\gamma^{3/2}\sqrt x\rvert\le Ax$ for $x\ge0$, with $A\ge1$ uniform in the matrix. -/)
  (proof := /-- Take the largest support point using \cref{lem:matrix-density-of-states-support}. Average \cref{lem:right-edge-components} and apply \cref{lem:right-edge-sqrt-limit}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_rightEdge.{u} (C p Φ : ℝ) (hp : 0 < p) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [Nonempty n] {s : Matrix n n ℝ},
      IsVarianceProfileWithBoundedSolution s C p 1 Φ →
      ∃ e γ : ℝ, IsRightEdge s e γ ∧ 1 / A ≤ γ ∧ γ ≤ A ∧
        ∀ x : ℝ, 0 ≤ x → |Real.pi * QVE.densityAt s.toKernel 0 (uniformOn Set.univ) (e - x) -
          γ ^ (3 / 2 : ℝ) * √x| ≤ A * x := by
  obtain ⟨A, hA, hexp⟩ := exists_forall_rightEdge_components.{u} C ⟨p, hp.le⟩ Φ 1
  refine ⟨A, hA, fun {n _ _ _ _ _ s} hs ↦ ?_⟩
  have hsub := Measure.support_subset_of_isClosed isClosed_Icc
    (mem_ae_iff.2 (densityOfStates_compl_Icc_of_sum_le hs.nonneg hs.isFlat.sum_le))
  have hc := isCompact_Icc.of_isClosed_subset Measure.isClosed_support hsub
  obtain ⟨e, he⟩ := hc.exists_isGreatest (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _))
  obtain ⟨h, hh, herror⟩ := hexp hs he
  let μ : Measure n := uniformOn Set.univ
  let a := ∫ i, h i ∂μ
  have hlo : A⁻¹ ≤ a := by
    simpa using integral_mono (μ := μ) (integrable_const A⁻¹) (.of_finite (f := h))
      (fun i ↦ (hh i).1)
  have hhi : a ≤ A := by
    simpa using integral_mono (μ := μ) (.of_finite (f := h)) (integrable_const A)
      (fun i ↦ (hh i).2)
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hlo
  let γ := a ^ (2 / 3 : ℝ)
  have hγ : γ ^ (3 / 2 : ℝ) = a := by
    rw [← Real.rpow_mul ha.le, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]
  have herr (x : ℝ) (hx : 0 ≤ x) :
      |Real.pi * QVE.densityAt s.toKernel 0 μ (e - x) - γ ^ (3 / 2 : ℝ) * √x| ≤ A * x := by
    rw [hγ, QVE.densityAt, mul_inv_cancel_left₀ Real.pi_ne_zero]
    unfold a
    rw [← integral_mul_const, ← integral_sub .of_finite .of_finite, ← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun i ↦ (QVE.extendedSolution s.toKernel 0 (e - x : ℝ) i).im - h i * √x)
      (.of_forall fun i ↦ (Real.norm_eq_abs _).trans_le (herror i x hx))
  refine ⟨e, γ, ⟨he, by unfold γ; positivity, tendsto_div_sqrt_of_abs_sub_le
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)).mono fun x (hx : 0 < x) ↦
        herr x hx.le)⟩, ?_, ?_, herr⟩
  · rw [one_div]
    exact (Real.self_le_rpow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hA)
      (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans (Real.rpow_le_rpow (by positivity) hlo (by norm_num))
  · exact (Real.rpow_le_rpow ha.le hhi (by norm_num : (0 : ℝ) ≤ 2 / 3)).trans
      (Real.rpow_le_self_of_one_le hA (by norm_num))

end RandomMatrix

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import ProbLib.Analysis.BoundedMeasurable
public import ProbLib.QVE.Cubic.VerticalLine

import Architect
import ProbLib.Operator.Transfer
import ProbLib.QVE.Cubic.DualOperator
import ProbLib.QVE.Cubic.GlobalStability
import ProbLib.QVE.SaturatedOperator
import ProbLib.QVE.StabilityOutside

/-!
# Linear stability of the quadratic vector equation in the bulk and outside the support

In the bulk and away from the support, the deviation of a nearby approximate solution
is bounded by `C ε⁻²` times the size of its error. Here `ε` is a lower bound on the
average boundary imaginary part or on the distance to the support.
The inverse linearised equation gives the first-order change of averages.
We bound the inverse using the density in the bulk and the gap of the saturated
operator outside the support.

## Which theorem to use

All theorems bound `g - m` for a solution `g` with error `d` that is close to `m`. They differ in the hypotheses.

| file | hypotheses | region |
|---|---|---|
| `ProbLib.QVE.Stability` | `m` bounded at the one point `z`, primitive profile | average of `Im m z` positive |
| `ProbLib.QVE.StabilityOutside` | `m` bounded at the one point `z`; no primitivity, no bound on the half-plane | `z` at a positive distance from all spectral measures |
| this file | `m` bounded on the half-plane, primitive profile | average of `Im m` at `Re z` at least `ε`, or `z` at distance at least `ε` from the support |
| `ProbLib.QVE.Cubic.GlobalStability` | as in this file | every `z`; the bounds are of interest near edges and small minima |

In this file one operator `J` serves all `ε`, and the radius is `lam * ε` in both regions. In
`ProbLib.QVE.StabilityOutside` the radius is proportional to the square of the distance.

## Main statements

* `QVE.exists_forall_dual_operator_of_norm_saturated_le`: the inverse if the saturated operator has a gap.
* `QVE.exists_forall_dual_operator_of_le_or`: the inverse in the bulk and outside the support.
* `QVE.exists_forall_norm_sub_le_div_sq`: the stability estimate.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.12

## Tags

quadratic vector equation, stability, bulk, spectral gap
-/

public section

open MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal

namespace QVE

universe u

section Pointwise

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ}
  {M : ℝ≥0} {a : X → ℝ} {z : ℂ} {m : X → ℂ} {Φ θ c : ℝ}

/-- The inverse of the linearised equation from the inverse on `L²`, if `m` is bounded below. -/
@[blueprint "lem:qve-linearised-gap"
  (title := /-- The linearised equation with a gap -/)
  (statement := /-- Let $S$ be a profile with bound $M$ and kernel $\kappa$, \cref{def:qve-profile}, and $m$ a bounded solution at $z$ with bound $\Phi$, \cref{def:qve-bounded-solution}, with $|m|\ge c>0$. Suppose that the operator of $S^{(|m|)}$, \cref{def:scaled-kernel}, has norm at most $1-\theta$ on $L^2(\pi)$, $0<\theta\le1$. If $t\in\mathcal B(X)$, \cref{def:bounded-measurable}, and $|t-m^2\kappa t|\le W$, then $\|t\|\le|\Phi|(1+\Phi^2M)c^{-1}\theta^{-1}W$. -/)
  (proof := /-- The function $u=t/|m|$ solves $\frac{|m|^2}{m^2}u-S^{(|m|)}u=\frac{|m|}{m^2}(t-m^2\kappa t)$, \cref{lem:scaled-kernel-quotient}. Apply \cref{lem:unimodular-minus-contraction,thm:resolvent-sup-bound}. -/)
  (latexEnv := "lemma")]
private theorem norm_le_of_gap (hS : IsProfile π S M)
    (hm : IsBoundedSolution (profileKernel π S) a Φ z m) (hc : 0 < c) (hcm : ∀ x, c ≤ ‖m x‖)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hF : ‖integralOperator ℂ π (scaledKernel S fun x ↦ ‖m x‖)‖ ≤ 1 - θ) {t : BoundedMeasurable X}
    {W : ℝ} (hW : 0 ≤ W) (ht : ∀ x, ‖t x - m x ^ 2 * ∫ y, t y ∂profileKernel π S x‖ ≤ W) :
    ‖t‖ ≤ |Φ| * (1 + (Φ.toNNReal ^ 2 * M : ℝ≥0)) * c⁻¹ / θ * W := by
  set N : ℝ≥0 := Φ.toNNReal ^ 2 * M
  have hk : HasL2Rows π (scaledKernel S fun x ↦ ‖m x‖) N :=
    (hS.scaledKernel hm.measurable.norm (fun x ↦ norm_nonneg _) fun x ↦
      (hm.norm_le x).trans (Real.le_coe_toNNReal Φ)).toHasL2Rows
  have hn (x : X) : 0 < ‖m x‖ := hc.trans_le (hcm x)
  have hne (x : X) : (‖m x‖ : ℂ) ≠ 0 := by exact_mod_cast (hn x).ne'
  have hrm : Measurable fun x ↦ (‖m x‖ : ℂ) := measurable_ofReal.comp hm.measurable.norm
  have hd₁ (x : X) := norm_phase (hm.ne_zero x) (hm.ne_zero x)
  have hdm : Measurable fun x ↦ ((‖m x‖ * ‖m x‖ : ℝ) : ℂ) / (m x * m x) :=
    (measurable_ofReal.comp (hm.measurable.norm.mul hm.measurable.norm)).div
      (hm.measurable.mul hm.measurable)
  obtain ⟨hu, hK⟩ := isUnit_mulOperator_sub_of_norm_le (μ := π) hdm hd₁ hθ hF
  have hub (x : X) : ‖t x / ‖m x‖‖ ≤ ‖t‖ / c := by
    rw [norm_div, norm_real, norm_norm]
    exact div_le_div₀ (norm_nonneg _) (t.norm_apply_le x) hc (hcm x)
  have key (x : X) : ‖t x / ‖m x‖‖ ≤ (1 + N * θ⁻¹) / 1 * (c⁻¹ * W) := by
    refine hk.norm_le_of_sub_integralTransform_eq hdm ⟨1, fun x ↦ (hd₁ x).le⟩ one_pos
      (fun x ↦ (hd₁ x).ge) hu hK (u := fun x ↦ t x / ‖m x‖)
      (w := fun x ↦ (‖m x‖ : ℂ) / m x ^ 2 * (t x - m x ^ 2 * ∫ y, t y ∂profileKernel π S x))
      (fun x ↦ ?_) (.of_bound (t.measurable.div hrm).aestronglyMeasurable _ (.of_forall hub))
      (fun x ↦ ?_) x
    · refine norm_mul_le_of_le ?_ (ht x)
      rw [norm_div, norm_real, norm_norm, norm_pow, sq, div_mul_cancel_left₀ (hn x).ne']
      exact inv_anti₀ hc (hcm x)
    · rw [hS.integralTransform_scaledKernel_div (fun x ↦ (hn x).ne') t x]
      have h₁ := hm.ne_zero x
      have h₂ := hne x
      push_cast
      field_simp
  refine BoundedMeasurable.norm_le_of_forall_le (by positivity) fun x ↦ ?_
  have e : t x = ‖m x‖ * (t x / ‖m x‖) := by rw [mul_div_cancel₀ _ (hne x)]
  have hθi : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ).2 hθ1
  rw [e, norm_mul, norm_real, norm_norm]
  calc _ ≤ |Φ| * ((1 + N * θ⁻¹) / 1 * (c⁻¹ * W)) := by
        gcongr
        · exact (hm.norm_le x).trans (le_abs_self Φ)
        · exact key x
    _ ≤ |Φ| * ((1 * θ⁻¹ + N * θ⁻¹) / 1 * (c⁻¹ * W)) := by gcongr; linarith
    _ = _ := by ring

end Pointwise

/-- **The dual operator if the saturated operator has a gap.** The bound is uniform in `z`. -/
@[blueprint "thm:qve-dual-operator-gap"
  (title := /-- The dual operator with a gap -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$ and kernel $\kappa$, \cref{def:qve-profile}, uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, $|a|\le A$, and $m$ a bounded solution at $z$ with bound $\Phi$, \cref{def:qve-bounded-solution}. If the operator of $S^{(|m|)}$, \cref{def:scaled-kernel}, has norm at most $1-\theta$ on $L^2(\pi)$, $0<\theta\le1$, then there is a bounded linear operator $T$ on $\mathcal B(X)$, \cref{def:bounded-measurable}, with $\|Tw\|\le C\theta^{-1}\|w\|$ such that $t=Tw$ solves $t-m^2\kappa t=m^2w$ for all $w$. -/)
  (proof := /-- By \cref{lem:qve-dual-operator} it suffices to solve $t-m^2\kappa t=y$ with a bound. Existence is \cref{lem:qve-linearised-existence,lem:unimodular-minus-contraction}. By \cref{lem:qve-scale}, $(C_1(1+|z|))^{-1}\le|m|\le C_1(1+|z|)^{-1}$. If $|z|$ is large, then $\|t\|\le2\|y\|$ by \cref{lem:qve-linearised-small}. Otherwise $|m|$ is bounded below, and the bound is \cref{lem:qve-linearised-gap}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_dual_operator_of_norm_saturated_le (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ} {θ : ℝ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → (∀ x, |a x| ≤ A) →
      IsBoundedSolution (profileKernel π S) a Φ z m → 0 < θ → θ ≤ 1 →
      ‖integralOperator ℂ π (scaledKernel S fun x ↦ ‖m x‖)‖ ≤ 1 - θ →
      ∃ T : BoundedMeasurable X →L[ℂ] BoundedMeasurable X, (∀ w, ‖T w‖ ≤ C / θ * ‖w‖) ∧
        ∀ w x, T w x - m x ^ 2 * ∫ y, T w y ∂profileKernel π S x = m x ^ 2 * w x := by
  obtain ⟨C, hC, h⟩ := exists_forall_isBoundedSolution_scale.{u} M A Φ ρ L
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hC0 : (0 : ℝ) < C := by linarith
  set K := |Φ| * (1 + (Φ.toNNReal ^ 2 * M : ℝ≥0)) * (C * (1 + 2 * C ^ 2 * M)) with hKdef
  have hK : 0 ≤ K := by positivity
  refine ⟨1 + (2 + K) * Φ ^ 2, by linarith [show 0 ≤ (2 + K) * Φ ^ 2 by positivity], ?_⟩
  intro X _ π _ S a z m θ hS hp ha hm hθ hθ1 hF
  have hb := h hS hp ha hm
  have ht0 : 0 < 1 + ‖z‖ := by positivity
  have hun := (isUnit_mulOperator_sub_of_norm_le (μ := π)
    (d := fun x ↦ ((‖m x‖ * ‖m x‖ : ℝ) : ℂ) / (m x * m x))
    ((measurable_ofReal.comp (hm.measurable.norm.mul hm.measurable.norm)).div
      (hm.measurable.mul hm.measurable)) (fun x ↦ norm_phase (hm.ne_zero x) (hm.ne_zero x)) hθ
    hF).1
  have ex (y : BoundedMeasurable X) : ∃ t : BoundedMeasurable X,
      ∀ x, t x - m x ^ 2 * ∫ y, t y ∂profileKernel π S x = y x := by
    obtain ⟨t, htm, htb, ht⟩ := exists_sub_sq_mul_eq hS hm (inv_pos.2 (by positivity))
      (fun x ↦ (hb x).1) hun y.measurable ⟨_, y.norm_apply_le⟩
    exact ⟨.ofFunction t htm htb, ht⟩
  have bd (t : BoundedMeasurable X) (W : ℝ) (hW : 0 ≤ W)
      (ht : ∀ x, ‖t x - m x ^ 2 * ∫ y, t y ∂profileKernel π S x‖ ≤ W) :
      ‖t‖ ≤ (2 + K) / θ * W := by
    rcases le_or_gt ((C / (1 + ‖z‖)) ^ 2 * (M : ℝ)) (1 / 2) with hz | hz
    · refine (norm_le_two_mul_of_small hS (fun x ↦ (hb x).2.1) hz hW ht).trans ?_
      gcongr
      rw [le_div_iff₀ hθ]
      nlinarith
    have hzR : 1 + ‖z‖ ≤ 1 + 2 * C ^ 2 * M := by
      rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hz
      nlinarith [norm_nonneg z]
    refine (norm_le_of_gap hS hm (inv_pos.2 (by positivity)) (fun x ↦ (hb x).1) hθ hθ1 hF hW
      ht).trans ?_
    rw [inv_inv]
    gcongr
    calc _ ≤ K := by rw [hKdef]; gcongr
      _ ≤ _ := by linarith
  obtain ⟨T, hT, hTe⟩ := exists_dual_operator hS hm.measurable hm.norm_le ex bd
  refine ⟨T, fun w ↦ (hT w).trans ?_, hTe⟩
  rw [div_mul_eq_mul_div]
  gcongr
  linarith

/-- **The dual operator in the bulk and outside the support.** Here `s` is a lower bound for the average of
`Im m` at `Re z`, or for the distance of `z` to the support of the density of states. -/
@[blueprint "thm:qve-dual-operator-bulk-outside"
  (title := /-- The dual operator in the bulk and outside the support -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Write $\kappa$ for the profile kernel. Let $\operatorname{Im}z\ge0$, $0<s\le1$, and let $s\le v(\operatorname{Re}z)$, \cref{def:qve-average-im}, or let $z$ have distance at least $s$ from the support of the density of states, \cref{def:density-of-states}. There is a bounded linear operator $T$ on $\mathcal B(X)$, \cref{def:bounded-measurable}, with $\|Tw\|\le Cs^{-2}\|w\|$ such that $t=Tw$ solves $t-m^2\kappa t=m^2w$ for all $w$, where $m$ is the boundary value of the solution at $z$, \cref{def:qve-extended-solution}. -/)
  (proof := /-- Use \cref{lem:profile-kernel-finite,lem:profile-kernel-mass,thm:qve-extended-solves}. If the distance is at least $s$, then the same holds for all spectral measures, \cref{prop:density-of-states-ae-every}, so the saturated operator has norm at most $1-\theta s^2$, \cref{thm:qve-saturated-outside}. Apply \cref{thm:qve-dual-operator-gap}. Let $v(\operatorname{Re}z)\ge s$. Then $\operatorname{Re}z$ is in the support, which is bounded, \cref{prop:density-of-states-support,cor:density-of-states-support}. If $\operatorname{Im}z\ge1$, the distance of $z$ to the support is at least $1$. Otherwise $|z|$ is bounded, so $v(z)\ge s/C$ by \cref{thm:qve-average-im-vertical}, and one applies \cref{thm:qve-dual-operator-average}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_dual_operator_of_le_or (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ (z : ℂ) (s : ℝ), 0 ≤ z.im → 0 < s → s ≤ 1 → (s ≤ averageIm π S a z.re ∨
        s ≤ Metric.infDist z (ofReal '' (densityOfStates (profileKernel π S) a π).support)) →
      ∃ T : BoundedMeasurable X →L[ℂ] BoundedMeasurable X, (∀ w, ‖T w‖ ≤ C / s ^ 2 * ‖w‖) ∧
        ∀ w x, T w x - extendedSolution (profileKernel π S) a z x ^ 2 *
          ∫ y, T w y ∂profileKernel π S x =
            extendedSolution (profileKernel π S) a z x ^ 2 * w x := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_dual_operator_of_norm_saturated_le.{u} M A Φ ρ L
  obtain ⟨C₂, hC₂, h₂⟩ := exists_forall_dual_operator_of_average_pos.{u} M A Φ ρ L
  obtain ⟨θ, hθ, h₃⟩ := exists_forall_norm_saturated_le_of_le_dist.{u} M A Φ
  obtain ⟨C₃, hC₃, h₄⟩ := exists_forall_averageIm_le.{u} M A Φ (|A| + 2 * √M + 1) ρ L
  have p₁ : 0 ≤ C₁ / min θ 1 := by positivity
  have p₂ : 0 ≤ C₂ * C₃ ^ 2 := by positivity
  refine ⟨1 + C₁ / min θ 1 + C₂ * C₃ ^ 2, by linarith, ?_⟩
  intro X _ π _ S a hQ z s hz hs hs1 hor
  have := hQ.isProfile.isFiniteKernel
  have hm := isBoundedSolution_extendedSolution hQ trivial hz
  set ν := densityOfStates (profileKernel π S) a π
  have far (h : ∀ t ∈ ν.support, s ≤ ‖(t : ℂ) - z‖) :
      ∃ T : BoundedMeasurable X →L[ℂ] BoundedMeasurable X,
        (∀ w, ‖T w‖ ≤ (1 + C₁ / min θ 1 + C₂ * C₃ ^ 2) / s ^ 2 * ‖w‖) ∧
        ∀ w x, T w x - extendedSolution (profileKernel π S) a z x ^ 2 *
          ∫ y, T w y ∂profileKernel π S x =
            extendedSolution (profileKernel π S) a z x ^ 2 * w x := by
    have hae := (ae_spectralMeasure_iff_ae_densityOfStates hQ
      (p := fun t : ℝ ↦ s ≤ ‖(t : ℂ) - z‖) (measurableSet_le measurable_const (by fun_prop))).2
        (Filter.mem_of_superset Measure.support_mem_ae h)
    have hF := h₃ hQ.isProfile hQ.measurable hQ.abs_le hz hs hs1 hae hm.norm_le
    have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs1
    obtain ⟨T, hT, hTe⟩ := h₁ hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le hm
      (θ := min θ 1 * s ^ 2) (by positivity)
      ((mul_le_of_le_one_left (sq_nonneg s) (min_le_right _ _)).trans hs2)
      (hF.trans (by gcongr; exact min_le_left _ _))
    refine ⟨T, fun w ↦ (hT w).trans ?_, hTe⟩
    rw [← div_div]
    gcongr
    linarith
  rcases hor with hv | hd
  · have hre : z.re ∈ ν.support := by
      rw [support_densityOfStates_eq_closure hQ]
      exact subset_closure (hs.trans_le hv)
    have hsub : ν.support ⊆ Icc (-(|A| + 2 * √M)) (|A| + 2 * √M) :=
      Measure.support_subset_of_isClosed isClosed_Icc
        (mem_ae_iff.2 (densityOfStates_compl_Icc hQ.measurable
        (fun x ↦ (hQ.abs_le x).trans (le_abs_self A))
        (fun x ↦ ENNReal.toReal_le_coe_of_le_coe (hQ.isProfile.profileKernel_univ_le x)) π))
    rcases le_or_gt 1 z.im with hi | hi
    · refine far fun t _ ↦ hs1.trans (hi.trans ?_)
      have := abs_im_le_norm ((t : ℂ) - z)
      rwa [sub_im, ofReal_im, zero_sub, abs_neg, abs_of_nonneg hz] at this
    · have hzR : ‖z‖ ≤ |A| + 2 * √M + 1 := (norm_le_abs_re_add_abs_im z).trans
        (add_le_add (abs_le.2 (hsub hre)) (by rw [abs_of_nonneg hz]; exact hi.le))
      have hvz := hv.trans (h₄ hQ z.re z trivial (by simp) (by simp) (by simpa) hzR)
      obtain ⟨T, hT, hTe⟩ := h₂ hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le hm
        (s := s / C₃) (by positivity)
        ((div_le_iff₀' (by linarith)).2 hvz)
      refine ⟨T, fun w ↦ (hT w).trans ?_, hTe⟩
      rw [div_pow, div_div_eq_mul_div]
      gcongr
      linarith
  · refine far fun t ht ↦ hd.trans ?_
    rw [← dist_eq_norm, dist_comm]
    exact Metric.infDist_le_dist_of_mem (mem_image_of_mem _ ht)

/-! ### The stability estimate -/

/-- The scale of the estimate near small minima, if the density or the distance is at least of order `ε`. -/
private theorem stabilityScale_le {q ϖ δ ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ)
    (h : ε ≤ q ∨ ε ≤ ϖ) : stabilityScale q ϖ δ ≤ 1 / ε ^ 2 * δ := by
  have h₁ : ε ^ 2 ≤ max (max (q ^ 2) (ϖ ^ (2 / 3 : ℝ))) (δ ^ (2 / 3 : ℝ)) := by
    refine le_max_of_le_left ?_
    rcases h with h | h
    · exact le_max_of_le_left (by gcongr)
    · refine le_max_of_le_right ?_
      calc ε ^ 2 = ε ^ (2 : ℝ) := (Real.rpow_two ε).symm
        _ ≤ ε ^ (2 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε hε1 (by norm_num)
        _ ≤ ϖ ^ (2 / 3 : ℝ) := by gcongr
  calc stabilityScale q ϖ δ ≤ δ / ε ^ 2 := by rw [stabilityScale]; gcongr
    _ = _ := by ring

/-- The bound of the difference, as a consequence of the stability near small minima. -/
@[blueprint "lem:qve-linear-regime-pointwise"
  (title := /-- Pointwise error in the linear regime -/)
  (statement := /-- There are $0<\lambda\le1$ and $C\ge1$ depending only on $M,A,\rho,L,\Phi$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $\operatorname{Im}z\ge0$ and $0<\varepsilon\le1$. Suppose $v(\operatorname{Re}z)\ge\varepsilon$, \cref{def:qve-average-im}, or $z$ has distance at least $\varepsilon$ from the support of the density of states. If $g$ solves \cref{def:qve-perturbed} with bounded measurable error $d$ and $|g-\hat m(z)|\le\lambda\varepsilon$, then $|g-\hat m(z)|\le C\|d\|/\varepsilon^2$. -/)
  (proof := /-- Use \cref{thm:qve-extended-solves,lem:bounded-measurable-norm} to bound the averages. For $\|d\|\ge1$ use the assumed closeness. Otherwise the error parameter in \cref{thm:qve-stability-closed-half-plane} is bounded by a constant times $\|d\|$, and the denominator in \cref{def:qve-stability-scale} is at least $\varepsilon^2$. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_norm_sub_le_of_le_or (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ lam C : ℝ, 0 < lam ∧ lam ≤ 1 ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ (z : ℂ) (ε : ℝ), 0 ≤ z.im → 0 < ε → ε ≤ 1 → (ε ≤ averageIm π S a z.re ∨
        ε ≤ Metric.infDist z (ofReal '' (densityOfStates (profileKernel π S) a π).support)) →
      ∀ (g : X → ℂ) (d : BoundedMeasurable X), IsPerturbedSolution (profileKernel π S) a z d g →
        (∀ x, ‖g x - extendedSolution (profileKernel π S) a z x‖ ≤ lam * ε) →
        ∀ x, ‖g x - extendedSolution (profileKernel π S) a z x‖ ≤ C / ε ^ 2 * ‖d‖ := by
  obtain ⟨lam, C, hlam, hC, h⟩ := exists_forall_norm_sub_le_stabilityScale.{u} M A Φ ρ L
  refine ⟨min 1 lam, C * (1 + 2 * C + 1), by positivity, min_le_left _ _,
    by nlinarith, ?_⟩
  intro X _ π _ S a hQ z ε hz hε hε1 hor g d hg hgm x
  set q := averageIm π S a z.re with hq
  set ϖ := Metric.infDist z (ofReal '' (densityOfStates (profileKernel π S) a π).support) with hϖ
  have hD0 := norm_nonneg d
  have hε2 : 1 ≤ 1 / ε ^ 2 := by rw [one_le_div (by positivity)]; exact pow_le_one₀ hε.le hε1
  rcases le_or_gt 1 ‖d‖ with hD | hD
  · calc _ ≤ min 1 lam * ε := hgm x
      _ ≤ 1 := (mul_le_of_le_one_left hε.le (min_le_left _ _)).trans hε1
      _ = 1 * 1 := (mul_one 1).symm
      _ ≤ (C * (1 + 2 * C + 1) * (1 / ε ^ 2)) * ‖d‖ := by
          have hc : 1 ≤ C * (1 + 2 * C + 1) := by nlinarith
          exact mul_le_mul (one_le_mul_of_one_le_of_one_le hc hε2) hD zero_le_one (by positivity)
      _ = _ := by ring
  have hq0 : 0 ≤ q := integral_nonneg
    (isBoundedSolution_extendedSolution hQ trivial (z := (z.re : ℂ)) (by simp)).im_nonneg
  have hP0 : 0 ≤ ϖ ^ (2 / 3 : ℝ) := Real.rpow_nonneg Metric.infDist_nonneg _
  have hrad : ε ≤ ϖ ^ (2 / 3 : ℝ) + q := by
    rcases hor with h | h
    · linarith
    · have : ε ^ (1 : ℝ) ≤ ϖ ^ (2 / 3 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_ge (z := 2 / 3) hε hε1 (by norm_num)).trans (by gcongr)
      rw [Real.rpow_one] at this
      linarith
  obtain ⟨T, t₁, t₂, -, ht₁, ht₂, key⟩ := h hQ z q ϖ hz hq hϖ
  set δ := ‖d‖ ^ 2 + ‖∫ x, t₁ x * d x ∂π‖ + ‖∫ x, t₂ x * d x ∂π‖ with hδ
  have hint {t : BoundedMeasurable X} (ht : ‖t‖ ≤ C) : ‖∫ x, t x * d x ∂π‖ ≤ C * ‖d‖ := by
    have := norm_integral_le_of_norm_le_const (μ := π) (f := fun x ↦ t x * d x) (.of_forall fun x ↦
      norm_mul_le_of_le ((t.norm_apply_le x).trans ht)
        (d.norm_apply_le x))
    rwa [probReal_univ, mul_one] at this
  have hδ' : δ ≤ (1 + 2 * C) * ‖d‖ := by nlinarith [hint ht₁, hint ht₂]
  have h₁ := (key g d δ hg (fun x ↦ (hgm x).trans (by
    calc _ ≤ lam * ε := by gcongr; exact min_le_right _ _
      _ ≤ _ := by gcongr)) hδ).1 x
  calc _ ≤ C * (stabilityScale q ϖ δ + ‖d‖) := h₁
    _ ≤ C * (1 / ε ^ 2 * ((1 + 2 * C) * ‖d‖) + 1 / ε ^ 2 * ‖d‖) := by
        gcongr
        · exact (stabilityScale_le hε hε1 (by rw [hδ]; positivity) hor).trans (by gcongr)
        · exact le_mul_of_one_le_left hD0 hε2
    _ = _ := by ring

/-- **Stability of the quadratic vector equation in the bulk and outside the support.** Let `m` be the solution
at a point `z` of the closed upper half-plane. There is a linear operator `J` on the bounded measurable functions,
bounded by `C`, that depends only on the data and on `z`, with the following property. Let `ε ∈ (0, 1]`, and
suppose that the average of `Im m` at `Re z` is at least `ε`, or that `z` has distance at least `ε` from the
support of the density of states. If `g` solves the equation with error `d` and `‖g - m‖ ≤ lam * ε`, then
`‖g - m‖ ≤ C ε⁻² ‖d‖`, and the average of `g - m` against `w` is at most `C ε⁻² |∫ (J w) d|` up to an error
`C ε⁻⁶ ‖w‖ ‖d‖²`. The integrals are bilinear, without a complex conjugate. The average of `Im m` is `π` times the
density of states `QVE.densityAt`. If no `ε` is admissible at `z`, the operator is `0`. -/
@[blueprint "thm:qve-stability-bulk-outside"
  (title := /-- Stability in the bulk and outside the support -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there are $\lambda>0$ and $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Write $\kappa$ for the profile kernel. Let $\operatorname{Im}z\ge0$ and let $m$ be the boundary value of the solution at $z$, \cref{def:qve-extended-solution}. There is a linear operator $J$ on $\mathcal B(X)$, \cref{def:bounded-measurable}, with $\|Jw\|\le C\|w\|$ such that the following holds for every $\varepsilon\in(0,1]$ for which $v(\operatorname{Re}z)\ge\varepsilon$, \cref{def:qve-average-im}, or $z$ has distance at least $\varepsilon$ from the support of the density of states, \cref{def:density-of-states}. If $d\in\mathcal B(X)$, $g$ solves the equation at $z$ with error $d$, \cref{def:qve-perturbed}, and $|g-m|\le\lambda\varepsilon$, then \[|g-m|\le\frac C{\varepsilon^2}\|d\|,\qquad\Bigl|\int w(g-m)\,d\pi\Bigr|\le\frac C{\varepsilon^6}\|w\|\|d\|^2+\frac C{\varepsilon^2}\Bigl|\int(Jw)d\,d\pi\Bigr|\] for all $w\in\mathcal B(X)$. -/)
  (proof := /-- Use \cref{lem:qve-linear-regime-pointwise} for the pointwise bound. For the largest admissible $s$ set $J=s^2T$ with $T$ from \cref{thm:qve-dual-operator-bulk-outside}. Bound $J$ by \cref{lem:bounded-measurable-smul,lem:bounded-measurable-norm,lem:bounded-measurable-norm-le}. Apply \cref{lem:qve-average-dual} to the solution from \cref{thm:qve-extended-solves} and use $\varepsilon\le s$ in the remainder. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_sub_le_div_sq (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ lam C : ℝ, 0 < lam ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ z : ℂ, 0 ≤ z.im → ∃ J : BoundedMeasurable X →L[ℂ] BoundedMeasurable X,
        (∀ w, ‖J w‖ ≤ C * ‖w‖) ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (ε ≤ averageIm π S a z.re ∨
          ε ≤ Metric.infDist z (ofReal '' (densityOfStates (profileKernel π S) a π).support)) →
        ∀ (g : X → ℂ) (d : BoundedMeasurable X), IsPerturbedSolution (profileKernel π S) a z d g →
          (∀ x, ‖g x - extendedSolution (profileKernel π S) a z x‖ ≤ lam * ε) →
          (∀ x, ‖g x - extendedSolution (profileKernel π S) a z x‖ ≤ C / ε ^ 2 * ‖d‖) ∧
          ∀ w : BoundedMeasurable X,
            ‖∫ x, w x * (g x - extendedSolution (profileKernel π S) a z x) ∂π‖ ≤
              C / ε ^ 6 * ‖w‖ * ‖d‖ ^ 2 + C / ε ^ 2 * ‖∫ x, J w x * d x ∂π‖ := by
  obtain ⟨lam, C₁, hlam, hlam1, hC₁, h₁⟩ := exists_forall_norm_sub_le_of_le_or.{u} M A Φ ρ L
  obtain ⟨C₂, hC₂, h₂⟩ := exists_forall_dual_operator_of_le_or.{u} M A Φ ρ L
  set K := C₂ * (|Φ| + 1) * (C₁ * M + 1) ^ 2
  have hK : 0 ≤ K := by positivity
  refine ⟨lam, C₁ + C₂ + K, hlam, by linarith, ?_⟩
  intro X _ π _ S a hQ z hz
  have hm := isBoundedSolution_extendedSolution hQ trivial hz
  set ϖ := Metric.infDist z (ofReal '' (densityOfStates (profileKernel π S) a π).support)
  set s := min 1 (max (averageIm π S a z.re) ϖ)
  have hsε {ε : ℝ} (hε1 : ε ≤ 1) (h : ε ≤ averageIm π S a z.re ∨ ε ≤ ϖ) : ε ≤ s :=
    le_min hε1 (le_max_iff.2 h)
  rcases le_or_gt s 0 with hs | hs
  · exact ⟨0, fun w ↦ (norm_zero (E := BoundedMeasurable X)).trans_le (by positivity),
      fun ε hε hε1 h ↦ absurd (hsε hε1 h) (by linarith)⟩
  obtain ⟨T, hT, hTe⟩ := h₂ hQ z s hz hs (min_le_left _ _)
    (le_max_iff.1 (min_le_right _ _))
  have hJ (w : BoundedMeasurable X) (x : X) : (((s : ℂ) ^ 2) • T) w x = (s : ℂ) ^ 2 * T w x :=
    BoundedMeasurable.smul_apply _ _ _
  refine ⟨((s : ℂ) ^ 2) • T, fun w ↦ BoundedMeasurable.norm_le_of_forall_le (by positivity)
    fun x ↦ ?_, fun ε hε hε1 hor g d hg hgm ↦ ?_⟩
  · rw [hJ, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hs.le]
    calc _ ≤ s ^ 2 * (C₂ / s ^ 2 * ‖w‖) := by
          gcongr; exact (BoundedMeasurable.norm_apply_le _ x).trans (hT w)
      _ = C₂ * ‖w‖ := by field_simp
      _ ≤ _ := by gcongr; linarith
  have hes := hsε hε1 hor
  have hgh := h₁ hQ z ε hz hε hε1 hor g d hg hgm
  refine ⟨fun x ↦ (hgh x).trans (by gcongr; linarith), fun w ↦ ?_⟩
  have hε2 : 1 ≤ 1 / ε ^ 2 := by rw [one_le_div (by positivity)]; exact pow_le_one₀ hε.le hε1
  have hgG (x : X) : ‖g x‖ ≤ |Φ| + 1 := by
    rw [← add_sub_cancel (extendedSolution (profileKernel π S) a z x) (g x)]
    exact norm_add_le_of_le ((hm.norm_le x).trans (le_abs_self Φ))
      ((hgm x).trans (mul_le_of_le_one_left hε.le hlam1 |>.trans hε1))
  refine (norm_integral_mul_sub_le_of_dual hQ.isProfile hm.toIsPerturbedSolution hg hgG hgh
    (hTe w)).trans ?_
  have e₁ : ‖T w‖ * (|Φ| + 1) * (C₁ / ε ^ 2 * ‖d‖ * M + ‖d‖) ^ 2 ≤
      (C₁ + C₂ + K) / ε ^ 6 * ‖w‖ * ‖d‖ ^ 2 := by
    calc _ ≤ C₂ / ε ^ 2 * ‖w‖ * (|Φ| + 1) *
          (C₁ / ε ^ 2 * ‖d‖ * M + 1 / ε ^ 2 * ‖d‖) ^ 2 := by
          gcongr
          · exact (hT w).trans (by gcongr)
          · exact le_mul_of_one_le_left (norm_nonneg d) hε2
      _ = K / ε ^ 6 * ‖w‖ * ‖d‖ ^ 2 := by simp only [K]; field_simp
      _ ≤ _ := by gcongr; linarith
  have e₂ : ‖∫ x, T w x * d x ∂π‖ ≤
      (C₁ + C₂ + K) / ε ^ 2 * ‖∫ x, (((s : ℂ) ^ 2) • T) w x * d x ∂π‖ := by
    simp only [hJ, mul_assoc, integral_const_mul]
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hs.le, ← mul_assoc]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    calc ε ^ 2 ≤ 1 * s ^ 2 := by rw [one_mul]; gcongr
      _ ≤ _ := by gcongr; linarith
  linarith

end QVE

end

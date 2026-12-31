/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.ModelRoot
public import ProbLib.QVE.Cubic.VerticalLine

import Architect
import ProbLib.Analysis.Cubic.MinimumBranchShape
import ProbLib.QVE.Shape.ComponentExpansion
import ProbLib.QVE.Shape.Data
import ProbLib.QVE.Shape.SolutionBranch

/-!
# The shape of the density near a small minimum

Let `τ₀` be a point of the support at which the density is small, and let the coefficient `σ` of the
cubic equation be at most a multiple of the square of the density. This holds at small local minima and
at cusps. The same scaled shape describes the increment at every coordinate. The error is
bounded by a constant times `|ω| / (r + |ω| ^ (1 / 3))` for nonzero displacements. The weighted
form includes zero displacement even at a cusp.

## Main statements

* `QVE.exists_forall_abs_im_sub_scaledShapeMin_mul_le`: the shape of the density.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.6 (iii) and Proposition 9.3.
-/

public section

open MeasureTheory ProbabilityTheory Complex CubicEquation
open scoped ENNReal NNReal

namespace QVE

universe u

/-- **The pointwise expansion at a small minimum** (9.29). The factors and scale are independent
of the displacement. The expansion holds on the whole line and the lower bound on the average
holds locally. At a cusp `r = 0` the error is of order `|ω| ^ (2 / 3)`. -/
@[blueprint "thm:density-shape-minimum"
  (title := /-- The shape of the density near a small minimum -/)
  (statement := /-- For all $M,A,\Phi,\rho,L,P$ there are $\varepsilon,\delta>0$ and $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $v_x(\tau)=\operatorname{Im}\hat m_x(\tau)$, \cref{def:qve-extended-solution}, and $V$ its average, \cref{def:qve-average-im}. Suppose $\tau$ belongs to the support of \cref{def:density-of-states}, $V(\tau)\le\varepsilon$ and $|\sigma(\tau)|\le PV(\tau)^2$ with \cref{def:shape-sigma}. There are $h\colon X\to[C^{-1},C]$ and $r\in[C^{-1}V(\tau),CV(\tau)]$ such that for all $x$ and real $\omega$, with $s=r+|\omega|^{1/3}$, \[s|v_x(\tau+\omega)-v_x(\tau)-h_x\Psi_r(\omega)|\le C|\omega|\] with \cref{def:scaled-shape-min}. For $|\omega|\le\delta$ also $s\le CV(\tau+\omega)$. -/)
  (proof := /-- Bound the support by \cref{lem:density-of-states-support-interval}. By \cref{thm:solution-cubic-branch}, $\alpha$ is comparable to $V(\tau)$. Take $k$ from \cref{prop:cubic-minimum-increment}, $r=\alpha/k$ and $h_x=k|\hat m_x(\tau)|f_x$ with \cref{def:saturated-perron}. Apply \cref{lem:minimum-increment-transfer} to the imaginary part of \cref{thm:solution-component-expansion}. The cone bound and the branch comparison give the lower bound on the average. For larger displacements use \cref{thm:qve-extended-holder,lem:minimum-increment-far}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_im_sub_scaledShapeMin_mul_le (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ)
    (P : ℝ) :
    ∃ ε δ H : ℝ, 0 < ε ∧ 0 < δ ∧ 1 ≤ H ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ τ ∈ (densityOfStates (profileKernel π S) a π).support,
        averageIm π S a τ ≤ ε → |shapeSigma π S a τ| ≤ P * averageIm π S a τ ^ 2 →
        ∃ (h : X → ℝ) (r : ℝ), (∀ x, H⁻¹ ≤ h x ∧ h x ≤ H) ∧
          H⁻¹ * averageIm π S a τ ≤ r ∧ r ≤ H * averageIm π S a τ ∧
          (∀ (x : X) (ω : ℝ),
            |(extendedSolution (profileKernel π S) a (τ + ω : ℝ) x).im -
              (extendedSolution (profileKernel π S) a τ x).im - h x * scaledShapeMin r ω| *
              (r + |ω| ^ (1 / 3 : ℝ)) ≤ H * |ω|) ∧
          ∀ ω : ℝ, |ω| ≤ δ → r + |ω| ^ (1 / 3 : ℝ) ≤ H * averageIm π S a (τ + ω : ℝ) := by
  obtain ⟨ε₁, δ₁, C, hε₁, hδ₁, hC, hbr⟩ :=
    exists_forall_isBranch_shapeComponent.{u} M A Φ (|A| + 2 * √M) ρ L
  obtain ⟨ε₂, δ₂, B, hε₂, hδ₂, hB, hinc⟩ :=
    exists_forall_norm_extendedSolution_sub_le.{u} M A Φ (|A| + 2 * √M) ρ L
  obtain ⟨δ₃, K, hδ₃, hK, hshape⟩ := IsBranch.exists_forall_minimum_increment C (|P| * C ^ 2)
  obtain ⟨D, hD⟩ := exists_forall_holderOnWith_extendedSolution.{u} M A Φ ρ L
  have hC0 := zero_lt_one.trans_le hC
  have hK0 := zero_lt_one.trans_le hK
  -- A small enough base value ensures r ≤ δ^(1/3) for the estimate at large displacements.
  set δ := min (min δ₁ δ₂) δ₃
  set q := δ ^ (1 / 3 : ℝ)
  have hq : 0 < q := by positivity
  set H := max (max (64 * K * C) (B * K))
    (max (2 * K ^ 2 * (B * (1 + K) + B * K)) (2 * (D + B * K) / q))
  have hlow : 64 * K * C ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have hCK : C * K ≤ H := by linarith [mul_pos hK0 hC0]
  have hBK : B * K ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨min (min ε₁ ε₂) (min (δ₃ / C) (q / (C * K))), δ, H, by positivity, by positivity,
    (one_le_mul_of_one_le_of_one_le hC hK).trans hCK, ?_⟩
  intro X _ π _ S a hQ τ hτ hv hσ
  simp only [le_min_iff] at hv
  obtain ⟨⟨hv₁, hv₂⟩, hv₃, hvq⟩ := hv
  have hR := abs_le.2 (support_densityOfStates_subset hQ.isProfile hQ.measurable hQ.abs_le hτ)
  obtain ⟨h, hcmp⟩ := hbr hQ τ hR hτ hv₁
  obtain ⟨hfac, hdiff⟩ := hinc hQ τ hR hv₂
  -- At zero displacement, the branch comparison relates the two base values.
  obtain ⟨hVα, hαV⟩ := hcmp 0 le_rfl
  rw [add_zero, h.map_zero, zero_im, add_zero] at hVα hαV
  set α := cubicAlpha π (extendedSolution (profileKernel π S) a τ) (saturatedPerron π S a τ)
  change averageIm π S a τ ≤ C * α at hVα
  change α ≤ C * averageIm π S a τ at hαV
  have hα := h.alpha_nonneg
  have hV : 0 ≤ averageIm π S a τ := nonneg_of_mul_nonneg_right (hα.trans hαV) hC0
  have hsmall : α ≤ δ₃ := hαV.trans ((le_div_iff₀' hC0).mp hv₃)
  have hσα : |shapeSigma π S a τ| ≤ |P| * C ^ 2 * α ^ 2 := by
    calc _ ≤ |P| * (C * α) ^ 2 := hσ.trans (by gcongr; exact le_abs_self P)
      _ = _ := by ring
  obtain ⟨k, hk, hk', hmodel⟩ := hshape h hsmall hσα
  -- The model gives the scale α/k and the component estimate gives the factor c x · k.
  have hk0 := (inv_pos.2 hK0).trans_le hk
  have hr : 0 ≤ α / k := by positivity
  have hrV : α / k ≤ C * K * averageIm π S a τ := by
    calc α / k ≤ α / K⁻¹ := by gcongr
      _ = α * K := by rw [div_inv_eq_mul]
      _ ≤ C * averageIm π S a τ * K := by gcongr
      _ = _ := by ring
  let c := fun x ↦ ‖extendedSolution (profileKernel π S) a τ x‖ * saturatedPerron π S a τ x
  have hB0 := zero_lt_one.trans_le hB
  have hc (x) : 0 ≤ c x := (inv_pos.2 hB0).le.trans (hfac x).1
  have hh (x) : c x * k ≤ B * K := mul_le_mul (hfac x).2 hk' hk0.le hB0.le
  refine ⟨fun x ↦ c x * k, α / k, fun x ↦ ⟨?_, (hh x).trans hBK⟩, ?_, hrV.trans (by gcongr), ?_⟩
  · refine (inv_anti₀ (mul_pos hB0 hK0) hBK).trans ?_
    rw [mul_inv]
    exact mul_le_mul (hfac x).1 hk (inv_pos.2 hK0).le (hc x)
  · rw [inv_mul_le_iff₀ ((mul_pos hC0 hK0).trans_le hCK)]
    calc averageIm π S a τ ≤ C * α := hVα
      _ = C * k * (α / k) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hk' hC0.le).trans hCK) hr
  -- Prove the error and the local lower bound together at each displacement.
  have := nonempty_of_isProbabilityMeasure π
  rw [← forall_and_right]
  intro x
  rw [← forall_and]
  intro ω
  simp only [averageIm, ofReal_add]
  have hnω : ‖(ω : ℂ)‖ = |ω| := norm_real ω
  rcases le_or_gt |ω| δ with hω | hω
  · simp only [δ, le_min_iff] at hω
    obtain ⟨⟨hω₁, hω₂⟩, hω₃⟩ := hω
    obtain ⟨_, h1, hcone, hn, hw, he⟩ := hmodel ω hω₁ hω₃
    have hd := (abs_im_le_norm _).trans (hdiff ω (by simp) (hnω.trans_le hω₂) x)
    rw [← ofReal_mul, sub_im, sub_im, im_mul_ofReal, mul_comm _ (c x), hnω,
      add_comm (_ ^ 2) (_ * ‖_‖)] at hd
    obtain ⟨hs, herr⟩ := abs_sub_scaledShapeMin_mul_le hα hK hk (hc x) (hfac x).2 hB0.le
      h1 hn hw he hd
    refine ⟨herr.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg _)), fun _ ↦ hs.trans ?_⟩
    have hY := (hcmp ω (by simp)).2
    have hW := nonneg_of_mul_nonneg_right ((h.im_nonneg ω (by simp)
      (hnω.trans_le hω₁)).trans hY) hC0
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hlow hW)
    linarith only [mul_le_mul_of_nonneg_left hcone hK0.le, mul_le_mul_of_nonneg_left hY hK0.le]
  · have hrq : α / k ≤ q := hrV.trans ((le_div_iff₀' (mul_pos hC0 hK0)).mp hvq)
    have hd := (hD hQ x).dist_le (x := τ + (ω : ℂ)) (y := τ) (by simp) (by simp)
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, hnω, NNReal.coe_inv, NNReal.coe_ofNat,
      ← one_div] at hd
    have him := (abs_im_le_norm _).trans hd
    rw [sub_im] at him
    have ht : q ≤ |ω| ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hω.le (by norm_num)
    refine ⟨(abs_sub_scaledShapeMin_mul_le_of_le hr hrq hq ht (mul_nonneg (hc x) hk0.le)
      (hh x) D.coe_nonneg him).trans ?_, fun hle ↦ (hω.not_ge hle).elim⟩
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _)

end QVE

end

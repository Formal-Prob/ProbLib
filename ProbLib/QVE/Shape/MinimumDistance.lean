/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Cubic.Regularity
public import ProbLib.QVE.Regularity.Extension

import Architect
import Mathlib.MeasureTheory.Integral.Average
import ProbLib.Analysis.Cubic.MinimumBranchShape
import ProbLib.QVE.Shape.MinimumExpansion

/-!
# Distance between small minima of the density

Between two small approximate minima at least one coordinate has a nonpositive increment
from the point of higher average density to the other point. The pointwise expansion at
the first point then bounds the distance in terms of the smaller average density.

## Main statements

* `QVE.exists_forall_le_dist_or_dist_le` gives the dichotomy of Corollary 9.4.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Proposition 9.3 and Corollary 9.4.
-/

public section

open MeasureTheory ProbabilityTheory Set Complex CubicEquation
open scoped ENNReal NNReal

universe u

namespace QVE

/-- **Corollary 9.4.** Two small approximate minima are far apart or within a constant
times the fourth power of the smaller density. If either density vanishes, the nearby
points must coincide. -/
@[blueprint "cor:minimum-distance"
  (title := /-- Distance between small approximate minima -/)
  (statement := /-- For $M,A,\Phi,\rho,L,P$ there are $\varepsilon,\delta>0$ and $C$ as follows. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. For two points $\tau_i$ in the support of \cref{def:density-of-states}, let $v_i$ be their densities from \cref{def:qve-density-at}. If $v_i\le\varepsilon$ and $|\sigma(\tau_i)|\le Pv_i^2$ for both points, \cref{def:shape-sigma}, then $|\tau_1-\tau_2|\ge\delta$ or $|\tau_1-\tau_2|\le C\min(v_1,v_2)^4$. -/)
  (proof := /-- Write $V$ for \cref{def:qve-average-im}, equal to $\pi$ times the density. Moving from the higher density to the lower one gives a nonpositive average increment. Some coordinate therefore has nonpositive increment by integrability, \cref{thm:qve-extended-solves,lem:qve-perturbed-integrable}. Apply \cref{thm:density-shape-minimum} at this coordinate for nearby points. By \cref{lem:minimum-nonpositive-increment}, $|\omega|$ is bounded by a constant times $(r+|\omega|^{1/3})^4$. The same expansion bounds $r+|\omega|^{1/3}$ by a constant times the smaller density. -/)
  (latexEnv := "corollary")]
theorem exists_forall_le_dist_or_dist_le (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) (P : ℝ) :
    ∃ ε δ C : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ τ₁ ∈ (densityOfStates (profileKernel π S) a π).support,
      ∀ τ₂ ∈ (densityOfStates (profileKernel π S) a π).support,
        densityAt (profileKernel π S) a π τ₁ ≤ ε → densityAt (profileKernel π S) a π τ₂ ≤ ε →
        |shapeSigma π S a τ₁| ≤ P * densityAt (profileKernel π S) a π τ₁ ^ 2 →
        |shapeSigma π S a τ₂| ≤ P * densityAt (profileKernel π S) a π τ₂ ^ 2 →
        δ ≤ |τ₁ - τ₂| ∨ |τ₁ - τ₂| ≤ C * min (densityAt (profileKernel π S) a π τ₁)
          (densityAt (profileKernel π S) a π τ₂) ^ 4 := by
  obtain ⟨ε, δ, H, hε, hδ, hH, hmin⟩ :=
    exists_forall_abs_im_sub_scaledShapeMin_mul_le.{u} M A Φ ρ L (P * Real.pi⁻¹ ^ 2)
  have hπ := Real.pi_pos
  have hH0 := zero_lt_one.trans_le hH
  set C := 675 * H ^ 2 * (H * Real.pi) ^ 4
  refine ⟨Real.pi⁻¹ * ε, δ, C, by positivity, hδ, ?_⟩
  intro X _ π _ S a hQ τ₁ hτ₁ τ₂ hτ₂ hv₁ hv₂ hσ₁ hσ₂
  refine or_iff_not_imp_left.mpr fun hfar ↦ ?_
  have hnear := (lt_of_not_ge hfar).le
  have hm (t : ℝ) := isBoundedSolution_extendedSolution hQ trivial (z := (t : ℂ)) (by simp)
  have hint (t : ℝ) := ((hm t).integrable π).im
  let v := densityAt (profileKernel π S) a π
  have hnorm (t : ℝ) : v t = Real.pi⁻¹ * averageIm π S a t := rfl
  have dist_le_of_densityAt_le (s t : ℝ)
      (hs : s ∈ (densityOfStates (profileKernel π S) a π).support)
      (hv : v s ≤ Real.pi⁻¹ * ε) (hσ : |shapeSigma π S a s| ≤ P * v s ^ 2)
      (hle : v t ≤ v s) (hst : |t - s| ≤ δ) : |t - s| ≤ C * v t ^ 4 := by
    rw [hnorm] at hv hσ
    rw [hnorm, hnorm] at hle
    have hV := le_of_mul_le_mul_left hv (inv_pos.2 hπ)
    obtain ⟨x, hx⟩ := exists_le_integral ((hint t).sub (hint s))
    rw [integral_sub' (hint t) (hint s)] at hx
    have hdiff := hx.trans (sub_nonpos.mpr (le_of_mul_le_mul_left hle (inv_pos.2 hπ)))
    rw [mul_pow, ← mul_assoc] at hσ
    obtain ⟨_, r, hh, hrV, _, hexp, hlow⟩ := hmin hQ s hs hV hσ
    have hr := (mul_nonneg (inv_pos.2 hH0).le (integral_nonneg (hm s).im_nonneg)).trans hrV
    have herr := hexp x (t - s)
    have hsize := hlow (t - s) hst
    rw [add_sub_cancel] at hsize herr
    calc |t - s| ≤ 675 * H ^ 2 * (r + |t - s| ^ (1 / 3 : ℝ)) ^ 4 :=
            abs_le_pow_four_of_nonpos_increment hr hH0 (hh x).1 hdiff herr
      _ ≤ 675 * H ^ 2 * (H * averageIm π S a t) ^ 4 := by gcongr
      _ = C * v t ^ 4 := by rw [hnorm]; unfold C; field_simp
  rcases le_total (v τ₁) (v τ₂) with h | h
  · rw [min_eq_left h]
    exact dist_le_of_densityAt_le τ₂ τ₁ hτ₂ hv₂ hσ₂ h hnear
  · rw [min_eq_right h, abs_sub_comm]
    exact dist_le_of_densityAt_le τ₁ τ₂ hτ₁ hv₁ hσ₁ h (by rwa [abs_sub_comm])

end QVE

end

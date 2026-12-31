/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.EdgeSize
public import ProbLib.QVE.Cubic.Regularity

import Architect
import ProbLib.Analysis.Cubic.ConeBranch
import ProbLib.QVE.Shape.SolutionBranch

/-!
# The solution at a point of small density and at an edge of the support

Let `τ₀` be a point of the support of the density of states at which the density is small, and `σ = σ(τ₀)`.
The average of the imaginary part of the solution at `τ₀ + w` is at least a multiple of its value at `τ₀`
plus `edgeSize (|σ|³) ‖w‖`, on the side `σ Re w ≥ 0`, and on both sides if `‖w‖` is at least a multiple of
`|σ|³`. If the density vanishes at `τ₀`, there is an upper bound of the same form for all small `w` in the
closed upper half-plane. Hence a gap of the support next to `τ₀` is on the side opposite to the sign of `σ`,
and its length is at most a multiple of `|σ|³` if it is short, see `QVE.IsShapeData.sigma_mul_neg_and_abs_lt`.

## Main statements

* `QVE.exists_forall_le_integral_im`: the lower bound at a point of small density.
* `QVE.exists_forall_integral_im_comparable_edge`: the two bounds at an edge.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.6 and Section 9.2.
-/

public section

open CubicEquation MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal

namespace QVE

universe u

/-- **Lower bound for the solution at a point of small density.** Here `σ` is `QVE.shapeSigma`. The point
`τ₀` can be an edge, a cusp, or a point where the density is positive and small, and no relation between the
density and `σ` is assumed. The condition on `w` cannot be omitted: there can be a gap of the support on the
side `σ Re w < 0`. -/
@[blueprint "thm:solution-lower-bound"
  (title := /-- Lower bound at a point of small density -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there are $\varepsilon,\delta>0$ and $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. For $\operatorname{Im}z\ge0$ let $V(z)=\int\operatorname{Im}\hat m(z)\,d\pi$, \cref{def:qve-extended-solution}. Let $\tau_0\in[-R,R]$ be a point of the support of the density of states, \cref{def:density-of-states}, with $V(\tau_0)\le\varepsilon$. Let $\sigma=\sigma(\tau_0)$, \cref{def:shape-sigma}, and let $\Psi=\Psi_{|\sigma|^3}$ be the function of \cref{def:edge-size}. If $\operatorname{Im}w\ge0$, $|w|\le\delta$, and $\sigma\operatorname{Re}w\ge0$ or $|w|\ge C|\sigma|^3$, then $V(\tau_0+w)\ge C^{-1}(V(\tau_0)+\Psi(|w|))$. -/)
  (proof := /-- By \cref{thm:solution-cubic-branch}, $V(\tau_0+w)$ is comparable to $\alpha+\operatorname{Im}\Theta(w)$ for a cubic branch $\Theta$, and with $w=0$, $V(\tau_0)$ is comparable to $\alpha$. Apply \cref{thm:cubic-edge-lower}. The function of \cref{def:edge-size} is nonnegative by \cref{lem:edge-size-pow}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_le_integral_im (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ ε δ C : ℝ, 0 < ε ∧ 0 < δ ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ τ₀ : ℝ, |τ₀| ≤ R → τ₀ ∈ (densityOfStates (profileKernel π S) a π).support →
        ∫ x, (extendedSolution (profileKernel π S) a τ₀ x).im ∂π ≤ ε →
        ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ δ →
          (0 ≤ shapeSigma π S a τ₀ * w.re ∨ C * |shapeSigma π S a τ₀| ^ 3 ≤ ‖w‖) →
          C⁻¹ * (∫ x, (extendedSolution (profileKernel π S) a τ₀ x).im ∂π +
              edgeSize (|shapeSigma π S a τ₀| ^ 3) ‖w‖) ≤
            ∫ x, (extendedSolution (profileKernel π S) a (τ₀ + w) x).im ∂π := by
  obtain ⟨ε₁, δ₁, C, hε₁, hδ₁, hC, hbr⟩ :=
    exists_forall_isBranch_shapeComponent.{u} M A Φ R ρ L
  obtain ⟨δ₂, κ, hδ₂, hκ, hlow⟩ := IsBranch.exists_forall_edgeSize_le C
  have hC0 : 0 < C := by linarith
  have hκ' := inv_pos.2 hκ
  have h5 : 1 ≤ 10 ^ 5 * C ^ 5 := by linarith [one_le_pow₀ hC (n := 5)]
  have h6 : 0 ≤ C * (κ⁻¹ * C) := by positivity
  refine ⟨min ε₁ (δ₂ / C), min δ₁ δ₂, 10 ^ 5 * C ^ 5 + C * (κ⁻¹ * C), by positivity,
    by positivity, by linarith, ?_⟩
  intro X _ π _ S a hQ τ₀ hτR hτs hv w hw hwδ hor
  obtain ⟨h, hcmp⟩ := hbr hQ τ₀ hτR hτs (hv.trans (min_le_left _ _))
  set α := cubicAlpha π (extendedSolution (profileKernel π S) a τ₀) (saturatedPerron π S a τ₀)
  obtain ⟨h1, h2⟩ := hcmp 0 le_rfl
  rw [add_zero, h.map_zero, zero_im, add_zero] at h1 h2
  have h4 := (hcmp w hw).2
  set v := ∫ x, (extendedSolution (profileKernel π S) a τ₀ x).im ∂π
  set V := ∫ x, (extendedSolution (profileKernel π S) a (τ₀ + w) x).im ∂π
  set σ := shapeSigma π S a τ₀
  have hσ3 : 0 ≤ |σ| ^ 3 := by positivity
  have hE := (edgeSize_nonneg_and_pow hσ3 (norm_nonneg w)).1
  have hα : α ≤ δ₂ := h2.trans (by
    rw [mul_comm, ← le_div_iff₀ hC0]; exact hv.trans (min_le_right _ _))
  have h8 := (hlow h hα w hw (hwδ.trans (min_le_left _ _)) (hwδ.trans (min_le_right _ _))
    (hor.imp_right fun h9 ↦ (mul_le_mul_of_nonneg_right (by linarith) hσ3).trans h9)).trans h4
  have hα0 := h.alpha_nonneg
  have hV : 0 ≤ V := (mul_nonneg_iff_of_pos_left hC0).1 (le_trans (by positivity) h8)
  rw [inv_mul_le_iff₀ (by linarith)]
  calc v + edgeSize (|σ| ^ 3) ‖w‖ ≤ C * (α + edgeSize (|σ| ^ 3) ‖w‖) := by
        linarith [le_mul_of_one_le_left hE hC]
    _ ≤ C * (κ⁻¹ * (C * V)) := by
        gcongr
        rw [← div_eq_inv_mul, le_div_iff₀ hκ, mul_comm]; exact h8
    _ = C * (κ⁻¹ * C) * V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hV

/-- **The solution at an edge.** Here `σ` is `QVE.shapeSigma`. The two bounds hold with one constant that
depends only on the parameters of the equation. If `σ = 0`, the density has a cubic root cusp at `τ₀`, and
both bounds hold for all small `w`. -/
@[blueprint "thm:solution-near-edge"
  (title := /-- The solution at an edge -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there are $\delta>0$ and $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. For $\operatorname{Im}z\ge0$ let $V(z)=\int\operatorname{Im}\hat m(z)\,d\pi$, \cref{def:qve-extended-solution}. Let $\tau_0\in[-R,R]$ be a point of the support of the density of states, \cref{def:density-of-states}, with $V(\tau_0)=0$. Let $\sigma=\sigma(\tau_0)$, \cref{def:shape-sigma}, and let $\Psi=\Psi_{|\sigma|^3}$ be the function of \cref{def:edge-size}. If $\operatorname{Im}w\ge0$ and $|w|\le\delta$, then $V(\tau_0+w)\le C\Psi(|w|)$. If moreover $\sigma\operatorname{Re}w\ge0$ or $|w|\ge C|\sigma|^3$, then $V(\tau_0+w)\ge C^{-1}\Psi(|w|)$. -/)
  (proof := /-- By \cref{thm:solution-cubic-branch}, $V(\tau_0+w)$ is comparable to $\alpha+\operatorname{Im}\Theta(w)$ for a cubic branch $\Theta$. With $w=0$ this gives $\alpha=0$, and the upper bound is \cref{thm:cubic-edge-upper}. The lower bound is \cref{thm:solution-lower-bound} with $V(\tau_0)=0$. The function of \cref{def:edge-size} is nonnegative by \cref{lem:edge-size-pow}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_integral_im_comparable_edge (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ τ₀ : ℝ, |τ₀| ≤ R → τ₀ ∈ (densityOfStates (profileKernel π S) a π).support →
        ∫ x, (extendedSolution (profileKernel π S) a τ₀ x).im ∂π = 0 →
        ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ δ →
          ∫ x, (extendedSolution (profileKernel π S) a (τ₀ + w) x).im ∂π ≤
            C * edgeSize (|shapeSigma π S a τ₀| ^ 3) ‖w‖ ∧
          (0 ≤ shapeSigma π S a τ₀ * w.re ∨ C * |shapeSigma π S a τ₀| ^ 3 ≤ ‖w‖ →
            C⁻¹ * edgeSize (|shapeSigma π S a τ₀| ^ 3) ‖w‖ ≤
              ∫ x, (extendedSolution (profileKernel π S) a (τ₀ + w) x).im ∂π) := by
  obtain ⟨ε₁, δ₁, C, hε₁, hδ₁, hC, hbr⟩ :=
    exists_forall_isBranch_shapeComponent.{u} M A Φ R ρ L
  obtain ⟨ε₂, δ₂, D, hε₂, hδ₂, hD, hlow⟩ := exists_forall_le_integral_im.{u} M A Φ R ρ L
  obtain ⟨δ₃, K, hδ₃, hK, hupp⟩ := IsBranch.exists_forall_norm_le_edgeSize C
  have h6 : 0 ≤ C * K := by positivity
  refine ⟨min δ₁ (min δ₂ δ₃), C * K + D, by positivity, by linarith, ?_⟩
  intro X _ π _ S a hQ τ₀ hτR hτs hv w hw hwδ
  obtain ⟨h, hcmp⟩ := hbr hQ τ₀ hτR hτs (hv.trans_le hε₁.le)
  have hlow' := hlow hQ τ₀ hτR hτs (hv.trans_le hε₂.le) w hw
    ((hwδ.trans (min_le_right _ _)).trans (min_le_left _ _))
  set α := cubicAlpha π (extendedSolution (profileKernel π S) a τ₀) (saturatedPerron π S a τ₀)
  have hα : α = 0 := by
    have h2 := (hcmp 0 le_rfl).2
    rw [add_zero, h.map_zero, zero_im, add_zero, hv, mul_zero] at h2
    exact le_antisymm h2 h.alpha_nonneg
  have h3 := (hcmp w hw).1
  rw [hα] at h
  rw [hα, zero_add] at h3
  rw [hv, zero_add] at hlow'
  set V := ∫ x, (extendedSolution (profileKernel π S) a (τ₀ + w) x).im ∂π
  set σ := shapeSigma π S a τ₀
  have hσ3 : 0 ≤ |σ| ^ 3 := by positivity
  have hE := (edgeSize_nonneg_and_pow hσ3 (norm_nonneg w)).1
  refine ⟨?_, fun hor ↦ le_trans ?_ (hlow' (hor.imp_right fun h9 ↦
    (mul_le_mul_of_nonneg_right (by linarith) hσ3).trans h9))⟩
  · have h8 := ((le_abs_self _).trans (abs_im_le_norm _)).trans (hupp h w hw
      (hwδ.trans (min_le_left _ _)) ((hwδ.trans (min_le_right _ _)).trans (min_le_right _ _)))
    calc V ≤ C * (K * edgeSize (|σ| ^ 3) ‖w‖) := h3.trans (by gcongr)
      _ = C * K * edgeSize (|σ| ^ 3) ‖w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hE
  · gcongr
    linarith

end QVE

end

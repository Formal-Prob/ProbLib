/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.Shape
public import ProbLib.QVE.Shape.Data
public import ProbLib.QVE.Shape.SolutionBranch

import Architect
import ProbLib.Analysis.Cubic.CubeRoot
import ProbLib.Analysis.Cubic.EdgeBranchShape
import ProbLib.QVE.Shape.ComponentExpansion
import ProbLib.QVE.Shape.GapAsymptotics
import ProbLib.QVE.Shape.Support

/-!
# The shape of the density at an edge

Let `e` be an end point of a gap of length `Δ` in the support of the density of states. On the side
of the support the density at every `x ∈ X` is `h x * Δ ^ (1 / 3) * shapeEdge (ω / Δ)` at distance
`ω` from `e`, up to an error of quadratic order. The factor `h x` is bounded from both sides and
does not depend on `ω`. The constants do not depend on `Δ`, so the result describes the transition
from a square root for `ω ≪ Δ` to a cube root for `ω ≫ Δ`. At the two extreme edges of the support
the same holds with `Δ = 1`.

For a short gap the model cubic is compared with the solution, and the gap of the model is replaced
by the true gap with `QVE.exists_forall_abs_modelGap_sub_le`. If the gap is not short, then the
coefficient `σ` is bounded below, and the density is a square root to leading order.

For a short gap the two squared scalar coefficients are both within `O(Δ^(1/3))` of
`3 θ² / Δ^(2/3)`, where `θ` is the increment across the gap in the cubic equation. They are bounded
away from zero. The weights `|m| f` are Hölder continuous with exponent one third.

## Main definitions

* `QVE.edgeAmplitude`: the pointwise factor in the expansion.

## Main statements

* `QVE.exists_forall_abs_edgeAmplitude_sub_le`: matching of the amplitudes across a gap.
* `QVE.exists_forall_abs_im_sub_shapeEdge_le`: the shape at one edge with this amplitude.
* `QVE.eq_edgeAmplitude_of_abs_im_sub_le`: a local expansion determines the amplitude.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.6 (ii) and Proposition 9.8 (i).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Complex CubicEquation
open scoped ENNReal NNReal Topology

namespace QVE

universe u

/-! ### The amplitude -/

/-- The coefficient of the scaled edge shape in the imaginary part of the solution. For the density
divide it by `π`. It is zero if the gap, the integral or `σ` vanishes, including when the integrand
is not integrable. -/
@[blueprint "def:qve-edge-amplitude"
  (title := /-- Edge amplitude -/)
  (statement := /-- At a real point $e$ put $w_x=|\hat m_x(e)|f_x(e)$ using \cref{def:qve-extended-solution,def:saturated-perron} and $c=\int w\,d\pi$. For a gap of length $\Delta$ define $h_x(e,\Delta)=3\sqrt{c/|\sigma(e)|}\,\Delta^{1/6}w_x$, with $\sigma$ from \cref{def:shape-sigma}. -/)]
noncomputable def edgeAmplitude {X : Type*} [MeasurableSpace X] (π : Measure X) [SFinite π]
    (S : X → X → ℝ) (a : X → ℝ) (e Δ : ℝ) (x : X) : ℝ :=
  let w := fun y ↦ ‖extendedSolution (profileKernel π S) a e y‖ * saturatedPerron π S a e y
  3 * √((∫ y, w y ∂π) / |shapeSigma π S a e|) * Δ ^ (1 / 6 : ℝ) * w x

/-! ### The cubic branch at an edge -/

/-- For shape data with δ > 0 and C ≥ 1 at the largest support point, bound the height
above and the density below at distances of order x² for x > 0 with 3x² ≤ δ. -/
-- leanbrowse: supporting = extreme edge shape
@[blueprint "lem:edge-comparison-shape"
  (title := /-- Square-root bounds at the right edge -/)
  (statement := /-- For fixed shape parameters $\delta>0,C\ge1$ there are $U\ge1,c>0$ such that for any \cref{def:shape-data} with largest support point $e$, if $x>0$ and $3x^2\le\delta$, then $V(e+3ix^2)\le Ux$ and $V(r)\ge cx$ for $x^2/4\le e-r\le x^2$. -/)
  (proof := /-- Apply \cref{lem:edge-sigma-gap} to the empty interval to the right. The coefficient is negative and its modulus bounded below. Substitute in \cref{def:edge-size}. -/)
  (latexEnv := "lemma")]
theorem exists_forall_rightEdge_shape {δ C : ℝ} (hδ : 0 < δ) (hC : 1 ≤ C) :
    ∃ U c : ℝ, 1 ≤ U ∧ 0 < c ∧ ∀ {V σ : ℂ → ℝ} {μ : Measure ℝ},
      IsShapeData V σ μ δ C → ∀ {e : ℝ}, IsGreatest μ.support e →
      ∀ {x : ℝ}, 0 < x → 3 * x ^ 2 ≤ δ →
      V (e + (3 * x ^ 2 : ℝ) * I) ≤ U * x ∧
      ∀ r ∈ Icc (e - x ^ 2) (e - x ^ 2 / 4), c * x ≤ V r := by
  let a := (δ / (2 * C)) ^ (1 / 6 : ℝ)
  let b := (C ^ 3 + 1) ^ (1 / 6 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  refine ⟨max 1 (2 * C / a), C⁻¹ / (2 * b), le_max_left _ _, by positivity, ?_⟩
  intro V σ μ h e he x hx hxδ
  obtain ⟨hv, hs, hm⟩ := h.sigma_of_gap (s := -1) (Δ := 1) (by norm_num)
    one_pos he.1 fun r hr hr' ↦ by linarith [he.2 hr', hr.1]
  rw [min_eq_right h.delta_le_one] at hm
  constructor
  · let z : ℂ := (3 * x ^ 2 : ℝ) * I
    have hn : ‖z‖ = 3 * x ^ 2 := by
      unfold z
      rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    have hz : 0 ≤ z.im := by unfold z; rw [im_ofReal_mul, I_im]; positivity
    have hu := (h.edge e he.1 hv z hz (hn.trans_le hxδ)).1
    rw [hn, edgeSize, ← Real.sqrt_eq_rpow] at hu
    have h₁ : √(3 * x ^ 2) ≤ 2 * x := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
    have h₂ : a ≤ (|σ e| ^ 3 + 3 * x ^ 2) ^ (1 / 6 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      exact ((div_le_iff₀ (by positivity)).2 (by linarith : δ ≤ |σ e| ^ 3 * (2 * C))).trans
        (by nlinarith)
    refine hu.trans ?_
    calc _ ≤ C * (2 * x / a) := by gcongr
      _ = 2 * C / a * x := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · intro r hr
    have h₁ : x ^ 2 / 4 ≤ e - r := by linarith [hr.2]
    have h₂ : e - r ≤ x ^ 2 := by linarith [hr.1]
    have hn : ‖((r - e : ℝ) : ℂ)‖ = e - r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith)]; ring
    have hs0 : σ e ≤ 0 := by linarith
    have hr0 : r - e ≤ 0 := by nlinarith
    have hl := (h.edge e he.1 hv (r - e : ℝ) (by simp) (hn.trans_le (by nlinarith))).2
      (.inl (by rw [ofReal_re]; exact mul_nonneg_of_nonpos_of_nonpos hs0 hr0))
    rw [hn, ofReal_sub, add_sub_cancel, edgeSize, ← Real.sqrt_eq_rpow] at hl
    have h₃ : x / 2 ≤ √(e - r) := Real.le_sqrt_of_sq_le (by nlinarith)
    have h₄ : (|σ e| ^ 3 + (e - r)) ^ (1 / 6 : ℝ) ≤ b := by
      have : 0 < e - r := by nlinarith
      refine Real.rpow_le_rpow (by positivity) (add_le_add ?_ (by nlinarith [h.delta_le_one]))
        (by norm_num)
      gcongr
      exact h.abs_sigma_le e he.1
    have : 0 < e - r := by nlinarith
    refine le_trans ?_ hl
    rw [show C⁻¹ / (2 * b) * x = C⁻¹ * (x / 2 / b) by ring]
    gcongr

/-- A property of both ends of every short gap, for a gap that is given by one end and a direction.
-/
@[blueprint "lem:gap-from-one-end"
  (title := /-- A gap from one end -/)
  (statement := /-- Let $T\subset\mathbb R$, and let $P(u,t-u)$ and $P(t,t-u)$ hold for all $u<t\le u+\delta$ in $T$ with $(u,t)\cap T=\emptyset$. If $|s|=1$, $0<\Delta\le\delta$, $e,e-s\Delta\in T$ and $e-sr\notin T$ for $0<r<\Delta$, then $P(e,\Delta)$. -/)
  (proof := /-- For $s=1$ take the gap $(e-\Delta,e)$, and for $s=-1$ take $(e,e+\Delta)$. -/)
  (latexEnv := "lemma")]
private theorem of_gap {T : Set ℝ} {δ : ℝ} {P : ℝ → ℝ → Prop}
    (h : ∀ u t : ℝ, u < t → t - u ≤ δ → u ∈ T → t ∈ T → (∀ r ∈ Ioo u t, r ∉ T) →
      ∀ e : ℝ, e = u ∨ e = t → P e (t - u)) {e s Δ : ℝ} (hs : |s| = 1) (hΔ : 0 < Δ)
    (hΔδ : Δ ≤ δ) (he : e ∈ T) (he' : e - s * Δ ∈ T) (hgap : ∀ r ∈ Ioo 0 Δ, e - s * r ∉ T) :
    P e Δ := by
  rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
  · rw [one_mul] at he'
    have h1 := h (e - Δ) e (by linarith) (by linarith) he' he (fun r hr ↦ by
      have := hgap (e - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      rwa [one_mul, sub_sub_cancel] at this) e (.inr rfl)
    rwa [sub_sub_cancel] at h1
  · rw [neg_one_mul, sub_neg_eq_add] at he'
    have h1 := h e (e + Δ) (by linarith) (by linarith) he he' (fun r hr ↦ by
      have := hgap (r - e) ⟨by linarith [hr.1], by linarith [hr.2]⟩
      rwa [neg_one_mul, sub_neg_eq_add, add_sub_cancel] at this) e (.inl rfl)
    rwa [add_sub_cancel_left] at h1

/-- The hypotheses of `IsBranch.exists_forall_abs_im_sub_shapeEdge_le` hold at the end of a gap. -/
@[blueprint "prop:edge-branch-data"
  (title := /-- The cubic branch at the end of a gap -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there are $\delta>0$, $C$, $D,G,B\ge1$ and $g>0$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $v_x(\tau)=\operatorname{Im}\hat m_x(\tau)$, \cref{def:qve-extended-solution}. Let $e$ be in the support of the density of states, \cref{def:density-of-states}, $s\in\{1,-1\}$ and $\Delta>0$, and suppose that $e-sr$ is not in the support for $0<r<\Delta$. Suppose also that $e-s\Delta$ is in the support, or that $\Delta=1$. Then $|e|\le|A|+2\sqrt M$, $\int v_x(e)\,\pi(dx)=0$, $\sigma(e)s>0$, \cref{def:shape-sigma}, and $\Delta\le\min(B,G|\sigma(e)|^3)$. The function $\Theta$ of \cref{def:shape-component} is a cubic branch with constant $C$ and $\alpha=0$ on the half-disc of radius $\delta$, \cref{def:cubic-branch}, where $\tau=\psi-\sigma(e)^2$ with $\psi$ of \cref{def:qve-cubic-psi} and $c=\int|\hat m(e)|f\,d\pi$ with $f$ of \cref{def:saturated-perron}. Finally $\Delta\ge g$, or $\tau\ge D^{-1}$, $D\Delta^{1/3}\le\frac14$ and $|\hat\Delta-\Delta|\le D\Delta^{4/3}$ for the model gap $\hat\Delta$ of \cref{def:model-gap}. -/)
  (proof := /-- By \cref{lem:edge-sigma-gap}, with the shape data of \cref{thm:shape-data-exists}, the density vanishes at $e$, $\sigma(e)$ has the sign of $s$, and $\Delta$ is at most a multiple of $|\sigma(e)|^3$, since $\Delta$ is bounded by \cref{lem:density-of-states-support-interval}. The function $\Theta$ is a cubic branch by \cref{thm:solution-cubic-branch}, which also gives $\alpha=0$. For a short gap the model gap is close to $\Delta$ by \cref{thm:gap-length-asymptotics,lem:gap-from-one-end}. Use \cref{lem:cubic-real-cbrt} for the smallness of $\Delta^{1/3}$. -/)
  (latexEnv := "proposition")]
private theorem exists_forall_edge_branch (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ δ C D G B g : ℝ, 0 < δ ∧ 1 ≤ D ∧ 1 ≤ G ∧ 1 ≤ B ∧ 0 < g ∧
      ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ e s Δ : ℝ, |s| = 1 → 0 < Δ → e ∈ (densityOfStates (profileKernel π S) a π).support →
        (∀ r ∈ Ioo 0 Δ, e - s * r ∉ (densityOfStates (profileKernel π S) a π).support) →
        (e - s * Δ ∈ (densityOfStates (profileKernel π S) a π).support ∨ Δ = 1) →
        let σ := shapeSigma π S a e
        let τ := cubicPsi π S (extendedSolution (profileKernel π S) a e)
          (saturatedPerron π S a e) - σ ^ 2
        let c := ∫ x, ‖extendedSolution (profileKernel π S) a e x‖ * saturatedPerron π S a e x ∂π
        |e| ≤ |A| + 2 * √M ∧ ∫ x, (extendedSolution (profileKernel π S) a e x).im ∂π = 0 ∧
          cubicAlpha π (extendedSolution (profileKernel π S) a e) (saturatedPerron π S a e) = 0 ∧
          0 < σ * s ∧ Δ ≤ B ∧ Δ ≤ G * |σ| ^ 3 ∧
          IsBranch (shapeComponent π S a e) 0 σ τ c δ C ∧
          (g ≤ Δ ∨ D⁻¹ ≤ τ ∧ D * Δ ^ (1 / 3 : ℝ) ≤ 1 / 4 ∧
            |modelGap σ τ c - Δ| ≤ D * Δ ^ (4 / 3 : ℝ)) := by
  set R := |A| + 2 * √M
  have hR : 0 ≤ R := by positivity
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hdata⟩ := exists_forall_isShapeData.{u} M A Φ ρ L
  obtain ⟨ε₂, δ₂, C₂, hε₂, hδ₂, hC₂, hbr⟩ :=
    exists_forall_isBranch_shapeComponent.{u} M A Φ R ρ L
  obtain ⟨δ₃, D, hδ₃, hD, hgapA⟩ := exists_forall_abs_modelGap_sub_le.{u} M A Φ ρ L
  have hD0 : 0 < D := by linarith
  have hBδ : 0 ≤ (2 * R + 1) / δ₁ := by positivity
  refine ⟨δ₂, C₂, D, (1 + (2 * R + 1) / δ₁) * (2 * C₁), 2 * R + 1, min δ₃ ((4 * D)⁻¹ ^ 3), hδ₂, hD,
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith), by linarith, by positivity, ?_⟩
  intro X _ π _ S a hQ e s Δ hs hΔ he hgap hend σ τ c
  obtain ⟨hV, hσs, hmin⟩ := (hdata hQ).sigma_of_gap hs hΔ he hgap
  have hsub {t : ℝ} (ht : t ∈ (densityOfStates (profileKernel π S) a π).support) : |t| ≤ R :=
    abs_le.2 (support_densityOfStates_subset hQ.isProfile hQ.measurable hQ.abs_le ht)
  have hΔB : Δ ≤ 2 * R + 1 := by
    rcases hend with h1 | h1
    · have h2 : |s * Δ| ≤ 2 * R := by
        rw [show s * Δ = e - (e - s * Δ) by ring]
        exact (abs_sub _ _).trans (by linarith [hsub he, hsub h1])
      rw [abs_mul, hs, one_mul, abs_of_pos hΔ] at h2
      linarith
    · linarith
  obtain ⟨h, hcmp⟩ := hbr hQ e (hsub he) he (hV.le.trans hε₂.le)
  have hα : cubicAlpha π (extendedSolution (profileKernel π S) a e) (saturatedPerron π S a e) =
      0 := by
    have h1 := (hcmp 0 le_rfl).2
    rw [add_zero, h.map_zero, zero_im, add_zero, hV, mul_zero] at h1
    exact h1.antisymm h.alpha_nonneg
  refine ⟨hsub he, hV, hα, hσs, hΔB, ?_, hα ▸ h, (le_or_gt _ Δ).imp_right fun h1 ↦ ?_⟩
  · rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmin (by positivity))
    rcases min_choice Δ δ₁ with h1 | h1 <;> rw [h1]
    · exact le_mul_of_one_le_left hΔ.le (by linarith)
    · rw [add_mul, div_mul_cancel₀ _ hδ₁.ne']
      linarith
  have h2 := h1.le.trans (min_le_right _ _)
  have h3 : e - s * Δ ∈ (densityOfStates (profileKernel π S) a π).support := by
    refine hend.resolve_right fun h3 ↦ not_lt.2 ?_ h1
    exact h3 ▸ (min_le_right _ _).trans
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith)))
  obtain ⟨h4, h5⟩ := of_gap (P := fun e l ↦ D⁻¹ ≤ cubicPsi π S
      (extendedSolution (profileKernel π S) a e) (saturatedPerron π S a e) -
        shapeSigma π S a e ^ 2 ∧ |modelGap (shapeSigma π S a e) (cubicPsi π S
      (extendedSolution (profileKernel π S) a e) (saturatedPerron π S a e) -
        shapeSigma π S a e ^ 2) (∫ x, ‖extendedSolution (profileKernel π S) a e x‖ *
          saturatedPerron π S a e x ∂π) - l| ≤ D * l ^ (4 / 3 : ℝ))
    (fun u t hut hd hu ht hgap e he ↦ by
      obtain ⟨-, θ, hθ⟩ := hgapA hQ u t hut hd hu ht hgap
      exact ⟨(hθ e he).1, (hθ e he).2.1⟩) hs hΔ (h1.le.trans (min_le_left _ _)) he h3 hgap
  have h6 : Δ ^ (1 / 3 : ℝ) ≤ (4 * D)⁻¹ :=
    le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (by rwa [rpow_third_pow hΔ.le])
  refine ⟨h4, ?_, h5⟩
  calc D * Δ ^ (1 / 3 : ℝ) ≤ D * (4 * D)⁻¹ := by gcongr
    _ = 1 / 4 := by field_simp

/-! ### The one-edge expansion -/

/-- The edge expansion with some factor `h`. The factor is identified afterwards. -/
@[blueprint "lem:density-shape-edge-factor"
  (title := /-- Existence of a factor at an edge -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. For an edge $e$ next to a gap of length $\Delta$ on the side $-s$, with $\Delta=1$ if there is no support on this side, there is $h\colon X\to[C^{-1},C]$ such that $|\operatorname{Im}\hat m_x(e+s\omega)-h_xP|\le CP^2$ for all $x$ and $\omega\ge0$, where $P=\Delta^{1/3}\Psi_{\mathrm{edge}}(\omega/\Delta)$, \cref{def:shape-edge}. -/)
  (proof := /-- By \cref{prop:edge-branch-data}, \cref{thm:cubic-branch-shape-edge} applies to $\Theta$. The bound for large $\omega$ is \cref{lem:shape-edge-far}. Use \cref{thm:density-shape-transfer}. Finally $v_x(e)=0$ for every $x$ by \cref{lem:solution-real-of-average}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_exists_shapeEdge_factor (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ e s Δ : ℝ, |s| = 1 → 0 < Δ → e ∈ (densityOfStates (profileKernel π S) a π).support →
        (∀ r ∈ Ioo 0 Δ, e - s * r ∉ (densityOfStates (profileKernel π S) a π).support) →
        (e - s * Δ ∈ (densityOfStates (profileKernel π S) a π).support ∨
          Δ = 1 ∧ ∀ r, 0 < r → e - s * r ∉ (densityOfStates (profileKernel π S) a π).support) →
        ∃ h : X → ℝ, (∀ x, C⁻¹ ≤ h x ∧ h x ≤ C) ∧ ∀ (x : X) (ω : ℝ), 0 ≤ ω →
          |(extendedSolution (profileKernel π S) a (e + s * ω : ℝ) x).im -
              h x * (Δ ^ (1 / 3 : ℝ) * shapeEdge (ω / Δ))| ≤
            C * (Δ ^ (1 / 3 : ℝ) * shapeEdge (ω / Δ)) ^ 2 := by
  obtain ⟨δ₂, C₂, D, G, B, g, hδ₂, hD, hG, hB, hg, hbr⟩ := exists_forall_edge_branch.{u} M A Φ ρ L
  obtain ⟨ε₄, δ₄, hε₄, hδ₄, htrans⟩ :=
    exists_forall_abs_im_sub_mul_le.{u} M A Φ (|A| + 2 * √M) ρ L
  obtain ⟨δ₅, K, hδ₅, hK, hshape⟩ :=
    IsBranch.exists_forall_abs_im_sub_shapeEdge_le C₂ hD hG hB hg
  have hB0 : 0 < B := by linarith
  set d := min (min δ₂ δ₄) (min δ₅ 1)
  have hd : 0 < d := by positivity
  obtain ⟨C, hC, htr⟩ := htrans K d (d ^ (1 / 3 : ℝ) / 19 * (d / B)) hK hd
    ((min_le_left _ _).trans (min_le_right _ _)) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro X _ π _ S a hQ e s Δ hs hΔ he hgap hend
  obtain ⟨heR, hV, hα, hσs, hΔB, hΔσ, h, hcase⟩ :=
    hbr hQ e s Δ hs hΔ he hgap (hend.imp_right And.left)
  obtain ⟨hk1, hk2, hk⟩ := hshape h hΔ hΔB hΔσ hcase
  have hss : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
  obtain ⟨f, hf, hfv⟩ := htr hQ e heR he (hV.le.trans hε₄.le) _
    (fun ω ↦ Δ ^ (1 / 3 : ℝ) * shapeEdge (|ω| / Δ)) {ω | 0 ≤ s * ω} hk1 hk2
    (fun ω hω hωd ↦ by
      have h1 : 0 ≤ shapeSigma π S a e * ω := by
        rw [show shapeSigma π S a e * ω = shapeSigma π S a e * s * (s * ω) by
          linear_combination (-shapeSigma π S a e * ω) * hss]
        exact mul_nonneg hσs.le hω
      simpa only [hα, add_zero, zero_add] using
        hk ω h1 (hωd.trans ((min_le_left _ _).trans (min_le_left _ _)))
          (hωd.trans ((min_le_right _ _).trans (min_le_left _ _))))
    (fun ω _ hω ↦ le_shapeEdge_of_le hd ((min_le_right _ _).trans (min_le_right _ _)) hB hΔ hΔB
      hω.le)
  refine ⟨f, hf, fun x ω hω ↦ ?_⟩
  have h1 := hfv x (s * ω) (by rw [mem_ofPred_eq, ← mul_assoc, hss, one_mul]; exact hω)
  rw [im_extendedSolution_eq_zero hQ hV x, sub_zero, zero_pow two_ne_zero, zero_add,
    abs_mul, hs, one_mul, abs_of_nonneg hω, ← ofReal_add] at h1
  exact h1

/-! ### Identification of the factor -/

/-- Compare the two expansions after division by the positive shape. -/
@[blueprint "lem:edge-coefficient-error"
  (title := /-- Error in the edge coefficient -/)
  (statement := /-- Let $K,C\ge0$, $P>0$, $0\le w\le C$, $|\theta|\le KP$, $d\le K|\theta|^2$, $|\operatorname{Im}\theta-kP|\le K(|\theta|^2+P^2)$ and $|v-w\operatorname{Im}\theta|\le C(|\theta|^2+d)$. If $|v-hP|\le BP^2$, then $|h-kw|\le(B+C(K^2+K^3)+CK(K^2+1))P$. -/)
  (proof := /-- Insert $v$ and $w\operatorname{Im}\theta$ between $hP$ and $kwP$ and divide by $P$. -/)
  (latexEnv := "lemma")]
private theorem abs_sub_edge_coefficient_le {θ : ℂ} {v P d w h k B C K : ℝ}
    (hP : 0 < P) (hC : 0 ≤ C) (hK : 0 ≤ K) (hw : 0 ≤ w) (hwC : w ≤ C)
    (hθ : ‖θ‖ ≤ K * P) (hd : d ≤ K * ‖θ‖ ^ 2)
    (hk : |θ.im - k * P| ≤ K * (‖θ‖ ^ 2 + P ^ 2))
    (hg : |v - θ.im * w| ≤ C * (‖θ‖ ^ 2 + d))
    (hh : |v - h * P| ≤ B * P ^ 2) :
    |h - k * w| ≤ (B + C * (K ^ 2 + K ^ 3) + C * K * (K ^ 2 + 1)) * P := by
  apply le_of_mul_le_mul_right _ hP
  rw [← abs_of_pos hP, ← abs_mul, abs_of_pos hP]
  have he : (h - k * w) * P =
      -(v - h * P) + (v - θ.im * w) + (θ.im - k * P) * w := by ring
  rw [he]
  calc
    _ ≤ |-(v - h * P)| + |v - θ.im * w| + |(θ.im - k * P) * w| :=
      (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ B * P ^ 2 + C * (‖θ‖ ^ 2 + K * ‖θ‖ ^ 2) + K * (‖θ‖ ^ 2 + P ^ 2) * C := by
      rw [abs_neg, abs_mul, abs_of_nonneg hw]
      exact add_le_add (add_le_add hh (hg.trans (by gcongr)))
        (mul_le_mul hk hwC hw (by positivity))
    _ ≤ B * P ^ 2 + C * ((K * P) ^ 2 + K * (K * P) ^ 2) +
        K * ((K * P) ^ 2 + P ^ 2) * C := by gcongr
    _ = _ := by ring

/-- Even a local quadratic error at one point determines the edge amplitude. -/
@[blueprint "thm:qve-edge-amplitude-eq"
  (title := /-- Identification of the edge amplitude -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $e$ be in the support of \cref{def:density-of-states}, $|s|=1$, $\Delta>0$, and suppose $e-sr$ is outside the support for $0<r<\Delta$ and $e-s\Delta$ is in the support or $\Delta=1$. Put $P=\Delta^{1/3}\Psi_{\mathrm{edge}}(\omega/\Delta)$, \cref{def:shape-edge}. If at one $x$ we have $|\operatorname{Im}\hat m_x(e+s\omega)-hP|\le BP^2$ for all sufficiently small $\omega>0$, then $h=h_x(e,\Delta)$ of \cref{def:qve-edge-amplitude}. -/)
  (proof := /-- By \cref{prop:edge-branch-data,thm:cubic-branch-shape-edge} the component has coefficient $3\sqrt{c/|\sigma|}\,\Delta^{1/6}$. Use \cref{thm:solution-component-expansion,lem:solution-real-of-average} and \cref{lem:edge-coefficient-error}. The shape is positive and tends to zero by \cref{cor:shape-edge-pos,lem:shape-edge-continuous}. -/)
  (latexEnv := "theorem")]
theorem eq_edgeAmplitude_of_abs_im_sub_le {X : Type u} [MeasurableSpace X] {π : Measure X}
    [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {M : ℝ≥0} {A Φ : ℝ} {ρ : ℝ≥0∞}
    {L : ℕ} (hQ : HasBoundedSolution π S a M A ρ L Φ)
    {e s Δ : ℝ} (hs : |s| = 1) (hΔ : 0 < Δ)
    (he : e ∈ (densityOfStates (profileKernel π S) a π).support)
    (hgap : ∀ r ∈ Ioo 0 Δ, e - s * r ∉ (densityOfStates (profileKernel π S) a π).support)
    (hend : e - s * Δ ∈ (densityOfStates (profileKernel π S) a π).support ∨ Δ = 1)
    {x : X} {h B : ℝ} (hh : ∀ᶠ ω in 𝓝[>] (0 : ℝ),
      |(extendedSolution (profileKernel π S) a (e + s * ω : ℝ) x).im -
          h * (Δ ^ (1 / 3 : ℝ) * shapeEdge (ω / Δ))| ≤
        B * (Δ ^ (1 / 3 : ℝ) * shapeEdge (ω / Δ)) ^ 2) :
    h = edgeAmplitude π S a e Δ x := by
  obtain ⟨δ, C₀, D, G, R, g, hδ, hD, hG, hR, hg, hbr⟩ := exists_forall_edge_branch.{u} M A Φ ρ L
  obtain ⟨heR, hV, hα, hσs, hΔR, hΔσ, hbranch, hcase⟩ :=
    hbr hQ e s Δ hs hΔ he hgap hend
  obtain ⟨d, K, hd, hK, hshape⟩ :=
    IsBranch.exists_forall_abs_im_sub_shapeEdge_le C₀ hD hG hR hg
  obtain ⟨-, -, hk⟩ := hshape hbranch hΔ hΔR hΔσ hcase
  obtain ⟨ε, δ₁, C, hε, hδ₁, hC, hex⟩ :=
    exists_forall_norm_extendedSolution_sub_le.{u} M A Φ (|A| + 2 * √M) ρ L
  obtain ⟨hw, hexp⟩ := hex hQ e heR (hV.le.trans hε.le)
  let P := fun ω : ℝ ↦ Δ ^ (1 / 3 : ℝ) * shapeEdge (ω / Δ)
  have hP : Tendsto P (𝓝[>] 0) (𝓝 0) := by
    have hdiv : Tendsto (fun ω : ℝ ↦ ω / Δ) (𝓝[>] 0) (𝓝[≥] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun ω hω ↦
        div_nonneg (le_of_lt hω) hΔ.le⟩
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
        (continuousAt_id (x := (0 : ℝ)) |>.tendsto)).div_const Δ
    have ht := (continuousOn_shapeEdge 0 (by simp)).tendsto.comp hdiv
    simpa [P, Function.comp_def, show shapeEdge 0 = 0 by simp [shapeEdge]] using
      ht.const_mul (Δ ^ (1 / 3 : ℝ))
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  have hlim := hP.const_mul (B + C * (K ^ 2 + K ^ 3) + C * K * (K ^ 2 + 1))
  rw [mul_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [hh, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (lt_min hδ (lt_min hd hδ₁)))] with ω hωh hω hsmall
  change 0 < ω at hω
  obtain ⟨hωδ, hωd, hω₁⟩ := (le_min_iff.mp (le_of_lt hsmall)).imp_right le_min_iff.mp
  have habs : |s * ω| = ω := by rw [abs_mul, hs, one_mul, abs_of_pos hω]
  have h1 := hk (s * ω) (by rw [← mul_assoc]; exact (mul_pos hσs hω).le)
    (habs.trans_le hωδ) (habs.trans_le hωd)
  rw [habs] at h1
  have hn : ‖((s * ω : ℝ) : ℂ)‖ = ω := by rw [norm_real, Real.norm_eq_abs, habs]
  have h2 := hexp (s * ω : ℝ) (by simp) (hn.trans_le hω₁) x
  rw [hα, zero_mul, add_zero, hn] at h2
  have h3 := (abs_im_le_norm _).trans h2
  rw [sub_im, sub_im, im_extendedSolution_eq_zero hQ hV x, sub_zero,
    ← ofReal_mul, im_mul_ofReal, ← ofReal_add] at h3
  exact abs_sub_edge_coefficient_le (mul_pos (by positivity) (shapeEdge_pos (div_pos hω hΔ)))
    (by linarith : 0 ≤ C) (by linarith : 0 ≤ K) ((by positivity : 0 ≤ C⁻¹).trans (hw x).1)
    (hw x).2 h1.1 h1.2.1 h1.2.2 h3 hωh

/-- **The shape of the solution at an edge.** Let `e` be a point of the support and `s = ± 1`, and
let there be a gap of length `Δ` next to `e` on the side `-s`. The gap ends at another point of the
support, or `e` is an extreme point of the support and `Δ = 1`. Then the imaginary part of the
solution at every `x` is `h x * Δ ^ (1 / 3) * shapeEdge (ω / Δ)` at the distance `ω ≥ 0` from `e` on
the side `s`, up to a quadratic error, where `h` is `QVE.edgeAmplitude`. The density of the spectral
measure at `x` is this imaginary part divided by `π`. The amplitude is bounded from both sides, and
no constant depends on the length of the gap. -/
@[blueprint "thm:density-shape-edge"
  (title := /-- The shape of the density at an edge -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $v_x(\tau)=\operatorname{Im}\hat m_x(\tau)$, \cref{def:qve-extended-solution}. Let $e$ be in the support of the density of states, \cref{def:density-of-states}, $s\in\{1,-1\}$ and $\Delta>0$, and suppose that $e-sr$ is not in the support for $0<r<\Delta$. Suppose also that $e-s\Delta$ is in the support, or that $\Delta=1$ and $e-sr$ is not in the support for any $r>0$. Then the amplitude $h_x=h_x(e,\Delta)$ of \cref{def:qve-edge-amplitude} satisfies $C^{-1}\le h_x\le C$, and for all $x\in X$ and $\omega\ge0$, with $\Psi=\Delta^{1/3}\Psi_{\mathrm{edge}}(\omega/\Delta)$, \cref{def:shape-edge}, \[|v_x(e+s\omega)-h_x\Psi|\le C\Psi^2.\] -/)
  (proof := /-- Identify the factor in \cref{lem:density-shape-edge-factor} at every point by \cref{thm:qve-edge-amplitude-eq}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_im_sub_shapeEdge_le (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ e s Δ : ℝ, |s| = 1 → 0 < Δ → e ∈ (densityOfStates (profileKernel π S) a π).support →
        (∀ r ∈ Ioo 0 Δ, e - s * r ∉ (densityOfStates (profileKernel π S) a π).support) →
        (e - s * Δ ∈ (densityOfStates (profileKernel π S) a π).support ∨
          Δ = 1 ∧ ∀ r, 0 < r → e - s * r ∉ (densityOfStates (profileKernel π S) a π).support) →
        let h := edgeAmplitude π S a e Δ
        (∀ x, C⁻¹ ≤ h x ∧ h x ≤ C) ∧ ∀ (x : X) (ω : ℝ), 0 ≤ ω →
          |(extendedSolution (profileKernel π S) a (e + s * ω : ℝ) x).im -
              h x * (Δ ^ (1 / 3 : ℝ) * shapeEdge (ω / Δ))| ≤
            C * (Δ ^ (1 / 3 : ℝ) * shapeEdge (ω / Δ)) ^ 2 := by
  obtain ⟨C, hC, hedge⟩ := exists_forall_exists_shapeEdge_factor.{u} M A Φ ρ L
  refine ⟨C, hC, ?_⟩
  intro X _ π _ S a hQ e s Δ hs hΔ he hgap hend
  obtain ⟨f, hf, hexp⟩ := hedge hQ e s Δ hs hΔ he hgap hend
  have heq : f = edgeAmplitude π S a e Δ := by
    funext x
    exact eq_edgeAmplitude_of_abs_im_sub_le hQ hs hΔ he hgap (hend.imp_right And.left)
      (B := C) (eventually_mem_nhdsWithin.mono fun ω hω ↦ hexp x ω (le_of_lt hω))
  rw [← heq]
  exact ⟨hf, hexp⟩

/-! ### Matching across a gap -/

/-- The square of the scalar coefficient is determined to first order by the common increment. -/
@[blueprint "lem:edge-square-increment"
  (title := /-- The scalar coefficient and the increment across the gap -/)
  (statement := /-- Let $\Delta,c>0$, $G\ge1$, $D\ge0$, $\Delta\le G|\sigma|^3$ and $|\theta^2|\sigma|-3c\Delta|\le D\Delta^{4/3}$. For $r=\Delta^{1/3}$ and $k=3\sqrt{c/|\sigma|}\,\Delta^{1/6}$ one has $|k^2-3\theta^2/r^2|\le 3DG r$. -/)
  (proof := /-- Multiply by $|\sigma|r^2$. By \cref{lem:cubic-real-cbrt}, $r^3=\Delta$ and $r\le G|\sigma|$. -/)
  (latexEnv := "lemma")]
private theorem abs_sq_sub_increment_le {Δ c σ θ G D : ℝ} (hΔ : 0 < Δ) (hc : 0 < c)
    (hG : 1 ≤ G) (hD : 0 ≤ D) (hσ : Δ ≤ G * |σ| ^ 3)
    (hθ : |θ ^ 2 * |σ| - 3 * c * Δ| ≤ D * Δ ^ (4 / 3 : ℝ)) :
    let r := Δ ^ (1 / 3 : ℝ)
    let k := 3 * √(c / |σ|) * Δ ^ (1 / 6 : ℝ)
    |k ^ 2 - 3 * θ ^ 2 / r ^ 2| ≤ 3 * D * G * r := by
  intro r k
  have hr : 0 < r := by positivity
  have hr3 : r ^ 3 = Δ := rpow_third_pow hΔ.le
  have hscale : r ≤ G * |σ| := by
    apply le_of_pow_le_pow_left₀ three_ne_zero (by positivity)
    rw [hr3, mul_pow]
    exact hσ.trans (by gcongr; exact le_self_pow₀ hG three_ne_zero)
  have hσ0 : 0 < |σ| := pos_of_mul_pos_right (hr.trans_le hscale) (by linarith)
  have hk : k ^ 2 = 9 * (c / |σ|) * r := by
    unfold k r
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hΔ.le]
    norm_num
  have he : (k ^ 2 - 3 * θ ^ 2 / r ^ 2) * (|σ| * r ^ 2) =
      3 * -(θ ^ 2 * |σ| - 3 * c * Δ) := by
    rw [hk, ← hr3]
    field_simp
    ring
  have hr4 : Δ ^ (4 / 3 : ℝ) = r ^ 4 := by
    unfold r
    rw [← Real.rpow_mul_natCast hΔ.le]; norm_num
  rw [hr4] at hθ
  apply le_of_mul_le_mul_right _ (show 0 < |σ| * r ^ 2 by positivity)
  rw [← abs_of_pos (show 0 < |σ| * r ^ 2 by positivity), ← abs_mul, he,
    abs_mul, abs_of_pos (three_pos (α := ℝ)), abs_neg,
    abs_of_pos (show 0 < |σ| * r ^ 2 by positivity)]
  calc
    _ ≤ 3 * (D * r ^ 4) := by gcongr
    _ = 3 * D * r ^ 3 * r := by ring
    _ ≤ 3 * D * r ^ 3 * (G * |σ|) := by gcongr
    _ = _ := by ring

/-- Matching of the squared coefficients and of the weights gives matching of their products. -/
@[blueprint "lem:edge-amplitude-product"
  (title := /-- Matching the products -/)
  (statement := /-- Let $K>0$, $k\ge K^{-1}$, $k'\in[K^{-1},K]$, $0\le w\le W$, $|w-w'|\le b$ and $|k^2-q|,|k'^2-q|\le a$. Then $|kw-k'w'|\le KaW+Kb$. -/)
  (proof := /-- Divide the difference of squares by $k+k'\ge 2/K$ and insert $k'w$. -/)
  (latexEnv := "lemma")]
private theorem abs_sub_edge_product_le {k k' w w' K W q a b : ℝ} (hK : 0 < K)
    (hk : K⁻¹ ≤ k) (hk' : K⁻¹ ≤ k') (hkK : k' ≤ K)
    (hw : 0 ≤ w) (hwW : w ≤ W) (hd : |w - w'| ≤ b)
    (h : |k ^ 2 - q| ≤ a) (h' : |k' ^ 2 - q| ≤ a) :
    |k * w - k' * w'| ≤ K * a * W + K * b := by
  have h0 := (inv_pos.2 hK).trans_le hk
  have h0' := (inv_pos.2 hK).trans_le hk'
  have hdiff : |k - k'| ≤ K * a := by
    apply le_of_mul_le_mul_right _ (show 0 < 2 * K⁻¹ by positivity)
    calc
      _ ≤ |k - k'| * (k + k') := by gcongr; linarith
      _ = |k ^ 2 - k' ^ 2| := by rw [sq_sub_sq, abs_mul, abs_of_pos (add_pos h0 h0'), mul_comm]
      _ ≤ a + a := (abs_sub_le _ q _).trans (add_le_add h (by rwa [abs_sub_comm]))
      _ = _ := by field_simp; ring
  rw [show k * w - k' * w' = (k - k') * w + k' * (w - w') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_of_pos h0']
  exact add_le_add (mul_le_mul hdiff hwW hw ((abs_nonneg _).trans hdiff))
    (mul_le_mul hkK hd (abs_nonneg _) hK.le)

/-- **Matching at opposite edges.** Across any bounded gap the amplitudes differ pointwise
by at most a constant times the cube root of its length. -/
@[blueprint "thm:qve-edge-amplitude-matching"
  (title := /-- Matching at opposite edges of a gap -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $s<t$ be points of the support of the density of states, \cref{def:density-of-states}, with no support in $(s,t)$. For $\Delta=t-s$ the amplitudes of \cref{def:qve-edge-amplitude} satisfy $|h_x(t,\Delta)-h_x(s,\Delta)|\le C\Delta^{1/3}$ for every $x$. -/)
  (proof := /-- The scalar factors and weights are bounded above and below by \cref{prop:edge-branch-data,thm:cubic-branch-shape-edge,thm:solution-component-expansion}. This suffices for gaps bounded below. For a short gap use the common increment and the weight comparison of \cref{thm:gap-length-asymptotics}. Apply \cref{lem:edge-square-increment} at both ends and then \cref{lem:edge-amplitude-product}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_edgeAmplitude_sub_le (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ s t : ℝ, s < t → s ∈ (densityOfStates (profileKernel π S) a π).support →
        t ∈ (densityOfStates (profileKernel π S) a π).support →
        (∀ r ∈ Ioo s t, r ∉ (densityOfStates (profileKernel π S) a π).support) →
        ∀ x, |edgeAmplitude π S a t (t - s) x - edgeAmplitude π S a s (t - s) x| ≤
          C * (t - s) ^ (1 / 3 : ℝ) := by
  obtain ⟨δ, D, hδ, hD, hgap⟩ := exists_forall_abs_modelGap_sub_le.{u} M A Φ ρ L
  obtain ⟨_, C, D₀, G, B, g, -, hD₀, hG, hB, hg, hbr⟩ := exists_forall_edge_branch.{u} M A Φ ρ L
  obtain ⟨_, K, -, hK, hshape⟩ :=
    IsBranch.exists_forall_abs_im_sub_shapeEdge_le C hD₀ hG hB hg
  obtain ⟨_, _, W, hε, -, hW, hex⟩ :=
    exists_forall_norm_extendedSolution_sub_le.{u} M A Φ (|A| + 2 * √M) ρ L
  have hK0 : 0 < K := by linarith
  have hW0 : 0 < W := by linarith
  have hD0 : 0 ≤ D := by linarith
  set U := K * (3 * D * G) * W + K * D
  set V := 2 * (K * W) / δ ^ (1 / 3 : ℝ)
  refine ⟨max 1 (max U V), le_max_left _ _, ?_⟩
  intro X _ π _ S a hQ s t hst hs ht hout x
  let Δ := t - s
  have hΔ : 0 < Δ := sub_pos.2 hst
  let w := fun (e : ℝ) y ↦ ‖extendedSolution (profileKernel π S) a e y‖ * saturatedPerron π S a e y
  let c := fun e ↦ ∫ y, w e y ∂π
  let k := fun e ↦ 3 * √(c e / |shapeSigma π S a e|) * Δ ^ (1 / 6 : ℝ)
  have bounds (e i : ℝ) (hi : |i| = 1)
      (he : e ∈ (densityOfStates (profileKernel π S) a π).support)
      (ho : ∀ r ∈ Ioo 0 Δ, e - i * r ∉ (densityOfStates (profileKernel π S) a π).support)
      (he' : e - i * Δ ∈ (densityOfStates (profileKernel π S) a π).support) :
      K⁻¹ ≤ k e ∧ k e ≤ K ∧ 0 ≤ w e x ∧ w e x ≤ W ∧ 0 < c e ∧
        Δ ≤ G * |shapeSigma π S a e| ^ 3 := by
    obtain ⟨heR, hV, -, -, hΔB, hσ, h, hcase⟩ :=
      hbr hQ e i Δ hi hΔ he ho (.inl he')
    obtain ⟨hk, hk', -⟩ := hshape h hΔ hΔB hσ hcase
    obtain ⟨hw, hw'⟩ := (hex hQ e heR (hV.le.trans hε.le)).1 x
    exact ⟨hk, hk', (inv_pos.2 hW0).le.trans hw, hw',
      (inv_pos.2 (zero_lt_one.trans_le h.one_le)).trans_le h.inv_le_c, hσ⟩
  obtain ⟨kt, kt', wt, wt', ct, σt⟩ := bounds t 1 (by simp) ht
    (fun r hr ↦ hout _ ⟨by linarith [hr.2], by linarith [hr.1]⟩) (by simpa [Δ] using hs)
  obtain ⟨ks, ks', ws, ws', cs, σs⟩ := bounds s (-1) (by simp) hs
    (fun r hr ↦ hout _ ⟨by linarith [hr.1], by linarith [hr.2]⟩) (by simpa [Δ] using ht)
  change |k t * w t x - k s * w s x| ≤ _ * Δ ^ (1 / 3 : ℝ)
  rcases le_or_gt Δ δ with hsmall | hlarge
  · obtain ⟨hw, θ, hθ⟩ := hgap hQ s t hst hsmall hs ht hout
    have ht' := abs_sq_sub_increment_le hΔ ct hG hD0 σt (hθ t (.inr rfl)).2.2
    have hs' := abs_sq_sub_increment_le hΔ cs hG hD0 σs (hθ s (.inl rfl)).2.2
    calc
      _ ≤ U * Δ ^ (1 / 3 : ℝ) := by
        refine (abs_sub_edge_product_le hK0 kt ks ks' wt wt' (hw x) ht' hs').trans_eq ?_
        simp only [U, Δ, one_div]; ring
      _ ≤ _ := by gcongr; exact le_max_of_le_right (le_max_left _ _)
  · calc
      _ ≤ 2 * (K * W) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (mul_nonneg ((inv_pos.2 hK0).le.trans kt) wt),
          abs_of_nonneg (mul_nonneg ((inv_pos.2 hK0).le.trans ks) ws), two_mul]
        gcongr
      _ = V * δ ^ (1 / 3 : ℝ) := (div_mul_cancel₀ _ (by positivity)).symm
      _ ≤ _ := by gcongr; exact le_max_of_le_right (le_max_right _ _)

end QVE

end

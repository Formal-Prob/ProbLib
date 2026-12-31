/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Cubic.VerticalLine

import Architect
import ProbLib.QVE.Cubic.Stability
import ProbLib.QVE.Stability

/-!
# Stability on bounded subsets of the upper half-plane

Assume a bound on the solution above a set of energies. On those lines the bad component
of a perturbation satisfies a cubic equation at small density and a linear estimate with
quadratic error at larger density. Both estimates exclude a band of values at the same
scales. We use this exclusion to propagate a bound down a vertical grid.

## Main definitions

* `QVE.IsScaleStable`: stability at one point in terms of the scales.

## Main statements

* `QVE.exists_forall_isScaleStable`: stability on bounded subsets of the upper half-plane.
* `QVE.exists_forall_norm_badComponent_sub_le`: dependence of `Θ` on `z`.
* `QVE.forall_norm_badComponent_le_of_isScaleStable`: the continuity argument on a vertical line.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Theorem 4.2 and Section 4.4

## Tags

quadratic vector equation, stability, cubic equation, local law
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal

namespace QVE

universe u

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
  {S : X → X → ℝ} {M : ℝ≥0} {a : X → ℝ} {A Φ : ℝ} {ρ : ℝ≥0∞} {L : ℕ} {z : ℂ}

/-- The sizes of the coefficients of a cubic expansion are comparable to the scales. -/
@[blueprint "lem:qve-cubic-sizes-scales"
  (title := /-- The sizes of the coefficients and the scales -/)
  (statement := /-- Consider a cubic expansion with constant $C$ at a point $z$ with $\operatorname{Im}z>0$, \cref{def:qve-cubic-expansion}, and let $v>0$, $C'\ge1$ satisfy $v\le C'\alpha$ and $\alpha\le C'v$, \cref{def:qve-cubic-alpha}. Put $K=CC'^2$. The numbers $\beta+\alpha|\sigma|+\alpha^2$ and $\alpha+|\sigma|$, \cref{def:qve-cubic-linear-size,def:qve-cubic-quadratic-size}, and $\frac{\operatorname{Im}z}v+v(v+|\sigma|)$ and $v+|\sigma|$, \cref{def:cubic-error-linear-size}, are comparable with constant $K$. -/)
  (proof := /-- $\beta\alpha$ and $\operatorname{Im}z$ are comparable with constant $C$. -/)
  (latexEnv := "lemma")]
private theorem IsCubicExpansion.sizes_comparable {m : X → ℂ} {f : X → ℝ} {b t : X → ℂ}
    {μ₁ μ₂ μ₃ : ℂ} {C C' v : ℝ} (h : IsCubicExpansion π S a z m f b t μ₁ μ₂ μ₃ C) (hC' : 1 ≤ C')
    (hv : 0 < v) (h1 : v ≤ C' * cubicAlpha π m f) (h2 : cubicAlpha π m f ≤ C' * v) :
    (cubicLinearSize π S m f ≤
        C * C' ^ 2 * CubicEquation.linearSize (z.im / v) v |cubicSigma π m f| ∧
      CubicEquation.linearSize (z.im / v) v |cubicSigma π m f| ≤
        C * C' ^ 2 * cubicLinearSize π S m f) ∧
    cubicQuadraticSize π m f ≤ C * C' ^ 2 * (v + |cubicSigma π m f|) ∧
      v + |cubicSigma π m f| ≤ C * C' ^ 2 * cubicQuadraticSize π m f := by
  have hC := h.perron.one_le
  have hα : 0 < cubicAlpha π m f := pos_of_mul_pos_right (hv.trans_le h1) (by linarith)
  have hβ := h.beta_nonneg
  have h3 := h.beta_mul_le
  have h4 := h.im_le
  simp only [cubicLinearSize, cubicQuadraticSize, CubicEquation.linearSize]
  set α := cubicAlpha π m f
  set β := cubicBeta π S m
  have hs := abs_nonneg (cubicSigma π m f)
  set s := |cubicSigma π m f|
  have hC0 : 0 < C := by linarith
  have hC'0 : 0 < C' := by linarith
  have hC'2 : C' ≤ C' ^ 2 := by nlinarith
  have hK1 : 1 ≤ C' ^ 2 := one_le_pow₀ hC'
  have hK2 : C' ^ 2 ≤ C * C' ^ 2 := le_mul_of_one_le_left (by positivity) hC
  have hK3 : C' ≤ C * C' ^ 2 := hC'2.trans hK2
  have hK4 : C * C' ≤ C * C' ^ 2 := by gcongr
  have q1 : α ^ 2 ≤ C * C' ^ 2 * v ^ 2 := by
    calc α ^ 2 ≤ (C' * v) ^ 2 := by gcongr
      _ = C' ^ 2 * v ^ 2 := by ring
      _ ≤ _ := by gcongr
  have q2 : v ^ 2 ≤ C * C' ^ 2 * α ^ 2 := by
    calc v ^ 2 ≤ (C' * α) ^ 2 := by gcongr
      _ = C' ^ 2 * α ^ 2 := by ring
      _ ≤ _ := by gcongr
  have l1 : α * s ≤ C * C' ^ 2 * (v * s) := by
    calc α * s ≤ C' * v * s := by gcongr
      _ = C' * (v * s) := by ring
      _ ≤ _ := by gcongr
  have l2 : v * s ≤ C * C' ^ 2 * (α * s) := by
    calc v * s ≤ C' * α * s := by gcongr
      _ = C' * (α * s) := by ring
      _ ≤ _ := by gcongr
  have b1 : β ≤ C * C' ^ 2 * (z.im / v) := by
    have : β * v ≤ C * C' * z.im := by
      calc β * v ≤ β * (C' * α) := by gcongr
        _ = C' * (β * α) := by ring
        _ ≤ C' * (C * z.im) := by gcongr
        _ = _ := by ring
    have hz : 0 ≤ z.im := by
      by_contra! hz
      linarith [mul_nonneg hβ hα.le, mul_neg_of_pos_of_neg hC0 hz]
    rw [mul_div_assoc', le_div_iff₀ hv]
    exact this.trans (by gcongr)
  have b2 : z.im / v ≤ C * C' ^ 2 * β := by
    rw [div_le_iff₀ hv]
    calc z.im ≤ C * (β * α) := h4
      _ ≤ C * (β * (C' * v)) := by gcongr
      _ = C * C' * β * v := by ring
      _ ≤ _ := by gcongr
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · have : s ≤ C * C' ^ 2 * s := le_mul_of_one_le_left hs (hK1.trans hK2)
    have : α ≤ C * C' ^ 2 * v := h2.trans (by gcongr)
    linarith
  · have : s ≤ C * C' ^ 2 * s := le_mul_of_one_le_left hs (hK1.trans hK2)
    have : v ≤ C * C' ^ 2 * α := h1.trans (by gcongr)
    linarith

/-- The cubic expansion at a point of the upper half-plane with small density, together with the
comparison of the sizes. -/
@[blueprint "lem:qve-cubic-expansion-scales"
  (title := /-- The cubic expansion and the scales -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there are $\varepsilon>0$ and $C_3,C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-lines}. All spectral parameters below have real part in $J$. If $\operatorname{Im}z>0$, $|z|\le R$ and $v(z)\le\varepsilon$, \cref{def:qve-average-im}, then $\hat m(z)$ has a cubic expansion with constant $C_3$, \cref{def:qve-cubic-expansion}, $|\hat m(z)|\ge C^{-1}$, $\alpha\le Cv(z)$, and its sizes are comparable with constant $C$ to $A(z)$ and $v(z)+|\sigma(z)|$, \cref{def:qve-linear-scale}. -/)
  (proof := /-- \cref{thm:qve-extended-solves,prop:saturated-perron-uniform,lem:qve-average-im-bounds,thm:qve-cubic-expansion-boundary,lem:bad-component-comparable,lem:qve-cubic-alpha-nonneg,lem:qve-cubic-sizes-scales}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_expansion_comparable (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ ε C₃ C : ℝ, 0 < ε ∧ 1 ≤ C₃ ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {J : Set ℝ},
      HasBoundedSolutionOn π S a M A ρ L Φ J →
      ∀ z : ℂ, z.re ∈ J → 0 < z.im → ‖z‖ ≤ R → averageIm π S a z ≤ ε →
        ∃ (b t : X → ℂ) (μ₁ μ₂ μ₃ : ℂ),
          IsCubicExpansion π S a z (extendedSolution (profileKernel π S) a z)
            (saturatedPerron π S a z) b t μ₁ μ₂ μ₃ C₃ ∧
          (∀ x, C⁻¹ ≤ ‖extendedSolution (profileKernel π S) a z x‖) ∧
          cubicAlpha π (extendedSolution (profileKernel π S) a z) (saturatedPerron π S a z) ≤
            C * averageIm π S a z ∧
          (cubicLinearSize π S (extendedSolution (profileKernel π S) a z)
              (saturatedPerron π S a z) ≤ C * linearScale π S a z ∧
            linearScale π S a z ≤ C * cubicLinearSize π S
              (extendedSolution (profileKernel π S) a z) (saturatedPerron π S a z)) ∧
          cubicQuadraticSize π (extendedSolution (profileKernel π S) a z)
              (saturatedPerron π S a z) ≤ C * (averageIm π S a z + |shapeSigma π S a z|) ∧
            averageIm π S a z + |shapeSigma π S a z| ≤ C * cubicQuadraticSize π
              (extendedSolution (profileKernel π S) a z) (saturatedPerron π S a z) := by
  obtain ⟨C₁, hC₁, hpf⟩ := exists_forall_isPerronFunction_saturatedPerron.{u} M A Φ R ρ L
  obtain ⟨C₂, hC₂, hav⟩ := exists_forall_im_le_mul_averageIm.{u} M A Φ R ρ L
  obtain ⟨ε, C₃, hε, hC₃, hex⟩ := exists_forall_isCubicExpansion_extendedSolution.{u} M A Φ R ρ L
  have hC₁0 : 0 < C₁ := by linarith
  set C' := C₁ * |Φ| + C₁ ^ 2
  have hC₁2 : 1 ≤ C₁ ^ 2 := one_le_pow₀ hC₁
  have hC' : 1 ≤ C' := by
    have : 0 ≤ C₁ * |Φ| := by positivity
    simp only [C']; linarith
  have hC'2 : C' ≤ C' ^ 2 := by nlinarith
  have hle : C' ≤ C₃ * C' ^ 2 := by nlinarith
  have hC₃C : C₃ ≤ C₃ * C' ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hC')
  have hC₁C : C₁ ≤ C₃ * C' ^ 2 := by
    refine le_trans ?_ hle
    have : 0 ≤ C₁ * |Φ| := by positivity
    simp only [C']; nlinarith
  refine ⟨ε, C₃, C₃ * C' ^ 2, hε, hC₃, hC₃.trans hC₃C, ?_⟩
  intro X _ π _ S a J hQ z hj hz hzR hv
  have hm := isBoundedSolution_extendedSolution hQ hj hz.le
  obtain ⟨b, t, μ₁, μ₂, μ₃, h⟩ := hex hQ z hj hz.le hzR hv
  obtain ⟨hmc, hf⟩ := hpf hQ z hj hz.le hzR
  obtain ⟨hzv, hv0, -⟩ := hav hQ z hj hz.le hzR
  have hvpos : 0 < averageIm π S a z := pos_of_mul_pos_right (hz.trans_le hzv) (by linarith)
  obtain ⟨k1, k2⟩ := hf.im_badComponent_comparable hm.measurable hmc hm.norm_le hm.measurable
    hm.norm_le hm.im_nonneg
  have hα0 := h.cubicAlpha_nonneg
  have hα2 : cubicAlpha π (extendedSolution (profileKernel π S) a z) (saturatedPerron π S a z) ≤
      C' * averageIm π S a z := by
    refine k2.trans ?_
    change _ ≤ C' * averageIm π S a z
    have : 0 ≤ C₁ * |Φ| := by positivity
    have hle : C₁ ^ 2 ≤ C' := by simp only [C']; linarith
    exact mul_le_mul_of_nonneg_right hle hv0
  obtain ⟨c1, c2⟩ := h.sizes_comparable hC' hvpos (k1.trans (by
    change _ ≤ C' * cubicAlpha π _ _
    refine mul_le_mul_of_nonneg_right ?_ hα0
    calc C₁ * Φ ≤ C₁ * |Φ| := by gcongr; exact le_abs_self Φ
      _ ≤ C' := by simp only [C']; linarith)) hα2
  exact ⟨b, t, μ₁, μ₂, μ₃, h, fun x ↦ (inv_anti₀ hC₁0 hC₁C).trans (hmc x),
    hα2.trans (by gcongr), c1, c2⟩

/-- **Stability at a point of the upper half-plane**, with radius `r`, constant `K` and weights `t₁`, `t₂`.
The field `notMem_Icc` says that the bad component of `g - m` avoids the interval `[lo, hi]` if this
interval lies in one of the three regimes of the cubic equation and the error is small. The regimes are:
`hi` is below `A / ω`, or `lo` is above `A / ω` and `hi` below `ω`, or `lo` is above `ω`, always up to the
factor `K`. -/
@[blueprint "def:qve-scale-stable"
  (title := /-- Stability in terms of the scales -/)
  (statement := /-- Let $m=\hat m(z)$, let $\Theta(h)$ be the bad component, \cref{def:qve-bad-component}, for the function $f_z$ of \cref{def:saturated-perron}, let $v,\sigma,A,\omega$ be the numbers at $z$, \cref{def:qve-average-im,def:shape-sigma,def:qve-linear-scale,def:qve-critical-scale}. The equation is stable at $z$ with radius $r$, constant $K$ and measurable weights $|t_1|,|t_2|\le K$ if the following holds for all solutions $g$ with error $d$, \cref{def:qve-perturbed}, $|d|\le D\le1$, $|g-m|\le r$. (1) $|g-m|\le K(|\Theta(g-m)|+D)$. (2) Let $0\le\ell\le h$, $\ell\le1$, and let $Kh\omega\le A$, or $KA\le\ell\omega$ and $Kh\le\omega$, or $K\omega\le\ell$. If $K\big(D^2+|\int t_1d|+|\int t_2d|\big)<\ell^3+(v+|\sigma|)\ell^2+A\ell$, then $|\Theta(g-m)|\notin[\ell,h]$. (3) For every measurable $w$ with $|w|\le W$ there is a measurable $w'$ with $|w'|\le KW$, not depending on $g$ and $d$, such that $|\int w(g-m)|\le KW(|\Theta(g-m)|+D^2)+|\int w'd|$. -/)]
structure IsScaleStable {X : Type*} [MeasurableSpace X] (π : Measure X) [SFinite π]
    (S : X → X → ℝ) (a : X → ℝ) (z : ℂ) (r K : ℝ) (t₁ t₂ : X → ℂ) : Prop where
  measurable_left : Measurable t₁
  measurable_right : Measurable t₂
  norm_left_le : ∀ x, ‖t₁ x‖ ≤ K
  norm_right_le : ∀ x, ‖t₂ x‖ ≤ K
  norm_sub_le : ∀ (g d : X → ℂ) (D : ℝ), IsPerturbedSolution (profileKernel π S) a z d g →
    D ≤ 1 → (∀ x, ‖d x‖ ≤ D) →
    (∀ x, ‖g x - extendedSolution (profileKernel π S) a z x‖ ≤ r) → ∀ x,
      ‖g x - extendedSolution (profileKernel π S) a z x‖ ≤
        K * (‖badComponent π (extendedSolution (profileKernel π S) a z) (saturatedPerron π S a z)
          (g - extendedSolution (profileKernel π S) a z)‖ + D)
  notMem_Icc : ∀ (g d : X → ℂ) (D lo hi : ℝ), IsPerturbedSolution (profileKernel π S) a z d g →
    D ≤ 1 → (∀ x, ‖d x‖ ≤ D) →
    (∀ x, ‖g x - extendedSolution (profileKernel π S) a z x‖ ≤ r) → 0 ≤ lo → lo ≤ hi → lo ≤ 1 →
    (K * (hi * criticalScale π S a z) ≤ linearScale π S a z ∨
      (K * linearScale π S a z ≤ lo * criticalScale π S a z ∧ K * hi ≤ criticalScale π S a z) ∨
        K * criticalScale π S a z ≤ lo) →
    K * (D ^ 2 + ‖∫ x, t₁ x * d x ∂π‖ + ‖∫ x, t₂ x * d x ∂π‖) <
      lo ^ 3 + (averageIm π S a z + |shapeSigma π S a z|) * lo ^ 2 + linearScale π S a z * lo →
    ‖badComponent π (extendedSolution (profileKernel π S) a z) (saturatedPerron π S a z)
      (g - extendedSolution (profileKernel π S) a z)‖ ∉ Icc lo hi
  average : ∀ (w : X → ℂ) (W : ℝ), Measurable w → (∀ x, ‖w x‖ ≤ W) →
    ∃ w' : X → ℂ, Measurable w' ∧ (∀ x, ‖w' x‖ ≤ K * W) ∧ ∀ (g d : X → ℂ) (D : ℝ),
      IsPerturbedSolution (profileKernel π S) a z d g → D ≤ 1 → (∀ x, ‖d x‖ ≤ D) →
      (∀ x, ‖g x - extendedSolution (profileKernel π S) a z x‖ ≤ r) →
      ‖∫ x, w x * (g x - extendedSolution (profileKernel π S) a z x) ∂π‖ ≤
        K * W * (‖badComponent π (extendedSolution (profileKernel π S) a z)
          (saturatedPerron π S a z) (g - extendedSolution (profileKernel π S) a z)‖ + D ^ 2) +
          ‖∫ x, w' x * d x ∂π‖

/-- Stability with a larger constant and a smaller radius. -/
@[blueprint "lem:qve-scale-stable-mono"
  (title := /-- Stability at a scale with weaker constants -/)
  (statement := /-- Let $\operatorname{Im}z\ge0$ and $v(z)\ge0$. If the equation is stable at $z$ with radius $r$ and constant $K$, \cref{def:qve-scale-stable}, then also with every radius $r'\le r$ and constant $K'\ge K$. -/)
  (proof := /-- The scales are nonnegative. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = monotonicity in the constants
theorem IsScaleStable.mono {r r' K K' : ℝ} {t₁ t₂ : X → ℂ} (h : IsScaleStable π S a z r K t₁ t₂)
    (hz : 0 ≤ z.im) (hv : 0 ≤ averageIm π S a z) (hr : r' ≤ r) (hKK' : K ≤ K') :
    IsScaleStable π S a z r' K' t₁ t₂ := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure π
  have hA : 0 ≤ linearScale π S a z := by
    simp only [linearScale, CubicEquation.linearSize]; positivity
  have hω : 0 ≤ criticalScale π S a z := by
    simp only [criticalScale, CubicEquation.criticalSize]; positivity
  refine ⟨h.measurable_left, h.measurable_right, fun x ↦ (h.norm_left_le x).trans hKK',
    fun x ↦ (h.norm_right_le x).trans hKK', fun g d D hg hD hd hgm x ↦ ?_,
    fun g d D lo hi hg hD hd hgm hlo hle hlo1 hreg hlt ↦ ?_, fun w W hwm hw ↦ ?_⟩
  · have hD0 := (norm_nonneg _).trans (hd x₀)
    exact (h.norm_sub_le g d D hg hD hd (fun x ↦ (hgm x).trans hr) x).trans (by gcongr)
  · have hhi := hlo.trans hle
    refine h.notMem_Icc g d D lo hi hg hD hd (fun x ↦ (hgm x).trans hr) hlo hle hlo1 ?_
      (lt_of_le_of_lt (by gcongr) hlt)
    refine hreg.imp (fun h1 ↦ le_trans (by gcongr) h1) (Or.imp (fun h1 ↦ ?_) fun h1 ↦ ?_)
    · exact ⟨le_trans (by gcongr) h1.1, le_trans (by gcongr) h1.2⟩
    · exact le_trans (by gcongr) h1
  · have hW := (norm_nonneg _).trans (hw x₀)
    obtain ⟨w', hw'm, hw', h1⟩ := h.average w W hwm hw
    refine ⟨w', hw'm, fun x ↦ (hw' x).trans (by gcongr), fun g d D hg hD hd hgm ↦ ?_⟩
    have hD0 := (norm_nonneg _).trans (hd x₀)
    exact (h1 g d D hg hD hd fun x ↦ (hgm x).trans hr).trans (by gcongr)

/-- Stability near points of small density. -/
@[blueprint "lem:qve-scale-stable-small"
  (title := /-- Stability at a scale where the density is small -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there are $\varepsilon,r>0$ and $K\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-lines}. All spectral parameters below have real part in $J$. If $\operatorname{Im}z>0$, $|z|\le R$ and $v(z)\le\varepsilon$, \cref{def:qve-average-im}, then the equation is stable at $z$ with radius $r$, constant $K$ and some weights, \cref{def:qve-scale-stable}. -/)
  (proof := /-- Use \cref{thm:qve-extended-solves,lem:qve-average-im-bounds}. Take the expansion of \cref{lem:qve-cubic-expansion-scales} and $t_1=|m|b$, $t_2=t$. By \cref{lem:cubic-regime-of-critical} the regimes for the scales give those for the sizes of the coefficients, so that (2) is \cref{thm:qve-cubic-band}. (3) is \cref{prop:qve-cubic-average}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_isScaleStable_of_small (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ ε r K : ℝ, 0 < ε ∧ 0 < r ∧ 1 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {J : Set ℝ},
      HasBoundedSolutionOn π S a M A ρ L Φ J →
      ∀ z : ℂ, z.re ∈ J → 0 < z.im → ‖z‖ ≤ R → averageIm π S a z ≤ ε →
        ∃ t₁ t₂ : X → ℂ, IsScaleStable π S a z r K t₁ t₂ := by
  obtain ⟨C₂, hC₂, hav⟩ := exists_forall_im_le_mul_averageIm.{u} M A Φ R ρ L
  obtain ⟨ε₁, C₃, C, hε₁, hC₃, hC, hex⟩ := exists_forall_expansion_comparable.{u} M A Φ R ρ L
  have hC0 : 0 < C := by linarith
  have hC₃0 : 0 < C₃ := by linarith
  obtain ⟨ε₂, r, K₁, hε₂, hr, hK₁, hband⟩ :=
    exists_forall_norm_badComponent_notMem_Icc.{u} hC₃ (inv_pos.2 hC0)
  obtain ⟨K₂, hK₂, havg⟩ :=
    exists_forall_norm_integral_mul_sub_le.{u} (Φ := Φ) hC₃ (inv_pos.2 hC0)
  set K := 4 * K₁ * C ^ 2 + K₂ + (|Φ| + 1) * C₃
  have hK₁C : K₁ * C ≤ 4 * K₁ * C ^ 2 := by nlinarith [mul_pos (by linarith : 0 < K₁) hC0]
  have hq1 : 0 ≤ |Φ| * C₃ := by positivity
  have hq2 : 0 ≤ 4 * K₁ * C ^ 2 := by positivity
  have k1 : 4 * K₁ * C ^ 2 ≤ K := by simp only [K]; linarith
  have k2 : K₂ ≤ K := by simp only [K]; linarith
  have k3 : |Φ| * C₃ ≤ K := by simp only [K]; linarith
  have k4 : C₃ ≤ K := by simp only [K]; linarith
  refine ⟨min ε₁ (ε₂ / C), min r C₃⁻¹, K, by positivity, by positivity, hC₃.trans k4, ?_⟩
  intro X _ π _ S a J hQ z hj hz hzR hv
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure π
  have hm := isBoundedSolution_extendedSolution hQ hj hz.le
  obtain ⟨hzv, hv0, -⟩ := hav hQ z hj hz.le hzR
  have hvpos : 0 < averageIm π S a z := pos_of_mul_pos_right (hz.trans_le hzv) (by linarith)
  obtain ⟨b, t, μ₁, μ₂, μ₃, h, hmc, hα, ⟨a1, a2⟩, b1, b2⟩ :=
    hex hQ z hj hz hzR (hv.trans (min_le_left _ _))
  have hαε := hα.trans ((le_div_iff₀' hC0).1 (hv.trans (min_le_right _ _)))
  have hω : 0 ≤ criticalScale π S a z := by
    simp only [criticalScale, CubicEquation.criticalSize]; positivity
  have hA : 0 ≤ linearScale π S a z := by
    simp only [linearScale, CubicEquation.linearSize]; positivity
  refine ⟨fun x ↦ ‖extendedSolution (profileKernel π S) a z x‖ * b x, t,
    (measurable_ofReal.comp hm.measurable.norm).mul h.measurable_b, h.measurable_t,
    fun x ↦ (norm_mul_le_of_le ((norm_real _).trans_le ((norm_norm _).trans_le
      ((hm.norm_le x).trans (le_abs_self Φ)))) (h.norm_b_le x)).trans k3,
    fun x ↦ (h.norm_t_le x).trans k4, fun g d D hg hD hd hgm x ↦ ?_,
    fun g d D lo hi hg hD hd hgm hlo hle hlo1 hreg hlt ↦ ?_, fun w W hwm hw ↦ ?_⟩
  · have hD0 := (norm_nonneg _).trans (hd x₀)
    exact (h.norm_sub_le g d D hg hD hd (fun x ↦ (hgm x).trans (min_le_right _ _)) x).1.trans
      (by gcongr)
  · have hhi := hlo.trans hle
    refine hband h hmc hαε hg hD hd (fun x ↦ (hgm x).trans (min_le_left _ _)) hlo ?_ ?_
    · refine CubicEquation.regime_of_criticalSize (b := z.im / averageIm π S a z)
        (v := averageIm π S a z) (s := |shapeSigma π S a z|) (by positivity) hvpos (abs_nonneg _)
        hC hK₁ a1 a2 b1 b2 hlo hle ?_
      refine hreg.imp (fun h1 ↦ le_trans ?_ h1) (Or.imp (fun h1 ↦ ⟨le_trans ?_ h1.1,
        le_trans ?_ h1.2⟩) fun h1 ↦ le_trans ?_ h1)
      · exact mul_le_mul_of_nonneg_right k1 (mul_nonneg hhi hω)
      · exact mul_le_mul_of_nonneg_right k1 hA
      · exact mul_le_mul_of_nonneg_right k1 hhi
      · exact mul_le_mul_of_nonneg_right k1 hω
    · refine lt_of_mul_lt_mul_left ?_ hC0.le
      have h1 := mul_le_mul_of_nonneg_right b2 (sq_nonneg lo)
      have h2 := mul_le_mul_of_nonneg_right a2 hlo
      have h3 : lo ^ 3 ≤ C * lo ^ 3 := le_mul_of_one_le_left (by positivity) hC
      have h4 := mul_le_mul_of_nonneg_right (hK₁C.trans k1) (by positivity : 0 ≤ D ^ 2 +
        ‖∫ x, ‖extendedSolution (profileKernel π S) a z x‖ * b x * d x ∂π‖ + ‖∫ x, t x * d x ∂π‖)
      linarith
  · have hW := (norm_nonneg _).trans (hw x₀)
    obtain ⟨w', hw'm, hw', h1⟩ := havg h hmc hm.norm_le hwm hw
    refine ⟨w', hw'm, fun x ↦ (hw' x).trans (by gcongr), fun g d D hg hD hd hgm ↦ ?_⟩
    exact (h1 hg hD hd fun x ↦ (hgm x).trans (min_le_right _ _)).trans (by gcongr)

/-- A Perron bound controls the cubic coefficient. -/
@[blueprint "lem:qve-perron-sigma-bound"
  (title := /-- A Perron bound controls the cubic coefficient -/)
  (statement := /-- On a probability space, for any $m$ and a Perron function with constant $C$ as in \cref{def:perron-function}, the coefficient of \cref{def:qve-cubic-sigma} satisfies $\lvert\sigma\rvert\le C^3$. -/)
  (proof := /-- The phase factor has modulus at most one, and $0\le f\le C$. -/)
  (latexEnv := "lemma")]
private theorem IsPerronFunction.abs_cubicSigma_le {k : X → X → ℝ} {f : X → ℝ} {C : ℝ}
    (hf : IsPerronFunction π k f C) (m : X → ℂ) : |cubicSigma π m f| ≤ C ^ 3 := by
  have h := norm_integral_le_of_norm_le_const (μ := π)
    (f := fun x ↦ (m x).re / ‖m x‖ * f x ^ 3) (C := 1 * C ^ 3) (.of_forall fun x ↦ by
      have h0 : 0 ≤ f x := (inv_nonneg.2 (zero_le_one.trans hf.one_le)).trans (hf.inv_le x)
      refine norm_mul_le_of_le ?_ ?_
      · rw [Real.norm_eq_abs, abs_div, abs_norm]
        exact div_le_one_of_le₀ (abs_re_le_norm _) (norm_nonneg _)
      · rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ h0 (hf.le x) 3)
  rwa [probReal_univ, mul_one, one_mul] at h

/-- The quantity `σ` is bounded on bounded sets. -/
@[blueprint "lem:shape-sigma-bounded"
  (title := /-- Bound of $\sigma$ -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-lines}. All spectral parameters below have real part in $J$. $|\sigma(z)|\le C$, \cref{def:shape-sigma}, for $\operatorname{Im}z\ge0$ and $|z|\le R$. -/)
  (proof := /-- $\sigma$ is the average of $f_z^3$ with weights in $[-1,1]$, and $f_z$ is bounded, \cref{prop:saturated-perron-uniform,lem:qve-perron-sigma-bound}. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = boundedness of a coefficient
theorem exists_forall_abs_shapeSigma_le (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {J : Set ℝ},
      HasBoundedSolutionOn π S a M A ρ L Φ J →
      ∀ z : ℂ, z.re ∈ J → 0 ≤ z.im → ‖z‖ ≤ R → |shapeSigma π S a z| ≤ C := by
  obtain ⟨C, hC, hpf⟩ := exists_forall_isPerronFunction_saturatedPerron.{u} M A Φ R ρ L
  exact ⟨C ^ 3, one_le_pow₀ hC, fun hQ z hj hz hzR ↦
    (hpf hQ z hj hz hzR).2.abs_cubicSigma_le _⟩

/-- The cubic polynomial is at most linear on `[0, 1]`. -/
@[blueprint "lem:qve-small-cubic-linear"
  (title := /-- Linear majorant on the unit interval -/)
  (statement := /-- For $0\le x\le1$, $0\le B\le B'$ and $A\le A'$, $x^3+Bx^2+Ax\le(1+B'+A')x$. -/)
  (proof := /-- Use $x^3,x^2\le x$. -/)
  (latexEnv := "lemma")]
private theorem cubic_le_linear {lo B A₀ B' A' : ℝ} (hlo : 0 ≤ lo) (hlo1 : lo ≤ 1)
    (hB0 : 0 ≤ B) (hB : B ≤ B') (hA : A₀ ≤ A') :
    lo ^ 3 + B * lo ^ 2 + A₀ * lo ≤ (1 + B' + A') * lo := by
  have hB' := hB0.trans hB
  have e2 : lo ^ 2 ≤ lo := by nlinarith
  have e1 : lo ^ 3 ≤ lo := by nlinarith [mul_nonneg hlo hlo]
  have e5 : B * lo ^ 2 ≤ B' * lo := by gcongr
  have e6 := mul_le_mul_of_nonneg_right hA hlo
  linarith

/-- Constants for the stability where the density is not small. -/
@[blueprint "lem:qve-large-density-constant"
  (title := /-- One constant for positive density -/)
  (statement := /-- For $C_3,C_4\ge0$ and $\varepsilon>0$ there is $F\ge1$ bounding $C_3/\varepsilon^2$ and $C_4/\varepsilon^j$ for $j=2,6$, the latter also after multiplication by $C_1^2$. -/)
  (proof := /-- Combine the nonnegative bounds. -/)
  (latexEnv := "lemma")]
private theorem exists_large_constant {C₁ C₃ C₄ ε : ℝ} (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (hε : 0 < ε) :
    ∃ F : ℝ, 1 ≤ F ∧ C₃ / ε ^ 2 ≤ F ∧ C₄ / ε ^ 2 ≤ F ∧ C₄ / ε ^ 2 * C₁ ^ 2 ≤ F ∧
      C₄ / ε ^ 6 ≤ F ∧ C₄ / ε ^ 6 * C₁ ^ 2 ≤ F := by
  have f1 : 0 ≤ C₃ / ε ^ 2 := by positivity
  have f2 : 0 ≤ C₄ / ε ^ 2 := by positivity
  have f3 : 0 ≤ C₄ / ε ^ 6 := by positivity
  have f4 : 0 ≤ C₄ / ε ^ 2 * C₁ ^ 2 := by positivity
  have f5 : 0 ≤ C₄ / ε ^ 6 * C₁ ^ 2 := by positivity
  exact ⟨1 + C₃ / ε ^ 2 + C₄ / ε ^ 2 + C₄ / ε ^ 2 * C₁ ^ 2 + C₄ / ε ^ 6 + C₄ / ε ^ 6 * C₁ ^ 2,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- A number below the errors violates the lower bound for the cubic polynomial. -/
@[blueprint "lem:qve-small-cubic-error"
  (title := /-- Exclusion by an error bound -/)
  (statement := /-- Under the bounds of \cref{lem:qve-small-cubic-linear} with $A'\ge0$, if $x\le FY$ then the cubic is at most $(1+B'+A')FY$. -/)
  (proof := /-- Apply \cref{lem:qve-small-cubic-linear} and multiply the hypothesis by the nonnegative slope. -/)
  (latexEnv := "lemma")]
private theorem not_lt_cubic_of_le {lo B A₀ B' A' F Y : ℝ} (hlo : 0 ≤ lo) (hlo1 : lo ≤ 1)
    (hB0 : 0 ≤ B) (hB : B ≤ B') (hA0 : 0 ≤ A') (hA : A₀ ≤ A') (h : lo ≤ F * Y) :
    ¬ (1 + B' + A') * F * Y < lo ^ 3 + B * lo ^ 2 + A₀ * lo := by
  have h5 := cubic_le_linear hlo hlo1 hB0 hB hA
  have h6 := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + B' + A' by linarith [hB0.trans hB])
  rw [← mul_assoc] at h6
  exact not_lt.2 (h5.trans h6)

/-- A linear approximation with quadratic remainder bounds the norm of the response. -/
@[blueprint "lem:qve-quadratic-remainder"
  (title := /-- Bounding a response by its linear approximation -/)
  (statement := /-- If $|x-y|\le c(WD^2)$ and $cW\le K$, then $|x|\le KD^2+|y|$. -/)
  (proof := /-- Apply the triangle inequality and $D^2\ge0$. -/)
  (latexEnv := "lemma")]
private theorem norm_le_of_quadratic_remainder {x y : ℂ} {c W D K : ℝ}
    (h : ‖x - y‖ ≤ c * (W * D ^ 2)) (hK : c * W ≤ K) : ‖x‖ ≤ K * D ^ 2 + ‖y‖ := by
  rw [← mul_assoc] at h
  rw [add_comm]
  exact (norm_le_norm_add_norm_sub' x y).trans
    (add_le_add_right (h.trans (mul_le_mul_of_nonneg_right hK (sq_nonneg D))) _)

/-- Stability away from points of small density. -/
@[blueprint "lem:qve-scale-stable-large"
  (title := /-- Stability where the density is not small -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ and $\varepsilon>0$ there are $r>0$ and $K\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-lines}. All spectral parameters below have real part in $J$. If $\operatorname{Im}z>0$, $|z|\le R$ and $v(z)\ge\varepsilon$, \cref{def:qve-average-im}, then the equation is stable at $z$ with radius $r$, constant $K$ and some weights, \cref{def:qve-scale-stable}. -/)
  (proof := /-- Use \cref{thm:qve-extended-solves}. (1) and (3) follow from \cref{thm:qve-bulk-stability,thm:qve-averaged-stability}. The latter for the weight bounded in \cref{lem:bad-component-weight}, $f/|m|$ gives, by \cref{lem:qve-quadratic-remainder}, $|\Theta|\le|\int t_1d|+CD^2$. The numbers $v$, $|\sigma|$ and $A$ are bounded, \cref{lem:qve-average-im-bounds,prop:saturated-perron-uniform}, so the assumption in (2) implies $|\Theta|<\ell$ by \cref{lem:qve-perron-sigma-bound,lem:qve-large-density-constant,lem:qve-small-cubic-error}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_isScaleStable_of_large (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r K : ℝ, 0 < r ∧ 1 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {J : Set ℝ},
      HasBoundedSolutionOn π S a M A ρ L Φ J →
      ∀ z : ℂ, z.re ∈ J → 0 < z.im → ‖z‖ ≤ R → ε ≤ averageIm π S a z →
        ∃ t₁ t₂ : X → ℂ, IsScaleStable π S a z r K t₁ t₂ := by
  obtain ⟨C₁, hC₁, hpf⟩ := exists_forall_isPerronFunction_saturatedPerron.{u} M A Φ R ρ L
  obtain ⟨C₂, hC₂, hav⟩ := exists_forall_im_le_mul_averageIm.{u} M A Φ R ρ L
  obtain ⟨l₁, C₃, hl₁, hC₃, hst⟩ := exists_forall_norm_sub_le_of_isPerturbedSolution.{u} M A Φ ρ L
  obtain ⟨l₂, C₄, hl₂, hC₄, havg⟩ := exists_forall_norm_integral_sub_le.{u} M A Φ ρ L
  have hC₁0 : 0 < C₁ := by linarith
  -- G bounds the cubic coefficients. F bounds the losses in the two bulk estimates.
  set G := 1 + (C₂ + C₁ ^ 3) + (|R| / ε + C₂ * (C₂ + C₁ ^ 3))
  obtain ⟨F, hF, F₁, F₂, F₃, F₄, F₅⟩ := exists_large_constant (C₁ := C₁)
    (zero_le_one.trans hC₃) (zero_le_one.trans hC₄) hε
  have hC₂0 : 0 < C₂ := by linarith
  have hG : 1 ≤ G := by
    unfold G
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hFK : F ≤ G * F := le_mul_of_one_le_left (by linarith) hG
  refine ⟨min l₁ l₂ * ε, G * F, by positivity, hF.trans hFK, ?_⟩
  intro X _ π _ S a J hQ z hj hz hzR hv
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure π
  have hm := isBoundedSolution_extendedSolution hQ hj hz.le
  obtain ⟨-, hv0, hvC⟩ := hav hQ z hj hz.le hzR
  obtain ⟨hmc, hf⟩ := hpf hQ z hj hz.le hzR
  have hvpos : 0 < averageIm π S a z := hε.trans_le hv
  have hσ : |shapeSigma π S a z| ≤ C₁ ^ 3 := hf.abs_cubicSigma_le _
  -- Both bulk estimates apply on the same ball since the density is at least ε.
  have hdiv {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : c / averageIm π S a z ^ n ≤ c / ε ^ n := by gcongr
  have hclose {l : ℝ} (hl : min l₁ l₂ ≤ l) (hl0 : 0 ≤ l) {g : X → ℂ}
      (hg : ∀ x, ‖g x - extendedSolution (profileKernel π S) a z x‖ ≤ min l₁ l₂ * ε) (x : X) :
      ‖g x - extendedSolution (profileKernel π S) a z x‖ ≤ l * averageIm π S a z :=
    (hg x).trans (mul_le_mul hl hv hε.le hl0)
  -- Testing against the Perron weight gives the linear approximation to Θ.
  obtain ⟨t₁, ht₁m, ht₁, hΘ⟩ := havg hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le hm hvpos
    (measurable_ofReal.comp (hf.measurable.div hm.measurable.norm))
    (fun x ↦ hf.norm_div_norm_le (hmc x))
  refine ⟨t₁, 0, ht₁m, measurable_const, fun x ↦ ?_, fun x ↦ ?_, fun g d D hg hD hd hgm x ↦ ?_,
    fun g d D lo hi hg hD hd hgm hlo hle hlo1 _ hlt hmem ↦ ?_, fun w W hwm hw ↦ ?_⟩
  · exact (ht₁ x).trans ((le_trans (by gcongr; exact hv) F₃).trans hFK)
  · simpa using (zero_le_one.trans (hF.trans hFK))
  · have hD0 := (norm_nonneg _).trans (hd x₀)
    calc _ ≤ C₃ / averageIm π S a z ^ 2 * D :=
          hst hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le hm hvpos hg hd
            (hclose (min_le_left _ _) hl₁.le hgm) x
      _ ≤ G * F * D :=
        mul_le_mul_of_nonneg_right (((hdiv (by linarith) 2).trans F₁).trans hFK) hD0
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by linarith)
  · -- In a forbidden interval the lower endpoint would already exceed the error in Θ.
    have hrem := hΘ hg hd (hclose (min_le_right _ _) hl₂.le hgm)
    have hC : C₄ / averageIm π S a z ^ 6 * C₁ ^ 2 ≤ F := le_trans (by gcongr) F₅
    have hloError : lo ≤ F * (D ^ 2 + ‖∫ x, t₁ x * d x ∂π‖) := by
      rw [mul_add]
      exact (hmem.1.trans (norm_le_of_quadratic_remainder hrem hC)).trans
        (add_le_add_right (le_mul_of_one_le_left (norm_nonneg _) hF) _)
    have e3 : z.im / averageIm π S a z ≤ |R| / ε :=
      div_le_div₀ (abs_nonneg _) ((Complex.im_le_norm z).trans (hzR.trans (le_abs_self R))) hε hv
    simp only [Pi.zero_apply, zero_mul, integral_zero, norm_zero, add_zero] at hlt
    refine not_lt_cubic_of_le hlo hlo1 (by positivity) (add_le_add hvC hσ) (by positivity)
      ?_ hloError hlt
    simp only [linearScale, CubicEquation.linearSize]
    gcongr
  · have hW := (norm_nonneg _).trans (hw x₀)
    obtain ⟨w', hw'm, hw', h2⟩ :=
      havg hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le hm hvpos hwm hw
    refine ⟨w', hw'm, fun x ↦ (hw' x).trans ?_, fun g d D hg hD hd hgm ↦ ?_⟩
    · exact mul_le_mul_of_nonneg_right (((hdiv (by linarith) 2).trans F₂).trans hFK) hW
    · have hrem := h2 hg hd (hclose (min_le_right _ _) hl₂.le hgm)
      have hC : C₄ / averageIm π S a z ^ 6 ≤ G * F :=
        ((hdiv (by linarith) 6).trans F₄).trans hFK
      refine (norm_le_of_quadratic_remainder hrem (mul_le_mul_of_nonneg_right hC hW)).trans ?_
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)) _

/-- **Stability on bounded subsets of the upper half-plane.** The constants depend only on the parameters
of the equation, and not on the point `z`. -/
@[blueprint "thm:qve-stability-upper-half-plane"
  (title := /-- Stability on the upper half-plane -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there are $r>0$ and $K\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-lines}. All spectral parameters below have real part in $J$. For every $z$ with $\operatorname{Im}z>0$ and $|z|\le R$ there are weights $t_1,t_2$ such that the equation is stable at $z$ with radius $r$, constant $K$ and these weights, \cref{def:qve-scale-stable}. -/)
  (proof := /-- \cref{lem:qve-average-im-bounds,lem:qve-scale-stable-small,lem:qve-scale-stable-large,lem:qve-scale-stable-mono}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_isScaleStable (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ r K : ℝ, 0 < r ∧ 1 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {J : Set ℝ},
      HasBoundedSolutionOn π S a M A ρ L Φ J →
      ∀ z : ℂ, z.re ∈ J → 0 < z.im → ‖z‖ ≤ R →
        ∃ t₁ t₂ : X → ℂ, IsScaleStable π S a z r K t₁ t₂ := by
  obtain ⟨C₂, hC₂, hav⟩ := exists_forall_im_le_mul_averageIm.{u} M A Φ R ρ L
  obtain ⟨ε, r₁, K₁, hε, hr₁, hK₁, h₁⟩ := exists_forall_isScaleStable_of_small.{u} M A Φ R ρ L
  obtain ⟨r₂, K₂, hr₂, hK₂, h₂⟩ := exists_forall_isScaleStable_of_large.{u} M A Φ R ρ L hε
  refine ⟨min r₁ r₂, max K₁ K₂, by positivity, hK₁.trans (le_max_left _ _), ?_⟩
  intro X _ π _ S a J hQ z hj hz hzR
  have hv := (hav hQ z hj hz.le hzR).2.1
  rcases le_total (averageIm π S a z) ε with h | h
  · obtain ⟨t₁, t₂, ht⟩ := h₁ hQ z hj hz hzR h
    exact ⟨t₁, t₂, ht.mono hz.le hv (min_le_left _ _) (le_max_left _ _)⟩
  · obtain ⟨t₁, t₂, ht⟩ := h₂ hQ z hj hz hzR h
    exact ⟨t₁, t₂, ht.mono hz.le hv (min_le_right _ _) (le_max_right _ _)⟩

/-- **Dependence of the bad component on the spectral parameter.** The exponent `1 / 3` is that of the
solution. In applications `h = g(z) - m(z)` for the diagonal `g` of a Green function, which is bounded by
the inverse of the height only. -/
@[blueprint "prop:qve-bad-component-continuous"
  (title := /-- Dependence of the bad component on the spectral parameter -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-lines}. All spectral parameters below have real part in $J$. For $z,w$ in the closed upper half-plane with $|z|,|w|\le R$ and measurable $h,h'$ with $|h|\le B$ and $|h-h'|\le\delta$, one has $|\Theta_z(h)-\Theta_w(h')|\le C\big(B|z-w|^{1/3}+\delta\big)$. Here $\Theta_z$ is the bad component, \cref{def:qve-bad-component}, for $\hat m(z)$ and the function $f_z$ of \cref{def:saturated-perron}. Moreover, $\frac{f_z}{|\hat m(z)|}\le C$. -/)
  (proof := /-- The functions $f_z$ and $|\hat m(z)|$ are bounded, $|\hat m(z)|$ is bounded below, \cref{prop:saturated-perron-uniform,lem:perron-norm-le}, and both are Hölder continuous with exponent $\frac13$, \cref{thm:qve-extended-solves,thm:saturated-holder,thm:qve-extended-holder}. Apply \cref{lem:perron-weight-perturbation} to the quotient and use \cref{lem:bad-component-integrable,lem:bad-component-weight} to bound the integral. -/)
  (latexEnv := "proposition")]
theorem exists_forall_norm_badComponent_sub_le (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {J : Set ℝ},
      HasBoundedSolutionOn π S a M A ρ L Φ J →
      ∀ z : ℂ, z.re ∈ J → 0 ≤ z.im → ‖z‖ ≤ R →
        (∀ x, |saturatedPerron π S a z x / ‖extendedSolution (profileKernel π S) a z x‖| ≤ C) ∧
        ∀ w : ℂ, w.re ∈ J → 0 ≤ w.im → ‖w‖ ≤ R →
          ∀ {h h' : X → ℂ} {B δ : ℝ}, Measurable h → Measurable h' →
          (∀ x, ‖h x‖ ≤ B) → (∀ x, ‖h x - h' x‖ ≤ δ) →
          ‖badComponent π (extendedSolution (profileKernel π S) a z) (saturatedPerron π S a z) h -
            badComponent π (extendedSolution (profileKernel π S) a w)
              (saturatedPerron π S a w) h'‖ ≤
            C * (B * ‖z - w‖ ^ (3⁻¹ : ℝ) + δ) := by
  obtain ⟨C₁, hC₁, hpf⟩ := exists_forall_isPerronFunction_saturatedPerron.{u} M A Φ R ρ L
  obtain ⟨C₂, hC₂, hf⟩ := exists_forall_abs_saturated_sub_le.{u} M A Φ R ρ L
  obtain ⟨H, hH⟩ := exists_forall_holderOnWith_extendedSolution.{u} M A Φ ρ L
  have hH0 : (0 : ℝ) ≤ H := H.coe_nonneg
  have q1 : 1 ≤ C₁ ^ 2 := one_le_pow₀ hC₁
  have q2 : 0 ≤ (C₁ + C₁ ^ 3) * (C₂ + H) := by positivity
  refine ⟨C₁ ^ 2 + (C₁ + C₁ ^ 3) * (C₂ + H), by linarith, ?_⟩
  intro X _ π _ S a J hQ z hj hz hzR
  obtain ⟨hmz, hfz⟩ := hpf hQ z hj hz hzR
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [← Real.norm_eq_abs, ← norm_real]
    exact (hfz.norm_div_norm_le (hmz x)).trans (by linarith)
  intro w hk hw hwR h h' B δ hh hh' hB hδ
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure π
  have hB0 := (norm_nonneg _).trans (hB x₀)
  have hδ0 := (norm_nonneg _).trans (hδ x₀)
  obtain ⟨hmw, hfw⟩ := hpf hQ w hk hw hwR
  have hsz := (isBoundedSolution_extendedSolution hQ hj hz).measurable
  have hsw := (isBoundedSolution_extendedSolution hQ hk hw).measurable
  have hh'B (x) : ‖h' x‖ ≤ B + δ :=
    (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hB x) (by rw [norm_sub_rev]; exact hδ x))
  rw [badComponent, badComponent, ← integral_sub (integrable_weight_mul hfz hsz hmz hh hB)
    (integrable_weight_mul hfw hsw hmw hh' hh'B)]
  -- Vary the weight at fixed h, then the argument at fixed weight.
  refine (norm_integral_le_of_norm_le_const (μ := π) (C := (C₁ + C₁ ^ 3) *
    ((C₂ + H) * ‖z - w‖ ^ (3⁻¹ : ℝ)) * B + C₁ ^ 2 * δ) (.of_forall fun x ↦ ?_)).trans ?_
  · have hm := (hH hQ x).dist_le ⟨hj, hz⟩ ⟨hk, hw⟩
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_inv, NNReal.coe_ofNat] at hm
    have hweight := (weight_sub_le hC₁ (hfw.pos_and_norm_le x).1.le (hfw.le x)
      (hmz x) (hmw x) le_rfl ((hf hQ z w hj hk hz hw hzR hwR).2.1 x) hm).1
    rw [← sub_add_sub_cancel _ (((saturatedPerron π S a w x /
      ‖extendedSolution (profileKernel π S) a w x‖ : ℝ) : ℂ) * h x), ← sub_mul, ← mul_sub]
    refine norm_add_le_of_le (norm_mul_le_of_le ?_ (hB x))
      (norm_mul_le_of_le (hfw.norm_div_norm_le (hmw x)) (hδ x))
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
    refine hweight.trans ?_
    rw [add_mul]
    gcongr <;> linarith
  · rw [probReal_univ, mul_one]
    have hy : 0 ≤ ‖z - w‖ ^ (3⁻¹ : ℝ) := by positivity
    have h3 : 0 ≤ C₁ ^ 2 * (B * ‖z - w‖ ^ (3⁻¹ : ℝ)) := by positivity
    have h4 := mul_nonneg q2 hδ0
    calc _ = (C₁ + C₁ ^ 3) * (C₂ + H) * (B * ‖z - w‖ ^ (3⁻¹ : ℝ)) + C₁ ^ 2 * δ := by ring
      _ ≤ _ := by rw [mul_add, add_mul, add_mul]; linarith

/-- **The continuity argument on a vertical line.** Let `g j` be perturbed solutions along a sequence of
points `Z j`, let `θ j` be the size of the bad component of `g j - m (Z j)`, and let `u` be large. If `θ`
starts below `P / u ^ 5` and has steps of at most this size, then `θ j ≤ P / u` for all `j`. The error in
the equation has to be small compared with the cubic polynomial at `P`. This assumption, and the closeness
of `g j` to the solution, may use the conclusion at the points before `j`. -/
@[blueprint "thm:qve-continuity-vertical"
  (title := /-- The continuity argument for the bad component -/)
  (statement := /-- Let $C,K\ge1$, $u\ge2CK^2$ and $0\le P\le1$. Let $z_0,\dots,z_n$ be points of the upper half-plane at which the equation is stable with radius $r$, constant $K$ and weights $t_{1,j},t_{2,j}$, \cref{def:qve-scale-stable}, such that $\omega(z_j)\le C\omega(z_i)$ and $\frac{A(z_j)}{\omega(z_j)}\le C\frac{A(z_i)}{\omega(z_i)}$ for $i\le j$, \cref{def:qve-linear-scale,def:qve-critical-scale}, and $v(z_j)>0$. Let $g_j$ solve the equation at $z_j$ with error $d_j$, \cref{def:qve-perturbed}, and let $\theta_j=|\Theta(g_j-\hat m(z_j))|$, \cref{def:qve-bad-component}. Suppose that $\theta_0\le u^{-5}P$, that $\theta_{j+1}\le\theta_j+u^{-5}P$, and that for every $j$ the bounds $\theta_i\le u^{-1}P$ for all $i<j$ imply $|g_j-\hat m(z_j)|\le r$, $|d_j|\le D_j\le1$ and $Ku^{15}\big(D_j^2+|\int t_{1,j}d_j|+|\int t_{2,j}d_j|\big)<P^3+(v+|\sigma|)P^2+AP$ at $z_j$. Then $\theta_j\le u^{-1}P$ for all $j$. -/)
  (proof := /-- Use \cref{lem:cubic-forbidden-bands} for $q_j=A(z_j)/\omega(z_j)$ and $\omega(z_j)$. If $u^{-5}P\le\ell\le h\le P$, then $\ell^3+(v+|\sigma|)\ell^2+A\ell\ge u^{-15}(P^3+(v+|\sigma|)P^2+AP)$, so that stability forbids the interval $[\ell,h]$ in each of the three regimes. -/)
  (latexEnv := "theorem")]
theorem forall_norm_badComponent_le_of_isScaleStable {C K r u P : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hu : 2 * C * K ^ 2 ≤ u) (hP0 : 0 ≤ P) (hP1 : P ≤ 1) {n : ℕ} {Z : ℕ → ℂ} {g d : ℕ → X → ℂ}
    {D : ℕ → ℝ} {t₁ t₂ : ℕ → X → ℂ} (hst : ∀ j ≤ n, IsScaleStable π S a (Z j) r K (t₁ j) (t₂ j))
    (hz : ∀ j ≤ n, 0 < (Z j).im) (hv : ∀ j ≤ n, 0 < averageIm π S a (Z j))
    (hq : ∀ i j, i ≤ j → j ≤ n → linearScale π S a (Z j) / criticalScale π S a (Z j) ≤
      C * (linearScale π S a (Z i) / criticalScale π S a (Z i)))
    (hw : ∀ i j, i ≤ j → j ≤ n → criticalScale π S a (Z j) ≤ C * criticalScale π S a (Z i))
    (hg : ∀ j ≤ n, IsPerturbedSolution (profileKernel π S) a (Z j) (d j) (g j)) {θ : ℕ → ℝ}
    (hθ : ∀ j, θ j = ‖badComponent π (extendedSolution (profileKernel π S) a (Z j))
      (saturatedPerron π S a (Z j)) (g j - extendedSolution (profileKernel π S) a (Z j))‖)
    (h0 : θ 0 ≤ P / u ^ 5) (hstep : ∀ j < n, θ (j + 1) ≤ θ j + P / u ^ 5)
    (h : ∀ j ≤ n, (∀ i < j, θ i ≤ P / u) →
      (∀ x, ‖g j x - extendedSolution (profileKernel π S) a (Z j) x‖ ≤ r) ∧ D j ≤ 1 ∧
      (∀ x, ‖d j x‖ ≤ D j) ∧
      K * (D j ^ 2 + ‖∫ x, t₁ j x * d j x ∂π‖ + ‖∫ x, t₂ j x * d j x ∂π‖) * u ^ 15 <
        P ^ 3 + (averageIm π S a (Z j) + |shapeSigma π S a (Z j)|) * P ^ 2 +
          linearScale π S a (Z j) * P) :
    ∀ j ≤ n, θ j ≤ P / u := by
  have hu1 : 1 ≤ u := by nlinarith
  have hu0 : 0 < u := by linarith
  refine CubicEquation.forall_le_of_forbidden_bands hC hK hu hP0 hq hw h0 hstep
    fun j hj hprev lo hi hlo hle hhi hreg ↦ ?_
  obtain ⟨hr, hD1, hD, hlt⟩ := h j hj hprev
  have hvj := hv j hj
  have hω : 0 < criticalScale π S a (Z j) := by
    simp only [criticalScale, CubicEquation.criticalSize]; positivity
  have hA : 0 ≤ linearScale π S a (Z j) := by
    have := hz j hj
    simp only [linearScale, CubicEquation.linearSize]; positivity
  have hlo0 : 0 ≤ lo := le_trans (by positivity) hlo
  have hPlo : P ≤ lo * u ^ 5 := (div_le_iff₀ (by positivity)).1 hlo
  rw [hθ]
  refine (hst j hj).notMem_Icc (g j) (d j) (D j) lo hi (hg j hj) hD1 hD hr hlo0 hle
    (hle.trans (hhi.trans hP1)) ?_ ?_
  · refine hreg.imp (fun h1 ↦ ?_) (Or.imp (fun h1 ↦ ⟨?_, h1.2⟩) id)
    · rwa [le_div_iff₀ hω, mul_assoc] at h1
    · have h2 := h1.1
      rwa [mul_div_assoc', div_le_iff₀ hω] at h2
  · refine lt_of_mul_lt_mul_right (hlt.trans_le ?_) (by positivity : 0 ≤ u ^ 15)
    have hu5 : 1 ≤ u ^ 5 := one_le_pow₀ hu1
    have hB : 0 ≤ averageIm π S a (Z j) + |shapeSigma π S a (Z j)| := by positivity
    calc _ ≤ (lo * u ^ 5) ^ 3 + (averageIm π S a (Z j) + |shapeSigma π S a (Z j)|) *
          ((lo * u ^ 5) ^ 2 * u ^ 5) + linearScale π S a (Z j) * (lo * u ^ 5 * u ^ 10) := by
          have h1 : P ^ 2 ≤ (lo * u ^ 5) ^ 2 * u ^ 5 :=
            (pow_le_pow_left₀ hP0 hPlo 2).trans (le_mul_of_one_le_right (by positivity) hu5)
          have h2 : P ≤ lo * u ^ 5 * u ^ 10 :=
            hPlo.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu1))
          gcongr
      _ = _ := by ring

end QVE

end

end

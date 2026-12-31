/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import ProbLib.QVE.BoundedSolution
public import ProbLib.QVE.Bounds
public import ProbLib.QVE.Measure

import Architect
import ProbLib.Analysis.Stieltjes.Boundary
import ProbLib.Analysis.Stieltjes.Holder
import ProbLib.QVE.Stability

/-!
# Hölder continuity of the solution in the spectral parameter

A uniform bound on a set of spectral parameters gives a cube root estimate there for the
imaginary part. For the full solution it suffices that the set is closed under upward
translation. If the mean imaginary parts are large we use stability. Otherwise both
imaginary parts are small, and the Stieltjes representation bounds differences over
distances no greater than the heights. Summing vertical increments gives the full estimate.

## Main statements

* `QVE.exists_forall_min_norm_sub_le_rpow` gives the two-point alternative.
* `QVE.exists_forall_holderOnWith_im_solution`: the imaginary part, on any set where the solution is
  bounded.
* `QVE.exists_forall_holderOnWith_density`: the density of the spectral measures on an open set above
  which the solution is bounded.
* `QVE.exists_forall_holderOnWith_solution` treats the solution on regions closed upwards.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.4 and Proposition 7.1.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal NNReal Topology

namespace QVE

universe u

/-- Hölder continuity in terms of real distances. -/
@[blueprint "lem:holder-of-dist"
  (title := /-- Hölder continuity from distances -/)
  (statement := /-- Let $f$ be a map between metric spaces and $C,r\ge0$. If $d(f(x),f(y))\le Cd(x,y)^r$ for all $x,y\in s$, then $f$ is Hölder continuous on $s$ with constant $C$ and exponent $r$. -/)
  (proof := /-- This is the definition, with distances in $[0,\infty)$ instead of $[0,\infty]$. -/)
  (latexEnv := "lemma")]
private theorem holderOnWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {s : Set X} {C r : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ)) : HolderOnWith C r f s := by
  intro x hx y hy
  rw [eDist_nnDist, eDist_nnDist, ← ENNReal.coe_rpow_of_nonneg _ r.coe_nonneg, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  exact h x hx y hy

/-- The average of the imaginary part of a solution is positive. -/
-- leanbrowse: supporting = positivity
@[blueprint "lem:qve-solution-average-pos"
  (title := /-- The average of the imaginary part is positive -/)
  (statement := /-- If $m$ is a solution, \cref{def:qve-solution}, and $\pi$ a probability measure, then $\int\operatorname{Im}m\,d\pi>0$. -/)
  (proof := /-- The integrand is positive, bounded and measurable. -/)
  (latexEnv := "lemma")]
theorem IsSolution.integral_im_pos {X : Type*} [MeasurableSpace X] {κ : Kernel X X} {a : X → ℝ}
    {z : ℂ} {m : X → ℂ} (hm : IsSolution κ a z m) (π : Measure X) [IsProbabilityMeasure π] :
    0 < ∫ y, (m y).im ∂π := by
  have hi : Integrable (fun y ↦ (m y).im) π := (hm.isPerturbedSolution.integrable π).im
  have hs : Function.support (fun y ↦ (m y).im) = univ :=
    eq_univ_of_forall fun y ↦ (hm.im_pos y).ne'
  rw [integral_pos_iff_support_of_nonneg (fun y ↦ (hm.im_pos y).le) hi, hs]
  simp

/-- **Cube root alternative.** Either the solutions are close or both imaginary parts are
small. Each alternative bounds the difference of the imaginary parts. -/
@[blueprint "thm:qve-im-cube-root"
  (title := /-- Cube root alternative for two solutions -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ such that for all data as in \cref{thm:qve-lipschitz}, $\min(|m_2(x)-m_1(x)|,\operatorname{Im}m_2(x)+\operatorname{Im}m_1(x))\le C|z_2-z_1|^{1/3}$ for all $x$. -/)
  (proof := /-- Let $r_i=\int\operatorname{Im}m_i\,d\pi$ and $\Delta=|z_2-z_1|$. If $r_1+r_2\ge\Delta^{1/3}$, use \cref{thm:qve-lipschitz}. Otherwise both imaginary parts are at most a multiple of $\Delta^{1/3}$ by \cref{prop:qve-bounds}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_min_norm_sub_le_rpow (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {z₁ z₂ : ℂ} {m₁ m₂ : X → ℂ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → (∀ x, |a x| ≤ A) →
      IsBoundedSolution (profileKernel π S) a Φ z₁ m₁ →
      IsBoundedSolution (profileKernel π S) a Φ z₂ m₂ →
      0 < ∫ y, (m₁ y).im ∂π → 0 < ∫ y, (m₂ y).im ∂π → ∀ x,
        min ‖m₂ x - m₁ x‖ ((m₂ x).im + (m₁ x).im) ≤ C * ‖z₂ - z₁‖ ^ (3⁻¹ : ℝ) := by
  obtain ⟨C₁, hC₁, h⟩ := exists_forall_isBoundedSolution_bounds.{u} M A Φ ρ L
  obtain ⟨C₂, hC₂, h'⟩ := exists_forall_norm_sub_le_of_isBoundedSolution.{u} M A Φ ρ L
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  intro X _ π _ S a z₁ z₂ m₁ m₂ hS hp ha hm₁ hm₂ hr₁ hr₂ x
  set r₁ := ∫ y, (m₁ y).im ∂π
  set r₂ := ∫ y, (m₂ y).im ∂π
  set δ := ‖z₂ - z₁‖ ^ (3⁻¹ : ℝ)
  have hδ₀ : 0 ≤ δ := by positivity
  have hδ : ‖z₂ - z₁‖ = δ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  rcases le_total δ (r₁ + r₂) with hr | hr
  · have h1 := h' hS hp ha hm₁ hm₂ hr₁ hr₂ x
    refine (min_le_left _ _).trans (h1.trans ?_)
    calc C₂ / (r₁ + r₂) ^ 2 * ‖z₂ - z₁‖ = C₂ * δ * (δ ^ 2 / (r₁ + r₂) ^ 2) := by rw [hδ]; ring
      _ ≤ C₂ * δ * 1 := by
        gcongr
        exact div_le_one_of_le₀ (pow_le_pow_left₀ hδ₀ hr 2) (by positivity)
      _ ≤ _ := by rw [mul_one]; gcongr; linarith
  · have h1 := (h hS hp ha hm₁ x).2.2.2
    have h2 := (h hS hp ha hm₂ x).2.2.2
    have h3 : C₁ * (r₁ + r₂) ≤ C₁ * δ := by gcongr
    have h4 : 0 ≤ C₂ * δ := by positivity
    exact (min_le_right _ _).trans (by linarith)

/-- **Hölder continuity of the imaginary part** on a set of spectral parameters on which the solution
is bounded. -/
@[blueprint "thm:qve-im-holder"
  (title := /-- Hölder continuity of the imaginary part -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge0$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$, \cref{def:qve-profile}, whose kernel is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, and $a$ measurable with $|a|\le A$. Let $m(z)$ be the solution, \cref{def:qve-the-solution}, and $s$ a subset of the upper half-plane with $|m_x(z)|\le\Phi$ for all $x$ and $z\in s$. Then $z\mapsto\operatorname{Im}m_x(z)$ is Hölder continuous on $s$ with exponent $\frac13$ and constant $C$, for every $x$. -/)
  (proof := /-- By \cref{thm:qve-solution-spec} this is \cref{thm:qve-im-cube-root} with \cref{lem:qve-solution-bounded-solution,lem:qve-solution-average-pos}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_holderOnWith_im_solution (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ≥0, ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {s : Set ℂ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → Measurable a → (∀ x, |a x| ≤ A) →
      (∀ z ∈ s, 0 < z.im ∧ ∀ x, ‖solution (profileKernel π S) a z x‖ ≤ Φ) → ∀ x,
        HolderOnWith C 3⁻¹ (fun z ↦ (solution (profileKernel π S) a z x).im) s := by
  obtain ⟨C, hC, h⟩ := exists_forall_min_norm_sub_le_rpow.{u} M A Φ ρ L
  refine ⟨C.toNNReal, fun {X _ π _ S a s} hS hp ham ha hs x ↦ ?_⟩
  have := hS.isFiniteKernel
  have hsol (z) (hz : z ∈ s) := isSolution_solution (κ := profileKernel π S) ham (hs z hz).1
  refine holderOnWith_of_dist_le fun z hz w hw ↦ ?_
  have h1 := h hS hp ha ((hsol w hw).isBoundedSolution (hs w hw).1 (hs w hw).2)
    ((hsol z hz).isBoundedSolution (hs z hz).1 (hs z hz).2) ((hsol w hw).integral_im_pos π)
    ((hsol z hz).integral_im_pos π) x
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (zero_le_one.trans hC)]
  simp only [NNReal.coe_inv, NNReal.coe_ofNat]
  refine le_trans (le_min ?_ ?_) h1
  · rw [← sub_im]
    exact abs_im_le_norm _
  · exact abs_sub_le_iff.mpr ⟨by linarith [(hsol w hw).im_pos x],
      by linarith [(hsol z hz).im_pos x]⟩

/-- **Hölder density on an open set.** If the solution is bounded above an open set `s` of the real line,
in a strip of any height, the spectral measures have Hölder continuous densities on `s`. The function
`g` is the vertical limit of the imaginary part of the solution, and the density is `π⁻¹ g`. -/
@[blueprint "thm:qve-density-local"
  (title := /-- Hölder density on an open set -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge0$ with the following property. Let $\pi,S,a$ and $m(z)$ be as in \cref{thm:qve-im-holder}, let $s\subseteq\mathbb R$ be open and $\eta_0>0$, and suppose that $|m_x(\tau+i\eta)|\le\Phi$ for all $x$, $\tau\in s$ and $0<\eta<\eta_0$. Then for every $x$ the limits $g(\tau)=\lim_{\eta\downarrow0}\operatorname{Im}m_x(\tau+i\eta)$ exist for $\tau\in s$, $g\ge0$ is Hölder continuous on $s$ with exponent $\frac13$ and constant $C$, and the measure of \cref{def:qve-spectral-measure} has the density $\frac1\pi g$ on $s$. -/)
  (proof := /-- Combine \cref{thm:qve-im-holder,thm:qve-representation} with \cref{thm:stieltjes-holder}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_holderOnWith_density (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ≥0, ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {s : Set ℝ} {η₀ : ℝ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → Measurable a → (∀ x, |a x| ≤ A) →
      IsOpen s → 0 < η₀ →
      (∀ z : ℂ, z.re ∈ s → z.im ∈ Ioo 0 η₀ → ∀ x, ‖solution (profileKernel π S) a z x‖ ≤ Φ) →
      ∀ x, ∃ g : ℝ → ℝ, HolderOnWith C 3⁻¹ g s ∧ (∀ t ∈ s, 0 ≤ g t) ∧
        (∀ t ∈ s, Tendsto (fun η : ℝ ↦ (solution (profileKernel π S) a (t + η * I) x).im)
          (𝓝[>] 0) (𝓝 (g t))) ∧
        (spectralMeasure (profileKernel π S) a x).restrict s =
          (volume.restrict s).withDensity fun t ↦ ENNReal.ofReal (Real.pi⁻¹ * g t) := by
  obtain ⟨C, h⟩ := exists_forall_holderOnWith_im_solution.{u} M A Φ ρ L
  refine ⟨C, fun {X _ π _ S a s η₀} hS hp ham ha hs hη hb x ↦ ?_⟩
  have := hS.isFiniteKernel
  have h1 := h (s := {z : ℂ | z.re ∈ s ∧ z.im ∈ Ioo 0 η₀}) hS hp ham ha
    (fun z hz ↦ ⟨hz.2.1, hb z hz.1 hz.2⟩) x
  have h2 : HolderOnWith C 3⁻¹
      (fun z : ℂ ↦ (resolventTransform (spectralMeasure (profileKernel π S) a x) z).im)
      {z | z.re ∈ s ∧ z.im ∈ Ioo 0 η₀} := fun z hz w hw ↦ by
    simpa only [resolventTransform_spectralMeasure ham hz.2.1,
      resolventTransform_spectralMeasure ham hw.2.1] using h1 z hz w hw
  obtain ⟨g, hg, hg₀, hlim, hr⟩ :=
    exists_holderOnWith_restrict_eq_withDensity hs hη (by positivity) h2
  refine ⟨g, hg, hg₀, fun t ht ↦ (hlim t ht).congr' ?_, hr⟩
  filter_upwards [self_mem_nhdsWithin] with η hη'
  rw [resolventTransform_spectralMeasure ham (by simpa using hη')]

/-- **Proposition 7.1 (ii) in the open half-plane.** A common bound gives a uniform cube
root estimate on any set closed under upward translation, including disconnected sets. -/
@[blueprint "thm:qve-holder"
  (title := /-- Hölder continuity of the solution on regions closed upwards -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge0$ such that for data as in \cref{thm:qve-im-holder}, if $s$ is closed under upward translation, $z\mapsto m_x(z)$ is $1/3$-Hölder on $s$ with constant $C$ for every $x$. -/)
  (proof := /-- Apply \cref{thm:qve-im-cube-root} to the solutions of \cref{thm:qve-solution-spec,lem:qve-solution-bounded-solution,lem:qve-solution-average-pos}. The Stieltjes representation \cref{thm:qve-representation} permits the use of \cref{lem:stieltjes-holder-min}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_holderOnWith_solution (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ≥0, ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {s : Set ℂ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → Measurable a → (∀ x, |a x| ≤ A) →
      (∀ z ∈ s, ∀ t : ℝ, 0 ≤ t → z + t * I ∈ s) →
      (∀ z ∈ s, 0 < z.im ∧ ∀ x, ‖solution (profileKernel π S) a z x‖ ≤ Φ) →
      ∀ x, HolderOnWith C 3⁻¹ (fun z ↦ solution (profileKernel π S) a z x) s := by
  obtain ⟨B, hB, h⟩ := exists_forall_min_norm_sub_le_rpow.{u} M A Φ ρ L
  let r : ℝ≥0 := 3⁻¹
  refine ⟨(B + 2 * (B / (1 - (1 / 2 : ℝ) ^ (r : ℝ)))).toNNReal, ?_⟩
  intro X _ π _ S a s hS hp ham ha hup hb x
  have := hS.isFiniteKernel
  have hsol (z) (hz : z ∈ s) := isSolution_solution (profileKernel π S) ham (hb z hz).1
  have ht := holderOnWith_resolventTransform_of_min_le
    (μ := spectralMeasure (profileKernel π S) a x) (zero_le_one.trans hB)
    (show 0 < r by unfold r; positivity) (fun z hz ↦ (hb z hz).1) hup (by
      intro z hz w hw
      rw [resolventTransform_spectralMeasure ham (hb z hz).1,
        resolventTransform_spectralMeasure ham (hb w hw).1]
      simpa [r] using h hS hp ha ((hsol w hw).isBoundedSolution (hb w hw).1 (hb w hw).2)
        ((hsol z hz).isBoundedSolution (hb z hz).1 (hb z hz).2)
        ((hsol w hw).integral_im_pos π) ((hsol z hz).integral_im_pos π) x)
  intro z hz w hw
  simpa only [resolventTransform_spectralMeasure ham (hb z hz).1,
    resolventTransform_spectralMeasure ham (hb w hw).1] using ht z hz w hw

end QVE

end

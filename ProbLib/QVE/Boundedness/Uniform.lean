/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Boundedness.Criterion
public import ProbLib.QVE.Boundedness.Strip

import Architect
import ProbLib.QVE.Basic

/-!
# Criteria for a uniformly bounded solution

The solution `m` of the quadratic vector equation for a variance profile `S` and a shift `a` is
bounded uniformly in the spectral parameter if the pairs `(a x, S x)` have no isolated values, which
is measured by `QVE.rowConcentration`, and one of the following holds:

* `a = 0` and the kernel is block fully indecomposable (assumption B1), or
* the kernel has a strong diagonal (assumption B2); here `a` is an arbitrary measurable function.

The bound depends only on the constants in these assumptions, not on the profile or on the space. In
particular it does not depend on the dimension if the profile comes from a variance matrix.

## Main statements

* `QVE.exists_forall_norm_solution_le_of_block`: the bound in the first case, with explicit
  dependence on the row concentration.
* `QVE.exists_forall_norm_solution_le`: both cases, uniformly over profiles with a common lower
  bound for the row concentration.

Profiles on the unit interval, and variance matrices sampled from them, are treated in
`ProbLib.QVE.Boundedness.UnitInterval`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorems 2.10, 6.1 and 6.4

## Tags

quadratic vector equation, uniform bound
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace QVE

variable {φ : ℝ≥0}

/-- **Uniform bound for block fully indecomposable profiles.** Without shift, there is a threshold
`Ω`, depending only on `φ`, `K` and `M`, such that `Γ²(t) > Ω` for some `t` implies a bound for the
solution that depends only on `φ`, `K`, `M` and `t`. -/
@[blueprint "thm:qve-sup-block"
  (title := /-- Uniform bound for block fully indecomposable profiles -/)
  (statement := /-- For all $\varphi>0$, $K\in\mathbb N$ and $M\ge0$ there is $\Omega\ge0$ such that for every $t\ge0$ there is $\Phi$ with the following property. Let $S$ be a profile with constant $M$ over a probability space $(X,\pi)$, \cref{def:qve-profile}, whose kernel is block fully indecomposable with constants $\varphi$ and $K$, \cref{def:qve-block-indecomposable}. If $\Gamma^2(t)>\Omega$ for the function of \cref{def:qve-row-concentration} with $a=0$, then $|m_x(z)|\le\Phi$ for all $z\in\mathbb C$ and $x\in X$, where $m$ is the function of \cref{def:qve-the-solution} for $a=0$. -/)
  (proof := /-- Take $\delta$ and $\Phi_0$ from \cref{cor:qve-strip}; the kernel is reversible and its total masses are at most $M$, \cref{lem:profile-kernel-reversible,lem:profile-kernel-finite,lem:profile-kernel-mass}. Let $\Omega=(2/\delta)^4$ and $\Phi=\max(\Phi_0,\delta t/2)$. For $|\operatorname{Re}z|>\delta$ the norm of $m$ in $L^2$ is at most $2/|z|\le2/\delta$ by \cref{cor:qve-l2-centered}, and \cref{prop:qve-l2-to-sup} applies. For $\operatorname{Im}z\le0$ use \cref{lem:qve-solution-junk}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_solution_le_of_block (hφ : 0 < φ) (K : ℕ) (M : ℝ≥0) :
    ∃ Ω : ℝ≥0, ∀ t : ℝ≥0, ∃ Φ : ℝ, ∀ {X : Type*} [MeasurableSpace X] (π : Measure X)
      [IsProbabilityMeasure π] (S : X → X → ℝ), IsProfile π S M →
      IsBlockFullyIndecomposable (profileKernel π S) π φ K → Ω < rowConcentration π 0 S t →
        ∀ z x, ‖solution (profileKernel π S) 0 z x‖ ≤ Φ := by
  obtain ⟨δ, hδ, Φ₀, hΦ₀, h⟩ := exists_forall_norm_solution_le_of_abs_re_le hφ K M
  have hΛ : 0 < (2 / δ).toNNReal := by simpa using by positivity
  refine ⟨(2 / δ).toNNReal ^ 4, fun t ↦ ⟨max Φ₀ (t / (2 / δ)), ?_⟩⟩
  intro X _ π _ S hS hb ht z x
  have := hS.isFiniteKernel
  rcases le_or_gt |z.re| δ with hz | hz
  · exact (h π _ hS.isReversible hS.profileKernel_univ_le hb z hz x).trans (le_max_left _ _)
  rcases le_or_gt z.im 0 with h0 | h0
  · simpa [solution_of_im_nonpos h0] using .inl (zero_le_one.trans hΦ₀)
  have hz1 : δ ≤ ‖z‖ := hz.le.trans (Complex.abs_re_le_norm z)
  have key := (isSolution_solution _ measurable_const h0).norm_le_div_of_lt_rowConcentration hS hΛ
    ((eLpNorm_solution_zero_le hS.isReversible z).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left zero_le_two hδ hz1))) (.inl rfl) (by exact_mod_cast ht) x
  rw [Real.coe_toNNReal _ (by positivity)] at key
  exact key.trans (le_max_right _ _)

/-- **Criterion for a uniformly bounded solution.** The bound `Φ` depends only on the constants `M`,
`φ`, `K`, `ψ` of the assumptions and on a function `G` that tends to infinity and bounds the row
concentration from below. For `Im z ≤ 0` the solution is `0`, so only the upper half-plane matters.
-/
@[blueprint "thm:qve-uniformly-bounded"
  (title := /-- Criterion for a uniformly bounded solution -/)
  (statement := /-- Let $M\ge0$, $\varphi,\psi>0$, $K\in\mathbb N$ and let $G\colon[0,\infty)\to[0,\infty]$ with $G(t)\to\infty$ as $t\to\infty$. There is $\Phi$ such that the following holds. Let $S$ be a profile with constant $M$ over a probability space $(X,\pi)$, \cref{def:qve-profile}, and let $a\colon X\to\mathbb R$ be measurable, with $G\le\Gamma^2$ for the function of \cref{def:qve-row-concentration}. Suppose that (i) $a=0$ and the kernel of $S$ is block fully indecomposable with constants $\varphi$ and $K$, \cref{def:qve-block-indecomposable}, or (ii) the kernel of $S$ has a strong diagonal with constant $\psi$, \cref{def:qve-strong-diagonal}. Then $|m_x(z)|\le\Phi$ for all $z\in\mathbb C$ and $x\in X$, where $m$ is the function of \cref{def:qve-the-solution} for the kernel of $S$. -/)
  (proof := /-- In case (i) choose $t$ with $G(t)>\Omega$ in \cref{thm:qve-sup-block}. In case (ii) choose $t$ with $G(t)>\max(1,\psi^{-1})^2$ in \cref{thm:qve-sup-strong-diagonal}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_solution_le (M : ℝ≥0) (hφ : 0 < φ) (K : ℕ) {ψ : ℝ} (hψ : 0 < ψ)
    {G : ℝ≥0 → ℝ≥0∞} (hG : Tendsto G atTop (𝓝 ∞)) :
    ∃ Φ : ℝ, ∀ {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]
      (S : X → X → ℝ) (a : X → ℝ), IsProfile π S M → Measurable a →
      (∀ t, G t ≤ rowConcentration π a S t) →
      (a = 0 ∧ IsBlockFullyIndecomposable (profileKernel π S) π φ K ∨
        HasStrongDiagonal (profileKernel π S) π ψ) →
      ∀ z x, ‖solution (profileKernel π S) a z x‖ ≤ Φ := by
  obtain ⟨Ω, hΩ⟩ := exists_forall_norm_solution_le_of_block hφ K M
  obtain ⟨t₁, ht₁⟩ := (hG.eventually_const_lt (ENNReal.coe_lt_top (r := Ω))).exists
  obtain ⟨t₂, ht₂⟩ := (hG.eventually_const_lt
    (show ENNReal.ofReal (max 1 ψ⁻¹) ^ 2 < ∞ by finiteness)).exists
  obtain ⟨Φ, hΦ⟩ := hΩ t₁
  refine ⟨max Φ (t₂ / √(max 1 ψ⁻¹)), fun π _ S a hS ha hGS h z x ↦ ?_⟩
  rcases h with ⟨rfl, hb⟩ | hd
  · exact (hΦ π S hS hb (ht₁.trans_le (hGS t₁)) z x).trans (le_max_left _ _)
  · exact (hd.norm_solution_le hS hψ ha (ht₂.trans_le (hGS t₂)) z x).trans (le_max_right _ _)

end QVE

end

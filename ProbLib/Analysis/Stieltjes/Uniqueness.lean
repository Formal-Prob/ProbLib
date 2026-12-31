/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, The ProbLib contributors
-/
module


public import Mathlib.MeasureTheory.Measure.ResolventTransform

import Architect
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import ProbLib.Analysis.Stieltjes.Inversion

/-!
# A finite measure is determined by its Stieltjes transform

A finite measure on `ℝ` is determined by the imaginary part of its Stieltjes transform on
horizontal lines arbitrarily close to the real axis. Since the transform is analytic, it is also
determined by its values on any set with an accumulation point off the real axis, for example on a
single horizontal line or on the imaginary axis.

## Main statements

* `MeasureTheory.Measure.ext_of_frequently_im_resolventTransform_eq`: imaginary parts on horizontal
  lines close to the real axis.
* `MeasureTheory.Measure.ext_of_resolventTransform_eq`: the upper half-plane.
* `MeasureTheory.Measure.ext_of_accPt_resolventTransform_eq`: a set with an accumulation point.

## References

* [G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*]
  [anderson_guionnet_zeitouni2010], Theorem 2.4.3

## Sources

Adapted from TauCeti, commit 5d07c80, file `Inversion.lean` in
`TauCeti/MeasureTheory/Measure/ResolventTransform/`; modified by the ProbLib contributors. This
concerns the use of the identity theorem and the uniqueness on the imaginary axis.

## Tags

Stieltjes transform, uniqueness
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate

namespace MeasureTheory.Measure

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- A finite measure on `ℝ` is determined by the imaginary part of its Stieltjes transform on a
sequence of horizontal lines approaching the real axis. -/
@[blueprint "thm:stieltjes-unique-im"
  (title := /-- Uniqueness from the imaginary part -/)
  (statement := /-- Let $\mu,\nu$ be finite measures on $\mathbb R$. If there are arbitrarily small $\eta>0$ with $\operatorname{Im}m_\mu(x+i\eta)=\operatorname{Im}m_\nu(x+i\eta)$ for all $x\in\mathbb R$, then $\mu=\nu$. -/)
  (proof := /-- By \cref{thm:stieltjes-inversion} the two measures have the same integrals of bounded continuous functions. -/)
  (latexEnv := "theorem")]
theorem ext_of_frequently_im_resolventTransform_eq
    (h : ∃ᶠ η : ℝ in 𝓝[>] 0, ∀ x : ℝ,
      (resolventTransform μ (x + η * I)).im = (resolventTransform ν (x + η * I)).im) :
    μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hfreq : ∃ᶠ η : ℝ in 𝓝[>] 0, ∫ x : ℝ, (resolventTransform μ (x + η * I)).im • f x =
      ∫ x : ℝ, (resolventTransform ν (x + η * I)).im • f x :=
    h.mono fun η hη ↦ by simp only [hη]
  have hlim := tendsto_nhds_unique_of_frequently_eq
    (tendsto_integral_im_resolventTransform_smul (μ := μ) f)
    (tendsto_integral_im_resolventTransform_smul (μ := ν) f) hfreq
  exact smul_right_injective ℝ Real.pi_ne_zero hlim

/-- A finite measure on `ℝ` is determined by its Stieltjes transform on the upper half-plane. -/
@[blueprint "cor:stieltjes-unique"
  (title := /-- Uniqueness on the upper half-plane -/)
  (statement := /-- Finite measures $\mu,\nu$ on $\mathbb R$ with $m_\mu(z)=m_\nu(z)$ whenever $\operatorname{Im}z>0$ are equal. -/)
  (proof := /-- Apply \cref{thm:stieltjes-unique-im}. -/)
  (latexEnv := "corollary")]
theorem ext_of_resolventTransform_eq
    (h : ∀ z : ℂ, 0 < z.im → resolventTransform μ z = resolventTransform ν z) : μ = ν :=
  ext_of_frequently_im_resolventTransform_eq <| Eventually.frequently <|
    eventually_mem_nhdsWithin.mono fun η hη x ↦ by rw [h _ (by simpa using hη)]

/-- **Uniqueness from an accumulation point.** Finite measures on `ℝ` whose Stieltjes transforms
agree on a set with an accumulation point off the real axis are equal. -/
@[blueprint "thm:stieltjes-unique-accumulation"
  (title := /-- Uniqueness from an accumulation point -/)
  (statement := /-- Let $\mu,\nu$ be finite measures on $\mathbb R$ and let $D\subset\mathbb C$ have an accumulation point $z_0$ with $\operatorname{Im}z_0\ne0$. If $m_\mu=m_\nu$ on $D$ then $\mu=\nu$. -/)
  (proof := /-- By \cref{lem:stieltjes-analytic} and the identity theorem the transforms agree on the open half-plane that contains $z_0$, and by \cref{lem:stieltjes-conj} on the upper half-plane. Apply \cref{cor:stieltjes-unique}. -/)
  (latexEnv := "theorem")]
theorem ext_of_accPt_resolventTransform_eq {D : Set ℂ} {z₀ : ℂ} (hz₀ : z₀.im ≠ 0)
    (hD : AccPt z₀ (𝓟 D)) (h : ∀ z ∈ D, resolventTransform μ z = resolventTransform ν z) :
    μ = ν := by
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, resolventTransform μ z = resolventTransform ν z :=
    (accPt_iff_frequently_nhdsNE.1 hD).mono h
  have heq {U : Set ℂ} (hU : IsPreconnected U) (hUim : U ⊆ {z | z.im ≠ 0}) (hz₀U : z₀ ∈ U) :
      EqOn (resolventTransform μ) (resolventTransform ν) U :=
    (analyticOnNhd_resolventTransform.mono hUim).eqOn_of_preconnected_of_frequently_eq
      (analyticOnNhd_resolventTransform.mono hUim) hU hz₀U hfreq
  refine ext_of_resolventTransform_eq fun z hz ↦ ?_
  rcases hz₀.lt_or_gt with hz₀ | hz₀
  · refine (starRingEnd ℂ).injective ?_
    simpa using heq (convex_halfSpace_im_lt 0).isPreconnected (fun _ hw ↦ ne_of_lt hw) hz₀
      (show (conj z).im < 0 by simpa using hz)
  · exact heq (convex_halfSpace_im_gt 0).isPreconnected (fun _ hw ↦ ne_of_gt hw) hz₀ hz

end MeasureTheory.Measure

end

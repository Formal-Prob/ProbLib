/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.CDF

import Architect
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quantiles of a probability measure on the real line

A quantile of a probability measure `ν` for the level `q` is a point `g` with `ν (-∞, g] = q`. Such
a point exists if `ν` has no atoms.

## Main statements

* `ProbabilityTheory.continuousAt_cdf`: the distribution function is continuous away from atoms.
* `ProbabilityTheory.exists_measureReal_Iic_eq`: existence in an interval without atoms.
* `ProbabilityTheory.mul_sub_le_measureReal_Iic_sub`: the distribution function grows where the
  density is bounded below.

## Tags

quantile, distribution function
-/

public section

open MeasureTheory Set Filter Topology

namespace ProbabilityTheory

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {a b q : ℝ}

/-- The distribution function is continuous at every point that is not an atom. -/
-- leanbrowse: supporting = distribution functions
@[blueprint "lem:cdf-continuous-at"
  (title := /-- Continuity of the distribution function -/)
  (statement := /-- Let $\nu$ be a probability measure on $\mathbb R$ and $\nu(\{x\})=0$. Then the distribution function of $\nu$ is continuous at $x$. -/)
  (proof := /-- Its jump at $x$ is the mass of $\{x\}$. -/)
  (latexEnv := "lemma")]
theorem continuousAt_cdf {x : ℝ} (h : ν {x} = 0) : ContinuousAt (cdf ν) x := by
  refine continuousAt_iff_continuous_left'_right'.2 ⟨?_,
    ((cdf ν).right_continuous x).mono Ioi_subset_Ici_self⟩
  refine (monotone_cdf ν).continuousWithinAt_Iio_iff_leftLim_eq.2 ?_
  have hx := (cdf ν).measure_singleton x
  rw [measure_cdf, h, eq_comm, ENNReal.ofReal_eq_zero] at hx
  exact le_antisymm ((monotone_cdf ν).leftLim_le le_rfl) (by linarith)

/-- **Existence of quantiles.** If `ν` has no atoms in `[a, b]`, then the distribution function
attains every level between its values at `a` and `b`. Nothing is assumed about `ν` outside
`[a, b]`. -/
@[blueprint "lem:exists-quantile"
  (title := /-- Existence of quantiles -/)
  (statement := /-- Let $\nu$ be a probability measure on $\mathbb R$ and $a\le b$, and suppose that $\nu(\{x\})=0$ for all $x\in[a,b]$. If $\nu((-\infty,a])\le q\le\nu((-\infty,b])$, there is $g\in[a,b]$ with $\nu((-\infty,g])=q$. -/)
  (proof := /-- The distribution function is continuous on $[a,b]$ by \cref{lem:cdf-continuous-at}. Use the intermediate value theorem. -/)
  (latexEnv := "lemma")]
theorem exists_measureReal_Iic_eq (hab : a ≤ b) (h0 : ∀ x ∈ Icc a b, ν {x} = 0)
    (h1 : ν.real (Iic a) ≤ q) (h2 : q ≤ ν.real (Iic b)) :
    ∃ g ∈ Icc a b, ν.real (Iic g) = q := by
  have hc : ContinuousOn (cdf ν) (Icc a b) :=
    fun x hx ↦ (continuousAt_cdf (h0 x hx)).continuousWithinAt
  obtain ⟨g, hg, h⟩ := intermediate_value_Icc hab hc
    (show q ∈ Icc (cdf ν a) (cdf ν b) by simpa only [cdf_eq_real] using ⟨h1, h2⟩)
  exact ⟨g, hg, by rwa [← cdf_eq_real]⟩

/-- Where a finite measure has a density at least `ρ`, its distribution function grows at least with
slope `ρ`. For `ρ ≤ 0` the bound is trivial. -/
@[blueprint "lem:distribution-function-increment"
  (title := /-- Increments of the distribution function -/)
  (statement := /-- Let $\nu$ be a finite measure on $\mathbb R$ with $\nu\ge\rho\,dx$ on $[a,b]$. Then $\nu((-\infty,y])-\nu((-\infty,x])\ge\rho(y-x)$ for $a\le x\le y\le b$. -/)
  (proof := /-- The left side is $\nu((x,y])$. -/)
  (latexEnv := "lemma")]
theorem mul_sub_le_measureReal_Iic_sub {ν : Measure ℝ} [IsFiniteMeasure ν] {ρ a b x y : ℝ}
    (h : ENNReal.ofReal ρ • volume.restrict (Icc a b) ≤ ν) (hax : a ≤ x) (hxy : x ≤ y)
    (hyb : y ≤ b) : ρ * (y - x) ≤ ν.real (Iic y) - ν.real (Iic x) := by
  have h1 : ν.real (Iic y) = ν.real (Iic x) + ν.real (Ioc x y) := by
    have hd : Disjoint (Iic x) (Ioc x y) :=
      disjoint_left.2 fun t h1 h2 ↦ not_le.2 h2.1 h1
    rw [← measureReal_union hd measurableSet_Ioc, Iic_union_Ioc_eq_Iic hxy]
  have h2 := h (Ioc x y)
  have h3 : Ioc x y ∩ Icc a b = Ioc x y :=
    inter_eq_left.2 fun t ht ↦ ⟨hax.trans ht.1.le, ht.2.trans hyb⟩
  rw [smul_apply, Measure.restrict_apply measurableSet_Ioc, h3, Real.volume_Ioc,
    smul_eq_mul, ← ENNReal.ofReal_mul' (sub_nonneg.2 hxy)] at h2
  have h4 := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h2
  rw [← measureReal_def] at h4
  linarith

end ProbabilityTheory

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw

import Architect
import Mathlib.Topology.Order.IntermediateValue

/-!
# Monotone transport on the line

A continuous distribution function sends its own law to the uniform distribution.
Composing with the generalized inverse of a target distribution gives the desired law,
even when the target has atoms. The transport is monotone on the full-measure set where
the source distribution function takes values strictly between zero and one.

## Main statements

* `ProbabilityTheory.exists_quantile_transport`

## Tags

distribution function, quantile, monotone transport
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-! ### The probability integral transform -/

omit [IsProbabilityMeasure μ] in
/-- A continuous CDF attains every interior level. -/
@[blueprint "lem:cdf-level"
  (title := /-- Interior levels -/)
  (statement := /-- A continuous CDF takes all values in $(0,1)$. -/)
  (proof := /-- Use its limits and the intermediate value theorem. -/)
  (latexEnv := "lemma")]
private theorem cdf_level (hc : Continuous (cdf μ)) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ x, cdf μ x = u := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hu.1)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hu.2)).exists
  exact intermediate_value_univ a b hc (show u ∈ Icc _ _ from ⟨le_of_lt ha, le_of_lt hb⟩)

/-- A strict sublevel set has at least the prescribed mass. -/
@[blueprint "lem:cdf-lt"
  (title := /-- Lower bound -/)
  (statement := /-- For a continuous CDF $F$ of $\mu$ and $u\le1$, $\mu(F<u)\ge u$. -/)
  (proof := /-- Use \cref{lem:cdf-level} at levels below $u$. -/)
  (latexEnv := "lemma")]
private theorem measureReal_cdf_lt_ge (hc : Continuous (cdf μ)) {u : ℝ} (hu : u ≤ 1) :
    u ≤ μ.real {x | cdf μ x < u} := by
  by_contra! h
  obtain ⟨v, hv, hvu⟩ := exists_between h
  obtain ⟨y, hy⟩ := cdf_level hc ⟨measureReal_nonneg.trans_lt hv, hvu.trans_le hu⟩
  apply hv.not_ge
  rw [← hy, cdf_eq_real]
  exact measureReal_mono fun x hx ↦ ((monotone_cdf μ) hx).trans_lt (hy ▸ hvu)

/-- The continuous CDF of a real random variable gives a uniform random variable. -/
@[blueprint "lem:cdf-unif"
  (title := /-- Uniform ranks -/)
  (statement := /-- For a continuous CDF $F$ of $\mu$ and $0\le u\le1$, $\mu(F\le u)=u$. -/)
  (proof := /-- Use \cref{lem:cdf-lt,lem:cdf-level} on either side. -/)
  (latexEnv := "lemma")]
private theorem measureReal_cdf_le (hc : Continuous (cdf μ)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    μ.real {x | cdf μ x ≤ u} = u := by
  refine le_antisymm ?_ ((measureReal_cdf_lt_ge hc hu.2).trans
    (measureReal_mono fun x h ↦ (show cdf μ x < u from h).le))
  by_contra! h
  obtain ⟨v, huv, hv⟩ := exists_between h
  obtain ⟨y, hy⟩ := cdf_level hc ⟨hu.1.trans_lt huv, hv.trans_le measureReal_le_one⟩
  apply hv.not_ge
  rw [← hy, cdf_eq_real]
  exact measureReal_mono fun x hx ↦ ((monotone_cdf μ).reflect_lt
    (lt_of_le_of_lt hx (huv.trans_eq hy.symm))).le

/-- A continuous CDF almost surely avoids both endpoints under its own law. -/
@[blueprint "lem:cdf-ae"
  (title := /-- Interior ranks -/)
  (statement := /-- For a continuous CDF $F$ of $\mu$, $0<F<1$ almost surely under $\mu$. -/)
  (proof := /-- Apply \cref{lem:cdf-unif,lem:cdf-lt} at zero and one. -/)
  (latexEnv := "lemma")]
private theorem ae_cdf_mem_Ioo (hc : Continuous (cdf μ)) : ∀ᵐ x ∂μ, cdf μ x ∈ Ioo (0 : ℝ) 1 := by
  have h0 : ∀ᵐ x ∂μ, 0 < cdf μ x := by
    rw [ae_iff]
    simpa only [not_lt] using (measureReal_eq_zero_iff).mp (measureReal_cdf_le hc
      (show (0 : ℝ) ∈ Icc 0 1 by simp))
  have h1 : ∀ᵐ x ∂μ, cdf μ x < 1 := by
    rw [ae_iff, ← measureReal_eq_zero_iff]
    change μ.real {x | cdf μ x < 1}ᶜ = 0
    rw [probReal_compl_eq_one_sub (measurableSet_lt hc.measurable measurable_const)]
    exact sub_eq_zero.mpr (le_antisymm (measureReal_cdf_lt_ge hc le_rfl) measureReal_le_one)
  exact h0.and h1

/-! ### Inverting the target distribution -/

/-- The generalized inverse at an interior level is the first point reaching it. -/
@[blueprint "lem:cdf-inf"
  (title := /-- Generalized inverse -/)
  (statement := /-- For a CDF $F$ and $0<u<1$, $\inf\{F\ge u\}\le y\iff u\le F(y)$. -/)
  (proof := /-- The two limits bound the infimum. Use right continuity. -/)
  (latexEnv := "lemma")]
private theorem quantile_le_iff (ν : Measure ℝ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    sInf {x | u ≤ cdf ν x} ≤ y ↔ u ≤ cdf ν y := by
  let A := {x | u ≤ cdf ν x}
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds hu.1)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds hu.2)).exists
  have hn : A.Nonempty := ⟨b, le_of_lt hb⟩
  have hl : BddBelow A := ⟨a, fun x hx ↦
    ((monotone_cdf ν).reflect_lt (lt_of_lt_of_le ha hx)).le⟩
  have hr := ((cdf ν).right_continuous (sInf A)).mono
    (show A ⊆ Ici (sInf A) from fun _ hx ↦ csInf_le hl hx)
  have hm : u ≤ cdf ν (sInf A) := by
    rw [MonotoneOn.map_csInf_of_continuousWithinAt hr
      ((monotone_cdf ν).monotoneOn A) hn hl]
    exact le_csInf (hn.image _) (forall_mem_image.2 fun _ hx ↦ hx)
  exact ⟨fun h ↦ hm.trans (monotone_cdf ν h), fun h ↦ csInf_le hl h⟩

/-- A continuous source CDF gives a measurable transport to any real probability law.
It is monotone where the source CDF is strictly between zero and one. -/
@[blueprint "thm:cdf-map"
  (title := /-- Transport from continuous CDF $F$ to arbitrary CDF $G$ -/)
  (statement := /-- Some measurable transport $T$ has $Tx\le y\iff F(x)\le G(y)$ on $0<F(x)<1$. -/)
  (proof := /-- Invert $G$ by \cref{lem:cdf-inf,lem:cdf-ae,lem:cdf-unif}. -/)
  (latexEnv := "theorem")]
theorem exists_quantile_transport (hc : Continuous (cdf μ))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ T : ℝ → ℝ, Measurable T ∧ HasLaw T ν μ ∧
      MonotoneOn T {x | cdf μ x ∈ Ioo (0 : ℝ) 1} ∧
      ∀ x, cdf μ x ∈ Ioo (0 : ℝ) 1 → ∀ y, T x ≤ y ↔ cdf μ x ≤ cdf ν y := by
  let S := {x | cdf μ x ∈ Ioo (0 : ℝ) 1}
  have hs : MeasurableSet S := hc.measurable measurableSet_Ioo
  classical
  let T := S.piecewise (fun x ↦ sInf {y | cdf μ x ≤ cdf ν y}) (fun _ ↦ 0)
  have ht (x : ℝ) (hx : x ∈ S) (y : ℝ) : T x ≤ y ↔ cdf μ x ≤ cdf ν y := by
    rw [show T x = _ from piecewise_eq_of_mem _ _ _ hx]
    exact quantile_le_iff ν hx y
  have hT : Measurable T := by
    refine measurable_of_Iic fun y ↦ ?_
    have he : T ⁻¹' Iic y = (S ∩ {x | cdf μ x ≤ cdf ν y}) ∪ (Sᶜ ∩ {x | (0 : ℝ) ≤ y}) := by
      ext x
      by_cases hx : x ∈ S
      · simp [hx, ht x hx]
      · simp [hx, T]
    rw [he]
    exact (hs.inter (measurableSet_le hc.measurable measurable_const)).union
      (hs.compl.inter (measurableSet_le measurable_const measurable_const))
  refine ⟨T, hT, ⟨hT.aemeasurable, ?_⟩, ?_, ht⟩
  · have := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable (μ := μ)).2 inferInstance
    apply Measure.eq_of_cdf
    ext y
    rw [cdf_eq_real, map_measureReal_apply hT measurableSet_Iic]
    refine Eq.trans ?_ (measureReal_cdf_le hc ⟨cdf_nonneg ν y, cdf_le_one ν y⟩)
    apply measureReal_congr
    filter_upwards [ae_cdf_mem_Ioo hc] with x hx
    exact ht x hx y
  · intro x hx y hy hxy
    exact (ht x hx _).2 ((monotone_cdf μ hxy).trans ((ht y hy _).1 le_rfl))

end ProbabilityTheory

end

end

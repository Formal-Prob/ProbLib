/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Architect
import Mathlib.MeasureTheory.Measure.Real

/-!
# Convergence in measure from convergence on good events

The good event may depend on both the sample size and the precision of a test.
If convergence in measure fails, we can choose arbitrarily large sizes with large error
even after excluding the bad events at increasing precision. Replacing the observations
on measurable covers of those events gives almost sure convergence, a contradiction.
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory

/-- Convergence along every sequence of good observations implies convergence in measure
if the exceptional sets can be made arbitrarily small at each fixed precision. -/
@[blueprint "lem:in-measure-good-events"
  (title := /-- Convergence on good events -/)
  (statement := /-- On a finite measure space let $f_n,g$ be almost everywhere strongly measurable with values in a pseudometric space. For each $p>0$ suppose there are sets $B_{k,n}$ of outer measure eventually below $p$ in $n$ for each $k$. Suppose almost surely $f_{n_i}\to g$ whenever $k_i,n_i\to\infty$ and the sample avoids every $B_{k_i,n_i}$. Then $f_n\to g$ in measure. -/)
  (proof := /-- If a fixed error has measure at least $2p$ infinitely often, choose such $n_k\ge k$ with $B_{k,n_k}$ of measure below $p$. Replace $f_{n_k}$ by $g$ on measurable covers of the same measure. Any subsequence still making large errors contradicts the hypothesis. Thus the replacements converge almost surely and hence in measure. -/)
  (latexEnv := "lemma")]
theorem tendstoInMeasure_of_tendsto_on_good_events {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [PseudoMetricSpace E] {f : ℕ → Ω → E} {g : Ω → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ)
    (hgood : ∀ p : ℝ, 0 < p → ∃ bad : ℕ → ℕ → Set Ω,
      (∀ k, ∀ᶠ n in atTop, μ.real (bad k n) < p) ∧
      ∀ᵐ ω ∂μ, ∀ k n : ℕ → ℕ, Tendsto k atTop atTop → Tendsto n atTop atTop →
        (∀ i, ω ∉ bad (k i) (n i)) → Tendsto (fun i ↦ f (n i) ω) atTop (𝓝 (g ω))) :
    TendstoInMeasure μ f atTop g := by
  classical
  refine tendstoInMeasure_iff_measureReal_dist.mpr fun ε hε ↦ tendsto_order.mpr
    ⟨fun _ h ↦ .of_forall fun _ ↦ h.trans_le measureReal_nonneg, ?_⟩
  intro p hp
  by_contra h
  obtain ⟨bad, hsmall, hlim⟩ := hgood (p / 2) (half_pos hp)
  have select (k : ℕ) : ∃ n, k ≤ n ∧ μ.real (bad k n) < p / 2 ∧
      ¬ μ.real {ω | ε ≤ dist (f n ω) (g ω)} < p :=
    ((eventually_ge_atTop k).and_frequently
      ((hsmall k).and_frequently (not_eventually.mp h))).exists
  choose n hn hb herr using select
  have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  -- The exceptional sets need not be measurable.
  let s k := toMeasurable μ (bad k (n k))
  let X k := (s k).piecewise g (f (n k))
  -- A subsequence of large errors for X necessarily avoids the covers.
  have hX : TendstoInMeasure μ X atTop g := by
    refine tendstoInMeasure_of_tendsto_ae (fun k ↦ AEStronglyMeasurable.piecewise
      (measurableSet_toMeasurable _ _).nullMeasurableSet hg.restrict (hf _).restrict) ?_
    filter_upwards [hlim] with ω hω
    refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
    by_contra hδ'
    obtain ⟨k, hk, hfar⟩ := extraction_of_frequently_atTop (not_eventually.mp hδ')
    have hout (i) : ω ∉ s (k i) := by
      intro hi
      exact hfar i (by simpa [X, hi] using hδ)
    have ht := hω k (n ∘ k) hk.tendsto_atTop (hn'.comp hk.tendsto_atTop)
      (fun i hi ↦ hout i (subset_toMeasurable μ _ hi))
    obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.mp ht δ hδ).exists
    exact hfar i (by simpa [X, hout i] using hi)
  obtain ⟨k, hk⟩ := ((tendstoInMeasure_iff_measureReal_dist.mp hX ε hε).eventually
    (gt_mem_nhds (half_pos hp))).exists
  have hs : μ.real (s k) < p / 2 := by simpa [s, measureReal_def] using hb k
  apply herr k
  refine lt_of_le_of_lt (measureReal_mono ?_) ((measureReal_union_le _ _).trans_lt
    ((add_lt_add hs hk).trans_eq (add_halves p)))
  intro ω hω
  exact or_iff_not_imp_left.mpr fun hω' ↦ by simpa [X, hω'] using hω

end MeasureTheory

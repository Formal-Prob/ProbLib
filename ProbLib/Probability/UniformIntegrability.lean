/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.UniformIntegrable

import Architect
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Uniform integrability from a higher moment

A uniform bound in a higher exponent makes the lower norms uniformly small on sets of
small measure. This is the estimate needed to apply Vitali's convergence theorem.

## Main statements

* `MeasureTheory.unifIntegrable_of_eLpNorm_le`

## Tags

uniform integrability, moments
-/

public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

variable {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}

/-- Uniform bounds in a higher exponent give uniform integrability in every lower
positive exponent. -/
@[blueprint "lem:ui-higher"
  (title := /-- Uniform integrability -/)
  (statement := /-- If $0<p<q$, bounded $L^q$ families are uniformly $p$-integrable. -/)
  (proof := /-- On sets of mass $t$, apply Hölder with factor $t^{1/p-1/q}$. -/)
  (latexEnv := "lemma")]
theorem unifIntegrable_of_eLpNorm_le {p q C : ℝ≥0∞} (hp : 0 < p) (hpq : p < q)
    (hC : C ≠ ∞) {f : ι → Ω → E} (h : ∀ i, eLpNorm (f i) q μ ≤ C) :
    UnifIntegrable f p μ := by
  let a := 1 / p.toReal - 1 / q.toReal
  have ha : 0 < a := by
    have hp' := ENNReal.toReal_pos hp.ne' (hpq.trans_le le_top).ne
    rcases eq_or_ne q ∞ with rfl | hq
    · simp [a, hp']
    exact sub_pos.2 (one_div_lt_one_div_of_lt hp' ((ENNReal.toReal_lt_toReal
      (hpq.trans_le le_top).ne hq).2 hpq))
  have ht : Tendsto (fun t : ℝ≥0∞ ↦ C * t ^ a) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, ENNReal.zero_rpow_of_pos ha, mul_zero] using
      ENNReal.Tendsto.const_mul ((tendsto_id (x := 𝓝 (0 : ℝ≥0∞))).ennrpow_const a)
        (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ zero_le) (fun t ↦ iSup_le fun i ↦ iSup_le fun s ↦ iSup_le fun hs ↦ ?_)
  have hm := aestronglyMeasurable_of_eLpNorm_lt_top ((h i).trans_lt hC.lt_top)
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq.le hm.restrict).trans ?_
  rw [Measure.restrict_apply_univ]
  exact mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h i))
    (ENNReal.rpow_le_rpow hs ha.le)

end MeasureTheory

end

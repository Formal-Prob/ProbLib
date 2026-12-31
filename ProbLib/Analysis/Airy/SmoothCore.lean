/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import ProbLib.Analysis.Airy.Defs

import Architect
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import ProbLib.Analysis.Airy.Approximation
import ProbLib.Analysis.Airy.Forms

/-!
# Smooth interior tests give the same strict cuts

For a continuous potential path the same thresholds can be witnessed by polygons or by
smooth tests supported inside the positive half-line. Smoothing and linear interpolation
give approximations in opposite directions. Dominated convergence on the entries of the
trial matrices and compactness of the coefficient sphere preserve the strict inequalities.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped NNReal Topology ContDiff

namespace Airy

variable {d : ℕ} {Y : ℝ → ℝ} {f : Fin d → ℝ → ℝ} {u : ℕ → Fin d → ℝ → ℝ}

/-- Continuous expressions in two functions and their slopes converge under the integral
if they vanish when both functions and slopes vanish. -/
@[blueprint "lem:tw-dominated"
  (title := /-- Continuous integrands in position, values and slopes of continuous inputs -/)
  (statement := /-- Under \cref{def:tw-approx} integrals converge if zero on zero data. -/)
  (proof := /-- Bound on a compact box and apply dominated convergence. -/)
  (latexEnv := "lemma")]
private lemma tendsto_entry {a b : ℕ → ℝ → ℝ} {g h : ℝ → ℝ}
    (ha : Approximates a g) (hb : Approximates b h)
    (ca : ∀ n, Continuous (a n)) (cb : ∀ n, Continuous (b n))
    (F : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (hc : Continuous F) (hz : ∀ x, F (x, 0, 0, 0, 0) = 0) :
    Tendsto (fun n ↦ ∫ x in Ioi (0 : ℝ), F (x, a n x, deriv (a n) x, b n x, deriv (b n) x))
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), F (x, g x, deriv g x, h x, deriv h x))) := by
  obtain ⟨A, _, hA⟩ := ha
  obtain ⟨B, _, hB⟩ := hb
  let I := Icc (0 : ℝ) (max A B)
  have hk : IsCompact (I ×ˢ Icc (-A) A ×ˢ Icc (-A) A ×ˢ Icc (-B) B ×ˢ Icc (-B) B) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine tendsto_integral_of_dominated_convergence (I.indicator (fun _ ↦ C)) ?_ ?_ ?_ ?_
  · intro n
    exact (hc.measurable.comp (measurable_id.prodMk ((ca n).measurable.prodMk
      ((measurable_deriv _).prodMk ((cb n).measurable.prodMk
        (measurable_deriv _)))))).aestronglyMeasurable
  · have hi : IntegrableOn (fun _ ↦ C) I volume := continuous_const.integrableOn_Icc
    have hI : MeasurableSet I := measurableSet_Icc
    exact ((integrable_indicator_iff hI).mpr hi).integrableOn
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hA,
      ae_restrict_of_ae hB] with x hx ha hb
    obtain ⟨ha₁, ha₂, za⟩ := ha.1 n
    obtain ⟨hb₁, hb₂, zb⟩ := hb.1 n
    by_cases hi : x ∈ I
    · rw [indicator_of_mem hi]
      simp only [Real.norm_eq_abs, abs_le] at ha₁ ha₂ hb₁ hb₂
      exact hC _ ⟨hi, ha₁, ha₂, hb₁, hb₂⟩
    · have ht : max A B < x := lt_of_not_ge fun h ↦ hi ⟨hx.le, h⟩
      obtain ⟨ha', ha''⟩ := za ((le_max_left _ _).trans_lt ht)
      obtain ⟨hb', hb''⟩ := zb ((le_max_right _ _).trans_lt ht)
      simp [indicator_of_notMem hi, ha', ha'', hb', hb'', hz]
  · filter_upwards [ae_restrict_of_ae hA, ae_restrict_of_ae hB] with x hx hy
    exact (hc.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
      (hx.2.1.prodMk_nhds (hx.2.2.prodMk_nhds (hy.2.1.prodMk_nhds hy.2.2))))

/-- The strict inequality persists for one entire approximating family. -/
@[blueprint "lem:tw-persist"
  (title := /-- Compact Lipschitz trials and continuous paths -/)
  (statement := /-- Strict comparison persists under \cref{def:tw-approx} (\cref{def:tw-combine,def:tw-energy,def:tw-mass}). -/)
  (proof := /-- Use \cref{lem:tw-dominated,lem:tw-open,lem:tw-Q,lem:tw-M} (\cref{def:tw-energy-array,def:tw-mass-array,def:tw-quad}). -/)
  (latexEnv := "lemma")]
private lemma eventually_strict (hY : Continuous Y) {t : ℝ}
    (hs : ∀ i, HasCompactSupport (f i)) (hl : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i))
    (hus : ∀ n i, HasCompactSupport (u n i))
    (hul : ∀ n i, ∃ K : ℝ≥0, LipschitzWith K (u n i))
    (hu : ∀ i, Approximates (fun n ↦ u n i) (f i))
    (h : ∀ c, c ≠ 0 → energy Y (combine f c) < t * mass (combine f c)) :
    ∀ᶠ n in atTop, ∀ c, c ≠ 0 → energy Y (combine (u n) c) < t * mass (combine (u n) c) := by
  have hc (i) (n) := (hul n i).choose_spec.continuous
  have he : Tendsto (fun n ↦ energyMatrix Y (u n)) atTop (𝓝 (energyMatrix Y f)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    exact tendsto_entry (hu i) (hu j) (hc i) (hc j)
      (fun p ↦ p.2.2.1 * p.2.2.2.2 + p.1 * p.2.1 * p.2.2.2.1 -
        2 * Y p.1 * p.2.1 * p.2.2.2.2) (by fun_prop) (by simp)
  have hm : Tendsto (fun n ↦ massMatrix (u n)) atTop (𝓝 (massMatrix f)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    exact tendsto_entry (hu i) (hu j) (hc i) (hc j)
      (fun p ↦ p.2.1 * p.2.2.2.1) (by fun_prop) (by simp)
  have ho := isOpen_quad_lt (d := d) continuous_fst continuous_snd (continuous_const (y := t))
  have hlim : ∀ c, c ≠ 0 → quad (energyMatrix Y f) c < t * quad (massMatrix f) c := by
    intro c hne
    simpa only [energy_combine hY.locallyIntegrable hs hl, mass_combine
      (fun i ↦ (hl i).choose_spec.continuous) hs] using h c hne
  have hnear := ho.eventually_mem (x := (energyMatrix Y f, massMatrix f)) hlim
  filter_upwards [(he.prodMk_nhds hm).eventually hnear] with n hn c hne
  rw [energy_combine hY.locallyIntegrable (hus n) (hul n), mass_combine (fun i ↦ hc i n) (hus n)]
  exact hn c hne

/-- Smooth compactly supported interior tests and polygons give the same strict cut. -/
@[blueprint "lem:tw-smooth"
  (title := /-- Smooth core -/)
  (statement := /-- For continuous $Y$, $C_c^\infty(0,\infty)$ gives \cref{def:tw-below} (\cref{def:tw-combine,def:tw-energy,def:tw-mass}). -/)
  (proof := /-- Use \cref{lem:tw-to-smooth,lem:tw-to-grid,lem:tw-lip,lem:tw-persist} (\cref{def:tw-approx,def:tw-test}). -/)
  (latexEnv := "lemma")]
theorem below_eq_smooth {Y : ℝ → ℝ} (hY : Continuous Y) (k : ℕ) :
    below Y k = {t | ∃ f : Fin (k + 1) → ℝ → ℝ,
      (∀ i, ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) ∧
        tsupport (f i) ⊆ Set.Ioi 0) ∧
      ∀ c : Fin (k + 1) → ℝ, c ≠ 0 → energy Y (combine f c) < t * mass (combine f c)} := by
  ext t
  constructor
  · rintro ⟨f, hf, h⟩
    choose u hu ha using fun i ↦ (hf i).exists_smooth
    obtain ⟨n, hn⟩ := (eventually_strict (u := fun n i ↦ u i n) hY
      (fun i ↦ (hf i).2.1) (fun i ↦ (hf i).lipschitz) (fun n i ↦ (hu i n).2.1)
      (fun n i ↦ ContDiff.lipschitzWith_of_hasCompactSupport (hu i n).2.1
        (hu i n).1 (by simp)) ha h).exists
    exact ⟨fun i ↦ u i n, fun i ↦ hu i n, hn⟩
  · rintro ⟨f, hf, h⟩
    choose u hu ha using fun i ↦ exists_polygon ((hf i).1.of_le (by simp))
      (hf i).2.1 (hf i).2.2
    obtain ⟨n, hn⟩ := (eventually_strict (u := fun n i ↦ u i n) hY
      (fun i ↦ (hf i).2.1) (fun i ↦ ContDiff.lipschitzWith_of_hasCompactSupport
        (hf i).2.1 (hf i).1 (by simp)) (fun n i ↦ (hu i n).2.1)
      (fun n i ↦ (hu i n).lipschitz) ha h).exists
    exact ⟨fun i ↦ u i n, fun i ↦ hu i n, hn⟩

end Airy

end

end

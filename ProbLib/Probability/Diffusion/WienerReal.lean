/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import ProbLib.Probability.Diffusion.BrownianReal

import Architect
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# Wiener measure

Wiener measure is the unique law on continuous paths with Brownian coordinates.
We bundle the continuous paths of an existing Brownian motion and push its law forward.
Finite evaluations determine the law because they generate the Borel sets of path space.
We also prove that the bridge on `[0,R]` is independent of `B R` by computing the cross
covariances of the jointly Gaussian coordinates.

## Tags

Wiener measure, Brownian motion, continuous paths
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-! ### Construction -/

/-- A continuous-path version of standard Wiener measure exists. -/
@[blueprint "lem:tw-wiener-exists"
  (title := /-- Wiener law -/)
  (statement := /-- A probability on continuous paths has Brownian coordinate process. -/)
  (proof := /-- Map \cref{thm:real-brownian-exists} to paths. -/)
  (latexEnv := "lemma")]
theorem exists_wienerReal :
    ∃ W : Measure C(ℝ≥0, ℝ), IsProbabilityMeasure W ∧
      IsBrownianReal (fun t (b : C(ℝ≥0, ℝ)) ↦ b t) W := by
  obtain ⟨Ω, _, P, hP, B, hB, hm, hc⟩ := exists_isBrownianReal
  let path (ω : Ω) : C(ℝ≥0, ℝ) := ⟨_, hc ω⟩
  have hp : Measurable path := ContinuousMap.measurable_iff_eval.mpr hm
  refine ⟨P.map path, (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr hP,
    ⟨⟨fun I ↦ ?_⟩, ae_of_all _ fun b ↦ b.continuous⟩⟩
  have he : Measurable (fun b : C(ℝ≥0, ℝ) ↦ I.restrict (fun t ↦ b t)) :=
    Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval i.val
  refine ⟨he.aemeasurable, ?_⟩
  rw [Measure.map_map he hp]
  exact (hB.hasLaw I).map_eq

/-- Standard Wiener measure on the half-line. -/
@[blueprint "def:tw-wiener"
  (title := /-- Real Wiener measure -/)
  (statement := /-- Choose the law of \cref{lem:tw-wiener-exists}. -/)]
def wienerReal : Measure C(ℝ≥0, ℝ) := exists_wienerReal.choose

/-- Wiener measure has mass one. -/
@[blueprint "lem:tw-wiener-prob"
  (title := /-- Mass of Wiener measure -/)
  (statement := /-- The measure in \cref{def:tw-wiener} has mass one. -/)
  (proof := /-- Take the mass assertion of \cref{lem:tw-wiener-exists}. -/)
  (latexEnv := "lemma")]
instance isProbabilityMeasure_wienerReal : IsProbabilityMeasure wienerReal :=
  exists_wienerReal.choose_spec.1

/-- The coordinate process is Brownian under the chosen Wiener measure. -/
-- leanbrowse: supporting = Brownian coordinates
@[blueprint "lem:tw-brownian-coordinate"
  (title := /-- Coordinate process -/)
  (statement := /-- Evaluation on \cref{def:tw-wiener} is a real pre-Brownian process. -/)
  (proof := /-- Project the certificate of \cref{lem:tw-wiener-exists}. -/)
  (latexEnv := "lemma")]
theorem isPreBrownianReal_wienerReal :
    IsPreBrownianReal (fun t (b : C(ℝ≥0, ℝ)) ↦ b t) wienerReal :=
  exists_wienerReal.choose_spec.2.toIsPreBrownianReal

/-! ### Uniqueness -/

/-- The Brownian coordinate laws characterize Wiener measure among all path measures. -/
@[blueprint "lem:tw-unique"
  (title := /-- Uniqueness of Wiener measure -/)
  (statement := /-- The coordinates are Brownian exactly under \cref{def:tw-wiener}. -/)
  (proof := /-- Finite evaluations determine the law in \cref{lem:tw-wiener-exists}. -/)
  (latexEnv := "lemma")]
theorem isBrownianReal_iff_eq_wienerReal {W : Measure C(ℝ≥0, ℝ)} :
    IsBrownianReal (fun t (b : C(ℝ≥0, ℝ)) ↦ b t) W ↔ W = wienerReal := by
  have hw : IsBrownianReal (fun t (b : C(ℝ≥0, ℝ)) ↦ b t) wienerReal :=
    exists_wienerReal.choose_spec.2
  refine ⟨fun h ↦ ?_, fun e ↦ e.symm ▸ hw⟩
  let ev (b : C(ℝ≥0, ℝ)) (t : ℝ≥0) := b t
  have he : Measurable ev := Measurable.of_eval ContinuousMap.measurable_eval
  have limit {μ : Measure C(ℝ≥0, ℝ)} (hμ : IsBrownianReal (fun t b ↦ b t) μ) :
      IsProjectiveLimit (α := fun _ : ℝ≥0 ↦ ℝ) (μ.map ev) BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map I.measurable_restrict he]
    exact (hμ.hasLaw I).map_eq
  have hmap := (limit h).unique (limit hw)
  have hσ : ContinuousMap.measurableSpace (X := ℝ≥0) (Y := ℝ) =
      MeasurableSpace.comap ev MeasurableSpace.pi := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.pi,
      MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    rfl
  ext s hs
  rw [hσ, MeasurableSpace.measurableSet_comap] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  rw [← Measure.map_apply he ht, hmap, Measure.map_apply he ht]

/-! ### The Brownian bridge -/

/-- Subtracting the linear interpolation to the endpoint leaves an independent process. -/
@[blueprint "lem:tw-bridge"
  (title := /-- Independence of the Brownian bridge -/)
  (statement := /-- For pre-Brownian $B$ and $R>0$, $(B_t-tB_R/R)_{t\le R}\perp B_R$. -/)
  (proof := /-- These linear images are jointly Gaussian with zero cross covariance. -/)
  (latexEnv := "lemma")]
theorem IsPreBrownianReal.indepFun_bridge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {R : ℝ≥0} (hR : 0 < R) :
    IndepFun (fun ω (t : Set.Iic R) ↦ B t ω - (t.val : ℝ) / R * B R ω) (B R) P := by
  let U (t : Set.Iic R) (ω : Ω) := B t ω - (t.val : ℝ) / R * B R ω
  let Z (_ : Unit) := B R
  have hj : IsGaussianProcess (Sum.elim U Z) P := by
    apply hB.isGaussianProcess.of_isGaussianProcess
    rintro (t | _)
    · exact ⟨{t.val, R},
        { toFun x := x ⟨t.val, by simp⟩ - (t.val : ℝ) / R * x ⟨R, by simp⟩
          map_add' x y := by simp; ring
          map_smul' c x := by simp; ring }, by simp [U]⟩
    · exact ⟨{R},
        { toFun x := x ⟨R, by simp⟩
          map_add' x y := by simp
          map_smul' c x := by simp }, by simp [Z]⟩
  have hm := hB.aemeasurable
  have hi := hj.indepFun_of_covariance_eq_zero
    (fun t ↦ (hm t).sub ((hm R).const_mul _)) (fun _ ↦ hm R) (by
      intro t _
      have := hB.isGaussianProcess.isProbabilityMeasure
      have hL := fun r ↦ (hB.isGaussianProcess.hasGaussianLaw_eval r).memLp_two
      unfold U Z
      rw [covariance_fun_sub_left (hL _) ((hL R).const_mul _) (hL R),
        covariance_const_mul_left, hB.covariance_eval, hB.covariance_eval,
        min_eq_left (show t.val ≤ R from t.property), min_self,
        div_mul_cancel₀ _ (by positivity), sub_self])
  exact hi.comp measurable_id (measurable_pi_apply ())

end ProbabilityTheory

end

end

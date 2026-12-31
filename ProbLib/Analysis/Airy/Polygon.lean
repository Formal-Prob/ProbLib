/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import ProbLib.Analysis.Airy.Defs

import Architect
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dirichlet polygons

Finite linear combinations of polygons remain polygons. We glue slope bounds across knots
to get absolute continuity, then integrate squares by parts. The interval and half-line
formulas also apply to lattice interpolants.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace Airy

variable {f : ℝ → ℝ} {d : ℕ}

/-! ## Slopes -/

/-- Gluing affine pieces at their shared endpoints gives a Lipschitz bound. -/
-- leanbrowse: supporting = polygon calculus
@[blueprint "lem:tw-pieces"
  (title := /-- Gluing affine pieces -/)
  (statement := /-- A finite affine subdivision of $[u,v]$ gives a Lipschitz bound. -/)
  (proof := /-- Split at an interior knot and take the larger bound. -/)
  (latexEnv := "lemma")]
lemma exists_lipschitzOnWith_of_affine {u v : ℝ} (s : Finset ℝ)
    (h : ∀ a b, u ≤ a → b ≤ v → a < b → (∀ x ∈ Ioo a b, x ∉ s) →
      ∃ p q : ℝ, ∀ x ∈ Icc a b, f x = p * x + q) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Icc u v) := by
  classical
  suffices ∃ K : ℝ≥0, ∀ a b, u ≤ a → b ≤ v → a < b →
      dist (f a) (f b) ≤ K * (b - a) by
    obtain ⟨K, hK⟩ := this
    refine ⟨K, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · simpa [Real.dist_eq, abs_sub_comm a b, abs_of_pos (sub_pos.mpr hab)]
        using hK a b ha.1 hb.2 hab
    · simp
    · rw [dist_comm, Real.dist_eq a b, abs_of_pos (sub_pos.mpr hab)]
      exact hK b a hb.1 ha.2 hab
  induction s using Finset.induction_on generalizing u v with
  | empty =>
    by_cases huv : u < v
    · obtain ⟨p, q, hp⟩ := h u v le_rfl le_rfl huv (by simp)
      refine ⟨‖p‖₊, fun a b ha hb hab ↦ ?_⟩
      rw [Real.dist_eq, hp a ⟨ha, hab.le.trans hb⟩, hp b ⟨ha.trans hab.le, hb⟩,
        add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_sub_comm a b,
        abs_of_pos (sub_pos.mpr hab)]
      exact le_rfl
    · exact ⟨0, fun a b ha hb hab ↦ (huv (ha.trans_lt (hab.trans_le hb))).elim⟩
  | @insert z s _ ih =>
    obtain ⟨L, hl⟩ := ih (u := u) (v := min z v) fun a b ha hb hab hs ↦
      h a b ha (le_min_iff.mp hb).2 hab fun x hx ↦ fun hi ↦ (not_or.mpr
        ⟨(hx.2.trans_le (le_min_iff.mp hb).1).ne, hs x hx⟩) (Finset.mem_insert.mp hi)
    obtain ⟨R, hr⟩ := ih (u := max z u) (v := v) fun a b ha hb hab hs ↦
      h a b (max_le_iff.mp ha).2 hb hab fun x hx ↦ fun hi ↦ (not_or.mpr
        ⟨((max_le_iff.mp ha).1.trans_lt hx.1).ne', hs x hx⟩) (Finset.mem_insert.mp hi)
    refine ⟨max L R, fun a b ha hb hab ↦ ?_⟩
    have left (y) (hy : y ≤ min z v) (hay : a < y) :=
      (hl a y ha hy hay).trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (le_max_left L R)) (sub_nonneg.mpr hay.le))
    have right (x) (hx : max z u ≤ x) (hxb : x < b) :=
      (hr x b hx hb hxb).trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (le_max_right L R)) (sub_nonneg.mpr hxb.le))
    rcases le_or_gt b z with hz | hz
    · exact left b (le_min hz hb) hab
    rcases le_or_gt z a with hza | hza
    · exact right a (max_le hza ha) hab
    refine (dist_triangle _ (f z) _).trans ?_
    rw [show b - a = (z - a) + (b - z) by ring, mul_add]
    exact add_le_add (left z (le_min le_rfl (hz.le.trans hb)) hza)
      (right z (max_le le_rfl (ha.trans hza.le)) hz)

/-- A test is zero, with zero derivative, beyond a finite cutoff. -/
-- leanbrowse: supporting = polygon calculus
@[blueprint "lem:cutoff"
  (title := /-- Right cutoff -/)
  (statement := /-- A test of \cref{def:tw-test} and its derivative vanish on some $[R,\infty)$, $R>0$. -/)
  (proof := /-- Bound the compact support from above. -/)
  (latexEnv := "lemma")]
lemma IsTest.cutoff (hf : IsTest f) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ≥ R, f x = 0 ∧ deriv f x = 0 := by
  obtain ⟨B, hB⟩ := hf.2.1.isCompact.bddAbove
  refine ⟨max B 0 + 1, by positivity, fun x hx ↦ ?_⟩
  have h : x ∉ tsupport f := fun h ↦ by linarith [hB h, le_max_left B (0 : ℝ)]
  exact ⟨image_eq_zero_of_notMem_tsupport h, deriv_of_notMem_tsupport h⟩

/-- A polygon has a global Lipschitz constant, including across the endpoints. -/
-- leanbrowse: supporting = polygon calculus
@[blueprint "lem:tw-lip"
  (title := /-- Polygon slopes -/)
  (statement := /-- Every polygon of \cref{def:tw-test} is Lipschitz. -/)
  (proof := /-- Clamp to the interval in \cref{lem:cutoff} and use \cref{lem:tw-pieces}. -/)
  (latexEnv := "lemma")]
lemma IsTest.lipschitz (hf : IsTest f) : ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨R, hR, hz⟩ := hf.cutoff
  obtain ⟨s, hs⟩ := hf.2.2.2
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_of_affine (u := 0) (v := R) s
    (fun a b _ _ ↦ hs a b)
  have he (x : ℝ) : f (projIcc 0 R hR.le x) = f x := by
    rcases le_or_gt x 0 with hx | hx
    · rw [projIcc_of_le_left hR.le hx, hf.2.2.1 x hx]
      exact hf.2.2.1 0 le_rfl
    rcases le_or_gt R x with h | h
    · rw [projIcc_of_right_le hR.le h, (hz x h).1]
      exact (hz R le_rfl).1
    rw [projIcc_of_mem hR.le ⟨hx.le, h.le⟩]
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [← he x, ← he y]
  refine (hK.dist_le_mul _ (projIcc 0 R hR.le x).property _
    (projIcc 0 R hR.le y).property).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  simpa using! (LipschitzWith.projIcc hR.le).dist_le_mul x y

/-! ## Finite trial spaces -/

/-- Finite combinations are affine off the union of the knots. -/
-- leanbrowse: supporting = polygon calculus
@[blueprint "lem:tw-sum"
  (title := /-- Trial polygons -/)
  (statement := /-- \cref{def:tw-combine} preserves \cref{def:tw-test}. -/)
  (proof := /-- Sum the affine formulas on every common piece. -/)
  (latexEnv := "lemma")]
lemma IsTest.combine {g : Fin d → ℝ → ℝ} (hg : ∀ i, IsTest (g i)) (c : Fin d → ℝ) :
    IsTest (Airy.combine g c) := by
  classical
  refine ⟨continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hg i).1, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun i ↦ (hg i).2.1.isCompact)
    intro x hx
    by_contra hn
    exact hx (Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _
      (image_eq_zero_of_notMem_tsupport fun h ↦ hn (mem_iUnion.mpr ⟨i, h⟩)))
  · intro x hx
    exact Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ ((hg i).2.2.1 x hx)
  · choose s hs using fun i ↦ (hg i).2.2.2
    refine ⟨Finset.univ.biUnion s, fun a b hab h ↦ ?_⟩
    choose p q he using fun i ↦ hs i a b hab fun x hx hi ↦
      h x hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
    refine ⟨∑ i, c i * p i, ∑ i, c i * q i, fun x hx ↦ ?_⟩
    simp only [Airy.combine, he _ x hx, Finset.sum_mul, mul_add, mul_assoc, Finset.sum_add_distrib]

/-- Differentiation commutes almost everywhere with a finite trial sum. -/
-- leanbrowse: supporting = polygon calculus
@[blueprint "lem:tw-sum-deriv"
  (title := /-- Trial derivatives -/)
  (statement := /-- For almost everywhere differentiable inputs $(f_c)'=(f')_c$ almost everywhere (\cref{def:tw-combine}). -/)
  (proof := /-- Intersect the finitely many full measure sets and differentiate. -/)
  (latexEnv := "lemma")]
lemma deriv_combine_ae {g : Fin d → ℝ → ℝ}
    (hg : ∀ i, ∀ᵐ x, DifferentiableAt ℝ (g i) x) (c : Fin d → ℝ) :
    deriv (combine g c) =ᵐ[volume] combine (fun i ↦ deriv (g i)) c := by
  filter_upwards [ae_all_iff.mpr hg] with x hx
  exact (HasDerivAt.fun_sum (u := Finset.univ) (A := fun i y ↦ c i * g i y)
    fun i _ ↦ (hx i).hasDerivAt.const_mul (c i)).deriv

/-- Every nonzero test has strictly positive mass. -/
-- leanbrowse: supporting = polygon calculus
@[blueprint "lem:tw-pos"
  (title := /-- Positive mass -/)
  (statement := /-- Nonzero tests in \cref{def:tw-test} have positive \cref{def:tw-mass}. -/)
  (proof := /-- The square is continuous, compactly supported and positive somewhere. -/)
  (latexEnv := "lemma")]
lemma IsTest.mass_pos (hf : IsTest f) (hne : f ≠ 0) : 0 < mass f := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  change f x ≠ 0 at hx
  rw [mass, setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ by
    simp [hf.2.2.1 y (not_lt.mp hy)])]
  exact (hf.1.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (by simpa only [sq] using hf.2.1.mul_left (f := f)) (fun y ↦ sq_nonneg _) (pow_ne_zero 2 hx)

/-! ## Integrals -/

/-- The square of a polygonal derivative is integrable on the whole line. -/
-- leanbrowse: supporting = polygon calculus
@[blueprint "lem:tw-K"
  (title := /-- Kinetic energy -/)
  (statement := /-- Tests in \cref{def:tw-test} have square integrable derivative. -/)
  (proof := /-- Use \cref{lem:tw-lip} and compact support. -/)
  (latexEnv := "lemma")]
lemma IsTest.integrable_deriv_sq (hf : IsTest f) : Integrable fun x ↦ deriv f x ^ 2 := by
  obtain ⟨K, hK⟩ := hf.lipschitz
  apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport f)
  · exact Measure.integrableOn_of_bounded hf.2.1.isCompact.measure_lt_top.ne
      ((measurable_deriv f).pow_const 2).aestronglyMeasurable
      (M := (K : ℝ) ^ 2) (ae_of_all _ fun x ↦ by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le_of_lipschitz hK) _)
  · exact fun x hx ↦ by simp [deriv_of_notMem_tsupport hx]

/-- A locally integrable weight times a continuous compact factor and a Lipschitz
derivative is integrable. -/
-- leanbrowse: supporting = polygon calculus
@[blueprint "lem:tw-weighted"
  (title := /-- Weighted cross term -/)
  (statement := /-- $Yfg'$ is integrable for local $L^1$ weight, $f\in C_c$, Lipschitz $g$. -/)
  (proof := /-- Restrict to the support of $f$ and bound $g'$. -/)
  (latexEnv := "lemma")]
lemma integrable_mul_deriv {μ : Measure ℝ} {g Y : ℝ → ℝ} {K : ℝ≥0}
    (hY : LocallyIntegrable Y μ) (hf : Continuous f) (hs : HasCompactSupport f)
    (hg : LipschitzWith K g) : Integrable (fun x ↦ Y x * f x * deriv g x) μ := by
  have hi : Integrable (fun x ↦ Y x * f x) μ :=
    ((hY.mul_continuous hf).integrableOn_isCompact hs.isCompact).integrable_of_forall_notMem_eq_zero
      fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  exact hi.mul_bdd (measurable_deriv g).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ norm_deriv_le_of_lipschitz hg)

/-- A continuous weight times a squared test is integrable. -/
-- leanbrowse: supporting = polygon calculus
@[blueprint "lem:tw-wt"
  (title := /-- Weighted squares -/)
  (statement := /-- For continuous $w$ and $f$ as in \cref{def:tw-test}, $wf^2$ is integrable. -/)
  (proof := /-- The product is continuous with compact support. -/)
  (latexEnv := "lemma")]
lemma IsTest.integrable_mul_sq {w : ℝ → ℝ} (hf : IsTest f) (hw : Continuous w) :
    Integrable (fun x ↦ w x * f x ^ 2) :=
  (hw.mul (hf.1.pow 2)).integrable_of_hasCompactSupport
    (by simp only [sq]; exact (hf.2.1.mul_left (f := f)).mul_left (f := w))

/-- The kinetic and position terms together are integrable. -/
-- leanbrowse: supporting = polygon calculus
@[blueprint "lem:tw-free-int"
  (title := /-- Integrable free form -/)
  (statement := /-- For a test of \cref{def:tw-test}, $f'^2+xf^2$ is integrable. -/)
  (proof := /-- Use \cref{lem:tw-K,lem:tw-wt}. -/)
  (latexEnv := "lemma")]
lemma IsTest.integrable_free (hf : IsTest f) :
    Integrable (fun x ↦ deriv f x ^ 2 + x * f x ^ 2) := by
  exact hf.integrable_deriv_sq.add (hf.integrable_mul_sq continuous_id)

/-- Local integrability of the path suffices to integrate the noise term of a test. -/
-- leanbrowse: supporting = polygon calculus
@[blueprint "lem:tw-L1"
  (title := /-- Integrable noise -/)
  (statement := /-- For local $L^1$ paths and tests of \cref{def:tw-test}, $2Yff'$ is integrable on the ray. -/)
  (proof := /-- Use \cref{lem:tw-lip,lem:tw-weighted}. -/)
  (latexEnv := "lemma")]
lemma IsTest.integrableOn_noise {Y : ℝ → ℝ} (hf : IsTest f)
    (h : LocallyIntegrable Y (volume.restrict (Ioi 0))) :
    IntegrableOn (fun x ↦ 2 * Y x * f x * deriv f x) (Ioi 0) := by
  obtain ⟨K, hk⟩ := hf.lipschitz
  exact integrable_mul_deriv (h.continuous_mul continuous_const) hf.1 hf.2.1 hk

/-- Separate the free form from the noise without assuming a continuous path. -/
-- leanbrowse: supporting = polygon calculus
@[blueprint "lem:tw-split"
  (title := /-- Energy decomposition -/)
  (statement := /-- For local $L^1$ paths and tests $Q_Y=Q_0-\int 2Yff'$ (\cref{def:tw-energy,def:tw-test}). -/)
  (proof := /-- Use \cref{lem:tw-free-int,lem:tw-L1}. -/)
  (latexEnv := "lemma")]
lemma IsTest.energy_eq_sub {Y : ℝ → ℝ} (hf : IsTest f)
    (h : LocallyIntegrable Y (volume.restrict (Ioi 0))) :
    energy Y f = energy (fun _ ↦ 0) f - ∫ x in Ioi (0 : ℝ), 2 * Y x * f x * deriv f x := by
  simp only [energy, mul_zero, zero_mul, sub_zero]
  exact integral_sub hf.integrable_free.integrableOn (hf.integrableOn_noise h)

/-- Integration by parts against a locally absolutely continuous weight. -/
-- leanbrowse: supporting = polygon calculus
@[blueprint "lem:tw-parts"
  (title := /-- Integration by parts -/)
  (statement := /-- For locally absolutely continuous $P$ and a test $f$, $\int_a^\infty 2Pff'=-P(a)f(a)^2-\int_a^\infty P'f^2$ (\cref{def:tw-test}). -/)
  (proof := /-- Truncate by \cref{lem:cutoff} and apply \cref{lem:tw-lip} to the square. -/)
  (latexEnv := "lemma")]
lemma IsTest.integral_Ioi_mul_deriv {P : ℝ → ℝ} (hf : IsTest f) (a : ℝ)
    (hP : ∀ b ≥ a, AbsolutelyContinuousOnInterval P a b) :
    (∫ x in Ioi a, 2 * P x * f x * deriv f x) =
      -P a * f a ^ 2 - ∫ x in Ioi a, deriv P x * f x ^ 2 := by
  obtain ⟨K, hK⟩ := hf.lipschitz
  obtain ⟨R, _, hz⟩ := hf.cutoff
  let b := max a R
  have hab : a ≤ b := le_max_left _ _
  have cut (g : ℝ → ℝ) (hg : ∀ x ≥ b, g x = 0) :
      (∫ x in Ioi a, g x) = ∫ x in a..b, g x := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun x hx ↦ hg x (le_of_not_ge fun h ↦ hx.2 ⟨hx.1, h⟩)
  have hzero (x) (hx : b ≤ x) := (hz x ((le_max_right a R).trans hx)).1
  rw [cut _ (fun x hx ↦ by simp [hzero x hx]), cut (fun x ↦ deriv P x * f x ^ 2)
    (fun x hx ↦ by simp [hzero x hx])]
  have hac : AbsolutelyContinuousOnInterval f a b :=
    hK.lipschitzOnWith.absolutelyContinuousOnInterval
  simp only [sq]
  rw [← show P b * (f b * f b) - P a * (f a * f a) = -P a * (f a * f a) by
    rw [hzero b le_rfl]; ring, ← (hP b hab).integral_mul_deriv_eq_deriv_mul (hac.fun_mul hac)]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hK.ae_differentiableAt_real] with x hx _
  rw [(hx.hasDerivAt.fun_mul hx.hasDerivAt).deriv]
  ring

end Airy

end

end

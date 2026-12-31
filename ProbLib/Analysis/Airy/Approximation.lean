/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import ProbLib.Analysis.Airy.Grid

import Architect
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Approximating the two Airy cores

A polygon can be smoothed without losing the boundary condition. We convolve with a
normalized bump and translate to the right by twice its radius. Conversely, chord slopes
of a smooth test are derivatives at nearby points. Both constructions give common bounds
and almost everywhere convergence for values and first derivatives.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter ContinuousLinearMap Metric
open scoped NNReal Topology ContDiff Convolution

namespace Airy

variable {f : ℝ → ℝ}

/-- Approximation with bounded values and slopes and a common right cutoff.
All bounds and limits are required only almost everywhere. -/
@[blueprint "def:tw-approx"
  (title := /-- Bounded approximation -/)
  (statement := /-- A.e. $u_n,u_n'$ converge to $f,f'$, are bounded by $B$ and vanish past $B$. -/)]
def Approximates (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ x : ℝ,
    (∀ n, ‖u n x‖ ≤ B ∧ ‖deriv (u n) x‖ ≤ B ∧
      (B < x → u n x = 0 ∧ deriv (u n) x = 0)) ∧
    Tendsto (fun n ↦ u n x) atTop (𝓝 (f x)) ∧
    Tendsto (fun n ↦ deriv (u n) x) atTop (𝓝 (deriv f x))

/-- Separate bounds and a support cutoff give a single bound for approximation. -/
@[blueprint "lem:limits"
  (title := /-- Common bound -/)
  (statement := /-- Separate a.e. bounds and a right cutoff suffice in \cref{def:tw-approx}. -/)
  (proof := /-- Past the cutoff the functions are locally zero. -/)
  (latexEnv := "lemma")]
private lemma approximates_of_bounds {u : ℕ → ℝ → ℝ} {R C K : ℝ}
    (hr : ∀ n x, R < x → u n x = 0)
    (hv : ∀ᵐ x : ℝ, ∀ n, ‖u n x‖ ≤ C ∧ ‖deriv (u n) x‖ ≤ K)
    (ht : ∀ᵐ x : ℝ, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x)) ∧
      Tendsto (fun n ↦ deriv (u n) x) atTop (𝓝 (deriv f x))) : Approximates u f := by
  refine ⟨max (max 0 R) (max C K), (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  filter_upwards [hv, ht] with x hx h
  refine ⟨fun n ↦ ⟨(hx n).1.trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hx n).2.trans ((le_max_right _ _).trans (le_max_right _ _)), fun h' ↦ ?_⟩, h⟩
  have hR : R < x := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) h'
  have he : u n =ᶠ[𝓝 x] fun _ ↦ 0 := (lt_mem_nhds hR).mono (hr n)
  exact ⟨hr n x hR, by rw [he.deriv_eq, deriv_const]⟩

/-! ## Smoothing -/

/-- Away from the knots the derivative is locally constant. -/
@[blueprint "lem:ae-d"
  (title := /-- Continuity of slopes -/)
  (statement := /-- Test derivatives are continuous almost everywhere (\cref{def:tw-test}). -/)
  (proof := /-- Exclude the finitely many knots and differentiate locally. -/)
  (latexEnv := "lemma")]
private lemma IsTest.ae_continuousAt_deriv (hf : IsTest f) :
    ∀ᵐ x, ContinuousAt (deriv f) x := by
  obtain ⟨s, hs⟩ := hf.2.2.2
  have hn : ∀ᵐ x : ℝ, x ∉ (s : Set ℝ) := ae_iff.mpr
    (by simpa only [not_not, ofPred_mem_eq] using s.finite_toSet.measure_zero volume)
  filter_upwards [hn] with x hx
  obtain ⟨a, b, hx', hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (s.finite_toSet.isClosed.isOpen_compl.mem_nhds hx)
  obtain ⟨p, q, hp⟩ := hs a b (hx'.1.trans hx'.2) (fun _ hy ↦ hab hy)
  have he : f =ᶠ[𝓝 x] fun y ↦ p * y + q :=
    (isOpen_Ioo.eventually_mem hx').mono fun y hy ↦ hp y (Ioo_subset_Icc_self hy)
  have hc : ContDiff ℝ 1 (fun y : ℝ ↦ p * y + q) := by fun_prop
  exact (hc.continuous_deriv le_rfl).continuousAt.congr he.deriv.symm

/-- A normalized local average preserves a uniform bound. -/
@[blueprint "lem:avg"
  (title := /-- Bounded averages -/)
  (statement := /-- A normalized bump convolution preserves an absolute bound. -/)
  (proof := /-- Integrate the bound against the nonnegative kernel. -/)
  (latexEnv := "lemma")]
private lemma norm_average_le (φ : ContDiffBump (0 : ℝ)) {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) (x : ℝ) :
    ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) x‖ ≤ C := by
  rw [convolution_lsmul]
  have hi := (φ.integrable_normed (μ := volume)).mul_const C
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun t ↦ ?_)).trans ?_
  · rw [norm_smul, Real.norm_of_nonneg (φ.nonneg_normed _)]
    exact mul_le_mul_of_nonneg_left (h _) (φ.nonneg_normed _)
  · rw [integral_mul_const, φ.integral_normed, one_mul]

/-- A Lipschitz bound permits differentiation of a bump average under the integral. -/
@[blueprint "lem:avg-d"
  (title := /-- Derivative of a local average -/)
  (statement := /-- For Lipschitz $f$, $(\phi*f)'=\phi*f'$ for normalized bumps. -/)
  (proof := /-- Dominate the difference quotients by the kernel times the Lipschitz bound. -/)
  (latexEnv := "lemma")]
private lemma deriv_average (φ : ContDiffBump (0 : ℝ)) {K : ℝ≥0} (hl : LipschitzWith K f) (x : ℝ) :
    deriv (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) x =
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] deriv f) x := by
  let w := φ.normed volume
  have hw : Continuous w := φ.continuous_normed
  have hi (y : ℝ) : Integrable (fun t ↦ w t * f (y - t)) :=
    Continuous.integrable_of_hasCompactSupport
      (hw.mul (hl.continuous.comp (continuous_const.sub continuous_id)))
      ((φ.hasCompactSupport_normed (μ := volume)).mul_right (f' := fun t ↦ f (y - t)))
  have hm : Measurable (fun t ↦ w t * deriv f (x - t)) :=
    hw.measurable.mul ((measurable_deriv f).comp (measurable_const.sub measurable_id))
  refine (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun y t ↦ w t * f (y - t)) (x₀ := x) univ_mem
    (Eventually.of_forall fun y ↦ (hi y).aestronglyMeasurable) (hi x)
    hm.aestronglyMeasurable ?_ ((φ.integrable_normed (μ := volume)).mul_const (K : ℝ)) ?_).2.deriv
  · refine ae_of_all _ fun t ↦ LipschitzOnWith.of_dist_le_mul fun y _ z _ ↦ ?_
    rw [Real.dist_eq, ← mul_sub, abs_mul, ← Real.dist_eq, Real.coe_nnabs, abs_mul,
      abs_of_nonneg K.coe_nonneg, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using hl.dist_le_mul (y - t) (z - t))
      (abs_nonneg _)
  · filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae
      hl.ae_differentiableAt_real] with t ht
    simpa using (ht.hasDerivAt.comp x ((hasDerivAt_id' x).sub_const t)).const_mul (w t)

/-- The translated average vanishes on the two exterior rays. -/
@[blueprint "lem:avg0"
  (title := /-- Exterior zeros -/)
  (statement := /-- A $2r$ shift sends data zero off $(0,R)$ to zero off $(r,R+3r)$. -/)
  (proof := /-- The averaging ball sees only zeros. -/)
  (latexEnv := "lemma")]
private lemma average_zero (φ : ContDiffBump (0 : ℝ)) {R : ℝ}
    (hl : ∀ x ≤ 0, f x = 0) (hr : ∀ x ≥ R, f x = 0)
    (x : ℝ) (hx : x ≤ φ.rOut ∨ R + 3 * φ.rOut ≤ x) :
    (φ.normed volume ⋆[lsmul ℝ ℝ, volume] f) (x - 2 * φ.rOut) = 0 := by
  have hz (y : ℝ) (hy : y ∈ ball (x - 2 * φ.rOut) φ.rOut) : f y = 0 := by
    rw [mem_ball, Real.dist_eq, abs_lt] at hy
    rcases hx with h | h
    · exact hl y (by linarith)
    · exact hr y (by linarith)
  have he := hz _ (mem_ball_self φ.rOut_pos)
  exact (ContDiffBump.normed_convolution_eq_right (φ := φ)
    (fun y hy ↦ (hz y hy).trans he.symm)).trans he

/-- Every polygon admits bounded approximation by smooth interior tests. -/
-- leanbrowse: supporting = approximation of the cores
@[blueprint "lem:tw-to-smooth"
  (title := /-- From polygons to smooth tests -/)
  (statement := /-- Tests have \cref{def:tw-approx} by $C_c^\infty(0,\infty)$ functions (\cref{def:tw-test}). -/)
  (proof := /-- Use \cref{lem:cutoff,lem:tw-lip,lem:avg0,lem:avg-d,lem:avg,lem:ae-d,lem:limits}. -/)
  (latexEnv := "lemma")]
lemma IsTest.exists_smooth (hf : IsTest f) :
    ∃ u : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n) ∧
      tsupport (u n) ⊆ Ioi 0) ∧ Approximates u f := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hpos (n) : 0 < r n := by unfold r; positivity
  let φ (n) : ContDiffBump (0 : ℝ) :=
    ⟨r n / 2, r n, half_pos (hpos n), half_lt_self (hpos n)⟩
  let u (n) (x : ℝ) := ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f) (x - 2 * r n)
  obtain ⟨R, _, hr⟩ := hf.cutoff
  obtain ⟨K, hk⟩ := hf.lipschitz
  obtain ⟨C, hc⟩ := hf.2.1.exists_bound_of_continuous hf.1
  have hz (n x) (hx : x ≤ r n ∨ R + 3 ≤ x) : u n x = 0 := by
    apply average_zero (φ n) hf.2.2.1 (fun y hy ↦ (hr y hy).1)
    have hle : r n ≤ 1 := (div_le_self (by norm_num) (by simp))
    change x ≤ r n ∨ R + 3 * r n ≤ x
    exact hx.imp_right fun h ↦ by linarith
  have hd (n x) : deriv (u n) x =
      ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] deriv f) (x - 2 * r n) := by
    unfold u
    rw [deriv_comp_sub_const, deriv_average (φ n) hk]
  refine ⟨u, fun n ↦ ?_, approximates_of_bounds (R := R + 3) (C := C) (K := K)
    (fun n x hx ↦ hz n x (.inr hx.le)) ?_ ?_⟩
  · have hs : tsupport (u n) ⊆ Icc (r n) (R + 3) := by
      apply closure_minimal _ isClosed_Icc
      exact fun x hx ↦ ⟨le_of_not_ge fun h ↦ hx (hz n x (.inl h)),
        le_of_not_ge fun h ↦ hx (hz n x (.inr h))⟩
    refine ⟨?_, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs,
      fun _ hx ↦ (hpos n).trans_le (hs hx).1⟩
    have hdif : ContDiff ℝ ∞ ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f) :=
      (φ n).hasCompactSupport_normed.contDiff_convolution_left _
        (φ n).contDiff_normed hf.1.locallyIntegrable
    exact hdif.comp (contDiff_id.sub contDiff_const)
  · exact ae_of_all _ fun x n ↦ ⟨norm_average_le (φ n) hc _, by
      rw [hd n x]
      exact norm_average_le (φ n) (fun _ ↦ norm_deriv_le_of_lipschitz hk) _⟩
  · filter_upwards [hf.ae_continuousAt_deriv] with x hx
    have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hs : Tendsto (fun n ↦ x - 2 * r n) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).sub (ht.const_mul 2)
    simp only [hd]
    exact ⟨ContDiffBump.convolution_tendsto_right (φ := φ) ht
        (Eventually.of_forall fun _ ↦ hf.1.aestronglyMeasurable)
        ((hf.1.tendsto x).comp tendsto_snd) hs,
      ContDiffBump.convolution_tendsto_right (φ := φ) ht
        (Eventually.of_forall fun _ ↦ (measurable_deriv f).aestronglyMeasurable)
        (hx.tendsto.comp tendsto_snd) hs⟩

/-! ## Chord approximation -/

/-- Each chord has the slope of the original function at a nearby point. -/
@[blueprint "lem:tw-chord"
  (title := /-- Chord data -/)
  (statement := /-- For differentiable data and $h>0$, almost everywhere the slope of \cref{def:tw-grid} is a derivative at distance at most $h$. -/)
  (proof := /-- Use \cref{lem:tw-grid-slope,lem:tw-grid-eq} and the mean value theorem. -/)
  (latexEnv := "lemma")]
private lemma grid_chord {h : ℝ} (hh : 0 < h) (hf : Differentiable ℝ f) :
    ∀ᵐ x : ℝ, ∃ a y, x - h ≤ a ∧ a ≤ x ∧ x - h ≤ y ∧ y ≤ x + h ∧
      grid h f x = f a + (x - a) * deriv f y ∧ deriv (grid h f) x = deriv f y := by
  filter_upwards [grid_deriv_ae hh f] with x hx
  obtain ⟨j, ⟨ha, hb⟩, hd⟩ := hx
  obtain ⟨y, ⟨hl, hr⟩, hy⟩ := exists_deriv_eq_slope f (lt_add_of_pos_right (j * h) hh)
    hf.continuous.continuousOn hf.differentiableOn
  rw [add_sub_cancel_left] at hy
  exact ⟨j * h, y, by linarith, ha.le, by linarith, by linarith,
    by rw [hy, grid_eq hh f j ⟨ha.le, hb.le⟩], hd.trans hy.symm⟩

/-- A compactly supported interior function with continuous derivative admits polygonal
approximation with bounded slopes and a common right cutoff. -/
-- leanbrowse: supporting = approximation of the cores
@[blueprint "lem:tw-to-grid"
  (title := /-- From smooth tests to polygons -/)
  (statement := /-- Every $C_c^1(0,\infty)$ function admits \cref{def:tw-approx} by tests of \cref{def:tw-test}. -/)
  (proof := /-- Apply \cref{lem:tw-grid-test,lem:tw-chord,lem:limits} with shrinking spacing (\cref{def:tw-grid}). -/)
  (latexEnv := "lemma")]
lemma exists_polygon (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ioi 0) :
    ∃ u : ℕ → ℝ → ℝ, (∀ n, IsTest (u n)) ∧ Approximates u f := by
  let h (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hp (n) : 0 < h n := by unfold h; positivity
  have hle (n) : h n ≤ 1 := div_le_self (by norm_num) (by simp)
  obtain ⟨R, hr⟩ := hc.isCompact.bddAbove
  have hl (x) (hx : x ≤ 0) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx' ↦ (hs hx' : 0 < x).not_ge hx
  have hz (x) (hx : R + 1 < x) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx' ↦ by linarith [hr hx']
  have hu (n) := grid_isTest (hp n) f hl hz
  have ha := ae_all_iff.mpr fun n ↦ grid_chord (hp n) (hf.differentiable one_ne_zero)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨K, hK⟩ := hc.deriv.exists_bound_of_continuous (hf.continuous_deriv le_rfl)
  refine ⟨fun n ↦ grid (h n) f, fun n ↦ (hu n).1,
    approximates_of_bounds (R := R + 2) (C := C + K) (K := K)
      (fun n x hx ↦ (hu n).2 x (by linarith [hle n])) ?_ ?_⟩
  · filter_upwards [ha] with x hx n
    obtain ⟨a, y, hl', hr', _, _, hv, hd⟩ := hx n
    rw [hv, hd]
    refine ⟨(norm_add_le _ _).trans (add_le_add (hC a) ?_), hK y⟩
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr')]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hle n])).trans (hK y)
  · filter_upwards [ha] with x hx
    choose a y hal har hyl hyr hv hd using hx
    have ht : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hm : Tendsto (fun n ↦ x - h n) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).sub ht
    have hp' : Tendsto (fun n ↦ x + h n) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add ht
    have ta := tendsto_of_tendsto_of_tendsto_of_le_of_le hm tendsto_const_nhds hal har
    have ty := tendsto_of_tendsto_of_tendsto_of_le_of_le hm hp' hyl hyr
    have td := ((hf.continuous_deriv le_rfl).tendsto x).comp ty
    simp only [hv, hd]
    refine ⟨?_, td⟩
    simpa [Function.comp_def] using ((hf.continuous.tendsto x).comp ta).add
      (((tendsto_const_nhds (x := x)).sub ta).mul td)

end Airy

end

end

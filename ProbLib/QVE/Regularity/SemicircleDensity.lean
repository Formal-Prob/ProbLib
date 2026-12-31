/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Semicircle
public import ProbLib.QVE.BulkPoint
public import ProbLib.QVE.Regularity.Extension

import Architect
import Mathlib.MeasureTheory.Measure.Haar.Unique
import ProbLib.Analysis.Stieltjes.Boundary
import ProbLib.Probability.Kernel.MatrixReversible
import ProbLib.QVE.Regularity.BulkDensity
import ProbLib.QVE.Semicircle

/-!
# The bulk of variance matrices with row sums one

If the rows of the variance matrix have sum one, the density of states is the semicircle distribution.
We show that all points of `(-2, 2)` are in the bulk, in the sense of `QVE.IsBulkPoint`, and that the
density `QVE.densityAt` is the density of the semicircle distribution there. The main example is the
matrix with all entries `1 / N`, which is the variance matrix of the Gaussian unitary ensemble. The
variance matrix of the Gaussian orthogonal ensemble is a perturbation of it of size `1 / N`, in the
sense of `QVE.IsBulkPerturbation`.

## Main statements

* `QVE.isBulkPoint_of_sum_eq_one`: the points of the bulk.
* `QVE.densityAt_of_sum_eq_one`: the density.
* `ProbabilityTheory.measureReal_semicircle_Iic_zero`: half of the mass is below `0`.

## Tags

semicircle distribution, density of states, bulk, quadratic vector equation
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-- The semicircle distribution is symmetric, so half of the mass is below `0`. -/
@[blueprint "lem:semicircle-half-mass"
  (title := /-- Half of the mass of the semicircle distribution -/)
  (statement := /-- The semicircle distribution, \cref{def:semicircle}, gives $(-\infty,0]$ the mass $\frac12$. -/)
  (proof := /-- The density of \cref{lem:semicircle-standard-density} is even and $0$ has mass $0$. -/)
  (latexEnv := "lemma")]
theorem ProbabilityTheory.measureReal_semicircle_Iic_zero :
    (semicircle 0 1).real (Set.Iic 0) = 1 / 2 := by
  have h : semicircle 0 1 (Set.Iio 0) = semicircle 0 1 (Set.Ioi 0) := by
    rw [semicircle_zero_one, withDensity_apply _ measurableSet_Iio,
      withDensity_apply _ measurableSet_Ioi,
      ← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
        measurableSet_Ioi (by fun_prop)]
    simp
  have h0 : semicircle 0 1 {(0 : ℝ)} = 0 := by
    rw [semicircle_zero_one]
    exact withDensity_absolutelyContinuous _ _ Real.volume_singleton
  have hr : (semicircle 0 1).real (Set.Iic 0) = (semicircle 0 1).real (Set.Ioi 0) := by
    have : semicircle 0 1 (Set.Iic 0) = semicircle 0 1 (Set.Iio 0) :=
      measure_congr (Iio_ae_eq_Iic' h0).symm
    rw [measureReal_def, measureReal_def, this, h]
  have hs := probReal_add_probReal_compl (μ := semicircle 0 1) (measurableSet_Iic (a := (0 : ℝ)))
  rw [Set.compl_Iic, ← hr] at hs
  linarith

namespace QVE

variable {n : Type*} [Fintype n] [Nonempty n] [MeasurableSpace n]
  [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {C p r δ τ : ℝ} {L : ℕ}

/-- The transform of the density of states tends to `π` times the semicircle density. -/
@[blueprint "lem:semicircle-boundary-value"
  (title := /-- Boundary values of the transform for row sums one -/)
  (statement := /-- Let $s$ be an $N\times N$ matrix with $s_{ij}\ge0$ and $\sum_js_{ij}=1$ for all $i$, and let $m$ be the transform of its density of states, \cref{def:density-of-states}. Then $\operatorname{Im}m(\tau+i\eta)\to\frac12\sqrt{(4-\tau^2)_+}$ as $\eta\to0^+$ for all real $\tau$. -/)
  (proof := /-- The density of states is the semicircle distribution, \cref{cor:qve-semicircle-averaged}, which has a continuous density, \cref{lem:semicircle-standard-density}. Use \cref{thm:stieltjes-boundary-of-density}. -/)
  (latexEnv := "lemma")]
private theorem tendsto_im_resolventTransform_of_sum_eq_one (h0 : ∀ i j, 0 ≤ s i j)
    (h1 : ∀ i, ∑ j, s i j = 1) (τ : ℝ) :
    Tendsto (fun η : ℝ ↦ (resolventTransform (densityOfStates s.toKernel 0 (uniformOn univ))
      (τ + η * Complex.I)).im) (𝓝[>] 0) (𝓝 (Real.pi * (√(4 - τ ^ 2) / (2 * Real.pi)))) := by
  have := Matrix.isMarkovKernel_toKernel h0 h1
  rw [densityOfStates_eq_semicircle]
  refine tendsto_im_resolventTransform_of_restrict_eq_withDensity isOpen_univ
    (g := fun x ↦ √(4 - x ^ 2) / (2 * Real.pi)) (Continuous.continuousOn (by fun_prop)) ?_
    (mem_univ τ) (by positivity)
  simp [semicircle_zero_one]

/-- **The bulk for row sums one.** All points of `(-2, 2)` are in the bulk, with constants that depend only
on the distance to the edges. If `L ≠ 1` the point must be away from `0`. -/
@[blueprint "prop:bulk-point-semicircle"
  (title := /-- The bulk for row sums one -/)
  (statement := /-- Let $s$ be an $N\times N$ matrix with $N\ge1$, $s_{ij}\ge0$ and $\sum_js_{ij}=1$ for all $i$. If $|\tau|<2$, $r\le\frac14\sqrt{4-\tau^2}$, and $L=1$ or $|\tau|\ge\delta$, then $\tau$ is in the bulk with constants $r,\delta,L$ for $s$, \cref{def:qve-bulk-point}. -/)
  (proof := /-- The average of $\operatorname{Im}m(\tau+i\eta)$ for the solution $m$ of \cref{def:qve-the-solution} is the imaginary part of the transform of the density of states, \cref{def:density-of-states,thm:density-of-states-transform}, and tends to $\frac12\sqrt{4-\tau^2}$ by \cref{lem:semicircle-boundary-value}. -/)
  (latexEnv := "proposition")]
theorem isBulkPoint_of_sum_eq_one (h0 : ∀ i j, 0 ≤ s i j) (h1 : ∀ i, ∑ j, s i j = 1)
    (hτ : |τ| < 2) (hr : r ≤ √(4 - τ ^ 2) / 4) (hL : L = 1 ∨ δ ≤ |τ|) :
    IsBulkPoint s r δ L τ := by
  refine ⟨Eventually.frequently ?_, hL⟩
  have h2 : 0 < √(4 - τ ^ 2) := Real.sqrt_pos.2 (by nlinarith [sq_abs τ, abs_nonneg τ])
  have h3 : √(4 - τ ^ 2) / 4 < Real.pi * (√(4 - τ ^ 2) / (2 * Real.pi)) := by
    have := Real.pi_pos
    have e : Real.pi * (√(4 - τ ^ 2) / (2 * Real.pi)) = √(4 - τ ^ 2) / 2 := by field_simp
    rw [e]
    linarith
  filter_upwards [(tendsto_im_resolventTransform_of_sum_eq_one h0 h1 τ).eventually_const_le h3,
    self_mem_nhdsWithin] with η h4 hη
  rw [resolventTransform_densityOfStates measurable_zero _ (by simpa using hη),
    ← RCLike.im_eq_complex_im, ← integral_im .of_finite, integral_uniformOn_univ, smul_eq_mul] at h4
  exact hr.trans h4

/-- **The density for row sums one** is the density of the semicircle distribution. -/
@[blueprint "prop:density-at-semicircle"
  (title := /-- The density for row sums one -/)
  (statement := /-- Let $s$ be a symmetric $N\times N$ matrix with $N\ge1$, $0\le s_{ij}\le C/N$ and $\sum_js_{ij}=1$ for all $i$ that is uniformly primitive with constants $p,L$, \cref{def:matrix-uniformly-primitive}. If $|\tau|<2$, and $L=1$ or $\tau\ne0$, then the density of \cref{def:qve-density-at} is $\rho(\tau)=\frac1{2\pi}\sqrt{4-\tau^2}$. -/)
  (proof := /-- The point $\tau$ is in the bulk by \cref{prop:bulk-point-semicircle}. Compare the limits in \cref{cor:qve-density-at-limit,lem:semicircle-boundary-value}. -/)
  (latexEnv := "proposition")]
theorem densityAt_of_sum_eq_one (h0 : ∀ i j, 0 ≤ s i j) (h1 : ∀ i, ∑ j, s i j = 1)
    [DecidableEq n] (hp : s.IsUniformlyPrimitive p L) (hC : ∀ i j, s i j ≤ C / Fintype.card n)
    (hs : ∀ i j, s i j = s j i) (hτ : |τ| < 2) (hL : L = 1 ∨ τ ≠ 0) :
    densityAt s.toKernel 0 (uniformOn univ) τ = √(4 - τ ^ 2) / (2 * Real.pi) := by
  have h2 : 0 < √(4 - τ ^ 2) := Real.sqrt_pos.2 (by nlinarith [sq_abs τ, abs_nonneg τ])
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ (L = 1 ∨ δ ≤ |τ|) := by
    rcases hL with hL | hL
    exacts [⟨1, one_pos, .inl hL⟩, ⟨|τ|, abs_pos.2 hL, .inr le_rfl⟩]
  have h3 := (isBulkPoint_of_sum_eq_one h0 h1 hτ le_rfl hδ').tendsto_im_resolventTransform
    (by positivity) hδ h0 hp hC hs
  exact mul_left_cancel₀ Real.pi_pos.ne'
    (tendsto_nhds_unique h3 (tendsto_im_resolventTransform_of_sum_eq_one h0 h1 τ))

end QVE

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Topology.ContinuousMap.Basic
public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.QVE.Measure
public import ProbLib.QVE.Profile

import Architect
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import ProbLib.Analysis.GridAverage
import ProbLib.Analysis.Stieltjes.Convergence
import ProbLib.Probability.Kernel.MatrixReversible
import ProbLib.QVE.Comparison

/-!
# Variance matrices that approximate a profile

Let `S` be a profile on a space `X` with a probability measure `π`. If the matrices `s k`, multiplied
by their dimension `N`, are close to `S`, then the densities of states of the quadratic vector
equation for `s k` converge weakly to the density of states for `S`. We prove this in two settings.

* The indices are identified with parts of `X` of equal measure, by measure-preserving maps from `X`
  to the indices, and the step functions given by `N * s k` converge to `S` in `L¹(π × π)`. No
  regularity of `S` is needed. If `X` is the unit interval, the parts are the cells
  `[i / N, (i + 1) / N]`, and it suffices that `s i j` is close to `S (i / N) (j / N) / N` for a
  bounded function `S` that is continuous almost everywhere. An example are band matrices, whose
  profile is the indicator function of `|x - y| < w`.
* `X` is compact, `S` is continuous, and the indices are mapped to points of `X` that are
  asymptotically distributed according to `π`. If `X` is a finite set, then the matrices consist of
  finitely many blocks, and `S` contains the variances in the blocks.

## Main statements

* `QVE.tendsto_integral_densityOfStates_of_measurePreserving`: convergence of the step functions.
* `QVE.tendsto_integral_densityOfStates_grid`: a profile on the unit interval.
* `QVE.tendsto_integral_densityOfStates_band`: band matrices.
* `QVE.tendsto_integral_densityOfStates_profile`: continuous profiles on compact spaces.
* `QVE.tendsto_integral_densityOfStates_types`: finitely many types.

## Tags

quadratic vector equation, variance profile, band matrix, block matrix
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction Finset NNReal Topology

namespace QVE

universe u v

/-- A bounded, measurable, symmetric, non-negative function is a profile. -/
@[blueprint "lem:bounded-profile"
  (title := /-- Bounded profiles -/)
  (statement := /-- Let $\pi$ be a probability measure on $X$. A measurable symmetric function $S\colon X\times X\to[0,B]$ is a profile with bound $B$ in the sense of \cref{def:qve-profile}. -/)
  (proof := /-- The $L^2$ norm of a row is at most its supremum. -/)
  (latexEnv := "lemma")]
theorem isProfile_of_le {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]
    {S : X → X → ℝ} (hS : Measurable (Function.uncurry S)) (hS0 : ∀ x y, 0 ≤ S x y)
    (hsymm : ∀ x y, S x y = S y x) {B : ℝ} (hB : ∀ x y, S x y ≤ B) :
    IsProfile π S B.toNNReal := by
  refine ⟨⟨hS, fun x ↦ ?_⟩, hS0, hsymm⟩
  refine (eLpNorm_le_of_ae_bound hS.of_uncurry_left.aestronglyMeasurable
    (.of_forall fun y ↦ (Real.norm_of_nonneg (hS0 x y)).trans_le (hB x y))).trans_eq ?_
  rw [measure_univ, ENNReal.one_rpow, one_mul]
  rfl

section StepFunctions

variable {X : Type v} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
  {S : X → X → ℝ} {M : ℝ≥0}

omit [IsProbabilityMeasure π] in
/-- Averages over the indices as integrals over `X`. -/
private theorem integral_comp_eq_average {N : Type u} [Fintype N] [MeasurableSpace N]
    [DiscreteMeasurableSpace N] {φ : X → N} (hφ : MeasurePreserving φ π (uniformOn univ))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (g : N → E) :
    ∫ x, g (φ x) ∂π = (Fintype.card N : ℝ)⁻¹ • ∑ i, g i := by
  rw [← integral_uniformOn_univ, ← hφ.map_eq,
    integral_map hφ.measurable.aemeasurable .of_discrete]

/-- A function of two indices, as a function on `X × X`, is integrable. -/
private theorem integrable_comp_prod {N : Type u} [Finite N] [MeasurableSpace N]
    [DiscreteMeasurableSpace N] {φ : X → N} (hφ : Measurable φ) (g : N → N → ℝ) :
    Integrable (fun p : X × X ↦ g (φ p.1) (φ p.2)) (π.prod π) := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun q : N × N ↦ ‖g q.1 q.2‖).bddAbove
  exact .of_bound ((Measurable.of_discrete (f := fun q : N × N ↦ g q.1 q.2)).comp
    ((hφ.comp measurable_fst).prodMk (hφ.comp measurable_snd))).aestronglyMeasurable B
    (.of_forall fun p ↦ hB ⟨(φ p.1, φ p.2), rfl⟩)

/-- Averages over pairs of indices as integrals over `X × X`. -/
private theorem integral_prod_comp_eq_average {N : Type u} [Fintype N] [MeasurableSpace N]
    [DiscreteMeasurableSpace N] {φ : X → N} (hφ : MeasurePreserving φ π (uniformOn univ))
    (g : N → N → ℝ) : ∫ p : X × X, g (φ p.1) (φ p.2) ∂π.prod π =
      (Fintype.card N : ℝ)⁻¹ * ∑ i, (Fintype.card N : ℝ)⁻¹ * ∑ j, g i j := by
  rw [integral_prod _ (integrable_comp_prod hφ.measurable g)]
  exact (integral_congr_ae (.of_forall fun x ↦ integral_comp_eq_average hφ (g (φ x)))).trans
    (integral_comp_eq_average hφ fun i ↦ (Fintype.card N : ℝ)⁻¹ • ∑ j, g i j)

/-- One row of the error: the integral of `m` against the row of the matrix, compared with the
integral of the pullback of `m` against the profile. -/
private theorem norm_integral_toKernel_sub_le (hS : IsProfile π S M) {N : Type u} [Fintype N]
    [MeasurableSpace N] [DiscreteMeasurableSpace N] {r : Matrix N N ℝ}
    (hr : ∀ i j, 0 ≤ r i j) {φ : X → N} (hφ : MeasurePreserving φ π (uniformOn univ)) {m : N → ℂ}
    {b : ℝ} (hm : ∀ i, ‖m i‖ ≤ b) (x : X) :
    ‖∫ i, m i ∂r.toKernel (φ x) - ∫ y, m (φ y) ∂profileKernel π S x‖ ≤
      b * ∫ y, |Fintype.card N * r (φ x) (φ y) - S x y| ∂π := by
  have : Nonempty N := ⟨φ x⟩
  have hSx : Integrable (S x) π := (hS.toHasL2Rows.memLp x).integrable one_le_two
  have hrx : Integrable (fun y ↦ (Fintype.card N : ℝ) * r (φ x) (φ y)) π :=
    hφ.integrable_comp_of_integrable (g := fun i ↦ (Fintype.card N : ℝ) * r (φ x) i) .of_finite
  have hmm : AEStronglyMeasurable (fun y ↦ m (φ y)) π :=
    ((Measurable.of_discrete (f := m)).comp hφ.measurable).aestronglyMeasurable
  have h1 : ∫ i, m i ∂r.toKernel (φ x) =
      ∫ y, (Fintype.card N * r (φ x) (φ y) : ℝ) • m (φ y) ∂π := by
    rw [integral_comp_eq_average hφ fun i ↦ (Fintype.card N * r (φ x) i : ℝ) • m i,
      Matrix.integral_toKernel hr, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, inv_mul_cancel_left₀ (by simp)]
  have i1 : Integrable (fun y ↦ (Fintype.card N * r (φ x) (φ y) : ℝ) • m (φ y)) π :=
    hrx.smul_bdd _ hmm (.of_forall fun _ ↦ hm _)
  have i2 : Integrable (fun y ↦ S x y • m (φ y)) π :=
    hSx.smul_bdd _ hmm (.of_forall fun _ ↦ hm _)
  rw [h1, hS.integral_profileKernel, ← integral_sub i1 i2, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hrx.sub hSx).abs.const_mul _) (.of_forall fun y ↦ ?_)
  rw [← sub_smul, norm_smul, mul_comm, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hm _) (abs_nonneg _)

variable {ι : Type*} {l : Filter ι} {n : ι → Type u} [∀ k, Fintype (n k)]
  [∀ k, MeasurableSpace (n k)] [∀ k, DiscreteMeasurableSpace (n k)]
  {s : ∀ k, Matrix (n k) (n k) ℝ}

/-- The solutions for the matrices, as functions on `X`, converge to the solution for the profile in
`L¹(π)`. -/
@[blueprint "lem:qve-profile-solutions"
  (title := /-- Convergence of the solutions -/)
  (statement := /-- Let $\pi$ be a probability measure on $X$ and $S$ a profile, \cref{def:qve-profile}. Let $s_k$ be matrices with non-negative entries, of dimensions $N_k$, and let $\varphi_k$ be measurable maps from $X$ to the indices of $s_k$ that take $\pi$ to the uniform probability measure. Suppose that $\iint\bigl|N_k(s_k)_{\varphi_k(x)\varphi_k(y)}-S_{xy}\bigr|\,\pi(dx)\,\pi(dy)\to0$ along a filter. Let $m_k(z)$ and $m(z)$ be the solutions of \cref{def:qve-the-solution} for $s_k$ and for the kernel of \cref{def:qve-profile-kernel}, without shift. If $\operatorname{Im}z>0$ then $\int|m_k(z)\circ\varphi_k-m(z)|\,d\pi\to0$. -/)
  (proof := /-- The kernel of $S$ is reversible, \cref{lem:profile-kernel-reversible}, with masses at most $M$. Apply \cref{thm:qve-comparison} with the kernel of $s_k$ as the first and the kernel of $S$ as the second kernel. Since $|m_k|\le1/\operatorname{Im}z$, the error is at most the $L^1$ distance divided by $\operatorname{Im}z$. -/)
  (latexEnv := "lemma")]
private theorem tendsto_integral_norm_solution_comp_sub (hS : IsProfile π S M)
    (hs : ∀ k i j, 0 ≤ s k i j) {φ : ∀ k, X → n k}
    (hφ : ∀ k, MeasurePreserving (φ k) π (uniformOn univ))
    (h : Tendsto (fun k ↦ ∫ p : X × X,
      |Fintype.card (n k) * s k (φ k p.1) (φ k p.2) - S p.1 p.2| ∂π.prod π) l (𝓝 0))
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun k ↦ ∫ x, ‖solution (s k).toKernel 0 z (φ k x) -
      solution (profileKernel π S) 0 z x‖ ∂π) l (𝓝 0) := by
  have := hS.isFiniteKernel
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK0, hK⟩ := exists_forall_integral_norm_solution_comp_sub_le.{v, u} M hz
    (half_pos hε)
  filter_upwards [h.eventually_lt_const (show 0 < ε / (2 * (K * z.im⁻¹)) by positivity)] with k hk
  have hi : Integrable (fun p : X × X ↦
      |Fintype.card (n k) * s k (φ k p.1) (φ k p.2) - S p.1 p.2|) (π.prod π) :=
    ((integrable_comp_prod (hφ k).measurable fun i j ↦ Fintype.card (n k) * s k i j).sub
      (hS.toHasL2Rows.memLp_uncurry.integrable one_le_two)).abs
  have h1 := hK (s k).toKernel (profileKernel π S) π 0 (φ k) z hS.isReversible measurable_zero
    (hφ k).measurable (fun y ↦ ENNReal.toReal_le_coe_of_le_coe (hS.profileKernel_univ_le y)) le_rfl
  have hrow (x : X) := norm_integral_toKernel_sub_le hS (hs k) (hφ k)
    (m := solution (s k).toKernel 0 z) (norm_solution_le hz) x
  have h2 := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    (hi.integral_prod_left.const_mul z.im⁻¹) (.of_forall hrow)
  rw [integral_const_mul, ← integral_prod _ hi] at h2
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  refine h1.trans_lt ?_
  have h3 := mul_lt_mul_of_pos_left hk (show 0 < K * z.im⁻¹ by positivity)
  have h4 : K * z.im⁻¹ * (ε / (2 * (K * z.im⁻¹))) = ε / 2 := by field_simp
  have h5 := mul_le_mul_of_nonneg_left h2 hK0.le
  rw [← mul_assoc] at h5
  linarith

/-- **Limit of the densities of states for step functions that converge in `L¹`.** The map `φ k`
identifies the indices of `s k` with parts of `X` of equal measure. The matrices need not be
symmetric, and no bound for their row sums is needed. -/
@[blueprint "thm:qve-profile-l1"
  (title := /-- Matrices close to a profile in $L^1$ -/)
  (statement := /-- Let $\pi$ be a probability measure on $X$ and $S$ a profile, \cref{def:qve-profile}. Let $s_k$ be matrices with non-negative entries, of dimensions $N_k$, and let $\varphi_k$ be measurable maps from $X$ to the indices of $s_k$ that take $\pi$ to the uniform probability measure. If $\iint\bigl|N_k(s_k)_{\varphi_k(x)\varphi_k(y)}-S_{xy}\bigr|\,\pi(dx)\,\pi(dy)\to0$ along a filter, then the densities of states of \cref{def:density-of-states} for $s_k$ and the uniform probability measures, without shift, converge weakly to the density of states for $\pi$ and the kernel $S_{xy}\,\pi(dy)$ of \cref{def:qve-profile-kernel}. -/)
  (proof := /-- The maps $\varphi_k$ witness that the index sets are nonempty. By \cref{thm:density-of-states-transform} the Stieltjes transforms are averages of the solutions. The average over the indices is the integral of the pullback with respect to $\pi$, and it converges by \cref{lem:qve-profile-solutions}. Apply \cref{thm:stieltjes-convergence}. -/)
  (latexEnv := "theorem")]
theorem tendsto_integral_densityOfStates_of_measurePreserving (hS : IsProfile π S M)
    (hs : ∀ k i j, 0 ≤ s k i j) {φ : ∀ k, X → n k}
    (hφ : ∀ k, MeasurePreserving (φ k) π (uniformOn univ))
    (h : Tendsto (fun k ↦ ∫ p : X × X,
      |Fintype.card (n k) * s k (φ k p.1) (φ k p.2) - S p.1 p.2| ∂π.prod π) l (𝓝 0))
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun k ↦ ∫ t, f t ∂densityOfStates (s k).toKernel 0 (uniformOn univ)) l
      (𝓝 (∫ t, f t ∂densityOfStates (profileKernel π S) 0 π)) := by
  have := hS.isFiniteKernel
  have (k : ι) : Nonempty (n k) := (nonempty_of_isProbabilityMeasure π).map (φ k)
  let ν : ι → ProbabilityMeasure ℝ :=
    fun k ↦ ⟨densityOfStates (s k).toKernel 0 (uniformOn univ), inferInstance⟩
  let ν₀ : ProbabilityMeasure ℝ := ⟨densityOfStates (profileKernel π S) 0 π, inferInstance⟩
  suffices h : Tendsto ν l (𝓝 ν₀) from
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h f
  rw [ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform]
  intro z hz
  simp only [ν, ν₀, ProbabilityMeasure.coe_mk,
    resolventTransform_densityOfStates measurable_zero _ hz]
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun k ↦ ?_)
    (tendsto_integral_norm_solution_comp_sub hS hs hφ h hz))
  rw [integral_uniformOn_univ, ← integral_comp_eq_average (hφ k), ← integral_sub]
  · exact norm_integral_le_integral_norm _
  · exact .of_bound ((measurable_solution _ _ _).comp (hφ k).measurable).aestronglyMeasurable _
      (.of_forall fun _ ↦ norm_solution_le hz _)
  · exact .of_bound (measurable_solution _ _ _).aestronglyMeasurable _
      (.of_forall fun _ ↦ norm_solution_le hz _)

end StepFunctions

section UnitInterval

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ}

/-- **A profile on the unit interval.** The function `S` is bounded and continuous at almost every
point of the unit square. The point `x k i` is any point of the `i`-th of `N k` cells, for example
`i / N k`. -/
@[blueprint "cor:qve-grid-limit"
  (title := /-- A profile on the unit interval -/)
  (statement := /-- Let $S\colon[0,1]^2\to[0,B]$ be measurable, symmetric and continuous at almost every point, and let $N_k\to\infty$ along a filter. Let $s_k$ be $N_k\times N_k$ matrices with non-negative entries, and let $x_{k,i}\in\bigl[\frac i{N_k},\frac{i+1}{N_k}\bigr]$ for $0\le i<N_k$. If $\frac1{N_k}\sum_{i,j}\bigl|(s_k)_{ij}-\frac1{N_k}S(x_{k,i},x_{k,j})\bigr|\to0$, then the densities of states of \cref{def:density-of-states} for $s_k$ and the uniform probability measures, without shift, converge weakly to the density of states for the kernel $S_{xy}\,dy$ of \cref{def:qve-profile-kernel} and Lebesgue measure on $[0,1]$. -/)
  (proof := /-- $S$ is a profile by \cref{lem:bounded-profile}. Restrict to $N_k>0$, which holds eventually. Take for $\varphi_k$ the index of the cell, \cref{lem:grid-cell}. The $L^1$ distance between $N_ks_k$ and $S$ is at most the sum in the hypothesis plus the distance in \cref{lem:grid-step-functions}. Apply \cref{thm:qve-profile-l1}. -/)
  (latexEnv := "corollary")]
theorem tendsto_integral_densityOfStates_grid {S : unitInterval → unitInterval → ℝ}
    (hS : Measurable (Function.uncurry S)) (hc : ∀ᵐ p, ContinuousAt (Function.uncurry S) p)
    (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x y, S x y = S y x) {B : ℝ} (hB : ∀ x y, S x y ≤ B)
    (hN : Tendsto N l atTop) {s : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℝ}
    (hs : ∀ k i j, 0 ≤ s k i j) {x : ∀ k, Fin (N k) → unitInterval}
    (hx : ∀ k (i : Fin (N k)), (x k i : ℝ) ∈ Icc ((i : ℕ) / N k : ℝ) (((i : ℕ) + 1) / N k))
    (h : Tendsto (fun k ↦ (N k : ℝ)⁻¹ * ∑ i, ∑ j, |s k i j - S (x k i) (x k j) / N k|) l (𝓝 0))
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun k ↦ ∫ t, f t ∂densityOfStates (s k).toKernel 0 (uniformOn univ)) l
      (𝓝 (∫ t, f t ∂densityOfStates (profileKernel volume S) 0 volume)) := by
  let J := {k // 0 < N k}
  have hJ : Set.range (Subtype.val : J → ι) ∈ l := by
    filter_upwards [hN.eventually_gt_atTop 0] with k hk using ⟨⟨k, hk⟩, rfl⟩
  have (k : J) : NeZero (N k) := ⟨k.property.ne'⟩
  apply (tendsto_comap'_iff hJ).mp
  choose φ hφ hφ' using fun k : J ↦ unitInterval.exists_measurePreserving_cell (N k)
  have hprof := isProfile_of_le volume hS hS0 hS1 hB
  refine tendsto_integral_densityOfStates_of_measurePreserving (s := fun k : J ↦ s k)
    hprof (fun k ↦ hs k) hφ ?_ f
  have h1 := unitInterval.tendsto_integral_abs_grid_sub (x := fun k : J ↦ x k) hS
    (fun s t ↦ (abs_of_nonneg (hS0 s t)).trans_le (hB s t)) hc
    ((tendsto_comap'_iff hJ).mpr hN) (fun k ↦ hx k) (fun k ↦ (hφ k).measurable) hφ'
  rw [Measure.volume_eq_prod] at h1
  refine squeeze_zero (fun k ↦ integral_nonneg fun p ↦ abs_nonneg _) (fun k ↦ ?_)
    (by simpa using ((tendsto_comap'_iff hJ).mpr h).add h1)
  have hNk : (N k : ℝ) ≠ 0 := NeZero.ne _
  have i1 := integrable_comp_prod (π := volume) (hφ k).measurable
    fun i j ↦ |N k * s k i j - S (x k i) (x k j)|
  have i2 : Integrable (fun p : unitInterval × unitInterval ↦
      |S (x k (φ k p.1)) (x k (φ k p.2)) - S p.1 p.2|) (volume.prod volume) :=
    ((integrable_comp_prod (π := volume) (hφ k).measurable fun i j ↦ S (x k i) (x k j)).sub
      (hprof.toHasL2Rows.memLp_uncurry.integrable one_le_two)).abs
  have h2 : (N k : ℝ)⁻¹ * ∑ i, ∑ j, |s k i j - S (x k i) (x k j) / N k| =
      ∫ p, |N k * s k (φ k p.1) (φ k p.2) - S (x k (φ k p.1)) (x k (φ k p.2))|
        ∂(volume : Measure unitInterval).prod volume := by
    rw [integral_prod_comp_eq_average (hφ k) fun i j ↦ |N k * s k i j - S (x k i) (x k j)|,
      Fintype.card_fin]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h3 : s k i j - S (x k i) (x k j) / N k =
        (N k : ℝ)⁻¹ * (N k * s k i j - S (x k i) (x k j)) := by field_simp
    rw [h3, abs_mul, abs_of_nonneg (by positivity)]
  rw [h2]
  refine (integral_mono_of_nonneg (.of_forall fun p ↦ abs_nonneg _) (i1.add i2)
    (.of_forall fun p ↦ ?_)).trans_eq (integral_add i1 i2)
  simp only [Fintype.card_fin, Pi.add_apply]
  exact abs_sub_le _ _ _

/-- The band profile is continuous at almost every point. -/
private theorem ae_continuousAt_band (w : ℝ) : ∀ᵐ p : unitInterval × unitInterval,
    ContinuousAt (Function.uncurry fun x y : unitInterval ↦
      if |(x : ℝ) - y| < w then (1 : ℝ) else 0) p := by
  have hd : Continuous fun p : unitInterval × unitInterval ↦ |(p.1 : ℝ) - p.2| := by fun_prop
  have h0 : ∀ᵐ p : unitInterval × unitInterval, |(p.1 : ℝ) - p.2| ≠ w := by
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun hd.measurable measurable_const).compl).2 (.of_forall fun x ↦ ?_)
    have hf : {y : unitInterval | |(x : ℝ) - y| = w}.Finite := by
      refine Finite.of_finite_image (f := Subtype.val) (Set.Finite.subset
        (Set.toFinite {(x : ℝ) - w, (x : ℝ) + w}) ?_) Subtype.val_injective.injOn
      rintro _ ⟨y, rfl, rfl⟩
      rcases abs_choice ((x : ℝ) - y) with h | h <;> simp [h]
    exact measure_eq_zero_iff_ae_notMem.1 (hf.measure_zero volume)
  filter_upwards [h0] with p hp
  rcases lt_or_gt_of_ne hp with h | h
  · refine continuousAt_const.congr (f := fun _ ↦ (1 : ℝ)) ?_
    filter_upwards [hd.continuousAt.eventually_lt_const h] with q hq
    simp [Function.uncurry_def, hq]
  · refine continuousAt_const.congr (f := fun _ ↦ (0 : ℝ)) ?_
    filter_upwards [hd.continuousAt.eventually_const_lt h] with q hq
    simp [Function.uncurry_def, hq.not_gt]

/-- **Band matrices.** The entry `(i, j)` is `1 / N` if `|i - j| < w N` and `0` otherwise, so that the
width of the band is proportional to the dimension. The limit is given by the indicator function of
`|x - y| < w` on the unit square. Near the corners of the matrix the row sums are smaller than in the
middle, and the limit is not a semicircle distribution in general. -/
@[blueprint "cor:qve-band-limit"
  (title := /-- Band matrices -/)
  (statement := /-- Let $w\in\mathbb R$ and $N_k\to\infty$ along a filter, and let $s_k$ be the $N_k\times N_k$ matrix with entries $\frac1{N_k}\mathbf 1(|i-j|<wN_k)$. Then the densities of states of \cref{def:density-of-states} for $s_k$ and the uniform probability measures, without shift, converge weakly to the density of states for the kernel $\mathbf 1(|x-y|<w)\,dy$ of \cref{def:qve-profile-kernel} and Lebesgue measure on $[0,1]$. -/)
  (proof := /-- The indicator function is continuous outside the set $|x-y|=w$, which has measure zero. Apply \cref{cor:qve-grid-limit} with $x_{k,i}=i/N_k$, for which the sum in the hypothesis vanishes. -/)
  (latexEnv := "corollary")]
theorem tendsto_integral_densityOfStates_band (w : ℝ) (hN : Tendsto N l atTop)
    {s : ∀ k, Matrix (Fin (N k)) (Fin (N k)) ℝ}
    (hs : ∀ k (i j : Fin (N k)),
      s k i j = if |((i : ℕ) : ℝ) - (j : ℕ)| < w * N k then (N k : ℝ)⁻¹ else 0) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun k ↦ ∫ t, f t ∂densityOfStates (s k).toKernel 0 (uniformOn univ)) l
      (𝓝 (∫ t, f t ∂densityOfStates (profileKernel volume fun x y : unitInterval ↦
        if |(x : ℝ) - y| < w then 1 else 0) 0 volume)) := by
  have hNk {k : ι} (i : Fin (N k)) : (0 : ℝ) < N k :=
    Nat.cast_pos.2 ((Nat.zero_le _).trans_lt i.isLt)
  have hi (k : ι) (i : Fin (N k)) : ((i : ℕ) : ℝ) / N k ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (hNk i)).2 (by exact_mod_cast i.isLt.le)⟩
  refine tendsto_integral_densityOfStates_grid (B := 1) ?_ (ae_continuousAt_band w)
    (fun x y ↦ by split_ifs <;> simp) (fun x y ↦ by rw [abs_sub_comm])
    (fun x y ↦ by split_ifs <;> simp) hN (fun k i j ↦ by rw [hs]; split_ifs <;> simp)
    (x := fun k i ↦ ⟨(i : ℕ) / N k, hi k i⟩) (fun k i ↦ ⟨le_rfl, by simp only; gcongr; simp⟩) ?_ f
  · exact .ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const
  · refine tendsto_const_nhds.congr fun k ↦ ?_
    have h1 (i j : Fin (N k)) : |((i : ℕ) : ℝ) / N k - (j : ℕ) / N k| < w ↔
        |((i : ℕ) : ℝ) - (j : ℕ)| < w * N k := by
      rw [← sub_div, abs_div, abs_of_pos (hNk i), div_lt_iff₀ (hNk i)]
    symm
    simp only [hs, h1, ite_div, one_div, zero_div, sub_self, abs_zero, Finset.sum_const_zero,
      mul_zero]

end UnitInterval

section Continuous

variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ}

/-- A continuous, symmetric, non-negative function on a compact space is a profile. -/
@[blueprint "lem:continuous-profile"
  (title := /-- Continuous profiles -/)
  (statement := /-- Let $X$ be a compact space with a countable base and $\pi$ a Borel probability measure on $X$. A continuous symmetric function $S\colon X\times X\to[0,\infty)$ is a profile in the sense of \cref{def:qve-profile} for some bound $M$. -/)
  (proof := /-- $S$ is bounded and Borel measurable. Use \cref{lem:bounded-profile}. -/)
  (latexEnv := "lemma")]
theorem exists_isProfile_of_continuous (π : Measure X) [IsProbabilityMeasure π]
    (hS : Continuous (Function.uncurry S)) (hS0 : ∀ x y, 0 ≤ S x y)
    (hsymm : ∀ x y, S x y = S y x) : ∃ M : ℝ≥0, IsProfile π S M := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hS.continuousOn
  exact ⟨B.toNNReal, isProfile_of_le π hS.measurable hS0 hsymm fun x y ↦
    (Real.le_norm_self _).trans (hB (x, y) (mem_univ _))⟩

omit [BorelSpace X] in
/-- The solution for a continuous profile is a continuous function. -/
@[blueprint "lem:continuous-solution"
  (title := /-- Continuity of the solution in the space variable -/)
  (statement := /-- For a continuous profile $S$ as in \cref{lem:continuous-profile} and $\operatorname{Im}z>0$ the solution $m(z)$ of \cref{def:qve-the-solution} for the kernel of \cref{def:qve-profile-kernel}, without shift, is a continuous function on $X$. -/)
  (proof := /-- $m_x=-\bigl(z+\int S_{xy}m_y\,\pi(dy)\bigr)^{-1}$, the denominator has imaginary part at least $\operatorname{Im}z$, and the integral is continuous in $x$ by dominated convergence. -/)
  (latexEnv := "lemma")]
private theorem continuous_solution_profileKernel {M : ℝ≥0} (h : IsProfile π S M)
    (hS : Continuous (Function.uncurry S)) {z : ℂ} (hz : 0 < z.im) :
    Continuous (solution (profileKernel π S) 0 z) := by
  have := h.isFiniteKernel
  have hsol := isSolution_solution (profileKernel π S) (a := 0) measurable_zero hz
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hS.continuousOn
  have hc : Continuous fun x ↦ ∫ y, S x y • solution (profileKernel π S) 0 z y ∂π := by
    refine continuous_of_dominated (bound := fun _ ↦ |B| * z.im⁻¹)
      (fun x ↦ ((h.measurable_row x).smul hsol.measurable).aestronglyMeasurable)
      (fun x ↦ .of_forall fun y ↦ ?_) (integrable_const _) (.of_forall fun y ↦ ?_)
    · rw [norm_smul]
      exact mul_le_mul ((hB (x, y) (mem_univ _)).trans (le_abs_self B)) (norm_solution_le hz y)
        (norm_nonneg _) (abs_nonneg B)
    · exact (hS.comp (by fun_prop : Continuous fun x ↦ (x, y))).smul continuous_const
  have he : solution (profileKernel π S) 0 z =
      fun x ↦ -(z + ∫ y, S x y • solution (profileKernel π S) 0 z y ∂π)⁻¹ := by
    ext x
    have h1 := hsol.neg_inv_eq x
    rw [h.integral_profileKernel, Pi.zero_apply, Complex.ofReal_zero, add_zero] at h1
    rw [← h1, inv_neg, inv_inv, neg_neg]
  rw [he]
  refine ((continuous_const.add hc).inv₀ fun x h0 ↦ ?_).neg
  have h1 := hsol.neg_inv_eq x
  replace h0 : z + ∫ y, S x y • solution (profileKernel π S) 0 z y ∂π = 0 := h0
  rw [h.integral_profileKernel, Pi.zero_apply, Complex.ofReal_zero, add_zero, h0, neg_eq_zero,
    inv_eq_zero] at h1
  simpa [h1] using hsol.im_pos x

end Continuous

section Uniform

variable {X : Type v} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A continuous function on a compact space, composed with a measurable map, is integrable. -/
private theorem integrable_comp {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    [IsProbabilityMeasure ρ] {ψ : Z → X} (hψ : Measurable ψ) (f : C(X, ℂ)) :
    Integrable (fun y ↦ f (ψ y)) ρ :=
  .of_bound (f.continuous.measurable.comp hψ).aestronglyMeasurable ‖f‖
    (.of_forall fun _ ↦ f.norm_coe_le_norm _)

/-- Integrals against probability measures are Lipschitz functions of the integrand. -/
private theorem norm_integral_comp_sub_le {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z}
    [IsProbabilityMeasure ρ] {ψ : Z → X} (hψ : Measurable ψ) (f g : C(X, ℂ)) :
    ‖∫ y, f (ψ y) ∂ρ - ∫ y, g (ψ y) ∂ρ‖ ≤ ‖f - g‖ := by
  rw [← integral_sub (integrable_comp hψ f) (integrable_comp hψ g)]
  exact (norm_integral_le_of_norm_le_const (C := ‖f - g‖)
    (.of_forall fun _ ↦ (f - g).norm_coe_le_norm _)).trans_eq (by simp)

variable {π : Measure X} [IsProbabilityMeasure π] {ι : Type*} {l : Filter ι}
  {Y : ι → Type u} [∀ i, MeasurableSpace (Y i)] {π' : ∀ i, Measure (Y i)}
  [∀ i, IsProbabilityMeasure (π' i)] {φ : ∀ i, Y i → X}

/-- Weak convergence tested with complex functions. -/
private theorem tendsto_integral_comp_complex (hφ : ∀ i, Measurable (φ i))
    (hπ : ∀ f : C(X, ℝ), Tendsto (fun i ↦ ∫ y, f (φ i y) ∂π' i) l (𝓝 (∫ x, f x ∂π)))
    (f : C(X, ℂ)) : Tendsto (fun i ↦ ∫ y, f (φ i y) ∂π' i) l (𝓝 (∫ x, f x ∂π)) := by
  have h1 := hπ ⟨fun x ↦ (f x).re, by fun_prop⟩
  have h2 := hπ ⟨fun x ↦ (f x).im, by fun_prop⟩
  have h3 := ((Complex.continuous_ofReal.tendsto _).comp h1).add
    (((Complex.continuous_ofReal.tendsto _).comp h2).mul_const Complex.I)
  have h4 (i : ι) := integral_re_add_im (𝕜 := ℂ) (integrable_comp (ρ := π' i) (hφ i) f)
  have h5 := integral_re_add_im (𝕜 := ℂ) (integrable_comp (ρ := π) measurable_id f)
  simp only [id_eq] at h5
  rw [← h5]
  exact h3.congr fun i ↦ h4 i

/-- **Weak convergence is uniform on compact sets of test functions.** -/
@[blueprint "lem:weak-convergence-compact"
  (title := /-- Uniformity over compact sets of test functions -/)
  (statement := /-- Let $X$ be a compact space with a Borel probability measure $\pi$, let $\pi'_i$ be probability measures on $Y_i$ and $\varphi_i\colon Y_i\to X$ measurable. Suppose that $\int f\circ\varphi_i\,d\pi'_i\to\int f\,d\pi$ along a filter for every continuous $f\colon X\to\mathbb R$. Then the convergence holds uniformly for $f$ in any compact set of continuous functions $X\to\mathbb C$ with the supremum norm. -/)
  (proof := /-- The integrals are Lipschitz functions of $f$ with constant $1$. Cover the compact set by finitely many small balls. -/)
  (latexEnv := "lemma")]
private theorem eventually_forall_norm_integral_comp_sub_lt (hφ : ∀ i, Measurable (φ i))
    (hπ : ∀ f : C(X, ℝ), Tendsto (fun i ↦ ∫ y, f (φ i y) ∂π' i) l (𝓝 (∫ x, f x ∂π)))
    {K : Set C(X, ℂ)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ f ∈ K, ‖∫ y, f (φ i y) ∂π' i - ∫ x, f x ∂π‖ < ε := by
  obtain ⟨t, -, ht, htK⟩ := hK.finite_cover_balls (show 0 < ε / 3 by positivity)
  have h1 : ∀ᶠ i in l, ∀ f ∈ t, ‖∫ y, f (φ i y) ∂π' i - ∫ x, f x ∂π‖ < ε / 3 :=
    (eventually_all_finite ht).2 fun f _ ↦ by
      simpa [dist_eq_norm] using
        Metric.tendsto_nhds.1 (tendsto_integral_comp_complex hφ hπ f) _ (by positivity)
  filter_upwards [h1] with i hi f hf
  obtain ⟨g, hg, hfg⟩ := mem_iUnion₂.1 (htK hf)
  rw [mem_ball_iff_norm] at hfg
  have h2 := norm_integral_comp_sub_le (hφ i) (ρ := π' i) f g
  have h3 := norm_integral_comp_sub_le measurable_id (ρ := π) g f
  rw [norm_sub_rev g f] at h3
  have h4 : ∫ y, f (φ i y) ∂π' i - ∫ x, f x ∂π =
      (∫ y, f (φ i y) ∂π' i - ∫ y, g (φ i y) ∂π' i) +
        (∫ y, g (φ i y) ∂π' i - ∫ x, g x ∂π) + (∫ x, g x ∂π - ∫ x, f x ∂π) := by ring
  rw [h4]
  refine (norm_add₃_le).trans_lt ?_
  have h5 := hi g hg
  simp only [id_eq] at h3
  linarith

end Uniform

section Matrices

variable {ι : Type*} {l : Filter ι} {n : ι → Type u} [∀ k, Fintype (n k)]
  [∀ k, MeasurableSpace (n k)] [∀ k, DiscreteMeasurableSpace (n k)]
  {s : ∀ k, Matrix (n k) (n k) ℝ} {M : ℝ}

/-- One row of the error: the integral of `m` against the profile, compared with the sum over the
row of the matrix. -/
private theorem norm_integral_smul_sub_sum_le {X : Type v} [MeasurableSpace X] {π : Measure X}
    {S : X → X → ℝ} {N : Type u} [Fintype N] (r : N → ℝ) (x : N → X) (t : X) {m : X → ℂ} {b : ℝ}
    (hb : ∀ y, ‖m y‖ ≤ b) :
    ‖∫ y, S t y • m y ∂π - ∑ j, r j • m (x j)‖ ≤
      ‖(Fintype.card N : ℝ)⁻¹ • ∑ j, S t (x j) • m (x j) - ∫ y, S t y • m y ∂π‖ +
        b * ∑ j, |r j - S t (x j) / Fintype.card N| := by
  have h1 : ∑ j, r j • m (x j) = (Fintype.card N : ℝ)⁻¹ • ∑ j, S t (x j) • m (x j) +
      ∑ j, (r j - S t (x j) / Fintype.card N) • m (x j) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  rw [h1, ← sub_sub]
  refine (norm_sub_le _ _).trans (add_le_add (norm_sub_rev _ _).le ?_)
  rw [Finset.mul_sum]
  refine norm_sum_le_of_le _ fun j _ ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)

/-- **Limit of the densities of states for a continuous profile.** The indices of the matrices are
mapped to a compact space `X` by `x k`. Their images are asymptotically distributed according to `π`,
hypothesis `hπ`, and the entries are close to those of the profile on average, hypothesis `h`. -/
@[blueprint "thm:qve-profile-limit"
  (title := /-- Matrices close to a continuous profile -/)
  (statement := /-- Let $X$ be a compact space with a countable base, $\pi$ a Borel probability measure on $X$ and $S\colon X\times X\to[0,\infty)$ continuous and symmetric. Let $s_k$ be symmetric matrices with non-negative entries, of dimensions $N_k$, with row sums at most a common constant $M$. Let $x_k$ map the indices of $s_k$ to $X$ such that along a filter $\frac1{N_k}\sum_if(x_k(i))\to\int f\,d\pi$ for all continuous $f\colon X\to\mathbb R$, and $\frac1{N_k}\sum_{i,j}\bigl|(s_k)_{ij}-\frac1{N_k}S(x_k(i),x_k(j))\bigr|\to0$. Then the densities of states of \cref{def:density-of-states} for $s_k$ and the uniform probability measures, without shift, converge weakly to the density of states for $\pi$ and the kernel $S_{xy}\,\pi(dy)$ of \cref{def:qve-profile-kernel}. -/)
  (proof := /-- Testing with $1$ shows that the index sets are eventually nonempty. Restrict to these indices. The solution $m$ for the profile is continuous by \cref{lem:continuous-solution}, so that its averages converge. The functions $S(x,\cdot)\,m$, $x\in X$, form a compact set, and by \cref{lem:weak-convergence-compact} their averages converge uniformly in $x$. Together with $|m|\le1/\operatorname{Im}z$ this gives the two hypotheses of \cref{thm:qve-averaged-convergence}. The kernels are reversible by \cref{lem:matrix-kernel-reversible}. -/)
  (latexEnv := "theorem")]
theorem tendsto_integral_densityOfStates_profile {X : Type v} [TopologicalSpace X]
    [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ} (hS : Continuous (Function.uncurry S))
    (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x y, S x y = S y x) (hs : ∀ k i j, 0 ≤ s k i j)
    (hs1 : ∀ k i j, s k i j = s k j i) (hM : ∀ k i, ∑ j, s k i j ≤ M) (x : ∀ k, n k → X)
    (hπ : ∀ f : C(X, ℝ), Tendsto (fun k ↦ (Fintype.card (n k) : ℝ)⁻¹ * ∑ i, f (x k i)) l
      (𝓝 (∫ t, f t ∂π)))
    (h : Tendsto (fun k ↦ (Fintype.card (n k) : ℝ)⁻¹ *
      ∑ i, ∑ j, |s k i j - S (x k i) (x k j) / Fintype.card (n k)|) l (𝓝 0)) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun k ↦ ∫ t, f t ∂densityOfStates (s k).toKernel 0 (uniformOn Set.univ)) l
      (𝓝 (∫ t, f t ∂densityOfStates (profileKernel π S) 0 π)) := by
  obtain ⟨M₀, hprof⟩ := exists_isProfile_of_continuous π hS hS0 hS1
  have := hprof.isFiniteKernel
  let J := {k // Nonempty (n k)}
  have hJ : Set.range (Subtype.val : J → ι) ∈ l := by
    filter_upwards [(hπ 1).eventually_const_lt (show (0 : ℝ) < _ by simp)] with k hk
    refine ⟨⟨k, ?_⟩, rfl⟩
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    simp at hk
  have (k : J) : Nonempty (n k) := k.property
  apply (tendsto_comap'_iff hJ).mp
  have hx (k : J) : Measurable (x k) := .of_discrete
  have hπ' (f : C(X, ℝ)) : Tendsto (fun k : J ↦ ∫ i, f (x k i) ∂uniformOn Set.univ)
      (comap Subtype.val l) (𝓝 (∫ t, f t ∂π)) := by
    simpa only [integral_uniformOn_univ, smul_eq_mul, Function.comp_def] using
      (tendsto_comap'_iff hJ).mpr (hπ f)
  refine tendsto_integral_densityOfStates (Y := fun k : J ↦ n k) (κ' := fun k ↦ (s k).toKernel)
    (π' := fun _ ↦ uniformOn Set.univ) (a := 0) (φ := fun k ↦ x k) measurable_zero
    (fun k ↦ Matrix.isReversible_toKernel (hs1 k)) (M := M)
    (fun k i ↦ (Matrix.measureReal_toKernel_univ (hs k) i).trans_le (hM k i)) hx
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) f
  · set m := solution (profileKernel π S) 0 z
    have hm : Continuous m := continuous_solution_profileKernel hprof hS hz
    let F : C(X, C(X, ℂ)) := ContinuousMap.curry
      ⟨fun p ↦ S p.1 p.2 • m p.2, hS.smul (hm.comp continuous_snd)⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_forall_norm_integral_comp_sub_lt hx hπ'
      (isCompact_range F.continuous) (half_pos hε),
      ((tendsto_comap'_iff hJ).mpr h).eventually_lt_const
        (show 0 < ε / 2 * z.im by positivity)] with k h1 h2
    rw [mem_ofPred_eq, Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun y ↦ norm_nonneg _),
      integral_uniformOn_univ, smul_eq_mul]
    have h3 (i : n k) : ‖∫ y, m y ∂profileKernel π S (x k i) -
        ∫ j, m (x k j) ∂(s k).toKernel i‖ ≤
          ε / 2 + z.im⁻¹ * ∑ j, |s k i j - S (x k i) (x k j) / Fintype.card (n k)| := by
      rw [hprof.integral_profileKernel, Matrix.integral_toKernel (hs k)]
      refine (norm_integral_smul_sub_sum_le (s k i) (x k) (x k i)
        fun y ↦ norm_solution_le hz y).trans (add_le_add_left ?_ _)
      have h4 := h1 (F (x k i)) (mem_range_self _)
      rw [integral_uniformOn_univ] at h4
      exact h4.le
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h3 i)
      (by positivity)).trans_lt ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ (by simp), mul_left_comm]
    rw [Function.comp_apply] at h2
    have h5 := mul_lt_mul_of_pos_left h2 (inv_pos.2 hz)
    have h6 : z.im⁻¹ * (ε / 2 * z.im) = ε / 2 := by field_simp
    linarith only [h5, h6]
  · exact tendsto_integral_comp_complex hx hπ'
      ⟨_, continuous_solution_profileKernel hprof hS hz⟩

/-- **Finitely many types.** Every index has a type in a finite set `X`, the proportion of the type
`c` tends to `π {c}`, and the entry `(i, j)` is close to `S c d / N` on average, where `c` and `d` are
the types of `i` and `j`. The limit is given by a quadratic vector equation with finitely many
components. -/
@[blueprint "cor:qve-types-limit"
  (title := /-- Finitely many types -/)
  (statement := /-- Let $X$ be a finite set, $\pi$ a probability measure on $X$ and $S$ a symmetric matrix with non-negative entries, indexed by $X$. Let $s_k$ be symmetric $N_k\times N_k$ matrices with non-negative entries and row sums at most a common constant, and let $x_k(i)\in X$ be the type of the index $i$. If along a filter the proportion of indices of type $c$ tends to $\pi(\{c\})$ for every $c\in X$ and $\frac1{N_k}\sum_{i,j}\bigl|(s_k)_{ij}-\frac1{N_k}S_{x_k(i)x_k(j)}\bigr|\to0$, then the densities of states of \cref{def:density-of-states} for $s_k$ and the uniform probability measures, without shift, converge weakly to the density of states for $\pi$ and the kernel $S_{cd}\,\pi(\{d\})$. -/)
  (proof := /-- Apply \cref{thm:qve-profile-limit} to $X$ with the discrete topology. -/)
  (latexEnv := "corollary")]
theorem tendsto_integral_densityOfStates_types {X : Type v} [Finite X] [DecidableEq X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {S : X → X → ℝ} (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x y, S x y = S y x)
    (hs : ∀ k i j, 0 ≤ s k i j) (hs1 : ∀ k i j, s k i j = s k j i)
    (hM : ∀ k i, ∑ j, s k i j ≤ M) (x : ∀ k, n k → X)
    (hπ : ∀ c, Tendsto (fun k ↦ (#{i | x k i = c} : ℝ) / Fintype.card (n k)) l (𝓝 (π.real {c})))
    (h : Tendsto (fun k ↦ (Fintype.card (n k) : ℝ)⁻¹ *
      ∑ i, ∑ j, |s k i j - S (x k i) (x k j) / Fintype.card (n k)|) l (𝓝 0)) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun k ↦ ∫ t, f t ∂densityOfStates (s k).toKernel 0 (uniformOn Set.univ)) l
      (𝓝 (∫ t, f t ∂densityOfStates (profileKernel π S) 0 π)) := by
  have := Fintype.ofFinite X
  let _ : TopologicalSpace X := ⊥
  have : DiscreteTopology X := ⟨rfl⟩
  have : BorelSpace X := ⟨by
    rw [borel_eq_top_of_discrete]
    exact MeasurableSpace.ext fun _ ↦ iff_of_true .of_discrete trivial⟩
  refine tendsto_integral_densityOfStates_profile continuous_of_discreteTopology hS0 hS1 hs
    hs1 hM x (fun g ↦ ?_) h f
  rw [integral_fintype .of_finite]
  refine (tendsto_finsetSum _ fun c _ ↦ (hπ c).smul_const (g c)).congr fun k ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_fiberwise (s := Finset.univ) (g := x k)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
    nsmul_eq_mul, smul_eq_mul]
  ring

end Matrices

end QVE

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.Probability.Diffusion.TracyWidom
public import ProbLib.RandomMatrix.EdgeUniversality.Defs
public import ProbLib.RandomMatrix.Model.GaussianEnsemble

import Architect
import ProbLib.Operator.Airy.Convergence
import ProbLib.Probability.ConvergenceInMeasure
import ProbLib.RandomMatrix.EdgeUniversality.Unclip
import ProbLib.RandomMatrix.TracyWidom.Coupling
import ProbLib.RandomMatrix.Tridiagonal.Spectrum

/-!
# The Tracy–Widom limit for the GOE and the GUE

For a fixed symmetry class, GOE or GUE, any fixed number of leading eigenvalues have a
joint Tracy–Widom limit after centering at two and scaling by `N^(2/3)` as `N` tends to infinity.
We project the full tridiagonal spectrum law onto those coordinates. On Wiener space the
coupling makes the noise path close to the driving path on expanding intervals and controls
oscillations and bond errors with high probability. Applying the deterministic limit on
these events gives convergence in measure and hence the desired convergence in law.

## Main statements

* `RandomMatrix.tendstoInDistribution_gaussian_edge` gives the joint limit in both classes.
-/

public section

open Airy Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace RandomMatrix

/-! ### The coupling on Wiener space -/

/-- Each padded edge coordinate is a measurable function of the matrix. -/
@[blueprint "lem:tw-jacobi-measurable"
  (title := /-- Measurability of the scaled spectrum -/)
  (statement := /-- The padded coordinates of \cref{def:tw-top} are measurable in the matrix. -/)
  (proof := /-- Apply \cref{cor:sorted-eigenvalues-measurable} to \cref{def:sorted-eigenvalues} and rescale each unpadded coordinate. -/)
  (latexEnv := "lemma")]
private theorem measurable_scaledLeadingEigenvalues
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (m : ℕ) : Measurable (scaledLeadingEigenvalues (n := n) (𝕜 := 𝕜) m) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  unfold scaledLeadingEigenvalues
  split_ifs with h
  · exact measurable_const.mul (((measurable_pi_apply ⟨j.val, h⟩).comp
      measurable_sortedEigenvalues).sub_const _)
  exact measurable_const

/-- On Wiener space the coupled Jacobi edge vectors converge in probability to the Airy points. -/
@[blueprint "lem:tw-in-measure"
  (title := /-- Convergence on Wiener space -/)
  (statement := /-- For $\beta=1,2$ and fixed $m$, one can realize the scaled leading eigenvalues of the Hermite tridiagonal models, \cref{def:tw-top,def:tw-jacobi,def:tw-row,def:tw-rows}, on Wiener space \cref{def:tw-wiener} so they converge in probability to the Airy points \cref{def:tw-points} as $N\to\infty$. -/)
  (proof := /-- Take \cref{lem:tw-coupling} with \cref{lem:tw-wiener-prob,lem:tw-jacobi-meas,lem:tw-jacobi-measurable,lem:tw-borel}. For \cref{lem:in-measure-good-events}, require \cref{def:tw-controlled} and error below $1/(k+1)$ for \cref{def:tw-noise-path} on $[0,k+1]$. Apply \cref{lem:tw-deterministic} along the resulting sequences. -/)
  (latexEnv := "lemma")]
private theorem exists_tendstoInMeasure_scaledLeadingEigenvalues
    {β : ℝ} (hβ : β = 1 ∨ β = 2) (m : ℕ) :
    ∃ X : ℕ → C(ℝ≥0, ℝ) → Fin m → ℝ,
      (∀ N, HasLaw (X N)
        ((hermiteRows β N).map fun r ↦ scaledLeadingEigenvalues m (jacobi r)) wienerReal) ∧
      TendstoInMeasure wienerReal X atTop (airyPoints β m) := by
  obtain ⟨r, hr, hctl, hloc⟩ := exists_coupled_hermiteRows hβ
  let X N b := scaledLeadingEigenvalues m (jacobi (r N b))
  have hJ (N) : Measurable (fun x : JacobiRow N ↦ scaledLeadingEigenvalues m (jacobi x)) :=
    (measurable_scaledLeadingEigenvalues m).comp measurable_jacobi
  have hX (N) : Measurable (X N) := (hJ N).comp (hr N).1
  have hY := measurable_airyPoints β m
  refine ⟨X, fun N ↦ ⟨(hX N).aemeasurable, ?_⟩, ?_⟩
  · rw [← (hr N).2.map_eq, Measure.map_map (hJ N) (hr N).1]
    rfl
  refine tendstoInMeasure_of_tendsto_on_good_events (fun N ↦ (hX N).aestronglyMeasurable)
    hY.aestronglyMeasurable fun p hp ↦ ?_
  obtain ⟨A, hA⟩ := hctl (p / 2) (half_pos hp)
  let error (k N : ℕ) := {b | ∃ x ∈ Set.Icc 0 ((k : ℝ) + 1),
    1 / ((k : ℝ) + 1) ≤ |noisePath (r N b) x - 2 / √β * b x.toNNReal|}
  refine ⟨fun k N ↦ {b | ¬ Controlled A (r N b)} ∪ error k N, ?_, .of_forall ?_⟩
  · intro k
    have ht : Tendsto (fun N ↦ wienerReal.real (error k N)) atTop (𝓝 0) :=
      hloc _ _ (by positivity) (by positivity)
    filter_upwards [hA, ht.eventually (gt_mem_nhds (half_pos hp))] with N ha he
    exact (measureReal_union_le _ _).trans_lt ((add_lt_add ha he).trans_eq (add_halves p))
  intro b k n hk hn hgood
  have control (i) : Controlled A (r (n i) b) := by
    by_contra h
    exact hgood i (.inl h)
  have localLimit (R : ℝ) (_ : 0 < R) :
      TendstoUniformlyOn (fun i ↦ noisePath (r (n i) b))
        (fun x ↦ 2 / √β * b x.toNNReal) atTop (Set.Icc 0 R) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hk).eventually (eventually_ge_atTop R),
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk).eventually (gt_mem_nhds hε)]
      with i hi hδ
    intro x hx
    rw [dist_comm, Real.dist_eq]
    refine lt_trans (lt_of_not_ge fun h ↦ hgood i (.inr ⟨x, ⟨hx.1, ?_⟩, h⟩)) hδ
    exact hx.2.trans (hi.trans (le_add_of_nonneg_right zero_le_one))
  exact tendsto_scaledLeadingEigenvalues_jacobi hn (by fun_prop) localLimit control m

/-! ### Transfer to Gaussian matrices -/

variable {n : ℕ → Type*} {Ω : ℕ → Type*} [∀ l, Fintype (n l)] [∀ l, DecidableEq (n l)]
  [∀ l, MeasurableSpace (Ω l)] {P : ∀ l, Measure (Ω l)} [∀ l, IsProbabilityMeasure (P l)]
  {β : ℝ} {m : ℕ}

/-- The rescaled largest eigenvalues of the GOE or GUE converge jointly to the Airy points. -/
@[blueprint "thm:tw-gaussian"
  (title := /-- Tracy--Widom limit for the GOE and the GUE -/)
  (statement := /-- For the Gaussian ensembles of \cref{def:gaussian-ensemble-beta} with fixed $\beta,m$ and $m\le N\to\infty$, the vector $(N^{2/3}(\lambda_j-2))_{j<m}$ of \cref{def:edge-vector,def:sorted-eigenvalues} converges in law to \cref{def:tw-law,lem:tw-prob}. -/)
  (proof := /-- For either \cref{def:goe,def:gue}, apply \cref{lem:tw-reduction} to the rows of \cref{def:tw-row,def:tw-rows,def:tw-jacobi}. Project the ordered spectrum using \cref{lem:tw-jacobi-meas,cor:sorted-eigenvalues-measurable,lem:edge-vector-measurable}. No padding in \cref{def:tw-top} is needed. Pass from \cref{lem:tw-in-measure} on \cref{def:tw-wiener,lem:tw-wiener-prob} to convergence in law to \cref{def:tw-points}. -/)
  (latexEnv := "theorem")]
theorem tendstoInDistribution_gaussian_edge
    {G : ∀ l, Ω l → Matrix (n l) (n l) ℂ}
    (hN : Tendsto (fun l ↦ Fintype.card (n l)) atTop atTop)
    (hm : ∀ l, m ≤ Fintype.card (n l)) (hG : ∀ l, IsGaussianEnsemble (G l) (P l) β) :
    TendstoInDistribution
      (fun l ω ↦ edgeVector (hm l) 2 1 (G l ω).sortedEigenvalues)
      atTop id P (tracyWidom β m) := by
  have hβ : β = 1 ∨ β = 2 := (hG 0).imp And.left And.left
  obtain ⟨X, hX, hlim⟩ := exists_tendstoInMeasure_scaledLeadingEigenvalues hβ m
  have hlaw (l) : HasLaw (fun ω ↦ edgeVector (hm l) 2 1 (G l ω).sortedEigenvalues)
      (wienerReal.map (X (Fintype.card (n l)))) (P l) := by
    have hmEdge := measurable_edgeVector (hm l) 2 1
    have h := (hasLaw_map hmEdge.aemeasurable).fun_comp (hG l).hasLaw_sortedEigenvalues
    have hj : Measurable (fun x : JacobiRow (Fintype.card (n l)) ↦ fun j ↦
        (jacobi x).sortedEigenvalues (Fin.cast (Fintype.card_fin _).symm j)) :=
      measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp
        (measurable_sortedEigenvalues.comp measurable_jacobi)
    rw [Measure.map_map hmEdge hj] at h
    rw [(hX _).map_eq]
    convert h using 2
    funext x j
    simp only [Function.comp_apply, edgeVector, scaledLeadingEigenvalues, Fintype.card_fin, one_mul,
      dite_eq_left (j.isLt.trans_le (hm l))]
    rfl
  refine ⟨fun l ↦ (hlaw l).aemeasurable, aemeasurable_id, ?_⟩
  have h := (hlim.comp hN).tendstoInDistribution (fun l ↦ (hX _).aemeasurable)
  simp only [Measure.map_id]
  exact h.tendsto.congr' (.of_forall fun l ↦ Subtype.ext (hlaw l).map_eq.symm)

end RandomMatrix

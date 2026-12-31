/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import ProbLib.Probability.Diffusion.TracyWidom
public import ProbLib.RandomMatrix.EdgeUniversality.GaussianComparison

import Architect
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import ProbLib.RandomMatrix.EdgeUniversality.Unclip
import ProbLib.RandomMatrix.TracyWidom.GaussianLimit

/-!
# The Tracy–Widom limit for matrices of Wigner type

For Wigner-type matrices we assume uniform flatness, relative moment bounds, fullness
in a fixed real or complex symmetry class and a uniform bound on the QVE solution.
The right edge and its scale may vary with the size. As the sizes diverge, any fixed
number of leading eigenvalues, centered and scaled at these edges, converge jointly to
the Tracy–Widom law. The Gaussian comparison error vanishes for each bounded Lipschitz
test, so the Gaussian limit determines the Wigner limit.

## Main statements

* `RandomMatrix.tendstoInDistribution_wigner_edge` gives the joint law at the right edge.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Topology

namespace RandomMatrix

universe u v

variable {n : ℕ → Type u} {Ω : ℕ → Type v} [∀ l, Fintype (n l)] [∀ l, DecidableEq (n l)]
  [∀ l, MeasurableSpace (Ω l)] {P : ∀ l, Measure (Ω l)} [∀ l, IsProbabilityMeasure (P l)]
  [∀ l, MeasurableSpace (n l)] [∀ l, DiscreteMeasurableSpace (n l)]

/-! ### Joint convergence -/

/-- At the regular right edge the rescaled largest eigenvalues converge jointly to the
Tracy–Widom law of the same symmetry class. -/
@[blueprint "cor:tw-wigner"
  (title := /-- Tracy--Widom limit for Wigner-type matrices -/)
  (statement := /-- Consider Wigner-type matrices on discrete index sets, \cref{def:wigner-type}, with fixed $\beta,m$ and $m\le N\to\infty$. Assume uniform flatness, relative moment bounds, fullness $q>0$ and a uniform bound for the solution at the edge as in \cref{def:flat,def:relative-moment-bounds,def:full-in-class,def:edge-bound}. At the right edge of the variance matrix, \cref{def:right-edge,def:variance-matrix}, the rescaled leading eigenvalues of \cref{def:edge-vector,def:sorted-eigenvalues} converge in law to \cref{def:tw-law,lem:tw-prob}. -/)
  (proof := /-- The class condition with \cref{def:full} selects the matching \cref{def:gaussian-ensemble-beta,def:goe,def:gue}. Use \cref{cor:goe-exists,cor:gue-exists} on \cref{def:standard-gaussian-measure}. Integrate Lipschitz tests using \cref{cor:sorted-eigenvalues-measurable,lem:edge-vector-measurable}. The error in \cref{thm:edge-universality} vanishes, so apply \cref{thm:tw-gaussian}. -/)
  (latexEnv := "corollary")]
theorem tendstoInDistribution_wigner_edge
    {β : ℝ} {m : ℕ} {C q Φ : ℝ} {μ : ℕ → ℝ}
    {H : ∀ l, Ω l → Matrix (n l) (n l) ℂ} {e γ : ℕ → ℝ} (hq : 0 < q)
    (hN : Tendsto (fun l ↦ Fintype.card (n l)) atTop atTop)
    (hm : ∀ l, m ≤ Fintype.card (n l))
    (hH : ∀ l, IsWignerType (H l) (P l))
    (hC : ∀ l, IsFlat (varianceMatrix (H l) (P l)) C)
    (hμ : ∀ l, HasRelativeMomentBounds (H l) (P l) μ)
    (hsym : ∀ l, IsFullInClass (H l) (P l) q β)
    (hb : ∀ l, EdgeBound (varianceMatrix (H l) (P l)) (e l) Φ)
    (he : ∀ l, IsRightEdge (varianceMatrix (H l) (P l)) (e l) (γ l)) :
    TendstoInDistribution
      (fun l ω ↦ edgeVector (hm l) (e l) (γ l) (H l ω).sortedEigenvalues)
      atTop id P (tracyWidom β m) := by
  have gaussian (l) : ∃ G : (n l × n l × Bool → ℝ) → Matrix (n l) (n l) ℂ,
      IsGaussianEnsemble G (stdGaussianMeasure (n l × n l × Bool)) β := by
    rcases hsym 0 with ⟨hβ, -⟩ | ⟨hβ, -⟩
    · obtain ⟨G, hG⟩ := exists_isGUE (n l)
      exact ⟨G, .inr ⟨hβ, hG⟩⟩
    · obtain ⟨G, hG⟩ := exists_isGOE (n l)
      exact ⟨G, .inl ⟨hβ, hG⟩⟩
  choose G hG using gaussian
  have limit := tendstoInDistribution_gaussian_edge hN hm hG
  have meas (l) : AEMeasurable
      (fun ω ↦ edgeVector (hm l) (e l) (γ l) (H l ω).sortedEigenvalues) (P l) :=
    ((measurable_edgeVector (hm l) (e l) (γ l)).comp
      (measurable_sortedEigenvalues.comp (.of_eval_matrix (H l) (hH l).measurable))).aemeasurable
  refine ⟨meas, aemeasurable_id, tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro F ⟨D, hD⟩ ⟨K, hK⟩
  have bound (x) : |F x| ≤ D + |F 0| := by
    rw [← Real.dist_0_eq_abs, ← Real.dist_0_eq_abs]
    exact (dist_triangle _ (F 0) _).trans (add_le_add_left (hD x 0) _)
  obtain ⟨ν, hν, N₀, compare⟩ :=
    exists_forall_abs_integral_edge_sub_le.{u, v, u} C q Φ μ m hq
  have rate := ((tendsto_rpow_neg_atTop hν).comp
    (tendsto_natCast_atTop_atTop.comp hN)).const_mul ((K : ℝ) + (D + |F 0|))
  rw [mul_zero] at rate
  have gaussianTest := tendsto_iff_forall_lipschitz_integral_tendsto.mp limit.tendsto F
    ⟨D, hD⟩ ⟨K, hK⟩
  refine gaussianTest.congr_dist (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ rate)
  filter_upwards [hN.eventually (eventually_ge_atTop N₀)] with l hl
  rw [dist_comm, Real.dist_eq, Measure.coe_toProbabilityMeasure,
    Measure.coe_toProbabilityMeasure,
    integral_map (meas l) hK.continuous.measurable.aestronglyMeasurable,
    integral_map (limit.forall_aemeasurable l) hK.continuous.measurable.aestronglyMeasurable]
  exact compare (hH l) (hC l) (hμ l) (hsym l) (hb l) (he l) (hG l) hl (hm l) hK bound

end RandomMatrix

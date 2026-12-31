/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Existence

import Architect
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableIntegral
import ProbLib.Analysis.HolomorphicIntegral
import ProbLib.Probability.Kernel.Bound

/-!
# Dependence of the solution on the spectral parameter

For every `x` the solution of the quadratic vector equation is a holomorphic function of the
spectral parameter in the upper half-plane. Indeed the iterates of the fixed point map are
holomorphic, and they converge locally uniformly. The solution is jointly measurable in the spectral
parameter and in `x`.

## Main statements

* `QVE.differentiableOn_solution`: the solution is holomorphic in the upper half-plane.
* `QVE.measurable_uncurry_solution`: joint measurability.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019]

## Tags

quadratic vector equation, Dyson equation, holomorphic function
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Topology

namespace QVE

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} {a : X → ℝ}

/-- The iterates of the fixed point map, started at zero, are holomorphic in the upper
half-plane. -/
-- leanbrowse: supporting = iterates
@[blueprint "lem:qve-iterates-holomorphic"
  (title := /-- The iterates are holomorphic -/)
  (statement := /-- Let $\kappa$ be a finite kernel and $a$ measurable. For every $k$ and $x$ the $k$-th iterate $\Phi^k(0)_x$ of the map of \cref{def:qve-step} is a holomorphic function of $z$ in the upper half-plane. -/)
  (proof := /-- Induction on $k$. The iterates lie in the set $\mathcal D_z$ of \cref{def:qve-step-domain} by \cref{lem:qve-zero-domain,lem:qve-step-maps}, so they are locally bounded in $z$ and \cref{lem:qve-holomorphic-integral} applies to the integral. The denominator does not vanish by \cref{lem:qve-im-le}. -/)
  (latexEnv := "lemma")]
theorem differentiableOn_iterate_step [IsFiniteKernel κ] (ha : Measurable a) (k : ℕ) (x : X) :
    DifferentiableOn ℂ (fun z ↦ (step κ a z)^[k] 0 x) {z | 0 < z.im} := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hmem : ∀ z : ℂ, 0 < z.im → ∀ n, (step κ a z)^[n] 0 ∈ stepDomain X z := fun z hz n ↦
    (mapsTo_step ha hz).iterate n (zero_mem_stepDomain hz)
  induction k generalizing x with
  | zero => exact differentiableOn_const (0 : ℂ)
  | succ k ih =>
    have hi : DifferentiableOn ℂ (fun z ↦ ∫ y, (step κ a z)^[k] 0 y ∂κ x) {z | 0 < z.im} := by
      refine differentiableOn_integral hU
        (fun z hz ↦ (hmem z hz k).1.aestronglyMeasurable) ih fun z hz ↦ ⟨(z.im / 2)⁻¹, ?_⟩
      have hz' : z.im / 2 < z.im := half_lt_self hz
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz'] with w hw y
      have h0 : 0 < z.im / 2 := half_pos hz
      exact ((hmem w (h0.trans hw) k).2 y).2.trans (inv_anti₀ h0 (le_of_lt hw))
    simp_rw [Function.iterate_succ_apply', step]
    refine (((differentiableOn_id.add_const (a x : ℂ)).add hi).inv fun z hz h0 ↦ ?_).neg
    have := lt_of_lt_of_le hz
      (im_le_im_add_integral (z := z) (κ := κ) (a := a) (fun y ↦ ((hmem z hz k).2 y).1) x)
    simp only [Pi.add_apply, id] at h0
    simp [h0] at this

/-- **The solution of the quadratic vector equation is holomorphic** in the upper half-plane, at
every point `x`. -/
@[blueprint "thm:qve-holomorphic"
  (title := /-- The solution is holomorphic -/)
  (statement := /-- Let $\kappa$ be a finite kernel and $a$ measurable. For every $x$ the function $z\mapsto m_x(z)$ of \cref{def:qve-the-solution} is holomorphic in the upper half-plane. -/)
  (proof := /-- By \cref{prop:qve-iterates}, with the bound of \cref{lem:qve-kernel-bound}, and \cref{lem:qve-rate} the iterates $\Phi^{k+1}(0)_x$ of the map of \cref{def:qve-step} converge to $m_x(z)$ uniformly on every half-plane $\operatorname{Im}z>\eta>0$. They are holomorphic by \cref{lem:qve-iterates-holomorphic}, and a locally uniform limit of holomorphic functions is holomorphic. -/)
  (latexEnv := "theorem")]
theorem differentiableOn_solution (κ : Kernel X X) [IsFiniteKernel κ] (ha : Measurable a) (x : X) :
    DifferentiableOn ℂ (fun z ↦ solution κ a z x) {z | 0 < z.im} := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := atTop)
    (F := fun k z ↦ (step κ a z)^[k + 1] 0 x) ?_
    (.of_forall fun k ↦ differentiableOn_iterate_step ha (k + 1) x) hU
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  obtain ⟨η, hη, hzη⟩ := exists_between (show 0 < z.im from hz)
  have hM0 : 0 ≤ κ.bound.toReal := ENNReal.toReal_nonneg
  refine ⟨{w | η < w.im}, mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hzη), ?_⟩
  filter_upwards [(tendsto_mul_sqrt_div_pow_atTop_nhds_zero hM0 hη).eventually
    (gt_mem_nhds hε)] with k hk w hw
  have hw' : η < w.im := hw
  rw [dist_comm, dist_eq_norm]
  refine ((norm_iterate_step_sub_solution_le ha (hη.trans hw') κ.measureReal_univ_le_bound
    k x).trans ?_).trans_lt hk
  gcongr

/-- The iterates of the fixed point map, started at zero, are jointly measurable in the spectral
parameter and in `x`. -/
-- leanbrowse: supporting = iterates
@[blueprint "lem:qve-iterates-measurable"
  (title := /-- The iterates are jointly measurable -/)
  (statement := /-- Let $\kappa$ be a finite kernel and $a$ measurable. For every $k$ the function $(z,x)\mapsto\Phi^k(0)_x$, with the map of \cref{def:qve-step}, is measurable on $\mathbb C\times X$. -/)
  (proof := /-- Induction on $k$: integrals of jointly measurable functions against a kernel are measurable. -/)
  (latexEnv := "lemma")]
theorem measurable_uncurry_iterate_step [IsFiniteKernel κ] (ha : Measurable a) (k : ℕ) :
    Measurable fun p : ℂ × X ↦ (step κ a p.1)^[k] 0 p.2 := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hi : Measurable fun p : ℂ × X ↦ ∫ y, (step κ a p.1)^[k] 0 y ∂κ p.2 := by
      refine (StronglyMeasurable.integral_kernel_prod_right (κ := κ.comap Prod.snd measurable_snd)
        (f := fun (p : ℂ × X) y ↦ (step κ a p.1)^[k] 0 y) ?_).measurable
      exact (ih.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd)).stronglyMeasurable
    simp_rw [Function.iterate_succ_apply', step]
    fun_prop

/-- The solution of the quadratic vector equation is jointly measurable in the spectral parameter
and in `x`. -/
@[blueprint "prop:qve-jointly-measurable"
  (title := /-- Joint measurability of the solution -/)
  (statement := /-- Let $\kappa$ be a finite kernel and $a$ measurable. The function $(z,x)\mapsto m_x(z)$ of \cref{def:qve-the-solution} is measurable on $\mathbb C\times X$. -/)
  (proof := /-- For $\operatorname{Im}z>0$ it is, by \cref{lem:qve-iterates-tendsto}, the pointwise limit of iterates of the map of \cref{def:qve-step}, which are jointly measurable by \cref{lem:qve-iterates-measurable}. For $\operatorname{Im}z\le0$ it is zero by \cref{lem:qve-solution-junk}. -/)
  (latexEnv := "proposition")]
theorem measurable_uncurry_solution (κ : Kernel X X) [IsFiniteKernel κ] (ha : Measurable a) :
    Measurable fun p : ℂ × X ↦ solution κ a p.1 p.2 := by
  have hs : MeasurableSet {p : ℂ × X | 0 < p.1.im} :=
    measurableSet_lt measurable_const (by fun_prop)
  refine measurable_of_tendsto_metrizable (f := fun k ↦ {p : ℂ × X | 0 < p.1.im}.indicator
    fun p ↦ (step κ a p.1)^[k + 1] 0 p.2)
    (fun k ↦ (measurable_uncurry_iterate_step ha (k + 1)).indicator hs)
    (tendsto_pi_nhds.mpr fun p ↦ ?_)
  by_cases hp : 0 < p.1.im
  · simpa [indicator, hp] using tendsto_iterate_step_solution ha hp p.2
  · simp [indicator, hp, solution_of_im_nonpos (not_lt.mp hp)]

end QVE

end

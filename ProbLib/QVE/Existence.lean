/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Uniqueness

import Architect
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import ProbLib.Probability.Kernel.Bound

/-!
# Existence for the quadratic vector equation

For every finite kernel, every measurable shift and every spectral parameter in the upper half-plane
the quadratic vector equation has a solution. It is the uniform limit of the iterates of the fixed
point map, started at zero. The solution is measurable because every iterate is.

## Main definitions

* `QVE.solution`: the solution, extended by zero to spectral parameters with `Im z ≤ 0`.

## Main statements

* `QVE.existsUnique_isSolution`: existence and uniqueness.
* `QVE.isSolution_solution`: the function `QVE.solution` solves the equation.
* `QVE.norm_solution_le`: it is bounded by `1 / Im z`.
* `QVE.norm_iterate_step_sub_solution_le`: the rate of convergence of the iterates.
* `QVE.solution_neg_conj`: reflection of the spectral parameter in the imaginary axis.
* `QVE.IsPerturbedSolution.norm_step_sub_le`: one step from an approximate solution.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019]

## Tags

quadratic vector equation, Dyson equation, fixed point
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate Topology

namespace QVE

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} {a : X → ℝ} {z : ℂ} {u m : X → ℂ} {M : ℝ}

/-- A fixed point of the fixed point map in its domain is a solution. -/
-- leanbrowse: supporting = reformulation
@[blueprint "lem:qve-fixed-solution"
  (title := /-- Fixed points are solutions -/)
  (statement := /-- If $\operatorname{Im}z>0$, every $u$ in the set $\mathcal D_z$ of \cref{def:qve-step-domain} with $\Phi(u)=u$ for the map of \cref{def:qve-step} is a solution in the sense of \cref{def:qve-solution}. -/)
  (proof := /-- The imaginary part is positive by \cref{lem:qve-step-im-pos}. The equation follows by taking negative inverses. -/)
  (latexEnv := "lemma")]
theorem isSolution_of_step_eq (hz : 0 < z.im) (hu : u ∈ stepDomain X z)
    (h : step κ a z u = u) : IsSolution κ a z u where
  measurable := hu.1
  bounded := ⟨z.im⁻¹, fun x ↦ (hu.2 x).2⟩
  im_pos x := by
    rw [← h]
    exact im_step_pos hz (fun y ↦ (hu.2 y).1) x
  neg_inv_eq x := by
    conv_lhs => rw [← h]
    rw [step, inv_neg, inv_inv, neg_neg]

/-- The zero function belongs to the domain of the fixed point map. -/
-- leanbrowse: supporting = starting point
@[blueprint "lem:qve-zero-domain"
  (title := /-- Starting point -/)
  (statement := /-- If $\operatorname{Im}z>0$, the zero function belongs to the set $\mathcal D_z$ of \cref{def:qve-step-domain}. -/)
  (proof := /-- All requirements are trivial. -/)
  (latexEnv := "lemma")]
theorem zero_mem_stepDomain (hz : 0 < z.im) : (0 : X → ℂ) ∈ stepDomain X z :=
  ⟨measurable_const, fun x ↦ by simp [hz.le]⟩

/-- The fixed point map is continuous under pointwise convergence inside its domain. -/
@[blueprint "lem:qve-step-continuous"
  (title := /-- Continuity of the fixed point map -/)
  (statement := /-- Let $\kappa$ be a finite kernel and $\operatorname{Im}z>0$. If $u_k$ and $u$ lie in the set $\mathcal D_z$ of \cref{def:qve-step-domain} and $u_k\to u$ pointwise, then $\Phi(u_k)\to\Phi(u)$ pointwise for the map of \cref{def:qve-step}. -/)
  (proof := /-- The integrals converge by dominated convergence, and the limit of the denominators is not zero by \cref{lem:qve-im-le}. -/)
  (latexEnv := "lemma")]
theorem tendsto_step [IsFiniteKernel κ] (hz : 0 < z.im) {w : ℕ → X → ℂ}
    (hw : ∀ k, w k ∈ stepDomain X z) (hu : u ∈ stepDomain X z)
    (h : ∀ x, Tendsto (fun k ↦ w k x) atTop (𝓝 (u x))) (x : X) :
    Tendsto (fun k ↦ step κ a z (w k) x) atTop (𝓝 (step κ a z u x)) := by
  have hi : Tendsto (fun k ↦ ∫ y, w k y ∂κ x) atTop (𝓝 (∫ y, u y ∂κ x)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ z.im⁻¹)
      (fun k ↦ (hw k).1.aestronglyMeasurable) (integrable_const _)
      (fun k ↦ .of_forall fun y ↦ ((hw k).2 y).2) (.of_forall h)
  refine ((hi.const_add (z + a x)).inv₀ fun h0 ↦ ?_).neg
  have := hz.trans_le (im_le_im_add_integral (κ := κ) (a := a) (fun y ↦ (hu.2 y).1) x)
  simp [h0] at this

/-- **Existence for the quadratic vector equation.** The equation has a solution for every finite
kernel, every measurable shift and every spectral parameter in the upper half-plane. -/
@[blueprint "thm:qve-exists"
  (title := /-- Existence of a solution of the quadratic vector equation -/)
  (statement := /-- Let $\kappa$ be a finite kernel on a measurable space $X$, $a\colon X\to\mathbb R$ measurable and $\operatorname{Im}z>0$. The quadratic vector equation has a solution in the sense of \cref{def:qve-solution}. -/)
  (proof := /-- By \cref{thm:qve-orbits,lem:qve-kernel-bound}, applied to the orbits of $0$ and of $\Phi^n(0)$, and by \cref{lem:qve-rate}, the iterates $\Phi^k(0)$ of the map of \cref{def:qve-step} form a Cauchy sequence at every point. All iterates lie in the set $\mathcal D_z$ of \cref{def:qve-step-domain} by \cref{lem:qve-zero-domain,lem:qve-step-maps}, and so does their pointwise limit. By \cref{lem:qve-step-continuous} the limit is a fixed point, hence a solution by \cref{lem:qve-fixed-solution}. -/)
  (latexEnv := "theorem")]
theorem exists_isSolution (κ : Kernel X X) [IsFiniteKernel κ] (ha : Measurable a) (hz : 0 < z.im) :
    ∃ m, IsSolution κ a z m := by
  set w : ℕ → X → ℂ := fun k ↦ (step κ a z)^[k + 1] 0 with hwdef
  have hmem : ∀ n, (step κ a z)^[n] 0 ∈ stepDomain X z := fun n ↦
    (mapsTo_step ha hz).iterate n (zero_mem_stepDomain hz)
  have hcauchy : ∀ x, CauchySeq fun k ↦ w k x := by
    intro x
    refine cauchySeq_of_le_tendsto_0' _ (fun k l hkl ↦ ?_)
      (tendsto_mul_sqrt_div_pow_atTop_nhds_zero (M := κ.bound.toReal) ENNReal.toReal_nonneg hz)
    have h := norm_iterate_step_sub_le ha hz κ.measureReal_univ_le_bound
      (zero_mem_stepDomain hz) (hmem (l - k)) k x
    rwa [← Function.iterate_add_apply, show k + 1 + (l - k) = l + 1 by lia, ← dist_eq_norm] at h
  choose m hm using fun x ↦ cauchySeq_tendsto_of_complete (hcauchy x)
  have hmdom : m ∈ stepDomain X z := by
    refine ⟨measurable_of_tendsto_metrizable (fun k ↦ (hmem (k + 1)).1)
      (tendsto_pi_nhds.mpr hm), fun x ↦ ⟨?_, ?_⟩⟩
    · exact ge_of_tendsto' ((Complex.continuous_im.tendsto _).comp (hm x))
        fun k ↦ ((hmem (k + 1)).2 x).1
    · exact le_of_tendsto' (hm x).norm fun k ↦ ((hmem (k + 1)).2 x).2
  refine ⟨m, isSolution_of_step_eq hz hmdom (funext fun x ↦ ?_)⟩
  refine tendsto_nhds_unique (tendsto_step hz (fun k ↦ hmem (k + 1)) hmdom hm x)
    (((tendsto_add_atTop_iff_nat 1).mpr (hm x)).congr fun k ↦ ?_)
  rw [hwdef]
  exact congrFun (Function.iterate_succ_apply' _ (k + 1) _) x

/-- **Existence and uniqueness for the quadratic vector equation**, for every finite kernel, every
measurable shift and every spectral parameter in the upper half-plane. -/
@[blueprint "thm:qve-exists-unique"
  (title := /-- Existence and uniqueness -/)
  (statement := /-- Let $\kappa$ be a finite kernel on a measurable space $X$, $a\colon X\to\mathbb R$ measurable and $\operatorname{Im}z>0$. The quadratic vector equation of \cref{def:qve-solution} has exactly one solution. -/)
  (proof := /-- Combine \cref{thm:qve-exists,thm:qve-unique}. -/)
  (latexEnv := "theorem")]
theorem existsUnique_isSolution (κ : Kernel X X) [IsFiniteKernel κ] (ha : Measurable a)
    (hz : 0 < z.im) : ∃! m, IsSolution κ a z m :=
  existsUnique_of_exists_of_unique (exists_isSolution κ ha hz) fun _ _ h h' ↦ h.unique hz h'

open Classical in
/-- The solution of the quadratic vector equation. It is `0` if `Im z ≤ 0`, or if the equation has
no solution. For a finite kernel the latter happens only if `a` is not measurable. -/
@[blueprint "def:qve-the-solution"
  (title := /-- The solution of the quadratic vector equation -/)
  (statement := /-- For $\operatorname{Im}z>0$ let $m(z)\colon X\to\mathbb C$ be the solution of the quadratic vector equation of \cref{def:qve-solution}. Set $m(z)=0$ if $\operatorname{Im}z\le0$ or if there is no solution. -/)]
noncomputable def solution (κ : Kernel X X) (a : X → ℝ) (z : ℂ) : X → ℂ :=
  if h : 0 < z.im ∧ ∃ m, IsSolution κ a z m then h.2.choose else 0

/-- Outside the open upper half-plane the solution is zero by convention. -/
-- leanbrowse: supporting = junk value
@[blueprint "lem:qve-solution-junk"
  (title := /-- Value outside the half-plane -/)
  (statement := /-- If $\operatorname{Im}z\le0$ then $m(z)=0$ for the function of \cref{def:qve-the-solution}. -/)
  (proof := /-- The definition requires $\operatorname{Im}z>0$ in addition to a solution in the sense of \cref{def:qve-solution}. -/)
  (latexEnv := "lemma"), simp]
theorem solution_of_im_nonpos (hz : z.im ≤ 0) : solution κ a z = 0 :=
  dite_eq_right fun h ↦ hz.not_gt h.1

/-- The function `QVE.solution` solves the quadratic vector equation. -/
@[blueprint "thm:qve-solution-spec"
  (title := /-- The solution solves the equation -/)
  (statement := /-- Let $\kappa$ be a finite kernel, $a$ measurable and $\operatorname{Im}z>0$. Then $m(z)$ of \cref{def:qve-the-solution} is a solution in the sense of \cref{def:qve-solution}. -/)
  (proof := /-- A solution exists by \cref{thm:qve-exists}. -/)
  (latexEnv := "theorem")]
theorem isSolution_solution (κ : Kernel X X) [IsFiniteKernel κ] (ha : Measurable a)
    (hz : 0 < z.im) : IsSolution κ a z (solution κ a z) := by
  have h : 0 < z.im ∧ ∃ m, IsSolution κ a z m := ⟨hz, exists_isSolution κ ha hz⟩
  rw [solution, dite_eq_left h]
  exact h.2.choose_spec

/-- Every solution of the quadratic vector equation is the function `QVE.solution`. -/
@[blueprint "lem:qve-solution-eq"
  (title := /-- Identification of the solution -/)
  (statement := /-- If $\kappa$ is a finite kernel, $\operatorname{Im}z>0$ and $m$ is a solution in the sense of \cref{def:qve-solution}, then $m=m(z)$ for the function of \cref{def:qve-the-solution}. -/)
  (proof := /-- The shift is measurable by \cref{lem:qve-shift-measurable}, so \cref{thm:qve-solution-spec} applies. Use \cref{thm:qve-unique}. -/)
  (latexEnv := "lemma")]
theorem IsSolution.eq_solution [IsFiniteKernel κ] (hz : 0 < z.im) (hm : IsSolution κ a z m) :
    m = solution κ a z :=
  hm.unique hz (isSolution_solution κ hm.measurable_shift hz)

/-- The solution has positive imaginary part. -/
-- leanbrowse: supporting = positivity
@[blueprint "lem:qve-solution-im-pos"
  (title := /-- The solution has positive imaginary part -/)
  (statement := /-- If $\kappa$ is a finite kernel, $a$ is measurable and $\operatorname{Im}z>0$ then $\operatorname{Im}m_x(z)>0$ for all $x$, see \cref{def:qve-the-solution}. -/)
  (proof := /-- This is part of \cref{def:qve-solution}, which applies by \cref{thm:qve-solution-spec}. -/)
  (latexEnv := "lemma")]
theorem im_solution_pos [IsFiniteKernel κ] (ha : Measurable a) (hz : 0 < z.im) (x : X) :
    0 < (solution κ a z x).im :=
  (isSolution_solution κ ha hz).im_pos x

/-- The solution is bounded by `1 / Im z`. No hypothesis on the kernel or the shift is needed,
because the solution is `0` if the equation cannot be solved. -/
@[blueprint "cor:qve-solution-norm"
  (title := /-- Bound for the solution -/)
  (statement := /-- If $\operatorname{Im}z>0$ then $|m_x(z)|\le1/\operatorname{Im}z$ for all $x$ and the function of \cref{def:qve-the-solution}. -/)
  (proof := /-- If there is a solution in the sense of \cref{def:qve-solution}, use \cref{prop:qve-solution-norm}. Otherwise $m(z)=0$. -/)
  (latexEnv := "corollary")]
theorem norm_solution_le (hz : 0 < z.im) (x : X) : ‖solution κ a z x‖ ≤ z.im⁻¹ := by
  unfold solution
  split_ifs with h
  · exact h.2.choose_spec.norm_le hz x
  · simp [hz.le]

/-- The solution is a measurable function on `X`, for every kernel, shift and spectral parameter. -/
-- leanbrowse: supporting = measurability
@[blueprint "lem:qve-solution-measurable"
  (title := /-- The solution is measurable -/)
  (statement := /-- For every $z\in\mathbb C$ the function $x\mapsto m_x(z)$ of \cref{def:qve-the-solution} is measurable. -/)
  (proof := /-- It is either a solution in the sense of \cref{def:qve-solution}, which is measurable by definition, or zero. -/)
  (latexEnv := "lemma"), fun_prop]
theorem measurable_solution (κ : Kernel X X) (a : X → ℝ) (z : ℂ) :
    Measurable (solution κ a z) := by
  unfold solution
  split_ifs with h
  · exact h.2.choose_spec.measurable
  · exact measurable_const

/-- The iterates of the fixed point map, started at zero, converge to the solution uniformly on `X`
at a geometric rate that depends only on `Im z` and on a bound for the total masses. -/
@[blueprint "prop:qve-iterates"
  (title := /-- Convergence of the iterates to the solution of the equation -/)
  (statement := /-- Let $a$ be measurable, $\operatorname{Im}z=\eta>0$ and $\kappa_x(X)\le M$ for all $x$. With the map of \cref{def:qve-step} and the function of \cref{def:qve-the-solution}, $|\Phi^{k+1}(0)_x-m_x(z)|\le\frac{2M}{\eta^3}\left(\frac{M}{M+\eta^2}\right)^{k/2}$ for all $k\ge0$ and $x$. -/)
  (proof := /-- Apply \cref{thm:qve-orbits} to the orbit of $0$, see \cref{lem:qve-zero-domain}, and to the constant orbit of the solution in the sense of \cref{def:qve-solution}, see \cref{thm:qve-solution-spec,lem:qve-solution-fixed,lem:qve-solution-domain}. -/)
  (latexEnv := "proposition")]
theorem norm_iterate_step_sub_solution_le [IsFiniteKernel κ] (ha : Measurable a) (hz : 0 < z.im)
    (hM : ∀ x, (κ x).real univ ≤ M) (k : ℕ) (x : X) :
    ‖(step κ a z)^[k + 1] 0 x - solution κ a z x‖ ≤
      2 * M / z.im ^ 3 * √(M / (M + z.im ^ 2)) ^ k := by
  have hm := isSolution_solution κ ha hz
  have h := norm_iterate_step_sub_le ha hz hM (zero_mem_stepDomain hz) (hm.mem_stepDomain hz) k x
  rwa [Function.iterate_fixed hm.step_eq] at h

/-- The iterates of the fixed point map, started at zero, converge to the solution. -/
-- leanbrowse: supporting = convergence of the iterates
@[blueprint "lem:qve-iterates-tendsto"
  (title := /-- Pointwise convergence of the iterates -/)
  (statement := /-- If $\kappa$ is a finite kernel, $a$ is measurable and $\operatorname{Im}z>0$, then $\Phi^{k+1}(0)_x\to m_x(z)$ for every $x$, with the map of \cref{def:qve-step} and the function of \cref{def:qve-the-solution}. -/)
  (proof := /-- Use \cref{prop:qve-iterates} with the bound of \cref{lem:qve-kernel-bound}, and \cref{lem:qve-rate}. -/)
  (latexEnv := "lemma")]
theorem tendsto_iterate_step_solution [IsFiniteKernel κ] (ha : Measurable a) (hz : 0 < z.im)
    (x : X) : Tendsto (fun k ↦ (step κ a z)^[k + 1] 0 x) atTop (𝓝 (solution κ a z x)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (norm_iterate_step_sub_solution_le ha hz κ.measureReal_univ_le_bound · x)
    (tendsto_mul_sqrt_div_pow_atTop_nhds_zero ENNReal.toReal_nonneg hz)

/-- **Reflection symmetry.** The equation with shift `-a` at the reflected point `-conj z` has the
solution `-conj m`, where `m` is the solution with shift `a` at `z`. The identity also holds for
`Im z ≤ 0`, where both sides vanish. -/
@[blueprint "prop:qve-reflection"
  (title := /-- Reflection of the spectral parameter -/)
  (statement := /-- Let $\kappa$ be a finite kernel and $a$ measurable. Write $m^a(z)$ for the function of \cref{def:qve-the-solution} with shift $a$. Then $m^{-a}_x(-\bar z)=-\overline{m^a_x(z)}$ for all $z\in\mathbb C$ and $x$. -/)
  (proof := /-- If $\operatorname{Im}z\le0$ both sides vanish by \cref{lem:qve-solution-junk}. Otherwise take conjugates and signs in the equation of \cref{thm:qve-solution-spec}: the right side solves the equation of \cref{def:qve-solution} with shift $-a$ at $-\bar z$. Conclude with \cref{lem:qve-solution-eq}. -/)
  (latexEnv := "proposition")]
theorem solution_neg_conj [IsFiniteKernel κ] (ha : Measurable a) (z : ℂ) (x : X) :
    solution κ (-a) (-conj z) x = -conj (solution κ a z x) := by
  rcases le_or_gt z.im 0 with hz | hz
  · rw [solution_of_im_nonpos hz, solution_of_im_nonpos (by simpa using hz)]
    simp
  have hm := isSolution_solution κ ha hz
  have h : IsSolution κ (-a) (-conj z) fun x ↦ -conj (solution κ a z x) := by
    refine ⟨(Complex.continuous_conj.measurable.comp hm.measurable).neg, ?_, ?_, fun x ↦ ?_⟩
    · obtain ⟨C, hC⟩ := hm.bounded
      exact ⟨C, fun x ↦ by simpa using hC x⟩
    · simpa using hm.im_pos
    · rw [integral_neg, integral_conj]
      have := congrArg (fun w ↦ -conj w) (hm.neg_inv_eq x)
      simp only [map_neg, map_inv₀, map_add, Complex.conj_ofReal] at this
      simp only [inv_neg, Pi.neg_apply, Complex.ofReal_neg]
      rw [this]
      ring
  exact (congrFun (h.eq_solution (by simpa using hz)) x).symm

/-- For the equation without shift, the solution satisfies `m (-conj z) = -conj (m z)`. -/
-- leanbrowse: supporting = symmetry without a shift
@[blueprint "cor:qve-symmetry"
  (title := /-- Symmetry without shift -/)
  (statement := /-- Let $\kappa$ be a finite kernel and $a=0$. Then $m_x(-\bar z)=-\overline{m_x(z)}$ for all $z\in\mathbb C$ and $x$, with the function of \cref{def:qve-the-solution}. -/)
  (proof := /-- This is \cref{prop:qve-reflection} for $a=0$. -/)
  (latexEnv := "corollary")]
theorem solution_zero_neg_conj [IsFiniteKernel κ] (z : ℂ) (x : X) :
    solution κ 0 (-conj z) x = -conj (solution κ 0 z x) := by
  simpa using solution_neg_conj (κ := κ) (a := 0) measurable_const z x

/-- One step of the fixed point map moves a perturbed solution by at most `‖d‖ / Im z ^ 2`. -/
@[blueprint "lem:qve-step-perturbed"
  (title := /-- One step from an approximate solution -/)
  (statement := /-- Let $\operatorname{Im}z=\eta>0$ and let $g$ solve the perturbed equation of \cref{def:qve-perturbed} with the error $d$, with $\operatorname{Im}g\ge0$ and $|g|\le1/\eta$. Then the map of \cref{def:qve-step} satisfies $|\Phi(g)_x-g_x|\le|d_x|/\eta^2$ for all $x$. -/)
  (proof := /-- $\Phi(g)-g=-\Phi(g)\,g\,d$, and $|\Phi(g)|\le1/\eta$ by \cref{lem:qve-step-norm}. -/)
  (latexEnv := "lemma")]
theorem IsPerturbedSolution.norm_step_sub_le {d g : X → ℂ} (h : IsPerturbedSolution κ a z d g)
    (hz : 0 < z.im) (hg0 : ∀ x, 0 ≤ (g x).im) (hg1 : ∀ x, ‖g x‖ ≤ z.im⁻¹) (x : X) :
    ‖step κ a z g x - g x‖ ≤ z.im⁻¹ * z.im⁻¹ * ‖d x‖ := by
  have hw : z + a x + ∫ y, g y ∂κ x ≠ 0 := fun h0 ↦ by
    have := im_le_im_add_integral (z := z) (κ := κ) (a := a) hg0 x
    rw [h0, Complex.zero_im] at this
    exact hz.not_ge this
  have hgx := h.ne_zero x
  have hd : d x = -(g x)⁻¹ - (z + a x + ∫ y, g y ∂κ x) := by rw [h.neg_inv_eq x]; ring
  have he : step κ a z g x - g x = -(step κ a z g x * g x * d x) := by
    rw [hd, step]
    field_simp
  rw [he, norm_neg, norm_mul, norm_mul]
  gcongr
  exacts [norm_step_le hz hg0 x, hg1 x]

end QVE

end

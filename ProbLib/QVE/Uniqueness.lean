/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.HyperbolicGap
public import ProbLib.QVE.Defs

import Architect
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Kernel.MeasurableIntegral
import ProbLib.Probability.Kernel.Bound

/-!
# Uniqueness for the quadratic vector equation

A solution of the quadratic vector equation at a point `z` of the upper half-plane is a fixed point
of the map `Φ u = -(z + a + κ u)⁻¹`. This map sends the functions with values in the closed upper
half-disc of radius `1 / Im z` into themselves, and it contracts the hyperbolic gap. Hence two
orbits approach each other at a geometric rate that depends only on a bound for the total masses of
the kernel and on `Im z`. Uniqueness follows at once. No symmetry of the kernel is assumed, and the
shift `a` need not be bounded.

## Main definitions

* `QVE.step`: the map `Φ`.
* `QVE.stepDomain`: the functions with values in the closed upper half-disc of radius `1 / Im z`.

## Main statements

* `QVE.IsSolution.norm_le`: a solution is bounded by `1 / Im z`.
* `QVE.IsSolution.im_eq`: the imaginary part of the equation.
* `QVE.norm_iterate_step_sub_le`: two orbits of `Φ` approach each other geometrically.
* `QVE.IsSolution.unique`: there is at most one solution.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019]

## Tags

quadratic vector equation, Dyson equation, hyperbolic contraction
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace QVE

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} {a : X → ℝ} {z : ℂ} {u v m m' : X → ℂ}
  {M d : ℝ}

/-- The fixed point map `Φ u = -(z + a + κ u)⁻¹` of the quadratic vector equation. If `u` is not
integrable with respect to `κ x`, the integral is `0`, and the inverse of `0` is `0`. -/
@[blueprint "def:qve-step"
  (title := /-- Fixed point map -/)
  (statement := /-- For $u\colon X\to\mathbb C$ set $\Phi(u)_x=-\left(z+a_x+\int u_y\,\kappa_x(dy)\right)^{-1}$. -/)]
noncomputable def step (κ : Kernel X X) (a : X → ℝ) (z : ℂ) (u : X → ℂ) (x : X) : ℂ :=
  -(z + a x + ∫ y, u y ∂κ x)⁻¹

/-- The measurable functions with values in the closed upper half-disc of radius `1 / Im z`. If
`Im z < 0` and `X` is nonempty, there are none. -/
@[blueprint "def:qve-step-domain"
  (title := /-- Domain of the fixed point map -/)
  (statement := /-- Let $\mathcal D_z$ be the set of measurable $u\colon X\to\mathbb C$ with $\operatorname{Im}u_x\ge0$ and $|u_x|\le1/\operatorname{Im}z$ for every $x$. -/)]
def stepDomain (X : Type*) [MeasurableSpace X] (z : ℂ) : Set (X → ℂ) :=
  {u | Measurable u ∧ ∀ x, 0 ≤ (u x).im ∧ ‖u x‖ ≤ z.im⁻¹}

/-- The right side of the equation has imaginary part at least `Im z`. -/
-- leanbrowse: supporting = lower bound for the denominator
@[blueprint "lem:qve-im-le"
  (title := /-- Lower bound for the denominator -/)
  (statement := /-- If $\operatorname{Im}u\ge0$ then $\operatorname{Im}\left(z+a_x+\int u_y\,\kappa_x(dy)\right)\ge\operatorname{Im}z$. -/)
  (proof := /-- The shift is real and the integral of $u$ has non-negative imaginary part. If $u$ is not integrable, the integral is zero by convention. -/)
  (latexEnv := "lemma")]
theorem im_le_im_add_integral (hu : ∀ y, 0 ≤ (u y).im) (x : X) :
    z.im ≤ (z + a x + ∫ y, u y ∂κ x).im := by
  have h : 0 ≤ (∫ y, u y ∂κ x).im := by
    by_cases hi : Integrable u (κ x)
    · exact (integral_nonneg fun y ↦ hu y).trans_eq (integral_im hi)
    · simp [integral_undef hi]
  simpa using h

/-- The fixed point map takes values in the open upper half-plane. -/
-- leanbrowse: supporting = positivity
@[blueprint "lem:qve-step-im-pos"
  (title := /-- The fixed point map preserves the half-plane -/)
  (statement := /-- If $\operatorname{Im}z>0$ and $\operatorname{Im}u\ge0$ then $\operatorname{Im}\Phi(u)_x>0$ for the map of \cref{def:qve-step}. -/)
  (proof := /-- By \cref{lem:qve-im-le} the denominator $w$ satisfies $\operatorname{Im}w>0$, and $\operatorname{Im}(-1/w)=\operatorname{Im}w/|w|^2$. -/)
  (latexEnv := "lemma")]
theorem im_step_pos (hz : 0 < z.im) (hu : ∀ y, 0 ≤ (u y).im) (x : X) :
    0 < (step κ a z u x).im := by
  have h := hz.trans_le (im_le_im_add_integral (κ := κ) (a := a) hu x)
  rw [step, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos h (Complex.normSq_pos.mpr fun h0 ↦ by simp [h0] at h)

/-- The fixed point map is bounded by `1 / Im z`. -/
-- leanbrowse: supporting = boundedness
@[blueprint "lem:qve-step-norm"
  (title := /-- The fixed point map is bounded -/)
  (statement := /-- If $\operatorname{Im}z>0$ and $\operatorname{Im}u\ge0$ then $|\Phi(u)_x|\le1/\operatorname{Im}z$ for the map of \cref{def:qve-step}. -/)
  (proof := /-- The modulus of the denominator is at least its imaginary part, which is at least $\operatorname{Im}z$ by \cref{lem:qve-im-le}. -/)
  (latexEnv := "lemma")]
theorem norm_step_le (hz : 0 < z.im) (hu : ∀ y, 0 ≤ (u y).im) (x : X) :
    ‖step κ a z u x‖ ≤ z.im⁻¹ := by
  rw [step, norm_neg, norm_inv]
  exact inv_anti₀ hz ((im_le_im_add_integral hu x).trans (Complex.im_le_norm _))

/-- The fixed point map preserves its domain. -/
-- leanbrowse: supporting = invariant domain
@[blueprint "lem:qve-step-maps"
  (title := /-- Invariant domain -/)
  (statement := /-- If $a$ is measurable and $\operatorname{Im}z>0$, then the map of \cref{def:qve-step} sends the set $\mathcal D_z$ of \cref{def:qve-step-domain} into itself. -/)
  (proof := /-- The integral against a kernel is measurable in $x$. The bounds are \cref{lem:qve-step-im-pos,lem:qve-step-norm}. -/)
  (latexEnv := "lemma")]
theorem mapsTo_step (ha : Measurable a) (hz : 0 < z.im) :
    MapsTo (step κ a z) (stepDomain X z) (stepDomain X z) := by
  intro u hu
  refine ⟨?_, fun x ↦ ⟨(im_step_pos hz (fun y ↦ (hu.2 y).1) x).le,
    norm_step_le hz (fun y ↦ (hu.2 y).1) x⟩⟩
  have h := hu.1.stronglyMeasurable.integral_kernel (κ := κ) |>.measurable
  unfold step
  fun_prop

/-- Solutions are fixed points of the fixed point map. -/
-- leanbrowse: supporting = reformulation
@[blueprint "lem:qve-solution-fixed"
  (title := /-- Solutions are fixed points -/)
  (statement := /-- A solution $m$ in the sense of \cref{def:qve-solution} satisfies $\Phi(m)=m$ for the map of \cref{def:qve-step}. -/)
  (proof := /-- Take the negative inverse of both sides of the equation. -/)
  (latexEnv := "lemma")]
theorem IsSolution.step_eq (hm : IsSolution κ a z m) : step κ a z m = m := by
  ext x
  rw [step, ← hm.neg_inv_eq x, inv_neg, inv_inv, neg_neg]

/-- A solution of the quadratic vector equation is bounded by `1 / Im z`. -/
@[blueprint "prop:qve-solution-norm"
  (title := /-- Trivial bound for the solution -/)
  (statement := /-- If $\operatorname{Im}z>0$, every solution $m$ in the sense of \cref{def:qve-solution} satisfies $|m_x|\le1/\operatorname{Im}z$ for all $x$. -/)
  (proof := /-- By \cref{lem:qve-solution-fixed} the solution is a value of the map of \cref{def:qve-step}, which is bounded by \cref{lem:qve-step-norm}. -/)
  (latexEnv := "proposition")]
theorem IsSolution.norm_le (hz : 0 < z.im) (hm : IsSolution κ a z m) (x : X) :
    ‖m x‖ ≤ z.im⁻¹ := by
  rw [← hm.step_eq]
  exact norm_step_le hz (fun y ↦ (hm.im_pos y).le) x

/-- Solutions belong to the domain of the fixed point map. -/
-- leanbrowse: supporting = domain
@[blueprint "lem:qve-solution-domain"
  (title := /-- Solutions lie in the domain -/)
  (statement := /-- If $\operatorname{Im}z>0$, every solution in the sense of \cref{def:qve-solution} belongs to the set $\mathcal D_z$ of \cref{def:qve-step-domain}. -/)
  (proof := /-- The bound is \cref{prop:qve-solution-norm}. -/)
  (latexEnv := "lemma")]
theorem IsSolution.mem_stepDomain (hz : 0 < z.im) (hm : IsSolution κ a z m) :
    m ∈ stepDomain X z :=
  ⟨hm.measurable, fun x ↦ ⟨(hm.im_pos x).le, hm.norm_le hz x⟩⟩

/-- Functions in the domain are integrable against finite measures. -/
-- leanbrowse: supporting = integrability
@[blueprint "lem:qve-domain-integrable"
  (title := /-- Integrability on the domain of the step map -/)
  (statement := /-- Every $u$ in the set $\mathcal D_z$ of \cref{def:qve-step-domain} is integrable with respect to every finite measure. -/)
  (proof := /-- It is measurable and bounded. -/)
  (latexEnv := "lemma")]
theorem integrable_of_mem_stepDomain {μ : Measure X} [IsFiniteMeasure μ] (hu : u ∈ stepDomain X z) :
    Integrable u μ :=
  Integrable.of_bound hu.1.aestronglyMeasurable z.im⁻¹ (.of_forall fun x ↦ (hu.2 x).2)

/-- The imaginary part of the quadratic vector equation: a linear identity for the imaginary part of
the solution. -/
@[blueprint "lem:qve-im-eq"
  (title := /-- Imaginary part of the equation -/)
  (statement := /-- Let $\kappa$ be a finite kernel. Every solution $m$ in the sense of \cref{def:qve-solution} satisfies $\operatorname{Im}m_x=|m_x|^2\left(\operatorname{Im}z+\int\operatorname{Im}m_y\,\kappa_x(dy)\right)$ for every $x$. -/)
  (proof := /-- This is \cref{lem:qve-perturbed-im} with $d=0$, \cref{lem:qve-solution-perturbed}. -/)
  (latexEnv := "lemma")]
theorem IsSolution.im_eq [IsFiniteKernel κ] (hm : IsSolution κ a z m) (x : X) :
    (m x).im = ‖m x‖ ^ 2 * (z.im + ∫ y, (m y).im ∂κ x) := by
  simpa using hm.isPerturbedSolution.im_eq x

/-- One application of the fixed point map makes the hyperbolic gap finite. -/
@[blueprint "lem:qve-step-gap-initial"
  (title := /-- Initial bound for the gap -/)
  (statement := /-- Let $\operatorname{Im}z>0$, $\kappa_x(X)\le M$ and $u,v\in\mathcal D_z$, see \cref{def:qve-step-domain}. Then the map of \cref{def:qve-step} satisfies $D(\Phi(u)_x,\Phi(v)_x)\le\left(2M/(\operatorname{Im}z)^2\right)^2$ for the gap of \cref{def:hyperbolic-gap}. -/)
  (proof := /-- By \cref{lem:hyperbolic-gap-neg-inv} the gap is that of the denominators. The integrals exist by \cref{lem:qve-domain-integrable}. The difference of the denominators is at most $2M/\operatorname{Im}z$ and their imaginary parts are at least $\operatorname{Im}z$ by \cref{lem:qve-im-le}. -/)
  (latexEnv := "lemma")]
theorem hyperbolicGap_step_le_const [IsFiniteKernel κ] (hz : 0 < z.im)
    (hu : u ∈ stepDomain X z) (hv : v ∈ stepDomain X z) {x : X} (hM : (κ x).real univ ≤ M) :
    Complex.hyperbolicGap (step κ a z u x) (step κ a z v x) ≤ (2 * M / z.im ^ 2) ^ 2 := by
  have hu' := im_le_im_add_integral (z := z) (κ := κ) (a := a) (fun y ↦ (hu.2 y).1) x
  have hv' := im_le_im_add_integral (z := z) (κ := κ) (a := a) (fun y ↦ (hv.2 y).1) x
  have hne : ∀ {w : ℂ}, z.im ≤ w.im → w ≠ 0 := fun h h0 ↦ by
    rw [h0, Complex.zero_im] at h
    exact hz.not_ge h
  rw [step, step, Complex.hyperbolicGap_neg_inv (hne hu') (hne hv'), Complex.hyperbolicGap,
    add_sub_add_left_eq_sub, ← integral_sub (integrable_of_mem_stepDomain hu)
      (integrable_of_mem_stepDomain hv)]
  have hn : ‖∫ y, (u y - v y) ∂κ x‖ ≤ 2 * z.im⁻¹ * M := by
    refine (norm_integral_le_of_norm_le_const (C := 2 * z.im⁻¹) (.of_forall fun y ↦ ?_)).trans
      (mul_le_mul_of_nonneg_left hM (by positivity))
    exact (norm_sub_le _ _).trans ((add_le_add (hu.2 y).2 (hv.2 y).2).trans_eq (two_mul _).symm)
  refine (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hn 2) (mul_pos hz hz)
    (mul_le_mul hu' hv' hz.le (hz.le.trans hu'))).trans_eq ?_
  field_simp

/-- The fixed point map contracts the hyperbolic gap by a factor that depends only on `Im z` and on
a bound for the total mass of the kernel. -/
@[blueprint "prop:qve-step-contraction"
  (title := /-- The fixed point map is a contraction -/)
  (statement := /-- Let $\operatorname{Im}z>0$, $\kappa_x(X)\le M$, and let $u,v\in\mathcal D_z$, see \cref{def:qve-step-domain}, have positive imaginary parts and $D(u_y,v_y)\le d$ for all $y$. Then the map of \cref{def:qve-step} satisfies $D(\Phi(u)_x,\Phi(v)_x)\le\frac{M}{M+(\operatorname{Im}z)^2}\,d$ for the gap of \cref{def:hyperbolic-gap}. -/)
  (proof := /-- By \cref{lem:hyperbolic-gap-neg-inv} the gap is that of the denominators, which do not vanish by \cref{lem:qve-im-le}. The functions are integrable by \cref{lem:qve-domain-integrable}. Apply \cref{prop:hyperbolic-gap-add-integral} with the shift $z+a_x$ and $B=M/\operatorname{Im}z$. -/)
  (latexEnv := "proposition")]
theorem hyperbolicGap_step_le [IsFiniteKernel κ] (hz : 0 < z.im)
    (hu : u ∈ stepDomain X z) (hv : v ∈ stepDomain X z) (hu0 : ∀ y, 0 < (u y).im)
    (hv0 : ∀ y, 0 < (v y).im) (hd : 0 ≤ d) (h : ∀ y, Complex.hyperbolicGap (u y) (v y) ≤ d)
    {x : X} (hM : (κ x).real univ ≤ M) :
    Complex.hyperbolicGap (step κ a z u x) (step κ a z v x) ≤ M / (M + z.im ^ 2) * d := by
  have hu' := im_le_im_add_integral (z := z) (κ := κ) (a := a) (fun y ↦ (hu.2 y).1) x
  have hv' := im_le_im_add_integral (z := z) (κ := κ) (a := a) (fun y ↦ (hv.2 y).1) x
  have hne : ∀ {w : ℂ}, z.im ≤ w.im → w ≠ 0 := fun h h0 ↦ by
    rw [h0, Complex.zero_im] at h
    exact hz.not_ge h
  have hB : ∫ y, (u y).im ∂κ x ≤ z.im⁻¹ * M := by
    refine (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le_const (C := z.im⁻¹)
      (.of_forall fun y ↦ ?_)).trans (mul_le_mul_of_nonneg_left hM (by positivity)))
    exact (Complex.abs_im_le_norm _).trans (hu.2 y).2
  have him : (z + a x).im = z.im := by simp
  rw [step, step, Complex.hyperbolicGap_neg_inv (hne hu') (hne hv')]
  refine (hyperbolicGap_add_integral_le (integrable_of_mem_stepDomain hu)
    (integrable_of_mem_stepDomain hv) hd (by rwa [him]) (.of_forall hu0) (.of_forall hv0)
    (.of_forall h) hB).trans_eq ?_
  have : 0 ≤ M := measureReal_nonneg.trans hM
  rw [him]
  field_simp

/-- **Geometric convergence of orbits.** Two orbits of the fixed point map approach each other
uniformly at a geometric rate that depends only on `Im z` and on a bound for the total masses. -/
@[blueprint "thm:qve-orbits"
  (title := /-- Orbits of the fixed point map -/)
  (statement := /-- Let $a$ be measurable, $\operatorname{Im}z=\eta>0$ and $\kappa_x(X)\le M$ for all $x$. For $u,v$ in the set $\mathcal D_z$ of \cref{def:qve-step-domain}, all $k\ge0$ and all $x$, the map of \cref{def:qve-step} satisfies $\left|\Phi^{k+1}(u)_x-\Phi^{k+1}(v)_x\right|\le\frac{2M}{\eta^3}\left(\frac{M}{M+\eta^2}\right)^{k/2}$. -/)
  (proof := /-- By induction on $k$, \cref{lem:qve-step-gap-initial,prop:qve-step-contraction} bound the gap of \cref{def:hyperbolic-gap} between the two iterates by $(2M/\eta^2)^2(M/(M+\eta^2))^k$. All iterates lie in $\mathcal D_z$ by \cref{lem:qve-step-maps}, so their imaginary parts are at most $1/\eta$. They are positive by \cref{lem:qve-step-im-pos}, and \cref{lem:hyperbolic-gap-le-iff} turns the bound for the gap into one for the distance. -/)
  (latexEnv := "theorem")]
theorem norm_iterate_step_sub_le [IsFiniteKernel κ] (ha : Measurable a) (hz : 0 < z.im)
    (hM : ∀ x, (κ x).real univ ≤ M) (hu : u ∈ stepDomain X z) (hv : v ∈ stepDomain X z) (k : ℕ)
    (x : X) :
    ‖(step κ a z)^[k + 1] u x - (step κ a z)^[k + 1] v x‖ ≤
      2 * M / z.im ^ 3 * √(M / (M + z.im ^ 2)) ^ k := by
  have hM0 : 0 ≤ M := measureReal_nonneg.trans (hM x)
  have hmem : ∀ {w}, w ∈ stepDomain X z → ∀ n, (step κ a z)^[n] w ∈ stepDomain X z :=
    fun hw n ↦ (mapsTo_step ha hz).iterate n hw
  have hpos : ∀ {w}, w ∈ stepDomain X z → ∀ n y, 0 < ((step κ a z)^[n + 1] w y).im := by
    intro w hw n y
    rw [Function.iterate_succ_apply']
    exact im_step_pos hz (fun y ↦ ((hmem hw n).2 y).1) y
  have hgap : ∀ y, Complex.hyperbolicGap ((step κ a z)^[k + 1] u y) ((step κ a z)^[k + 1] v y) ≤
      (2 * M / z.im ^ 2) ^ 2 * (M / (M + z.im ^ 2)) ^ k := by
    induction k with
    | zero => simpa using fun y ↦ hyperbolicGap_step_le_const hz hu hv (hM y)
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply' _ (k + 1), Function.iterate_succ_apply' _ (k + 1)]
      refine (hyperbolicGap_step_le hz (hmem hu _) (hmem hv _) (hpos hu k) (hpos hv k)
        (by positivity) ih (hM y)).trans_eq (by ring)
  have hsq := (Complex.hyperbolicGap_le_iff (hpos hu k x) (hpos hv k x)).mp (hgap x)
  refine le_of_sq_le_sq ?_ (by positivity)
  have him : ∀ {w}, w ∈ stepDomain X z → ((step κ a z)^[k + 1] w x).im ≤ z.im⁻¹ := fun hw ↦
    (Complex.im_le_norm _).trans ((hmem hw (k + 1)).2 x).2
  calc _ ≤ (2 * M / z.im ^ 2) ^ 2 * (M / (M + z.im ^ 2)) ^ k * (z.im⁻¹ * z.im⁻¹) := by
        refine hsq.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact mul_le_mul (him hu) (him hv) (hpos hv k x).le (by positivity)
    _ = _ := by
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by positivity)]
        field_simp

/-- The rate of `QVE.norm_iterate_step_sub_le` tends to zero. -/
-- leanbrowse: supporting = geometric rate
@[blueprint "lem:qve-rate"
  (title := /-- The rate tends to zero -/)
  (statement := /-- For $M\ge0$ and $\eta>0$, $\frac{2M}{\eta^3}\left(\frac{M}{M+\eta^2}\right)^{k/2}\to0$ as $k\to\infty$. -/)
  (proof := /-- The ratio is smaller than one. -/)
  (latexEnv := "lemma")]
theorem tendsto_mul_sqrt_div_pow_atTop_nhds_zero (hM : 0 ≤ M) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k : ℕ ↦ 2 * M / η ^ 3 * √(M / (M + η ^ 2)) ^ k) atTop (𝓝 0) := by
  have h : √(M / (M + η ^ 2)) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
    exact lt_add_of_pos_right _ (by positivity)
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) h).const_mul
    (2 * M / η ^ 3)

/-- If the quadratic vector equation has a solution, the shift is measurable. -/
-- leanbrowse: supporting = measurability
@[blueprint "lem:qve-shift-measurable"
  (title := /-- The shift is measurable -/)
  (statement := /-- If the quadratic vector equation of \cref{def:qve-solution} has a solution, then $a$ is measurable. -/)
  (proof := /-- The equation expresses $a$ through measurable functions. -/)
  (latexEnv := "lemma")]
theorem IsSolution.measurable_shift (hm : IsSolution κ a z m) : Measurable a := by
  have h := hm.measurable.stronglyMeasurable.integral_kernel (κ := κ) |>.measurable
  have e : a = fun x ↦ (-(m x)⁻¹ - z - ∫ y, m y ∂κ x).re := by
    ext x
    rw [hm.neg_inv_eq x]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    ring
  have hm' := hm.measurable
  rw [e]
  fun_prop

/-- **Uniqueness for the quadratic vector equation.** For a finite kernel, an arbitrary shift and a
spectral parameter in the upper half-plane there is at most one solution. -/
@[blueprint "thm:qve-unique"
  (title := /-- Uniqueness of the solution of the quadratic vector equation -/)
  (statement := /-- Let $\kappa$ be a finite kernel, $a\colon X\to\mathbb R$ and $\operatorname{Im}z>0$. Two solutions of the quadratic vector equation in the sense of \cref{def:qve-solution} are equal. -/)
  (proof := /-- The shift is measurable by \cref{lem:qve-shift-measurable}. Both solutions are fixed points of the map of \cref{def:qve-step} by \cref{lem:qve-solution-fixed} and lie in $\mathcal D_z$ by \cref{lem:qve-solution-domain}. By \cref{thm:qve-orbits,lem:qve-kernel-bound} their distance is at most a sequence that tends to zero by \cref{lem:qve-rate}. -/)
  (latexEnv := "theorem")]
theorem IsSolution.unique [IsFiniteKernel κ] (hz : 0 < z.im)
    (hm : IsSolution κ a z m) (hm' : IsSolution κ a z m') : m = m' := by
  ext x
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto'
    (tendsto_mul_sqrt_div_pow_atTop_nhds_zero (M := κ.bound.toReal) ENNReal.toReal_nonneg hz)
    fun k ↦ ?_))
  have h := norm_iterate_step_sub_le hm.measurable_shift hz κ.measureReal_univ_le_bound
    (hm.mem_stepDomain hz) (hm'.mem_stepDomain hz) k x
  rwa [Function.iterate_fixed hm.step_eq, Function.iterate_fixed hm'.step_eq] at h

end QVE

end

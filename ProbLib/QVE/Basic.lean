/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Kernel.Invariance
public import ProbLib.QVE.Existence
public import ProbLib.QVE.Uniqueness

import Architect
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Kernel.MeasurableIntegral
import ProbLib.Analysis.CauchySchwarz
import ProbLib.Probability.Kernel.Bound
import ProbLib.Probability.Kernel.Reversible

/-!
# Basic theory of the quadratic vector equation

This file collects the basic theory of the quadratic vector equation for a finite kernel `κ` on an
arbitrary measurable space and a measurable shift `a`: import it to use existence, uniqueness,
analyticity and the generated measures. It adds two results that need more structure: a bound in
`L²(π)` when `κ` is reversible with respect to `π`, and the reduction to a scalar quadratic
equation when all total masses are equal.

## Main statements

In the imported files:

* `QVE.IsSolution.unique`, `QVE.existsUnique_isSolution`, `QVE.isSolution_solution`: uniqueness and
  existence.
* `QVE.norm_solution_le`: the solution is bounded by `1 / Im z`.
* `QVE.differentiableOn_solution`, `QVE.measurable_uncurry_solution`: dependence on `z`.
* `QVE.resolventTransform_spectralMeasure`, `QVE.spectralMeasure_compl_Icc`: the generated measures.

In this file:

* `QVE.eLpNorm_add_mul_solution_le`, `QVE.eLpNorm_solution_zero_le`: the bound in `L²`.
* `QVE.solution_quadratic_of_const_mass`, `QVE.norm_solution_le_of_const_mass`: a scalar equation and the
  bound `1 / √s` for equal total masses `s`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019]

## Tags

quadratic vector equation, Dyson equation, reversible kernel, semicircle law
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace QVE

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} {a : X → ℝ} {z : ℂ} {m : X → ℂ}

/-- The quadratic term of the equation has norm at most one in `L²(π)`, if the kernel is reversible
with respect to the probability measure `π`. -/
@[blueprint "lem:qve-saturation-l2"
  (title := /-- The quadratic term in the mean square -/)
  (statement := /-- Let $\kappa$ be a finite kernel that is reversible with respect to a probability measure $\pi$, and let $\operatorname{Im}z>0$. Every solution $m$ in the sense of \cref{def:qve-solution} satisfies $\int|m_x|^2\left|\int m\,d\kappa_x\right|^2\pi(dx)\le1$. -/)
  (proof := /-- Let $v=\operatorname{Im}m$ and $w=|m|^2/v$. By \cref{lem:qve-im-eq}, $|m_x|^2\int v\,d\kappa_x\le v_x$, and $w\le1/\operatorname{Im}z$. The function $v$ is bounded by \cref{prop:qve-solution-norm}, and the total masses by \cref{lem:qve-kernel-bound}, so all integrals exist. Since $|m|^2=vw$, \cref{lem:integral-sq-le-mul} gives $|m_x|^2|\int m\,d\kappa_x|^2\le v_x\int w\,d\kappa_x$. By \cref{lem:reversible-integral} the integral of the right side is $\int w_x\int v\,d\kappa_x\,\pi(dx)$, and the integrand is at most one. -/)
  (latexEnv := "lemma")]
theorem IsSolution.integral_norm_sq_mul_le [IsFiniteKernel κ] {π : Measure X}
    [IsProbabilityMeasure π] (hκ : κ.IsReversible π) (hz : 0 < z.im) (hm : IsSolution κ a z m) :
    ∫ x, ‖m x * ∫ y, m y ∂κ x‖ ^ 2 ∂π ≤ 1 := by
  have hmm := hm.measurable
  set v : X → ℝ := fun x ↦ (m x).im with hv
  set w : X → ℝ := fun x ↦ ‖m x‖ ^ 2 / (m x).im with hw
  have hvm : Measurable v := by fun_prop
  have hwm : Measurable w := by fun_prop
  have hv0 : ∀ x, 0 < v x := hm.im_pos
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ div_nonneg (sq_nonneg _) (hv0 x).le
  have hvb : ∀ x, ‖v x‖ ≤ z.im⁻¹ := fun x ↦ (Complex.abs_im_le_norm _).trans (hm.norm_le hz x)
  have hle : ∀ x, ‖m x‖ ^ 2 * (z.im + ∫ y, v y ∂κ x) = v x := fun x ↦ (hm.im_eq x).symm
  have hκv : ∀ x, 0 ≤ ∫ y, v y ∂κ x := fun x ↦ integral_nonneg fun y ↦ (hv0 y).le
  have hwb : ∀ x, ‖w x‖ ≤ z.im⁻¹ := fun x ↦ by
    rw [Real.norm_of_nonneg (hw0 x), div_le_iff₀ (hv0 x), ← div_eq_inv_mul, le_div_iff₀ hz]
    nlinarith [hle x, mul_nonneg (sq_nonneg ‖m x‖) (hκv x)]
  have hvi : ∀ x, Integrable v (κ x) := fun x ↦
    .of_bound hvm.aestronglyMeasurable _ (.of_forall hvb)
  have hwi : ∀ x, Integrable w (κ x) := fun x ↦
    .of_bound hwm.aestronglyMeasurable _ (.of_forall hwb)
  have hpt : ∀ x, ‖m x * ∫ y, m y ∂κ x‖ ^ 2 ≤ v x * ∫ y, w y ∂κ x := fun x ↦ by
    have hCS := norm_integral_sq_le_of_sq_le_mul (f := m) (hvi x) (hwi x)
      (.of_forall fun y ↦ (hv0 y).le) (.of_forall hw0)
      (.of_forall fun y ↦ (mul_div_cancel₀ _ (hv0 y).ne').ge)
    have hκw : 0 ≤ ∫ y, w y ∂κ x := integral_nonneg hw0
    rw [norm_mul, mul_pow]
    calc _ ≤ ‖m x‖ ^ 2 * ((∫ y, v y ∂κ x) * ∫ y, w y ∂κ x) := by gcongr
      _ = (‖m x‖ ^ 2 * ∫ y, v y ∂κ x) * ∫ y, w y ∂κ x := (mul_assoc _ _ _).symm
      _ ≤ v x * ∫ y, w y ∂κ x := by
        gcongr
        nlinarith [hle x, mul_nonneg (sq_nonneg ‖m x‖) hz.le]
  have hsymm : ∫ x, v x * ∫ y, w y ∂κ x ∂π = ∫ x, w x * ∫ y, v y ∂κ x ∂π :=
    hκ.integral_mul hvm hwm hvb hwb
  have hκwm : Measurable fun x ↦ ∫ y, w y ∂κ x :=
    (hwm.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hκwb : ∀ x, ‖∫ y, w y ∂κ x‖ ≤ z.im⁻¹ * κ.bound.toReal := fun x ↦
    (norm_integral_le_of_norm_le_const (.of_forall hwb)).trans
      (mul_le_mul_of_nonneg_left (κ.measureReal_univ_le_bound x) (by positivity))
  calc _ ≤ ∫ x, v x * ∫ y, w y ∂κ x ∂π := by
        refine integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _) ?_ (.of_forall hpt)
        refine .of_bound (hvm.mul hκwm).aestronglyMeasurable
          (z.im⁻¹ * (z.im⁻¹ * κ.bound.toReal)) (.of_forall fun x ↦ ?_)
        rw [norm_mul]
        exact mul_le_mul (hvb x) (hκwb x) (norm_nonneg _) (by positivity)
    _ = ∫ x, w x * ∫ y, v y ∂κ x ∂π := hsymm
    _ ≤ ∫ _, 1 ∂π := by
        refine integral_mono_of_nonneg (.of_forall fun x ↦ mul_nonneg (hw0 x) (hκv x))
          (integrable_const _) (.of_forall fun x ↦ ?_)
        simp only [hw]
        rw [div_mul_eq_mul_div, div_le_one (hv0 x)]
        nlinarith [hle x, mul_nonneg (sq_nonneg ‖m x‖) hz.le]
    _ = 1 := by simp

/-- **Bound in `L²`.** If the kernel is reversible with respect to the probability measure `π`, then
`(z + a) m` has norm at most `2` in `L²(π)`. The bound does not depend on the kernel or on the
distance of `z` from the real axis. For `Im z ≤ 0` the left side is `0`. -/
@[blueprint "thm:qve-l2"
  (title := /-- Bound in the mean square -/)
  (statement := /-- Let $\kappa$ be a finite kernel that is reversible with respect to a probability measure $\pi$, and let $a$ be measurable. For every $z\in\mathbb C$, $\|(z+a)\,m(z)\|_{L^2(\pi)}\le2$ for the function of \cref{def:qve-the-solution}. -/)
  (proof := /-- If $\operatorname{Im}z\le0$ use \cref{lem:qve-solution-junk}. Otherwise $m(z)$ is a solution in the sense of \cref{def:qve-solution} by \cref{thm:qve-solution-spec}, and the equation gives $(z+a_x)m_x=-1-m_x\int m\,d\kappa_x$. The last term is bounded by \cref{prop:qve-solution-norm,lem:qve-kernel-bound} and has norm at most one by \cref{lem:qve-saturation-l2}. -/)
  (latexEnv := "theorem")]
theorem eLpNorm_add_mul_solution_le [IsFiniteKernel κ] {π : Measure X} [IsProbabilityMeasure π]
    (hκ : κ.IsReversible π) (ha : Measurable a) (z : ℂ) :
    eLpNorm (fun x ↦ (z + a x) * solution κ a z x) 2 π ≤ 2 := by
  rcases le_or_gt z.im 0 with hz | hz
  · simp [solution_of_im_nonpos hz]
  have hm := isSolution_solution κ ha hz
  set m := solution κ a z
  set q : X → ℂ := fun x ↦ m x * ∫ y, m y ∂κ x with hq
  have hqm : Measurable q :=
    hm.measurable.mul (hm.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hqb : ∀ x, ‖q x‖ ≤ z.im⁻¹ * (z.im⁻¹ * κ.bound.toReal) := fun x ↦ by
    rw [norm_mul]
    refine mul_le_mul (hm.norm_le hz x) ?_ (norm_nonneg _) (by positivity)
    exact (norm_integral_le_of_norm_le_const (.of_forall (hm.norm_le hz))).trans
      (mul_le_mul_of_nonneg_left (κ.measureReal_univ_le_bound x) (by positivity))
  have hq2 : eLpNorm q 2 π ≤ 1 := by
    have hL : MemLp q 2 π := .of_bound hqm.aestronglyMeasurable _ (.of_forall hqb)
    rw [hL.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.ofReal_le_one]
    refine Real.rpow_le_one (integral_nonneg fun x ↦ by positivity) ?_ (by positivity)
    simpa [hq] using hm.integral_norm_sq_mul_le hκ hz
  have he : (fun x ↦ (z + a x) * m x) = (fun _ ↦ (-1 : ℂ)) - q := by
    ext x
    have hne : m x ≠ 0 := fun h0 ↦ by simpa [h0] using hm.im_pos x
    have h := congrArg (· * m x) (hm.neg_inv_eq x)
    simp only [neg_mul, inv_mul_cancel₀ hne, add_mul] at h
    simp only [Pi.sub_apply, hq, h]
    ring
  rw [he]
  refine (eLpNorm_sub_le one_le_two).trans ?_
  have h1 : eLpNorm (fun _ : X ↦ (-1 : ℂ)) 2 π = 1 := by
    rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero π)]
    simp
  exact (add_le_add h1.le hq2).trans_eq one_add_one_eq_two

/-- **Bound in `L²` without shift.** If the kernel is reversible with respect to the probability
measure `π`, the solution of the equation without shift has norm at most `2 / ‖z‖` in `L²(π)`. For
`Im z ≤ 0`, in particular for `z = 0`, the left side is `0`. -/
@[blueprint "cor:qve-l2-centered"
  (title := /-- Bound in the mean square without shift -/)
  (statement := /-- Let $\kappa$ be a finite kernel that is reversible with respect to a probability measure $\pi$, and let $a=0$. Then $\|m(z)\|_{L^2(\pi)}\le2/|z|$ for every $z\in\mathbb C$ and the function of \cref{def:qve-the-solution}, where the right side is read as $0$ for $z=0$. -/)
  (proof := /-- Divide the bound of \cref{thm:qve-l2} by $|z|$. For $z=0$ use \cref{lem:qve-solution-junk}. -/)
  (latexEnv := "corollary")]
theorem eLpNorm_solution_zero_le [IsFiniteKernel κ] {π : Measure X} [IsProbabilityMeasure π]
    (hκ : κ.IsReversible π) (z : ℂ) :
    eLpNorm (solution κ 0 z) 2 π ≤ ENNReal.ofReal (2 / ‖z‖) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [solution_of_im_nonpos]
  have h := eLpNorm_add_mul_solution_le (a := 0) hκ measurable_const z
  have he : (fun x ↦ (z + ((0 : X → ℝ) x : ℂ)) * solution κ 0 z x) = z • solution κ 0 z := by
    ext x
    simp
  rw [he, eLpNorm_const_smul, mul_comm] at h
  rw [ENNReal.ofReal_div_of_pos (norm_pos_iff.mpr hz), ENNReal.ofReal_ofNat, ofReal_norm]
  exact (ENNReal.le_div_iff_mul_le (.inl (by simpa using hz)) (.inl eNorm_ne_top)).mpr h

/-- For a finite kernel with the same mass in each row as a one-point kernel, the
zero-shift solutions agree for every spectral parameter. -/
-- leanbrowse: supporting = reduction to one point
@[blueprint "lem:right-edge-constant-solution"
  (title := /-- Reduction to one point -/)
  (statement := /-- Let $\kappa$ and $q$ be finite kernels on $X$ and a singleton respectively. If every row of $\kappa$ has the mass of the unique row of $q$, their zero-shift solutions in \cref{def:qve-the-solution} agree at every index for every $z$. -/)
  (proof := /-- For positive height insert the constant function from \cref{thm:qve-solution-spec} and apply \cref{lem:qve-solution-eq}. Else use \cref{lem:qve-solution-junk}. -/)
  (latexEnv := "lemma")]
theorem solution_eq_of_const_mass [IsFiniteKernel κ] {q : Kernel Unit Unit} [IsFiniteKernel q]
    (hmass : ∀ x, (κ x).real univ = (q ()).real univ) (z : ℂ) (x : X) :
    solution κ 0 z x = solution q 0 z () := by
  rcases le_or_gt z.im 0 with hz | hz
  · simp [solution_of_im_nonpos hz]
  have h := isSolution_solution q (a := 0) measurable_const hz
  let c := solution q 0 z ()
  have hsol : IsSolution κ 0 z fun _ ↦ c :=
    ⟨measurable_const, ⟨‖c‖, fun _ ↦ le_rfl⟩, fun _ ↦ h.im_pos (), fun y ↦ by
      have he := h.neg_inv_eq ()
      rw [show solution q 0 z = fun _ ↦ c from funext fun _ ↦ rfl, integral_const] at he
      simpa only [integral_const, hmass, Pi.zero_apply] using he⟩
  exact congrFun (hsol.eq_solution hz).symm x

/-- If all total masses of the kernel are equal to `s` and there is no shift, the solution satisfies
a scalar quadratic equation. For `s = 1` this is the equation of the Stieltjes transform of the
semicircle law. -/
@[blueprint "prop:qve-constant-mass"
  (title := /-- Equal total masses -/)
  (statement := /-- Let $\kappa$ be a finite kernel with $\kappa_x(X)=s$ for all $x$, let $a=0$ and $\operatorname{Im}z>0$. Then $s\,m_x(z)^2+z\,m_x(z)+1=0$ for all $x$ and the function of \cref{def:qve-the-solution}. -/)
  (proof := /-- Let $c$ be the solution on the space with one point and total mass $s$, see \cref{thm:qve-solution-spec}. Apply \cref{lem:right-edge-constant-solution}. Multiply the equation by $c$. -/)
  (latexEnv := "proposition")]
theorem solution_quadratic_of_const_mass [IsFiniteKernel κ] {s : ℝ}
    (hs : ∀ x, (κ x).real univ = s) (hz : 0 < z.im) (x : X) :
    s * solution κ 0 z x ^ 2 + z * solution κ 0 z x + 1 = 0 := by
  have hs0 : 0 ≤ s := (hs x) ▸ measureReal_nonneg
  let η : Kernel Unit Unit := Kernel.const Unit (ENNReal.ofReal s • Measure.dirac ())
  have hη : IsFiniteMeasure (ENNReal.ofReal s • Measure.dirac ()) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hc := isSolution_solution η (a := 0) measurable_const hz
  set c := solution η 0 z () with hcdef
  have hceq : -c⁻¹ = z + s * c := by
    simpa [η, integral_smul_measure, ENNReal.toReal_ofReal hs0] using hc.neg_inv_eq ()
  have hmass (y) : (κ y).real univ = (η ()).real univ := by
    rw [hs]
    simp [η, measureReal_def, ENNReal.toReal_ofReal hs0]
  rw [solution_eq_of_const_mass hmass]
  have hne : c ≠ 0 := fun h0 ↦ by simpa [← hcdef, h0] using hc.im_pos ()
  have h := congrArg (· * c) hceq
  simp only [neg_mul, inv_mul_cancel₀ hne] at h
  linear_combination -h

/-- **A uniform bound for equal total masses.** If all total masses of the kernel are equal to
`s > 0` and there is no shift, the solution is at most `1 / √s`, for every `z`. For a variance
matrix the total masses are the row sums. -/
@[blueprint "cor:qve-constant-mass-bound"
  (title := /-- Uniform bound for equal total masses -/)
  (statement := /-- Let $\kappa$ be a finite kernel with $\kappa_x(X)=s>0$ for all $x$, and let $a=0$. Then $|m_x(z)|\le s^{-1/2}$ for all $x$, all $z\in\mathbb C$ and the function of \cref{def:qve-the-solution}. -/)
  (proof := /-- For $\operatorname{Im}z\le0$ see \cref{lem:qve-solution-junk}. Otherwise let $c=m_x(z)$. By \cref{prop:qve-constant-mass}, $z+sc=-1/c$. The imaginary parts give $s\operatorname{Im}c\le\operatorname{Im}c/|c|^2$, and $\operatorname{Im}c>0$ by \cref{thm:qve-solution-spec}. -/)
  (latexEnv := "corollary")]
theorem norm_solution_le_of_const_mass [IsFiniteKernel κ] {s : ℝ} (hs0 : 0 < s)
    (hs : ∀ x, (κ x).real univ = s) (z : ℂ) (x : X) : ‖solution κ 0 z x‖ ≤ (√s)⁻¹ := by
  rcases le_or_gt z.im 0 with hz | hz
  · simp [solution_of_im_nonpos hz]
  have h1 := solution_quadratic_of_const_mass hs hz x
  have h2 : 0 < (solution κ 0 z x).im :=
    (isSolution_solution κ (a := 0) measurable_const hz).im_pos x
  set c := solution κ 0 z x
  have h3 : (s * c + z) * Complex.normSq c = -(starRingEnd ℂ) c := by
    rw [← Complex.mul_conj]
    linear_combination (starRingEnd ℂ) c * h1
  have h4 := congrArg Complex.im h3
  rw [Complex.im_mul_ofReal, Complex.add_im, Complex.im_ofReal_mul, Complex.neg_im, Complex.conj_im,
    neg_neg, Complex.normSq_eq_norm_sq] at h4
  have h5 : s * ‖c‖ ^ 2 ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ h2
    nlinarith [mul_nonneg hz.le (sq_nonneg ‖c‖)]
  rw [← Real.sqrt_inv]
  refine Real.le_sqrt_of_sq_le ?_
  rwa [← one_div, le_div_iff₀' hs0]

end QVE

end

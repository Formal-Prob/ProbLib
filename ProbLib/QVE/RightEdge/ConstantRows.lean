/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.RightEdge.Defs

import Architect
import ProbLib.Analysis.Stieltjes.Uniqueness
import ProbLib.QVE.Basic
import ProbLib.QVE.Cubic.Regularity
import ProbLib.QVE.MatrixStability
import ProbLib.QVE.RightEdge.Comparison

/-!
# Constant row sums

Every nonnegative matrix with a common positive row sum gives the same
solution as the one-point kernel of that mass. The scalar quadratic determines
the boundary value inside the semicircle.

## Main statements

* `RandomMatrix.isRightEdge_of_sum_eq` gives the right edge and scale in positive dimension without
  symmetry or a lower bound on the entries.

## Tags

quadratic vector equation, density of states, right edge
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix Topology

namespace RandomMatrix

open Set

variable {v : ℝ} {q : Matrix Unit Unit ℝ}

/-! ### The scalar equation -/

/-- The negative discriminant determines the nonnegative imaginary part. -/
@[blueprint "lem:right-edge-discriminant"
  (title := /-- Scalar discriminant -/)
  (statement := /-- For $v>0$, $x^2<4v$ and $vm^2+xm+1=0$ with $\Im m\ge0$, $2v\Im m=\sqrt{4v-x^2}$. -/)
  (proof := /-- The square of $2vm+x$ is negative real, so the real part vanishes and the imaginary part is the positive square root. -/)
  (latexEnv := "lemma")]
private theorem im_quadratic {x : ℝ} {m : ℂ} (hv : 0 < v) (hx : x ^ 2 < 4 * v)
    (hm : 0 ≤ m.im) (he : v * m ^ 2 + x * m + 1 = 0) :
    2 * v * m.im = √(4 * v - x ^ 2) := by
  let w := (↑(2 * v) : ℂ) * m + x
  have hw : w ^ 2 = ((x ^ 2 - 4 * v : ℝ) : ℂ) := by
    unfold w
    push_cast
    linear_combination 4 * (v : ℂ) * he
  have hr := congrArg Complex.re hw
  have hi := congrArg Complex.im hw
  rw [pow_two, Complex.mul_re, Complex.ofReal_re] at hr
  rw [pow_two, Complex.mul_im, Complex.ofReal_im] at hi
  have hn : w.im ≠ 0 := by
    intro h
    rw [h] at hr
    nlinarith [sq_nonneg w.re]
  have hz : w.re = 0 := (mul_eq_zero.mp (show w.re * w.im = 0 by linarith)).resolve_right hn
  have hsq : w.im ^ 2 = 4 * v - x ^ 2 := by rw [hz] at hr; nlinarith
  have him : w.im = 2 * v * m.im := by simp [w]
  rw [← hsq, him, Real.sqrt_sq (by positivity)]

/-- The boundary solution on one point obeys the scalar quadratic. -/
@[blueprint "lem:right-edge-scalar"
  (title := /-- Boundary value on one point -/)
  (statement := /-- Let $q=(v)$ with $v>0$ satisfy \cref{def:matrix-bounded-solution} with $C=p=v,L=1$ and bound $1/\sqrt v$. At $x^2<4v$ the imaginary part is $\sqrt{4v-x^2}/(2v)$. -/)
  (proof := /-- Multiply the equation of \cref{lem:right-edge-boundary} by the solution, then use \cref{lem:right-edge-discriminant}. -/)
  (latexEnv := "lemma")]
private theorem scalar_boundary (hv : 0 < v) (hq : q () () = v)
    (hs : IsVarianceProfileWithBoundedSolution q v v 1 (√v)⁻¹) {x : ℝ} (hx : x ^ 2 < 4 * v) :
    (QVE.extendedSolution q.toKernel 0 x ()).im = √(4 * v - x ^ 2) / (2 * v) := by
  have hm := hs.isBoundedSolution_extendedSolution x
  have he : -(QVE.extendedSolution q.toKernel 0 x ())⁻¹ =
      (x : ℂ) + v * QVE.extendedSolution q.toKernel 0 x () := by
    simpa [Matrix.integral_toKernel hs.nonneg, Complex.real_smul, hq] using hm.neg_inv_eq ()
  rw [eq_div_iff (by positivity), mul_comm]
  refine im_quadratic hv hx (hm.im_nonneg ()) ?_
  have h := congrArg (· * QVE.extendedSolution q.toKernel 0 x ()) he
  rw [neg_mul, inv_mul_cancel₀ (hm.ne_zero ())] at h
  linear_combination -h

/-- The one-point density has the semicircle edge and scale. -/
@[blueprint "lem:right-edge-one-point"
  (title := /-- One-point right edge -/)
  (statement := /-- For $q=(v)$ with $v>0$, the edge of \cref{def:right-edge} is $2\sqrt v$ with scale $1/\sqrt v$. -/)
  (proof := /-- The uniform bound is \cref{cor:qve-constant-mass-bound}. By \cref{lem:right-edge-scalar} the density is positive immediately to the left of $2\sqrt v$, so use \cref{prop:density-of-states-support,lem:matrix-global-profile,lem:profile-finite,lem:matrix-kernel-mass,lem:matrix-density-of-states-support}. Divide the formula by $\sqrt x$ and take the limit. -/)
  (latexEnv := "lemma")]
private theorem isRightEdge_unit (hv : 0 < v) (hq : q () () = v) :
    IsRightEdge q (2 * √v) (√v)⁻¹ := by
  have hn : ∀ i j, 0 ≤ q i j := by simpa [hq] using hv.le
  have hrow (i) : ∑ j, q i j = v := by simp [hq]
  have hs : IsVarianceProfileWithBoundedSolution q v v 1 (√v)⁻¹ :=
    ⟨⟨hn, by simp [IsFlat, hq], ⟨hv, one_ne_zero, by simp [hq]⟩, by simp⟩, fun z _ ↦
      QVE.norm_solution_le_of_const_mass hv
        (fun i ↦ (Matrix.measureReal_toKernel_univ hn i).trans (hrow i)) z⟩
  have hnear : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x < 4 * √v :=
    (show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity : 0 < 4 * √v)))
  have hroot (x : ℝ) : 4 * v - (2 * √v - x) ^ 2 = x * (4 * √v - x) := by
    linear_combination -4 * Real.sq_sqrt hv.le
  have hformula (x : ℝ) (hx : 0 < x ∧ x < 4 * √v) :
      (∫ i, (QVE.extendedSolution q.toKernel 0 (2 * √v - x : ℝ) i).im ∂uniformOn univ) =
        √x * √(4 * √v - x) / (2 * v) := by
    have hpos := mul_pos hx.1 (sub_pos.2 hx.2)
    rw [integral_unique, probReal_univ, one_smul]
    change (QVE.extendedSolution q.toKernel 0 (2 * √v - x : ℝ) ()).im = _
    rw [scalar_boundary hv hq hs (by linarith [hroot x]), hroot, Real.sqrt_mul hx.1.le]
  have ht : Tendsto (fun x : ℝ ↦ 2 * √v - x) (𝓝[>] 0) (𝓝 (2 * √v)) := by
    simpa using (tendsto_const_nhds (x := 2 * √v)).sub
      (show Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  refine ⟨⟨?_, fun _ hy ↦ (Measure.support_subset_of_isClosed isClosed_Icc
    (mem_ae_iff.2 (densityOfStates_compl_Icc_of_sum_le hn (fun i ↦ (hrow i).le))) hy).2⟩,
    by positivity, ?_⟩
  · have hc := QVE.support_densityOfStates_eq_closure hs.hasBoundedSolution_profile
    rw [QVE.profileKernel_uniformOn] at hc
    unfold densityOfStates
    rw [hc]
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [hnear] with x hx
    simp only [hformula x hx]
    have := hx.1
    have := sub_pos.2 hx.2
    positivity
  · have hc : Continuous fun x : ℝ ↦ √(4 * √v - x) / (2 * v) := by fun_prop
    have hlim : √(4 * √v - 0) / (2 * v) = (√v)⁻¹ ^ (3 / 2 : ℝ) := by
      rw [sub_zero, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (√v),
        Real.inv_rpow (by positivity), show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
        Real.rpow_add_one (by positivity)]
      rw [show √(4 : ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
      rw [← Real.sqrt_eq_rpow]
      field_simp
      rw [Real.sq_sqrt (by positivity), Real.mul_self_sqrt hv.le]
    rw [← hlim]
    refine ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hnear] with x hx
    rw [QVE.densityAt, mul_inv_cancel_left₀ Real.pi_ne_zero, hformula x hx]
    have := hx.1
    field_simp

/-! ### Reduction to one point -/

variable {n : Type*} [Fintype n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
  {s : Matrix n n ℝ}

/-- A common positive row sum gives the semicircle edge. Symmetry is unnecessary. -/
@[blueprint "thm:right-edge-constant-rows"
  (title := /-- Edge and scale for constant row sums -/)
  (statement := /-- For any nonempty nonnegative matrix with constant row sum $v>0$, the pair $(2\sqrt v,1/\sqrt v)$ is a right edge in the sense of \cref{def:right-edge}. -/)
  (proof := /-- By \cref{lem:matrix-kernel-mass,lem:right-edge-constant-solution} every component equals the one-point solution. The measures agree by \cref{thm:density-of-states-transform,cor:stieltjes-unique}, and the extensions agree by \cref{def:qve-extended-solution}. Apply \cref{lem:right-edge-one-point}. -/)
  (latexEnv := "theorem")]
theorem isRightEdge_of_sum_eq [Nonempty n] (hv : 0 < v) (hn : ∀ i j, 0 ≤ s i j)
    (hr : ∀ i, ∑ j, s i j = v) : IsRightEdge s (2 * √v) (√v)⁻¹ := by
  let q : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ v
  have hq : q () () = v := rfl
  have he := isRightEdge_unit hv hq
  have hnq : ∀ i j, 0 ≤ q i j := by simpa [hq] using hv.le
  have hmass (i) : (s.toKernel i).real univ = (q.toKernel ()).real univ := by
    simp [Matrix.measureReal_toKernel_univ hn, Matrix.measureReal_toKernel_univ hnq, hr, hq]
  have hm := QVE.solution_eq_of_const_mass hmass
  have hμ : densityOfStates s = densityOfStates q := by
    refine Measure.ext_of_resolventTransform_eq fun z hz ↦ ?_
    rw [QVE.resolventTransform_densityOfStates measurable_zero _ hz,
      QVE.resolventTransform_densityOfStates measurable_zero _ hz]
    simp only [hm, integral_const, probReal_univ, one_smul, integral_unique]
  have hρ (x : ℝ) : QVE.densityAt s.toKernel 0 (uniformOn univ) x =
      QVE.densityAt q.toKernel 0 (uniformOn univ) x := by
    simp only [QVE.densityAt, QVE.extendedSolution, hm, integral_const, probReal_univ,
      one_smul, integral_unique]
  refine ⟨hμ.symm ▸ he.isGreatest, he.pos, ?_⟩
  simp_rw [hρ]
  exact he.tendsto_densityAt

end RandomMatrix

end

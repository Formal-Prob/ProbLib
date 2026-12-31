/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.LinearAlgebra.TraceNorm
public import ProbLib.RandomMatrix.Model.Covariance

import Architect
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import ProbLib.Analysis.LpNormBound
import ProbLib.LinearAlgebra.HilbertSchmidt
import ProbLib.LinearAlgebra.Resolvent.Measurable
import ProbLib.LinearAlgebra.Resolvent.Perturbation
import ProbLib.LinearAlgebra.Resolvent.PosSemidef
import ProbLib.Probability.Concentration.EfronStein
import ProbLib.Probability.MomentInequality
import ProbLib.RandomMatrix.Model.CovarianceRow

/-!
# The leave-one-out estimate for sample covariance matrices

Let `S = N⁻¹ X* X` be the sample covariance matrix of `N` independent rows `x_i` with the covariance
matrix `Σ`, and let `G = (S - w²)⁻¹` with `Im w > 0`. All points outside `[0, ∞)` are of the form
`w²`, so that the case of a negative spectral parameter is included. This file compares `G` with the
deterministic matrix `(-w²)⁻¹ (1 + a Σ)⁻¹`, where the number `a` solves the scalar self-consistent
equation up to a small error. The solution itself appears in
`ProbLib.RandomMatrix.DeterministicEquivalent.SampleCovariance`.

## Proof

Let `G_i` be the matrix `G` without the row `x_i`, and `q_i = N⁻¹ x_i G_i x_i*`. The Sherman–Morrison
formula gives `x_i G = (1 + q_i)⁻¹ x_i G_i`.

* Removing one row changes `tr (D G)` by a term of order `1 / N` in `L²`. The Efron–Stein inequality
  bounds the variance of `tr (D G)`.
* `q_i` is close to its conditional expectation `N⁻¹ tr (Σ G_i)`, hence to the number
  `g = N⁻¹ E tr (Σ G)`.
* With `a = (-w²)⁻¹ (1 + g)⁻¹` the difference of `G` and `(-w²)⁻¹ (1 + a Σ)⁻¹` is a sum over `i` of
  terms which contain `q_i - g`, or a difference `G - G_i`, or have mean zero.

All constants are powers of one number `κ`, which bounds the parameters of the problem.

## Main statements

* `RandomMatrix.IsSampleMatrix.exists_eLpNorm_trace_mul_greenFunction_sub_le`

## Tags

sample covariance matrix, leave-one-out, resolvent, deterministic equivalent
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace RandomMatrix

variable {Ω m n : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype n] [DecidableEq m]
  [DecidableEq n]

/-! ### Removing one observation -/

section Deterministic

variable {w : ℂ} (Y : Matrix m n ℂ) (i : m)

/-- The Green function of the sample covariance matrix at `w ^ 2`. -/
private noncomputable abbrev green (w : ℂ) (Y : Matrix m n ℂ) : Matrix n n ℂ :=
  greenFunction (sampleCovariance Y) (w ^ 2)

/-- The leave-one-out quadratic form of observation `i`. -/
private noncomputable def quad (w : ℂ) (Y : Matrix m n ℂ) (i : m) : ℂ :=
  (Fintype.card m : ℂ)⁻¹ * (Y i ⬝ᵥ green w (Y.updateRow i 0) *ᵥ star (Y i))

omit [Fintype n] [DecidableEq n] in
private theorem sampleCovariance_eq_updateRow_add : sampleCovariance Y =
    sampleCovariance (Y.updateRow i 0) +
      vecMulVec ((Fintype.card m : ℂ)⁻¹ • star (Y i)) (Y i) := by
  ext j k
  simp only [sampleCovariance, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    conjTranspose_apply, vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul]
  rw [mul_assoc, ← mul_add]
  congr 1
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i), updateRow_self]
  simp only [Pi.zero_apply, mul_zero, zero_add]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun l hl ↦ by rw [updateRow_ne (ne_of_mem_erase hl)]

variable {Y i}

omit [DecidableEq m] in
private theorem isUnit_sampleCovariance (hw : 0 < w.im) (Y : Matrix m n ℂ) :
    IsUnit (sampleCovariance Y - w ^ 2 • (1 : Matrix n n ℂ)) :=
  (posSemidef_sampleCovariance Y).isUnit_sub_sq_smul_one hw

private theorem dotProduct_green_eq :
    Y i ⬝ᵥ green w (Y.updateRow i 0) *ᵥ ((Fintype.card m : ℂ)⁻¹ • star (Y i)) = quad w Y i := by
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul, quad]

private theorem im_le_im_mul_one_add_quad (hw : 0 < w.im) : w.im ≤ (w * (1 + quad w Y i)).im := by
  have h := (posSemidef_sampleCovariance
    (Y.updateRow i 0)).im_mul_dotProduct_greenFunction_sq_nonneg
    hw (star (Y i))
  rw [star_star] at h
  have h1 : (w * (1 + quad w Y i)).im = w.im + (Fintype.card m : ℝ)⁻¹ *
      (w * (Y i ⬝ᵥ green w (Y.updateRow i 0) *ᵥ star (Y i))).im := by
    rw [quad, ← Complex.im_ofReal_mul, ← Complex.add_im]
    congr 1
    push_cast
    ring
  rw [h1]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) h)

private theorem norm_inv_one_add_quad_le (hw : 0 < w.im) :
    ‖(1 + quad w Y i)⁻¹‖ ≤ ‖w‖ * w.im⁻¹ := by
  have h := (im_le_im_mul_one_add_quad (Y := Y) (i := i) hw).trans (Complex.im_le_norm _)
  rw [norm_mul] at h
  have h0 : 0 < ‖1 + quad w Y i‖ := pos_of_mul_pos_right (hw.trans_le h) (norm_nonneg _)
  rw [norm_inv, inv_le_iff_one_le_mul₀ h0, mul_right_comm]
  rwa [← div_eq_mul_inv, one_le_div hw]

/-- Removing one observation changes the Green function by a matrix of rank one. -/
private theorem green_sub_green (hw : 0 < w.im) :
    green w Y - green w (Y.updateRow i 0) = -((1 + quad w Y i)⁻¹ * (Fintype.card m : ℂ)⁻¹) •
      (green w (Y.updateRow i 0) * vecMulVec (star (Y i)) (Y i) * green w (Y.updateRow i 0)) := by
  have h := greenFunction_add_vecMulVec (isUnit_sampleCovariance hw (Y.updateRow i 0))
    (u := (Fintype.card m : ℂ)⁻¹ • star (Y i)) (v := Y i)
    (by rw [← sampleCovariance_eq_updateRow_add]; exact isUnit_sampleCovariance hw Y)
  rw [← sampleCovariance_eq_updateRow_add, dotProduct_green_eq] at h
  rw [green, h, smul_vecMulVec, Matrix.mul_smul, Matrix.smul_mul, smul_smul, neg_smul,
    sub_sub_cancel_left]

/-- The Green function applied to one observation. -/
private theorem vecMul_green (hw : 0 < w.im) :
    Y i ᵥ* green w Y = (1 + quad w Y i)⁻¹ • (Y i ᵥ* green w (Y.updateRow i 0)) := by
  have h0 : 1 + quad w Y i ≠ 0 := fun h ↦ by
    have := im_le_im_mul_one_add_quad (Y := Y) (i := i) hw
    rw [h, mul_zero, Complex.zero_im] at this
    exact this.not_gt hw
  have h := congrArg (Y i ᵥ* ·) (green_sub_green (Y := Y) (i := i) hw)
  simp only [vecMul_sub, vecMul_smul, ← vecMul_vecMul, vecMul_vecMulVec, smul_vecMul,
    smul_smul] at h
  rw [← dotProduct_mulVec, sub_eq_iff_eq_add] at h
  nth_rw 2 [← one_smul ℂ (Y i ᵥ* green w (Y.updateRow i 0))] at h
  rw [h, ← add_smul]
  congr 1
  have h1 := inv_mul_cancel₀ h0
  have h2 : quad w Y i = (Fintype.card m : ℂ)⁻¹ *
    (Y i ⬝ᵥ green w (Y.updateRow i 0) *ᵥ star (Y i)) := rfl
  linear_combination (-1 : ℂ) * h1 + (1 + quad w Y i)⁻¹ * h2

private theorem trace_mul_green_sub (hw : 0 < w.im) (D : Matrix n n ℂ) :
    (D * (green w Y - green w (Y.updateRow i 0))).trace =
      -((1 + quad w Y i)⁻¹ * (Fintype.card m : ℂ)⁻¹) *
        (Y i ⬝ᵥ (green w (Y.updateRow i 0) * D * green w (Y.updateRow i 0)) *ᵥ star (Y i)) := by
  have h := trace_vecMulVec_star_mul (star (Y i)) (star (Y i))
    (green w (Y.updateRow i 0) * D * green w (Y.updateRow i 0))
  rw [star_star] at h
  rw [green_sub_green hw, Matrix.mul_smul, trace_smul, smul_eq_mul, ← h, Matrix.mul_assoc,
    ← Matrix.mul_assoc D, trace_mul_comm]
  simp only [Matrix.mul_assoc]

end Deterministic

/-! ### The estimates -/

section Estimates

omit [MeasurableSpace Ω] in
private theorem eLpNorm_le_ofReal_of_norm_le [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℂ} (hf : Measurable f) {c : ℝ} (h : ∀ ω, ‖f ω‖ ≤ c) :
    eLpNorm f 2 P ≤ ENNReal.ofReal c := by
  simpa using eLpNorm_le_of_ae_bound (p := 2) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall h : ∀ᵐ ω ∂P, _)

private theorem eLpNorm_mul_le_of_norm_le {P : Measure Ω} {f g : Ω → ℂ} (hf : Measurable f)
    (hg : Measurable g) {c a : ℝ} (hc : 0 ≤ c) (h : ∀ ω, ‖f ω‖ ≤ c)
    (hga : eLpNorm g 2 P ≤ ENNReal.ofReal a) :
    eLpNorm (fun ω ↦ f ω * g ω) 2 P ≤ ENNReal.ofReal (c * a) := by
  rw [ENNReal.ofReal_mul hc]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hf.mul hg).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_) 2).trans (mul_le_mul_right hga _)
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (h ω) (norm_nonneg _)

private theorem norm_integral_add_sub_le {P : Measure Ω} {u v t : Ω → ℂ} (hu : Integrable u P)
    (hv : Integrable v P) (ht : Integrable t P) (ht0 : ∫ ω, t ω ∂P = 0) {a b c : ℝ}
    (ha : ‖∫ ω, u ω ∂P‖ ≤ a) (hb : ‖∫ ω, v ω ∂P‖ ≤ b) (hc : a + b ≤ c) :
    Integrable (fun ω ↦ u ω + v ω - t ω) P ∧ ‖∫ ω, (u ω + v ω - t ω) ∂P‖ ≤ c := by
  have huv : Integrable (fun ω ↦ u ω + v ω) P := hu.add hv
  refine ⟨huv.sub ht, ?_⟩
  rw [integral_sub huv ht, integral_add hu hv, ht0, sub_zero]
  exact (norm_add_le_of_le ha hb).trans hc

/-- All parameters are controlled by one constant `κ ≥ 1`. -/
private structure Setup (κ : ℝ) (X : Ω → Matrix m n ℂ) (Sig : Matrix n n ℂ) (P : Measure Ω)
    (w : ℂ) : Prop where
  one_le : 1 ≤ κ
  sample : IsSampleMatrix X Sig κ P
  posSemidef : Sig.PosSemidef
  norm_le : ‖Sig‖ ≤ κ
  card_le : (Fintype.card n : ℝ) ≤ κ * Fintype.card m
  im_pos : 0 < w.im
  inv_im_le : w.im⁻¹ ≤ κ
  norm_w_le : ‖w‖ ≤ κ

variable {κ : ℝ} {X : Ω → Matrix m n ℂ} {Sig : Matrix n n ℂ} {P : Measure Ω} {w : ℂ}

omit [DecidableEq m] in
private theorem Setup.norm_green_le (h : Setup κ X Sig P w) (Y : Matrix m n ℂ) :
    ‖green w Y‖ ≤ κ ^ 2 := by
  refine ((posSemidef_sampleCovariance Y).norm_greenFunction_sq_le h.im_pos).trans ?_
  rw [← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.2 h.im_pos.le) h.inv_im_le 2

private theorem Setup.norm_inv_quad_le (h : Setup κ X Sig P w) (Y : Matrix m n ℂ) (i : m) :
    ‖(1 + quad w Y i)⁻¹‖ ≤ κ ^ 2 := by
  refine (norm_inv_one_add_quad_le h.im_pos).trans ?_
  rw [pow_two]
  exact mul_le_mul h.norm_w_le h.inv_im_le (inv_nonneg.2 h.im_pos.le)
    (zero_le_one.trans h.one_le)

private theorem sqrt_sum_norm_sq_mul_mul_le (A D B : Matrix n n ℂ) :
    √(∑ j, ∑ k, ‖(A * D * B) j k‖ ^ 2) ≤ ‖A‖ * ‖B‖ * √(∑ j, ∑ k, ‖D j k‖ ^ 2) := by
  have h1 := sum_sum_norm_sq_mul_le_right B (A * D)
  have h2 := sum_sum_norm_sq_mul_le_left A D
  rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖A‖ * ‖B‖), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt (h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_))
  ring

omit [DecidableEq m] in
private theorem measurable_green (w : ℂ) : Measurable (green w : Matrix m n ℂ → Matrix n n ℂ) := by
  refine Measurable.greenFunction (measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun k ↦ ?_)
    measurable_const
  simp only [sampleCovariance, Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply,
    RCLike.star_def, smul_eq_mul]
  fun_prop

variable {D : Matrix n n ℂ} {d : ℝ}

omit [DecidableEq m] in
private theorem measurable_green_mul_mul (w : ℂ) (D : Matrix n n ℂ)
    {B : Matrix m n ℂ → Matrix n n ℂ} (hB : Measurable B) :
    Measurable fun Y ↦ green w Y * D * B Y := by
  have h1 := measurable_green (m := m) (n := n) w
  have h2 (j k) : Measurable fun Y : Matrix m n ℂ ↦ green w Y j k := by fun_prop
  have h3 (j k) : Measurable fun Y : Matrix m n ℂ ↦ B Y j k := by fun_prop
  refine measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun k ↦ ?_
  simp only [Matrix.mul_apply]
  fun_prop

private theorem Setup.measurable_form (h : Setup κ X Sig P w) (D : Matrix n n ℂ)
    {B : Matrix m n ℂ → Matrix n n ℂ} (hB : Measurable B) (i : m) :
    Measurable fun ω ↦ X ω i ⬝ᵥ (green w ((X ω).updateRow i 0) * D *
      B ((X ω).updateRow i 0)) *ᵥ star (X ω i) :=
  measurable_quadForm (A := fun ω ↦ green w ((X ω).updateRow i 0) * D * B ((X ω).updateRow i 0))
    ((measurable_green_mul_mul w D hB).comp
      ((measurable_updateRow_zero i).comp h.sample.measurable_sample))
    (measurable_pi_iff.2 (h.sample.measurable i))

/-- A quadratic form in observation `i` with the matrix `G_i D B`, where `G_i` is the Green function
without this observation. -/
private theorem Setup.eLpNorm_form_le (h : Setup κ X Sig P w) (hD : D.TraceNormLE d) (hd : 0 ≤ d)
    {B : Matrix m n ℂ → Matrix n n ℂ} (hB : Measurable B) {b : ℝ} (hb : ∀ Y, ‖B Y‖ ≤ b) (i : m) :
    eLpNorm (fun ω ↦ X ω i ⬝ᵥ (green w ((X ω).updateRow i 0) * D * B ((X ω).updateRow i 0)) *ᵥ
      star (X ω i)) 2 P ≤ ENNReal.ofReal (2 * κ ^ 3 * b * d) := by
  have hκ := zero_le_one.trans h.one_le
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0)
  have := h.sample.iIndepFun.isProbabilityMeasure
  have hA := measurable_green_mul_mul w D hB
  have ha (Y : Matrix m n ℂ) : √(∑ j, ∑ k, ‖(green w Y * D * B Y) j k‖ ^ 2) ≤ κ ^ 2 * b * d :=
    (sqrt_sum_norm_sq_mul_mul_le _ _ _).trans (mul_le_mul (mul_le_mul (h.norm_green_le Y) (hb Y)
      (norm_nonneg _) (by positivity)) (hD.sqrt_sum_norm_sq_le hd) (Real.sqrt_nonneg _)
      (by positivity))
  have h1 := h.sample.eLpNorm_quadForm_sub_trace_le hκ hA ha i
  have h2 : eLpNorm (fun ω ↦ (green w ((X ω).updateRow i 0) * D * B ((X ω).updateRow i 0) *
      Sig).trace) 2 P ≤ ENNReal.ofReal (κ ^ 3 * b * d) := by
    refine eLpNorm_le_ofReal_of_norm_le ((measurable_trace_mul hA Sig).comp
      ((measurable_updateRow_zero i).comp h.sample.measurable_sample)) fun ω ↦ ?_
    simp only [Function.comp_apply]
    set Y := (X ω).updateRow i 0
    rw [show green w Y * D * B Y * Sig = green w Y * (D * (B Y * Sig)) by
      simp only [Matrix.mul_assoc], trace_mul_comm, Matrix.mul_assoc]
    refine (hD _).trans ?_
    have h4 : ‖B Y * Sig * green w Y‖ ≤ b * κ * κ ^ 2 :=
      (l2_opNorm_mul _ _).trans (mul_le_mul ((l2_opNorm_mul _ _).trans (mul_le_mul (hb Y) h.norm_le
        (norm_nonneg _) hb0)) (h.norm_green_le Y) (norm_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left h4 hd).trans_eq (by ring)
  have h3 := eLpNorm_add_le_ofReal one_le_two (by positivity) (by positivity) h1 h2
  simp only [sub_add_cancel] at h3
  exact h3.trans_eq (congrArg _ (by ring))

omit [DecidableEq m] in
private theorem Setup.measurable_trace_mul_green (h : Setup κ X Sig P w) (D : Matrix n n ℂ) :
    Measurable fun ω ↦ (D * green w (X ω)).trace := by
  simp_rw [trace_mul_comm D]
  exact (measurable_trace_mul (measurable_green w) D).comp h.sample.measurable_sample

private theorem measurable_quad (w : ℂ) (i : m) : Measurable fun Y : Matrix m n ℂ ↦ quad w Y i :=
  (measurable_quadForm ((measurable_green w).comp (measurable_updateRow_zero i))
    (measurable_pi_apply i)).const_mul _

/-- Removing one observation changes the trace of `D G` by a term of order `1 / N`. -/
private theorem Setup.eLpNorm_trace_mul_green_sub_le (h : Setup κ X Sig P w)
    (hD : D.TraceNormLE d) (hd : 0 ≤ d) (i : m) :
    eLpNorm (fun ω ↦ (D * (green w (X ω) - green w ((X ω).updateRow i 0))).trace) 2 P ≤
      ENNReal.ofReal (2 * κ ^ 7 * d / Fintype.card m) := by
  have hX := h.sample.measurable_sample
  have hκ := zero_le_one.trans h.one_le
  simp_rw [trace_mul_green_sub h.im_pos]
  have h1 := h.eLpNorm_form_le hD hd (measurable_green w) h.norm_green_le i
  have hq : Measurable fun ω ↦ -((1 + quad w (X ω) i)⁻¹ * (Fintype.card m : ℂ)⁻¹) :=
    (((measurable_quad w i).comp hX).const_add 1).inv.mul_const _ |>.neg
  refine (eLpNorm_mul_le_of_norm_le hq (h.measurable_form D (measurable_green w) i)
    (c := κ ^ 2 * (Fintype.card m : ℝ)⁻¹) (by positivity) (fun ω ↦ ?_) h1).trans_eq ?_
  · rw [norm_neg, norm_mul, norm_inv (Fintype.card m : ℂ), Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (h.norm_inv_quad_le _ _) (by positivity)
  · congr 1
    ring

omit [DecidableEq m] in
/-- The variance of the trace of `D G` is of order `1 / N`, by the Efron–Stein inequality. -/
private theorem Setup.eLpNorm_trace_mul_green_sub_integral_le (h : Setup κ X Sig P w)
    (hD : D.TraceNormLE d) (hd : 0 ≤ d) :
    eLpNorm (fun ω ↦ (D * green w (X ω)).trace - ∫ ω', (D * green w (X ω')).trace ∂P) 2 P ≤
      ENNReal.ofReal (2 * κ ^ 7 * d / √(Fintype.card m)) := by
  classical
  have hκ := zero_le_one.trans h.one_le
  have := h.sample.iIndepFun.isProbabilityMeasure
  have hf : Measurable fun Y : Matrix m n ℂ ↦ (D * green w Y).trace := by
    simp_rw [trace_mul_comm D]
    exact measurable_trace_mul (measurable_green w) D
  have hmem : MemLp (fun ω ↦ (D * green w (X ω)).trace) 2 P :=
    memLp_of_eLpNorm_le two_ne_zero (eLpNorm_le_ofReal_of_norm_le (h.measurable_trace_mul_green D)
      fun ω ↦ (hD _).trans (mul_le_mul_of_nonneg_left (h.norm_green_le _) hd))
  have h1 := iIndepFun.lintegral_eNorm_sub_integral_sq_le h.sample.iIndepFun
    (fun i ↦ measurable_pi_iff.2 (h.sample.measurable i))
    (f := fun Y : m → n → ℂ ↦ (D * green w (Matrix.of Y)).trace) hf.stronglyMeasurable hmem
    (g := fun i Y ↦ (D * green w ((Matrix.of Y).updateRow i 0)).trace)
    (fun i ↦ (hf.comp (measurable_updateRow_zero i)).stronglyMeasurable) fun i x y hxy ↦ by
      congr 3
      ext k l
      by_cases hk : k = i
      · simp [hk]
      · simp [updateRow_ne hk, hxy k hk]
  have h2 (i : m) : ∫⁻ ω, ‖(D * green w (X ω)).trace -
      (D * green w ((X ω).updateRow i 0)).trace‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal ((2 * κ ^ 7 * d / Fintype.card m) ^ 2) := by
    have h3 := pow_le_pow_left (h.eLpNorm_trace_mul_green_sub_le hD hd i) 2
    simp only [Matrix.mul_sub, trace_sub] at h3
    have h4 := eLpNorm_natCast_pow_eq_lintegral (P := P) two_ne_zero
      ((h.measurable_trace_mul_green D).sub ((hf.comp (measurable_updateRow_zero i)).comp
        h.sample.measurable_sample)).aestronglyMeasurable
    rw [ENNReal.ofReal_pow (by positivity)]
    exact h4.symm.trans_le h3
  have h5 := h1.trans (sum_le_sum fun i _ ↦ h2 i)
  have h6 := eLpNorm_natCast_pow_eq_lintegral (P := P) two_ne_zero
    ((h.measurable_trace_mul_green D).sub_const
      (∫ ω', (D * green w (X ω')).trace ∂P)).aestronglyMeasurable
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h6.trans_le (h5.trans_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), div_pow, div_pow,
    Real.sq_sqrt (by positivity)]
  congr 1
  rcases Nat.eq_zero_or_pos (Fintype.card m) with h0 | h0
  · simp [h0]
  · field_simp

/-- The expectation of the normalized trace of `Σ G`. -/
private noncomputable def meanTrace (w : ℂ) (X : Ω → Matrix m n ℂ) (Sig : Matrix n n ℂ)
    (P : Measure Ω) : ℂ :=
  ∫ ω, (((Fintype.card m : ℂ)⁻¹ • Sig) * green w (X ω)).trace ∂P

omit [DecidableEq m] in
private theorem Setup.traceNormLE [Nonempty m] (h : Setup κ X Sig P w) :
    ((Fintype.card m : ℂ)⁻¹ • Sig).TraceNormLE (κ ^ 2) := by
  have hκ := zero_le_one.trans h.one_le
  have hN : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  refine ((traceNormLE_card_mul Sig).smul _).mono ?_
  rw [norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hN]
  exact (mul_le_mul h.card_le h.norm_le (norm_nonneg _) (by positivity)).trans_eq (by ring)

omit [DecidableEq m] in
private theorem Setup.im_le (h : Setup κ X Sig P w) :
    w.im ≤ (w * (1 + meanTrace w X Sig P)).im := by
  have := h.sample.iIndepFun.isProbabilityMeasure
  have hN : (0 : ℂ) ≤ (Fintype.card m : ℂ)⁻¹ := by positivity
  have h1 : 0 ≤ (w * meanTrace w X Sig P).im := by
    rw [meanTrace, ← integral_const_mul, ← RCLike.im_eq_complex_im, ← integral_im]
    · exact integral_nonneg fun ω ↦ (h.posSemidef.smul hN).im_mul_trace_mul_greenFunction_sq_nonneg
        (posSemidef_sampleCovariance (X ω)) h.im_pos
    · refine (Integrable.of_bound (h.measurable_trace_mul_green _).aestronglyMeasurable
        (Fintype.card n * ‖(Fintype.card m : ℂ)⁻¹ • Sig‖ * κ ^ 2)
        (.of_forall fun ω ↦ ?_)).const_mul _
      exact (traceNormLE_card_mul _ _).trans (mul_le_mul_of_nonneg_left (h.norm_green_le _)
        (by positivity))
  rw [mul_add, mul_one, Complex.add_im]
  linarith

/-- The leave-one-out quadratic form is close to its mean value. -/
private theorem Setup.eLpNorm_quad_sub_le [Nonempty m] (h : Setup κ X Sig P w) (i : m) :
    eLpNorm (fun ω ↦ quad w (X ω) i - meanTrace w X Sig P) 2 P ≤
      ENNReal.ofReal (5 * κ ^ 9 / √(Fintype.card m)) := by
  have hκ := zero_le_one.trans h.one_le
  have hN : (1 : ℝ) ≤ Fintype.card m := by exact_mod_cast Fintype.card_pos
  have hs : 0 < √(Fintype.card m : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsN : √(Fintype.card m : ℝ) * √(Fintype.card m : ℝ) = Fintype.card m :=
    Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ √(Fintype.card m : ℝ) := Real.one_le_sqrt.2 hN
  have ha (Y : Matrix m n ℂ) : √(∑ j, ∑ k, ‖green w Y j k‖ ^ 2) ≤
      κ ^ 2 * (κ * √(Fintype.card m)) := by
    have h5 := sum_sum_norm_sq_mul_le_left (green w Y) (1 : Matrix n n ℂ)
    have h6 : ∑ j : n, ∑ k : n, ‖(1 : Matrix n n ℂ) j k‖ ^ 2 = Fintype.card n := by
      have h7 (j k : n) : ‖(1 : Matrix n n ℂ) j k‖ ^ 2 = if j = k then 1 else 0 := by
        rw [Matrix.one_apply]
        split_ifs <;> simp
      simp [h7]
    rw [Matrix.mul_one, h6] at h5
    refine (Real.sqrt_le_sqrt h5).trans ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
    refine mul_le_mul (h.norm_green_le Y) (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
      (Real.sqrt_nonneg _) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact h.card_le.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ h.one_le two_ne_zero)
      (by positivity))
  have hm : Measurable fun ω ↦ X ω i ⬝ᵥ green w ((X ω).updateRow i 0) *ᵥ star (X ω i) -
      (green w ((X ω).updateRow i 0) * Sig).trace :=
    (measurable_quadForm (A := fun ω ↦ green w ((X ω).updateRow i 0))
      ((measurable_green w).comp ((measurable_updateRow_zero i).comp h.sample.measurable_sample))
      (measurable_pi_iff.2 (h.sample.measurable i))).sub
      ((measurable_trace_mul (measurable_green w) Sig).comp
        ((measurable_updateRow_zero i).comp h.sample.measurable_sample))
  have h1 := eLpNorm_mul_le_of_norm_le (c := (Fintype.card m : ℝ)⁻¹) (f := fun _ : Ω ↦
      (Fintype.card m : ℂ)⁻¹) measurable_const hm (by positivity) (fun ω ↦ by simp)
    (h.sample.eLpNorm_quadForm_sub_trace_le hκ (measurable_green w) ha i)
  have h2 := h.eLpNorm_trace_mul_green_sub_le h.traceNormLE (by positivity) i
  have h3 := h.eLpNorm_trace_mul_green_sub_integral_le h.traceNormLE (by positivity)
  have h4 := eLpNorm_add_le_ofReal one_le_two (by positivity) (by positivity)
    (eLpNorm_add_le_ofReal one_le_two (by positivity) (by positivity) h1
      ((eLpNorm_neg (f := fun ω ↦ _) (p := 2) (μ := P)).trans_le h2)) h3
  refine (eLpNorm_congr_ae (.of_forall fun ω ↦ ?_)).trans_le
    (h4.trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [quad, meanTrace, Pi.neg_apply, Matrix.mul_sub, trace_sub, Matrix.smul_mul,
      trace_smul, smul_eq_mul]
    rw [trace_mul_comm (green w _) Sig]
    ring
  · have h7 : κ ^ 4 ≤ κ ^ 9 := pow_le_pow_right₀ h.one_le (by norm_num)
    set r := √(Fintype.card m : ℝ)
    rw [← hsN]
    have h8 : (r * r)⁻¹ * (κ * (κ ^ 2 * (κ * r))) = κ ^ 4 / r := by
      field_simp
    have h9 : 2 * κ ^ 7 * κ ^ 2 / (r * r) ≤ 2 * κ ^ 9 / r := by
      rw [← div_div, show 2 * κ ^ 7 * κ ^ 2 = 2 * κ ^ 9 by ring]
      exact div_le_self (by positivity) hs1
    rw [h8]
    calc _ ≤ κ ^ 9 / r + 2 * κ ^ 9 / r + 2 * κ ^ 7 * κ ^ 2 / r := by gcongr
      _ = _ := by ring

/-- The number `m̂` such that `(-w ^ 2)⁻¹ (1 + m̂ Σ)⁻¹` approximates the expectation of `G`. -/
private noncomputable def approxCompanion (w : ℂ) (X : Ω → Matrix m n ℂ) (Sig : Matrix n n ℂ)
    (P : Measure Ω) : ℂ :=
  (-w ^ 2)⁻¹ * (1 + meanTrace w X Sig P)⁻¹

/-- The approximation of the expectation of `G`. -/
private noncomputable abbrev approxGreen (w : ℂ) (X : Ω → Matrix m n ℂ) (Sig : Matrix n n ℂ)
    (P : Measure Ω) : Matrix n n ℂ :=
  (-w ^ 2)⁻¹ • (1 + approxCompanion w X Sig P • Sig)⁻¹

omit [DecidableEq m] in
private theorem Setup.one_add_meanTrace_ne_zero (h : Setup κ X Sig P w) :
    1 + meanTrace w X Sig P ≠ 0 := fun h0 ↦ by
  have := h.im_le
  rw [h0, mul_zero, Complex.zero_im] at this
  exact this.not_gt h.im_pos

omit [DecidableEq m] in
private theorem Setup.ne_zero (h : Setup κ X Sig P w) : w ≠ 0 := fun h0 ↦ by
  simpa [h0] using h.im_pos

omit [DecidableEq m] in
private theorem Setup.mul_approxCompanion (h : Setup κ X Sig P w) :
    w * approxCompanion w X Sig P = -(w * (1 + meanTrace w X Sig P))⁻¹ := by
  have h1 := h.ne_zero
  have h2 := h.one_add_meanTrace_ne_zero
  rw [approxCompanion]
  field_simp

omit [DecidableEq m] in
private theorem Setup.im_mul_approxCompanion_pos (h : Setup κ X Sig P w) :
    0 < (w * approxCompanion w X Sig P).im := by
  rw [h.mul_approxCompanion, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos (h.im_pos.trans_le h.im_le)
    (Complex.normSq_pos.2 (mul_ne_zero h.ne_zero h.one_add_meanTrace_ne_zero))

omit [DecidableEq m] in
private theorem Setup.norm_mul_approxCompanion_le (h : Setup κ X Sig P w) :
    ‖w * approxCompanion w X Sig P‖ ≤ w.im⁻¹ := by
  rw [h.mul_approxCompanion, norm_neg, norm_inv]
  exact inv_anti₀ h.im_pos (h.im_le.trans (Complex.im_le_norm _))

omit [DecidableEq m] in
private theorem Setup.norm_inv_one_add_meanTrace_le (h : Setup κ X Sig P w) :
    ‖(1 + meanTrace w X Sig P)⁻¹‖ ≤ κ ^ 2 := by
  have h1 : (1 + meanTrace w X Sig P)⁻¹ = -(w * (w * approxCompanion w X Sig P)) := by
    have h2 := h.ne_zero
    rw [h.mul_approxCompanion]
    field_simp
  rw [h1, norm_neg, norm_mul, pow_two]
  exact mul_le_mul h.norm_w_le (h.norm_mul_approxCompanion_le.trans h.inv_im_le) (norm_nonneg _)
    (zero_le_one.trans h.one_le)

omit [DecidableEq m] in
private theorem Setup.norm_approxGreen_le (h : Setup κ X Sig P w) :
    ‖approxGreen w X Sig P‖ ≤ κ ^ 2 := by
  refine (h.posSemidef.norm_inv_one_add_smul_le h.im_pos h.im_mul_approxCompanion_pos.le).trans ?_
  rw [← inv_pow]
  exact pow_le_pow_left₀ (inv_nonneg.2 h.im_pos.le) h.inv_im_le 2

omit [DecidableEq m] in
/-- The difference of `G` and its approximation. -/
private theorem Setup.green_sub_approxGreen (h : Setup κ X Sig P w) (Y : Matrix m n ℂ) :
    green w Y - approxGreen w X Sig P = approxGreen w X Sig P *
      ((1 + meanTrace w X Sig P)⁻¹ • Sig - sampleCovariance Y) * green w Y := by
  have hw : -w ^ 2 ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 h.ne_zero)
  have h1 : approxGreen w X Sig P *
      ((1 + meanTrace w X Sig P)⁻¹ • Sig - w ^ 2 • (1 : Matrix n n ℂ)) = 1 := by
    have h2 : (1 + meanTrace w X Sig P)⁻¹ • Sig - w ^ 2 • (1 : Matrix n n ℂ) =
        (-w ^ 2) • (1 + approxCompanion w X Sig P • Sig) := by
      rw [smul_add, smul_smul, approxCompanion, mul_inv_cancel_left₀ hw, neg_smul]
      abel
    have hu := h.posSemidef.isHermitian.isUnit_one_add_smul
      (h.posSemidef.one_add_eigenvalues_mul_ne_zero h.im_pos h.im_mul_approxCompanion_pos.le)
    rw [h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hw, one_smul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)]
  have h3 := sub_smul_one_mul_greenFunction (isUnit_sampleCovariance (n := n) h.im_pos Y)
  calc _ = approxGreen w X Sig P * ((1 + meanTrace w X Sig P)⁻¹ • Sig - w ^ 2 • 1) * green w Y -
        approxGreen w X Sig P * ((sampleCovariance Y - w ^ 2 • 1) * green w Y) := by
        rw [h1, h3, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by
        rw [Matrix.mul_assoc, ← Matrix.mul_sub, ← Matrix.sub_mul, sub_sub_sub_cancel_right,
          Matrix.mul_assoc]

omit [Fintype n] [DecidableEq m] [DecidableEq n] in
private theorem sampleCovariance_eq_sum (Y : Matrix m n ℂ) : sampleCovariance Y =
    (Fintype.card m : ℂ)⁻¹ • ∑ i, vecMulVec (star (Y i)) (Y i) := by
  ext j k
  simp [sampleCovariance, Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply]

/-- The quadratic form `x_i G_i D Ĝ x_i*`, where `Ĝ` is the approximation. -/
private noncomputable def form (w : ℂ) (X : Ω → Matrix m n ℂ) (Sig : Matrix n n ℂ) (P : Measure Ω)
    (D : Matrix n n ℂ) (i : m) (Y : Matrix m n ℂ) : ℂ :=
  Y i ⬝ᵥ (green w (Y.updateRow i 0) * D * approxGreen w X Sig P) *ᵥ star (Y i)

/-- One observation contributes a small term, the variation of a trace, and a centred term. -/
private theorem Setup.trace_mul_green_sub_approxGreen [Nonempty m] (h : Setup κ X Sig P w)
    (D : Matrix n n ℂ) (Y : Matrix m n ℂ) :
    (D * (green w Y - approxGreen w X Sig P)).trace = (Fintype.card m : ℂ)⁻¹ * ∑ i,
      ((((1 + meanTrace w X Sig P)⁻¹ - (1 + quad w Y i)⁻¹) * form w X Sig P D i Y +
        (1 + meanTrace w X Sig P)⁻¹ * (D * approxGreen w X Sig P * Sig *
          (green w Y - green w (Y.updateRow i 0))).trace) -
        (1 + meanTrace w X Sig P)⁻¹ * (form w X Sig P D i Y -
          (green w (Y.updateRow i 0) * D * approxGreen w X Sig P * Sig).trace)) := by
  have hN : (Fintype.card m : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set a := (1 + meanTrace w X Sig P)⁻¹
  set R := approxGreen w X Sig P
  have h1 (i : m) : (D * R * vecMulVec (star (Y i)) (Y i) * green w Y).trace =
      (1 + quad w Y i)⁻¹ * form w X Sig P D i Y := by
    have h2 := trace_vecMulVec_star_mul (star (Y i)) (star (Y i)) (green w Y * D * R)
    rw [star_star] at h2
    calc _ = (vecMulVec (star (Y i)) (Y i) * (green w Y * D * R)).trace := by
          rw [Matrix.mul_assoc, trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = (Y i ᵥ* green w Y) ⬝ᵥ (D * R) *ᵥ star (Y i) := by
          rw [h2, ← dotProduct_mulVec, mulVec_mulVec, Matrix.mul_assoc]
      _ = _ := by
          rw [vecMul_green h.im_pos, smul_dotProduct, smul_eq_mul, ← dotProduct_mulVec,
            mulVec_mulVec, form, Matrix.mul_assoc (green w (Y.updateRow i 0))]
  have h3 (i : m) : (green w (Y.updateRow i 0) * D * R * Sig).trace =
      (D * R * Sig * green w (Y.updateRow i 0)).trace := by
    rw [trace_mul_comm (D * R * Sig)]
    simp only [Matrix.mul_assoc]
  have h4 : (D * (green w Y - R)).trace = a * (D * R * Sig * green w Y).trace -
      (Fintype.card m : ℂ)⁻¹ * ∑ i, (1 + quad w Y i)⁻¹ * form w X Sig P D i Y := by
    rw [h.green_sub_approxGreen, sampleCovariance_eq_sum]
    simp_rw [← h1, ← trace_sum, ← Finset.sum_mul, ← Matrix.mul_sum]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sub,
      trace_smul, smul_eq_mul, Matrix.mul_assoc, a, R]
  have h5 : a * (D * R * Sig * green w Y).trace =
      (Fintype.card m : ℂ)⁻¹ * ∑ _i : m, a * (D * R * Sig * green w Y).trace := by
    rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hN]
  rw [h4, h5, ← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [h3, Matrix.mul_sub, trace_sub]
  ring

private theorem Setup.eLpNorm_inv_sub_inv_le [Nonempty m] (h : Setup κ X Sig P w) (i : m) :
    eLpNorm (fun ω ↦ (1 + meanTrace w X Sig P)⁻¹ - (1 + quad w (X ω) i)⁻¹) 2 P ≤
      ENNReal.ofReal (κ ^ 4 * (5 * κ ^ 9 / √(Fintype.card m))) := by
  have hq : Measurable fun ω ↦ quad w (X ω) i :=
    (measurable_quad w i).comp h.sample.measurable_sample
  have h1 := eLpNorm_mul_le_of_norm_le (c := κ ^ 4)
    (((hq.const_add 1).inv).const_mul (1 + meanTrace w X Sig P)⁻¹) (hq.sub_const _) (by positivity)
    (fun ω ↦ ?_) (h.eLpNorm_quad_sub_le i)
  · refine (eLpNorm_congr_ae (.of_forall fun ω ↦ ?_)).trans_le h1
    have h2 := h.one_add_meanTrace_ne_zero
    have h3 : 1 + quad w (X ω) i ≠ 0 := fun h0 ↦ by
      have := im_le_im_mul_one_add_quad (Y := X ω) (i := i) h.im_pos
      rw [h0, mul_zero, Complex.zero_im] at this
      exact this.not_gt h.im_pos
    simp only [Pi.inv_apply]
    field_simp
    ring
  · rw [norm_mul, show κ ^ 4 = κ ^ 2 * κ ^ 2 by ring]
    exact mul_le_mul h.norm_inv_one_add_meanTrace_le (h.norm_inv_quad_le _ _) (norm_nonneg _)
      (by positivity)

private theorem Setup.norm_integral_summand_le [Nonempty m] (h : Setup κ X Sig P w)
    (hD : D.TraceNormLE d) (hd : 0 ≤ d) (i : m) :
    Integrable (fun ω ↦ ((1 + meanTrace w X Sig P)⁻¹ - (1 + quad w (X ω) i)⁻¹) *
      form w X Sig P D i (X ω) + (1 + meanTrace w X Sig P)⁻¹ * (D * approxGreen w X Sig P * Sig *
        (green w (X ω) - green w ((X ω).updateRow i 0))).trace -
      (1 + meanTrace w X Sig P)⁻¹ * (form w X Sig P D i (X ω) -
        (green w ((X ω).updateRow i 0) * D * approxGreen w X Sig P * Sig).trace)) P ∧
    ‖∫ ω, (((1 + meanTrace w X Sig P)⁻¹ - (1 + quad w (X ω) i)⁻¹) * form w X Sig P D i (X ω) +
      (1 + meanTrace w X Sig P)⁻¹ * (D * approxGreen w X Sig P * Sig *
        (green w (X ω) - green w ((X ω).updateRow i 0))).trace -
      (1 + meanTrace w X Sig P)⁻¹ * (form w X Sig P D i (X ω) -
        (green w ((X ω).updateRow i 0) * D * approxGreen w X Sig P * Sig).trace)) ∂P‖ ≤
      12 * κ ^ 18 * d / √(Fintype.card m) := by
  have := h.sample.iIndepFun.isProbabilityMeasure
  have hκ := zero_le_one.trans h.one_le
  have hN : (1 : ℝ) ≤ Fintype.card m := by exact_mod_cast Fintype.card_pos
  have hs1 : 1 ≤ √(Fintype.card m : ℝ) := Real.one_le_sqrt.2 hN
  set r := √(Fintype.card m : ℝ) with hr
  have hsN : r * r = Fintype.card m := Real.mul_self_sqrt (by linarith)
  set a := (1 + meanTrace w X Sig P)⁻¹ with ha
  have han : ‖a‖ ≤ κ ^ 2 := h.norm_inv_one_add_meanTrace_le
  have hD' : (D * approxGreen w X Sig P * Sig).TraceNormLE (d * κ ^ 2 * κ) :=
    ((hD.mul_right hd _).mul_right (by positivity) _).mono (mul_le_mul (mul_le_mul_of_nonneg_left
      h.norm_approxGreen_le hd) h.norm_le (norm_nonneg _) (by positivity))
  have h1 := h.eLpNorm_inv_sub_inv_le i
  have h2 : eLpNorm (fun ω ↦ form w X Sig P D i (X ω)) 2 P ≤
      ENNReal.ofReal (2 * κ ^ 3 * κ ^ 2 * d) :=
    h.eLpNorm_form_le hD hd (B := fun _ ↦ approxGreen w X Sig P) measurable_const
      (fun _ ↦ h.norm_approxGreen_le) i
  have h3 := h.eLpNorm_trace_mul_green_sub_le hD' (by positivity) i
  have hA := measurable_green_mul_mul (m := m) w D
    (B := fun _ ↦ approxGreen w X Sig P) measurable_const
  have hAb (Y : Matrix m n ℂ) : √(∑ j, ∑ k, ‖(green w Y * D * approxGreen w X Sig P) j k‖ ^ 2) ≤
      κ ^ 2 * κ ^ 2 * d :=
    (sqrt_sum_norm_sq_mul_mul_le _ _ _).trans (mul_le_mul (mul_le_mul (h.norm_green_le Y)
      h.norm_approxGreen_le (norm_nonneg _) (by positivity)) (hD.sqrt_sum_norm_sq_le hd)
      (Real.sqrt_nonneg _) (by positivity))
  have h4 : ∫ ω, (form w X Sig P D i (X ω) - (green w ((X ω).updateRow i 0) * D *
      approxGreen w X Sig P * Sig).trace) ∂P = 0 :=
    h.sample.integral_quadForm_sub_trace hκ hA hAb i
  have i1 := (memLp_of_eLpNorm_le two_ne_zero h1).integrable_mul
    (memLp_of_eLpNorm_le two_ne_zero h2)
  have i2 := ((memLp_of_eLpNorm_le two_ne_zero h3).integrable one_le_two).const_mul a
  have i3 := ((memLp_of_eLpNorm_le two_ne_zero
    (h.sample.eLpNorm_quadForm_sub_trace_le hκ hA hAb i)).integrable
    one_le_two).const_mul a
  have h5 := norm_integral_mul_le_of_eLpNorm_le (by positivity) (by positivity) h1 h2
  have h6 := norm_integral_mul_le_of_eLpNorm_le (P := P) (f := fun _ ↦ a) (by positivity)
    (by positivity) (eLpNorm_const_le_ofReal two_ne_zero han) h3
  refine norm_integral_add_sub_le i1 i2 i3
    ((integral_const_mul _ _).trans (by rw [← mul_zero a, ← h4]; rfl)) h5 h6 ?_
  have h7 : κ ^ 2 * (2 * κ ^ 7 * (d * κ ^ 2 * κ) / Fintype.card m) ≤ 2 * κ ^ 18 * d / r := by
    rw [← hsN, ← div_div, ← mul_div_assoc, ← mul_div_assoc]
    refine (div_le_self (by positivity) hs1).trans
      (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    calc _ = 2 * κ ^ 12 * d := by ring
      _ ≤ 2 * κ ^ 18 * d := by gcongr; exacts [h.one_le, by norm_num]
  calc _ ≤ κ ^ 4 * (5 * κ ^ 9 / r) * (2 * κ ^ 3 * κ ^ 2 * d) + 2 * κ ^ 18 * d / r := by gcongr
    _ = _ := by ring

omit [DecidableEq m] in
/-- **The bias.** The expectation of the trace of `D G` is close to its approximation. -/
private theorem Setup.norm_integral_trace_le [Nonempty m] (h : Setup κ X Sig P w)
    (hD : D.TraceNormLE d) (hd : 0 ≤ d) :
    ‖∫ ω, (D * (green w (X ω) - approxGreen w X Sig P)).trace ∂P‖ ≤
      12 * κ ^ 18 * d / √(Fintype.card m) := by
  classical
  have hN : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  simp_rw [h.trace_mul_green_sub_approxGreen D]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ (h.norm_integral_summand_le hD hd i).1,
    norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hN]
  refine (norm_sum_le_of_le _ fun i _ ↦ (h.norm_integral_summand_le hD hd i).2).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

end Estimates

omit [DecidableEq m] in
/-- **The leave-one-out estimate.** The Green function of a sample covariance matrix at `w²` is close
to `(-w²)⁻¹ (1 + a Σ)⁻¹` for a number `a` that solves the self-consistent equation
`a⁻¹ = -w² + N⁻¹ tr Σ (1 + a Σ)⁻¹` up to an error of order `N^(-1/2)`. The number `a` depends on the
law of the sample but not on the test matrix `D`. -/
@[blueprint "thm:sample-leave-one-out"
  (title := /-- The leave-one-out estimate -/)
  (statement := /-- Let $X$ be a sample matrix with $N\ge1$ rows of length $p$, covariance matrix $\Sigma\ge0$ and constant $\kappa\ge1$, \cref{def:sample-matrix}. Let $\|\Sigma\|\le\kappa$, $p\le\kappa N$, $\operatorname{Im}w\ge1/\kappa$ and $|w|\le\kappa$, and let $G=(S-w^2)^{-1}$ for the matrix $S$ of \cref{def:sample-covariance}. There is $a\in\mathbb C$ with $\operatorname{Im}(wa)>0$, $|wa|\le1/\operatorname{Im}w$ and $|a^{-1}-(-w^2+N^{-1}\operatorname{tr}\Sigma(1+a\Sigma)^{-1})|\le12\kappa^{22}N^{-1/2}$, such that $\|\operatorname{tr}D(G-(-w^2)^{-1}(1+a\Sigma)^{-1})\|_{L^2}\le14\kappa^{18}dN^{-1/2}$ for every matrix $D$ of trace norm at most $d$, \cref{def:trace-norm-le}. -/)
  (proof := /-- The variance of $\operatorname{tr}DG$ is bounded by \cref{thm:efron-stein}, since the rank one perturbation formula controls the effect of one row. By \cref{prop:sample-row-quadratic} the number $q_i=N^{-1}x_iG_ix_i^*$ is close to $g=N^{-1}\mathbb E\operatorname{tr}\Sigma G$. Take $a=(-w^2)^{-1}(1+g)^{-1}$. The resolvent identity writes $\operatorname{tr}D(G-(-w^2)^{-1}(1+a\Sigma)^{-1})$ as an average over $i$ of a term with the factor $q_i-g$, a term with the factor $G-G_i$, and a term with mean zero by \cref{prop:sample-row-quadratic-mean}. The equation for $a$ is the case $D=N^{-1}\Sigma$. -/)
  (latexEnv := "theorem")]
theorem IsSampleMatrix.exists_eLpNorm_trace_mul_greenFunction_sub_le [Nonempty m]
    {κ : ℝ} {X : Ω → Matrix m n ℂ} {Sig : Matrix n n ℂ} {P : Measure Ω} {w : ℂ} (hκ : 1 ≤ κ)
    (hX : IsSampleMatrix X Sig κ P)
    (hS : Sig.PosSemidef) (hSκ : ‖Sig‖ ≤ κ) (hcard : (Fintype.card n : ℝ) ≤ κ * Fintype.card m)
    (hw : 0 < w.im) (hwκ : w.im⁻¹ ≤ κ) (hwκ' : ‖w‖ ≤ κ) :
    ∃ a : ℂ, 0 < (w * a).im ∧ ‖w * a‖ ≤ w.im⁻¹ ∧
      ‖a⁻¹ - (-w ^ 2 + (Fintype.card m : ℂ)⁻¹ * (Sig * (1 + a • Sig)⁻¹).trace)‖ ≤
        12 * κ ^ 22 / √(Fintype.card m) ∧
      ∀ (D : Matrix n n ℂ) (d : ℝ), 0 ≤ d → D.TraceNormLE d →
        eLpNorm (fun ω ↦ (D * (greenFunction (sampleCovariance (X ω)) (w ^ 2) -
          (-w ^ 2)⁻¹ • (1 + a • Sig)⁻¹)).trace) 2 P ≤
          ENNReal.ofReal (14 * κ ^ 18 * d / √(Fintype.card m)) := by
  have h : Setup κ X Sig P w := ⟨hκ, hX, hS, hSκ, hcard, hw, hwκ, hwκ'⟩
  have := hX.iIndepFun.isProbabilityMeasure
  have hκ0 := zero_le_one.trans hκ
  have hw0 : -w ^ 2 ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 h.ne_zero)
  have hint {D : Matrix n n ℂ} {d : ℝ} (hD : D.TraceNormLE d) (hd : 0 ≤ d) :
      ∫ ω, (D * (green w (X ω) - approxGreen w X Sig P)).trace ∂P =
        ∫ ω, (D * green w (X ω)).trace ∂P - (D * approxGreen w X Sig P).trace := by
    simp only [Matrix.mul_sub, trace_sub]
    rw [integral_sub ?_ (integrable_const _)]
    · simp
    · exact .of_bound (h.measurable_trace_mul_green D).aestronglyMeasurable (d * κ ^ 2)
        (.of_forall fun ω ↦ (hD _).trans (mul_le_mul_of_nonneg_left (h.norm_green_le _) hd))
  refine ⟨approxCompanion w X Sig P, h.im_mul_approxCompanion_pos, h.norm_mul_approxCompanion_le,
    ?_, fun D d hd hD ↦ ?_⟩
  · have h1 := h.norm_integral_trace_le h.traceNormLE (by positivity)
    rw [hint h.traceNormLE (by positivity)] at h1
    have h2 : (approxCompanion w X Sig P)⁻¹ - (-w ^ 2 + (Fintype.card m : ℂ)⁻¹ *
        (Sig * (1 + approxCompanion w X Sig P • Sig)⁻¹).trace) = -w ^ 2 * (meanTrace w X Sig P -
          (((Fintype.card m : ℂ)⁻¹ • Sig) * approxGreen w X Sig P).trace) := by
      nth_rw 1 [approxCompanion]
      simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_inv, inv_inv]
      linear_combination ((Fintype.card m : ℂ)⁻¹ *
        (Sig * (1 + approxCompanion w X Sig P • Sig)⁻¹).trace) * mul_inv_cancel₀ hw0
    rw [h2, norm_mul, norm_neg, norm_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwκ' 2) h1 (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  · have h1 := h.norm_integral_trace_le hD hd
    rw [hint hD hd] at h1
    have h2 := eLpNorm_add_le_ofReal one_le_two (by positivity) (by positivity)
      (h.eLpNorm_trace_mul_green_sub_integral_le hD hd)
      (eLpNorm_const_le_ofReal (P := P) two_ne_zero h1)
    refine (eLpNorm_congr_ae (.of_forall fun ω ↦ ?_)).trans_le
      (h2.trans (ENNReal.ofReal_le_ofReal ?_))
    · simp only [Matrix.mul_sub, trace_sub]
      ring
    · rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have h3 : κ ^ 7 * d ≤ κ ^ 18 * d :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ (by norm_num)) hd
      linarith

end RandomMatrix

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import ProbLib.RandomMatrix.Model.EraseIndex

import Architect
import ProbLib.Probability.Concentration.Freezing
import ProbLib.Probability.Concentration.LinearMoment
import ProbLib.Probability.Concentration.QuadraticMoment

/-!
# Linear and quadratic forms in a row of a Wigner-type matrix

Let `H` be of Wigner type and let the coefficients of a linear or quadratic form in the row `i` be
functions of the matrix in which the row and the column `i` are erased. Then the coefficients are
independent of the row, and the bounds for linear and quadratic forms in independent variables
apply. The quadratic form concentrates around its partial expectation, which is given by the
variances.

## Main statements

* `RandomMatrix.IsWignerType.eLpNorm_sum_row_mul_le`: linear forms.
* `RandomMatrix.IsWignerType.eLpNorm_quadratic_sub_le`: quadratic forms.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ENNReal

namespace RandomMatrix

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {H : Ω → Matrix n n ℂ}
  {P : Measure Ω} {p : ℕ} {B : ℝ}

/-- A linear form in the row `i` whose coefficients depend on the matrix without the row and the
column `i`. -/
@[blueprint "prop:wigner-row-linear"
  (title := /-- Linear forms in a row -/)
  (statement := /-- Let $H$ be of Wigner type, \cref{def:wigner-type}, $p\ge1$ an integer and $\|h_{ij}\|_{2p}\le B$ for all $i,j$. Let $A_c$ be measurable functions of the matrix $H^{[i]}$ of \cref{def:erase-index}. Then $\bigl\|\sum_ch_{ic}A_c\bigr\|_{2p}\le4^pB\,\bigl\|\bigl(\sum_c|A_c|^2\bigr)^{1/2}\bigr\|_{2p}$. -/)
  (proof := /-- The row is independent of the coefficients by \cref{cor:wigner-row-erase}, and its entries are independent by \cref{lem:wigner-row}. Apply \cref{thm:linear-moment-random}. -/)
  (latexEnv := "proposition")]
theorem IsWignerType.eLpNorm_sum_row_mul_le (h : IsWignerType H P) (hp : p ≠ 0) (hB0 : 0 ≤ B)
    (hB : ∀ i j, eLpNorm (fun ω ↦ H ω i j) ↑(2 * p) P ≤ ENNReal.ofReal B) (i : n)
    {F : Matrix n n ℂ → n → ℂ} (hF : Measurable F) :
    eLpNorm (fun ω ↦ ∑ c, H ω i c * F ((H ω).eraseIndex i) c) ↑(2 * p) P ≤
      ENNReal.ofReal (4 ^ p * B) *
        eLpNorm (fun ω ↦ √(∑ c, ‖F ((H ω).eraseIndex i) c‖ ^ 2)) ↑(2 * p) P := by
  have hm : Measurable fun ω ↦ (H ω).eraseIndex i := .of_eval_matrix _ (h.eraseIndex i).measurable
  have h1 := (h.iIndepFun_row i).eLpNorm_sum_mul_le_of_indepFun (h.integral_eq_zero i) hp
    (A := fun c ω ↦ F ((H ω).eraseIndex i) c) (σ := fun _ ↦ B) (hB i)
    (fun c ↦ ((measurable_pi_apply c).comp (hF.comp hm)).aemeasurable)
    ((h.indepFun_row_eraseIndex i).comp measurable_id hF)
  simp_rw [mul_comm (H _ i _)]
  refine h1.trans_eq ?_
  have h2 : (fun ω ↦ √(∑ c, ‖F ((H ω).eraseIndex i) c‖ ^ 2 * B ^ 2)) =
      B • fun ω ↦ √(∑ c, ‖F ((H ω).eraseIndex i) c‖ ^ 2) := by
    ext ω
    rw [← sum_mul, Real.sqrt_mul' _ (sq_nonneg B), Real.sqrt_sq hB0, mul_comm]
    rfl
  rw [h2, eLpNorm_const_smul, Real.eNorm_eq_ofReal hB0, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]

/-- A quadratic form in the row `i` whose coefficients depend on the matrix without the row and the
column `i` concentrates around its partial expectation. -/
@[blueprint "prop:wigner-row-quadratic"
  (title := /-- Moments of the quadratic forms in a row -/)
  (statement := /-- Let $H$ be of Wigner type with variance matrix $s$, \cref{def:wigner-type} and \cref{def:variance-matrix}, $p\ge1$ an integer and $\|h_{ij}\|_{4p}\le B$ for all $i,j$. Let $A_{cd}$ be measurable functions of the matrix $H^{[i]}$ of \cref{def:erase-index}. Then $\bigl\|\sum_{c,d}h_{ic}A_{cd}h_{di}-\sum_cs_{ic}A_{cc}\bigr\|_{2p}\le6\cdot16^pB^2\,\bigl\|\bigl(\sum_{c,d}|A_{cd}|^2\bigr)^{1/2}\bigr\|_{2p}$. -/)
  (proof := /-- For fixed coefficients this is \cref{thm:quadratic-moment} for the pairs $(h_{ic},\overline{h_{ic}})$, which are independent by \cref{lem:wigner-row}. The row is independent of the coefficients by \cref{cor:wigner-row-erase}, so \cref{lem:freeze-elpnorm} applies. -/)
  (latexEnv := "proposition")]
theorem IsWignerType.eLpNorm_quadratic_sub_le (h : IsWignerType H P) (hp : p ≠ 0)
    (hB : ∀ i j, eLpNorm (fun ω ↦ H ω i j) ↑(2 * (2 * p)) P ≤ ENNReal.ofReal B) (i : n)
    {F : Matrix n n ℂ → Matrix n n ℂ} (hF : Measurable F) :
    eLpNorm (fun ω ↦ ∑ c, ∑ d, H ω i c * F ((H ω).eraseIndex i) c d * H ω d i -
        ∑ c, varianceMatrix H P i c * F ((H ω).eraseIndex i) c c) ↑(2 * p) P ≤
      ENNReal.ofReal (6 * 16 ^ p * B ^ 2) *
        eLpNorm (fun ω ↦ √(∑ c, ∑ d, ‖F ((H ω).eraseIndex i) c d‖ ^ 2)) ↑(2 * p) P := by
  have := h.isProbabilityMeasure
  have hm : Measurable fun ω ↦ (H ω).eraseIndex i := .of_eval_matrix _ (h.eraseIndex i).measurable
  have hFe (c d : n) : Measurable fun M ↦ F M c d := hF.eval_matrix
  have hXY : iIndepFun (fun c ω ↦ (H ω i c, conj (H ω i c))) P :=
    (h.iIndepFun_row i).comp (fun _ x ↦ (x, conj x)) fun _ ↦ by fun_prop
  have hY0 (c : n) : ∫ ω, conj (H ω i c) ∂P = 0 := by
    rw [integral_conj, h.integral_eq_zero, map_zero]
  have hYB (c : n) : eLpNorm (fun ω ↦ conj (H ω i c)) ↑(2 * (2 * p)) P ≤ ENNReal.ofReal B := by
    refine (eLpNorm_congr_norm_ae ?_ ?_ (.of_forall fun ω ↦ ?_)).trans_le (hB i c)
    · have := h.measurable i c
      fun_prop
    · exact (h.measurable i c).aestronglyMeasurable
    · simp
  have hvar (c : n) : ∫ ω, H ω i c * conj (H ω i c) ∂P = varianceMatrix H P i c := by
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [integral_complex_ofReal]
    rfl
  set K := 6 * 16 ^ p * B ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have key := (h.indepFun_row_eraseIndex i).eLpNorm_comp_prodMk_le (p := 2 * p)
    (measurable_pi_iff.2 fun c ↦ h.measurable i c).aemeasurable hm.aemeasurable
    (F := fun x M ↦ ∑ c, ∑ d, F M c d * x c * conj (x d) -
      ∑ c, F M c c * (varianceMatrix H P i c : ℂ))
    (G := fun M ↦ K * √(∑ c, ∑ d, ‖F M c d‖ ^ 2)) (by unfold Function.uncurry; fun_prop)
    (by fun_prop) (by lia) fun M ↦ by
      have h1 := hXY.eLpNorm_quadratic_sub_integral_le (h.integral_eq_zero i) hY0 hp
        (σ := fun _ ↦ B) (τ := fun _ ↦ B) (hB i) hYB (F M)
      simp_rw [hvar] at h1
      rw [Real.eNorm_of_nonneg (by positivity)]
      refine h1.trans_eq (congrArg _ ?_)
      simp_rw [mul_assoc _ (B ^ 2) (B ^ 2), ← sum_mul]
      rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_mul_self (sq_nonneg B), hK]
      ring
  have hconj (ω : Ω) (d : n) : H ω d i = conj (H ω i d) := ((h.isHermitian ω).apply d i).symm
  have he : (fun ω ↦ ∑ c, ∑ d, H ω i c * F ((H ω).eraseIndex i) c d * H ω d i -
      ∑ c, varianceMatrix H P i c * F ((H ω).eraseIndex i) c c) = fun ω ↦
      ∑ c, ∑ d, F ((H ω).eraseIndex i) c d * H ω i c * conj (H ω i d) -
        ∑ c, F ((H ω).eraseIndex i) c c * (varianceMatrix H P i c : ℂ) := by
    ext ω
    simp_rw [hconj, mul_comm (H ω i _), mul_comm (varianceMatrix H P i _ : ℂ)]
  rw [he]
  refine key.trans_eq ?_
  have h2 := eLpNorm_const_smul K
    (fun ω ↦ √(∑ c, ∑ d, ‖F ((H ω).eraseIndex i) c d‖ ^ 2)) ↑(2 * p) P
  rwa [Real.eNorm_of_nonneg hK0] at h2

end RandomMatrix

end

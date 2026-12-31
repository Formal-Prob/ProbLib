/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Probability.UniformOn
public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.QVE.Measure
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.Model.Lindeberg
public import ProbLib.RandomMatrix.Model.WignerType
public import ProbLib.RandomMatrix.Spectral.EmpiricalMeasure

import Architect
import ProbLib.LinearAlgebra.Resolvent.Measurable
import ProbLib.LinearAlgebra.Resolvent.Minor
import ProbLib.Probability.Kernel.MatrixReversible
import ProbLib.QVE.ApproximateSolution
import ProbLib.RandomMatrix.GlobalLaw.ApproximateEquation

/-!
# Comparison of the Green function with the quadratic vector equation

For a matrix of Wigner type with a flat variance matrix, the diagonal of the Green function is close
to the solution of the quadratic vector equation, on average over the index and in expectation. The
bound holds at every spectral parameter with `Im z ≥ η`, for every fixed `η > 0`, and its constant
depends only on `η`, on the flatness constant and on the desired accuracy. The deterministic
comparison function depends on the matrix, and no limit of the variance matrices is needed.

## Main statements

* `RandomMatrix.exists_forall_integral_average_norm_greenFunction_sub_le`: the diagonal entries.
* `RandomMatrix.exists_forall_integral_norm_resolventTransform_sub_le`: the normalized trace, stated
  as a comparison of the Stieltjes transforms of the empirical spectral measure and of the
  self-consistent density of states.

## Tags

random matrix, Green function, quadratic vector equation, Lindeberg condition
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory
open QVE (diagonalError isPerturbedSolution_greenFunction)

namespace RandomMatrix

universe u v

/-- The averaged error in the equation, in terms of the Lindeberg sum. -/
@[blueprint "lem:average-diagonal-error"
  (title := /-- Average of the error over the rows -/)
  (statement := /-- In the setting of \cref{thm:diagonal-error-lindeberg} let $\operatorname{Im}z\ge\eta>0$. Then $\frac1N\sum_i\mathbb E|d_i|\le K\bigl(N^{-1/2}+a+L_H(a)\bigr)$ with $K=\sqrt C+\frac1\eta(65C+8\sqrt C+2)$ and the quantity $L_H(a)$ of \cref{def:lindeberg-sum}. -/)
  (proof := /-- Average the bound of \cref{thm:diagonal-error-lindeberg} over $i$. -/)
  (latexEnv := "lemma")]
private theorem IsWignerType.average_integral_norm_diagonalError_le {n Ω : Type*} [Fintype n]
    [DecidableEq n] [Nonempty n] [MeasurableSpace Ω] {H : Ω → Matrix n n ℂ} {P : Measure Ω}
    (h : IsWignerType H P) {C : ℝ} (hC : IsFlat (varianceMatrix H P) C) {η : ℝ} (hη : 0 < η)
    {z : ℂ} (hz : η ≤ z.im) {a : ℝ} (ha : 0 ≤ a) :
    (Fintype.card n : ℝ)⁻¹ * ∑ i, ∫ ω, ‖diagonalError (varianceMatrix H P) 0 (H ω) z i‖ ∂P ≤
      (√C + (65 * C + 8 * √C + 2) / η) *
        ((√(Fintype.card n))⁻¹ + a + lindebergSum H P a) := by
  have hC0 : 0 ≤ C := hC.nonneg (Classical.arbitrary n)
  have hN : (Fintype.card n : ℝ) ≠ 0 := by simp
  have hz0 := hη.trans_le hz
  have hL := lindebergSum_nonneg H P a
  have h1 := mul_le_mul_of_nonneg_left (sum_le_sum fun i (_ : i ∈ univ) ↦
    h.integral_norm_diagonalError_le hC hz0 ha i) (by positivity : 0 ≤ (Fintype.card n : ℝ)⁻¹)
  refine h1.trans ?_
  have h2 : (Fintype.card n : ℝ)⁻¹ * ∑ i, (√(C / Fintype.card n) +
      (65 * C / √(Fintype.card n) + 8 * a * √C +
        2 * ∑ k, ∫ ω in {ω | a < ‖H ω i k‖}, ‖H ω i k‖ ^ 2 ∂P) / z.im) =
      √C * (√(Fintype.card n))⁻¹ +
        (65 * C * (√(Fintype.card n))⁻¹ + 8 * √C * a + 2 * lindebergSum H P a) / z.im := by
    rw [lindebergSum, sum_add_distrib, ← sum_div, sum_add_distrib, ← mul_sum, sum_const, sum_const,
      card_univ, nsmul_eq_mul, nsmul_eq_mul, Real.sqrt_div hC0]
    field_simp
  rw [h2]
  set r := (√(Fintype.card n : ℝ))⁻¹
  have hr : 0 ≤ r := by positivity
  have hs : 0 ≤ √C := Real.sqrt_nonneg C
  have h3 : √C * r ≤ √C * (r + a + lindebergSum H P a) := by gcongr; linarith
  have h4 : 65 * C * r + 8 * √C * a + 2 * lindebergSum H P a ≤
      (65 * C + 8 * √C + 2) * (r + a + lindebergSum H P a) := by
    nlinarith [mul_nonneg hC0 hr, mul_nonneg hC0 ha, mul_nonneg hC0 hL, mul_nonneg hs hr,
      mul_nonneg hs ha, mul_nonneg hs hL]
  rw [add_mul, div_mul_eq_mul_div]
  refine add_le_add h3 ((div_le_div_of_nonneg_left (by positivity) hη hz).trans ?_)
  gcongr

/-- **The diagonal of the Green function follows the quadratic vector equation**, on average over
the index and in expectation. The constant `K` depends only on the flatness constant `C`, on the
lower bound `η` for `Im z` and on the accuracy `ε`. The level `a` is arbitrary. -/
@[blueprint "thm:green-diagonal-average"
  (title := /-- The diagonal of the Green function on average -/)
  (statement := /-- For all $C\in\mathbb R$, $\eta>0$ and $\varepsilon>0$ there is $K>0$ with the following property. Let $N\ge1$ and let $H$ be an $N\times N$ matrix of Wigner type whose variance matrix $s$ is flat with constant $C$, \cref{def:wigner-type,def:variance-matrix,def:flat}. Let $\operatorname{Im}z\ge\eta$ and let $m$ be the solution of \cref{def:qve-the-solution} for the kernel of $s$ without shift. Then $\mathbb E\,\frac1N\sum_i|G_{ii}(z)-m_i(z)|\le\varepsilon+K\bigl(N^{-1/2}+a+L_H(a)\bigr)$ for every $a\ge0$, with the quantity of \cref{def:lindeberg-sum}. -/)
  (proof := /-- The diagonal solves the perturbed equation with the error $d$, \cref{lem:green-diagonal-perturbed}. The kernel of $s$ is reversible with respect to the uniform measure, \cref{lem:variance-symmetric} and \cref{lem:matrix-kernel-reversible}, and has total masses at most $C$. Apply \cref{thm:qve-mean-stability} for every realization, take expectations and use \cref{lem:average-diagonal-error}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_integral_average_norm_greenFunction_sub_le (C : ℝ) {η ε : ℝ} (hη : 0 < η)
    (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ (n : Type u) [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [Nonempty n] (Ω : Type v) [MeasurableSpace Ω]
      (H : Ω → Matrix n n ℂ) (P : Measure Ω), IsWignerType H P → IsFlat (varianceMatrix H P) C →
      ∀ z : ℂ, η ≤ z.im → ∀ a : ℝ, 0 ≤ a →
        ∫ ω, (Fintype.card n : ℝ)⁻¹ * ∑ i,
          ‖greenFunction (H ω) z i i - QVE.solution (varianceMatrix H P).toKernel 0 z i‖ ∂P ≤
        ε + K * ((√(Fintype.card n))⁻¹ + a + lindebergSum H P a) := by
  obtain ⟨K, hK0, hK⟩ := QVE.exists_forall_integral_norm_sub_solution_le.{u} C hη hε
  refine ⟨K * (√C + (65 * |C| + 8 * √C + 2) / η), by positivity, ?_⟩
  intro n _ _ _ _ _ Ω _ H P h hC z hz a ha
  have := h.isProbabilityMeasure
  have hz0 := hη.trans_le hz
  set s := varianceMatrix H P
  have hs : ∀ i j, 0 ≤ s i j := varianceMatrix_nonneg H P
  have hpt (ω : Ω) : (Fintype.card n : ℝ)⁻¹ * ∑ i,
      ‖greenFunction (H ω) z i i - QVE.solution s.toKernel 0 z i‖ ≤
      ε + K * ((Fintype.card n : ℝ)⁻¹ * ∑ i, ‖diagonalError s 0 (H ω) z i‖) := by
    have h1 := hK s.toKernel (uniformOn Set.univ) 0 z (diagonalError s 0 (H ω) z)
      (fun i ↦ greenFunction (H ω) z i i) (isReversible_toKernel h.varianceMatrix_comm)
      measurable_zero (fun i ↦ (measureReal_toKernel_univ hs i).trans_le (hC.sum_le i)) hz
      (isPerturbedSolution_greenFunction hs (h.isHermitian ω) hz0)
      (fun i ↦ by simpa using ((h.isHermitian ω).im_greenMinor_apply_self_pos hz0
        (notMem_empty i)).le)
      (fun i ↦ by simpa [abs_of_pos hz0] using
        (h.isHermitian ω).norm_greenFunction_apply_le hz0.ne' i i) .of_finite
    simpa only [integral_uniformOn_univ, smul_eq_mul] using h1
  have hi (i : n) := (h.integrable_diagonalError hC hz0 i).norm
  have hsum : Integrable (fun ω ↦ ∑ i, ‖diagonalError s 0 (H ω) z i‖) P :=
    integrable_finsetSum _ fun i _ ↦ hi i
  refine (integral_mono_of_nonneg (.of_forall fun ω ↦ by positivity)
    ((integrable_const ε).add ((hsum.const_mul _).const_mul K)) (.of_forall hpt)).trans ?_
  rw [integral_add' (integrable_const ε) ((hsum.const_mul _).const_mul K), integral_const,
    probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ hi i, mul_assoc]
  have h2 := h.average_integral_norm_diagonalError_le hC hη hz ha
  rw [abs_of_nonneg (hC.nonneg (Classical.arbitrary n))]
  gcongr

/-- **The normalized trace of the Green function follows the quadratic vector equation.** This is
the comparison in expectation of the Stieltjes transforms of the empirical spectral measure and of
the self-consistent density of states. -/
@[blueprint "thm:trace-comparison"
  (title := /-- The trace of the Green function -/)
  (statement := /-- For all $C\in\mathbb R$, $\eta>0$ and $\varepsilon>0$ there is $K>0$ with the following property. Let $N\ge1$ and let $H$ be an $N\times N$ matrix of Wigner type whose variance matrix is flat with constant $C$, \cref{def:wigner-type,def:variance-matrix,def:flat}. Let $\mu_H$ be the empirical spectral measure, \cref{def:empirical-spectral-measure}, and $\bar\rho_H$ the density of states, \cref{def:matrix-density-of-states}, without shift, for the kernel of the variance matrix and the uniform probability measure. Then the Stieltjes transforms satisfy $\mathbb E\,|m_{\mu_H}(z)-m_{\bar\rho_H}(z)|\le\varepsilon+K\bigl(N^{-1/2}+a+L_H(a)\bigr)$ for $\operatorname{Im}z\ge\eta$ and $a\ge0$, with the quantity of \cref{def:lindeberg-sum}. -/)
  (proof := /-- The transforms are $\frac1N\operatorname{tr}G(z)$, \cref{thm:empirical-stieltjes}, and $\frac1N\sum_im_i(z)$, \cref{thm:density-of-states-transform}. Use the triangle inequality and \cref{thm:green-diagonal-average}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_integral_norm_resolventTransform_sub_le (C : ℝ) {η ε : ℝ} (hη : 0 < η)
    (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ (n : Type u) [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [Nonempty n] (Ω : Type v) [MeasurableSpace Ω]
      (H : Ω → Matrix n n ℂ) (P : Measure Ω) (h : IsWignerType H P),
      IsFlat (varianceMatrix H P) C → ∀ z : ℂ, η ≤ z.im → ∀ a : ℝ, 0 ≤ a →
        ∫ ω, ‖resolventTransform (h.isHermitian ω).empiricalSpectralMeasure z -
          resolventTransform (densityOfStates (varianceMatrix H P)) z‖ ∂P ≤
        ε + K * ((√(Fintype.card n))⁻¹ + a + lindebergSum H P a) := by
  obtain ⟨K, hK0, hK⟩ := exists_forall_integral_average_norm_greenFunction_sub_le.{u, v} C hη hε
  refine ⟨K, hK0, fun n _ _ _ _ _ Ω _ H P h hC z hz a ha ↦ ?_⟩
  refine le_trans ?_ (hK n Ω H P h hC z hz a ha)
  have := h.isProbabilityMeasure
  have hz0 := hη.trans_le hz
  have hG (i : n) : Measurable fun ω ↦ greenFunction (H ω) z i i := by
    simpa using ((Measurable.of_eval_matrix _ h.measurable).greenMinor measurable_const
      ∅).eval_matrix (i := i) (j := i)
  have hi (i : n) : Integrable (fun ω ↦
      ‖greenFunction (H ω) z i i - QVE.solution (varianceMatrix H P).toKernel 0 z i‖) P :=
    ((Integrable.of_bound (hG i).aestronglyMeasurable |z.im|⁻¹ (.of_forall fun ω ↦
      (h.isHermitian ω).norm_greenFunction_apply_le hz0.ne' i i)).sub (integrable_const _)).norm
  refine integral_mono_of_nonneg (.of_forall fun ω ↦ norm_nonneg _)
    ((integrable_finsetSum _ fun i _ ↦ hi i).const_mul _) (.of_forall fun ω ↦ ?_)
  simp only
  rw [(h.isHermitian ω).resolventTransform_empiricalSpectralMeasure
      ((h.isHermitian ω).isUnit_sub_smul_one hz0.ne'),
    QVE.resolventTransform_densityOfStates measurable_zero _ hz0, integral_uniformOn_univ,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, Matrix.trace, ← mul_sub,
    ← sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

end RandomMatrix

end

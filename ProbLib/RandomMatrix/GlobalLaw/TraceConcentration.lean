/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import ProbLib.RandomMatrix.Model.WignerType
public import ProbLib.RandomMatrix.Spectral.EmpiricalMeasure

import Architect
import ProbLib.LinearAlgebra.Resolvent.Measurable
import ProbLib.LinearAlgebra.Resolvent.Perturbation
import ProbLib.RandomMatrix.Model.Concentration

/-!
# Concentration of the trace of the Green function

The normalized trace of the Green function of a Wigner-type matrix, that is, the Stieltjes transform
of its empirical spectral measure, concentrates around its expectation with an exponential tail.
The proof uses only the independence of the entries: changing one row and the corresponding column
changes the trace by at most `2 / |Im z|`. No moment of the entries enters.

## Main statements

* `RandomMatrix.IsWignerType.measureReal_norm_resolventTransform_sub_integral_ge_le`: the tail bound.

## Tags

random matrix, Green function, concentration, McDiarmid inequality
-/

public section

open Matrix MeasureTheory
open scoped NNReal

namespace RandomMatrix

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {H : Ω → Matrix n n ℂ}
  {P : Measure Ω} {z : ℂ}

/-- The normalized trace of the Green function is a measurable function of the matrix. -/
private theorem measurable_inv_card_mul_trace_greenFunction (z : ℂ) :
    Measurable fun A : Matrix n n ℂ ↦ (Fintype.card n : ℂ)⁻¹ * (greenFunction A z).trace := by
  have h (i : n) : Measurable fun A : Matrix n n ℂ ↦ greenFunction A z i i := by
    simpa using (measurable_id.greenMinor measurable_const ∅).eval_matrix (i := i) (j := i)
  exact (Finset.measurable_fun_sum _ fun i _ ↦ h i).const_mul _

/-- The Stieltjes transform of the empirical spectral measure of a Wigner-type matrix is
integrable at every point off the real axis. -/
@[blueprint "lem:empirical-transform-integrable"
  (title := /-- The Stieltjes transform is a bounded random variable -/)
  (statement := /-- Let $H$ be of Wigner type, \cref{def:wigner-type}, and $\operatorname{Im}z\ne0$. Then the Stieltjes transform at $z$ of the empirical spectral measure, \cref{def:empirical-spectral-measure}, is an integrable random variable. -/)
  (proof := /-- By \cref{thm:empirical-stieltjes} it is $\frac1N\operatorname{tr}G(z)$, which is measurable and bounded by $1/|\operatorname{Im}z|$. -/)
  (latexEnv := "lemma")]
theorem IsWignerType.integrable_resolventTransform_empiricalSpectralMeasure [IsFiniteMeasure P]
    (h : IsWignerType H P) (hz : z.im ≠ 0) :
    Integrable (fun ω ↦ resolventTransform (h.isHermitian ω).empiricalSpectralMeasure z) P := by
  simp_rw [fun ω ↦ (h.isHermitian ω).resolventTransform_empiricalSpectralMeasure
    ((h.isHermitian ω).isUnit_sub_smul_one hz)]
  refine .of_bound ((measurable_inv_card_mul_trace_greenFunction z).comp
    (.of_eval_matrix _ h.measurable)).aestronglyMeasurable |z.im|⁻¹ (.of_forall fun ω ↦ ?_)
  rw [norm_mul, norm_inv, Complex.norm_natCast, Matrix.trace]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun i _ ↦
    (h.isHermitian ω).norm_greenFunction_apply_le hz i i) (by positivity)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (inv_mul_le_one (a := (Fintype.card n : ℝ)))

/-- Changing one row and the corresponding column of a Hermitian matrix changes the normalized trace
of the Green function by at most `2 / (N * |Im z|)`. -/
@[blueprint "lem:trace-one-row"
  (title := /-- Effect of one row on the trace -/)
  (statement := /-- Let $A,B$ be Hermitian $N\times N$ matrices that agree outside the row and the column $k$, and let $\operatorname{Im}z\ne0$. Then $\frac1N|\operatorname{tr}(A-z)^{-1}-\operatorname{tr}(B-z)^{-1}|\le\frac2{N|\operatorname{Im}z|}$. -/)
  (proof := /-- The minors without the index $k$ are equal, and removing one index changes the trace by at most $1/|\operatorname{Im}z|$. -/)
  (latexEnv := "lemma")]
private theorem norm_inv_card_mul_trace_sub_le (hz : z.im ≠ 0) (k : n) {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : ∀ i j, i ≠ k → j ≠ k → A i j = B i j) :
    ‖(Fintype.card n : ℂ)⁻¹ * (greenFunction A z).trace -
      (Fintype.card n : ℂ)⁻¹ * (greenFunction B z).trace‖ ≤
      ((2 / (Fintype.card n * |z.im|)).toNNReal : ℝ) := by
  have h1 := hA.norm_trace_greenFunction_sub_trace_greenMinor_le hz {k}
  have h2 := hB.norm_trace_greenFunction_sub_trace_greenMinor_le hz {k}
  rw [← trace_greenMinor] at h1 h2
  have he : greenMinor B {k} z = greenMinor A {k} z :=
    greenMinor_congr fun i hi j hj ↦ (hAB i j (by simpa using hi) (by simpa using hj)).symm
  rw [he, norm_sub_rev] at h2
  rw [Finset.card_singleton, Nat.cast_one, one_mul] at h1 h2
  rw [Real.coe_toNNReal _ (by positivity), ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h1 h2)) (by positivity)).trans_eq ?_
  rw [← two_mul, div_eq_mul_inv, mul_inv]
  ring

/-- **Concentration of the trace of the Green function.** The Stieltjes transform of the empirical
spectral measure is within `ε` of its expectation, up to an event of probability at most
`4 * exp (-N * (ε * Im z) ^ 2 / 4)`. -/
@[blueprint "thm:trace-concentration"
  (title := /-- Concentration of the trace of the Green function -/)
  (statement := /-- Let $H$ be an $N\times N$ matrix of Wigner type, \cref{def:wigner-type}, let $m(z)=\frac1N\operatorname{tr}(H-z)^{-1}$ be the Stieltjes transform of the empirical spectral measure of \cref{def:empirical-spectral-measure}, and $\operatorname{Im}z\ne0$. Then $\mathbb P\bigl(|m(z)-\mathbb E\,m(z)|\ge\varepsilon\bigr)\le4\exp\Bigl(-\frac{N\varepsilon^2(\operatorname{Im}z)^2}4\Bigr)$ for every $\varepsilon\ge0$. -/)
  (proof := /-- Use \cref{thm:empirical-stieltjes}. By \cref{lem:trace-one-row} the function $A\mapsto\frac1N\operatorname{tr}(A-z)^{-1}$ satisfies the hypothesis of \cref{thm:wigner-mcdiarmid} with $c_k=2/(N|\operatorname{Im}z|)$. -/)
  (latexEnv := "theorem")]
theorem IsWignerType.measureReal_norm_resolventTransform_sub_integral_ge_le (h : IsWignerType H P)
    (hz : z.im ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ ‖resolventTransform (h.isHermitian ω).empiricalSpectralMeasure z -
      ∫ ω', resolventTransform (h.isHermitian ω').empiricalSpectralMeasure z ∂P‖} ≤
      4 * Real.exp (-(Fintype.card n * (ε * z.im) ^ 2) / 4) := by
  simp_rw [fun ω ↦ (h.isHermitian ω).resolventTransform_empiricalSpectralMeasure
    ((h.isHermitian ω).isUnit_sub_smul_one hz)]
  refine (h.measureReal_norm_sub_integral_ge_le_of_bounded_differences
    (measurable_inv_card_mul_trace_greenFunction z)
    (fun k A B hA hB hAB ↦ norm_inv_card_mul_trace_sub_le hz k hA hB hAB) hε).trans_eq ?_
  congr 2
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.coe_toNNReal _ (by positivity),
    div_pow, mul_pow, sq_abs]
  rcases eq_or_ne (Fintype.card n : ℝ) 0 with h0 | h0
  · simp [h0]
  · field_simp
    norm_num

end RandomMatrix

end

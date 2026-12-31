/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import ProbLib.RandomMatrix.Model.Covariance

import Architect
import Mathlib.MeasureTheory.Integral.Prod
import ProbLib.Analysis.LpNormBound
import ProbLib.Probability.Concentration.Freezing

/-!
# One observation of a sample against the others

Let `X` be a sample matrix, `RandomMatrix.IsSampleMatrix`, with the covariance matrix `Sig`. Its row
`x` with index `i` is independent of the matrix in which this row is replaced by zero. For a matrix
`A` that is a function of the other rows, the quadratic form `x A x*` therefore has the mean
`tr (A Sig)` and concentrates at it. This is the probabilistic input of every leave-one-out proof.

## Main statements

* `RandomMatrix.IsSampleMatrix.indepFun_row`: one row is independent of the others.
* `RandomMatrix.IsSampleMatrix.eLpNorm_quadForm_sub_trace_le`: concentration of the quadratic form.
* `RandomMatrix.IsSampleMatrix.integral_quadForm_sub_trace`: its expectation.

## Tags

sample covariance matrix, leave-one-out, quadratic form
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace RandomMatrix

variable {Ω m n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq m]

variable {P : Measure Ω} {X : Ω → Matrix m n ℂ} {Sig : Matrix n n ℂ} {K : ℝ}

/-- One row is independent of the matrix in which this row is replaced by zero. -/
@[blueprint "lem:sample-row-independent"
  (title := /-- One row and the others -/)
  (statement := /-- Let $X$ be a sample matrix, \cref{def:sample-matrix}. The row $x_i$ is independent of the matrix $X^{(i)}$ in which this row is replaced by zero. -/)
  (proof := /-- The rows are independent, and $X^{(i)}$ is a measurable function of the other rows. -/)
  (latexEnv := "lemma")]
theorem IsSampleMatrix.indepFun_row (h : IsSampleMatrix X Sig K P) [Finite m] (i : m) :
    IndepFun (fun ω ↦ X ω i) (fun ω ↦ (X ω).updateRow i 0) P := by
  have := Fintype.ofFinite m
  have h1 := h.iIndepFun.indepFun_finset {i} {i}ᶜ disjoint_compl_right
    fun j ↦ measurable_pi_iff.2 (h.measurable j)
  refine (h1.comp (φ := fun x ↦ x ⟨i, mem_singleton_self i⟩)
    (ψ := fun y k ↦ if hk : k = i then 0 else y ⟨k, by simpa using hk⟩) (by fun_prop)
    (measurable_pi_iff.2 fun k ↦ ?_)).congr .rfl (.of_forall fun ω ↦ ?_)
  · split_ifs <;> fun_prop
  · ext k l
    by_cases hk : k = i
    · simp [hk]
    · simp [hk, updateRow_ne]

omit [DecidableEq m] in
-- leanbrowse: supporting = the measurability of a quadratic form
@[blueprint "lem:quad-form-measurable"
  (title := /-- Quadratic forms are measurable -/)
  (statement := /-- Let $A$ be a square matrix and $x$ a vector, both real or both complex. If $A$ and $x$ are measurable functions of a parameter, then so is $xAx^*$. -/)
  (proof := /-- It is a polynomial in the entries. -/)
  (latexEnv := "lemma")]
theorem measurable_quadForm {𝕜 α : Type*} [RCLike 𝕜] [MeasurableSpace α] {A : α → Matrix n n 𝕜}
    (hA : Measurable A) {x : α → n → 𝕜} (hx : Measurable x) :
    Measurable fun a ↦ x a ⬝ᵥ A a *ᵥ star (x a) := by
  have hA' (j k) : Measurable fun a ↦ A a j k := by fun_prop
  have hx' (j) : Measurable fun a ↦ x a j := by fun_prop
  have hs (j) : Measurable fun a ↦ star (x a j) := RCLike.continuous_conj.measurable.comp (hx' j)
  simp only [dotProduct, mulVec, Pi.star_apply]
  fun_prop

omit [DecidableEq m] in
-- leanbrowse: supporting = the measurability of a trace
@[blueprint "lem:trace-mul-measurable"
  (title := /-- Traces are measurable -/)
  (statement := /-- If the matrix $A$ is a measurable function of a parameter, then so is $\operatorname{tr}(AB)$. -/)
  (proof := /-- It is a linear combination of the entries. -/)
  (latexEnv := "lemma")]
theorem measurable_trace_mul {α : Type*} [MeasurableSpace α] {A : α → Matrix n n ℂ}
    (hA : Measurable A) (B : Matrix n n ℂ) : Measurable fun a ↦ (A a * B).trace := by
  have hA' (j k) : Measurable fun a ↦ A a j k := by fun_prop
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  fun_prop

omit [DecidableEq m] in
-- leanbrowse: supporting = the measurability of the sample
@[blueprint "lem:sample-measurable"
  (title := /-- The sample is measurable -/)
  (statement := /-- A sample matrix, \cref{def:sample-matrix}, is a measurable function with values in the space of matrices. -/)
  (proof := /-- Its entries are measurable. -/)
  (latexEnv := "lemma")]
theorem IsSampleMatrix.measurable_sample (h : IsSampleMatrix X Sig K P) : Measurable X :=
  measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 (h.measurable i)

omit [Fintype n] in
-- leanbrowse: supporting = the measurability of the removal of a row
@[blueprint "lem:remove-row-measurable"
  (title := /-- Removing a row is measurable -/)
  (statement := /-- The map which replaces one row of a matrix by zero is measurable. -/)
  (proof := /-- Every entry is a coordinate or zero. -/)
  (latexEnv := "lemma")]
theorem measurable_updateRow_zero (i : m) :
    Measurable fun Y : Matrix m n ℂ ↦ Y.updateRow i 0 := by
  refine measurable_pi_iff.2 fun k ↦ measurable_pi_iff.2 fun l ↦ ?_
  by_cases hk : k = i
  · simp [hk]
  · simp only [updateRow_ne hk]
    fun_prop

variable [Finite m] {A : Matrix m n ℂ → Matrix n n ℂ} {a : ℝ}

/-- Concentration of quadratic forms in one observation. The matrix may depend on the other
observations. -/
@[blueprint "prop:sample-row-quadratic"
  (title := /-- Quadratic forms in one row -/)
  (statement := /-- Let $X$ be a sample matrix with covariance matrix $\Sigma$ and constant $K$, \cref{def:sample-matrix}, and let $A$ be a measurable function of $X^{(i)}$ with values in the matrices of Hilbert--Schmidt norm at most $a$. Then $\|x_iAx_i^*-\operatorname{tr}(A\Sigma)\|_{L^2}\le Ka$. -/)
  (proof := /-- By \cref{lem:sample-row-independent} one may freeze $X^{(i)}$ and use the bound in \cref{def:sample-matrix} for a fixed matrix. -/)
  (latexEnv := "proposition")]
theorem IsSampleMatrix.eLpNorm_quadForm_sub_trace_le (h : IsSampleMatrix X Sig K P) (hK : 0 ≤ K)
    (hA : Measurable A) (ha : ∀ Y, √(∑ j, ∑ k, ‖A Y j k‖ ^ 2) ≤ a) (i : m) :
    eLpNorm (fun ω ↦ X ω i ⬝ᵥ A ((X ω).updateRow i 0) *ᵥ star (X ω i) -
      (A ((X ω).updateRow i 0) * Sig).trace) 2 P ≤ ENNReal.ofReal (K * a) := by
  have := h.iIndepFun.isProbabilityMeasure
  have h1 := (h.indepFun_row i).eLpNorm_comp_prodMk_le (p := 2)
    (F := fun x Y ↦ x ⬝ᵥ A Y *ᵥ star x - (A Y * Sig).trace) (G := fun _ ↦ K * a)
    (measurable_pi_iff.2 (h.measurable i)).aemeasurable
    ((measurable_updateRow_zero i).comp h.measurable_sample).aemeasurable
    ((measurable_quadForm (hA.comp measurable_snd) measurable_fst).sub
      ((measurable_trace_mul hA Sig).comp measurable_snd)) measurable_const two_ne_zero fun Y ↦ by
      have ha0 : 0 ≤ K * a := mul_nonneg hK ((Real.sqrt_nonneg _).trans (ha Y))
      rw [Real.eNorm_of_nonneg ha0]
      exact (h.eLpNorm_quadratic_le i (A Y)).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (ha Y) hK))
  have ha0 : 0 ≤ K * a := mul_nonneg hK ((Real.sqrt_nonneg _).trans (ha 0))
  exact h1.trans (eLpNorm_const_le_ofReal two_ne_zero (Real.norm_of_nonneg ha0).le)

omit [Finite m] [DecidableEq m] in
/-- The expectation of a quadratic form with a fixed matrix. -/
@[blueprint "lem:sample-quadratic-mean"
  (title := /-- The mean for a fixed matrix -/)
  (statement := /-- Let $X$ be a sample matrix with covariance matrix $\Sigma$, \cref{def:sample-matrix}, and $B$ a fixed matrix. Then $\mathbb E\,x_iBx_i^*=\operatorname{tr}(B\Sigma)$. -/)
  (proof := /-- Expand the form and use \cref{lem:sample-entries-integrable}. -/)
  (latexEnv := "lemma")]
theorem IsSampleMatrix.integral_quadForm_const (h : IsSampleMatrix X Sig K P) (B : Matrix n n ℂ)
    (i : m) :
    ∫ ω, (X ω i ⬝ᵥ B *ᵥ star (X ω i) - (B * Sig).trace) ∂P = 0 := by
  have := h.iIndepFun.isProbabilityMeasure
  have hI := h.integrable_conj_mul i
  have h2 (ω : Ω) : X ω i ⬝ᵥ B *ᵥ star (X ω i) =
      ∑ j, ∑ k, B j k * (conj (X ω i k) * X ω i j) := by
    simp only [dotProduct, mulVec, mul_sum, Pi.star_apply, RCLike.star_def]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
  have h3 (j k : n) := (hI j k).const_mul (B j k)
  simp_rw [h2]
  rw [integral_sub (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ h3 j k)
      (integrable_const _), integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ h3 j k]
  simp_rw [integral_finsetSum _ fun k _ ↦ h3 _ k, integral_const_mul, h.integral_mul]
  simp [Matrix.trace, Matrix.mul_apply]

/-- The expectation of a quadratic form in one observation. -/
@[blueprint "prop:sample-row-quadratic-mean"
  (title := /-- The mean of a quadratic form in one row -/)
  (statement := /-- In the situation of \cref{prop:sample-row-quadratic}, $\mathbb E\bigl(x_iAx_i^*-\operatorname{tr}(A\Sigma)\bigr)=0$. -/)
  (proof := /-- By \cref{lem:sample-row-independent} and Fubini's theorem it suffices to integrate over $x_i$ for fixed $X^{(i)}$, which is \cref{lem:sample-quadratic-mean}. -/)
  (latexEnv := "proposition")]
theorem IsSampleMatrix.integral_quadForm_sub_trace (h : IsSampleMatrix X Sig K P) (hK : 0 ≤ K)
    (hA : Measurable A) (ha : ∀ Y, √(∑ j, ∑ k, ‖A Y j k‖ ^ 2) ≤ a) (i : m) :
    ∫ ω, (X ω i ⬝ᵥ A ((X ω).updateRow i 0) *ᵥ star (X ω i) -
      (A ((X ω).updateRow i 0) * Sig).trace) ∂P = 0 := by
  have := h.iIndepFun.isProbabilityMeasure
  let F : (n → ℂ) × Matrix m n ℂ → ℂ := fun p ↦
    p.1 ⬝ᵥ A p.2 *ᵥ star p.1 - (A p.2 * Sig).trace
  have hF : Measurable F := (measurable_quadForm (hA.comp measurable_snd) measurable_fst).sub
    ((measurable_trace_mul hA Sig).comp measurable_snd)
  have h1 : Measurable fun ω ↦ X ω i := measurable_pi_iff.2 (h.measurable i)
  have h2 : Measurable fun ω ↦ (X ω).updateRow i 0 :=
    (measurable_updateRow_zero i).comp h.measurable_sample
  have h3 := (h.indepFun_row i).map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable
  have h4 : Integrable F ((P.map fun ω ↦ X ω i).prod (P.map fun ω ↦ (X ω).updateRow i 0)) := by
    rw [← h3, integrable_map_measure hF.aestronglyMeasurable (h1.prodMk h2).aemeasurable]
    exact (memLp_of_eLpNorm_le two_ne_zero (h.eLpNorm_quadForm_sub_trace_le hK hA ha i)).integrable
      one_le_two
  have h5 : ∫ ω, F (X ω i, (X ω).updateRow i 0) ∂P =
      ∫ p, F p ∂(P.map fun ω ↦ X ω i).prod (P.map fun ω ↦ (X ω).updateRow i 0) := by
    rw [← h3, integral_map (h1.prodMk h2).aemeasurable hF.aestronglyMeasurable]
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) h1.aemeasurable).2 this
  refine h5.trans ((integral_prod_symm _ h4).trans (integral_eq_zero_of_ae (.of_forall fun Y ↦ ?_)))
  dsimp only
  exact (integral_map h1.aemeasurable (f := fun x ↦ F (x, Y))
    (hF.comp measurable_prodMk_right).aestronglyMeasurable).trans
    (h.integral_quadForm_const (A Y) i)

end RandomMatrix

end

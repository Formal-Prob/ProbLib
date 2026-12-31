/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import ProbLib.LinearAlgebra.Resolvent.Minor

import Architect

/-!
# Measurability of the Green function

The Green function is jointly measurable in the matrix and the spectral parameter, without any
assumption on the matrix: where `H - z` is not invertible, its value `0` does not spoil
measurability. The same holds for the Green functions of minors.

## Main statements

* `Matrix.measurable_nonsing_inv`: the matrix inverse is measurable.
* `Measurable.greenFunction`, `Measurable.greenMinor`: the Green function is measurable if the
  matrix and the spectral parameter depend measurably on a further variable. Entries are obtained
  with `Measurable.eval_matrix`.
* `Matrix.exists_measurable_greenMinor_eq`: the Green function of a minor is a measurable function
  of the minor.

## Tags

matrix inverse, measurability, Green function
-/

public section

namespace Matrix

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]

/-- The inverse of a real or complex matrix is a measurable function of the matrix. -/
@[blueprint "lem:matrix-inverse-measurable"
  (title := /-- The matrix inverse is measurable -/)
  (statement := /-- The map $A\mapsto A^{-1}$ on square real or complex matrices, with value $0$ if $A$ is not invertible, is Borel measurable. -/)
  (proof := /-- $A^{-1}=\det(A)^{-1}\operatorname{adj}(A)$ also for singular $A$, with $0^{-1}=0$. The determinant and the adjugate are continuous, and the scalar inverse is measurable. -/)
  (latexEnv := "lemma")]
theorem measurable_nonsing_inv {𝕜 : Type*} [RCLike 𝕜] :
    Measurable (Inv.inv : Matrix n n 𝕜 → Matrix n n 𝕜) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  have hd : Continuous fun A : Matrix n n 𝕜 ↦ A.det := continuous_id.matrix_det
  have ha : Continuous fun A : Matrix n n 𝕜 ↦ A.adjugate i j :=
    continuous_id.matrix_adjugate.matrix_elem i j
  simp only [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact hd.measurable.inv.mul ha.measurable

/-- The Green function of a random matrix at a random spectral parameter is measurable. -/
@[blueprint "thm:green-measurable"
  (title := /-- Measurability of the Green function -/)
  (statement := /-- If $H$ and $\zeta$ are measurable functions with values in the square complex matrices and in $\mathbb C$, then $\omega\mapsto(H(\omega)-\zeta(\omega))^{-1}$ is measurable. In particular $(H,z)\mapsto G(z)$ is jointly measurable. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- Compose the measurable map $\omega\mapsto H(\omega)-\zeta(\omega)$ with the inverse, which is measurable by \cref{lem:matrix-inverse-measurable}. -/)
  (latexEnv := "theorem"), fun_prop]
theorem _root_.Measurable.greenFunction {H : Ω → Matrix n n ℂ} {ζ : Ω → ℂ} (hH : Measurable H)
    (hζ : Measurable ζ) : Measurable fun ω ↦ greenFunction (H ω) (ζ ω) := by
  refine measurable_nonsing_inv.comp (Measurable.of_eval_matrix _ fun i j ↦ ?_)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact hH.eval_matrix.sub (hζ.mul_const _)

/-- The Green function of a minor is a measurable function of the minor. Together with the
independence of entries, this gives the independence of `G⁽ᵀ⁾` and the rows and columns in `T`. -/
@[blueprint "lem:green-minor-measurable-minor"
  (title := /-- Dependence on the minor -/)
  (statement := /-- For every finite set $T$ and every $z$ there is a measurable function $f$ with $G^{(T)}(z)=f(H^{(T)})$ for all square complex matrices $H$, with $G^{(T)}$ from \cref{def:green-minor}. -/)
  (proof := /-- $f$ is the Green function, measurable by \cref{thm:green-measurable}, extended by zeros. -/)
  (latexEnv := "lemma")]
theorem exists_measurable_greenMinor_eq (T : Finset n) (z : ℂ) :
    ∃ f : Matrix {i // i ∉ T} {i // i ∉ T} ℂ → Matrix n n ℂ, Measurable f ∧
      ∀ H, greenMinor H T z = f (H.submatrixCompl T) := by
  refine ⟨fun A ↦ of fun i j ↦ if h : i ∉ T ∧ j ∉ T then
    greenFunction A z ⟨i, h.1⟩ ⟨j, h.2⟩ else 0, Measurable.of_eval_matrix _ fun i j ↦ ?_,
    fun H ↦ rfl⟩
  by_cases h : i ∉ T ∧ j ∉ T
  · simp only [of_apply, h, not_false_eq_true, and_self, dite_true]
    exact (measurable_id.greenFunction measurable_const).eval_matrix
  · simp only [of_apply, h, dite_false]
    exact measurable_const

/-- The Green function of a minor of a random matrix at a random spectral parameter is
measurable. -/
@[blueprint "cor:green-minor-measurable"
  (title := /-- Measurability for minors -/)
  (statement := /-- If $H$ and $\zeta$ are measurable functions with values in the square complex matrices and in $\mathbb C$, then $\omega\mapsto G^{(T)}(\zeta(\omega))$ for the matrix $H(\omega)$ is measurable, with $G^{(T)}$ from \cref{def:green-minor}. -/)
  (proof := /-- \cref{thm:green-measurable} for the minor. The other entries are zero. -/)
  (latexEnv := "corollary"), fun_prop]
theorem _root_.Measurable.greenMinor {H : Ω → Matrix n n ℂ} {ζ : Ω → ℂ} (hH : Measurable H)
    (hζ : Measurable ζ) (T : Finset n) : Measurable fun ω ↦ greenMinor (H ω) T (ζ ω) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  by_cases h : i ∉ T ∧ j ∉ T
  · have hm : Measurable fun ω ↦ (H ω).submatrixCompl T :=
      Measurable.of_eval_matrix _ fun a b ↦ hH.eval_matrix
    simpa [Matrix.greenMinor, h] using (hm.greenFunction hζ).eval_matrix
  · simp only [Matrix.greenMinor, of_apply, h, dite_false]
    exact measurable_const

end Matrix

end

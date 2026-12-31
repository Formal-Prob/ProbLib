/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, The ProbLib contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Architect
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ProbLib.LinearAlgebra.PosDefInverse

/-!
# Lieb's concavity theorem

For a Hermitian matrix `H` the function `A ↦ tr exp (H + log A)` is concave on the positive definite
matrices, over `ℝ` or `ℂ`. Together with Jensen's inequality this controls the trace exponential of
a sum of independent random matrices, see `ProbLib.Probability.Concentration.MatrixBernstein`.

We follow Tropp's reduction to the joint convexity of the relative entropy. The joint convexity is
proved here by elementary means: the relative entropy is an integral of functions of the pair of
matrices, each of which is a supremum of linear functions. Exponential and logarithm are taken in
the sense of the continuous functional calculus.

## Main statements

* `Matrix.PosDef.re_trace_mul_sub_mul_log_add_le`: the variational inequality for `tr exp L`.
* `Matrix.IsHermitian.re_trace_cfc_exp_le`: monotonicity of the trace exponential.
* `Matrix.PosDef.re_trace_mul_log_sub_log_le`: joint convexity of the relative entropy.
* `Matrix.IsHermitian.concaveOn_re_trace_exp_add_log`: Lieb's theorem.

## References

* [E. H. Lieb, *Convex trace functions and the Wigner–Yanase–Dyson conjecture*][lieb1973]
* [J. A. Tropp, *From joint convexity of quantum relative entropy to a concavity theorem of Lieb*]
  [tropp2012joint]

## Sources

Adapted from TauCeti, commit 5d07c80, file `TauCeti/Analysis/Matrix/LiebConcavity.lean`; modified by
the ProbLib contributors. This concerns the statement of Lieb's theorem and its reduction to the
relative entropy. The proof of the joint convexity of the relative entropy is new.
-/

public section

open Filter Finset Topology
open scoped ComplexOrder

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {A B Y L : Matrix n n 𝕜}

/-- The sum of `φ` over pairs of eigenvalues of `A` and `Y`, weighted by the squared overlaps of the
eigenvectors. The weights form a doubly stochastic matrix. -/
private noncomputable def spectralSum (hA : A.IsHermitian) (hY : Y.IsHermitian) (φ : ℝ → ℝ → ℝ) :
    ℝ :=
  ∑ j, ∑ i, ‖((star hA.eigenvectorUnitary * hY.eigenvectorUnitary : unitaryGroup n 𝕜) :
    Matrix n n 𝕜) j i‖ ^ 2 * φ (hA.eigenvalues j) (hY.eigenvalues i)

/-! ### Spectral sums -/

private lemma cfc_eq_mul (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i ↦ (f (hA.eigenvalues i) : 𝕜)) *
        star (hA.eigenvectorUnitary : Matrix n n 𝕜) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- The trace of a product of functions of two Hermitian matrices is a spectral sum. -/
private lemma re_trace_cfc_mul_cfc (hA : A.IsHermitian) (hY : Y.IsHermitian) (g f : ℝ → ℝ) :
    RCLike.re (cfc g A * cfc f Y).trace = spectralSum hA hY fun q p ↦ g q * f p := by
  set V : Matrix n n 𝕜 := (hA.eigenvectorUnitary : Matrix n n 𝕜) with hV
  set U : Matrix n n 𝕜 := (hY.eigenvectorUnitary : Matrix n n 𝕜) with hU
  set M : Matrix n n 𝕜 := star V * U with hM
  have h1 : (cfc g A * cfc f Y).trace = (diagonal (fun j ↦ (g (hA.eigenvalues j) : 𝕜)) *
      (M * diagonal (fun i ↦ (f (hY.eigenvalues i) : 𝕜)) * star M)).trace := by
    rw [cfc_eq_mul hA, cfc_eq_mul hY, ← hV, ← hU, hM, star_mul, star_star]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm V]
    simp only [Matrix.mul_assoc]
  rw [h1]
  have h3 (j : n) : (M * diagonal (fun i ↦ (f (hY.eigenvalues i) : 𝕜)) * star M) j j =
      ∑ i, M j i * f (hY.eigenvalues i) * star (M j i) := by
    rw [Matrix.mul_apply]
    simp only [mul_diagonal, star_apply]
  simp only [trace, diag_apply, diagonal_mul, h3, map_sum, mul_sum, spectralSum]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  change RCLike.re _ = ‖M j i‖ ^ 2 * _
  have h2 : (g (hA.eigenvalues j) : 𝕜) * (M j i * f (hY.eigenvalues i) * star (M j i)) =
      ((‖M j i‖ ^ 2 * (g (hA.eigenvalues j) * f (hY.eigenvalues i)) : ℝ) : 𝕜) := by
    push_cast
    rw [← RCLike.mul_conj, RCLike.star_def]
    ring
  rw [h2, RCLike.ofReal_re]

private lemma re_trace_mul_cfc (hA : A.IsHermitian) (hY : Y.IsHermitian) (f : ℝ → ℝ) :
    RCLike.re (A * cfc f Y).trace = spectralSum hA hY fun q p ↦ q * f p := by
  rw [← re_trace_cfc_mul_cfc hA hY fun q ↦ q, cfc_id' ℝ A hA.isSelfAdjoint]

private lemma re_trace_cfc_right (hA : A.IsHermitian) (hY : Y.IsHermitian) (f : ℝ → ℝ) :
    RCLike.re (cfc f Y).trace = spectralSum hA hY fun _ p ↦ f p := by
  have h := re_trace_cfc_mul_cfc hA hY (fun _ ↦ 1) f
  rw [cfc_const_one ℝ A hA.isSelfAdjoint, one_mul] at h
  simpa only [one_mul] using h

private lemma re_trace_cfc_left (hA : A.IsHermitian) (hY : Y.IsHermitian) (g : ℝ → ℝ) :
    RCLike.re (cfc g A).trace = spectralSum hA hY fun q _ ↦ g q := by
  have h := re_trace_cfc_mul_cfc hA hY g fun _ ↦ 1
  rw [cfc_const_one ℝ Y hY.isSelfAdjoint, mul_one] at h
  simpa only [mul_one] using h

private lemma re_trace_eq_spectralSum (hA : A.IsHermitian) (hY : Y.IsHermitian) :
    RCLike.re Y.trace = spectralSum hA hY fun _ p ↦ p := by
  rw [← re_trace_cfc_right hA hY fun p ↦ p, cfc_id' ℝ Y hY.isSelfAdjoint]

private lemma mul_cfc_log (hY : Y.IsHermitian) :
    Y * cfc Real.log Y = cfc (fun p ↦ p * Real.log p) Y := by
  rw [cfc_mul (fun x ↦ x) Real.log Y continuousOn_id (finite_real_spectrum.continuousOn _),
    cfc_id' ℝ Y hY.isSelfAdjoint]

/-! ### Trace inequalities -/

/-- **Variational inequality for the trace exponential** (Klein's inequality, Gibbs' principle).
There is equality for `Y = exp L`. -/
@[blueprint "lem:gibbs-variational"
  (title := /-- Variational inequality for the trace exponential -/)
  (statement := /-- Let $Y$ be positive definite and $L$ Hermitian. Then $\operatorname{tr}(YL)-\operatorname{tr}(Y\log Y)+\operatorname{tr}Y\le\operatorname{tr}e^L$. -/)
  (proof := /-- Expand all four traces in eigenbases of $Y$ and $L$. The claim follows from $pl-p\log p+p\le e^l$ for $p>0$ and real $l$, which is $1+x\le e^x$ at $x=l-\log p$. -/)
  (latexEnv := "lemma")]
theorem PosDef.re_trace_mul_sub_mul_log_add_le (hY : Y.PosDef) (hL : L.IsHermitian) :
    RCLike.re (Y * L).trace - RCLike.re (Y * cfc Real.log Y).trace + RCLike.re Y.trace ≤
      RCLike.re (cfc Real.exp L).trace := by
  have h1 := re_trace_mul_cfc hY.1 hL fun l ↦ l
  rw [cfc_id' ℝ L hL.isSelfAdjoint] at h1
  have h2 : RCLike.re (Y * cfc Real.log Y).trace =
      spectralSum hY.1 hL fun p _ ↦ p * Real.log p := by
    rw [← re_trace_cfc_left hY.1 hL, mul_cfc_log hY.1]
  have h3 := re_trace_cfc_left hY.1 hL fun p ↦ p
  rw [cfc_id' ℝ Y hY.1.isSelfAdjoint] at h3
  rw [h1, h2, h3, re_trace_cfc_right hY.1 hL]
  simp only [spectralSum, ← sum_sub_distrib, ← sum_add_distrib, ← mul_sub, ← mul_add]
  refine sum_le_sum fun j _ ↦ sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hp := hY.eigenvalues_pos j
  set p := hY.1.eigenvalues j
  set l := hL.eigenvalues i
  have h4 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (l - Real.log p)) hp.le
  rw [Real.exp_sub, Real.exp_log hp, mul_div_cancel₀ _ hp.ne'] at h4
  linarith

/-! ### The relative entropy -/

/-- The trace of `Z* D Z` for a real diagonal matrix `D`. -/
private lemma re_trace_star_mul_diagonal_mul (d : n → ℝ) (Z : Matrix n n 𝕜) :
    RCLike.re (star Z * (diagonal (fun i ↦ (d i : 𝕜)) * Z)).trace =
      ∑ j, ∑ i, d j * ‖Z j i‖ ^ 2 := by
  have hZ (r : ℝ) (z : 𝕜) : RCLike.re (star z * (r * z)) = r * ‖z‖ ^ 2 := by
    rw [mul_left_comm, RCLike.re_ofReal_mul, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
      RCLike.ofReal_re]
  rw [sum_comm]
  simp only [trace, diag_apply, Matrix.mul_apply (M := star Z), star_apply, diagonal_mul,
    map_sum, hZ]

/-- The trace of `Z* M D` for a real diagonal matrix `D`. -/
private lemma re_trace_star_mul_mul_diagonal (d : n → ℝ) (Z M : Matrix n n 𝕜) :
    RCLike.re (star Z * (M * diagonal (fun i ↦ (d i : 𝕜)))).trace =
      ∑ j, ∑ i, RCLike.re (star (Z j i) * M j i) * d i := by
  rw [sum_comm]
  simp only [trace, diag_apply, Matrix.mul_apply (M := star Z), star_apply, mul_diagonal, map_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, mul_comm, RCLike.re_ofReal_mul, mul_comm]

/-- The quadratic functional `2 tr(X* Y) - tr(X* A X) - s tr(X Y X*)` in eigenbases of `A` and `Y`.
-/
private lemma re_trace_quadratic_eq (hA : A.IsHermitian) (hY : Y.IsHermitian) (s : ℝ)
    (Z : Matrix n n 𝕜) {X : Matrix n n 𝕜}
    (hX : X = hA.eigenvectorUnitary * Z * star (hY.eigenvectorUnitary : Matrix n n 𝕜)) :
    2 * RCLike.re (star X * Y).trace - RCLike.re (star X * A * X).trace -
        s * RCLike.re (X * Y * star X).trace =
      ∑ j, ∑ i, (2 * RCLike.re (star (Z j i) * ((star hA.eigenvectorUnitary *
        hY.eigenvectorUnitary : unitaryGroup n 𝕜) : Matrix n n 𝕜) j i) * hY.eigenvalues i -
        (hA.eigenvalues j + s * hY.eigenvalues i) * ‖Z j i‖ ^ 2) := by
  set V : Matrix n n 𝕜 := (hA.eigenvectorUnitary : Matrix n n 𝕜) with hV
  set U : Matrix n n 𝕜 := (hY.eigenvectorUnitary : Matrix n n 𝕜) with hU
  set M : Matrix n n 𝕜 := star V * U with hM
  have hVV (B : Matrix n n 𝕜) : star V * (V * B) = B := by
    rw [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' (B : Matrix n n 𝕜) : star U * (U * B) = B := by
    rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hVV' : star V * V = 1 := Unitary.coe_star_mul_self _
  have hA' := cfc_eq_mul hA fun x ↦ x
  have hY' := cfc_eq_mul hY fun x ↦ x
  rw [cfc_id' ℝ A hA.isSelfAdjoint, ← hV] at hA'
  rw [cfc_id' ℝ Y hY.isSelfAdjoint, ← hU] at hY'
  set D := diagonal fun i ↦ (hA.eigenvalues i : 𝕜)
  set E := diagonal fun i ↦ (hY.eigenvalues i : 𝕜)
  have hXs : star X = U * star Z * star V := by
    rw [hX, star_mul, star_mul, star_star, Matrix.mul_assoc]
  have h1 : (star X * Y).trace = (star Z * (M * E)).trace := by
    rw [hXs, hY', trace_mul_comm]
    simp only [Matrix.mul_assoc, hM]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc, hUU']
  have h2 : (star X * A * X).trace = (star Z * (D * Z)).trace := by
    rw [hXs, hA', hX, trace_mul_comm]
    simp only [Matrix.mul_assoc, hUU']
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc, hVV, hVV', Matrix.mul_one]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h3 : (X * Y * star X).trace = (Z * (E * star Z)).trace := by
    rw [hXs, hY', hX, trace_mul_comm]
    simp only [Matrix.mul_assoc, hVV]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc, hUU, hUU', Matrix.mul_one]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h1' : RCLike.re (star X * Y).trace =
      ∑ j, ∑ i, RCLike.re (star (Z j i) * M j i) * hY.eigenvalues i := by
    rw [h1, re_trace_star_mul_mul_diagonal]
  have h3' : RCLike.re (X * Y * star X).trace = ∑ j, ∑ i, hY.eigenvalues i * ‖Z j i‖ ^ 2 := by
    have h := re_trace_star_mul_diagonal_mul hY.eigenvalues (star Z)
    rw [star_star] at h
    rw [h3, h, sum_comm]
    simp only [star_apply, norm_star]
  rw [h1', h2, re_trace_star_mul_diagonal_mul, h3']
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  change _ = 2 * RCLike.re (star (Z j i) * M j i) * _ - _
  ring

private lemma two_mul_re_sub_le (z m : 𝕜) {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    2 * RCLike.re (star z * m) * p - c * ‖z‖ ^ 2 ≤ ‖m‖ ^ 2 * (p ^ 2 / c) := by
  have h1 : RCLike.re (star z * m) ≤ ‖z‖ * ‖m‖ := by
    simpa using RCLike.re_le_norm (star z * m)
  rw [← mul_div_assoc, le_div_iff₀ hc]
  nlinarith [sq_nonneg (c * ‖z‖ - p * ‖m‖), mul_le_mul_of_nonneg_left h1 (mul_pos hp hc).le]

private lemma two_mul_re_sub_eq (m : 𝕜) {p c : ℝ} (hc : 0 < c) :
    2 * RCLike.re (star (((p / c : ℝ) : 𝕜) * m) * m) * p - c * ‖((p / c : ℝ) : 𝕜) * m‖ ^ 2 =
      ‖m‖ ^ 2 * (p ^ 2 / c) := by
  have h1 : star (((p / c : ℝ) : 𝕜) * m) * m = ((p / c * ‖m‖ ^ 2 : ℝ) : 𝕜) := by
    push_cast
    rw [star_mul', RCLike.star_def, map_div₀, RCLike.conj_ofReal,
      RCLike.conj_ofReal, mul_assoc, RCLike.conj_mul]
  rw [h1, RCLike.ofReal_re, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]
  field_simp
  ring

/-- The functional of `re_trace_quadratic_eq` is at most the spectral sum of `p ^ 2 / (q + s * p)`.
It is linear in the pair `(A, Y)`, which gives the convexity of its supremum over `X`. -/
private lemma re_trace_le_spectralSum (hA : A.PosDef) (hY : Y.PosDef) {s : ℝ} (hs : 0 ≤ s)
    (X : Matrix n n 𝕜) :
    2 * RCLike.re (star X * Y).trace - RCLike.re (star X * A * X).trace -
        s * RCLike.re (X * Y * star X).trace ≤
      spectralSum hA.1 hY.1 fun q p ↦ p ^ 2 / (q + s * p) := by
  set V := hA.1.eigenvectorUnitary
  set U := hY.1.eigenvectorUnitary
  have hX : X = V * (star (V : Matrix n n 𝕜) * X * U) * star (U : Matrix n n 𝕜) := by
    have h1 : (V : Matrix n n 𝕜) * star (V : Matrix n n 𝕜) = 1 := Unitary.coe_mul_star_self _
    have h2 : (U : Matrix n n 𝕜) * star (U : Matrix n n 𝕜) = 1 := Unitary.coe_mul_star_self _
    simp only [Matrix.mul_assoc, h2, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [re_trace_quadratic_eq hA.1 hY.1 s _ hX]
  refine sum_le_sum fun j _ ↦ sum_le_sum fun i _ ↦ ?_
  have hp := hY.eigenvalues_pos i
  exact two_mul_re_sub_le _ _ hp (add_pos_of_pos_of_nonneg (hA.eigenvalues_pos j)
    (mul_nonneg hs hp.le))

private lemma exists_re_trace_eq_spectralSum (hA : A.PosDef) (hY : Y.PosDef) {s : ℝ}
    (hs : 0 ≤ s) : ∃ X : Matrix n n 𝕜,
    2 * RCLike.re (star X * Y).trace - RCLike.re (star X * A * X).trace -
        s * RCLike.re (X * Y * star X).trace =
      spectralSum hA.1 hY.1 fun q p ↦ p ^ 2 / (q + s * p) := by
  refine ⟨_, (re_trace_quadratic_eq hA.1 hY.1 s (of fun j i ↦
    ((hY.1.eigenvalues i / (hA.1.eigenvalues j + s * hY.1.eigenvalues i) : ℝ) : 𝕜) *
      ((star hA.1.eigenvectorUnitary * hY.1.eigenvectorUnitary : unitaryGroup n 𝕜) :
        Matrix n n 𝕜) j i) rfl).trans ?_⟩
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
  exact two_mul_re_sub_eq _ (add_pos_of_pos_of_nonneg (hA.eigenvalues_pos j)
    (mul_nonneg hs (hY.eigenvalues_pos i).le))

private lemma integral_sq_div {q p : ℝ} (hq : 0 < q) (hp : 0 < p) {T : ℝ} (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, p ^ 2 / (q + s * p) = p * Real.log (q + T * p) - p * Real.log q := by
  have h1 (s : ℝ) (hs : s ∈ Set.uIcc 0 T) : HasDerivAt (fun s ↦ p * Real.log (q + s * p))
      (p ^ 2 / (q + s * p)) s := by
    rw [Set.uIcc_of_le hT] at hs
    have h2 : q + s * p ≠ 0 := by have := mul_nonneg hs.1 hp.le; positivity
    have h3 := ((((hasDerivAt_id s).mul_const p).const_add q).log h2).const_mul p
    refine h3.congr_deriv ?_
    simp only [id]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1]
  · simp
  · refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
    rw [Set.uIcc_of_le hT] at hs
    have h2 : q + s * p ≠ 0 := by have := mul_nonneg hs.1 hp.le; positivity
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))

private lemma intervalIntegrable_sq_div {q p : ℝ} (hq : 0 < q) (hp : 0 < p) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun s ↦ p ^ 2 / (q + s * p)) MeasureTheory.volume 0 T := by
  refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
  rw [Set.uIcc_of_le hT] at hs
  have h2 : q + s * p ≠ 0 := by have := mul_nonneg hs.1 hp.le; positivity
  exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))

omit [DecidableEq n] in
private lemma intervalIntegrable_sum {f : n → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun s ↦ ∑ i, f i s) MeasureTheory.volume a b := by
  convert IntervalIntegrable.sum univ fun i _ ↦ h i using 1
  ext s
  rw [Finset.sum_apply]

private lemma intervalIntegrable_spectralRow (hA : A.PosDef) (hY : Y.PosDef) {T : ℝ}
    (hT : 0 ≤ T) (j : n) : IntervalIntegrable (fun s ↦ ∑ i,
      ‖((star hA.1.eigenvectorUnitary * hY.1.eigenvectorUnitary : unitaryGroup n 𝕜) :
        Matrix n n 𝕜) j i‖ ^ 2 *
        (hY.1.eigenvalues i ^ 2 / (hA.1.eigenvalues j + s * hY.1.eigenvalues i)))
      MeasureTheory.volume 0 T := by
  exact intervalIntegrable_sum fun i ↦
    (intervalIntegrable_sq_div (hA.eigenvalues_pos j) (hY.eigenvalues_pos i) hT).const_mul _

private lemma intervalIntegrable_spectralSum (hA : A.PosDef) (hY : Y.PosDef) {T : ℝ}
    (hT : 0 ≤ T) : IntervalIntegrable
      (fun s ↦ spectralSum hA.1 hY.1 fun q p ↦ p ^ 2 / (q + s * p)) MeasureTheory.volume 0 T := by
  exact intervalIntegrable_sum fun j ↦ intervalIntegrable_spectralRow hA hY hT j

private lemma integral_spectralSum (hA : A.PosDef) (hY : Y.PosDef) {T : ℝ} (hT : 0 < T) :
    ∫ s in (0 : ℝ)..T, spectralSum hA.1 hY.1 (fun q p ↦ p ^ 2 / (q + s * p)) =
      spectralSum hA.1 hY.1 (fun q p ↦ p * Real.log (q / T + p) - p * Real.log q) +
        Real.log T * RCLike.re Y.trace := by
  have hi (j i : n) := intervalIntegrable_sq_div (hA.eigenvalues_pos j) (hY.eigenvalues_pos i) hT.le
  have hj (j : n) := intervalIntegrable_spectralRow hA hY hT.le j
  rw [re_trace_eq_spectralSum hA.1 hY.1]
  simp only [spectralSum]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ hj j, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ (hi j i).const_mul _, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have hq := hA.eigenvalues_pos j
  have hp := hY.eigenvalues_pos i
  rw [intervalIntegral.integral_const_mul, integral_sq_div hq hp hT.le]
  set q := hA.1.eigenvalues j
  set p := hY.1.eigenvalues i
  have h2 : q + T * p = (q / T + p) * T := by field_simp
  rw [h2, Real.log_mul (by positivity) hT.ne']
  ring

private lemma tendsto_integral_spectralSum (hA : A.PosDef) (hY : Y.PosDef) :
    Tendsto (fun T : ℝ ↦ (∫ s in (0 : ℝ)..T, spectralSum hA.1 hY.1 fun q p ↦ p ^ 2 / (q + s * p)) -
      Real.log T * RCLike.re Y.trace) atTop
      (𝓝 (RCLike.re (Y * (cfc Real.log Y - cfc Real.log A)).trace)) := by
  have h1 : RCLike.re (Y * (cfc Real.log Y - cfc Real.log A)).trace =
      spectralSum hA.1 hY.1 fun q p ↦ p * Real.log (0 + p) - p * Real.log q := by
    have h2 := re_trace_cfc_right hA.1 hY.1 fun p ↦ p * Real.log p
    rw [← mul_cfc_log hY.1] at h2
    have h3 := re_trace_cfc_mul_cfc hA.1 hY.1 Real.log fun p ↦ p
    rw [cfc_id' ℝ Y hY.1.isSelfAdjoint] at h3
    rw [mul_sub, trace_sub, map_sub, h2, trace_mul_comm Y, h3]
    simp only [spectralSum, ← sum_sub_distrib, ← mul_sub, zero_add, mul_comm (Real.log _)]
  rw [h1]
  refine Tendsto.congr' (f₁ := fun T : ℝ ↦
    spectralSum hA.1 hY.1 fun q p ↦ p * Real.log (q / T + p) - p * Real.log q) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with T hT
    rw [integral_spectralSum hA hY hT, add_sub_cancel_right]
  · unfold spectralSum
    refine tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun i _ ↦ ?_
    have hp := hY.eigenvalues_pos i
    refine ((((tendsto_const_nhds.div_atTop tendsto_id).add_const _).log ?_).const_mul _
      |>.sub_const _).const_mul _
    rw [zero_add]
    exact hp.ne'

/-- **Joint convexity of the relative entropy** `tr (Y (log Y - log A))`. The last two hypotheses
follow from the others unless `a = b = 0`. -/
@[blueprint "thm:relative-entropy-convex"
  (title := /-- Joint convexity of the relative entropy -/)
  (statement := /-- For positive definite matrices put $D(Y,A)=\operatorname{tr}\bigl(Y(\log Y-\log A)\bigr)$. If $a,b\ge0$ are not both zero, then $D(aY_1+bY_2,aA_1+bA_2)\le aD(Y_1,A_1)+bD(Y_2,A_2)$. -/)
  (proof := /-- For $s\ge0$ let $Q_s(Y,A)=\sup_X\bigl(2\operatorname{Re}\operatorname{tr}(X^*Y)-\operatorname{tr}(X^*AX)-s\operatorname{tr}(XYX^*)\bigr)$. This is a supremum of linear functions of $(Y,A)$, hence convex and homogeneous. In eigenbases $Q_s(Y,A)=\sum_{i,j}|\langle v_j,u_i\rangle|^2\frac{p_i^2}{q_j+sp_i}$, where $p_i,u_i$ and $q_j,v_j$ are the eigenvalues and eigenvectors of $Y$ and $A$, and the supremum is attained. Since $\int_0^T\frac{p^2}{q+sp}\,ds=p\log\frac{q+Tp}q$, the relative entropy is the limit of $\int_0^TQ_s\,ds-\log T\operatorname{tr}Y$ as $T\to\infty$. -/)
  (latexEnv := "theorem")]
theorem PosDef.re_trace_mul_log_sub_log_le {A₁ A₂ Y₁ Y₂ : Matrix n n 𝕜} (hA₁ : A₁.PosDef)
    (hA₂ : A₂.PosDef) (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : (a • A₁ + b • A₂).PosDef) (hY : (a • Y₁ + b • Y₂).PosDef) :
    RCLike.re ((a • Y₁ + b • Y₂) *
        (cfc Real.log (a • Y₁ + b • Y₂) - cfc Real.log (a • A₁ + b • A₂))).trace ≤
      a * RCLike.re (Y₁ * (cfc Real.log Y₁ - cfc Real.log A₁)).trace +
        b * RCLike.re (Y₂ * (cfc Real.log Y₂ - cfc Real.log A₂)).trace := by
  refine le_of_tendsto_of_tendsto (tendsto_integral_spectralSum hA hY)
    (((tendsto_integral_spectralSum hA₁ hY₁).const_mul a).add
      ((tendsto_integral_spectralSum hA₂ hY₂).const_mul b)) ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  have h1 : ∫ s in (0 : ℝ)..T, spectralSum hA.1 hY.1 (fun q p ↦ p ^ 2 / (q + s * p)) ≤
      ∫ s in (0 : ℝ)..T, (a * spectralSum hA₁.1 hY₁.1 (fun q p ↦ p ^ 2 / (q + s * p)) +
        b * spectralSum hA₂.1 hY₂.1 (fun q p ↦ p ^ 2 / (q + s * p))) := by
    refine intervalIntegral.integral_mono_on hT (intervalIntegrable_spectralSum hA hY hT)
      (((intervalIntegrable_spectralSum hA₁ hY₁ hT).const_mul a).add
        ((intervalIntegrable_spectralSum hA₂ hY₂ hT).const_mul b)) fun s hs ↦ ?_
    obtain ⟨X, hX⟩ := exists_re_trace_eq_spectralSum hA hY hs.1
    have h2 := mul_le_mul_of_nonneg_left (re_trace_le_spectralSum hA₁ hY₁ hs.1 X) ha
    have h3 := mul_le_mul_of_nonneg_left (re_trace_le_spectralSum hA₂ hY₂ hs.1 X) hb
    rw [← hX]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, trace_add, trace_smul, map_add,
      RCLike.smul_re]
    linarith
  rw [intervalIntegral.integral_add ((intervalIntegrable_spectralSum hA₁ hY₁ hT).const_mul a)
    ((intervalIntegrable_spectralSum hA₂ hY₂ hT).const_mul b), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h1
  simp only [trace_add, trace_smul, map_add, RCLike.smul_re]
  linarith

/-! ### Lieb's theorem -/

omit [Fintype n] [DecidableEq n] in
/-- The positive definite matrices form a convex set. -/
-- leanbrowse: supporting = positive definite matrices
@[blueprint "lem:posdef-convex"
  (title := /-- Convexity of the positive definite matrices -/)
  (statement := /-- The positive definite matrices form a convex set. -/)
  (proof := /-- Sums and positive multiples of positive definite matrices are positive definite. -/)
  (latexEnv := "lemma")]
theorem convex_setOf_posDef : Convex ℝ {A : Matrix n n 𝕜 | A.PosDef} := by
  intro A hA B hB a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hA hB ⊢
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    simpa [hab] using hB
  · exact (hA.smul ha).add_posSemidef (hB.posSemidef.smul hb)

/-- The exponential of a Hermitian matrix is positive definite. -/
-- leanbrowse: supporting = exponential and logarithm of matrices
@[blueprint "lem:posdef-exp"
  (title := /-- The exponential is positive definite -/)
  (statement := /-- If $A$ is Hermitian, then $e^A$ is positive definite. -/)
  (proof := /-- The eigenvalues of $e^A$ are exponentials of those of $A$. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.posDef_cfc_exp (hA : A.IsHermitian) : (cfc Real.exp A).PosDef := by
  have h : (cfc Real.exp A).IsHermitian := cfc_predicate Real.exp A
  refine h.posDef_iff_eigenvalues_pos.2 fun i ↦ ?_
  have h1 := h.eigenvalues_mem_spectrum_real i
  rw [cfc_map_spectrum Real.exp A (ha := hA.isSelfAdjoint)
    (hf := Real.continuous_exp.continuousOn)] at h1
  obtain ⟨x, -, hx⟩ := h1
  exact (Real.exp_pos x).trans_eq hx

/-- The logarithm inverts the exponential on Hermitian matrices. -/
-- leanbrowse: supporting = exponential and logarithm of matrices
@[blueprint "lem:log-exp"
  (title := /-- Logarithm of the exponential -/)
  (statement := /-- If $A$ is Hermitian, then $\log e^A=A$. -/)
  (proof := /-- Functional calculus. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.cfc_log_cfc_exp (hA : A.IsHermitian) :
    cfc Real.log (cfc Real.exp A) = A := by
  rw [← cfc_comp' Real.log Real.exp A
    (Set.Finite.continuousOn (finite_real_spectrum.image _) _)
    Real.continuous_exp.continuousOn hA.isSelfAdjoint]
  simp only [Real.log_exp]
  exact cfc_id' ℝ A hA.isSelfAdjoint

/-- The trace of the exponential is monotone in the Loewner order. -/
@[blueprint "lem:trace-exp-mono"
  (title := /-- Monotonicity of the trace exponential -/)
  (statement := /-- Let $A\le B$ be Hermitian matrices. Then $\operatorname{tr}e^A\le\operatorname{tr}e^B$. -/)
  (proof := /-- Use \cref{lem:gibbs-variational} with $Y=e^A$ and $L=B$. By \cref{lem:log-exp} the left-hand side is $\operatorname{tr}(e^A(B-A))+\operatorname{tr}e^A$, and the trace of a product of two positive semidefinite matrices is non-negative by \cref{lem:trace-psd-mul}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.re_trace_cfc_exp_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : (B - A).PosSemidef) :
    RCLike.re (cfc Real.exp A).trace ≤ RCLike.re (cfc Real.exp B).trace := by
  have h1 := hA.posDef_cfc_exp.re_trace_mul_sub_mul_log_add_le hB
  have h2 := (RCLike.nonneg_iff.1 (hA.posDef_cfc_exp.posSemidef.trace_mul_nonneg h)).1
  rw [hA.cfc_log_cfc_exp] at h1
  rw [mul_sub, trace_sub, map_sub] at h2
  linarith

/-- **Lieb's concavity theorem.** For a Hermitian matrix `H` the map `A ↦ tr exp (H + log A)` is
concave on the positive definite matrices. -/
@[blueprint "thm:lieb"
  (title := /-- Lieb's concavity theorem -/)
  (statement := /-- Let $H$ be a Hermitian matrix. The function $A\mapsto\operatorname{tr}\exp(H+\log A)$ is concave on the set of positive definite matrices. -/)
  (proof := /-- (Tropp.) Let $Z_i=\exp(H+\log A_i)$, $Y=aZ_1+bZ_2$ and $A=aA_1+bA_2$ with $a+b=1$. These are positive definite by \cref{lem:posdef-exp} and \cref{lem:posdef-convex}. By \cref{lem:gibbs-variational} with $L=H+\log A$, $\operatorname{tr}\exp(H+\log A)\ge\operatorname{tr}(YH)-\operatorname{tr}(Y(\log Y-\log A))+\operatorname{tr}Y$. By \cref{thm:relative-entropy-convex} the relative entropy is at most $a\operatorname{tr}(Z_1(\log Z_1-\log A_1))+b\operatorname{tr}(Z_2(\log Z_2-\log A_2))$, which equals $\operatorname{tr}(YH)$ by \cref{lem:log-exp}. So the right-hand side is at least $\operatorname{tr}Y$. -/)
  (latexEnv := "theorem")]
theorem IsHermitian.concaveOn_re_trace_exp_add_log {H : Matrix n n 𝕜} (hH : H.IsHermitian) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosDef}
      fun A ↦ RCLike.re (cfc Real.exp (H + cfc Real.log A)).trace := by
  refine ⟨convex_setOf_posDef, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  have hA := convex_setOf_posDef hA₁ hA₂ ha hb hab
  simp only [Set.mem_ofPred_eq] at hA hA₁ hA₂
  have hL (A : Matrix n n 𝕜) : (H + cfc Real.log A).IsHermitian :=
    hH.add (cfc_predicate Real.log A)
  have hY := convex_setOf_posDef (hL A₁).posDef_cfc_exp (hL A₂).posDef_cfc_exp ha hb hab
  simp only [Set.mem_ofPred_eq] at hY
  have hJ := PosDef.re_trace_mul_log_sub_log_le hA₁ hA₂ (hL A₁).posDef_cfc_exp
    (hL A₂).posDef_cfc_exp ha hb hA hY
  rw [(hL A₁).cfc_log_cfc_exp, (hL A₂).cfc_log_cfc_exp, add_sub_cancel_right,
    add_sub_cancel_right] at hJ
  have hV := hY.re_trace_mul_sub_mul_log_add_le (hL (a • A₁ + b • A₂))
  simp only [mul_add, mul_sub, add_mul, smul_mul_assoc, trace_add, trace_sub, trace_smul, map_add,
    map_sub, RCLike.smul_re, smul_eq_mul] at hJ hV ⊢
  linarith

end Matrix

end

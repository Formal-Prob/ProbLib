/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.MetricSpace.Lipschitz

import Architect
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import ProbLib.Analysis.Mollification
import ProbLib.Probability.MomentInequality

/-!
# Bounds for comparing expectations

We pass from smooth tests to bounded Lipschitz tests of random vectors. For Gaussian
interpolation we also bound the change in standard deviation and the variance added
in a short time.

## Main statements

* `MeasureTheory.exists_forall_abs_integral_sub_le_of_smooth_tests` compares random vectors.
* `MeasureTheory.abs_integral_prod_sub_le_of_measure_compl_le` averages a conditional estimate.
* `MeasureTheory.abs_integral_le_of_abs_le` bounds a single expectation.
* `Real.abs_sqrt_sq_add_sub_le` bounds the increase in standard deviation.
* `Real.half_le_one_sub_exp_neg` bounds the fraction of variance replaced.

## Tags

probability, expectation, Lipschitz test, Gaussian interpolation
-/

public section

open scoped NNReal

namespace Real

/-- Adding variance `t` increases a positive standard deviation `a` by at most `t / a`. -/
-- leanbrowse: supporting = Gaussian comparison
@[blueprint "lem:sqrt-sum-variance"
  (title := /-- A small change of the variance -/)
  (statement := /-- If $a>0$ and $t\ge0$, then $|\sqrt{a^2+t}-a|\le t/a$. -/)
  (proof := /-- $a^2+t\le(a+t/a)^2$. -/)
  (latexEnv := "lemma")]
theorem abs_sqrt_sq_add_sub_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    |√(a ^ 2 + t) - a| ≤ t / a := by
  rw [abs_of_nonneg (sub_nonneg.2 (Real.le_sqrt_of_sq_le (by linarith))), sub_le_iff_le_add]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg (t / a), div_mul_cancel₀ t ha.ne']

/-- A lower bound for `1 - exp (-ρ)`. -/
-- leanbrowse: supporting = Gaussian interpolation
@[blueprint "lem:one-minus-exponential-lower"
  (title := /-- A lower bound for the exponential function -/)
  (statement := /-- If $0\le\rho\le\frac12$, then $\frac\rho2\le1-e^{-\rho}$. -/)
  (proof := /-- $e^{-\rho}\le\frac1{1+\rho}\le1-\frac\rho2$. -/)
  (latexEnv := "lemma")]
theorem half_le_one_sub_exp_neg {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) :
    ρ / 2 ≤ 1 - Real.exp (-ρ) := by
  have h := Real.add_one_le_exp ρ
  have h' : Real.exp (-ρ) ≤ (ρ + 1)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by linarith) h
  have h'' : (ρ + 1)⁻¹ ≤ 1 - ρ / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  linarith

end Real

namespace MeasureTheory

/-- The expectation of a bounded function. -/
-- leanbrowse: supporting = Gaussian comparison
@[blueprint "lem:bounded-expectation"
  (title := /-- Expectation of a bounded function -/)
  (statement := /-- On a probability space, if $|f|\le B$, then $|Ef|\le B$. -/)
  (proof := /-- The measure has mass one. -/)
  (latexEnv := "lemma")]
theorem abs_integral_le_of_abs_le {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {B : ℝ} (h : ∀ ω, |f ω| ≤ B) : |∫ ω, f ω ∂P| ≤ B := by
  simpa using norm_integral_le_of_norm_le_const (.of_forall h : ∀ᵐ ω ∂P, ‖f ω‖ ≤ B)

/-- A comparison of conditional expectations on a likely event gives a comparison on the product
space. The likely event need not be measurable. -/
-- leanbrowse: supporting = averaging conditional estimates
@[blueprint "lem:average-conditional-estimate"
  (title := /-- Averaging a conditional estimate -/)
  (statement := /-- Let $P,P'$ be probability measures, $g$ measurable on the product with $|g|\le B$, $|I|\le B$ and $R,\varepsilon\ge0$. If $|\int g(\omega,w)\,dP'(w)-I|\le R$ for all $\omega$ outside a set of outer probability at most $\varepsilon$, then $|\int g\,d(P\otimes P')-I|\le R+2B\varepsilon$. -/)
  (proof := /-- Apply Fubini and \cref{lem:expectation-from-likely-property}. On the exceptional set the difference is at most $2B$ by \cref{lem:bounded-expectation}. -/)
  (latexEnv := "lemma")]
theorem abs_integral_prod_sub_le_of_measure_compl_le {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {g : Ω × Ω' → ℝ} {R I B ε : ℝ} (hg : Measurable g)
    (hB : ∀ ω, |g ω| ≤ B) (hI : |I| ≤ B) (hR : 0 ≤ R) (hε : 0 ≤ ε) {p : Ω → Prop}
    (hp : P {ω | p ω}ᶜ ≤ ENNReal.ofReal ε) (hc : ∀ ω, p ω → |∫ w, g (ω, w) ∂P' - I| ≤ R) :
    |∫ ω, g ω ∂P.prod P' - I| ≤ R + 2 * B * ε := by
  have hi : Integrable g (P.prod P') := .of_bound hg.aestronglyMeasurable B (.of_forall hB)
  have h := abs_integral_le_of_measure_compl_le (M := 2 * B)
    (x := fun ω ↦ ∫ w, g (ω, w) ∂P' - I) hp hε hR hc fun ω ↦
      (abs_sub _ _).trans ((add_le_add (abs_integral_le_of_abs_le fun _ ↦ hB _) hI).trans
        (by linarith))
  rwa [integral_sub hi.integral_prod_left (integrable_const I), integral_const, probReal_univ,
    one_smul, ← integral_prod _ hi] at h

/-- Smoothing at radius `h` transfers a smooth comparison to Lipschitz tests
of two measurable random vectors on a probability space. -/
@[blueprint "lem:lipschitz-eigenvalue-statistics"
  (title := /-- Lipschitz tests of random vectors -/)
  (statement := /-- For each $m$ there is $D>0$ with the following property. Let $U,V$ be measurable random vectors in $\mathbb R^m$ on a probability space. Let $0<h\le1$. Suppose $|\mathbb EG(U)-\mathbb EG(V)|\le Lh^4$ whenever $G$ is $C^3$ with derivatives of orders zero through three bounded by $L$. Then for $K$-Lipschitz $F$ with $|F|\le B$ the difference is at most $(2K+DB)h$. -/)
  (proof := /-- Smooth $F$ at radius $h$ by \cref{lem:lipschitz-approximation-derivatives}. Each replacement costs $Kh$ by \cref{lem:bounded-expectation}, and the smooth comparison costs $(DB/h^3)h^4$. -/)
  (latexEnv := "lemma")]
theorem exists_forall_abs_integral_sub_le_of_smooth_tests.{v} (m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {U V : Ω → Fin m → ℝ} {h : ℝ},
      Measurable U → Measurable V → 0 < h → h ≤ 1 →
      (∀ {G : (Fin m → ℝ) → ℝ} {L : ℝ}, ContDiff ℝ 3 G →
        (∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i G x‖ ≤ L) →
        |∫ ω, G (U ω) ∂P - ∫ ω, G (V ω) ∂P| ≤ L * h ^ 4) →
      ∀ {F : (Fin m → ℝ) → ℝ} {K : ℝ≥0} {B : ℝ}, LipschitzWith K F → (∀ x, |F x| ≤ B) →
        |∫ ω, F (U ω) ∂P - ∫ ω, F (V ω) ∂P| ≤ (2 * K + D * B) * h := by
  obtain ⟨D, hD, smooth⟩ := LipschitzWith.exists_contDiff_near (Fin m → ℝ) 3
  refine ⟨D, hD, ?_⟩
  intro Ω _ P _ U V h hU hV hh hh1 compare F K B hF hB
  obtain ⟨G, hG, near, deriv⟩ := smooth hF hB hh hh1
  have replace (W : Ω → Fin m → ℝ) (hW : Measurable W) :
      |∫ ω, G (W ω) ∂P - ∫ ω, F (W ω) ∂P| ≤ K * h := by
    have iG : Integrable (fun ω ↦ G (W ω)) P := .of_bound
      (hG.continuous.measurable.comp hW).aestronglyMeasurable (D * B / h ^ 3)
      (.of_forall fun ω ↦ by simpa using deriv 0 (Nat.zero_le _) (W ω))
    have iF : Integrable (fun ω ↦ F (W ω)) P := .of_bound
      (hF.continuous.measurable.comp hW).aestronglyMeasurable B (.of_forall fun ω ↦ hB _)
    rw [← integral_sub iG iF]
    exact abs_integral_le_of_abs_le fun ω ↦ near (W ω)
  have left := replace U hU
  have right := replace V hV
  have middle := compare (contDiff_infty.1 hG 3) deriv
  refine (abs_sub_le _ _ _).trans ((add_le_add ((abs_sub_comm _ _).trans_le left)
    ((abs_sub_le _ _ _).trans (add_le_add middle right))).trans_eq ?_)
  field_simp
  ring

end MeasureTheory

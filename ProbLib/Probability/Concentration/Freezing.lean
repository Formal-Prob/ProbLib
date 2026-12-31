/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Independence.Basic
public import ProbLib.Analysis.LpNormBound

import Architect
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Freezing an independent variable

If `X` and `Y` are independent, then the expectation of `f (X, Y)` may be computed by first
integrating over `X` with the value of `Y` fixed. A bound for `f (X, y)` that holds for every
deterministic `y` therefore gives a bound for `f (X, Y)`. This is the elementary form of
conditioning that is needed to pass from deterministic to random coefficients.

## Main statements

* `ProbabilityTheory.IndepFun.lintegral_comp_prodMk`: the iterated integral.
* `ProbabilityTheory.IndepFun.lintegral_comp_prodMk_le`: a bound for every fixed value of `Y`.
* `ProbabilityTheory.IndepFun.measure_prodMk_mem_le`: the case of probabilities.
* `ProbabilityTheory.IndepFun.eLpNorm_comp_prodMk_le`: the case of `Lᵖ` norms.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.IndepFun

variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  {P : Measure Ω} {X : Ω → α} {Y : Ω → β}

/-- The expectation of a non-negative function of two independent variables is an iterated
integral. -/
@[blueprint "lem:freeze-lintegral"
  (title := /-- Freezing an independent variable -/)
  (statement := /-- Let $X$ and $Y$ be independent and $f\ge0$ measurable. Then $\mathbb E f(X,Y)=\int\Bigl(\int f(X(\omega'),Y(\omega))\,\mathbb P(d\omega')\Bigr)\mathbb P(d\omega)$. -/)
  (proof := /-- The joint law is the product of the laws. Use Tonelli's theorem. -/)
  (latexEnv := "lemma")]
theorem lintegral_comp_prodMk [IsFiniteMeasure P] (h : IndepFun X Y P) (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) {f : α → β → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    ∫⁻ ω, f (X ω) (Y ω) ∂P = ∫⁻ ω, ∫⁻ ω', f (X ω') (Y ω) ∂P ∂P := by
  have h1 : ∫⁻ ω, f (X ω) (Y ω) ∂P = ∫⁻ q, Function.uncurry f q ∂(P.map fun ω ↦ (X ω, Y ω)) :=
    (lintegral_map' hf.aemeasurable (hX.prodMk hY)).symm
  rw [h1, h.map_prod_eq_prod_map_map hX hY, lintegral_prod_symm' _ hf,
    lintegral_map' hf.lintegral_prod_left'.aemeasurable hY]
  exact lintegral_congr fun ω ↦
    lintegral_map' (hf.comp (measurable_id.prodMk measurable_const)).aemeasurable hX

/-- A bound that holds for every fixed value of `Y` may be integrated over `Y`. -/
@[blueprint "lem:freeze-lintegral-le"
  (title := /-- Integrating a bound for fixed values -/)
  (statement := /-- Let $X$ and $Y$ be independent, $f\ge0$ measurable, and $\mathbb E f(X,y)\le g(y)$ for every $y$. Then $\mathbb E f(X,Y)\le\mathbb E g(Y)$. -/)
  (proof := /-- \cref{lem:freeze-lintegral}. -/)
  (latexEnv := "lemma")]
theorem lintegral_comp_prodMk_le [IsFiniteMeasure P] (h : IndepFun X Y P) (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) {f : α → β → ℝ≥0∞} (hf : Measurable (Function.uncurry f))
    {g : β → ℝ≥0∞} (hfg : ∀ y, ∫⁻ ω, f (X ω) y ∂P ≤ g y) :
    ∫⁻ ω, f (X ω) (Y ω) ∂P ≤ ∫⁻ ω, g (Y ω) ∂P := by
  rw [h.lintegral_comp_prodMk hX hY hf]
  exact lintegral_mono fun ω ↦ hfg (Y ω)

/-- If `{X ∈ S y}` has probability at most `c` for every fixed `y`, then so has `{X ∈ S Y}`. -/
@[blueprint "lem:freeze-measure"
  (title := /-- Freezing in probabilities -/)
  (statement := /-- Let $X$ and $Y$ be independent and $S$ a measurable set of pairs. If $\mathbb P((X,y)\in S)\le c$ for every $y$, then $\mathbb P((X,Y)\in S)\le c$. -/)
  (proof := /-- Apply \cref{lem:freeze-lintegral-le} to the indicator function of $S$. -/)
  (latexEnv := "lemma")]
theorem measure_prodMk_mem_le [IsProbabilityMeasure P] (h : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {S : Set (α × β)} (hS : MeasurableSet S)
    {c : ℝ≥0∞} (hc : ∀ y, P {ω | (X ω, y) ∈ S} ≤ c) : P {ω | (X ω, Y ω) ∈ S} ≤ c := by
  have h1 {Z : Ω → α × β} (hZ : AEMeasurable Z P) :
      ∫⁻ ω, S.indicator 1 (Z ω) ∂P = P {ω | Z ω ∈ S} :=
    lintegral_indicator_one₀ (hZ.nullMeasurableSet_preimage hS)
  have h2 := h.lintegral_comp_prodMk_le hX hY (f := fun x y ↦ S.indicator 1 (x, y))
    (g := fun _ ↦ c) (measurable_one.indicator hS)
    fun y ↦ (h1 (hX.prodMk aemeasurable_const)).trans_le (hc y)
  rwa [h1 (hX.prodMk hY), lintegral_const, measure_univ, mul_one] at h2

/-- If the `Lᵖ` norm of `F (X, y)` is at most `G y` for every fixed `y`, then the `Lᵖ` norm of
`F (X, Y)` is at most the `Lᵖ` norm of `G Y`. -/
@[blueprint "lem:freeze-elpnorm"
  (title := /-- Freezing in norms -/)
  (statement := /-- Let $X$ and $Y$ be independent, $p\ge1$ an integer, and $F$, $G$ measurable. If $\|F(X,y)\|_p\le|G(y)|$ for every $y$, then $\|F(X,Y)\|_p\le\|G(Y)\|_p$. -/)
  (proof := /-- Apply \cref{lem:freeze-lintegral-le} to $|F|^p$. -/)
  (latexEnv := "lemma")]
theorem eLpNorm_comp_prodMk_le [IsFiniteMeasure P] {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (h : IndepFun X Y P)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {F : α → β → E}
    (hF : Measurable (Function.uncurry F)) {G : β → ℝ} (hG : Measurable G) {p : ℕ} (hp : p ≠ 0)
    (hFG : ∀ y, eLpNorm (fun ω ↦ F (X ω) y) p P ≤ ‖G y‖ₑ) :
    eLpNorm (fun ω ↦ F (X ω) (Y ω)) p P ≤ eLpNorm (fun ω ↦ G (Y ω)) p P := by
  refine (ENNReal.pow_le_pow_left_iff hp).1 ?_
  rw [eLpNorm_natCast_pow_eq_lintegral hp (f := fun ω ↦ F (X ω) (Y ω))
      (hF.comp_aemeasurable (hX.prodMk hY)).aestronglyMeasurable,
    eLpNorm_natCast_pow_eq_lintegral hp (f := fun ω ↦ G (Y ω))
      (hG.comp_aemeasurable hY).aestronglyMeasurable]
  refine h.lintegral_comp_prodMk_le hX hY (f := fun x y ↦ ‖F x y‖ₑ ^ p) (g := fun y ↦ ‖G y‖ₑ ^ p)
    (hF.eNorm.pow_const p) fun y ↦ ?_
  rw [← eLpNorm_natCast_pow_eq_lintegral hp (f := fun ω ↦ F (X ω) y)
    (hF.comp_aemeasurable (hX.prodMk aemeasurable_const)).aestronglyMeasurable]
  exact pow_le_pow_left (hFG y) p

end ProbabilityTheory.IndepFun

end

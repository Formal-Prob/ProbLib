/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Architect
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import ProbLib.Probability.IndependentBlocks

/-!
# The Efron–Stein inequality

Let `X i` be finitely many independent random variables with values in arbitrary measurable spaces,
let `f` be a square integrable function of all of them, and for each `i` let `g i` be a function
that does not depend on the argument `i`. The Efron–Stein inequality bounds the variance:

`E ‖f(X) - E f(X)‖ ^ 2 ≤ ∑ i, E ‖f(X) - g i (X)‖ ^ 2`.

In applications `g i` is the function `f` for the data without observation `i`. The values may lie
in any real Hilbert space, in particular in `ℝ` and `ℂ`.

## Main statements

* `ProbabilityTheory.iIndepFun.lintegral_eNorm_sub_integral_sq_le`: the Efron–Stein inequality.

## References

* [B. Efron, C. Stein, *The jackknife estimate of variance*][efron_stein1981]
* [S. Boucheron, G. Lugosi, P. Massart, *Concentration Inequalities*][boucheron_lugosi_massart2013],
  section 3.1

## Tags

variance, jackknife, Efron–Stein inequality, leave-one-out
-/

public section

open Finset MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem lintegral_eNorm_sq_eq {β : Type*} [MeasurableSpace β] {ν : Measure β} {u : β → E}
    (hu : MemLp u 2 ν) : ∫⁻ y, ‖u y‖ₑ ^ 2 ∂ν = ENNReal.ofReal (∫ y, ‖u y‖ ^ 2 ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu)
    (.of_forall fun _ ↦ by positivity)]
  refine lintegral_congr fun y ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem lintegral_eNorm_sub_const_sq [CompleteSpace E] {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [IsProbabilityMeasure ν] {u : β → E} (hu : MemLp u 2 ν) (c : E) :
    ∫⁻ y, ‖u y - c‖ₑ ^ 2 ∂ν = ∫⁻ y, ‖u y - ∫ y', u y' ∂ν‖ₑ ^ 2 ∂ν + ‖∫ y, u y ∂ν - c‖ₑ ^ 2 := by
  set m := ∫ y, u y ∂ν with hm
  have h1 := hu.integrable one_le_two
  have h2 : MemLp (fun y ↦ u y - m) 2 ν := hu.sub (memLp_const m)
  have h2' : MemLp (fun y ↦ u y - c) 2 ν := hu.sub (memLp_const c)
  rw [lintegral_eNorm_sq_eq h2', lintegral_eNorm_sq_eq h2,
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ by positivity) (by positivity)]
  congr 1
  have h3 (y : β) : ‖u y - c‖ ^ 2 = ‖u y - m‖ ^ 2 + 2 * ⟪m - c, u y - m⟫ + ‖m - c‖ ^ 2 := by
    rw [show u y - c = (u y - m) + (m - c) by abel, norm_add_sq_real, real_inner_comm]
  have h7 : Integrable (fun y ↦ u y - m) ν := h1.sub (integrable_const m)
  have h4 : Integrable (fun y ↦ 2 * ⟪m - c, u y - m⟫) ν :=
    (h7.const_inner _).const_mul 2
  have h5 := (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2
  have h6 : ∫ y, ⟪m - c, u y - m⟫ ∂ν = 0 := by
    rw [integral_inner h7, integral_sub h1 (integrable_const m)]
    simp [← hm]
  have h8 : Integrable (fun y ↦ ‖u y - m‖ ^ 2 + 2 * ⟪m - c, u y - m⟫) ν := h5.add h4
  simp_rw [h3]
  rw [integral_add h8 (integrable_const _), integral_add h5 h4, integral_const_mul, h6]
  simp

/-- One step of the induction: a function of two independent variables. -/
private theorem lintegral_eNorm_sub_integral_sq_prod_le [CompleteSpace E] {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α × β → E} (hf : StronglyMeasurable f)
    (h2 : MemLp f 2 (μ.prod ν)) {g : β → E} (hg : StronglyMeasurable g) :
    ∫⁻ p, ‖f p - ∫ p', f p' ∂μ.prod ν‖ₑ ^ 2 ∂μ.prod ν ≤
      ∫⁻ p, ‖f p - g p.2‖ₑ ^ 2 ∂μ.prod ν +
        ∫⁻ x, ∫⁻ y, ‖f (x, y) - ∫ y', f (x, y') ∂ν‖ₑ ^ 2 ∂ν ∂μ := by
  have hsq := (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).1 h2
  have h1 := h2.integrable one_le_two
  have hx : ∀ᵐ x ∂μ, MemLp (fun y ↦ f (x, y)) 2 ν := by
    filter_upwards [hsq.prod_right_ae] with x hx
    exact (memLp_two_iff_integrable_sq_norm
      (hf.comp_measurable measurable_prodMk_left).aestronglyMeasurable).2 hx
  have hy : ∀ᵐ y ∂ν, MemLp (fun x ↦ f (x, y)) 2 μ := by
    filter_upwards [hsq.prod_left_ae] with y hy
    exact (memLp_two_iff_integrable_sq_norm
      (hf.comp_measurable measurable_prodMk_right).aestronglyMeasurable).2 hy
  set c := ∫ p, f p ∂μ.prod ν with hc
  let k : β → E := fun y ↦ ∫ x, f (x, y) ∂μ
  have hk : StronglyMeasurable k := hf.integral_prod_left'
  have hkc : ∫ y, k y ∂ν = c := (integral_prod_symm f h1).symm
  have hki : Integrable k ν := h1.integral_prod_right
  have hmeas {u : α × β → E} (hu : StronglyMeasurable u) :
      ∫⁻ p, ‖u p‖ₑ ^ 2 ∂μ.prod ν = ∫⁻ x, ∫⁻ y, ‖u (x, y)‖ₑ ^ 2 ∂ν ∂μ :=
    lintegral_prod _ (hu.eNorm.pow_const 2).aemeasurable
  have hfk : StronglyMeasurable fun p : α × β ↦ f p - k p.2 :=
    hf.sub (hk.comp_measurable measurable_snd)
  have hfg : StronglyMeasurable fun p : α × β ↦ f p - g p.2 :=
    hf.sub (hg.comp_measurable measurable_snd)
  have hjensen : ∀ᵐ x ∂μ, ‖∫ y, f (x, y) ∂ν - c‖ₑ ^ 2 ≤ ∫⁻ y, ‖f (x, y) - k y‖ₑ ^ 2 ∂ν := by
    filter_upwards [hx] with x hx
    have hsm : StronglyMeasurable fun y ↦ f (x, y) - k y :=
      (hf.comp_measurable measurable_prodMk_left).sub hk
    rw [← hkc, ← integral_sub (hx.integrable one_le_two) hki]
    have h3 : ‖∫ y, (f (x, y) - k y) ∂ν‖ₑ ≤ eLpNorm (fun y ↦ f (x, y) - k y) 2 ν := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [← eLpNorm_one_eq_lintegral_eNorm hsm.aestronglyMeasurable]
      exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    refine (pow_le_pow_left h3 2).trans_eq ?_
    simpa using eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hsm.aestronglyMeasurable
  calc _ = ∫⁻ x, ∫⁻ y, ‖f (x, y) - c‖ₑ ^ 2 ∂ν ∂μ := hmeas (hf.sub stronglyMeasurable_const)
    _ = ∫⁻ x, (∫⁻ y, ‖f (x, y) - ∫ y', f (x, y') ∂ν‖ₑ ^ 2 ∂ν +
          ‖∫ y, f (x, y) ∂ν - c‖ₑ ^ 2) ∂μ :=
      lintegral_congr_ae (hx.mono fun x hx ↦ lintegral_eNorm_sub_const_sq hx c)
    _ ≤ ∫⁻ x, (∫⁻ y, ‖f (x, y) - ∫ y', f (x, y') ∂ν‖ₑ ^ 2 ∂ν +
          ∫⁻ y, ‖f (x, y) - k y‖ₑ ^ 2 ∂ν) ∂μ :=
      lintegral_mono_ae (hjensen.mono fun x hx ↦ add_le_add_right hx _)
    _ = ∫⁻ x, ∫⁻ y, ‖f (x, y) - ∫ y', f (x, y') ∂ν‖ₑ ^ 2 ∂ν ∂μ +
          ∫⁻ p, ‖f p - k p.2‖ₑ ^ 2 ∂μ.prod ν := by
      rw [hmeas hfk]
      exact lintegral_add_right _ (hfk.eNorm.pow_const 2).lintegral_prod_right'
    _ ≤ _ := by
      rw [add_comm]
      refine add_le_add_left ?_ _
      rw [lintegral_prod_symm _ (hfk.eNorm.pow_const 2).aemeasurable,
        lintegral_prod_symm _ (hfg.eNorm.pow_const 2).aemeasurable]
      refine lintegral_mono_ae (hy.mono fun y hy ↦ ?_)
      dsimp only
      rw [lintegral_eNorm_sub_const_sq hy (g y)]
      exact le_self_add

/-- The Efron–Stein inequality on a finite product of probability spaces. -/
private theorem lintegral_eNorm_sub_integral_sq_pi_fin_le [CompleteSpace E] {n : ℕ}
    {𝓧 : Fin n → Type*} [∀ i, MeasurableSpace (𝓧 i)] {μ : ∀ i, Measure (𝓧 i)}
    [∀ i, IsProbabilityMeasure (μ i)] {f : (∀ i, 𝓧 i) → E} (hf : StronglyMeasurable f)
    (h2 : MemLp f 2 (Measure.pi μ)) {g : Fin n → (∀ i, 𝓧 i) → E}
    (hg : ∀ i, StronglyMeasurable (g i))
    (hgi : ∀ i x y, (∀ j, j ≠ i → x j = y j) → g i x = g i y) :
    ∫⁻ x, ‖f x - ∫ y, f y ∂Measure.pi μ‖ₑ ^ 2 ∂Measure.pi μ ≤
      ∑ i, ∫⁻ x, ‖f x - g i x‖ₑ ^ 2 ∂Measure.pi μ := by
  induction n with
  | zero =>
    have h0 (x : ∀ i, 𝓧 i) : f x - ∫ y, f y ∂Measure.pi μ = 0 := by
      simp [Subsingleton.elim _ x]
    simp [h0]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove 𝓧 0
    let ν := Measure.pi fun j ↦ μ (Fin.succAbove 0 j)
    have he : MeasurePreserving e.symm ((μ 0).prod ν) (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove μ 0).symm
    have hes (p) : e.symm p = Fin.insertNth 0 p.1 p.2 := rfl
    let F := f ∘ e.symm
    have hF : StronglyMeasurable F := hf.comp_measurable e.symm.measurable
    have hF2 : MemLp F 2 ((μ 0).prod ν) := h2.comp_measurePreserving he
    have hG (i) : StronglyMeasurable (g i ∘ e.symm) := (hg i).comp_measurable e.symm.measurable
    obtain ⟨x₀⟩ : Nonempty (𝓧 0) := nonempty_of_isProbabilityMeasure (μ 0)
    have h1 := lintegral_eNorm_sub_integral_sq_prod_le hF hF2 (g := fun y ↦ g 0 (e.symm (x₀, y)))
      ((hG 0).comp_measurable measurable_prodMk_left)
    have hsq := (memLp_two_iff_integrable_sq_norm hF2.aestronglyMeasurable).1 hF2
    have h3 : ∀ᵐ x ∂μ 0, ∫⁻ y, ‖F (x, y) - ∫ y', F (x, y') ∂ν‖ₑ ^ 2 ∂ν ≤
        ∑ i, ∫⁻ y, ‖F (x, y) - g (Fin.succAbove 0 i) (e.symm (x, y))‖ₑ ^ 2 ∂ν := by
      filter_upwards [hsq.prod_right_ae] with x hx
      have hm := hF.comp_measurable (measurable_prodMk_left (x := x))
      refine ih hm ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hx)
        (fun i ↦ (hG _).comp_measurable measurable_prodMk_left)
        fun i y y' hy ↦ hgi _ _ _ fun j hj ↦ ?_
      rcases Fin.eq_self_or_eq_succAbove 0 j with rfl | ⟨k, rfl⟩
      · simp only [hes, Fin.insertNth_apply_same]
      · simpa only [hes, Fin.insertNth_apply_succAbove] using hy k fun h ↦ hj (by rw [h])
    have hmeas (i) : Measurable fun p ↦ ‖F p - g i (e.symm p)‖ₑ ^ 2 :=
      (hF.sub (hG i)).eNorm.pow_const 2
    have h4 : ∫⁻ x, ∑ i, ∫⁻ y, ‖F (x, y) - g (Fin.succAbove 0 i) (e.symm (x, y))‖ₑ ^ 2 ∂ν ∂μ 0 =
        ∑ i, ∫⁻ p, ‖F p - g (Fin.succAbove 0 i) (e.symm p)‖ₑ ^ 2 ∂(μ 0).prod ν := by
      rw [lintegral_finsetSum _ fun i _ ↦ (hmeas _).lintegral_prod_right']
      exact sum_congr rfl fun i _ ↦ (lintegral_prod _ (hmeas _).aemeasurable).symm
    have h5 (p : 𝓧 0 × ∀ j, 𝓧 (Fin.succAbove 0 j)) :
        g 0 (e.symm (x₀, p.2)) = g 0 (e.symm p) := hgi _ _ _ fun j hj ↦ by
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [hes, Fin.insertNth_apply_succAbove]
    simp only [h5] at h1
    have h6 := h1.trans (add_le_add_right ((lintegral_mono_ae h3).trans_eq h4) _)
    rw [← Fin.sum_univ_succAbove
      (fun i ↦ ∫⁻ p, ‖F p - g i (e.symm p)‖ₑ ^ 2 ∂(μ 0).prod ν) 0] at h6
    simp_rw [← he.map_eq, e.symm.measurableEmbedding.lintegral_map,
      e.symm.measurableEmbedding.integral_map]
    exact h6

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] {𝓧 : ι → Type*}
  [∀ i, MeasurableSpace (𝓧 i)] {X : ∀ i, Ω → 𝓧 i}

/-- **The Efron–Stein inequality**, for functions with values in a real Hilbert space. The functions
`g i` do not depend on their argument `i`. They need not be square integrable: if one of them is
not, the right side is infinite. -/
@[blueprint "thm:efron-stein"
  (title := /-- Efron--Stein inequality -/)
  (statement := /-- Let $X_1,\dots,X_n$ be independent random variables with values in measurable spaces, and let $f$ be a measurable function with values in a real Hilbert space such that $\mathbb E\|f(X)\|^2<\infty$. For each $i$ let $g_i$ be a measurable function that does not depend on its argument $i$. Then \[\mathbb E\|f(X)-\mathbb Ef(X)\|^2\le\sum_{i=1}^n\mathbb E\|f(X)-g_i(X)\|^2.\] -/)
  (proof := /-- Enumerate the variables by \cref{lem:independent-fin-product}. Induction on $n$: for a function of two independent variables, the variance is at most the sum of the expected conditional variances by Pythagoras and Jensen. The mean minimizes the quadratic error, so the conditional variance given all variables except $X_i$ is at most the conditional expectation of $\|f(X)-g_i(X)\|^2$. -/)
  (latexEnv := "theorem")]
theorem iIndepFun.lintegral_eNorm_sub_integral_sq_le [CompleteSpace E] (hX : iIndepFun X P)
    (hm : ∀ i, Measurable (X i)) {f : (∀ i, 𝓧 i) → E} (hf : StronglyMeasurable f)
    (h2 : MemLp (fun ω ↦ f (X · ω)) 2 P) {g : ι → (∀ i, 𝓧 i) → E}
    (hg : ∀ i, StronglyMeasurable (g i))
    (hgi : ∀ i x y, (∀ j, j ≠ i → x j = y j) → g i x = g i y) :
    ∫⁻ ω, ‖f (X · ω) - ∫ ω', f (X · ω') ∂P‖ₑ ^ 2 ∂P ≤
      ∑ i, ∫⁻ ω, ‖f (X · ω) - g i (X · ω)‖ₑ ^ 2 ∂P := by
  obtain ⟨e, μ, F, hp, hY, hF, hchange⟩ := hX.exists_fin_product hm
  have hfF := hf.comp_measurable F.measurable
  have hgF (k) := (hg (e k)).comp_measurable F.measurable
  have h3 : MemLp (f ∘ F) 2 (Measure.pi μ) := by
    rw [← hY.map_eq, memLp_map_measure_iff hfF.aestronglyMeasurable hY.measurable.aemeasurable]
    simpa only [Function.comp_def, hF] using h2
  have h := lintegral_eNorm_sub_integral_sq_pi_fin_le hfF h3 hgF
    fun k x y hxy ↦ hgi _ _ _ (hchange k x y hxy)
  have hmap {u : (∀ k, 𝓧 (e k)) → E} (hu : StronglyMeasurable u) :=
    lintegral_map (μ := P) (f := fun x ↦ ‖(f ∘ F) x - u x‖ₑ ^ 2)
      ((hfF.sub hu).eNorm.pow_const 2) hY.measurable
  rw [← hY.map_eq, integral_map hY.measurable.aemeasurable hfF.aestronglyMeasurable,
    hmap stronglyMeasurable_const] at h
  simp_rw [fun k ↦ hmap (hgF k)] at h
  simp only [Function.comp_apply, hF] at h
  rwa [e.sum_comp fun i ↦ ∫⁻ ω, ‖f (X · ω) - g i (X · ω)‖ₑ ^ 2 ∂P] at h

end ProbabilityTheory

end

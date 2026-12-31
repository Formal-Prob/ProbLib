/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Probability.Independence.Basic

import Architect
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import ProbLib.Analysis.LpNormBound
import ProbLib.Probability.Concentration.QuadraticMoment

/-!
# Quadratic forms in variables with two moments

The bounds for quadratic forms in `ProbLib.Probability.Concentration.QuadraticMoment` need fourth
moments, because the squares on the diagonal are centred. This file bounds the first absolute
moment of a centred quadratic form in independent variables that have only second moments. The
diagonal is truncated at a level `a`, and the error is the part of the second moments that comes
from values larger than `a`. This is the form in which Lindeberg's condition enters.

## Main statements

* `ProbabilityTheory.iIndepFun.eLpNorm_one_quadratic_sub_le`: the bound.

## Tags

quadratic form, truncation, Lindeberg condition
-/

public section

open ComplexConjugate Finset MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω ι 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] {P : Measure Ω}

/-- The part of `f` where `‖f‖ ≤ a` has fourth moment at most `a ^ 2 * E ‖f‖ ^ 2`. -/
@[blueprint "lem:truncated-fourth-moment"
  (title := /-- Fourth moment after truncation -/)
  (statement := /-- If $X$ is square integrable and $a\ge0$, then $\|X\mathbf 1(|X|\le a)\|_4\le(a^2\,\mathbb E|X|^2)^{1/4}$. -/)
  (proof := /-- $|X|^4\mathbf 1(|X|\le a)\le a^2|X|^2$. -/)
  (latexEnv := "lemma")]
private theorem eLpNorm_four_truncated_le {f : Ω → 𝕜} (hm : Measurable f) (hf : MemLp f 2 P) {a : ℝ}
    (ha : 0 ≤ a) : eLpNorm ({ω | ‖f ω‖ ≤ a}.indicator f) ↑(4 : ℕ) P ≤
      ENNReal.ofReal √(a * √(∫ ω, ‖f ω‖ ^ 2 ∂P)) := by
  have hs : MeasurableSet {ω | ‖f ω‖ ≤ a} := measurableSet_le hm.norm measurable_const
  refine (ENNReal.pow_le_pow_left_iff four_ne_zero).1 ?_
  rw [eLpNorm_natCast_pow_eq_lintegral four_ne_zero (hm.indicator hs).aestronglyMeasurable,
    ← ENNReal.ofReal_pow (by positivity)]
  have h4 : √(a * √(∫ ω, ‖f ω‖ ^ 2 ∂P)) ^ 4 = a ^ 2 * ∫ ω, ‖f ω‖ ^ 2 ∂P := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity), mul_pow,
      Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)]
  rw [h4, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
    (hf.integrable_norm_pow two_ne_zero |>.const_mul _) (.of_forall fun ω ↦ by positivity)]
  refine lintegral_mono fun ω ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases h : ‖f ω‖ ≤ a
  · rw [Set.indicator_of_mem (by exact h), show 4 = 2 + 2 from rfl, pow_add]
    gcongr
  · rw [Set.indicator_of_notMem (by exact h)]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

/-- The terms off the diagonal. -/
private theorem eLpNorm_one_offDiag_le [Fintype ι] [DecidableEq ι] {X : ι → Ω → 𝕜}
    (hX : iIndepFun X P) (hm : ∀ i, Measurable (X i)) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    (h2 : ∀ i, MemLp (X i) 2 P) (A : ι → ι → 𝕜) :
    eLpNorm (fun ω ↦ ∑ i, ∑ j ∈ {i}ᶜ, A i j * X i ω * conj (X j ω)) 1 P ≤
      ENNReal.ofReal (64 * √(∑ i, ∑ j ∈ {i}ᶜ,
        ‖A i j‖ ^ 2 * (∫ ω, ‖X i ω‖ ^ 2 ∂P) * ∫ ω, ‖X j ω‖ ^ 2 ∂P)) := by
  have := hX.isProbabilityMeasure
  have hc : Measurable (conj : 𝕜 → 𝕜) := RCLike.continuous_conj.measurable
  have h3 (i : ι) : eLpNorm (X i) ↑(2 * 1 : ℕ) P ≤ ENNReal.ofReal √(∫ ω, ‖X i ω‖ ^ 2 ∂P) := by
    simpa using eLpNorm_natCast_le_of_integral_norm_pow_le (C := 1) (h2 i).aestronglyMeasurable
      two_ne_zero ((h2 i).integrable_norm_pow two_ne_zero) (Real.sqrt_nonneg _)
      (by rw [one_mul, Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)])
  have h3' (i : ι) : eLpNorm (fun ω ↦ conj (X i ω)) ↑(2 * 1 : ℕ) P ≤
      ENNReal.ofReal √(∫ ω, ‖X i ω‖ ^ 2 ∂P) := by
    refine (eLpNorm_congr_norm_ae ?_ ?_ (.of_forall fun ω ↦ ?_)).trans_le (h3 i)
    · exact (hc.comp (hm i)).aestronglyMeasurable
    · exact (hm i).aestronglyMeasurable
    · simp
  have h := (hX.comp (fun _ x ↦ (x, conj x)) fun _ ↦ measurable_id.prodMk hc).eLpNorm_offDiag_le
    h0 (fun i ↦ by simp [integral_conj, h0]) one_ne_zero h3 h3' A
  refine (eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := ↑(2 * 1 : ℕ)) (by norm_num)).trans
    (h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  simp_rw [Real.sq_sqrt (integral_nonneg fun ω ↦ sq_nonneg ‖X _ ω‖)]
  norm_num

/-- The truncated part of the diagonal. -/
private theorem eLpNorm_one_diag_small_le [Fintype ι] [IsProbabilityMeasure P] {X : ι → Ω → 𝕜}
    (hX : iIndepFun X P) (hm : ∀ i, Measurable (X i)) (h2 : ∀ i, MemLp (X i) 2 P) (b : ι → 𝕜)
    {a : ℝ} (ha : 0 ≤ a) {Y : ι → Ω → 𝕜} (hY : ∀ i, Y i = {ω | ‖X i ω‖ ≤ a}.indicator (X i)) :
    eLpNorm (fun ω ↦ ∑ i, b i * (Y i ω * conj (Y i ω) - ∫ ω', Y i ω' * conj (Y i ω') ∂P)) 1 P ≤
      ENNReal.ofReal (8 * a * √(∑ i, ‖b i‖ ^ 2 * ∫ ω, ‖X i ω‖ ^ 2 ∂P)) := by
  let φ : 𝕜 → 𝕜 := {x | ‖x‖ ≤ a}.indicator id
  have hφ : Measurable φ :=
    measurable_id.indicator (measurableSet_le measurable_norm measurable_const)
  have hc : Measurable (conj : 𝕜 → 𝕜) := RCLike.continuous_conj.measurable
  have hYφ (i : ι) : Y i = φ ∘ X i := by
    rw [hY]
    ext ω
    simp [φ, Set.indicator_apply]
  have hYm (i : ι) : Measurable (Y i) := by rw [hYφ]; exact hφ.comp (hm i)
  have hi : iIndepFun (fun i ω ↦ (Y i ω, conj (Y i ω))) P := by
    simp_rw [hYφ]
    exact hX.comp (fun _ x ↦ (φ x, conj (φ x))) fun _ ↦ hφ.prodMk (hc.comp hφ)
  have h4 (i : ι) : eLpNorm (Y i) ↑(2 * (2 * 1) : ℕ) P ≤
      ENNReal.ofReal √(a * √(∫ ω, ‖X i ω‖ ^ 2 ∂P)) := by
    rw [hY]
    exact eLpNorm_four_truncated_le (hm i) (h2 i) ha
  have h4' (i : ι) : eLpNorm (fun ω ↦ conj (Y i ω)) ↑(2 * (2 * 1) : ℕ) P ≤
      ENNReal.ofReal √(a * √(∫ ω, ‖X i ω‖ ^ 2 ∂P)) := by
    refine (eLpNorm_congr_norm_ae ?_ ?_ (.of_forall fun ω ↦ ?_)).trans_le (h4 i)
    · exact (hc.comp (hYm i)).aestronglyMeasurable
    · exact (hYm i).aestronglyMeasurable
    · simp
  have h := hi.eLpNorm_diag_le one_ne_zero h4 h4' b
  refine (eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := ↑(2 * 1 : ℕ)) (by norm_num)).trans
    (h.trans ?_)
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have h5 (i : ι) : √(a * √(∫ ω, ‖X i ω‖ ^ 2 ∂P)) ^ 2 * √(a * √(∫ ω, ‖X i ω‖ ^ 2 ∂P)) ^ 2 =
      a ^ 2 * ∫ ω, ‖X i ω‖ ^ 2 ∂P := by
    rw [Real.sq_sqrt (by positivity), ← sq, mul_pow,
      Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)]
  simp_rw [mul_assoc (‖b _‖ ^ 2), h5, mul_left_comm _ (a ^ 2), ← mul_sum]
  rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  ring

/-- The part of the diagonal with large values. -/
private theorem eLpNorm_one_diag_large_le [Fintype ι] [IsProbabilityMeasure P] {X : ι → Ω → 𝕜}
    (hm : ∀ i, Measurable (X i)) (h2 : ∀ i, MemLp (X i) 2 P) (b : ι → 𝕜) (a : ℝ)
    {T : ι → Ω → 𝕜}
    (hT : ∀ i, T i = {ω | a < ‖X i ω‖}.indicator fun ω ↦ ((‖X i ω‖ ^ 2 : ℝ) : 𝕜)) :
    eLpNorm (fun ω ↦ ∑ i, b i * (T i ω - ∫ ω', T i ω' ∂P)) 1 P ≤
      ENNReal.ofReal (2 * ∑ i, ‖b i‖ * ∫ ω in {ω | a < ‖X i ω‖}, ‖X i ω‖ ^ 2 ∂P) := by
  have hs (i : ι) : MeasurableSet {ω | a < ‖X i ω‖} := measurableSet_lt measurable_const (hm i).norm
  have hi (i : ι) : Integrable (fun ω ↦ ‖X i ω‖ ^ 2) P := (h2 i).integrable_norm_pow two_ne_zero
  have hTi (i : ι) : Integrable (T i) P := by
    rw [hT]
    exact (hi i).ofReal.indicator (hs i)
  have hT1 (i : ι) : eLpNorm (T i) 1 P =
      ENNReal.ofReal (∫ ω in {ω | a < ‖X i ω‖}, ‖X i ω‖ ^ 2 ∂P) := by
    rw [hT, eLpNorm_indicator_eq_eLpNorm_restrict (hs i).nullMeasurableSet,
      eLpNorm_one_eq_lintegral_eNorm (hi i).ofReal.aestronglyMeasurable.restrict,
      ofReal_integral_eq_lintegral_ofReal (hi i).integrableOn (.of_forall fun ω ↦ by positivity)]
    refine lintegral_congr fun ω ↦ ?_
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  have hfi (i : ι) : Integrable (fun ω ↦ b i * (T i ω - ∫ ω', T i ω' ∂P)) P :=
    ((hTi i).sub (integrable_const _)).const_mul _
  have hsum := eLpNorm_sum_le (μ := P) (s := univ) (p := 1)
    (f := fun i ω ↦ b i * (T i ω - ∫ ω', T i ω' ∂P)) le_rfl
  have he : (fun ω ↦ ∑ i, b i * (T i ω - ∫ ω', T i ω' ∂P)) =
      ∑ i, fun ω ↦ b i * (T i ω - ∫ ω', T i ω' ∂P) := by ext ω; simp
  have h0 (i : ι) : 0 ≤ ∫ ω in {ω | a < ‖X i ω‖}, ‖X i ω‖ ^ 2 ∂P :=
    integral_nonneg fun ω ↦ by positivity
  rw [he, mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by have := h0 i; positivity]
  refine hsum.trans (sum_le_sum fun i _ ↦ ?_)
  have h1 := eLpNorm_const_smul (b i) (fun ω ↦ T i ω - ∫ ω', T i ω' ∂P) 1 P
  change eLpNorm (b i • fun ω ↦ T i ω - ∫ ω', T i ω' ∂P) 1 P ≤ _
  rw [h1, mul_left_comm, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul zero_le_two,
    ← hT1, ofReal_norm, ENNReal.ofReal_ofNat]
  gcongr
  exact eLpNorm_sub_integral_le le_rfl (hTi i).aestronglyMeasurable

/-- **Quadratic forms in variables with two moments.** The first absolute moment of a centred
quadratic form in independent centred variables is bounded by the variances, a truncation level `a`,
and the part of the second moments that comes from values larger than `a`. -/
@[blueprint "thm:quadratic-truncated"
  (title := /-- Quadratic forms with two moments -/)
  (statement := /-- Let $X_i$ be finitely many independent, centred, square integrable real or complex random variables with $s_i=\mathbb E|X_i|^2$, and let $a\ge0$. For all coefficients $A_{ij}$, $\mathbb E\Bigl|\sum_{i,j}A_{ij}X_i\overline{X_j}-\sum_iA_{ii}s_i\Bigr|\le64\Bigl(\sum_{i\ne j}|A_{ij}|^2s_is_j\Bigr)^{1/2}+8a\Bigl(\sum_i|A_{ii}|^2s_i\Bigr)^{1/2}+2\sum_i|A_{ii}|\,\mathbb E|X_i|^2\mathbf 1(|X_i|>a)$. -/)
  (proof := /-- The terms with $i\ne j$ are bounded in $L^2$ by \cref{thm:offdiag-moment}. On the diagonal split $|X_i|^2$ into the parts with $|X_i|\le a$ and with $|X_i|>a$, and centre both. The first is bounded in $L^2$ by \cref{thm:diag-moment}, where \cref{lem:truncated-fourth-moment} gives the fourth moments. For the second use the triangle inequality in $L^1$ and \cref{lem:lp-centring}. -/)
  (latexEnv := "theorem")]
theorem iIndepFun.eLpNorm_one_quadratic_sub_le [Fintype ι] [DecidableEq ι] {X : ι → Ω → 𝕜}
    (hX : iIndepFun X P) (hm : ∀ i, Measurable (X i)) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    (h2 : ∀ i, MemLp (X i) 2 P) (A : ι → ι → 𝕜) {a : ℝ} (ha : 0 ≤ a) :
    eLpNorm (fun ω ↦ ∑ i, ∑ j, A i j * X i ω * conj (X j ω) -
        ∑ i, A i i * ((∫ ω', ‖X i ω'‖ ^ 2 ∂P : ℝ) : 𝕜)) 1 P ≤
      ENNReal.ofReal (64 * √(∑ i, ∑ j ∈ {i}ᶜ,
          ‖A i j‖ ^ 2 * (∫ ω, ‖X i ω‖ ^ 2 ∂P) * ∫ ω, ‖X j ω‖ ^ 2 ∂P) +
        8 * a * √(∑ i, ‖A i i‖ ^ 2 * ∫ ω, ‖X i ω‖ ^ 2 ∂P) +
        2 * ∑ i, ‖A i i‖ * ∫ ω in {ω | a < ‖X i ω‖}, ‖X i ω‖ ^ 2 ∂P) := by
  have := hX.isProbabilityMeasure
  let Y : ι → Ω → 𝕜 := fun i ↦ {ω | ‖X i ω‖ ≤ a}.indicator (X i)
  let T : ι → Ω → 𝕜 := fun i ↦ {ω | a < ‖X i ω‖}.indicator fun ω ↦ ((‖X i ω‖ ^ 2 : ℝ) : 𝕜)
  have hc : Measurable (conj : 𝕜 → 𝕜) := RCLike.continuous_conj.measurable
  have hsum (i : ι) (ω : Ω) : X i ω * conj (X i ω) = Y i ω * conj (Y i ω) + T i ω := by
    by_cases h : ‖X i ω‖ ≤ a
    · simp [Y, T, h, h.not_gt]
    · simp [Y, T, h, not_le.1 h, RCLike.mul_conj]
  have hi (i : ι) : Integrable (fun ω ↦ ((‖X i ω‖ ^ 2 : ℝ) : 𝕜)) P :=
    ((h2 i).integrable_norm_pow two_ne_zero).ofReal
  have hTi (i : ι) : Integrable (T i) P :=
    (hi i).indicator (measurableSet_lt measurable_const (hm i).norm)
  have hYe (i : ι) : (fun ω ↦ Y i ω * conj (Y i ω)) =
      fun ω ↦ ((‖X i ω‖ ^ 2 : ℝ) : 𝕜) - T i ω := by
    ext ω
    rw [eq_sub_iff_add_eq, ← hsum, RCLike.mul_conj, RCLike.ofReal_pow]
  have hmean (i : ι) : ((∫ ω, ‖X i ω‖ ^ 2 ∂P : ℝ) : 𝕜) =
      ∫ ω, Y i ω * conj (Y i ω) ∂P + ∫ ω, T i ω ∂P := by
    rw [hYe, integral_sub (hi i) (hTi i), sub_add_cancel, integral_ofReal]
  have he : (fun ω ↦ ∑ i, ∑ j, A i j * X i ω * conj (X j ω) -
      ∑ i, A i i * ((∫ ω', ‖X i ω'‖ ^ 2 ∂P : ℝ) : 𝕜)) =
      ((fun ω ↦ ∑ i, ∑ j ∈ {i}ᶜ, A i j * X i ω * conj (X j ω)) +
        fun ω ↦ ∑ i, A i i * (Y i ω * conj (Y i ω) - ∫ ω', Y i ω' * conj (Y i ω') ∂P)) +
        fun ω ↦ ∑ i, A i i * (T i ω - ∫ ω', T i ω' ∂P) := by
    ext ω
    simp only [Pi.add_apply]
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hmean, Fintype.sum_eq_add_sum_compl i fun j ↦ A i j * X i ω * conj (X j ω), mul_assoc, hsum]
    ring
  have h1 := eLpNorm_one_offDiag_le hX hm h0 h2 A
  have h3 : 0 ≤ ∑ i, ‖A i i‖ * ∫ ω in {ω | a < ‖X i ω‖}, ‖X i ω‖ ^ 2 ∂P :=
    sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (integral_nonneg fun ω ↦ by positivity)
  rw [he, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (eLpNorm_add_le le_rfl).trans (add_le_add ((eLpNorm_add_le le_rfl).trans (add_le_add h1
    (eLpNorm_one_diag_small_le hX hm h2 (fun i ↦ A i i) ha fun _ ↦ rfl)))
    (eLpNorm_one_diag_large_le hm h2 (fun i ↦ A i i) a fun _ ↦ rfl))

end ProbabilityTheory

end

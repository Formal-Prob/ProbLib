/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic

import Architect
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bernstein's inequality

Let `X i` be independent real random variables with mean zero, finite second moments and `X i ≤ b`
almost surely, and let `v = ∑ i, E (X i) ^ 2`. Bernstein's inequality bounds the probability that
`∑ i, X i` is at least `ε` by `exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`.

## Main statements

* `Real.exp_le_one_add_add_sq_div_of_le`: the quadratic majorant of the exponential.
* `Real.le_exp_neg_sq_div_of_forall_le_exp_mul_exp`: the optimal exponent.
* `ProbabilityTheory.iIndepFun.mgf_sum_le_exp_of_ae_le`: the moment-generating function of the sum.
* `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_of_ae_le`: the upper tail.
* `ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_of_abs_le`: both tails.

## References

* [S. Boucheron, G. Lugosi, P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*][boucheron_lugosi_massart2013], §2.8

## Sources

Adapted from TauCeti, commit 5d07c80, files `Probability/Moments/Bernstein/Basic.lean`,
`Probability/Moments/Basic.lean` and `Analysis/SpecialFunctions/Exp/QuadraticBound.lean` in
`TauCeti/`; modified by the ProbLib contributors.
-/

public section

open MeasureTheory ProbabilityTheory Real

/-! ### The exponential function -/

namespace Real

/-- The Padé-type bound `6 + 2 t ≤ exp t * (6 - 4 t + t ^ 2)` for every real `t`: the difference of
the two sides is convex, with second derivative `exp t * t ^ 2`, and is critical at `0`, where it
vanishes. -/
private theorem six_add_two_mul_le_exp_mul (t : ℝ) :
    6 + 2 * t ≤ exp t * (6 - 4 * t + t ^ 2) := by
  have hd1 (t : ℝ) : HasDerivAt (fun t ↦ exp t * (2 - 2 * t + t ^ 2) - 2) (exp t * t ^ 2) t := by
    have h := ((hasDerivAt_const t (2 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)).add
      (hasDerivAt_pow 2 t)
    exact (((Real.hasDerivAt_exp t).mul h).sub_const 2).congr_deriv (by simp; ring)
  have hd2 (t : ℝ) : HasDerivAt (fun t ↦ exp t * (6 - 4 * t + t ^ 2) - 6 - 2 * t)
      (exp t * (2 - 2 * t + t ^ 2) - 2) t := by
    have h := ((hasDerivAt_const t (6 : ℝ)).sub ((hasDerivAt_id t).const_mul 4)).add
      (hasDerivAt_pow 2 t)
    exact ((((Real.hasDerivAt_exp t).mul h).sub_const 6).sub
      ((hasDerivAt_id t).const_mul 2)).congr_deriv (by simp; ring)
  have hconv : ConvexOn ℝ Set.univ fun t ↦ exp t * (6 - 4 * t + t ^ 2) - 6 - 2 * t := by
    refine Monotone.convexOn_univ_of_deriv (fun t ↦ (hd2 t).differentiableAt) ?_
    rw [funext fun t ↦ (hd2 t).deriv]
    exact monotone_of_hasDerivAt_nonneg hd1 fun t ↦ mul_nonneg (exp_pos t).le (sq_nonneg t)
  have hmin := hconv.isMinOn_of_rightDeriv_eq_zero (x := 0) (by simp) (by
    rw [(hd2 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)]
    simp) (Set.mem_univ t)
  simp only [Set.mem_ofPred_eq, exp_zero] at hmin
  linarith

/-- **Bernstein's exponential bound.** If `x ≤ c` with `c < 3`, then
`exp x ≤ 1 + x + x ^ 2 / (2 * (1 - c / 3))`. Only an upper bound on `x` is needed, and it may be
negative. -/
@[blueprint "lem:exp-quadratic"
  (title := /-- Quadratic majorant of the exponential -/)
  (statement := /-- If $x\le c<3$, then $e^x\le1+x+\frac{x^2}{2(1-c/3)}$. -/)
  (proof := /-- The inequality $6+2t\le e^t(6-4t+t^2)$ holds because the difference is convex with a critical point at $0$. Put $t=-x$ to get the case $c=x$. The bound increases with $c$. -/)
  (latexEnv := "lemma")]
theorem exp_le_one_add_add_sq_div_of_le {x c : ℝ} (hxc : x ≤ c) (hc3 : c < 3) :
    exp x ≤ 1 + x + x ^ 2 / (2 * (1 - c / 3)) := by
  have h6 : 0 < 6 - 2 * x := by linarith
  -- The case `c = x` is `six_add_two_mul_le_exp_mul` at `-x`; the bound increases with `c`.
  have hk : exp x * (6 - 2 * x) ≤ 6 + 4 * x + x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (six_add_two_mul_le_exp_mul (-x)) (exp_pos x).le
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at h
    linarith
  calc exp x ≤ (6 + 4 * x + x ^ 2) / (6 - 2 * x) := (le_div_iff₀ h6).2 hk
    _ = 1 + x + x ^ 2 / (2 * (1 - x / 3)) := by
      have : 6 - x * 2 ≠ 0 := by linarith
      have : 3 - x ≠ 0 := by linarith
      field_simp
      ring
    _ ≤ 1 + x + x ^ 2 / (2 * (1 - c / 3)) := by
      have : 0 < 1 - c / 3 := by linarith
      gcongr

/-- **The optimised exponent of Bernstein's inequality.** Let `0 ≤ v` and `0 ≤ ε`. If `p` is at
most the Chernoff bound `exp (-t * ε) * exp (v * t ^ 2 / (2 * (1 - t * b / 3)))` for every `0 ≤ t`
with `t * b < 3`, then `p ≤ exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`, the value of that bound at
`t = ε / (v + b * ε / 3)` when `0 < v`, and at `t = 3 / (2 * b)` when `v = 0 < b * ε`. When
`v + b * ε / 3 ≤ 0` the right side is at least `1`. -/
@[blueprint "lem:bernstein-exponent"
  (title := /-- Optimal exponent in Bernstein's inequality -/)
  (statement := /-- Let $v,\varepsilon\ge0$. If $p\le\exp\bigl(-t\varepsilon+\frac{vt^2}{2(1-tb/3)}\bigr)$ for every $t\ge0$ with $tb<3$, then $p\le\exp\bigl(-\frac{\varepsilon^2}{2(v+b\varepsilon/3)}\bigr)$. -/)
  (proof := /-- Take $t=\varepsilon/(v+b\varepsilon/3)$ if $v>0$, and $t=3/(2b)$ if $v=0<b\varepsilon$. If $v+b\varepsilon/3\le0$, the right-hand side is at least $1$ and $t=0$ suffices. -/)
  (latexEnv := "lemma")]
theorem le_exp_neg_sq_div_of_forall_le_exp_mul_exp {p v b ε : ℝ} (hv : 0 ≤ v)
    (hε : 0 ≤ ε)
    (h : ∀ t, 0 ≤ t → t * b < 3 → p ≤ exp (-t * ε) * exp (v * t ^ 2 / (2 * (1 - t * b / 3)))) :
    p ≤ exp (-ε ^ 2 / (2 * (v + b * ε / 3))) := by
  rcases le_or_gt (v + b * ε / 3) 0 with hD | hD
  · -- The right side is at least `1`, while `t = 0` gives `p ≤ 1`.
    have h0 : p ≤ 1 := by simpa using h 0 le_rfl (by norm_num)
    refine h0.trans (one_le_exp ?_)
    exact div_nonneg_of_nonpos (neg_nonpos.2 (sq_nonneg ε)) (by linarith)
  rcases hv.eq_or_lt with rfl | hv
  · -- Zero variance: `0 < b * ε`, and `t = 3 / (2 * b)` gives `exp (-3 * ε / (2 * b))`.
    have hbε : 0 < b * ε := by linarith
    have hb : 0 < b := pos_of_mul_pos_left hbε hε
    have hε0 : ε ≠ 0 := right_ne_zero_of_mul hbε.ne'
    have htb : 3 / (2 * b) * b = 3 / 2 := by field_simp
    refine (h (3 / (2 * b)) (by positivity) (by rw [htb]; norm_num)).trans_eq ?_
    rw [zero_mul, zero_div, exp_zero, mul_one]
    congr 1
    field_simp
    ring
  set D := v + b * ε / 3 with hDdef
  set t := ε / D
  have htb : t * b < 3 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hD]
    nlinarith
  refine (h t (by positivity) htb).trans_eq ?_
  rw [← exp_add]
  congr 1
  -- At this `t`, `1 - t * b / 3 = v / D`.
  have h3 : 1 - t * b / 3 = v / D := by
    have htD : t * D = ε := div_mul_cancel₀ ε hD.ne'
    rw [eq_div_iff hD.ne']
    linear_combination hDdef - b / 3 * htD
  have hD0 := hD.ne'
  have hv0 := hv.ne'
  rw [h3]
  simp only [t]
  field_simp
  ring

end Real

/-! ### One variable -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

namespace MeasureTheory.MemLp

/-- **Integrating a quadratic majorant of the exponential.** If `X` is square integrable and
`exp (t X) ≤ 1 + t X + k X²` almost surely, then
`E exp (t X) ≤ exp (t E X + k E X²)`. This is the integration step of Bernstein-type
moment-generating-function bounds, which differ only in the pointwise majorant. -/
@[blueprint "lem:mgf-quadratic"
  (title := /-- Integrating a quadratic majorant -/)
  (statement := /-- Let $X$ be square integrable on a probability space and $e^{tX}\le1+tX+kX^2$ almost surely. Then $\mathbb Ee^{tX}\le\exp(t\,\mathbb EX+k\,\mathbb EX^2)$. -/)
  (proof := /-- Integrate and use $1+x\le e^x$. -/)
  (latexEnv := "lemma")]
theorem mgf_le_exp_of_ae_exp_le_quadratic [IsProbabilityMeasure μ] {X : Ω → ℝ} {t k : ℝ}
    (hX : MemLp X 2 μ) (h : ∀ᵐ ω ∂μ, exp (t * X ω) ≤ 1 + t * X ω + k * X ω ^ 2) :
    mgf X μ t ≤ exp (t * μ[X] + k * ∫ ω, X ω ^ 2 ∂μ) := by
  have hXi : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  have hint₁ : Integrable (fun ω ↦ 1 + t * X ω) μ := (integrable_const 1).add (hXi.const_mul t)
  have hint : Integrable (fun ω ↦ 1 + t * X ω + k * X ω ^ 2) μ := hint₁.add (hX2.const_mul k)
  -- The majorant also makes `exp (t X)` integrable.
  have hexp : Integrable (fun ω ↦ exp (t * X ω)) μ :=
    hint.mono' (by fun_prop) (h.mono fun ω hω ↦ by rwa [norm_of_nonneg (exp_pos _).le])
  calc mgf X μ t ≤ ∫ ω, (1 + t * X ω + k * X ω ^ 2) ∂μ := integral_mono_ae hexp hint h
    _ = 1 + (t * μ[X] + k * ∫ ω, X ω ^ 2 ∂μ) := by
        rw [integral_add hint₁ (hX2.const_mul k),
          integral_add (integrable_const 1) (hXi.const_mul t), integral_const_mul,
          integral_const_mul]
        simp [add_assoc]
    _ ≤ exp (t * μ[X] + k * ∫ ω, X ω ^ 2 ∂μ) := by
        linarith [add_one_le_exp (t * μ[X] + k * ∫ ω, X ω ^ 2 ∂μ)]

/-- **Bernstein's moment-generating-function bound.** If `X` has mean zero, a finite second
moment and `X ≤ b` almost surely, then for `0 ≤ t` with `t * b < 3`,
`E exp (t X) ≤ exp (E X² * t ^ 2 / (2 * (1 - t * b / 3)))`. -/
@[blueprint "lem:mgf-bernstein"
  (title := /-- Moment-generating function of a variable bounded above -/)
  (statement := /-- Let $X$ be square integrable on a probability space with $\mathbb EX=0$ and $X\le b$ almost surely. Then $\mathbb Ee^{tX}\le\exp\bigl(\frac{t^2\,\mathbb EX^2}{2(1-tb/3)}\bigr)$ for $t\ge0$ with $tb<3$. -/)
  (proof := /-- \cref{lem:mgf-quadratic} with the majorant of \cref{lem:exp-quadratic}. -/)
  (latexEnv := "lemma")]
theorem mgf_le_exp_of_ae_le [IsProbabilityMeasure μ] {X : Ω → ℝ} {b t : ℝ}
    (hX : MemLp X 2 μ) (hmean : μ[X] = 0) (hb : ∀ᵐ ω ∂μ, X ω ≤ b) (ht : 0 ≤ t)
    (htb : t * b < 3) :
    mgf X μ t ≤ exp ((∫ ω, X ω ^ 2 ∂μ) * t ^ 2 / (2 * (1 - t * b / 3))) := by
  set k : ℝ := t ^ 2 / (2 * (1 - t * b / 3))
  have hpt : ∀ᵐ ω ∂μ, exp (t * X ω) ≤ 1 + t * X ω + k * X ω ^ 2 :=
    hb.mono fun ω hω ↦ by
      have h := exp_le_one_add_add_sq_div_of_le (mul_le_mul_of_nonneg_left hω ht) htb
      convert h using 2
      unfold k
      ring
  calc mgf X μ t ≤ exp (t * μ[X] + k * ∫ ω, X ω ^ 2 ∂μ) :=
        hX.mgf_le_exp_of_ae_exp_le_quadratic hpt
    _ = exp ((∫ ω, X ω ^ 2 ∂μ) * t ^ 2 / (2 * (1 - t * b / 3))) := by
        rw [hmean]
        congr 1
        simp only [k]
        ring

end MeasureTheory.MemLp

/-! ### Sums of independent variables -/

namespace ProbabilityTheory.iIndepFun

/-- **Bernstein's moment-generating-function bound for independent sums.** If the `Xᵢ`, `i ∈ s`,
are independent with mean zero, finite second moments and `Xᵢ ≤ b` almost surely, then for
`0 ≤ t` with `t * b < 3` the moment-generating function of `∑ i ∈ s, Xᵢ` at `t` is at most
`exp (v * t ^ 2 / (2 * (1 - t * b / 3)))`, where `v = ∑ i ∈ s, E Xᵢ²`. -/
@[blueprint "lem:mgf-bernstein-sum"
  (title := /-- Moment-generating function of a sum -/)
  (statement := /-- Let $X_i$, $i\in s$, be independent and square integrable with $\mathbb EX_i=0$ and $X_i\le b$ almost surely, and $v=\sum_{i\in s}\mathbb EX_i^2$. Then $\mathbb E\exp\bigl(t\sum_{i\in s}X_i\bigr)\le\exp\bigl(\frac{vt^2}{2(1-tb/3)}\bigr)$ for $t\ge0$ with $tb<3$. -/)
  (proof := /-- Multiply the bounds of \cref{lem:mgf-bernstein}. -/)
  (latexEnv := "lemma")]
theorem mgf_sum_le_exp_of_ae_le {ι : Type*} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {s : Finset ι} {b t : ℝ} (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b) (ht : 0 ≤ t) (htb : t * b < 3) :
    mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t ≤
      exp ((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) * t ^ 2 / (2 * (1 - t * b / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hprod : mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t = ∏ i ∈ s, mgf (X i) μ t := by
    have h := (h_indep.precomp Subtype.val_injective).mgf_sum₀ (t := t)
      (fun i : s ↦ (hX i i.property).aestronglyMeasurable.aemeasurable) Finset.univ
    rw [Finset.prod_coe_sort s fun i ↦ mgf (X i) μ t] at h
    rw [← h]
    congr 1
    ext ω
    simp only [Finset.sum_apply]
    exact (Finset.sum_coe_sort s fun i ↦ X i ω).symm
  rw [hprod, Finset.sum_mul, Finset.sum_div, exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ ↦ mgf_nonneg)
    (fun i hi ↦ (hX i hi).mgf_le_exp_of_ae_le (hmean i hi) (hb i hi) ht htb)

/-- **Bernstein's inequality.** Let the `Xᵢ`, `i ∈ s`, be independent with mean zero, finite
second moments and `Xᵢ ≤ b` almost surely, and let `v = ∑ i ∈ s, E Xᵢ²`. Then for `0 ≤ ε`,
`P(ε ≤ ∑ i ∈ s, Xᵢ) ≤ exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`. -/
@[blueprint "thm:bernstein"
  (title := /-- Bernstein's inequality -/)
  (statement := /-- Let $X_i$, $i\in s$, be independent and square integrable with $\mathbb EX_i=0$ and $X_i\le b$ almost surely, and $v=\sum_{i\in s}\mathbb EX_i^2$. Then $\mathbb P\bigl(\sum_{i\in s}X_i\ge\varepsilon\bigr)\le\exp\bigl(-\frac{\varepsilon^2}{2(v+b\varepsilon/3)}\bigr)$ for every $\varepsilon\ge0$. -/)
  (proof := /-- Chernoff's bound with \cref{lem:mgf-bernstein-sum}, optimised by \cref{lem:bernstein-exponent}. -/)
  (latexEnv := "theorem")]
theorem measureReal_sum_ge_le_of_ae_le {ι : Type*} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {s : Finset ι} {b ε : ℝ} (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hmean : ∀ i ∈ s, μ[X i] = 0)
    (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤
      exp (-ε ^ 2 / (2 * ((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) + b * ε / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set v := ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  -- Optimise the Chernoff bound over `t`.
  refine Real.le_exp_neg_sq_div_of_forall_le_exp_mul_exp hv0 hε fun t ht htb ↦ ?_
  have hS_le : ∀ᵐ ω ∂μ, ∑ i ∈ s, X i ω ≤ s.card * b := by
    filter_upwards [(Filter.eventually_all_finset s).2 hb] with ω hω
    simpa using Finset.sum_le_card_nsmul s (fun i ↦ X i ω) b hω
  have hS_meas : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) μ :=
    Finset.aemeasurable_fun_sum s fun i hi ↦ (hX i hi).aestronglyMeasurable.aemeasurable
  calc μ.real {ω | ε ≤ ∑ i ∈ s, X i ω}
      ≤ exp (-t * ε) * mgf (fun ω ↦ ∑ i ∈ s, X i ω) μ t :=
        measure_ge_le_exp_mul_mgf ε ht (integrable_exp_mul_of_le t _ ht hS_meas hS_le)
    _ ≤ exp (-t * ε) * exp (v * t ^ 2 / (2 * (1 - t * b / 3))) := by
        gcongr
        exact h_indep.mgf_sum_le_exp_of_ae_le hX hmean hb ht htb

/-- **Bernstein's inequality, two-sided form.** Let the `Xᵢ`, `i ∈ s`, be independent and
almost-everywhere measurable with mean zero and `|Xᵢ| ≤ b` almost surely, and let
`v = ∑ i ∈ s, E Xᵢ²`. Then for `0 ≤ ε`,
`P(ε ≤ |∑ i ∈ s, Xᵢ|) ≤ 2 * exp (-ε ^ 2 / (2 * (v + b * ε / 3)))`. -/
@[blueprint "thm:bernstein-two-sided"
  (title := /-- Bernstein's inequality, two-sided -/)
  (statement := /-- Let $X_i$, $i\in s$, be independent with $\mathbb EX_i=0$ and $|X_i|\le b$ almost surely, and $v=\sum_{i\in s}\mathbb EX_i^2$. Then $\mathbb P\bigl(\bigl|\sum_{i\in s}X_i\bigr|\ge\varepsilon\bigr)\le2\exp\bigl(-\frac{\varepsilon^2}{2(v+b\varepsilon/3)}\bigr)$ for every $\varepsilon\ge0$. -/)
  (proof := /-- \cref{thm:bernstein} for $X_i$ and for $-X_i$. -/)
  (latexEnv := "theorem")]
theorem measureReal_abs_sum_ge_le_of_abs_le {ι : Type*} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} {b ε : ℝ} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hmean : ∀ i ∈ s, μ[X i] = 0) (hb : ∀ i ∈ s, ∀ᵐ ω ∂μ, |X i ω| ≤ b) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|} ≤
      2 * exp (-ε ^ 2 / (2 * ((∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ) + b * ε / 3))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have hL2 : ∀ i ∈ s, MemLp (X i) 2 μ := fun i hi ↦
    MemLp.of_bound (hX i hi).aestronglyMeasurable b (by simpa using hb i hi)
  have hup : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b := fun i hi ↦ by
    filter_upwards [hb i hi] with ω hω using (le_abs_self _).trans hω
  -- The lower tail is the upper tail of the negated family.
  have hneg_indep : iIndepFun (fun i ω ↦ -X i ω) μ :=
    h_indep.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  have hlow := hneg_indep.measureReal_sum_ge_le_of_ae_le (s := s) (b := b)
    (fun i hi ↦ (hL2 i hi).neg) (fun i hi ↦ by simpa [integral_neg] using hmean i hi)
    (fun i hi ↦ by filter_upwards [hb i hi] with ω hω using (neg_le_abs _).trans hω) hε
  have hupper := h_indep.measureReal_sum_ge_le_of_ae_le hL2 hmean hup hε
  simp only [neg_sq, Finset.sum_neg_distrib] at hlow
  calc μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|}
      ≤ μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} + μ.real {ω | ε ≤ -∑ i ∈ s, X i ω} :=
        (measureReal_mono fun ω hω ↦ by simpa [le_abs] using hω).trans (measureReal_union_le _ _)
    _ ≤ _ := (add_le_add hupper hlow).trans (le_of_eq (by ring))

end ProbabilityTheory.iIndepFun

end

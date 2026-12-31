/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Moments.Variance

import Architect
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The semicircle distribution

The semicircle distribution with mean `μ` and variance `v` is the probability measure on
`[μ - 2 √v, μ + 2 √v]` with density `√(4 v - (x - μ) ^ 2) / (2 π v)`. The standard one, with mean
`0` and variance `1`, is `semicircle 0 1`. The central moments of order `2 k` are `v ^ k` times the
Catalan numbers and the central moments of odd order vanish. The proof is by integration by parts,
which gives the recursion `(k + 4) J (k + 2) = 4 (k + 1) J k` for the integrals `J k` of
`x ^ k * √(4 - x ^ 2)`.

## Main definitions

* `ProbabilityTheory.semicircle`: the measure.

## Main statements

* `ProbabilityTheory.semicircle_eq_map`: every semicircle distribution is an affine image of the
  standard one.
* `ProbabilityTheory.integral_sub_pow_two_mul_semicircle`: the even central moments.
* `ProbabilityTheory.integral_sub_pow_semicircle_of_odd`: the odd central moments vanish.
* `ProbabilityTheory.semicircle_compl_Icc`: the semicircle distribution is carried by an interval.
* `ProbabilityTheory.support_semicircle_zero_one`: the support of the standard one is `[-2, 2]`.

## Tags

semicircle law, Wigner, Catalan numbers
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Real

namespace ProbabilityTheory

/-- The semicircle distribution with mean `μ` and variance `v`: the measure with density
`√(4 v - (x - μ) ^ 2) / (2 π v)`. The square root of a negative number is `0`, so the density
vanishes outside `[μ - 2 √v, μ + 2 √v]`. For `v = 0` it is the Dirac measure at `μ`. -/
@[blueprint "def:semicircle"
  (title := /-- Semicircle distribution -/)
  (statement := /-- The semicircle distribution with mean $\mu\in\mathbb R$ and variance $v>0$ is the measure on $\mathbb R$ with the density $\frac1{2\pi v}\sqrt{(4v-(x-\mu)^2)_+}$. For $v=0$ it is the Dirac measure at $\mu$. The semicircle distribution without further specification has mean $0$ and variance $1$, that is, the density $\frac1{2\pi}\sqrt{(4-x^2)_+}$. -/)]
noncomputable def semicircle (μ : ℝ) (v : ℝ≥0) : Measure ℝ :=
  if v = 0 then Measure.dirac μ
  else volume.withDensity fun x ↦ ENNReal.ofReal (√(4 * v - (x - μ) ^ 2) / (2 * π * v))

/-- The semicircle distribution with variance `0` is a Dirac measure. -/
-- leanbrowse: supporting = first properties
@[blueprint "lem:semicircle-zero-variance"
  (title := /-- Variance zero -/)
  (statement := /-- The measure of \cref{def:semicircle} with variance $0$ is the Dirac measure at the mean. -/)
  (proof := /-- By definition. -/)
  (latexEnv := "lemma"), simp]
theorem semicircle_zero_var (μ : ℝ) : semicircle μ 0 = Measure.dirac μ := ite_eq_left rfl

/-- The semicircle distribution with positive variance has a density. -/
-- leanbrowse: supporting = first properties
@[blueprint "lem:semicircle-density"
  (title := /-- Density -/)
  (statement := /-- The measure of \cref{def:semicircle} with $v>0$ has the density $\frac1{2\pi v}\sqrt{(4v-(x-\mu)^2)_+}$. -/)
  (proof := /-- By definition. -/)
  (latexEnv := "lemma")]
theorem semicircle_of_var_ne_zero (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) : semicircle μ v =
    volume.withDensity fun x ↦ ENNReal.ofReal (√(4 * v - (x - μ) ^ 2) / (2 * π * v)) :=
  ite_eq_right hv

/-- The density of the standard semicircle distribution. -/
-- leanbrowse: supporting = first properties
@[blueprint "lem:semicircle-standard-density"
  (title := /-- Density of the standard distribution -/)
  (statement := /-- The measure of \cref{def:semicircle} with mean $0$ and variance $1$ has the density $\frac1{2\pi}\sqrt{(4-x^2)_+}$. -/)
  (proof := /-- \cref{lem:semicircle-density}. -/)
  (latexEnv := "lemma")]
theorem semicircle_zero_one :
    semicircle 0 1 = volume.withDensity fun x ↦ ENNReal.ofReal (√(4 - x ^ 2) / (2 * π)) := by
  simp [semicircle_of_var_ne_zero 0 one_ne_zero]

/-- The density vanishes outside the interval. -/
private theorem sqrt_eq_zero_of_notMem {μ : ℝ} {v : ℝ≥0} {x : ℝ}
    (hx : x ∉ Icc (μ - 2 * √v) (μ + 2 * √v)) : √(4 * v - (x - μ) ^ 2) = 0 := by
  refine Real.sqrt_eq_zero_of_nonpos ?_
  by_contra! h
  have h1 : (x - μ) ^ 2 ≤ (2 * √v) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt v.coe_nonneg]; linarith
  have h2 := abs_le.1 (abs_le_of_sq_le_sq h1 (by positivity))
  exact hx ⟨by linarith [h2.1], by linarith [h2.2]⟩

/-- The semicircle distribution is carried by `[μ - 2 √v, μ + 2 √v]`. -/
@[blueprint "lem:semicircle-support"
  (title := /-- Support of the semicircle distribution -/)
  (statement := /-- The measure of \cref{def:semicircle} with mean $\mu$ and variance $v$ gives mass zero to $\mathbb R\setminus[\mu-2\sqrt v,\mu+2\sqrt v]$. -/)
  (proof := /-- The density of \cref{lem:semicircle-density} vanishes there. The case $v=0$ is \cref{lem:semicircle-zero-variance}. -/)
  (latexEnv := "lemma")]
theorem semicircle_compl_Icc (μ : ℝ) (v : ℝ≥0) :
    semicircle μ v (Icc (μ - 2 * √v) (μ + 2 * √v))ᶜ = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rw [semicircle_of_var_ne_zero μ hv, withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_eq_zero measurableSet_Icc.compl fun x hx ↦ ?_
  simp [sqrt_eq_zero_of_notMem hx]

/-- The standard semicircle distribution has a density bounded below on `[-r, r]`. For `r ≥ 2` the bound
is `0`. -/
@[blueprint "lem:semicircle-density-bound"
  (title := /-- Lower bound for the semicircle density away from the edges -/)
  (statement := /-- Let $\rho_{sc}$ be the measure of \cref{def:semicircle} with mean $0$ and variance $1$, and let $r\in\mathbb R$. Then $\rho_{sc}\ge\frac1{2\pi}\sqrt{(4-r^2)_+}\,dx$ on $[-r,r]$. -/)
  (proof := /-- \cref{lem:semicircle-standard-density}. -/)
  (latexEnv := "lemma")]
theorem smul_volume_restrict_le_semicircle (r : ℝ) :
    ENNReal.ofReal (√(4 - r ^ 2) / (2 * π)) • volume.restrict (Icc (-r) r) ≤ semicircle 0 1 := by
  rw [← withDensity_const, semicircle_zero_one]
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs]
  refine (setLIntegral_mono' (hs.inter measurableSet_Icc) fun x hx ↦ ?_).trans
    (lintegral_mono_set Set.inter_subset_left)
  have h : x ^ 2 ≤ r ^ 2 := sq_le_sq' hx.2.1 hx.2.2
  gcongr

/-- The support of the standard semicircle distribution is `[-2, 2]`. -/
@[blueprint "lem:semicircle-standard-support"
  (title := /-- Support of the standard semicircle distribution -/)
  (statement := /-- The support of the measure of \cref{def:semicircle} with mean $0$ and variance $1$ is $[-2,2]$. -/)
  (proof := /-- It is contained in $[-2,2]$ by \cref{lem:semicircle-support}. By \cref{lem:semicircle-density-bound} it contains $(-2,2)$, and it is closed. -/)
  (latexEnv := "lemma")]
theorem support_semicircle_zero_one : (semicircle 0 1).support = Icc (-2) 2 := by
  refine (Measure.support_subset_of_isClosed isClosed_Icc
    (mem_ae_iff.2 (by simpa using semicircle_compl_Icc 0 1))).antisymm ?_
  rw [← closure_Ioo (by norm_num : (-2 : ℝ) ≠ 2)]
  refine closure_minimal (fun x hx ↦ ?_) Measure.isClosed_support
  obtain ⟨r, hr, hr2⟩ := exists_between (abs_lt.2 hx)
  refine (Measure.mem_support_iff_forall x).2 fun U hU ↦ ?_
  have h1 := Measure.le_iff'.1 (smul_volume_restrict_le_semicircle r) (U ∩ Icc (-r) r)
  refine lt_of_lt_of_le ?_ (h1.trans (measure_mono inter_subset_left))
  have hr0 := (abs_nonneg x).trans_lt hr
  have h2 : 0 < 4 - r ^ 2 := by nlinarith
  rw [smul_apply, smul_eq_mul, Measure.restrict_eq_self _ inter_subset_right]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne'
    (Measure.measure_pos_of_mem_nhds _
      (Filter.inter_mem hU (Icc_mem_nhds (abs_lt.1 hr).1 (abs_lt.1 hr).2))).ne'

/-- Integration against the semicircle distribution. -/
@[blueprint "lem:semicircle-integral"
  (title := /-- Integration against the semicircle distribution -/)
  (statement := /-- For the measure $\rho$ of \cref{def:semicircle} with mean $\mu$ and variance $v>0$, and every function $f$ on $\mathbb R$ with values in a Banach space, $\int f\,d\rho=\frac1{2\pi v}\int_{\mu-2\sqrt v}^{\mu+2\sqrt v}\sqrt{4v-(x-\mu)^2}\,f(x)\,dx$. -/)
  (proof := /-- The density of \cref{lem:semicircle-density} vanishes outside the interval. -/)
  (latexEnv := "lemma")]
theorem integral_semicircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (f : ℝ → E) : ∫ x, f x ∂semicircle μ v =
      (2 * π * v)⁻¹ • ∫ x in (μ - 2 * √v)..(μ + 2 * √v), √(4 * v - (x - μ) ^ 2) • f x := by
  have h1 : ∫ x, f x ∂semicircle μ v =
      ∫ x, (2 * π * v)⁻¹ • √(4 * v - (x - μ) ^ 2) • f x := by
    rw [semicircle_of_var_ne_zero μ hv,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only
    rw [ENNReal.toReal_ofReal (by positivity), smul_smul, div_eq_inv_mul]
  rw [h1, integral_smul, intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg v]),
    ← integral_Icc_eq_integral_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  rw [sqrt_eq_zero_of_notMem hx, zero_smul]

/-- Integration against the standard semicircle distribution. -/
private theorem integral_semicircle_zero_one (f : ℝ → ℝ) :
    ∫ x, f x ∂semicircle 0 1 = (2 * π)⁻¹ * ∫ x in (-2 : ℝ)..2, f x * √(4 - x ^ 2) := by
  simpa [mul_comm] using integral_semicircle 0 one_ne_zero f

/-- The recursion for the integrals that define the moments. -/
@[blueprint "lem:semicircle-recursion"
  (title := /-- Recursion for the moments -/)
  (statement := /-- Let $J_k=\int_{-2}^2x^k\sqrt{4-x^2}\,dx$. Then $(k+4)J_{k+2}=4(k+1)J_k$. -/)
  (proof := /-- The derivative of $x^{k+1}(4-x^2)^{3/2}$ is $4(k+1)x^k\sqrt{4-x^2}-(k+4)x^{k+2}\sqrt{4-x^2}$, and the function vanishes at $\pm2$. -/)
  (latexEnv := "lemma")]
private theorem integral_pow_mul_sqrt_recursion (k : ℕ) :
    ((k : ℝ) + 4) * ∫ x in (-2 : ℝ)..2, x ^ (k + 2) * √(4 - x ^ 2) =
      4 * ((k : ℝ) + 1) * ∫ x in (-2 : ℝ)..2, x ^ k * √(4 - x ^ 2) := by
  have hi (j : ℕ) (c : ℝ) :
      IntervalIntegrable (fun x : ℝ ↦ c * (x ^ j * √(4 - x ^ 2))) volume (-2) 2 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := -2) (b := 2)
    (f := fun x : ℝ ↦ x ^ (k + 1) * ((4 - x ^ 2) * √(4 - x ^ 2)))
    (f' := fun x ↦ 4 * ((k : ℝ) + 1) * (x ^ k * √(4 - x ^ 2)) -
      ((k : ℝ) + 4) * (x ^ (k + 2) * √(4 - x ^ 2))) (by norm_num) (by fun_prop) (fun x hx ↦ ?_)
    ((hi _ _).sub (hi _ _))
  · rw [intervalIntegral.integral_sub (hi _ _) (hi _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h
    norm_num at h
    linarith
  · have hpos : 0 < 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h0 : √(4 - x ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have h1 := (hasDerivAt_pow 2 x).const_sub (4 : ℝ)
    have h2 := (hasDerivAt_pow (k + 1) x).mul (h1.mul (h1.sqrt hpos.ne'))
    convert h2 using 1
    have hs := Real.sq_sqrt hpos.le
    simp only [Pi.mul_apply]
    set r := √(4 - x ^ 2)
    push_cast
    field_simp
    linear_combination -x ^ (k + 2) * hs

/-- The area of a half-disc of radius `2`. -/
@[blueprint "lem:half-disc-area"
  (title := /-- Area of a half-disc -/)
  (statement := /-- $\int_{-2}^2\sqrt{4-x^2}\,dx=2\pi$. -/)
  (proof := /-- Substitute $x=2t$ in $\int_{-1}^1\sqrt{1-t^2}\,dt=\pi/2$. -/)
  (latexEnv := "lemma")]
private theorem integral_sqrt_four_sub_sq : ∫ x in (-2 : ℝ)..2, √(4 - x ^ 2) = 2 * π := by
  have h (x : ℝ) : √(4 - x ^ 2) = 2 * √(1 - (x / 2) ^ 2) := by
    rw [show 4 - x ^ 2 = 2 ^ 2 * (1 - (x / 2) ^ 2) by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun x ↦ √(1 - x ^ 2)) two_ne_zero]
  norm_num [integral_sqrt_one_sub_sq]
  ring

/-- The even moments of the standard semicircle distribution. -/
@[blueprint "lem:semicircle-standard-even"
  (title := /-- Even moments of the standard distribution -/)
  (statement := /-- For the measure $\rho_{sc}$ of \cref{def:semicircle} with mean $0$ and variance $1$, $\int x^{2k}\,d\rho_{sc}=C_k$, the $k$-th Catalan number. -/)
  (proof := /-- By \cref{lem:semicircle-integral} and \cref{lem:semicircle-recursion} the moments $M_k$ satisfy $(k+2)M_{2k+2}=2(2k+1)M_{2k}$, which is the recursion of the Catalan numbers, and $M_0=1$ by \cref{lem:half-disc-area}. -/)
  (latexEnv := "lemma")]
private theorem integral_pow_two_mul_semicircle_zero_one (k : ℕ) :
    ∫ x, x ^ (2 * k) ∂semicircle 0 1 = catalan k := by
  induction k with
  | zero =>
    rw [integral_semicircle_zero_one]
    simp only [mul_zero, pow_zero, one_mul, integral_sqrt_four_sub_sq, catalan_zero, Nat.cast_one]
    field_simp
  | succ k ih =>
    rw [integral_semicircle_zero_one] at ih ⊢
    have h := integral_pow_mul_sqrt_recursion (2 * k)
    have hc : ((k : ℝ) + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
      have hb (j : ℕ) : ((j : ℝ) + 1) * catalan j = j.centralBinom :=
        mod_cast succ_mul_catalan_eq_centralBinom j
      have hb' : ((k : ℝ) + 1) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom :=
        mod_cast Nat.succ_mul_centralBinom_succ k
      have hb1 := hb (k + 1)
      push_cast at hb1
      refine mul_left_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0) ?_
      linear_combination ((k : ℝ) + 1) * hb1 + hb' - 2 * (2 * k + 1) * hb k
    rw [show 2 * (k + 1) = 2 * k + 2 by ring]
    push_cast at h
    have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
    refine mul_left_cancel₀ hk ?_
    rw [hc, ← ih]
    linear_combination (2 * π)⁻¹ / 2 * h

/-- The odd moments of the standard semicircle distribution vanish. -/
private theorem integral_pow_semicircle_zero_one_of_odd {k : ℕ} (hk : Odd k) :
    ∫ x, x ^ k ∂semicircle 0 1 = 0 := by
  rw [integral_semicircle_zero_one]
  have h := intervalIntegral.integral_comp_neg (a := -2) (b := 2)
    fun x : ℝ ↦ x ^ k * √(4 - x ^ 2)
  simp only [hk.neg_pow, neg_sq, neg_mul, intervalIntegral.integral_neg, neg_neg] at h
  rw [show ∫ x in (-2 : ℝ)..2, x ^ k * √(4 - x ^ 2) = 0 by linarith, mul_zero]

/-- **Every semicircle distribution is an affine image of the standard one.** This includes the
degenerate case `v = 0`. -/
@[blueprint "lem:semicircle-affine"
  (title := /-- Affine images -/)
  (statement := /-- The semicircle distribution with mean $\mu$ and variance $v\ge0$, \cref{def:semicircle}, is the image of the one with mean $0$ and variance $1$ under $x\mapsto\mu+\sqrt v\,x$. -/)
  (proof := /-- For $v>0$ this is a change of variables in the densities of \cref{lem:semicircle-density,lem:semicircle-standard-density}. For $v=0$ both measures are the Dirac measure at $\mu$, since the total mass is $1$ by \cref{lem:semicircle-standard-even}. -/)
  (latexEnv := "lemma")]
theorem semicircle_eq_map (μ : ℝ) (v : ℝ≥0) :
    semicircle μ v = (semicircle 0 1).map fun x ↦ μ + √v * x := by
  rcases eq_or_ne v 0 with rfl | hv
  · have h := integral_pow_two_mul_semicircle_zero_one 0
    simp only [mul_zero, pow_zero, integral_const, smul_eq_mul, mul_one, catalan_zero,
      Nat.cast_one, measureReal_def] at h
    simp [Measure.map_const, (ENNReal.toReal_eq_one_iff _).1 h]
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.2 hv'
  have hm : Measurable fun x : ℝ ↦ μ + √v * x := by fun_prop
  have hvol : volume = ENNReal.ofReal √v • (volume : Measure ℝ).map fun x ↦ μ + √v * x := by
    have h := congrArg (Measure.map (μ + ·)) (Real.smul_map_volume_mul_left hs.ne')
    rw [Measure.map_smul _ (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
      map_add_left_eq_self, abs_of_pos hs] at h
    exact h.symm
  rw [semicircle_of_var_ne_zero μ hv, semicircle_zero_one]
  ext A hA
  rw [Measure.map_apply hm hA, withDensity_apply _ hA, withDensity_apply _ (hm hA)]
  conv_lhs => rw [hvol]
  rw [Measure.restrict_smul, lintegral_smul_measure, setLIntegral_map hA (by fun_prop) hm,
    smul_eq_mul, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_mul hs.le]
  congr 1
  have e : 4 * (v : ℝ) - (μ + √v * x - μ) ^ 2 = v * (4 - x ^ 2) := by
    rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt hv'.le]; ring
  rw [e, Real.sqrt_mul hv'.le]
  field_simp
  rw [Real.sq_sqrt hv'.le, mul_comm]

/-- The semicircle distribution is a probability measure. -/
@[blueprint "inst:semicircle-probability"
  (title := /-- The semicircle distribution has mass one -/)
  (statement := /-- The measure of \cref{def:semicircle} is a probability measure. -/)
  (proof := /-- For mean $0$ and variance $1$ the integral of $1$ is the Catalan number $C_0=1$ by \cref{lem:semicircle-standard-even}. In general use \cref{lem:semicircle-affine}. -/)
  (latexEnv := "lemma")]
instance isProbabilityMeasure_semicircle (μ : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (semicircle μ v) := by
  have h := integral_pow_two_mul_semicircle_zero_one 0
  simp only [mul_zero, pow_zero, integral_const, smul_eq_mul, mul_one, catalan_zero,
    Nat.cast_one, measureReal_def] at h
  have : IsProbabilityMeasure (semicircle 0 1) := ⟨(ENNReal.toReal_eq_one_iff _).1 h⟩
  rw [semicircle_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 this

/-- Central moments in terms of the moments of the standard semicircle distribution. -/
private theorem integral_sub_pow_semicircle (μ : ℝ) (v : ℝ≥0) (k : ℕ) :
    ∫ x, (x - μ) ^ k ∂semicircle μ v = √v ^ k * ∫ x, x ^ k ∂semicircle 0 1 := by
  rw [semicircle_eq_map, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  simp [mul_pow]

/-- **The even central moments of the semicircle distribution are the Catalan numbers**, multiplied
by the powers of the variance. -/
@[blueprint "thm:semicircle-even-moments"
  (title := /-- Even moments of the semicircle distribution -/)
  (statement := /-- For the measure $\rho$ of \cref{def:semicircle} with mean $\mu$ and variance $v$, $\int(x-\mu)^{2k}\,d\rho=v^kC_k$, where $C_k$ is the $k$-th Catalan number. -/)
  (proof := /-- \cref{lem:semicircle-standard-even,lem:semicircle-affine}. -/)
  (latexEnv := "theorem")]
theorem integral_sub_pow_two_mul_semicircle (μ : ℝ) (v : ℝ≥0) (k : ℕ) :
    ∫ x, (x - μ) ^ (2 * k) ∂semicircle μ v = v ^ k * catalan k := by
  rw [integral_sub_pow_semicircle, integral_pow_two_mul_semicircle_zero_one, pow_mul,
    Real.sq_sqrt v.coe_nonneg]

/-- The central moments of odd order of the semicircle distribution vanish. -/
@[blueprint "lem:semicircle-odd-moments"
  (title := /-- Odd moments of the semicircle distribution -/)
  (statement := /-- For the measure $\rho$ of \cref{def:semicircle} with mean $\mu$, $\int(x-\mu)^k\,d\rho=0$ for odd $k$. -/)
  (proof := /-- By \cref{lem:semicircle-affine} we may assume mean $0$ and variance $1$. By \cref{lem:semicircle-integral} this is the integral of an odd function over $[-2,2]$. -/)
  (latexEnv := "lemma")]
theorem integral_sub_pow_semicircle_of_odd (μ : ℝ) (v : ℝ≥0) {k : ℕ} (hk : Odd k) :
    ∫ x, (x - μ) ^ k ∂semicircle μ v = 0 := by
  rw [integral_sub_pow_semicircle, integral_pow_semicircle_zero_one_of_odd hk, mul_zero]

/-- The parameter `μ` is the mean of the semicircle distribution. -/
@[blueprint "lem:semicircle-mean"
  (title := /-- Mean of the semicircle distribution -/)
  (statement := /-- The measure of \cref{def:semicircle} with parameters $\mu,v$ has the mean $\mu$. -/)
  (proof := /-- \cref{lem:semicircle-odd-moments} for $k=1$; the identity is integrable because the support is bounded, \cref{lem:semicircle-support}. -/)
  (latexEnv := "lemma")]
theorem integral_id_semicircle (μ : ℝ) (v : ℝ≥0) : ∫ x, x ∂semicircle μ v = μ := by
  have h := integral_sub_pow_semicircle_of_odd μ v odd_one
  have hi : Integrable (fun x ↦ x) (semicircle μ v) :=
    .of_mem_Icc _ _ measurable_id.aemeasurable (ae_iff.2 (semicircle_compl_Icc μ v))
  simp only [pow_one] at h
  rw [integral_sub hi (integrable_const μ), integral_const, probReal_univ, one_smul] at h
  linarith

/-- The parameter `v` is the variance of the semicircle distribution. -/
@[blueprint "lem:semicircle-variance"
  (title := /-- Variance of the semicircle distribution -/)
  (statement := /-- The measure of \cref{def:semicircle} with parameters $\mu,v$ has the variance $v$. -/)
  (proof := /-- \cref{thm:semicircle-even-moments} for $k=1$, with \cref{lem:semicircle-mean}. -/)
  (latexEnv := "lemma")]
theorem variance_id_semicircle (μ : ℝ) (v : ℝ≥0) : Var[id; semicircle μ v] = v := by
  rw [variance_eq_integral measurable_id.aemeasurable]
  simpa [integral_id_semicircle] using integral_sub_pow_two_mul_semicircle μ v 1

end ProbabilityTheory

end

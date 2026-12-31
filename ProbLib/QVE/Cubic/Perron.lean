/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Profile

import Architect
import ProbLib.Operator.Perron
import ProbLib.Operator.Transfer

/-!
# The Perron function of a uniformly primitive profile

A symmetric nonnegative kernel function `k` with rows bounded in `L²` that is uniformly primitive has a
positive eigenfunction `f` for the eigenvalue `‖k‖`, with a spectral gap on its complement. This file
turns the spectral gap in `L²` into estimates for bounded functions which hold at every point.

## Main definitions

* `QVE.IsPerronFunction`: a normalised positive eigenfunction with a spectral gap, all quantified by one
  constant.

## Main statements

* `QVE.exists_forall_isPerronFunction`: existence, with a constant that depends on the parameters only.
* `QVE.IsPerronFunction.norm_le_of_sub_eq`: the inverse of `θ - k` on the complement of `f`.
* `QVE.IsPerronFunction.exists_solution`: solution of `d t - k t + ‖k‖ ⟨f, t⟩ f = y` for unimodular `d`.
* `QVE.IsPerronFunction.abs_sub_le`: Lipschitz dependence of `f` and of the eigenvalue on `k`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Sections 5.2 and 8.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal InnerProductSpace

namespace QVE

universe u

/-- `f` is a positive normalised eigenfunction of `k` for the eigenvalue `‖k‖`, and `k` has a spectral
gap on the complement of `f`. The constant `C ≥ 1` bounds `f` and `‖k‖` from both sides, and the relative
gap is at least `C⁻¹`. -/
@[blueprint "def:perron-function"
  (title := /-- Perron function -/)
  (statement := /-- Let $\pi$ be a probability measure on $X$, $k$ a real kernel function with operator $T$ on $L^2(\pi)$ and norm $\lambda=\|T\|$, and $C\ge1$. A measurable function $f\colon X\to\mathbb R$ is a \emph{Perron function} of $k$ with constant $C$ if $C^{-1}\le f\le C$, $C^{-1}\le\lambda\le C$, $\int f^2\,d\pi=1$, $\int k(x,y)f(y)\,\pi(dy)=\lambda f(x)$ for all $x$, and $\|Tu\|\le(1-C^{-1})\lambda\|u\|$ for all $u\in L^2(\pi;\mathbb C)$ with $\int fu\,d\pi=0$. -/)]
structure IsPerronFunction {X : Type*} [MeasurableSpace X] (π : Measure X) [SFinite π]
    (k : X → X → ℝ) (f : X → ℝ) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  measurable : Measurable f
  inv_le : ∀ x, C⁻¹ ≤ f x
  le : ∀ x, f x ≤ C
  inv_le_norm : C⁻¹ ≤ ‖integralOperator ℝ π k‖
  norm_le : ‖integralOperator ℝ π k‖ ≤ C
  integral_sq : ∫ x, f x ^ 2 ∂π = 1
  eigen : ∀ x, ∫ y, k x y * f y ∂π = ‖integralOperator ℝ π k‖ * f x
  gap : ∀ u : Lp ℂ 2 π, ∫ x, (f x : ℂ) * u x ∂π = 0 →
    ‖integralOperator ℂ π k u‖ ≤ (1 - C⁻¹) * ‖integralOperator ℝ π k‖ * ‖u‖

/-- **Existence of the Perron function.** -/
@[blueprint "prop:perron-function-exists"
  (title := /-- Existence of the Perron function -/)
  (statement := /-- For all $N,\rho,L$ there is $C\ge1$ such that every profile $k$ with bound $N$, \cref{def:qve-profile}, on a probability space that is uniformly primitive with parameters $\rho,L$, \cref{def:kernel-function-primitive}, has a Perron function with constant $C$, \cref{def:perron-function}. -/)
  (proof := /-- The eigenfunction and its bounds are \cref{thm:perron-kernel}, the gap is \cref{thm:gap-uniform}. By \cref{lem:primitive-norm-lower}, $\rho\le\lambda^L$, so that $\lambda\ge\min(1,\rho)$. -/)
  (latexEnv := "proposition")]
theorem exists_forall_isPerronFunction (N : ℝ≥0) (ρ : ℝ) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {k : X → X → ℝ}, IsProfile π k N → IsUniformlyPrimitive π k ρ L →
      ∃ f : X → ℝ, IsPerronFunction π k f C := by
  set K₁ := (N : ℝ) ^ (2 * L) / ρ ^ 2
  set K₂ := (N : ℝ) ^ L / |ρ|
  set K₃ := L * (N : ℝ) ^ (3 * L) / |ρ| ^ 3
  set C := 1 + K₁ + K₂ + K₃ + N + |ρ|⁻¹
  obtain ⟨h1, h2, h3, h4⟩ : 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ K₃ ∧ 0 ≤ |ρ|⁻¹ :=
    ⟨by positivity, by positivity, by positivity, by positivity⟩
  have hN0 := N.coe_nonneg
  have hC : 1 ≤ C := by linarith
  refine ⟨C, hC, fun {X _ π _ k} hk hp ↦ ?_⟩
  have hρ := hp.pos
  have hq := hk.norm_integralOperator_pos (𝕜 := ℝ) hp
  have hN : 0 < (N : ℝ) := hq.trans_le hk.norm_integralOperator_le
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp.ne_zero
  have habs : |ρ| = ρ := abs_of_pos hρ
  obtain ⟨f, hfm, hf₀, hf₁, hkf, hfb⟩ := hk.exists_perron_eigenfunction hk.nonneg hk.symm hp
  refine ⟨f, hC, hfm, fun x ↦ ?_, fun x ↦ ?_, ?_, ?_, hf₁, hkf, fun u hu ↦ ?_⟩
  · refine le_trans ?_ (hfb x).1
    rw [← inv_div]
    exact inv_anti₀ (by positivity) (by change K₁ ≤ C; linarith)
  · exact (hfb x).2.trans (by rw [← habs]; change K₂ ≤ C; linarith)
  · by_contra! h
    have h6 := hk.le_norm_integralOperator_pow (𝕜 := ℝ) hp
    have h7 := pow_le_of_le_one hq.le (h.le.trans (inv_le_one_of_one_le₀ hC)) hp.ne_zero
    have h8 : C⁻¹ ≤ ρ := by
      rw [← inv_inv ρ]
      exact inv_anti₀ (by positivity) (by rw [← habs]; linarith)
    linarith
  · exact hk.norm_integralOperator_le.trans (by linarith)
  · refine (hk.norm_integralOperator_apply_le hk.nonneg hk.symm hp hfm hf₀ hf₁ hkf hu).trans ?_
    rw [norm_integralOperator_eq_real]
    gcongr
    rw [← inv_div]
    exact inv_anti₀ (by positivity) (by rw [← habs]; change K₃ ≤ C; linarith)

namespace IsPerronFunction

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
  {k : X → X → ℝ} {f : X → ℝ} {C : ℝ} {N : ℝ≥0}

/-- The constant can be increased. -/
@[blueprint "lem:perron-mono"
  (title := /-- Monotonicity in the constant -/)
  (statement := /-- A Perron function with constant $C$, \cref{def:perron-function}, is a Perron function with every constant $C'\ge C$. -/)
  (proof := /-- All conditions become weaker. -/)
  (latexEnv := "lemma")]
theorem mono (h : IsPerronFunction π k f C) {C' : ℝ} (hC : C ≤ C') : IsPerronFunction π k f C' := by
  have h0 : 0 < C := by linarith [h.one_le]
  have h1 : C'⁻¹ ≤ C⁻¹ := inv_anti₀ h0 hC
  exact ⟨h.one_le.trans hC, h.measurable, fun x ↦ h1.trans (h.inv_le x), fun x ↦ (h.le x).trans hC,
    h1.trans h.inv_le_norm, h.norm_le.trans hC, h.integral_sq, h.eigen,
    fun u hu ↦ (h.gap u hu).trans (by gcongr)⟩

/-- The Perron function is square integrable. -/
@[blueprint "lem:perron-memlp"
  (title := /-- Square integrability -/)
  (statement := /-- A Perron function, \cref{def:perron-function}, lies in $L^2(\pi)$. -/)
  (proof := /-- It is measurable and bounded. -/)
  (latexEnv := "lemma")]
theorem memLp (h : IsPerronFunction π k f C) : MemLp f 2 π :=
  .of_bound h.measurable.aestronglyMeasurable C (.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg ((inv_nonneg.2 (by linarith [h.one_le])).trans (h.inv_le x))]
    exact h.le x)

/-- The norm of the Perron function at a point. -/
@[blueprint "lem:perron-norm-le"
  (title := /-- Bound for the Perron function -/)
  (statement := /-- For a Perron function $f$ with constant $C$, \cref{def:perron-function}, $f>0$ and $|f|\le C$. -/)
  (proof := /-- One has $0<C^{-1}\le f\le C$. -/)
  (latexEnv := "lemma")]
theorem pos_and_norm_le (h : IsPerronFunction π k f C) (x : X) :
    0 < f x ∧ ‖(f x : ℂ)‖ ≤ C := by
  have h0 : 0 < f x := (inv_pos.2 (by linarith [h.one_le])).trans_le (h.inv_le x)
  exact ⟨h0, by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h.le x⟩

/-- The average of a bounded function against the Perron function. -/
@[blueprint "lem:perron-pairing-le"
  (title := /-- Pairing with the Perron function -/)
  (statement := /-- Let $f$ be a Perron function with constant $C$, \cref{def:perron-function}, and $|w|\le W$. Then $|\int fw\,d\pi|\le CW$. -/)
  (proof := /-- The integrand is bounded by $CW$. -/)
  (latexEnv := "lemma")]
theorem norm_integral_mul_le (h : IsPerronFunction π k f C) {w : X → ℂ} {W : ℝ}
    (hW : ∀ x, ‖w x‖ ≤ W) : ‖∫ x, (f x : ℂ) * w x ∂π‖ ≤ C * W := by
  have h1 := norm_integral_le_of_norm_le_const (μ := π) (f := fun x ↦ (f x : ℂ) * w x)
    (.of_forall fun x ↦ norm_mul_le_of_le (h.pos_and_norm_le x).2 (hW x))
  rwa [probReal_univ, mul_one] at h1

/-- The pairing of the image with the Perron function. -/
@[blueprint "lem:perron-pairing-transform"
  (title := /-- Pairing of the image with the Perron function -/)
  (statement := /-- Let $k$ be a profile, \cref{def:qve-profile}, with a Perron function $f$, \cref{def:perron-function}, and $t$ bounded and measurable. Then $\int f\,Tt\,d\pi=\lambda\int ft\,d\pi$. -/)
  (proof := /-- The kernel function is symmetric, \cref{lem:profile-symmetric}, and $Tf=\lambda f$. -/)
  (latexEnv := "lemma")]
theorem integral_mul_integralTransform (h : IsPerronFunction π k f C) (hk : IsProfile π k N)
    {t : X → ℂ} (ht : Measurable t) {B : ℝ} (hB : ∀ x, ‖t x‖ ≤ B) :
    ∫ x, (f x : ℂ) * integralTransform π k t x ∂π =
      ‖integralOperator ℝ π k‖ * ∫ x, (f x : ℂ) * t x ∂π := by
  have hfm : Measurable fun x ↦ (f x : ℂ) := Complex.measurable_ofReal.comp h.measurable
  rw [hk.integral_mul_integralTransform hfm ht (fun x ↦ (h.pos_and_norm_le x).2) hB,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have h1 : integralTransform π k (fun x ↦ (f x : ℂ)) x = (‖integralOperator ℝ π k‖ * f x : ℝ) := by
    rw [← h.eigen x, ← integral_complex_ofReal]
    simp [integralTransform]
  simp only [h1]
  push_cast
  ring

/-- The coefficient of the Perron function in the equation on its complement. -/
@[blueprint "lem:perron-coefficient"
  (title := /-- Coefficient of the Perron function -/)
  (statement := /-- Let $k$ be a profile, \cref{def:qve-profile}, with a Perron function $f$, \cref{def:perron-function}, $t$ bounded and measurable with $\int ft\,d\pi=0$, and $\theta\in\mathbb R$, $a\in\mathbb C$. Then $\int f(\theta t-Tt-af)\,d\pi=-a$. -/)
  (proof := /-- Use \cref{lem:perron-pairing-transform} and $\int f^2=1$. -/)
  (latexEnv := "lemma")]
theorem integral_mul_sub_eq (h : IsPerronFunction π k f C) (hk : IsProfile π k N) {θ : ℝ}
    {t : X → ℂ} (ht : Measurable t) {B : ℝ} (hB : ∀ x, ‖t x‖ ≤ B)
    (ho : ∫ x, (f x : ℂ) * t x ∂π = 0) {a : ℂ} :
    ∫ x, (f x : ℂ) * (θ * t x - integralTransform π k t x - a * f x) ∂π = -a := by
  have htL : MemLp t 2 π := .of_bound ht.aestronglyMeasurable B (.of_forall hB)
  have hTm : Measurable (integralTransform π k t) :=
    (hk.stronglyMeasurable_integralTransform ht.aestronglyMeasurable).measurable
  have hfm : Measurable fun x ↦ (f x : ℂ) := Complex.measurable_ofReal.comp h.measurable
  have i₁ : Integrable (fun x ↦ (f x : ℂ) * t x) π := by
    refine .of_bound (hfm.mul ht).aestronglyMeasurable (C * B) (.of_forall fun x ↦ ?_)
    exact norm_mul_le_of_le (h.pos_and_norm_le x).2 (hB x)
  have i₂ : Integrable (fun x ↦ (f x : ℂ) * integralTransform π k t x) π := by
    refine .of_bound (hfm.mul hTm).aestronglyMeasurable (C * (N * (eLpNorm t 2 π).toReal))
      (.of_forall fun x ↦ ?_)
    exact norm_mul_le_of_le (h.pos_and_norm_le x).2 (hk.norm_integralTransform_le htL x)
  have i₃ : Integrable (fun x ↦ ((f x ^ 2 : ℝ) : ℂ)) π :=
    ((memLp_two_iff_integrable_sq h.measurable.aestronglyMeasurable).1 h.memLp).ofReal
  have i₄ : Integrable (fun x ↦ (θ : ℂ) * ((f x : ℂ) * t x) -
      (f x : ℂ) * integralTransform π k t x) π := (i₁.const_mul _).sub i₂
  calc _ = ∫ x, (θ * ((f x : ℂ) * t x) - (f x : ℂ) * integralTransform π k t x -
        a * ((f x ^ 2 : ℝ) : ℂ)) ∂π := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        push_cast; ring
    _ = _ := by
        rw [integral_sub i₄ (i₃.const_mul _),
          integral_sub (i₁.const_mul _) i₂, integral_const_mul, integral_const_mul,
          h.integral_mul_integralTransform hk ht hB, ho, integral_complex_ofReal, h.integral_sq]
        simp

/-- **The inverse on the complement of the Perron function.** The bound holds at every point, for
every `θ` that is at least the largest eigenvalue. -/
@[blueprint "prop:perron-complement-inverse"
  (title := /-- Inverse on the complement of the Perron function -/)
  (statement := /-- Let $k$ be a profile with bound $N$, \cref{def:qve-profile}, with operator $T$ and Perron function $f$ with constant $C$, \cref{def:perron-function}. Let $\theta\ge\lambda$, let $t$ be bounded and measurable with $\int ft\,d\pi=0$, and let $|\theta t-Tt-af|\le W$ on $X$ for some $a\in\mathbb C$. Then $|t|\le C(1+NC^2)(1+C^2)W$ on $X$. -/)
  (proof := /-- Pairing with $f$ gives $|a|\le CW$, \cref{lem:perron-coefficient,lem:perron-pairing-le}, hence $|\theta t-Tt|\le(1+C^2)W$. By the spectral gap the norm of $t$ in $L^2$ is at most $C^2$ times this bound, since $\theta-(1-C^{-1})\lambda\ge C^{-2}$. Finally $\theta|t|\le|\theta t-Tt|+N\|t\|_2$, \cref{lem:l2-to-sup}. -/)
  (latexEnv := "proposition")]
theorem norm_le_of_sub_eq (h : IsPerronFunction π k f C) (hk : IsProfile π k N) {θ W : ℝ}
    (hθ : ‖integralOperator ℝ π k‖ ≤ θ) {t : X → ℂ} (ht : Measurable t)
    (htb : ∃ B, ∀ x, ‖t x‖ ≤ B) (ho : ∫ x, (f x : ℂ) * t x ∂π = 0) {a : ℂ}
    (hW : ∀ x, ‖θ * t x - integralTransform π k t x - a * f x‖ ≤ W) (x : X) :
    ‖t x‖ ≤ C * (1 + N * C ^ 2) * (1 + C ^ 2) * W := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨B, hB⟩ := htb
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW x)
  have hθC : C⁻¹ ≤ θ := h.inv_le_norm.trans hθ
  have hθ0 : 0 < θ := (inv_pos.2 hC0).trans_le hθC
  have htL : MemLp t 2 π := .of_bound ht.aestronglyMeasurable B (.of_forall hB)
  -- the coefficient of `f`
  have ha : ‖a‖ ≤ C * W := by
    rw [← norm_neg, ← h.integral_mul_sub_eq hk ht hB ho]
    exact h.norm_integral_mul_le hW
  have hw (x) : ‖θ * t x - integralTransform π k t x‖ ≤ (1 + C ^ 2) * W := by
    have h1 := norm_add_le_of_le (hW x) (norm_mul_le_of_le ha (h.pos_and_norm_le x).2)
    rw [sub_add_cancel] at h1
    linarith
  -- the bound in `L²`
  have hL : ‖htL.toLp t‖ ≤ C ^ 2 * ((1 + C ^ 2) * W) := by
    have h1 := h.gap (htL.toLp t) (by
      rw [← ho]; exact integral_congr_ae (htL.coeFn_toLp.mono fun x hx ↦ by simp only [hx]))
    have h2 : ‖(θ : ℂ) • htL.toLp t - integralOperator ℂ π k (htL.toLp t)‖ ≤ (1 + C ^ 2) * W := by
      rw [integralOperator_toLp hk.memLp_uncurry htL, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub]
      refine (Lp.norm_le_of_ae_bound (C := (1 + C ^ 2) * W) (by positivity) ?_).trans
        (by simp [measureUnivNNReal])
      filter_upwards [MemLp.coeFn_toLp ((htL.const_smul (θ : ℂ)).sub
        (hk.memLp_uncurry.memLp_integralTransform htL))] with x hx
      rw [hx]
      exact hw x
    have h3 : θ * ‖htL.toLp t‖ ≤ (1 + C ^ 2) * W +
        (1 - C⁻¹) * ‖integralOperator ℝ π k‖ * ‖htL.toLp t‖ := by
      have h4 := norm_add_le_of_le h2 h1
      rwa [sub_add_cancel, norm_smul, Complex.norm_real, Real.norm_of_nonneg hθ0.le] at h4
    have h5 : (C ^ 2)⁻¹ ≤ θ - (1 - C⁻¹) * ‖integralOperator ℝ π k‖ := by
      have h6 : C⁻¹ * C⁻¹ ≤ C⁻¹ * ‖integralOperator ℝ π k‖ := by gcongr; exact h.inv_le_norm
      rw [sq, mul_inv]
      linarith
    rw [← inv_mul_le_iff₀ (by positivity)]
    have h7 := mul_le_mul_of_nonneg_right h5 (norm_nonneg (htL.toLp t))
    linarith
  have h1 := hk.norm_integralTransform_le htL x
  rw [← Lp.norm_toLp t htL] at h1
  have h2 : θ * ‖t x‖ ≤ (1 + N * C ^ 2) * ((1 + C ^ 2) * W) := by
    have h3 := norm_add_le_of_le (hw x) (h1.trans (mul_le_mul_of_nonneg_left hL N.coe_nonneg))
    rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ0.le] at h3
    linarith
  have h4 : C⁻¹ * ‖t x‖ ≤ (1 + N * C ^ 2) * ((1 + C ^ 2) * W) :=
    (mul_le_mul_of_nonneg_right hθC (norm_nonneg _)).trans h2
  rw [inv_mul_le_iff₀ hC0] at h4
  linarith

/-- The transform of the deflated kernel. -/
@[blueprint "lem:perron-deflation-transform"
  (title := /-- Transform of the deflated kernel -/)
  (statement := /-- Let $k$ be a profile, \cref{def:qve-profile}, with Perron function $f$, \cref{def:perron-function}, $q\in\mathbb R$ and $u\in L^2(\pi;\mathbb C)$. Then $\int(k(x,y)-qf(x)f(y))u(y)\,\pi(dy)=Tu(x)-qf(x)\int fu\,d\pi$ for all $x$. -/)
  (proof := /-- Both integrals exist by \cref{lem:l2-rows-integrable}. -/)
  (latexEnv := "lemma")]
private theorem integralTransform_deflated (h : IsPerronFunction π k f C) (hk : IsProfile π k N)
    (q : ℝ) {u : X → ℂ} (hu : MemLp u 2 π) (x : X) :
    integralTransform π (fun x y ↦ k x y - q * f x * f y) u x =
      integralTransform π k u x - q * f x * ∫ x, (f x : ℂ) * u x ∂π := by
  have h1 : Integrable (fun x ↦ (f x : ℂ) * u x) π :=
    memLp_one_iff_integrable.1 ((h.memLp.ofReal (K := ℂ)).fun_mul hu)
  rw [integralTransform, integralTransform, ← integral_const_mul,
    ← integral_sub (hk.integrable_smul hu x) (h1.const_mul _)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Complex.real_smul]
  push_cast
  ring

/-- The kernel function without the contribution of the Perron function. -/
@[blueprint "lem:perron-deflation"
  (title := /-- Deflated kernel -/)
  (statement := /-- Let $k$ be a profile with bound $N$, \cref{def:qve-profile}, with Perron function $f$ with constant $C$, \cref{def:perron-function}, and $\lambda\le1$. The kernel function $k'(x,y)=k(x,y)-\lambda f(x)f(y)$ has rows bounded by $N+C^3$, \cref{def:l2-rows}, and its operator has norm at most $1-C^{-1}$. -/)
  (proof := /-- The operator of $k'$ maps $u$ to $Tv$, where $v=u-\langle f,u\rangle f$ is orthogonal to $f$ and $\|v\|\le\|u\|$. Use the spectral gap. -/)
  (latexEnv := "lemma")]
theorem hasL2Rows_sub_and_norm_le (h : IsPerronFunction π k f C) (hk : IsProfile π k N)
    (hle : ‖integralOperator ℝ π k‖ ≤ 1) :
    HasL2Rows π (fun x y ↦ k x y - ‖integralOperator ℝ π k‖ * f x * f y) (N + (C ^ 3).toNNReal) ∧
      ‖integralOperator ℂ π fun x y ↦ k x y - ‖integralOperator ℝ π k‖ * f x * f y‖ ≤
        1 - C⁻¹ := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  set q := ‖integralOperator ℝ π k‖ with hq
  have hq0 : 0 ≤ q := norm_nonneg _
  have hrow : HasL2Rows π (fun x y ↦ k x y - q * f x * f y) (N + (C ^ 3).toNNReal) := by
    refine ⟨hk.measurable.sub (((h.measurable.comp measurable_fst).const_mul q).mul
      (h.measurable.comp measurable_snd)), fun x ↦ ?_⟩
    refine (eLpNorm_sub_le (f := k x) (g := fun y ↦ q * f x * f y) (by norm_num)).trans ?_
    rw [ENNReal.coe_add]
    refine add_le_add (hk.eLpNorm_le x) ((eLpNorm_le_of_ae_bound (C := C ^ 3)
      (h.measurable.const_mul _).aestronglyMeasurable (.of_forall fun y ↦ ?_)).trans
        (by simp [ENNReal.ofReal]))
    have h1 := (h.pos_and_norm_le x).1
    have h2 := (h.pos_and_norm_le y).1
    rw [Real.norm_of_nonneg (by positivity)]
    calc q * f x * f y ≤ C * C * C := by gcongr; exacts [h.norm_le, h.le x, h.le y]
      _ = C ^ 3 := by ring
  refine ⟨hrow, ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.2 (inv_le_one_of_one_le₀ hC))
    fun u ↦ ?_⟩
  set P := (h.memLp.ofReal (K := ℂ)).toLp _
  have hP : ‖P‖ = 1 := norm_toLp_ofReal_eq_one h.memLp h.integral_sq
  set v := u - ⟪P, u⟫_ℂ • P with hv
  have hPv : ⟪P, v⟫_ℂ = 0 := by
    rw [hv, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hP]
    simp
  have hvu : ‖v‖ ≤ ‖u‖ := by
    have h1 : ⟪⟪P, u⟫_ℂ • P, v⟫_ℂ = 0 := by rw [inner_smul_left, hPv, mul_zero]
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1
    rw [hv, add_sub_cancel, ← hv] at h2
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith [mul_self_nonneg ‖⟪P, u⟫_ℂ • P‖]
  have hTv : integralOperator ℂ π (fun x y ↦ k x y - q * f x * f y) u =
      integralOperator ℂ π k v := by
    rw [hv, map_sub, map_smul, integralOperator_toLp_ofReal_eq_smul hk.memLp_uncurry h.memLp
      (.of_forall h.eigen), smul_smul]
    refine Lp.ext ?_
    filter_upwards [coeFn_integralOperator hrow.memLp_uncurry u,
      coeFn_integralOperator hk.memLp_uncurry u, Lp.coeFn_sub (integralOperator ℂ π k u)
        ((⟪P, u⟫_ℂ * (q : ℂ)) • P), Lp.coeFn_smul (⟪P, u⟫_ℂ * (q : ℂ)) P,
      (h.memLp.ofReal (K := ℂ)).coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h.integralTransform_deflated hk q (Lp.memLp u)]
    refine Eq.trans ?_ h₃.symm
    rw [Pi.sub_apply, h₂, h₄, Pi.smul_apply, h₅, smul_eq_mul, inner_toLp_ofReal h.memLp u]
    simp only [Complex.coe_algebraMap]
    ring
  rw [hTv]
  have h1 := h.gap v ((inner_toLp_ofReal h.memLp v).symm.trans hPv)
  refine h1.trans (mul_le_mul ?_ hvu (norm_nonneg _) (sub_nonneg.2 (inv_le_one_of_one_le₀ hC)))
  exact mul_le_of_le_one_right (sub_nonneg.2 (inv_le_one_of_one_le₀ hC)) hle

/-- **Solution of the deflated equation** for a unimodular coefficient. -/
@[blueprint "prop:perron-deflated-solution"
  (title := /-- Solution of the deflated equation -/)
  (statement := /-- In the setting of \cref{lem:perron-deflation} let $d\colon X\to\mathbb C$ be measurable with $|d|=1$ and $y$ measurable with $|y|\le W$. There is a measurable function $t$ with $|t|\le(1+(N+C^3)C)W$ and $dt-Tt+\lambda\langle f,t\rangle f=y$ at every point. -/)
  (proof := /-- By \cref{lem:perron-deflation,lem:unimodular-minus-contraction} the operator $d-T'$ has an inverse of norm at most $C$ on $L^2$, where $T'$ is the operator of the deflated kernel. Transfer it to bounded functions with \cref{thm:resolvent-bounded-functions,thm:resolvent-sup-bound}. -/)
  (latexEnv := "proposition")]
theorem exists_solution (h : IsPerronFunction π k f C) (hk : IsProfile π k N)
    (hle : ‖integralOperator ℝ π k‖ ≤ 1) {d y : X → ℂ} (hd : Measurable d) (hd₁ : ∀ x, ‖d x‖ = 1)
    (hy : Measurable y) {W : ℝ} (hW : ∀ x, ‖y x‖ ≤ W) :
    ∃ t : X → ℂ, Measurable t ∧ (∀ x, ‖t x‖ ≤ (1 + (N + C ^ 3) * C) * W) ∧
      ∀ x, d x * t x - integralTransform π k t x +
        ‖integralOperator ℝ π k‖ * (∫ x, (f x : ℂ) * t x ∂π) * f x = y x := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  obtain ⟨hrow, hn⟩ := h.hasL2Rows_sub_and_norm_le hk hle
  obtain ⟨hu, hi⟩ := isUnit_mulOperator_sub_of_norm_le (μ := π) hd hd₁ (inv_pos.2 hC0) hn
  rw [inv_inv] at hi
  have hdb : ∃ C, ∀ x, ‖d x‖ ≤ C := ⟨1, fun x ↦ (hd₁ x).le⟩
  obtain ⟨t, ⟨⟨htm, B, hB⟩, hte⟩, -⟩ := hrow.existsUnique_sub_integralTransform_eq hd hdb one_pos
    (fun x ↦ (hd₁ x).ge) hu hy ⟨W, hW⟩
  have htL : MemLp t 2 π := .of_bound htm.aestronglyMeasurable B (.of_forall hB)
  refine ⟨t, htm, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h1 := hrow.norm_le_of_sub_integralTransform_eq hd hdb one_pos (fun x ↦ (hd₁ x).ge) hu hi
      hW htL hte x
    rwa [div_one, NNReal.coe_add, Real.coe_toNNReal _ (by positivity)] at h1
  · have h2 : integralTransform π (fun x y ↦ k x y - ‖integralOperator ℝ π k‖ * f x * f y) t x =
        integralTransform π k t x - ‖integralOperator ℝ π k‖ * f x * ∫ x, (f x : ℂ) * t x ∂π :=
      h.integralTransform_deflated hk _ htL x
    rw [← hte x, h2]
    ring

/-- The pairing of two Perron functions is bounded below. -/
@[blueprint "lem:perron-overlap"
  (title := /-- Overlap of Perron functions -/)
  (statement := /-- Let $f,f'$ be Perron functions with constant $C$ of two kernel functions, \cref{def:perron-function}. Then $\int ff'\,d\pi\ge C^{-2}$. -/)
  (proof := /-- Both functions are at least $C^{-1}$. -/)
  (latexEnv := "lemma")]
theorem inv_sq_le_integral_mul {k' : X → X → ℝ} {f' : X → ℝ} (h : IsPerronFunction π k f C)
    (h' : IsPerronFunction π k' f' C) :
    Integrable (fun x ↦ f x * f' x) π ∧ (C ^ 2)⁻¹ ≤ ∫ x, f x * f' x ∂π := by
  have hC0 : 0 < C := by linarith [h.one_le]
  have hi : Integrable (fun x ↦ f x * f' x) π :=
    memLp_one_iff_integrable.1 (h.memLp.fun_mul h'.memLp)
  refine ⟨hi, ?_⟩
  calc (C ^ 2)⁻¹ = ∫ _, C⁻¹ * C⁻¹ ∂π := by simp [sq]
    _ ≤ _ := integral_mono (integrable_const _) hi fun x ↦
      mul_le_mul (h.inv_le x) (h'.inv_le x) (by positivity) (h.pos_and_norm_le x).1.le

/-- **Lipschitz dependence of the largest eigenvalue on the kernel.** The difference of the kernels
enters only through its action on one of the two Perron functions. -/
@[blueprint "prop:perron-eigenvalue-lipschitz"
  (title := /-- Dependence of the largest eigenvalue on the kernel -/)
  (statement := /-- Let $k$ be a profile, \cref{def:qve-profile}, and $k'$ a kernel function, with operators $T,T'$ of norm $\lambda,\lambda'$ and Perron functions $f,f'$ with constant $C$, \cref{def:perron-function}. Let $|Tf'-T'f'|\le\delta$ on $X$. Then $|\lambda-\lambda'|\le C^3\delta$. -/)
  (proof := /-- Pairing with $f$ gives $(\lambda-\lambda')\int ff'\,d\pi=\int f(Tf'-T'f')\,d\pi$. Use \cref{lem:perron-overlap}. -/)
  (latexEnv := "proposition")]
theorem abs_norm_sub_le {k' : X → X → ℝ} {f' : X → ℝ} (h : IsPerronFunction π k f C)
    (h' : IsPerronFunction π k' f' C) (hk : IsProfile π k N) {δ : ℝ}
    (hδ : ∀ x, |∫ y, k x y * f' y ∂π - ∫ y, k' x y * f' y ∂π| ≤ δ) :
    |‖integralOperator ℝ π k‖ - ‖integralOperator ℝ π k'‖| ≤ C ^ 3 * δ := by
  have hC0 : 0 < C := by linarith [h.one_le]
  obtain ⟨hi, hcC⟩ := h.inv_sq_le_integral_mul h'
  have hf0 (x) := (h.pos_and_norm_le x).1
  have hf0' (x) := (h'.pos_and_norm_le x).1
  set q := ‖integralOperator ℝ π k‖
  set q' := ‖integralOperator ℝ π k'‖
  set c := ∫ x, f x * f' x ∂π with hc
  have hT' (x) : ∫ y, k' x y * f' y ∂π = q' * f' x := h'.eigen x
  simp only [hT'] at hδ
  have hTm : Measurable fun x ↦ ∫ y, k x y * f' y ∂π :=
    (hk.stronglyMeasurable_integralTransform h'.measurable.aestronglyMeasurable).measurable
  have hTb (x) : ‖∫ y, k x y * f' y ∂π‖ ≤ δ + C * C := by
    have h1 := norm_add_le_of_le (hδ x) (norm_mul_le_of_le ((norm_norm _).trans_le h'.norm_le)
      ((Real.norm_of_nonneg (hf0' x).le).trans_le (h'.le x)))
    rwa [sub_add_cancel] at h1
  have e1 : ∫ x, f x * ∫ y, k x y * f' y ∂π ∂π = q * c := by
    have h1 := hk.integral_mul_integralTransform h.measurable h'.measurable
      (fun x ↦ (Real.norm_of_nonneg (hf0 x).le).trans_le (h.le x))
      fun x ↦ (Real.norm_of_nonneg (hf0' x).le).trans_le (h'.le x)
    refine h1.trans ?_
    rw [hc, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have h2 : integralTransform π k f x = q * f x := h.eigen x
    simp only [h2, mul_assoc]
  have i1 : Integrable (fun x ↦ f x * ∫ y, k x y * f' y ∂π) π :=
    .of_bound (h.measurable.mul hTm).aestronglyMeasurable (C * (δ + C * C)) (.of_forall fun x ↦
      norm_mul_le_of_le ((Real.norm_of_nonneg (hf0 x).le).trans_le (h.le x)) (hTb x))
  have e2 : ∫ x, f x * (∫ y, k x y * f' y ∂π - q' * f' x) ∂π = (q - q') * c := by
    rw [sub_mul, ← e1, hc, ← integral_const_mul, ← integral_sub i1 (hi.const_mul _)]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  have h3 := norm_integral_le_of_norm_le_const (μ := π)
    (f := fun x ↦ f x * (∫ y, k x y * f' y ∂π - q' * f' x)) (.of_forall fun x ↦
      norm_mul_le_of_le ((Real.norm_of_nonneg (hf0 x).le).trans_le (h.le x)) (hδ x))
  rw [e2, probReal_univ, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos ((by positivity : 0 < (C ^ 2)⁻¹).trans_le hcC)] at h3
  have h4 := (mul_le_mul_of_nonneg_left hcC (abs_nonneg (q - q'))).trans h3
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h4
  linarith

/-- The part of a Perron function that is orthogonal to another one. -/
@[blueprint "lem:perron-orthogonal-part"
  (title := /-- Orthogonal part of a Perron function -/)
  (statement := /-- Let $f,f'$ be Perron functions of two kernel functions, \cref{def:perron-function}, and $c=\int ff'\,d\pi$. Then $\int(f'-cf)^2\,d\pi=1-c^2$. -/)
  (proof := /-- Expand the square. -/)
  (latexEnv := "lemma")]
theorem integral_sub_mul_sq {k' : X → X → ℝ} {f' : X → ℝ} (h : IsPerronFunction π k f C)
    (h' : IsPerronFunction π k' f' C) :
    ∫ x, (f' x - (∫ x, f x * f' x ∂π) * f x) ^ 2 ∂π = 1 - (∫ x, f x * f' x ∂π) ^ 2 := by
  have hi := (h.inv_sq_le_integral_mul h').1
  have i1 := (memLp_two_iff_integrable_sq h.measurable.aestronglyMeasurable).1 h.memLp
  have i2 := (memLp_two_iff_integrable_sq h'.measurable.aestronglyMeasurable).1 h'.memLp
  set c := ∫ x, f x * f' x ∂π with hc
  have i3 : Integrable (fun x ↦ f' x ^ 2 - 2 * c * (f x * f' x)) π := i2.sub (hi.const_mul _)
  calc _ = ∫ x, (f' x ^ 2 - 2 * c * (f x * f' x) + c ^ 2 * f x ^ 2) ∂π :=
        integral_congr_ae (.of_forall fun x ↦ by ring)
    _ = _ := by
        rw [integral_add i3 (i1.const_mul _), integral_sub i2 (hi.const_mul _), integral_const_mul,
          integral_const_mul, h.integral_sq, h'.integral_sq]
        ring

/-- The orthogonal part of a Perron function is orthogonal to the other one. -/
@[blueprint "lem:perron-orthogonal-part-pairing"
  (title := /-- Orthogonality -/)
  (statement := /-- Let $f,f'$ be Perron functions of two kernel functions, \cref{def:perron-function}, and $c=\int ff'\,d\pi$. Then $\int f(f'-cf)\,d\pi=0$. -/)
  (proof := /-- Use $\int f^2=1$. -/)
  (latexEnv := "lemma")]
theorem integral_mul_sub_mul {k' : X → X → ℝ} {f' : X → ℝ} (h : IsPerronFunction π k f C)
    (h' : IsPerronFunction π k' f' C) :
    ∫ x, (f x : ℂ) * ((f' x - (∫ x, f x * f' x ∂π) * f x : ℝ) : ℂ) ∂π = 0 := by
  have hi := (h.inv_sq_le_integral_mul h').1
  have i1 := (memLp_two_iff_integrable_sq h.measurable.aestronglyMeasurable).1 h.memLp
  set c := ∫ x, f x * f' x ∂π with hc
  have h1 : ∫ x, f x * (f' x - c * f x) ∂π = 0 := by
    calc _ = ∫ x, (f x * f' x - c * f x ^ 2) ∂π :=
          integral_congr_ae (.of_forall fun x ↦ by ring)
      _ = 0 := by
          rw [integral_sub hi (i1.const_mul _), integral_const_mul, h.integral_sq, ← hc]; ring
  rw [← Complex.ofReal_zero, ← h1, ← integral_complex_ofReal]
  push_cast; rfl

/-- **Lipschitz dependence of the Perron function on the kernel.** -/
@[blueprint "prop:perron-lipschitz"
  (title := /-- Dependence of the Perron function on the kernel -/)
  (statement := /-- In the setting of \cref{prop:perron-eigenvalue-lipschitz} let $N$ be the bound of the profile $k$. Then $|f-f'|\le(1+2C^2)\,C(1+NC^2)(1+C^2)(1+C^4)\,\delta$ on $X$. -/)
  (proof := /-- Let $c=\int ff'\,d\pi>0$, \cref{lem:perron-overlap}. The function $t=f'-cf$ is orthogonal to $f$ and $\lambda t-Tt=(\lambda-\lambda')f'+T'f'-Tf'$, so \cref{prop:perron-complement-inverse} with $\theta=\lambda$ and \cref{prop:perron-eigenvalue-lipschitz} bound it. Finally $1-c\le1-c^2=\int t^2\le2C\sup|t|$. -/)
  (latexEnv := "proposition")]
theorem abs_sub_le {k' : X → X → ℝ} {f' : X → ℝ} (h : IsPerronFunction π k f C)
    (h' : IsPerronFunction π k' f' C) (hk : IsProfile π k N) {δ : ℝ}
    (hδ : ∀ x, |∫ y, k x y * f' y ∂π - ∫ y, k' x y * f' y ∂π| ≤ δ) (x : X) :
    |f x - f' x| ≤ (1 + 2 * C ^ 2) * (C * (1 + N * C ^ 2) * (1 + C ^ 2) * ((1 + C ^ 4) * δ)) := by
  have hq := h.abs_norm_sub_le h' hk hδ
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  obtain ⟨hi, hcC⟩ := h.inv_sq_le_integral_mul h'
  have hf0 (x) := (h.pos_and_norm_le x).1
  have hf0' (x) := (h'.pos_and_norm_le x).1
  have hfn (x) : ‖f x‖ ≤ C := (Real.norm_of_nonneg (hf0 x).le).trans_le (h.le x)
  have hfn' (x) : ‖f' x‖ ≤ C := (Real.norm_of_nonneg (hf0' x).le).trans_le (h'.le x)
  have hT' (x) : ∫ y, k' x y * f' y ∂π = ‖integralOperator ℝ π k'‖ * f' x := h'.eigen x
  simp only [hT'] at hδ
  set q := ‖integralOperator ℝ π k‖ with hqdef
  set q' := ‖integralOperator ℝ π k'‖
  set c := ∫ x, f x * f' x ∂π with hc
  have hc0 : 0 < c := (by positivity : 0 < (C ^ 2)⁻¹).trans_le hcC
  have hsq := h.integral_sub_mul_sq h'
  rw [← hc] at hsq
  have hc1 : c ≤ 1 := by
    have h1 : 0 ≤ 1 - c ^ 2 := hsq ▸ integral_nonneg fun x ↦ sq_nonneg _
    nlinarith
  have htm : Measurable fun x ↦ f' x - c * f x := h'.measurable.sub (h.measurable.const_mul c)
  have htb (x) : ‖f' x - c * f x‖ ≤ 2 * C := by
    refine (norm_sub_le_of_le (hfn' x) (norm_mul_le_of_le
      ((Real.norm_of_nonneg hc0.le).trans_le hc1) (hfn x))).trans_eq (by ring)
  have ho := h.integral_mul_sub_mul h'
  rw [← hc] at ho
  have ht (x) := h.norm_le_of_sub_eq hk (θ := q) le_rfl (t := fun x ↦ ((f' x - c * f x : ℝ) : ℂ))
    (Complex.measurable_ofReal.comp htm) ⟨2 * C, fun x ↦ by
      rw [Complex.norm_real]; exact htb x⟩ ho (a := 0) (W := (1 + C ^ 4) * δ) (fun x ↦ by
      have e1 : integralTransform π k (fun x ↦ ((f' x - c * f x : ℝ) : ℂ)) x =
          ((∫ y, k x y * f' y ∂π - c * (q * f x) : ℝ) : ℂ) := by
        have i1 : Integrable (fun y ↦ k x y * f' y) π := hk.integrable_smul h'.memLp x
        have i2 : Integrable (fun y ↦ k x y * f y) π := hk.integrable_smul h.memLp x
        rw [← h.eigen x, ← integral_const_mul, ← integral_sub i1 (i2.const_mul c),
          ← integral_complex_ofReal]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp only [Complex.real_smul]
        push_cast; ring
      have e2 : (q : ℂ) * ((f' x - c * f x : ℝ) : ℂ) - integralTransform π k
          (fun x ↦ ((f' x - c * f x : ℝ) : ℂ)) x - 0 * f x =
          (((q - q') * f' x - (∫ y, k x y * f' y ∂π - q' * f' x) : ℝ) : ℂ) := by
        rw [e1]; push_cast; ring
      rw [e2, Complex.norm_real]
      exact (norm_sub_le_of_le (norm_mul_le_of_le hq (hfn' x)) (hδ x)).trans_eq (by ring)) x
  set τ := C * (1 + N * C ^ 2) * (1 + C ^ 2) * ((1 + C ^ 4) * δ)
  simp only [Complex.norm_real] at ht
  have h1 : 1 - c ≤ 2 * C * τ := by
    have h2 : 1 - c ^ 2 ≤ 2 * C * τ := by
      rw [← hsq]
      refine (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le_const (μ := π)
        (.of_forall fun x ↦ ?_)).trans_eq (by rw [probReal_univ, mul_one]))
      rw [sq]
      exact norm_mul_le_of_le (htb x) (ht x)
    nlinarith
  have h2 : f x - f' x = (1 - c) * f x - (f' x - c * f x) := by ring
  rw [h2]
  have h3 : ‖1 - c‖ ≤ 2 * C * τ := (Real.norm_of_nonneg (sub_nonneg.2 hc1)).trans_le h1
  refine (norm_sub_le_of_le (norm_mul_le_of_le h3 (hfn x)) (ht x)).trans_eq (by ring)

/-! ### Real solutions and the quadratic form -/

/-- **Real solution on the complement of the Perron function.** -/
@[blueprint "prop:perron-real-solution"
  (title := /-- Real solution on the complement -/)
  (statement := /-- Let $k$ be a profile with bound $N$, \cref{def:qve-profile}, with Perron function $f$ with constant $C$, \cref{def:perron-function}, and $\lambda\le1$. Let $y\colon X\to\mathbb R$ be measurable with $|y|\le W$ and $\int fy\,d\pi=0$. There is a measurable $t\colon X\to\mathbb R$ with $|t|\le(1+(N+C^3)C)W$, $\int ft\,d\pi=0$ and $t-Tt=y$ at every point. -/)
  (proof := /-- Take the real part of the solution of \cref{prop:perron-deflated-solution} with $d=1$. Pairing with $f$ gives $\int ft\,d\pi=\int fy\,d\pi=0$ by \cref{lem:perron-pairing-transform}. -/)
  (latexEnv := "proposition")]
theorem exists_real_solution (h : IsPerronFunction π k f C) (hk : IsProfile π k N)
    (hle : ‖integralOperator ℝ π k‖ ≤ 1) {y : X → ℝ} (hy : Measurable y) {W : ℝ}
    (hW : ∀ x, |y x| ≤ W) (ho : ∫ x, f x * y x ∂π = 0) :
    ∃ t : X → ℝ, Measurable t ∧ (∀ x, |t x| ≤ (1 + (N + C ^ 3) * C) * W) ∧
      ∫ x, f x * t x ∂π = 0 ∧ ∀ x, t x - ∫ z, k x z * t z ∂π = y x := by
  obtain ⟨t, htm, htb, hte⟩ := h.exists_solution hk hle (d := fun _ ↦ 1) measurable_const
    (fun _ ↦ norm_one) (y := fun x ↦ (y x : ℂ)) (Complex.measurable_ofReal.comp hy) (W := W)
    fun x ↦ by rw [Complex.norm_real]; exact hW x
  have htL : MemLp t 2 π := .of_bound htm.aestronglyMeasurable _ (.of_forall htb)
  have hTm : Measurable (integralTransform π k t) :=
    (hk.stronglyMeasurable_integralTransform htm.aestronglyMeasurable).measurable
  have hfm : Measurable fun x ↦ (f x : ℂ) := Complex.measurable_ofReal.comp h.measurable
  set J := ∫ x, (f x : ℂ) * t x ∂π with hJ
  have i₁ : Integrable (fun x ↦ (f x : ℂ) * t x) π :=
    memLp_one_iff_integrable.1 ((h.memLp.ofReal (K := ℂ)).fun_mul htL)
  have i₂ : Integrable (fun x ↦ (f x : ℂ) * integralTransform π k t x) π := by
    refine .of_bound (hfm.mul hTm).aestronglyMeasurable (C * (N * (eLpNorm t 2 π).toReal))
      (.of_forall fun x ↦ ?_)
    exact norm_mul_le_of_le (h.pos_and_norm_le x).2 (hk.norm_integralTransform_le htL x)
  have i₃ : Integrable (fun x ↦ ((f x ^ 2 : ℝ) : ℂ)) π :=
    ((memLp_two_iff_integrable_sq h.measurable.aestronglyMeasurable).1 h.memLp).ofReal
  have hJ0 : J = 0 := by
    have e1 : ∫ x, (f x : ℂ) * (y x : ℂ) ∂π = 0 := by
      rw [← Complex.ofReal_zero, ← ho, ← integral_complex_ofReal]
      push_cast; rfl
    have i₄ : Integrable (fun x ↦ (f x : ℂ) * t x - (f x : ℂ) * integralTransform π k t x) π :=
      i₁.sub i₂
    have e2 : ∫ x, (f x : ℂ) * (y x : ℂ) ∂π = J := by
      calc _ = ∫ x, ((f x : ℂ) * t x - (f x : ℂ) * integralTransform π k t x +
            ‖integralOperator ℝ π k‖ * J * ((f x ^ 2 : ℝ) : ℂ)) ∂π := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            simp only [← hte x]
            push_cast; ring
        _ = _ := by
            rw [integral_add i₄ (i₃.const_mul _), integral_sub i₁ i₂, integral_const_mul,
              h.integral_mul_integralTransform hk htm htb, integral_complex_ofReal, h.integral_sq,
              ← hJ, Complex.ofReal_one, mul_one, sub_add_cancel]
    rw [← e2, e1]
  have hre {u : X → ℂ} {g : X → ℝ} (hu : Integrable (fun x ↦ (g x : ℂ) * u x) π) :
      (∫ x, (g x : ℂ) * u x ∂π).re = ∫ x, g x * (u x).re ∂π := by
    have h1 := integral_re hu
    refine h1.symm.trans (integral_congr_ae (.of_forall fun x ↦ ?_))
    simp
  refine ⟨fun x ↦ (t x).re, Complex.measurable_re.comp htm,
    fun x ↦ (Complex.abs_re_le_norm _).trans (htb x), ?_, fun x ↦ ?_⟩
  · rw [← hre i₁, ← hJ, hJ0, Complex.zero_re]
  · have h1 := congrArg Complex.re (hte x)
    have h2 : integralTransform π k t x = ∫ z, (k x z : ℂ) * t z ∂π := by
      simp [integralTransform]
    have i₅ : Integrable (fun z ↦ (k x z : ℂ) * t z) π := by
      simpa using hk.integrable_smul htL x
    rw [hJ0, h2] at h1
    simpa [hre i₅] using h1

/-- **Lower bound for the quadratic form of the inverse.** If `t - k t = y` and `t` is orthogonal to
the Perron function, then `2 ⟨y, t⟩ - ‖y‖² = ‖t‖² - ‖k t‖²` controls `‖y‖²`. -/
@[blueprint "prop:perron-quadratic-form"
  (title := /-- Quadratic form of the inverse -/)
  (statement := /-- Let $k$ be a profile, \cref{def:qve-profile}, with Perron function $f$ with constant $C$, \cref{def:perron-function}, and $\lambda\le1$. Let $t\colon X\to\mathbb R$ be bounded and measurable with $\int ft\,d\pi=0$ and $y=t-Tt$. Then $\int y^2\,d\pi\le4C\left(2\int yt\,d\pi-\int y^2\,d\pi\right)$. -/)
  (proof := /-- One has $2yt-y^2=t^2-(Tt)^2$ and $\int(Tt)^2\le(1-C^{-1})^2\int t^2$, so the bracket is at least $C^{-1}\int t^2$. Moreover $\int y^2\le2\int t^2+2\int(Tt)^2\le4\int t^2$. -/)
  (latexEnv := "proposition")]
theorem integral_sq_le (h : IsPerronFunction π k f C) (hk : IsProfile π k N)
    (hle : ‖integralOperator ℝ π k‖ ≤ 1) {t y : X → ℝ} (ht : Measurable t) {B : ℝ}
    (hB : ∀ x, |t x| ≤ B) (ho : ∫ x, f x * t x ∂π = 0)
    (hy : ∀ x, t x - ∫ z, k x z * t z ∂π = y x) :
    ∫ x, y x ^ 2 ∂π ≤ 4 * C * (2 * ∫ x, y x * t x ∂π - ∫ x, y x ^ 2 ∂π) := by
  have hC := h.one_le
  have htL : MemLp t 2 π := .of_bound ht.aestronglyMeasurable B (.of_forall hB)
  set g := integralTransform π k t with hg
  have hgL : MemLp g 2 π := hk.memLp_uncurry.memLp_integralTransform htL
  have hyg (x) : y x = t x - g x := (hy x).symm
  have i1 : Integrable (fun x ↦ t x ^ 2) π := htL.integrable_sq
  have i2 : Integrable (fun x ↦ g x ^ 2) π := hgL.integrable_sq
  have i3 : Integrable (fun x ↦ t x * g x) π := memLp_one_iff_integrable.1 (htL.fun_mul hgL)
  have hgap : ∫ x, g x ^ 2 ∂π ≤ (1 - C⁻¹) ^ 2 * ∫ x, t x ^ 2 ∂π := by
    rw [← norm_toLp_ofReal_sq (𝕜 := ℂ) htL, ← norm_toLp_ofReal_sq (𝕜 := ℂ) hgL, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h1 := h.gap ((htL.ofReal (K := ℂ)).toLp _) (by
      rw [← Complex.ofReal_zero, ← ho, ← integral_complex_ofReal]
      refine integral_congr_ae ((htL.ofReal (K := ℂ)).coeFn_toLp.mono fun x hx ↦ ?_)
      simp only [hx]; push_cast; rfl)
    have h2 : integralOperator ℂ π k ((htL.ofReal (K := ℂ)).toLp _) =
        (hgL.ofReal (K := ℂ)).toLp _ := by
      rw [integralOperator_toLp hk.memLp_uncurry]
      refine MemLp.toLp_congr _ _ (.of_forall fun x ↦ ?_)
      change ∫ z, k x z • (t z : ℂ) ∂π = ((∫ z, k x z • t z ∂π : ℝ) : ℂ)
      rw [← integral_complex_ofReal]
      simp
    rw [h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact mul_le_of_le_one_right (sub_nonneg.2 (inv_le_one_of_one_le₀ hC)) hle
  have e1 : 2 * ∫ x, y x * t x ∂π - ∫ x, y x ^ 2 ∂π = ∫ x, t x ^ 2 ∂π - ∫ x, g x ^ 2 ∂π := by
    have i4 : Integrable (fun x ↦ y x * t x) π := by
      refine (i1.sub i3).congr (.of_forall fun x ↦ ?_)
      simp only [Pi.sub_apply, hyg]; ring
    have i5 : Integrable (fun x ↦ y x ^ 2) π := by
      refine ((i1.sub (i3.const_mul 2)).add i2).congr (.of_forall fun x ↦ ?_)
      simp only [Pi.sub_apply, Pi.add_apply, hyg]; ring
    rw [← integral_const_mul, ← integral_sub (i4.const_mul 2) i5, ← integral_sub i1 i2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hyg]; ring
  have e2 : ∫ x, y x ^ 2 ∂π ≤ 2 * ∫ x, t x ^ 2 ∂π + 2 * ∫ x, g x ^ 2 ∂π := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2)
      (i2.const_mul 2)]
    refine integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _)
      ((i1.const_mul 2).add (i2.const_mul 2)) (.of_forall fun x ↦ ?_)
    simp only [hyg]
    nlinarith [sq_nonneg (t x + g x)]
  rw [e1]
  have h0 : 0 ≤ ∫ x, t x ^ 2 ∂π := integral_nonneg fun x ↦ sq_nonneg _
  have hi : 0 < C⁻¹ := by positivity
  have hi1 : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
  have h3 : ∫ x, g x ^ 2 ∂π ≤ (1 - C⁻¹) * ∫ x, t x ^ 2 ∂π := hgap.trans (by gcongr; nlinarith)
  have h4 : ∫ x, t x ^ 2 ∂π ≤ C * (∫ x, t x ^ 2 ∂π - ∫ x, g x ^ 2 ∂π) := by
    rw [← inv_mul_le_iff₀ (by linarith)]; linarith
  nlinarith

end IsPerronFunction

end QVE

end

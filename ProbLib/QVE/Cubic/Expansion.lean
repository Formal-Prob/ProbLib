/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Cubic.Data
public import ProbLib.QVE.Cubic.Perron
public import ProbLib.QVE.ScaledKernel

import Architect
import Mathlib.Probability.Kernel.MeasurableIntegral
import ProbLib.QVE.Cubic.Equation
import ProbLib.QVE.SaturatedOperator
import ProbLib.QVE.Stability

/-!
# The cubic equation for perturbed solutions

Let `m` be a bounded solution of the quadratic vector equation at `z` with small imaginary part, and
let `g` be a nearby solution of the equation with error `d`. This file states the cubic equation for the
component of `g - m` in the bad direction in terms of functions on `X`. The coefficients are expanded in
the size `α` of `Im m`. If `g` is the solution at a nearby point `z + ω`, take `d = ω`; the equation
then describes the shape of the solution near `z`.

## Main definitions

* `QVE.badComponent`: the component in the bad direction, `∫ f h / ‖m‖`.
* `QVE.cubicAlpha`: the size `α` of `Im m`.
* `QVE.cubicBeta`: the distance `β = 1 - ‖F‖`.
* `QVE.IsCubicExpansion`: the cubic equation, its coefficients and the control of `g - m`.

## Main statements

* `QVE.exists_forall_isCubicExpansion`: existence with uniform constants.
* `QVE.exists_forall_exists_isCubicExpansion`: the version for uniformly primitive profiles.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Propositions 8.2 and 10.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal

namespace QVE

universe u

/-- The component of `h` in the bad direction, `∫ f h / ‖m‖`, where `f` is the Perron function of the
saturated operator of `m`. For `h = m` the imaginary part is `α = ∫ f Im m / ‖m‖`. -/
@[blueprint "def:qve-bad-component"
  (title := /-- Component in the bad direction -/)
  (statement := /-- For $m,h\colon X\to\mathbb C$ and $f\colon X\to\mathbb R$ let $\Theta(h)=\int\frac{f}{|m|}h\,d\pi$. -/)]
def badComponent {X : Type*} [MeasurableSpace X] (π : Measure X) (m : X → ℂ) (f : X → ℝ)
    (h : X → ℂ) : ℂ := ∫ x, ((f x / ‖m x‖ : ℝ) : ℂ) * h x ∂π

/-- The size `α = Im Θ(m)` of the imaginary part of a solution, seen by the Perron function `f`. For a
bounded solution it is `∫ f Im m / ‖m‖`, `QVE.im_badComponent_self`. -/
@[blueprint "def:qve-cubic-alpha"
  (title := /-- The size of the imaginary part -/)
  (statement := /-- For $m\colon X\to\mathbb C$ and $f\colon X\to\mathbb R$ let $\alpha=\operatorname{Im}\Theta(m)$, \cref{def:qve-bad-component}. -/)]
def cubicAlpha {X : Type*} [MeasurableSpace X] (π : Measure X) (m : X → ℂ) (f : X → ℝ) : ℝ :=
  (badComponent π m f m).im

/-- The distance `β = 1 - ‖F‖` of the norm of the saturated operator to `1`. It vanishes at the points of
the support of the density of states. If the kernel of `F` is not square integrable, then `β = 1`. -/
@[blueprint "def:qve-cubic-beta"
  (title := /-- The distance of the saturated norm to one -/)
  (statement := /-- For $S\colon X\times X\to\mathbb R$ and $m\colon X\to\mathbb C$ let $\beta=1-\lambda$, where $\lambda$ is the norm of the operator on $L^2(\pi)$, \cref{def:integral-operator}, with the scaled kernel $S^{(|m|)}$, \cref{def:scaled-kernel}. -/)]
def cubicBeta {X : Type*} [MeasurableSpace X] (π : Measure X) [SFinite π] (S : X → X → ℝ)
    (m : X → ℂ) : ℝ :=
  1 - ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖m x‖)‖

/-- **The cubic equation at a bounded solution** `m`, with the Perron function `f` of the saturated
operator `F` and one constant `C ≥ 1`. With `α`, `β`, `σ`, `ψ` as in
`QVE.cubicAlpha`, `QVE.cubicBeta`, `QVE.cubicSigma`, `QVE.cubicPsi` and `τ = ψ - σ²`, the coefficients are `μ₁ = β - 2iασ + 2α²τ`, `μ₂ = σ + 3iατ` and
`μ₃ = τ` up to errors `α³ + Im z`, `α² + Im z` and `α`. The function `b` is the bad direction. For a
solution `g` with error `d` in the ball of radius `C⁻¹` around `m`, the last fields control `g - m`, the
cubic equation for the component `Θ` of `g - m`, and averages of `g - m`. -/
@[blueprint "def:qve-cubic-expansion"
  (title := /-- The cubic equation at a solution -/)
  (statement := /-- Let $m$ be a function on $X$, $S$ a real function on $X\times X$ with kernel $\kappa$, $a\colon X\to\mathbb R$, $z\in\mathbb C$ and $C\ge1$. Let $f$ be a Perron function with constant $C$, \cref{def:perron-function}, of the scaled kernel $S^{(|m|)}$, \cref{def:scaled-kernel}, and let $\alpha,\beta,\sigma,\psi$ be as in \cref{def:qve-cubic-alpha,def:qve-cubic-beta,def:qve-cubic-sigma,def:qve-cubic-psi}. Put $\eta=\operatorname{Im}z$ and let $\Theta$ be the component of \cref{def:qve-bad-component}. A \emph{cubic expansion} at $m$ with constant $C$ consists of measurable $b,t\colon X\to\mathbb C$ bounded by $C$ and $\mu_1,\mu_2,\mu_3\in\mathbb C$ with $\beta\ge0$, $0\le\psi\le C$, $|\sigma|\le C$, $\psi+\sigma^2\ge C^{-1}$, $\beta\alpha\le C\eta\le C^2\beta\alpha$, $|b-f|\le C\alpha$, and with $\tau=\psi-\sigma^2$, \[|\mu_1-(\beta-2i\alpha\sigma+2\alpha^2\tau)|\le C(\alpha^3+\eta),\quad|\mu_2-(\sigma+3i\alpha\tau)|\le C(\alpha^2+\eta),\quad|\mu_3-\tau|\le C\alpha.\] Moreover for all $g,d$ that solve the equation at $z$, \cref{def:qve-perturbed}, with $|d|\le D\le1$ and $|g-m|\le C^{-1}$ on $X$, the number $\Theta=\Theta(g-m)$ satisfies $|g-m|\le C(|\Theta|+D)$, $|g-m-\Theta|m|b|\le C(|\Theta|^2+D)$ and \[\Bigl|\mu_1\Theta-\mu_2\Theta^2-\mu_3\Theta^3-\int|m|b\,d\,d\pi-\Theta\int t\,d\,d\pi\Bigr|\le C(|\Theta|^4+D^2),\] and for every measurable $w$ with $|w|\le W$ there is a measurable $w'$ with $|w'|\le CW$, chosen before $g,d$, such that $|\int w(g-m)-\Theta\int w|m|b-\int w'd|\le CW(|\Theta|^2+D^2)$. -/)]
structure IsCubicExpansion {X : Type*} [MeasurableSpace X] (π : Measure X) [SFinite π]
    (S : X → X → ℝ) (a : X → ℝ) (z : ℂ) (m : X → ℂ) (f : X → ℝ) (b t : X → ℂ) (μ₁ μ₂ μ₃ : ℂ)
    (C : ℝ) : Prop where
  perron : IsPerronFunction π (scaledKernel S fun x ↦ ‖m x‖) f C
  beta_nonneg : 0 ≤ cubicBeta π S m
  psi_nonneg : 0 ≤ cubicPsi π S m f
  psi_le : cubicPsi π S m f ≤ C
  abs_sigma_le : |cubicSigma π m f| ≤ C
  inv_le : C⁻¹ ≤ cubicPsi π S m f + cubicSigma π m f ^ 2
  beta_mul_le : cubicBeta π S m * cubicAlpha π m f ≤ C * z.im
  im_le : z.im ≤ C * (cubicBeta π S m * cubicAlpha π m f)
  measurable_b : Measurable b
  measurable_t : Measurable t
  norm_b_le : ∀ x, ‖b x‖ ≤ C
  norm_t_le : ∀ x, ‖t x‖ ≤ C
  norm_b_sub_le : ∀ x, ‖b x - f x‖ ≤ C * cubicAlpha π m f
  linear : ‖μ₁ - (cubicBeta π S m - 2 * I * cubicAlpha π m f * cubicSigma π m f +
    2 * cubicAlpha π m f ^ 2 * (cubicPsi π S m f - cubicSigma π m f ^ 2))‖ ≤
      C * (cubicAlpha π m f ^ 3 + z.im)
  quadratic : ‖μ₂ - (cubicSigma π m f + 3 * I * cubicAlpha π m f *
    (cubicPsi π S m f - cubicSigma π m f ^ 2))‖ ≤ C * (cubicAlpha π m f ^ 2 + z.im)
  cubic : ‖μ₃ - (cubicPsi π S m f - cubicSigma π m f ^ 2)‖ ≤ C * cubicAlpha π m f
  norm_sub_le : ∀ (g d : X → ℂ) (D : ℝ), IsPerturbedSolution (profileKernel π S) a z d g → D ≤ 1 →
    (∀ x, ‖d x‖ ≤ D) → (∀ x, ‖g x - m x‖ ≤ C⁻¹) → ∀ x,
      ‖g x - m x‖ ≤ C * (‖badComponent π m f (g - m)‖ + D) ∧
      ‖g x - m x - badComponent π m f (g - m) * (‖m x‖ * b x)‖ ≤
        C * (‖badComponent π m f (g - m)‖ ^ 2 + D)
  equation : ∀ (g d : X → ℂ) (D : ℝ), IsPerturbedSolution (profileKernel π S) a z d g → D ≤ 1 →
    (∀ x, ‖d x‖ ≤ D) → (∀ x, ‖g x - m x‖ ≤ C⁻¹) →
      ‖μ₁ * badComponent π m f (g - m) - μ₂ * badComponent π m f (g - m) ^ 2 -
        μ₃ * badComponent π m f (g - m) ^ 3 - ∫ x, ‖m x‖ * b x * d x ∂π -
        badComponent π m f (g - m) * ∫ x, t x * d x ∂π‖ ≤
          C * (‖badComponent π m f (g - m)‖ ^ 4 + D ^ 2)
  average : ∀ (w : X → ℂ) (W : ℝ), Measurable w → (∀ x, ‖w x‖ ≤ W) →
    ∃ w' : X → ℂ, Measurable w' ∧ (∀ x, ‖w' x‖ ≤ C * W) ∧ ∀ (g d : X → ℂ) (D : ℝ),
      IsPerturbedSolution (profileKernel π S) a z d g → D ≤ 1 → (∀ x, ‖d x‖ ≤ D) →
      (∀ x, ‖g x - m x‖ ≤ C⁻¹) →
        ‖∫ x, w x * (g x - m x) ∂π - badComponent π m f (g - m) * ∫ x, w x * (‖m x‖ * b x) ∂π -
          ∫ x, w' x * d x ∂π‖ ≤ C * W * (‖badComponent π m f (g - m)‖ ^ 2 + D ^ 2)

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ}
  {M : ℝ≥0} {a : X → ℝ} {z : ℂ} {m g d : X → ℂ} {Φ : ℝ}

/-- The equation for the scaled difference `u = (g - m) / ‖m‖` of two solutions. -/
@[blueprint "lem:qve-scaled-difference"
  (title := /-- Equation for the scaled difference -/)
  (statement := /-- Let $\pi$ be a probability measure, $S$ a profile, \cref{def:qve-profile}, and let $m$ and $g$ solve the equation at $z$ with errors $0$ and $d$, \cref{def:qve-perturbed}. Let $j=\bar m/|m|$, let $F$ be the integral transform of $S^{(|m|)}$, \cref{def:scaled-kernel}, and $u=(g-m)/|m|$. Then $j^2u=(1+ju)(Fu+|m|d)$ at every point. -/)
  (proof := /-- By \cref{lem:qve-difference}, $Fu+|m|d=|m|\frac{g-m}{mg}$. Insert $|m|^2=m\bar m$. -/)
  (latexEnv := "lemma")]
private theorem sq_mul_div_eq (hS : IsProfile π S M)
    (hm : IsPerturbedSolution (profileKernel π S) a z 0 m)
    (hg : IsPerturbedSolution (profileKernel π S) a z d g) (x : X) :
    (((m x).re / ‖m x‖ : ℝ) - I * ((m x).im / ‖m x‖ : ℝ)) ^ 2 * ((g x - m x) / ‖m x‖) =
      (1 + (((m x).re / ‖m x‖ : ℝ) - I * ((m x).im / ‖m x‖ : ℝ)) * ((g x - m x) / ‖m x‖)) *
        (integralTransform π (scaledKernel S fun x ↦ ‖m x‖) (fun x ↦ (g x - m x) / ‖m x‖) x +
          ‖m x‖ * d x) := by
  have := hS.isFiniteKernel
  have h1 := hm.sub_div_sub_eq hg x
  have h2 := hS.integralTransform_scaledKernel_div (r := fun x ↦ ‖m x‖)
    (fun x ↦ norm_ne_zero_iff.2 (hm.ne_zero x)) (fun x ↦ g x - m x) x
  have hn : (‖m x‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hm.ne_zero x))
  have hm0 := hm.ne_zero x
  have hg0 := hg.ne_zero x
  have e1 : (((m x).re / ‖m x‖ : ℝ) - I * ((m x).im / ‖m x‖ : ℝ) : ℂ) =
      starRingEnd ℂ (m x) / ‖m x‖ := by
    rw [← re_add_im (starRingEnd ℂ (m x)), conj_re, conj_im]
    push_cast
    field_simp
    ring
  have e2 : (‖m x‖ : ℂ) ^ 2 = m x * starRingEnd ℂ (m x) := by
    rw [mul_conj, normSq_eq_norm_sq]; push_cast; rfl
  have e3 : ‖m x‖ * ∫ y, (g y - m y) ∂profileKernel π S x + ‖m x‖ * d x =
      ‖m x‖ * ((g x - m x) / (m x * g x)) := by
    simp only [sub_self, Pi.zero_apply, sub_zero, zero_add] at h1
    rw [← mul_add, ← h1]
    ring
  rw [h2, e3, e1]
  field_simp
  rw [e2]
  ring

omit [IsProbabilityMeasure π] in
/-- The imaginary part of the bad component of the solution itself. -/
@[blueprint "lem:qve-bad-component-im"
  (title := /-- Imaginary part of the bad component -/)
  (statement := /-- Let $m$ be bounded and measurable without zeros and $f$ bounded and measurable. Then $\operatorname{Im}\Theta(m)=\int f\frac{\operatorname{Im}m}{|m|}\,d\pi$, \cref{def:qve-bad-component}. -/)
  (proof := /-- The weight is real. -/)
  (latexEnv := "lemma")]
theorem im_badComponent {f : X → ℝ} {h : X → ℂ}
    (hi : Integrable (fun x ↦ ((f x / ‖m x‖ : ℝ) : ℂ) * h x) π) :
    (badComponent π m f h).im = ∫ x, f x * ((h x).im / ‖m x‖) ∂π := by
  rw [badComponent, ← RCLike.im_eq_complex_im, ← integral_im hi]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [RCLike.im_eq_complex_im, im_ofReal_mul]
  ring

/-- The size `α` of the imaginary part and its relation to the norm of the saturated operator. -/
@[blueprint "lem:qve-expansion-size"
  (title := /-- Size of the imaginary part -/)
  (statement := /-- Let $S$ be a profile, \cref{def:qve-profile}, and $m$ a bounded solution at $z$ with bound $\Phi$, \cref{def:qve-bounded-solution}, with $|m|\ge c_0>0$, and let $f$ be a Perron function of $S^{(|m|)}$ with constant $C$, \cref{def:perron-function,def:scaled-kernel}. Then $\operatorname{Im}\Theta(m)=\int f\frac{\operatorname{Im}m}{|m|}\,d\pi$, \cref{def:qve-bad-component}, and $(1-\lambda)\operatorname{Im}\Theta(m)\le C\Phi\operatorname{Im}z$. -/)
  (proof := /-- The first part is \cref{lem:qve-bad-component-im}. The second is \cref{thm:qve-saturated-norm-formula} with $\int f|m|\le C\Phi$. -/)
  (latexEnv := "lemma")]
theorem im_badComponent_self (hS : IsProfile π S M)
    (hm : IsBoundedSolution (profileKernel π S) a Φ z m) {f : X → ℝ} {C c₀ : ℝ}
    (hf : IsPerronFunction π (scaledKernel S fun x ↦ ‖m x‖) f C) (hc₀ : 0 < c₀)
    (hmc : ∀ x, c₀ ≤ ‖m x‖) :
    cubicAlpha π m f = ∫ x, f x * ((m x).im / ‖m x‖) ∂π ∧
      cubicBeta π S m * cubicAlpha π m f ≤ C * Φ * z.im := by
  have hfn (x) : ‖f x‖ ≤ C := (Real.norm_of_nonneg (hf.pos_and_norm_le x).1.le).trans_le (hf.le x)
  have hC0 : 0 ≤ C := by linarith [hf.one_le]
  have e : cubicAlpha π m f = ∫ x, f x * ((m x).im / ‖m x‖) ∂π := by
    refine im_badComponent (.of_bound ((measurable_ofReal.comp
      (hf.measurable.div hm.measurable.norm)).mul hm.measurable).aestronglyMeasurable (C / c₀ * Φ)
      (.of_forall fun x ↦ norm_mul_le_of_le ?_ (hm.norm_le x)))
    rw [norm_real, norm_div, norm_norm]
    exact div_le_div₀ hC0 (hfn x) hc₀ (hmc x)
  refine ⟨e, ?_⟩
  rw [e, cubicBeta, hm.one_sub_norm_saturated_mul hS hf.measurable ⟨C, hfn⟩ hf.eigen, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hm.im_param_nonneg
  have h1 := norm_integral_le_of_norm_le_const (μ := π) (f := fun x ↦ f x * ‖m x‖)
    (.of_forall fun x ↦ norm_mul_le_of_le (hfn x) ((norm_norm _).trans_le (hm.norm_le x)))
  rw [probReal_univ, mul_one] at h1
  exact (Real.le_norm_self _).trans h1

/-- The real part dominates if the imaginary part is small. -/
@[blueprint "lem:qve-expansion-real-part"
  (title := /-- Size of the real part -/)
  (statement := /-- Let $m\colon X\to\mathbb C$ be measurable without zeros on a probability space and $|\operatorname{Im}m|\le\frac12|m|$. Then $\int(\operatorname{Re}m/|m|)^2\,d\pi\ge\frac12$. -/)
  (proof := /-- By \cref{lem:cubic-phase-functions}, the integrand is at most one and at least $1-1/4$. Integrate. -/)
  (latexEnv := "lemma")]
private theorem half_le_integral_re_sq (hm : Measurable m) (h0 : ∀ x, m x ≠ 0)
    (h : ∀ x, |(m x).im / ‖m x‖| ≤ 1 / 2) : 1 / 2 ≤ ∫ x, ((m x).re / ‖m x‖) ^ 2 ∂π := by
  have hi : Integrable (fun x ↦ ((m x).re / ‖m x‖) ^ 2) π := by
    refine .of_bound (((measurable_re.comp hm).div hm.norm).pow_const 2).aestronglyMeasurable 1
      (.of_forall fun x ↦ ?_)
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (abs_re_div_norm_le_one _)
  calc (1 / 2 : ℝ) = ∫ _, 1 / 2 ∂π := by simp
    _ ≤ _ := integral_mono (integrable_const _) hi fun x ↦ ?_
  have h2 := (abs_phase_le_and_sq_add_sq (norm_pos_iff.2 (h0 x))).2
  have h3 := sq_le_sq' (abs_le.1 (h x)).1 (abs_le.1 (h x)).2
  simp only
  linarith

section ScaledDifference

variable (hS : IsProfile π S M) (hm : IsBoundedSolution (profileKernel π S) a Φ z m)
  {c₀ δ D : ℝ} (hc₀ : 0 < c₀) (hmc : ∀ x, c₀ ≤ ‖m x‖) {N : ℝ≥0}
  (hF : HasL2Rows π (scaledKernel S fun x ↦ ‖m x‖) N) {fb rb cb sb : BoundedMeasurable X}
  {f : X → ℝ} (hf : ∀ x, fb x = f x) (hr : ∀ x, rb x = (‖m x‖ : ℝ))
  (hc : ∀ x, cb x = (((m x).re / ‖m x‖ : ℝ) : ℂ))
  (hs : ∀ x, sb x = (((m x).im / ‖m x‖ : ℝ) : ℂ))
include hS hm hc₀ hmc hF hf hr hc hs

/-- The scaled difference and the error as elements of the algebra of bounded functions. -/
@[blueprint "lem:qve-scaled-difference-algebra"
  (title := /-- The scaled difference in the algebra of bounded functions -/)
  (statement := /-- In the setting of \cref{lem:qve-scaled-difference} let $|m|\ge c_0>0$, $|g-m|\le\delta$ and $|d|\le D$, let $f$ be bounded and measurable and let $F$ be the map of \cref{def:integral-transform-linear-map}. In $\mathcal B(X)$, \cref{def:bounded-measurable}, there are elements $u$ and $e$ with the values of $(g-m)/|m|$ and $d$, with $\|u\|\le\delta/c_0$ and $\|e\|\le D$, that satisfy $j^2u=(1+ju)(Fu+|m|e)$ and $\varphi(fu)=\Theta(g-m)$, \cref{def:qve-bad-component}. -/)
  (proof := /-- The function $d$ is measurable by the equation. Use \cref{lem:qve-scaled-difference,lem:to-bounded-apply}. -/)
  (latexEnv := "lemma")]
private theorem exists_scaled_difference
    (hg : IsPerturbedSolution (profileKernel π S) a z d g)
    (hδ : ∀ x, ‖g x - m x‖ ≤ δ) (hd : ∀ x, ‖d x‖ ≤ D) :
    ∃ u e : BoundedMeasurable X, (∀ x, u x = (g x - m x) / ‖m x‖) ∧ (∀ x, e x = d x) ∧
      ‖u‖ ≤ δ / c₀ ∧ ‖e‖ ≤ D ∧
      (cb - I • sb) ^ 2 * u = (1 + (cb - I • sb) * u) * (integralTransformLinearMap hF u + rb * e) ∧
      integralLinearMap π (fb * u) = badComponent π m f (g - m) := by
  have := hS.isFiniteKernel
  obtain ⟨x₀⟩ : Nonempty X := π.nonempty_of_neZero
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ x₀)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hd x₀)
  have hdm : Measurable d := by
    have e : d = fun x ↦ (g x - m x) / (m x * g x) - ∫ y, (g y - m y) ∂profileKernel π S x := by
      ext x
      have := hm.toIsPerturbedSolution.sub_div_sub_eq hg x
      simp only [sub_self, Pi.zero_apply, sub_zero, zero_add] at this
      exact this.symm
    rw [e]
    exact ((hg.measurable.sub hm.measurable).div (hm.measurable.mul hg.measurable)).sub
      (hg.measurable.sub hm.measurable).stronglyMeasurable.integral_kernel.measurable
  have hum : Measurable fun x ↦ (g x - m x) / (‖m x‖ : ℂ) :=
    (hg.measurable.sub hm.measurable).div (measurable_ofReal.comp hm.measurable.norm)
  obtain ⟨vu, nu⟩ := toBounded_apply hum (B := δ / c₀) fun x ↦ by
    rw [norm_div, norm_real, norm_norm]
    exact div_le_div₀ hδ0 (hδ x) hc₀ (hmc x)
  obtain ⟨ve, ne⟩ := toBounded_apply hdm hd
  refine ⟨_, _, vu, ve, nu (by positivity), ne hD0, ?_, ?_⟩
  · ext x
    simpa [integralTransformLinearMap_apply, hr, hc, hs, vu, ve, funext vu] using
      sq_mul_div_eq hS hm.toIsPerturbedSolution hg x
  · rw [integralLinearMap_apply, badComponent]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [BoundedMeasurable.mul_apply, hf, vu, Pi.sub_apply]
    push_cast
    ring

variable {kb b t : BoundedMeasurable X} {K lam α η σ ψ : ℝ} {μ a' : ℂ}
  (h : CubicData (integralLinearMap π) (integralTransformLinearMap hF) fb rb cb sb kb lam α η σ ψ K)
  (hα : 16 * K ^ 6 * α ≤ 1)
  (hδK : δ / c₀ ≤ (32 * K ^ 3)⁻¹)
include h hα hδK

/-- Control of the difference in the notation of functions. -/
@[blueprint "lem:qve-expansion-difference"
  (title := /-- Control of the difference -/)
  (statement := /-- In the setting of \cref{lem:qve-scaled-difference-algebra} let $f,r,c,s$ be part of cubic data with constant $K$, \cref{def:cubic-data}, for the maps $\varphi$ and $F$, with $16K^6\alpha\le1$, let $b,t$ be a bad direction, \cref{def:cubic-bad-direction}, and let $\delta/c_0\le(32K^3)^{-1}$ and $D\le1$. With $\Theta=\Theta(g-m)$ and $B=8K^3$ let $C\ge2\Phi B^2$ and $C\ge17\Phi B^5$. Then $|g-m|\le C(|\Theta|+D)$ and $|g-m-\Theta|m|b|\le C(|\Theta|^2+D)$. -/)
  (proof := /-- Multiply the bounds of \cref{prop:cubic-decomposition} by $|m|\le\Phi$. -/)
  (latexEnv := "lemma")]
private theorem expansion_difference
    (hb : IsBadDirection (integralLinearMap π) (integralTransformLinearMap hF) fb cb sb b t μ a')
    (hg : IsPerturbedSolution (profileKernel π S) a z d g)
    (hδ : ∀ x, ‖g x - m x‖ ≤ δ) (hd : ∀ x, ‖d x‖ ≤ D)
    (hD1 : D ≤ 1) {C : ℝ} (hC₁ : Φ * (2 * (8 * K ^ 3) ^ 2) ≤ C)
    (hC₂ : Φ * (17 * (8 * K ^ 3) ^ 5) ≤ C) (x : X) :
    ‖g x - m x‖ ≤ C * (‖badComponent π m f (g - m)‖ + D) ∧
      ‖g x - m x - badComponent π m f (g - m) * (‖m x‖ * b x)‖ ≤
        C * (‖badComponent π m f (g - m)‖ ^ 2 + D) := by
  obtain ⟨u, e, hu, -, hun, hen, he, hΘ⟩ :=
    exists_scaled_difference hS hm hc₀ hmc hF hf hr hc hs hg hδ hd
  obtain ⟨h1, h2⟩ := hb.norm_sub_smul_le h hα he (hun.trans hδK) (hen.trans hD1)
  rw [hΘ] at h1 h2
  have hK := h.one_le
  have hn : (‖m x‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hm.ne_zero x))
  have hΦ : ‖(‖m x‖ : ℂ)‖ ≤ Φ := by rw [norm_real, norm_norm]; exact hm.norm_le x
  have hΦ0 : 0 ≤ Φ := (norm_nonneg _).trans hΦ
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hd x)
  constructor
  · have e1 : g x - m x = ‖m x‖ * u x := by rw [hu, mul_div_cancel₀ _ hn]
    rw [e1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hC₁ (by positivity))
    rw [mul_assoc Φ]
    refine norm_mul_le_of_le hΦ ((u.norm_apply_le x).trans (h1.trans ?_))
    gcongr
  · have e1 : g x - m x - badComponent π m f (g - m) * (‖m x‖ * b x) =
        ‖m x‖ * (u - badComponent π m f (g - m) • b : BoundedMeasurable X) x := by
      simp only [BoundedMeasurable.sub_apply, BoundedMeasurable.smul_apply, hu]
      rw [mul_sub, mul_div_cancel₀ _ hn]
      ring
    rw [e1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hC₂ (by positivity))
    rw [mul_assoc Φ]
    refine norm_mul_le_of_le hΦ (BoundedMeasurable.norm_apply_le _ x |>.trans (h2.trans ?_))
    gcongr

/-- The cubic equation and the averages in the notation of functions. -/
@[blueprint "lem:qve-expansion-equation"
  (title := /-- The cubic equation for functions -/)
  (statement := /-- In the setting of \cref{lem:qve-expansion-difference} let $\nu_2=\varphi(j^3b^3)$ and $\nu_3=2\varphi(j^3b^2t)-\varphi(j^4b^4)$. Then $|\mu\Theta-\nu_2\Theta^2-\nu_3\Theta^3-\int|m|b\,d\,d\pi-\Theta\int2t|m|\,d\,d\pi|\le4300B^{13}(|\Theta|^4+D^2)$. -/)
  (proof := /-- This is \cref{thm:cubic-equation} for the elements of \cref{lem:qve-scaled-difference-algebra}. -/)
  (latexEnv := "lemma")]
private theorem expansion_equation
    (hb : IsBadDirection (integralLinearMap π) (integralTransformLinearMap hF) fb cb sb b t μ a')
    (hg : IsPerturbedSolution (profileKernel π S) a z d g)
    (hδ : ∀ x, ‖g x - m x‖ ≤ δ) (hd : ∀ x, ‖d x‖ ≤ D)
    (hD1 : D ≤ 1) :
    ‖μ * badComponent π m f (g - m) -
        integralLinearMap π ((cb - I • sb) ^ 3 * b ^ 3) * badComponent π m f (g - m) ^ 2 -
        (2 * integralLinearMap π ((cb - I • sb) ^ 3 * b ^ 2 * t) -
          integralLinearMap π ((cb - I • sb) ^ 4 * b ^ 4)) * badComponent π m f (g - m) ^ 3 -
        ∫ x, ‖m x‖ * b x * d x ∂π -
        badComponent π m f (g - m) * ∫ x, 2 * (t x * ‖m x‖) * d x ∂π‖ ≤
      4300 * (8 * K ^ 3) ^ 13 * (‖badComponent π m f (g - m)‖ ^ 4 + D ^ 2) := by
  obtain ⟨u, e, -, hev, hun, hen, he, hΘ⟩ :=
    exists_scaled_difference hS hm hc₀ hmc hF hf hr hc hs hg hδ hd
  have h1 := hb.norm_cubic_le h hα he (hun.trans hδK) (hen.trans hD1)
  rw [hΘ] at h1
  have hK := h.one_le
  have e1 : integralLinearMap π (b * rb * e) = ∫ x, ‖m x‖ * b x * d x ∂π := by
    simp [integralLinearMap_apply, hr, hev, mul_comm (b _) _]
  have e2 : ∫ x, 2 * (t x * ‖m x‖) * d x ∂π = 2 * integralLinearMap π (t * rb * e) := by
    simp only [integralLinearMap_apply, BoundedMeasurable.mul_apply, hr, hev, mul_assoc,
      integral_const_mul]
  rw [e2, ← e1]
  refine (congrArg norm ?_).trans_le (h1.trans ?_)
  · ring
  · gcongr

/-- Averages of the difference in the notation of functions. -/
@[blueprint "lem:qve-expansion-average"
  (title := /-- Averages for functions -/)
  (statement := /-- In the setting of \cref{lem:qve-expansion-difference} let $w$ be measurable with $|w|\le W$. Let $C\ge\Phi B^2$ and $C\ge16\Phi B^5$. There is a measurable $w'$ with $|w'|\le CW$, which depends on neither $g$ nor $d$, such that $|\int w(g-m)-\Theta\int w|m|b-\int w'd|\le CW(|\Theta|^2+D^2)$. -/)
  (proof := /-- Apply \cref{prop:cubic-average} to $w|m|$ and use \cref{lem:qve-scaled-difference-algebra}. -/)
  (latexEnv := "lemma")]
private theorem expansion_average
    (hb : IsBadDirection (integralLinearMap π) (integralTransformLinearMap hF) fb cb sb b t μ a')
    {w : X → ℂ} {W : ℝ} (hw : Measurable w) (hW : ∀ x, ‖w x‖ ≤ W)
    {C : ℝ} (hC₁ : Φ * (8 * K ^ 3) ^ 2 ≤ C) (hC₂ : Φ * (16 * (8 * K ^ 3) ^ 5) ≤ C) :
    ∃ w' : X → ℂ, Measurable w' ∧ (∀ x, ‖w' x‖ ≤ C * W) ∧
      ∀ (g d : X → ℂ) (D : ℝ), IsPerturbedSolution (profileKernel π S) a z d g → D ≤ 1 →
        (∀ x, ‖d x‖ ≤ D) → (∀ x, ‖g x - m x‖ ≤ δ) →
        ‖∫ x, w x * (g x - m x) ∂π - badComponent π m f (g - m) * ∫ x, w x * (‖m x‖ * b x) ∂π -
          ∫ x, w' x * d x ∂π‖ ≤ C * W * (‖badComponent π m f (g - m)‖ ^ 2 + D ^ 2) := by
  obtain ⟨x₀⟩ : Nonempty X := π.nonempty_of_neZero
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW x₀)
  have hΦ0 : 0 ≤ Φ := (norm_nonneg _).trans (hm.norm_le x₀)
  have hK := h.one_le
  obtain ⟨vw, nw⟩ := toBounded_apply (u := fun x ↦ w x * (‖m x‖ : ℂ))
    (hw.mul (measurable_ofReal.comp hm.measurable.norm)) (B := W * Φ) fun x ↦
      norm_mul_le_of_le (hW x) (by rw [norm_real, norm_norm]; exact hm.norm_le x)
  have nw := nw (by positivity)
  obtain ⟨w', hw', hw'e⟩ := hb.exists_norm_average_sub_le h hα
    (toBounded fun x ↦ w x * (‖m x‖ : ℂ))
  refine ⟨w', w'.measurable, fun x ↦ (w'.norm_apply_le x).trans (hw'.trans ?_), ?_⟩
  · calc _ ≤ (8 * K ^ 3) ^ 2 * (W * Φ) := by gcongr
      _ = Φ * (8 * K ^ 3) ^ 2 * W := by ring
      _ ≤ _ := by gcongr
  intro g d D hg hD1 hd hδ
  obtain ⟨u, e, hu, hev, hun, hen, he, hΘ⟩ :=
    exists_scaled_difference hS hm hc₀ hmc hF hf hr hc hs hg hδ hd
  have h1 := hw'e u e he (hun.trans hδK) (hen.trans hD1)
  rw [hΘ] at h1
  have hn (x) : (‖m x‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hm.ne_zero x))
  have e1 : ∫ x, w x * (g x - m x) ∂π =
      integralLinearMap π (toBounded (fun x ↦ w x * (‖m x‖ : ℂ)) * u) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [BoundedMeasurable.mul_apply, vw, hu]
    rw [mul_assoc, mul_div_cancel₀ _ (hn x)]
  have e2 : ∫ x, w x * (‖m x‖ * b x) ∂π =
      integralLinearMap π (toBounded (fun x ↦ w x * (‖m x‖ : ℂ)) * b) := by
    simp [integralLinearMap_apply, vw, mul_assoc]
  have e3 : ∫ x, w' x * d x ∂π = integralLinearMap π (w' * e) := by
    simp [integralLinearMap_apply, hev]
  rw [e1, e2, e3]
  refine h1.trans ?_
  calc _ ≤ 16 * (8 * K ^ 3) ^ 5 * (W * Φ) * (‖badComponent π m f (g - m)‖ ^ 2 + D ^ 2) := by gcongr
    _ = Φ * (16 * (8 * K ^ 3) ^ 5) * W * (‖badComponent π m f (g - m)‖ ^ 2 + D ^ 2) := by ring
    _ ≤ _ := by gcongr

end ScaledDifference

/-- Bounds for `σ` and `ψ` at a solution with small imaginary part. -/
@[blueprint "lem:qve-expansion-sigma"
  (title := /-- Bounds for the coefficients -/)
  (statement := /-- In the setting of \cref{thm:cubic-data-exists} let $16K^6\alpha\le1$. Then $|\sigma|\le K^3$ and $(2K)^{-1}\le\psi+\sigma^2$. -/)
  (proof := /-- The first bound is $|\varphi(cf^3)|\le\|c\|\|f\|^3$. By \cref{lem:cubic-im}, $|s|\le2K^3\alpha\le\frac12$, so $\frac12\le\int c^2\le K(\psi+\sigma^2)$ by \cref{lem:qve-expansion-real-part}. -/)
  (latexEnv := "lemma")]
private theorem expansion_sigma (hm : Measurable m) (h0 : ∀ x, m x ≠ 0)
    {F : BoundedMeasurable X →ₗ[ℂ] BoundedMeasurable X} {fb rb cb sb kb : BoundedMeasurable X}
    (hs : ∀ x, sb x = (((m x).im / ‖m x‖ : ℝ) : ℂ)) {lam α η σ ψ K : ℝ}
    (h : CubicData (integralLinearMap π) F fb rb cb sb kb lam α η σ ψ K)
    (hα : 16 * K ^ 6 * α ≤ 1) (hψ : ∫ x, ((m x).re / ‖m x‖) ^ 2 ∂π ≤ K * (ψ + σ ^ 2)) :
    |σ| ≤ K ^ 3 ∧ (2 * K)⁻¹ ≤ ψ + σ ^ 2 := by
  have hK := h.one_le
  constructor
  · have h1 : ‖(σ : ℂ)‖ ≤ 1 * K ^ 3 := by
      rw [← h.sigma_eq]
      refine (h.norm_le _).trans
        (norm_mul_le_of_le h.norm_c_le ((norm_pow_le' _ three_pos).trans ?_))
      exact pow_le_pow_left₀ (norm_nonneg _) h.norm_f_le 3
    rwa [norm_real, one_mul] at h1
  · have h2 : 2 * K ^ 3 * α ≤ 1 / 2 := by
      have h3 : K ^ 3 * α ≤ K ^ 6 * α :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) h.alpha_nonneg
      linarith
    have h4 := (half_le_integral_re_sq (π := π) hm h0 fun x ↦ by
      have h5 := (sb.norm_apply_le x).trans (h.norm_s_sub_le.2.2.trans h2)
      rwa [hs, norm_real] at h5).trans hψ
    rw [inv_le_iff_one_le_mul₀' (by positivity)]
    linarith

/-- The elements of the algebra of bounded functions that occur in the cubic data have the expected
values. -/
@[blueprint "lem:qve-expansion-values"
  (title := /-- Values of the cubic data -/)
  (statement := /-- Let $m$ be a bounded solution, \cref{def:qve-bounded-solution}, and $f$ a Perron function, \cref{def:perron-function}. Then the elements of $\mathcal B(X)$ given by $f$, $|m|$, $\operatorname{Re}m/|m|$ and $\operatorname{Im}m/|m|$, \cref{def:to-bounded}, have the values of these functions. -/)
  (proof := /-- The functions are measurable and bounded, so \cref{lem:to-bounded-real} applies. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = values of the cubic data
theorem toBounded_values (hm : IsBoundedSolution (profileKernel π S) a Φ z m)
    {k : X → X → ℝ} {f : X → ℝ} {C : ℝ} (hf : IsPerronFunction π k f C) :
    (∀ x, toBounded (fun x ↦ (f x : ℂ)) x = f x) ∧
      (∀ x, toBounded (fun x ↦ (‖m x‖ : ℂ)) x = (‖m x‖ : ℝ)) ∧
      (∀ x, toBounded (fun x ↦ (((m x).re / ‖m x‖ : ℝ) : ℂ)) x = (((m x).re / ‖m x‖ : ℝ) : ℂ)) ∧
      ∀ x, toBounded (fun x ↦ (((m x).im / ‖m x‖ : ℝ) : ℂ)) x = (((m x).im / ‖m x‖ : ℝ) : ℂ) := by
  exact ⟨(toBounded_real hf.measurable fun x ↦
      (abs_of_pos (hf.pos_and_norm_le x).1).trans_le (hf.le x)).1,
    (toBounded_real hm.measurable.norm fun x ↦ (abs_norm _).trans_le (hm.norm_le x)).1,
    (toBounded_real ((measurable_re.comp hm.measurable).div hm.measurable.norm)
      fun x ↦ abs_re_div_norm_le_one (m x)).1,
    (toBounded_real ((measurable_im.comp hm.measurable).div hm.measurable.norm)
      fun x ↦ abs_im_div_norm_le_one (m x)).1⟩

/-- A cubic expansion from cubic data and a bad direction. -/
@[blueprint "prop:qve-cubic-expansion-assembly"
  (title := /-- A cubic expansion from cubic data -/)
  (statement := /-- In the setting of \cref{lem:qve-expansion-difference}, with the data of \cref{thm:cubic-data-exists}, let the coefficients $\mu$, $\varphi(j^3b^3)$ and $2\varphi(j^3b^2t)-\varphi(j^4b^4)$ have the expansions of \cref{def:qve-cubic-expansion} with constants $L_1,L_2,L_3$. If $C$ is at least each of the listed numbers, then there is a cubic expansion with constant $C$. -/)
  (proof := /-- The bounds for the coefficients are \cref{lem:qve-expansion-size,lem:qve-expansion-sigma,prop:cubic-bad-direction-bounds}, and the last three fields are \cref{lem:qve-expansion-difference,lem:qve-expansion-equation,lem:qve-expansion-average}. The Perron function keeps its properties by \cref{lem:perron-mono}. -/)
  (latexEnv := "proposition")]
private theorem isCubicExpansion_of_cubicData (hS : IsProfile π S M)
    (hm : IsBoundedSolution (profileKernel π S) a Φ z m) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hmc : ∀ x, c₀ ≤ ‖m x‖) {f : X → ℝ} {C₁ : ℝ}
    (hf : IsPerronFunction π (scaledKernel S fun x ↦ ‖m x‖) f C₁)
    (hle1 : ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖m x‖)‖ ≤ 1) {N : ℝ≥0}
    (hF : HasL2Rows π (scaledKernel S fun x ↦ ‖m x‖) N) {fb rb cb sb kb b t : BoundedMeasurable X}
    (vf : ∀ x, fb x = f x) (vr : ∀ x, rb x = (‖m x‖ : ℝ))
    (vc : ∀ x, cb x = (((m x).re / ‖m x‖ : ℝ) : ℂ))
    (vs : ∀ x, sb x = (((m x).im / ‖m x‖ : ℝ) : ℂ)) {K L₁ L₂ L₃ C : ℝ} {μ a' : ℂ}
    (h : CubicData (integralLinearMap π) (integralTransformLinearMap hF) fb rb cb sb kb
      ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖m x‖)‖ (cubicAlpha π m f) z.im
      (cubicSigma π m f) (cubicPsi π S m f) K)
    (hψ0 : 0 ≤ cubicPsi π S m f) (hψK : cubicPsi π S m f ≤ K)
    (hψ : ∫ x, ((m x).re / ‖m x‖) ^ 2 ∂π ≤ K * (cubicPsi π S m f + cubicSigma π m f ^ 2))
    (hα : 16 * K ^ 6 * cubicAlpha π m f ≤ 1)
    (hb : IsBadDirection (integralLinearMap π) (integralTransformLinearMap hF) fb cb sb b t μ a')
    (h₁ : ‖μ - (cubicBeta π S m - 2 * I * cubicAlpha π m f * cubicSigma π m f +
      2 * cubicAlpha π m f ^ 2 * (cubicPsi π S m f - cubicSigma π m f ^ 2))‖ ≤
        L₁ * (cubicAlpha π m f ^ 3 + z.im))
    (h₂ : ‖integralLinearMap π ((cb - I • sb) ^ 3 * b ^ 3) - (cubicSigma π m f +
      3 * I * cubicAlpha π m f * (cubicPsi π S m f - cubicSigma π m f ^ 2))‖ ≤
        L₂ * (cubicAlpha π m f ^ 2 + z.im))
    (h₃ : ‖2 * integralLinearMap π ((cb - I • sb) ^ 3 * b ^ 2 * t) -
      integralLinearMap π ((cb - I • sb) ^ 4 * b ^ 4) -
        (cubicPsi π S m f - cubicSigma π m f ^ 2)‖ ≤ L₃ * cubicAlpha π m f)
    (hle : ∀ y ∈ [ |C₁|, 2 * K, K, K ^ 3, L₁, L₂, L₃, |C₁| * |Φ|, 16 * K ^ 5,
      2 * (8 * K ^ 3 * |Φ|), 32 * K ^ 3 / c₀, |Φ| * (2 * (8 * K ^ 3) ^ 2),
      |Φ| * (17 * (8 * K ^ 3) ^ 5), 4300 * (8 * K ^ 3) ^ 13, |Φ| * (8 * K ^ 3) ^ 2,
      |Φ| * (16 * (8 * K ^ 3) ^ 5)], y ≤ C) :
    IsCubicExpansion π S a z m f b (fun x ↦ 2 * (t x * ‖m x‖)) μ
      (integralLinearMap π ((cb - I • sb) ^ 3 * b ^ 3))
      (2 * integralLinearMap π ((cb - I • sb) ^ 3 * b ^ 2 * t) -
        integralLinearMap π ((cb - I • sb) ^ 4 * b ^ 4)) C := by
  obtain ⟨x₀⟩ : Nonempty X := π.nonempty_of_neZero
  have hΦ0 : 0 ≤ Φ := (norm_nonneg _).trans (hm.norm_le x₀)
  rw [abs_of_nonneg hΦ0, abs_of_nonneg (zero_le_one.trans hf.one_le)] at hle
  simp only [List.forall_mem_cons] at hle
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, -⟩ := hle
  obtain ⟨hbK, hbf, -, htK⟩ := hb.bounds h hα
  obtain ⟨hσ, hσψ⟩ := expansion_sigma hm.measurable hm.ne_zero vs h hα hψ
  have hK := h.one_le
  have hα0 := h.alpha_nonneg
  have hη0 := h.eta_nonneg
  have hδK : C⁻¹ / c₀ ≤ (32 * K ^ 3)⁻¹ := by
    rw [div_le_iff₀ hc₀] at c11
    rw [← one_div, div_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) c11
  exact
    { perron := hf.mono c1
      beta_nonneg := sub_nonneg.2 hle1
      psi_nonneg := hψ0
      psi_le := hψK.trans c3
      abs_sigma_le := hσ.trans c4
      inv_le := (inv_anti₀ (by positivity) c2).trans hσψ
      beta_mul_le := (im_badComponent_self hS hm hf hc₀ hmc).2.trans
        (mul_le_mul_of_nonneg_right c8 hη0)
      im_le := by
        rw [mul_comm (cubicBeta π S m)]
        exact h.eta_le.trans (mul_le_mul_of_nonneg_right c3 (mul_nonneg hα0 (sub_nonneg.2 hle1)))
      measurable_b := b.measurable
      measurable_t := (t.measurable.mul (measurable_ofReal.comp hm.measurable.norm)).const_mul 2
      norm_b_le := fun x ↦ (b.norm_apply_le x).trans (hbK.trans c2)
      norm_t_le := fun x ↦ (norm_mul_le_of_le (norm_ofNat 2).le (norm_mul_le_of_le
        ((t.norm_apply_le x).trans htK) ((norm_real _).trans_le ((norm_norm _).trans_le
          (hm.norm_le x))))).trans c10
      norm_b_sub_le := fun x ↦ by
        have h5 := (BoundedMeasurable.norm_apply_le _ x).trans hbf
        simp only [BoundedMeasurable.sub_apply, vf] at h5
        exact h5.trans (mul_le_mul_of_nonneg_right c9 hα0)
      linear := h₁.trans (mul_le_mul_of_nonneg_right c5 (by positivity))
      quadratic := h₂.trans (mul_le_mul_of_nonneg_right c6 (by positivity))
      cubic := h₃.trans (mul_le_mul_of_nonneg_right c7 hα0)
      norm_sub_le := fun g d D hg hD hd hδ ↦
        expansion_difference hS hm hc₀ hmc hF vf vr vc vs h hα hδK hb hg hδ hd hD c12 c13
      equation := fun g d D hg hD hd hδ ↦
        (expansion_equation hS hm hc₀ hmc hF vf vr vc vs h hα hδK hb hg hδ hd hD).trans
          (mul_le_mul_of_nonneg_right c14 (by positivity))
      average := fun w W hw hW ↦
        expansion_average hS hm hc₀ hmc hF vf vr vc vs h hα hδK hb hw hW c15 c16 }

/-- **The cubic equation at a solution with small imaginary part.** -/
@[blueprint "thm:qve-cubic-expansion"
  (title := /-- The cubic equation at a solution with small imaginary part -/)
  (statement := /-- For all $M,\Phi,C_1$ and $c_0>0$ there are $\varepsilon>0$ and $C\ge1$ with the following property. Let $S$ be a profile with bound $M$, \cref{def:qve-profile}, on a probability space and $m$ a bounded solution at $z$ with bound $\Phi$, \cref{def:qve-bounded-solution}, with $|m|\ge c_0$. Let the scaled kernel $S^{(|m|)}$, \cref{def:scaled-kernel}, have norm at most $1$ and Perron function $f$ with constant $C_1$, \cref{def:perron-function}. If $\alpha\le\varepsilon$, \cref{def:qve-cubic-alpha}, there is a cubic expansion at $m$ with constant $C$, \cref{def:qve-cubic-expansion}. -/)
  (proof := /-- Let $K$ be the constant of the cubic data of \cref{thm:cubic-data-exists}, and take a bad direction, \cref{prop:cubic-bad-direction-exists,prop:cubic-bad-direction-bounds}. The expansions of the coefficients are \cref{prop:cubic-linear-coefficient,prop:cubic-quadratic-coefficient,prop:cubic-cubic-coefficient}. The scaled difference satisfies the hypotheses of \cref{prop:cubic-decomposition,thm:cubic-equation,prop:cubic-average} by \cref{lem:qve-scaled-difference-algebra}. The parts are put together in \cref{prop:qve-cubic-expansion-assembly}. For the lower bound of $\psi+\sigma^2$ note that $\int(\operatorname{Re}m/|m|)^2\ge\frac12$ by \cref{lem:cubic-im}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_isCubicExpansion (M : ℝ≥0) (Φ C₁ : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ} {f : X → ℝ},
      IsProfile π S M → IsBoundedSolution (profileKernel π S) a Φ z m → (∀ x, c₀ ≤ ‖m x‖) →
      IsPerronFunction π (scaledKernel S fun x ↦ ‖m x‖) f C₁ →
      ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖m x‖)‖ ≤ 1 →
      cubicAlpha π m f ≤ ε →
      ∃ (b t : X → ℂ) (μ₁ μ₂ μ₃ : ℂ), IsCubicExpansion π S a z m f b t μ₁ μ₂ μ₃ C := by
  obtain ⟨K, hK, hdata⟩ := exists_forall_cubicData.{u} M Φ C₁ hc₀
  obtain ⟨L₁, hL₁, h₁⟩ := exists_forall_norm_linear_coeff_sub_le.{u} K
  obtain ⟨L₂, hL₂, h₂⟩ := exists_forall_norm_quadratic_coeff_sub_le.{u} K
  obtain ⟨L₃, hL₃, h₃⟩ := exists_forall_norm_cubic_coeff_sub_le.{u} K
  have hK0 : 0 ≤ K := by linarith
  set c := [ |C₁|, 2 * K, K, K ^ 3, L₁, L₂, L₃, |C₁| * |Φ|, 16 * K ^ 5, 2 * (8 * K ^ 3 * |Φ|),
    32 * K ^ 3 / c₀, |Φ| * (2 * (8 * K ^ 3) ^ 2), |Φ| * (17 * (8 * K ^ 3) ^ 5),
    4300 * (8 * K ^ 3) ^ 13, |Φ| * (8 * K ^ 3) ^ 2, |Φ| * (16 * (8 * K ^ 3) ^ 5)] with hc
  have hc0 : ∀ y ∈ c, 0 ≤ y := by
    simp only [hc, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> positivity
  have hle : ∀ y ∈ c, y ≤ 1 + c.sum := fun y hy ↦ by linarith [List.single_le_sum hc0 y hy]
  refine ⟨(16 * K ^ 6)⁻¹, 1 + c.sum, by positivity, by linarith [List.sum_nonneg hc0], ?_⟩
  intro X _ π _ S a z m f hS hm hmc hf hle1 hε
  have hF : HasL2Rows π (scaledKernel S fun x ↦ ‖m x‖) (Φ.toNNReal ^ 2 * M) :=
    (hS.scaledKernel hm.measurable.norm (fun x ↦ norm_nonneg _) fun x ↦
      (hm.norm_le x).trans (Real.le_coe_toNNReal Φ)).toHasL2Rows
  obtain ⟨hψ0, hψK, hψ, k, hcd⟩ := hdata hS hm hmc hf hle1 hF
  rw [← (im_badComponent_self hS hm hf hc₀ hmc).1] at hcd
  have hα : 16 * K ^ 6 * cubicAlpha π m f ≤ 1 := by
    rwa [← le_inv_mul_iff₀ (by positivity), mul_one]
  obtain ⟨b, t, μ, a', hb⟩ := hcd.exists_isBadDirection hα
  obtain ⟨hbK, hbf, hbk, htK⟩ := hb.bounds hcd hα
  obtain ⟨vf, vr, vc, vs⟩ := toBounded_values hm hf
  have hl := h₁ hcd hα hb.map_mul_b hb.b_eq hbK hbf hbk
  rw [← ofReal_one, ← ofReal_sub, ← cubicBeta] at hl
  exact ⟨b, _, μ, _, _, isCubicExpansion_of_cubicData hS hm hc₀ hmc hf hle1 hF vf vr vc vs hcd
    hψ0 hψK hψ hα hb hl (h₂ hcd hα hbK hbf hbk) (h₃ hcd hα hbK hbf hb.map_mul_t hb.t_eq) hle⟩

/-- **The cubic equation near points of small density.** This is the uniform version of
`QVE.exists_forall_isCubicExpansion`, in which the Perron function and the lower bound of the solution
come from the primitivity of the profile. It needs `Im m ≠ 0`, because the bound `‖F‖ ≤ 1` comes from the
equation for `Im m`. -/
@[blueprint "thm:qve-cubic-expansion-uniform"
  (title := /-- The cubic equation near points of small density -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there are $\varepsilon>0$ and $C,C'\ge1$ with the following property. Let $S$ be a profile with bound $M$, \cref{def:qve-profile}, on a probability space $(X,\pi)$ whose kernel is uniformly primitive with parameters $\rho,L$, \cref{def:kernel-uniformly-primitive}, let $|a|\le A$, $|z|\le R$, and let $m$ be a bounded solution at $z$ with bound $\Phi$, \cref{def:qve-bounded-solution}, such that $v=\int\operatorname{Im}m\,d\pi$ satisfies $0<v\le\varepsilon$. There is a cubic expansion at $m$ with constant $C$, \cref{def:qve-cubic-expansion}, and the number $\alpha$ of \cref{def:qve-cubic-alpha} satisfies $v\le C'\alpha\le C'^2v$. -/)
  (proof := /-- By \cref{prop:qve-bounds} there is $c_0$ with $|m|\ge c_0$. Hence $S^{(|m|)}$ is uniformly primitive, \cref{lem:scaled-kernel-primitive}, and has a Perron function, \cref{prop:perron-function-exists}. The norm of its operator is at most $1$ by \cref{prop:qve-saturated-spectrum}. The comparison of $\alpha$ and $v$ follows from \cref{lem:qve-expansion-size} and the bounds of $f$ and $|m|$. Apply \cref{thm:qve-cubic-expansion}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_exists_isCubicExpansion (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ ε C C' : ℝ, 0 < ε ∧ 1 ≤ C ∧ 1 ≤ C' ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ},
      IsProfile π S M → (profileKernel π S).IsUniformlyPrimitive π ρ L → (∀ x, |a x| ≤ A) →
      ‖z‖ ≤ R → IsBoundedSolution (profileKernel π S) a Φ z m → 0 < ∫ x, (m x).im ∂π →
      ∫ x, (m x).im ∂π ≤ ε →
      ∃ (f : X → ℝ) (b t : X → ℂ) (μ₁ μ₂ μ₃ : ℂ),
        IsCubicExpansion π S a z m f b t μ₁ μ₂ μ₃ C ∧
        ∫ x, (m x).im ∂π ≤ C' * cubicAlpha π m f ∧
        cubicAlpha π m f ≤ C' * ∫ x, (m x).im ∂π := by
  obtain ⟨C₂, hC₂, hbd⟩ := exists_forall_isBoundedSolution_bounds.{u} M A Φ ρ L
  obtain ⟨C₃, -, hsp⟩ := exists_forall_saturated_spectrum.{u} M A Φ ρ L
  set c₀ := (C₂ * (1 + |R|))⁻¹
  have hc₀ : 0 < c₀ := by positivity
  obtain ⟨C₁, hC₁, hpf⟩ := exists_forall_isPerronFunction.{u} (Φ.toNNReal ^ 2 * M)
    ((c₀ ^ 2) ^ L * ρ.toReal) L
  obtain ⟨ε, C, hε, hC, hex⟩ := exists_forall_isCubicExpansion.{u} M Φ C₁ hc₀
  have hq : 0 < C₁ / c₀ := by positivity
  refine ⟨ε / (C₁ / c₀), C, 1 + C₁ / c₀ + C₁ * |Φ|, by positivity, hC,
    by linarith [mul_nonneg (zero_le_one.trans hC₁) (abs_nonneg Φ)], ?_⟩
  intro X _ π _ S a z m hS hp ha hz hm hv hvε
  have hmc (x) : c₀ ≤ ‖m x‖ := by
    rw [inv_le_iff_one_le_mul₀' (by positivity), mul_assoc]
    refine (hbd hS hp ha hm x).1.trans ?_
    gcongr
    exact hz.trans (le_abs_self R)
  have hmP (x) : ‖m x‖ ≤ Φ.toNNReal := (hm.norm_le x).trans (Real.le_coe_toNNReal Φ)
  obtain ⟨f, hf⟩ := hpf (hS.scaledKernel hm.measurable.norm (fun x ↦ norm_nonneg _) hmP)
    (hS.isUniformlyPrimitive_scaledKernel hp hm.measurable.norm hc₀ hmc hmP)
  have hf0 (x) := (hf.pos_and_norm_le x).1
  have hα := (im_badComponent_self hS hm hf hc₀ hmc).1
  have him (x) := hm.im_nonneg x
  have i1 : Integrable (fun x ↦ (m x).im) π := (hm.toIsPerturbedSolution.integrable π).im
  have hq1 (x) : f x * ((m x).im / ‖m x‖) ≤ C₁ / c₀ * (m x).im := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul (hf.le x) (div_le_div_of_nonneg_left (him x) hc₀ (hmc x))
      (div_nonneg (him x) (norm_nonneg _)) (by linarith)
  have i2 : Integrable (fun x ↦ f x * ((m x).im / ‖m x‖)) π :=
    (i1.const_mul (C₁ / c₀)).mono' (hf.measurable.mul ((measurable_im.comp hm.measurable).div
      hm.measurable.norm)).aestronglyMeasurable (.of_forall fun x ↦ (Real.norm_of_nonneg
        (mul_nonneg (hf0 x).le (div_nonneg (him x) (norm_nonneg _)))).trans_le (hq1 x))
  have h1 : cubicAlpha π m f ≤ C₁ / c₀ * ∫ x, (m x).im ∂π := by
    rw [hα, ← integral_const_mul]
    exact integral_mono i2 (i1.const_mul _) hq1
  have h2 : ∫ x, (m x).im ∂π ≤ C₁ * |Φ| * cubicAlpha π m f := by
    rw [hα, ← integral_const_mul]
    refine integral_mono i1 (i2.const_mul _) fun x ↦ ?_
    have h3 : 1 ≤ C₁ * f x := (inv_le_iff_one_le_mul₀' (by linarith)).1 (hf.inv_le x)
    have h4 : (m x).im ≤ |Φ| * ((m x).im / ‖m x‖) := by
      rw [← mul_div_assoc, le_div_iff₀ (hc₀.trans_le (hmc x)), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hm.norm_le x).trans (le_abs_self Φ)) (him x)
    calc (m x).im ≤ (C₁ * f x) * (m x).im := le_mul_of_one_le_left (him x) h3
      _ ≤ (C₁ * f x) * (|Φ| * ((m x).im / ‖m x‖)) :=
        mul_le_mul_of_nonneg_left h4 (zero_le_one.trans h3)
      _ = _ := by ring
  have hα0 : 0 ≤ cubicAlpha π m f := hα ▸ integral_nonneg fun x ↦
    mul_nonneg (hf0 x).le (div_nonneg (him x) (norm_nonneg _))
  have h5 : 0 ≤ C₁ * |Φ| := by positivity
  obtain ⟨b, t, μ₁, μ₂, μ₃, h⟩ := hex hS hm hmc hf (hsp hS hp ha hm hv).1
    (h1.trans ((mul_le_mul_of_nonneg_left hvε hq.le).trans_eq (mul_div_cancel₀ _ hq.ne')))
  refine ⟨f, b, t, μ₁, μ₂, μ₃, h, h2.trans (mul_le_mul_of_nonneg_right (by linarith) hα0),
    h1.trans (mul_le_mul_of_nonneg_right (by linarith) hv.le)⟩

end QVE

end

end

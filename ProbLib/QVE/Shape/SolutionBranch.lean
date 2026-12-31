/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.Branch
public import ProbLib.QVE.Cubic.Regularity

import Architect
import ProbLib.Analysis.Cubic.CubeRoot
import ProbLib.QVE.Cubic.Stability

/-!
# The cubic branch of the solution at a point of small density

Let `τ₀` be a point of the support of the density of states at which the density is small. The
component of `m(τ₀ + w) - m(τ₀)` in the bad direction is a cubic branch in the sense of
`CubicEquation.IsBranch`. All constants depend only on the parameters of the equation. The imaginary
part of the solution at `τ₀ + w` is comparable to `α + Im Θ(w)`.

## Main definitions

* `QVE.shapeComponent`: the component `Θ(w)` of `m(τ₀ + w) - m(τ₀)`.

## Main statements

* `QVE.exists_forall_isBranch_shapeComponent`
* `QVE.exists_forall_abs_integral_im_sub_le`: the increment of the average of the imaginary part.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Lemma 9.1.
-/

@[expose] public section

noncomputable section

open CubicEquation MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal

namespace QVE

universe u

/-- The component `Θ(w)` in the bad direction of the difference of the extended solutions at `τ₀ + w` and
at `τ₀`. The weight is `f / ‖m‖` with the Perron function `f` of the saturated operator at `τ₀`. -/
@[blueprint "def:shape-component"
  (title := /-- The component of the solution near a base point -/)
  (statement := /-- For $\tau_0\in\mathbb R$ and $w\in\mathbb C$ let $\Theta(w)=\int\frac{f}{|\hat m(\tau_0)|}(\hat m(\tau_0+w)-\hat m(\tau_0))\,d\pi$, where $\hat m$ is the extended solution, \cref{def:qve-extended-solution}, and $f$ is the function of \cref{def:saturated-perron} at $\tau_0$, \cref{def:qve-bad-component}. -/)]
def shapeComponent {X : Type*} [MeasurableSpace X] (π : Measure X) [SFinite π] (S : X → X → ℝ)
    (a : X → ℝ) (τ₀ : ℝ) (w : ℂ) : ℂ :=
  badComponent π (extendedSolution (profileKernel π S) a τ₀) (saturatedPerron π S a τ₀)
    (extendedSolution (profileKernel π S) a (τ₀ + w) - extendedSolution (profileKernel π S) a τ₀)

/-- The cubic equation in the variable `Θ + iα`. -/
@[blueprint "lem:cubic-equation-shifted"
  (title := /-- The cubic equation in the shifted variable -/)
  (statement := /-- Let $\alpha\ge0$, $\sigma,\tau,c\in\mathbb R$, $B\ge1$, $\theta,w,q,r\in\mathbb C$ and $|\mu_1+2i\alpha\sigma-2\alpha^2\tau|\le B\alpha^3$, $|\mu_2-\sigma-3i\alpha\tau|\le B\alpha^2$, $|\mu_3-\tau|\le B\alpha$, $|q-cw|\le B\alpha|w|$, $|r|\le B|w|$. If $|\mu_1\theta-\mu_2\theta^2-\mu_3\theta^3-q-\theta r|\le B(|\theta|^4+|w|^2)$, then \[\bigl|\bigl((\theta+i\alpha)^2+\alpha^2\bigr)\bigl(\sigma+\tau(\theta+i\alpha)\bigr)+cw\bigr|\le B\bigl(|\theta|(|\theta|+\alpha)^3+(\alpha+|\theta|+|w|)|w|\bigr).\] -/)
  (proof := /-- The product is $\tau\theta^3+(\sigma+3i\alpha\tau)\theta^2+(2i\alpha\sigma-2\alpha^2\tau)\theta$. Moreover $|\theta|^4+\alpha^3|\theta|+\alpha^2|\theta|^2+\alpha|\theta|^3\le|\theta|(|\theta|+\alpha)^3$. -/)
  (latexEnv := "lemma")]
private theorem norm_shifted_le {α σ τ c B : ℝ} {θ w q r μ₁ μ₂ μ₃ : ℂ} (hα : 0 ≤ α) (hB : 0 ≤ B)
    (h₁ : ‖μ₁ - (-(2 * I * α * σ) + 2 * α ^ 2 * τ)‖ ≤ B * α ^ 3)
    (h₂ : ‖μ₂ - (σ + 3 * I * α * τ)‖ ≤ B * α ^ 2) (h₃ : ‖μ₃ - τ‖ ≤ B * α)
    (hq : ‖q - c * w‖ ≤ B * α * ‖w‖) (hr : ‖r‖ ≤ B * ‖w‖)
    (h : ‖μ₁ * θ - μ₂ * θ ^ 2 - μ₃ * θ ^ 3 - q - θ * r‖ ≤ B * (‖θ‖ ^ 4 + ‖w‖ ^ 2)) :
    ‖((θ + I * α) ^ 2 + α ^ 2) * (σ + τ * (θ + I * α)) + c * w‖ ≤
      B * (‖θ‖ * (‖θ‖ + α) ^ 3 + (α + ‖θ‖ + ‖w‖) * ‖w‖) := by
  have e : ((θ + I * α) ^ 2 + α ^ 2) * (σ + τ * (θ + I * α)) + c * w =
      -(μ₁ * θ - μ₂ * θ ^ 2 - μ₃ * θ ^ 3 - q - θ * r) +
        (μ₁ - (-(2 * I * α * σ) + 2 * α ^ 2 * τ)) * θ - (μ₂ - (σ + 3 * I * α * τ)) * θ ^ 2 -
          (μ₃ - τ) * θ ^ 3 - (q - c * w) - θ * r := by
    linear_combination (α ^ 2 * σ + 3 * α ^ 2 * τ * θ + I * α ^ 3 * τ : ℂ) * I_sq
  rw [e]
  have hp (n : ℕ) : ‖θ ^ n‖ ≤ ‖θ‖ ^ n := (norm_pow _ _).le
  refine (norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le
    (norm_add_le_of_le ((norm_neg _).trans_le h) (norm_mul_le_of_le h₁ le_rfl))
    (norm_mul_le_of_le h₂ (hp 2))) (norm_mul_le_of_le h₃ (hp 3))) hq)
    (norm_mul_le_of_le le_rfl hr)).trans ?_
  have hn := norm_nonneg θ
  have h4 : 0 ≤ B * (2 * α * ‖θ‖ ^ 3 + 2 * α ^ 2 * ‖θ‖ ^ 2) := by positivity
  linear_combination h4

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
  {S : X → X → ℝ} {a : X → ℝ} {m : X → ℂ} {f : X → ℝ}

/-- The component in the bad direction is additive. -/
-- leanbrowse: supporting = the component in the bad direction
@[blueprint "lem:bad-component-sub"
  (title := /-- The bad component of a difference -/)
  (statement := /-- Let $f$ be a Perron function with constant $C$, \cref{def:perron-function}, $m$ measurable and $|m|\ge C^{-1}$. For bounded measurable $g,h$, \cref{def:qve-bad-component}, $\Theta(g-h)=\Theta(g)-\Theta(h)$. -/)
  (proof := /-- The weight $f/|m|$ is measurable and bounded by $C^2$, \cref{lem:bad-component-weight}. -/)
  (latexEnv := "lemma")]
theorem badComponent_sub {k : X → X → ℝ} {C : ℝ} {g h : X → ℂ} (hf : IsPerronFunction π k f C)
    (hm : Measurable m) (hmc : ∀ x, C⁻¹ ≤ ‖m x‖) (hg : Measurable g) (hh : Measurable h)
    (hgb : ∃ B, ∀ x, ‖g x‖ ≤ B) (hhb : ∃ B, ∀ x, ‖h x‖ ≤ B) :
    badComponent π m f (g - h) = badComponent π m f g - badComponent π m f h := by
  have hi (g : X → ℂ) (hg : Measurable g) (hb : ∃ B, ∀ x, ‖g x‖ ≤ B) :
      Integrable (fun x ↦ ((f x / ‖m x‖ : ℝ) : ℂ) * g x) π := by
    obtain ⟨B, hB⟩ := hb
    exact .of_bound ((measurable_ofReal.comp (hf.measurable.div hm.norm)).mul
      hg).aestronglyMeasurable (C ^ 2 * B) (.of_forall fun x ↦
        norm_mul_le_of_le (hf.norm_div_norm_le (hmc x)) (hB x))
  rw [badComponent, badComponent, badComponent, ← integral_sub (hi g hg hgb) (hi h hh hhb)]
  simp only [Pi.sub_apply, mul_sub]

/-- The equation of a cubic branch from a cubic expansion at a point where `‖F‖ = 1`. -/
@[blueprint "lem:cubic-branch-equation"
  (title := /-- The equation of the branch -/)
  (statement := /-- Let a cubic expansion at a real point $\tau_0$ with constant $C$, \cref{def:qve-cubic-expansion}, satisfy $\beta=0$, $\alpha\ge0$ and $|m|\le\Phi$ with $m$ measurable. Let $g$ solve the equation at $\tau_0+w$, $|w|\le1$, with $|g-m|\le C^{-1}$. Then $\theta=\Theta(g-m)$ satisfies the inequality of \cref{lem:cubic-equation-shifted} with $\tau=\psi-\sigma^2$, $c=\int|m|f\,d\pi$ and $B=C(1+\Phi)$. -/)
  (proof := /-- By \cref{lem:qve-shifted-parameter}, $g$ is a solution at $\tau_0$ with error $w$. The hypotheses of \cref{lem:cubic-equation-shifted} are fields of the expansion with $\eta=0$ and $\beta=0$, and $|\int|m|(b-f)|\le\Phi C\alpha$. The Perron function is positive, \cref{lem:perron-norm-le}. -/)
  (latexEnv := "lemma")]
private theorem IsCubicExpansion.norm_branch_le {τ₀ C Φ : ℝ} {b t : X → ℂ} {μ₁ μ₂ μ₃ : ℂ}
    (h : IsCubicExpansion π S a τ₀ m f b t μ₁ μ₂ μ₃ C) (hβ : cubicBeta π S m = 0)
    (hm : Measurable m) (hΦ : ∀ x, ‖m x‖ ≤ Φ) (hα : 0 ≤ cubicAlpha π m f) {w : ℂ} {g : X → ℂ}
    (hg : IsPerturbedSolution (profileKernel π S) a (τ₀ + w) 0 g) (hw : ‖w‖ ≤ 1)
    (hgm : ∀ x, ‖g x - m x‖ ≤ C⁻¹) :
    ‖((badComponent π m f (g - m) + I * cubicAlpha π m f) ^ 2 + cubicAlpha π m f ^ 2) *
        (cubicSigma π m f + (cubicPsi π S m f - cubicSigma π m f ^ 2 : ℝ) *
          (badComponent π m f (g - m) + I * cubicAlpha π m f)) + (∫ x, ‖m x‖ * f x ∂π : ℝ) * w‖ ≤
      C * (1 + Φ) * (‖badComponent π m f (g - m)‖ *
        (‖badComponent π m f (g - m)‖ + cubicAlpha π m f) ^ 3 +
          (cubicAlpha π m f + ‖badComponent π m f (g - m)‖ + ‖w‖) * ‖w‖) := by
  obtain ⟨x₀⟩ : Nonempty X := π.nonempty_of_neZero
  have hΦ0 : 0 ≤ Φ := (norm_nonneg _).trans (hΦ x₀)
  have hC : 0 ≤ C := by linarith [h.perron.one_le]
  have hCB : C ≤ C * (1 + Φ) := le_mul_of_one_le_right hC (by linarith)
  have hCΦ : C * Φ ≤ C * (1 + Φ) := by gcongr; linarith
  have h1 := h.linear
  have h2 := h.quadratic
  rw [ofReal_im, add_zero, hβ, ofReal_zero, zero_sub] at h1
  rw [ofReal_im, add_zero] at h2
  have hmf (x) : ‖(‖m x‖ : ℂ)‖ ≤ Φ := by rw [norm_real, norm_norm]; exact hΦ x
  have hmM : Measurable fun x ↦ (‖m x‖ : ℂ) := measurable_ofReal.comp hm.norm
  have hfM : Measurable fun x ↦ (f x : ℂ) := measurable_ofReal.comp h.perron.measurable
  have i1 : Integrable (fun x ↦ (‖m x‖ : ℂ) * b x) π :=
    .of_bound (hmM.mul h.measurable_b).aestronglyMeasurable (Φ * C)
      (.of_forall fun x ↦ norm_mul_le_of_le (hmf x) (h.norm_b_le x))
  have i2 : Integrable (fun x ↦ (‖m x‖ : ℂ) * f x) π :=
    .of_bound (hmM.mul hfM).aestronglyMeasurable (Φ * C) (.of_forall fun x ↦
      norm_mul_le_of_le (hmf x) (by
        rw [norm_real, Real.norm_of_nonneg (h.perron.pos_and_norm_le x).1.le]
        exact h.perron.le x))
  refine norm_shifted_le hα (by positivity)
    (le_trans (by push_cast; exact h1) (by gcongr : C * _ ≤ _))
    (le_trans (by push_cast; exact h2) (by gcongr : C * _ ≤ _))
    (le_trans (by push_cast; exact h.cubic) (by gcongr : C * _ ≤ _)) ?_ ?_
    ((h.equation g (fun _ ↦ w) ‖w‖ hg.of_add hw (fun _ ↦ le_rfl) hgm).trans (by gcongr))
  · have e : ∫ x, ‖m x‖ * b x * w ∂π - (∫ x, ‖m x‖ * f x ∂π : ℝ) * w =
        (∫ x, (‖m x‖ : ℂ) * (b x - f x) ∂π) * w := by
      simp only [mul_sub]
      rw [integral_mul_const, integral_sub i1 i2, ← integral_complex_ofReal, sub_mul]
      simp only [ofReal_mul]
    rw [e]
    have h3 := norm_integral_le_of_norm_le_const (μ := π)
      (.of_forall fun x ↦ norm_mul_le_of_le (hmf x) (h.norm_b_sub_le x))
    rw [probReal_univ, mul_one] at h3
    refine norm_mul_le_of_le (h3.trans ?_) le_rfl
    calc _ = C * Φ * cubicAlpha π m f := by ring
      _ ≤ _ := by gcongr
  · rw [integral_mul_const]
    have h3 := norm_integral_le_of_norm_le_const (μ := π) (.of_forall h.norm_t_le)
    rw [probReal_univ, mul_one] at h3
    exact norm_mul_le_of_le (h3.trans hCB) le_rfl

/-- The function `s ↦ H s ^ (1 / 3)` is small near `0`. -/
@[blueprint "lem:cube-root-small"
  (title := /-- The cube root is small near zero -/)
  (statement := /-- For $H\in\mathbb R$ and $\varepsilon>0$ there is $\delta\in(0,1]$ with $Hs^{1/3}\le\varepsilon$ for $0\le s\le\delta$. -/)
  (proof := /-- Take $\delta=\min\{1,(\varepsilon/(|H|+1))^3\}$ and use \cref{lem:cube-root-le}. -/)
  (latexEnv := "lemma")]
theorem exists_forall_mul_rpow_le (H : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ s : ℝ, 0 ≤ s → s ≤ δ → H * s ^ (3⁻¹ : ℝ) ≤ ε := by
  have hH := abs_nonneg H
  refine ⟨min 1 ((ε / (|H| + 1)) ^ 3), by positivity, min_le_left _ _, fun s hs hsd ↦ ?_⟩
  refine le_trans ?_ (mul_rpow_le_of_le_pow (by linarith : 0 < |H| + 1) hε.le hs
    (hsd.trans (min_le_right _ _)))
  gcongr
  linarith [le_abs_self H]

/-- Bounds for the coefficient of the linear term. -/
@[blueprint "lem:branch-linear-coefficient"
  (title := /-- The coefficient of the linear term -/)
  (statement := /-- Let $f$ be a Perron function with constant $C$, \cref{def:perron-function}, $m$ measurable and $C^{-1}\le|m|\le\Phi$. Then $C^{-2}\le\int|m|f\,d\pi\le C\Phi$. -/)
  (proof := /-- Use $C^{-1}\le f\le C$. The Perron function is positive, \cref{lem:perron-norm-le}. -/)
  (latexEnv := "lemma")]
private theorem integral_norm_mul_bounds {k : X → X → ℝ} {C Φ : ℝ} (hf : IsPerronFunction π k f C)
    (hm : Measurable m) (hmc : ∀ x, C⁻¹ ≤ ‖m x‖) (hΦ : ∀ x, ‖m x‖ ≤ Φ) :
    (C ^ 2)⁻¹ ≤ ∫ x, ‖m x‖ * f x ∂π ∧ ∫ x, ‖m x‖ * f x ∂π ≤ C * Φ := by
  have hC : 0 < C := by linarith [hf.one_le]
  have hf0 (x) := (hf.pos_and_norm_le x).1.le
  have h1 (x) : ‖m x‖ * f x ≤ C * Φ := by
    rw [mul_comm]; exact mul_le_mul (hf.le x) (hΦ x) (norm_nonneg _) hC.le
  have hi : Integrable (fun x ↦ ‖m x‖ * f x) π :=
    .of_bound (hm.norm.mul hf.measurable).aestronglyMeasurable (C * Φ) (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hf0 x))]; exact h1 x)
  constructor
  · calc (C ^ 2)⁻¹ = ∫ _, C⁻¹ * C⁻¹ ∂π := by simp [sq]
      _ ≤ _ := integral_mono (integrable_const _) hi fun x ↦
        mul_le_mul (hmc x) (hf.inv_le x) (inv_nonneg.2 hC.le) (norm_nonneg _)
  · calc _ ≤ ∫ _, C * Φ ∂π := integral_mono hi (integrable_const _) h1
      _ = _ := by simp

/-- The bad component of a Hölder continuous family is Hölder continuous. -/
@[blueprint "lem:bad-component-holder"
  (title := /-- Hölder continuity of the bad component -/)
  (statement := /-- For $\operatorname{Im}w\ge0$ let $g_w$ be a bounded solution at $\tau_0+w$ with bound $\Phi$, \cref{def:qve-bounded-solution}, with $|g_w-g_v|\le H|w-v|^{1/3}$. Let $m$ be a bounded solution with $|m|\ge C_1^{-1}$, $f$ a Perron function with constant $C_1$, \cref{def:perron-function}, and $C_1^2H\le C$. Then $|\Theta(g_w-m)-\Theta(g_v-m)|\le C|w-v|^{1/3}$, \cref{def:qve-bad-component}. -/)
  (proof := /-- Use \cref{lem:bad-component-sub,lem:qve-bad-component-bound}. The Perron function is positive, \cref{lem:perron-norm-le}. -/)
  (latexEnv := "lemma")]
private theorem norm_badComponent_sub_sub_le {k : X → X → ℝ} {Φ C₁ H C τ₀ : ℝ} {z : ℂ}
    {G : ℂ → X → ℂ} (hf : IsPerronFunction π k f C₁)
    (hm₀ : IsBoundedSolution (profileKernel π S) a Φ z m) (hc : ∀ x, C₁⁻¹ ≤ ‖m x‖)
    (hm : ∀ w : ℂ, 0 ≤ w.im → IsBoundedSolution (profileKernel π S) a Φ (τ₀ + w) (G w))
    (hH : ∀ w v : ℂ, 0 ≤ w.im → 0 ≤ v.im → ∀ x, ‖G w x - G v x‖ ≤ H * ‖w - v‖ ^ (3⁻¹ : ℝ))
    (hC : C₁ ^ 2 * H ≤ C) (w v : ℂ) (hw : 0 ≤ w.im) (hv : 0 ≤ v.im) :
    ‖badComponent π m f (G w - m) - badComponent π m f (G v - m)‖ ≤
      C * ‖w - v‖ ^ (3⁻¹ : ℝ) := by
  have hC₁ : 0 < C₁ := by linarith [hf.one_le]
  have h1 (u : ℂ) (hu : 0 ≤ u.im) := badComponent_sub hf hm₀.measurable hc (hm u hu).measurable
    hm₀.measurable ⟨Φ, (hm u hu).norm_le⟩ ⟨Φ, hm₀.norm_le⟩
  rw [h1 w hw, h1 v hv, sub_sub_sub_cancel_right, ← badComponent_sub hf hm₀.measurable hc
    (hm w hw).measurable (hm v hv).measurable ⟨Φ, (hm w hw).norm_le⟩ ⟨Φ, (hm v hv).norm_le⟩]
  refine (norm_badComponent_le (inv_pos.2 hC₁)
    (fun x ↦ (abs_of_pos (hf.pos_and_norm_le x).1).trans_le (hf.le x)) hc
    (hH w v hw hv)).trans ?_
  rw [div_inv_eq_mul, ← sq, ← mul_assoc]
  gcongr

/-- The average of the imaginary part in terms of the bad component of the difference. -/
@[blueprint "lem:im-bad-component-sub"
  (title := /-- The imaginary part of the bad component -/)
  (statement := /-- Let $m$ and $g$ be bounded solutions with bound $\Phi$, \cref{def:qve-bounded-solution}, $|m|\ge C_1^{-1}$, $f$ a Perron function with constant $C_1$, \cref{def:perron-function}, $\alpha$ as in \cref{def:qve-cubic-alpha} and $u=\alpha+\operatorname{Im}\Theta(g-m)$, \cref{def:qve-bad-component}. Then $u\ge0$, $\int\operatorname{Im}g\,d\pi\le C_1\Phi u$ and $u\le C_1^2\int\operatorname{Im}g\,d\pi$. -/)
  (proof := /-- By \cref{lem:bad-component-sub}, $u=\operatorname{Im}\Theta(g)$. Use \cref{lem:bad-component-comparable}. -/)
  (latexEnv := "lemma")]
private theorem alpha_add_im_bounds {k : X → X → ℝ} {Φ C₁ : ℝ} {z z' : ℂ} {g : X → ℂ}
    (hf : IsPerronFunction π k f C₁) (hm₀ : IsBoundedSolution (profileKernel π S) a Φ z m)
    (hc : ∀ x, C₁⁻¹ ≤ ‖m x‖) (hg : IsBoundedSolution (profileKernel π S) a Φ z' g) :
    0 ≤ cubicAlpha π m f + (badComponent π m f (g - m)).im ∧
      ∫ x, (g x).im ∂π ≤ C₁ * Φ * (cubicAlpha π m f + (badComponent π m f (g - m)).im) ∧
      cubicAlpha π m f + (badComponent π m f (g - m)).im ≤ C₁ ^ 2 * ∫ x, (g x).im ∂π := by
  have hadd : cubicAlpha π m f + (badComponent π m f (g - m)).im =
      (badComponent π m f g).im := by
    rw [badComponent_sub hf hm₀.measurable hc hg.measurable hm₀.measurable ⟨Φ, hg.norm_le⟩
      ⟨Φ, hm₀.norm_le⟩, sub_im, cubicAlpha]
    ring
  have hcmp := hf.im_badComponent_comparable hm₀.measurable hc hm₀.norm_le hg.measurable
    hg.norm_le hg.im_nonneg
  obtain ⟨x₀⟩ : Nonempty X := π.nonempty_of_neZero
  have hC₁ := hf.one_le
  have hΦ : 0 < C₁ * Φ := mul_pos (by linarith)
    ((inv_pos.2 (by linarith)).trans_le ((hc x₀).trans (hm₀.norm_le x₀)))
  rw [hadd]
  exact ⟨(mul_nonneg_iff_of_pos_left hΦ).1 ((integral_nonneg hg.im_nonneg).trans hcmp.1), hcmp⟩

/-- The increment of the average of the imaginary part from a cubic expansion. -/
@[blueprint "lem:branch-increment"
  (title := /-- The increment from a cubic expansion -/)
  (statement := /-- Let a cubic expansion at a real point $\tau_0$ with constant $C$, \cref{def:qve-cubic-expansion}, satisfy $|m|\le\Phi$ and $\alpha\ge0$. Let $g$ be a bounded solution at $\tau_0+w$, \cref{def:qve-bounded-solution}, $|w|\le1$, with $|g-m|\le C^{-1}$, and $\theta=\Theta(g-m)$, \cref{def:qve-bad-component}. Then $|\int\operatorname{Im}g-\int\operatorname{Im}m-c\operatorname{Im}\theta|\le C(1+\Phi)(\alpha|\theta|+|\theta|^2+|w|)$ with $c=\int|m|f\,d\pi$. -/)
  (proof := /-- By \cref{lem:qve-shifted-parameter} and the expansion, $|g-m-\theta|m|b|\le C(|\theta|^2+|w|)$ and $|b-f|\le C\alpha$. So $|g-m-\theta|m|f|$ is at most the right side. Integrate the imaginary part. The Perron function is positive and bounded, \cref{lem:perron-norm-le}, and the solution is integrable by \cref{lem:qve-perturbed-integrable}. -/)
  (latexEnv := "lemma")]
private theorem IsCubicExpansion.abs_integral_im_sub_le {τ₀ C Φ : ℝ} {b t : X → ℂ} {μ₁ μ₂ μ₃ : ℂ}
    (h : IsCubicExpansion π S a τ₀ m f b t μ₁ μ₂ μ₃ C) (hα : 0 ≤ cubicAlpha π m f) {w z z' : ℂ}
    {g : X → ℂ} (hm : IsBoundedSolution (profileKernel π S) a Φ z m)
    (hg : IsBoundedSolution (profileKernel π S) a Φ z' g)
    (hgw : IsPerturbedSolution (profileKernel π S) a (τ₀ + w) 0 g) (hw : ‖w‖ ≤ 1)
    (hgm : ∀ x, ‖g x - m x‖ ≤ C⁻¹) :
    |∫ x, (g x).im ∂π - ∫ x, (m x).im ∂π -
        (∫ x, ‖m x‖ * f x ∂π) * (badComponent π m f (g - m)).im| ≤
      C * (1 + Φ) * (cubicAlpha π m f * ‖badComponent π m f (g - m)‖ +
        ‖badComponent π m f (g - m)‖ ^ 2 + ‖w‖) := by
  obtain ⟨x₀⟩ : Nonempty X := π.nonempty_of_neZero
  have hΦ0 : 0 ≤ Φ := (norm_nonneg _).trans (hm.norm_le x₀)
  have hC : 0 ≤ C := by linarith [h.perron.one_le]
  set θ := badComponent π m f (g - m)
  have hf0 (x) := (h.perron.pos_and_norm_le x).1.le
  have i3 : Integrable (fun x ↦ ‖m x‖ * f x) π :=
    .of_bound (hm.measurable.norm.mul h.perron.measurable).aestronglyMeasurable (Φ * C)
      (.of_forall fun x ↦ norm_mul_le_of_le (by rw [norm_norm]; exact hm.norm_le x)
        (by rw [Real.norm_of_nonneg (hf0 x)]; exact h.perron.le x))
  have i1 : Integrable (fun x ↦ (g x).im) π := (hg.integrable π).im
  have i2 : Integrable (fun x ↦ (m x).im) π := (hm.integrable π).im
  have e : ∫ x, (g x).im ∂π - ∫ x, (m x).im ∂π - (∫ x, ‖m x‖ * f x ∂π) * θ.im =
      ∫ x, (g x - m x - θ * (‖m x‖ * f x)).im ∂π := by
    have i4 : Integrable (fun x ↦ (g x).im - (m x).im) π := i1.sub i2
    rw [← integral_sub i1 i2, ← integral_mul_const, ← integral_sub i4 (i3.mul_const _)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [sub_im, mul_im, mul_re, ofReal_re, ofReal_im]
    ring
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (.of_forall fun x ↦ ?_)).trans_eq
    (by rw [probReal_univ, mul_one])
  refine (abs_im_le_norm _).trans ?_
  have h1 := ((h.norm_sub_le g (fun _ ↦ w) ‖w‖ hgw.of_add hw (fun _ ↦ le_rfl) hgm) x).2
  have h2 : ‖θ * (‖m x‖ * (b x - f x))‖ ≤ ‖θ‖ * (Φ * (C * cubicAlpha π m f)) :=
    norm_mul_le_of_le le_rfl (norm_mul_le_of_le (by
      rw [norm_real, norm_norm]; exact hm.norm_le x) (h.norm_b_sub_le x))
  rw [show g x - m x - θ * (‖m x‖ * f x) =
    (g x - m x - θ * (‖m x‖ * b x)) + θ * (‖m x‖ * (b x - f x)) by ring]
  refine (norm_add_le_of_le h1 h2).trans ?_
  have h3 : 0 ≤ C * (cubicAlpha π m f * ‖θ‖) := by positivity
  have h4 : 0 ≤ C * Φ * (‖θ‖ ^ 2 + ‖w‖) := by positivity
  linear_combination h3 + h4

/-- A Hölder continuous family of solutions gives a cubic branch. -/
@[blueprint "lem:family-cubic-branch"
  (title := /-- A cubic branch from a family of solutions -/)
  (statement := /-- For $\operatorname{Im}w\ge0$ let $g_w$ be a bounded solution at $\tau_0+w$ with bound $\Phi$, \cref{def:qve-bounded-solution}, with $|g_w-g_v|\le H|w-v|^{1/3}$. Let $m=g_0$ satisfy $|m|\ge C_1^{-1}$, $\beta=0$, and let $f$ be a Perron function with constant $C_1$ and a cubic expansion at $m$ with constant $C_0$, \cref{def:qve-cubic-expansion}. Let $H\delta^{1/3}\le C_0^{-1}$, $\delta\le1$. If $C$ is at least each of $C_0+C_0^2$, $C_1^2$, $C_1\Phi$, $C_1^2H$ and $C_0(1+\Phi)$, then $w\mapsto\Theta(g_w-m)$ is a cubic branch with constant $C$ on the half-disc of radius $\delta$, \cref{def:cubic-branch}, with the coefficients of \cref{lem:cubic-branch-equation}. -/)
  (proof := /-- The equation is \cref{lem:cubic-branch-equation}. The bound and the continuity follow from \cref{lem:bad-component-holder,lem:continuous-of-cube-root}, the bounds for $c$ are \cref{lem:branch-linear-coefficient}, and $\alpha+\operatorname{Im}\Theta(g_w-m)\ge0$ by \cref{lem:im-bad-component-sub}. -/)
  (latexEnv := "lemma")]
private theorem isBranch_of_family {Φ C₀ C₁ H δ C τ₀ : ℝ} {G : ℂ → X → ℂ}
    {b t : X → ℂ} {μ₁ μ₂ μ₃ : ℂ} (hG0 : G 0 = m)
    (hm : ∀ w : ℂ, 0 ≤ w.im → IsBoundedSolution (profileKernel π S) a Φ (τ₀ + w) (G w))
    (hH : ∀ w v : ℂ, 0 ≤ w.im → 0 ≤ v.im → ∀ x, ‖G w x - G v x‖ ≤ H * ‖w - v‖ ^ (3⁻¹ : ℝ))
    (h : IsCubicExpansion π S a τ₀ m f b t μ₁ μ₂ μ₃ C₀) (hβ : cubicBeta π S m = 0)
    (hc : ∀ x, C₁⁻¹ ≤ ‖m x‖) (hf : IsPerronFunction π (scaledKernel S fun x ↦ ‖m x‖) f C₁)
    (hδ1 : δ ≤ 1) (hδ : ∀ s : ℝ, 0 ≤ s → s ≤ δ → H * s ^ (3⁻¹ : ℝ) ≤ C₀⁻¹)
    (c2 : C₀ + C₀ ^ 2 ≤ C) (c3 : C₁ ^ 2 ≤ C) (c4 : C₁ * Φ ≤ C)
    (c5 : C₁ ^ 2 * H ≤ C) (c6 : C₀ * (1 + Φ) ≤ C) :
    IsBranch (fun w ↦ badComponent π m f (G w - m)) (cubicAlpha π m f) (cubicSigma π m f)
        (cubicPsi π S m f - cubicSigma π m f ^ 2) (∫ x, ‖m x‖ * f x ∂π) δ C ∧
      ∀ w : ℂ, 0 ≤ w.im →
        ∫ x, (G w x).im ∂π ≤ C * (cubicAlpha π m f + (badComponent π m f (G w - m)).im) ∧
        cubicAlpha π m f + (badComponent π m f (G w - m)).im ≤ C * ∫ x, (G w x).im ∂π := by
  have hm₀ : IsBoundedSolution (profileKernel π S) a Φ (τ₀ + 0) m := hG0 ▸ hm 0 le_rfl
  obtain ⟨x₀⟩ : Nonempty X := π.nonempty_of_neZero
  have hΦ0 : 0 ≤ Φ := (norm_nonneg _).trans (hm₀.norm_le x₀)
  have hC₀ := h.perron.one_le
  have hC₁ := hf.one_le
  have hC1 : 1 ≤ C := by linarith [sq_nonneg C₀]
  have hC₀C : C₀ ≤ C := by linarith [sq_nonneg C₀]
  have hcmp (w : ℂ) (hw : 0 ≤ w.im) := alpha_add_im_bounds hf hm₀ hc (hm w hw)
  have hHol := norm_badComponent_sub_sub_le hf hm₀ hc hm hH c5
  have h00 : badComponent π m f (G 0 - m) = 0 := by simp [hG0, badComponent]
  have hα0 : 0 ≤ cubicAlpha π m f := by simpa [h00] using (hcmp 0 le_rfl).1
  have hn (w : ℂ) (hw : 0 ≤ w.im) : ‖badComponent π m f (G w - m)‖ ≤ C * ‖w‖ ^ (3⁻¹ : ℝ) := by
    have := hHol w 0 hw le_rfl
    rwa [h00, sub_zero, sub_zero] at this
  obtain ⟨hc1, hc2⟩ := integral_norm_mul_bounds hf hm₀.measurable hc hm₀.norm_le
  refine ⟨?_, fun w hw ↦ ?_⟩
  · exact
      { one_le := hC1
        alpha_nonneg := hα0
        abs_sigma_le := h.abs_sigma_le.trans hC₀C
        abs_tau_le := by
          refine (abs_sub _ _).trans (le_trans ?_ c2)
          rw [abs_of_nonneg h.psi_nonneg, abs_of_nonneg (sq_nonneg _), ← sq_abs (cubicSigma π m f)]
          have := h.abs_sigma_le
          have := h.psi_le
          gcongr
        inv_le := (inv_anti₀ (by linarith) hC₀C).trans (h.inv_le.trans (by linarith))
        inv_le_c := (inv_anti₀ (by positivity) c3).trans hc1
        c_le := hc2.trans c4
        map_zero := h00
        continuousOn := fun w hw ↦ continuousWithinAt_of_norm_sub_le
          (eventually_mem_nhdsWithin.mono fun v hv ↦ hHol v w hv.1 hw.1)
        norm_le := fun w hw _ ↦ hn w hw
        im_nonneg := fun w hw _ ↦ (hcmp w hw).1
        equation := fun w hw hwδ ↦ by
          refine (h.norm_branch_le hβ hm₀.measurable hm₀.norm_le hα0
            (hm w hw).toIsPerturbedSolution (hwδ.trans hδ1) fun x ↦ ?_).trans (by gcongr)
          have := hH w 0 hw le_rfl x
          rw [hG0, sub_zero] at this
          exact this.trans (hδ _ (norm_nonneg w) hwδ) }
  · obtain ⟨h1, h2, h3⟩ := hcmp w hw
    exact ⟨h2.trans (by gcongr), h3.trans (mul_le_mul_of_nonneg_right c3
      (integral_nonneg (hm w hw).im_nonneg))⟩

/-- **The solution near a point of small density is a cubic branch.** The constants depend only on the
parameters of the equation. -/
@[blueprint "thm:solution-cubic-branch"
  (title := /-- The solution near a point of small density -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there are $\varepsilon,\delta>0$ and $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $\tau_0\in[-R,R]$ be in the support of the density of states, \cref{def:density-of-states}, and $\int\operatorname{Im}\hat m(\tau_0)\,d\pi\le\varepsilon$, \cref{def:qve-extended-solution}. Then the function $\Theta$ of \cref{def:shape-component} is a cubic branch with constant $C$, \cref{def:cubic-branch}, on the half-disc of radius $\delta$, with $\alpha$ and $\sigma$ of \cref{def:qve-cubic-alpha,def:shape-sigma} at $\tau_0$, $\tau=\psi-\sigma^2$, \cref{def:qve-cubic-psi}, and $c=\int|\hat m(\tau_0)|f\,d\pi$. If $\operatorname{Im}w\ge0$, then $V=\int\operatorname{Im}\hat m(\tau_0+w)\,d\pi$ satisfies $V\le C(\alpha+\operatorname{Im}\Theta(w))\le C^2V$. -/)
  (proof := /-- At $\tau_0$ the norm is one by \cref{prop:saturated-norm-eq-one}. Obtain the expansion and the Perron bounds from \cref{thm:qve-cubic-expansion-boundary,prop:saturated-perron-uniform}. Apply \cref{lem:family-cubic-branch} to the solutions of \cref{thm:qve-extended-solves}, using \cref{thm:qve-extended-holder,lem:cube-root-small} to control their increments. -/)
  (latexEnv := "theorem")]
theorem exists_forall_isBranch_shapeComponent (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ ε δ C : ℝ, 0 < ε ∧ 0 < δ ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ τ₀ : ℝ, |τ₀| ≤ R → τ₀ ∈ (densityOfStates (profileKernel π S) a π).support →
        ∫ x, (extendedSolution (profileKernel π S) a τ₀ x).im ∂π ≤ ε →
        IsBranch (shapeComponent π S a τ₀)
          (cubicAlpha π (extendedSolution (profileKernel π S) a τ₀) (saturatedPerron π S a τ₀))
          (shapeSigma π S a τ₀)
          (cubicPsi π S (extendedSolution (profileKernel π S) a τ₀) (saturatedPerron π S a τ₀) -
            shapeSigma π S a τ₀ ^ 2)
          (∫ x, ‖extendedSolution (profileKernel π S) a τ₀ x‖ * saturatedPerron π S a τ₀ x ∂π)
          δ C ∧
        ∀ w : ℂ, 0 ≤ w.im →
          ∫ x, (extendedSolution (profileKernel π S) a (τ₀ + w) x).im ∂π ≤
            C * (cubicAlpha π (extendedSolution (profileKernel π S) a τ₀)
              (saturatedPerron π S a τ₀) + (shapeComponent π S a τ₀ w).im) ∧
          cubicAlpha π (extendedSolution (profileKernel π S) a τ₀) (saturatedPerron π S a τ₀) +
              (shapeComponent π S a τ₀ w).im ≤
            C * ∫ x, (extendedSolution (profileKernel π S) a (τ₀ + w) x).im ∂π := by
  obtain ⟨ε, C₀, hε, hC₀, hex⟩ :=
    exists_forall_isCubicExpansion_extendedSolution.{u} M A Φ R ρ L
  obtain ⟨C₁, hC₁, hpf⟩ := exists_forall_isPerronFunction_saturatedPerron.{u} M A Φ R ρ L
  obtain ⟨H, hH⟩ := exists_forall_holderOnWith_extendedSolution.{u} M A Φ ρ L
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_forall_mul_rpow_le H (inv_pos.2 (zero_lt_one.trans_le hC₀))
  set Cs := [C₀ + C₀ ^ 2, C₁ ^ 2, C₁ * |Φ|, C₁ ^ 2 * H, C₀ * (1 + |Φ|)] with hCs
  have hCs0 : ∀ y ∈ Cs, 0 ≤ y := by
    simp only [hCs, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, by simp⟩ <;> positivity
  have hle : ∀ y ∈ Cs, y ≤ 1 + Cs.sum := fun y hy ↦ by
    linarith [List.single_le_sum hCs0 y hy]
  simp only [hCs, List.forall_mem_cons] at hle
  obtain ⟨c2, c3, c4, c5, c6, -⟩ := hle
  refine ⟨ε, δ, 1 + Cs.sum, hε, hδ0, by linarith [List.sum_nonneg hCs0], ?_⟩
  intro X _ π _ S a hQ τ₀ hτR hτs hv
  have hτR' : ‖(τ₀ : ℂ)‖ ≤ R := by rwa [norm_real, Real.norm_eq_abs]
  obtain ⟨b, t, μ₁, μ₂, μ₃, h⟩ := hex hQ τ₀ trivial (by simp) hτR' hv
  obtain ⟨hc, hf⟩ := hpf hQ τ₀ trivial (by simp) hτR'
  have hC₁0 : 0 ≤ C₁ := by linarith
  have hC₀0 : 0 ≤ C₀ := by linarith
  refine isBranch_of_family (G := fun w ↦ extendedSolution (profileKernel π S) a (τ₀ + w))
    (by simp) (fun w hw ↦ isBoundedSolution_extendedSolution hQ trivial (by simpa using hw))
    (fun w v hw hv x ↦ ?_) h ?_ hc hf hδ1 hδ c2 c3
    (le_trans (by gcongr; exact le_abs_self Φ) c4) c5 (le_trans (by gcongr; exact le_abs_self Φ) c6)
  · have := (hH hQ x).dist_le (x := τ₀ + w) (y := τ₀ + v) (by simpa using hw)
      (by simpa using hv)
    rwa [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub] at this
  · rw [cubicBeta, norm_saturated_extendedSolution_eq_one hQ hτs, sub_self]

/-- **The increment of the density.** The difference of the averages of the imaginary part at `τ₀ + w` and at
`τ₀` is `c Im Θ(w)`, up to an error that is quadratic in the size of the solution. The point `τ₀` does not
have to be in the support. -/
@[blueprint "prop:solution-increment"
  (title := /-- The increment of the density -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there are $\varepsilon,\delta>0$ and $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $\tau_0\in[-R,R]$ and $\int\operatorname{Im}\hat m(\tau_0)\,d\pi\le\varepsilon$, \cref{def:qve-extended-solution}. Let $\Theta$ be the function of \cref{def:shape-component}, let $\alpha$ be as in \cref{def:qve-cubic-alpha} at $\tau_0$, and $c=\int|\hat m(\tau_0)|f\,d\pi$. If $\operatorname{Im}w\ge0$ and $|w|\le\delta$, then \[\Bigl|\int\operatorname{Im}\hat m(\tau_0+w)\,d\pi-\int\operatorname{Im}\hat m(\tau_0)\,d\pi-c\operatorname{Im}\Theta(w)\Bigr|\le C(\alpha|\Theta(w)|+|\Theta(w)|^2+|w|).\] -/)
  (proof := /-- Apply \cref{lem:branch-increment} to the expansion of \cref{thm:qve-cubic-expansion-boundary}, with $\delta$ of \cref{lem:cube-root-small} and the Hölder continuity of \cref{thm:qve-extended-holder}. Here $\alpha\ge0$ by \cref{lem:im-bad-component-sub}. The extended solution solves the equation by \cref{thm:qve-extended-solves}, and the Perron function has uniform bounds by \cref{prop:saturated-perron-uniform}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_abs_integral_im_sub_le (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞)
    (L : ℕ) :
    ∃ ε δ C : ℝ, 0 < ε ∧ 0 < δ ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ τ₀ : ℝ, |τ₀| ≤ R → ∫ x, (extendedSolution (profileKernel π S) a τ₀ x).im ∂π ≤ ε →
        ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ δ →
          |∫ x, (extendedSolution (profileKernel π S) a (τ₀ + w) x).im ∂π -
              ∫ x, (extendedSolution (profileKernel π S) a τ₀ x).im ∂π -
              (∫ x, ‖extendedSolution (profileKernel π S) a τ₀ x‖ * saturatedPerron π S a τ₀ x ∂π) *
                (shapeComponent π S a τ₀ w).im| ≤
            C * (cubicAlpha π (extendedSolution (profileKernel π S) a τ₀)
              (saturatedPerron π S a τ₀) * ‖shapeComponent π S a τ₀ w‖ +
                ‖shapeComponent π S a τ₀ w‖ ^ 2 + ‖w‖) := by
  obtain ⟨ε, C₀, hε, hC₀, hex⟩ :=
    exists_forall_isCubicExpansion_extendedSolution.{u} M A Φ R ρ L
  obtain ⟨C₁, hC₁, hpf⟩ := exists_forall_isPerronFunction_saturatedPerron.{u} M A Φ R ρ L
  obtain ⟨H, hH⟩ := exists_forall_holderOnWith_extendedSolution.{u} M A Φ ρ L
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_forall_mul_rpow_le H (inv_pos.2 (zero_lt_one.trans_le hC₀))
  refine ⟨ε, δ, C₀ * (1 + |Φ|), hε, hδ0,
    one_le_mul_of_one_le_of_one_le hC₀ (by linarith [abs_nonneg Φ]), ?_⟩
  intro X _ π _ S a hQ τ₀ hτR hv w hw hwδ
  have hτR' : ‖(τ₀ : ℂ)‖ ≤ R := by rwa [norm_real, Real.norm_eq_abs]
  obtain ⟨b, t, μ₁, μ₂, μ₃, h⟩ := hex hQ τ₀ trivial (by simp) hτR' hv
  obtain ⟨hc, hf⟩ := hpf hQ τ₀ trivial (by simp) hτR'
  have hm := isBoundedSolution_extendedSolution hQ trivial (z := (τ₀ : ℂ)) (by simp)
  have hg := isBoundedSolution_extendedSolution hQ trivial (z := τ₀ + w) (by simpa using hw)
  have hα : 0 ≤ cubicAlpha π (extendedSolution (profileKernel π S) a τ₀)
      (saturatedPerron π S a τ₀) := by
    simpa [badComponent] using (alpha_add_im_bounds hf hm hc hm).1
  refine (h.abs_integral_im_sub_le hα hm hg hg.toIsPerturbedSolution (hwδ.trans hδ1)
    fun x ↦ ?_).trans ?_
  · have := (hH hQ x).dist_le (x := τ₀ + w) (y := τ₀) (by simpa using hw) (by simp)
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at this
    exact (by simpa using this : _ ≤ (H : ℝ) * ‖w‖ ^ (3⁻¹ : ℝ)).trans (hδ _ (norm_nonneg w) hwδ)
  · have hC₀0 : 0 ≤ C₀ := by linarith
    exact mul_le_mul_of_nonneg_right (by gcongr; exact le_abs_self Φ) (by positivity)

end QVE

end

end

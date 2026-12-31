/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module


public import ProbLib.QVE.Profile

import Architect
import Mathlib.Probability.Kernel.MeasurableIntegral
import ProbLib.QVE.SaturatedOperator

/-!
# Stability of the quadratic vector equation in the bulk

Let `m` be a bounded solution of the quadratic vector equation at a point `z` of the closed upper
half-plane at which the average of `Im m` is positive. A solution `g` of the perturbed equation
`-1 / g = z + a + κ g + d` close to `m` then satisfies `‖g - m‖ ≤ C ‖d‖`, and averages of `g - m`
are linear in `d` up to an error of size `‖d‖²`. The radius in which `g` has to be close to `m` is
proportional to the average of `Im m`, and all constants are explicit powers of this average times a
constant that depends on the model parameters only. The point `z` can be real, and `g` need not have
positive imaginary part.

These bounds degenerate where the average of `Im m` is small. Outside the support of the spectral
measures the average is of the size of `Im z`, and there one uses `ProbLib.QVE.StabilityOutside`,
whose constants depend on the distance to the support. At a point of the real line with positive
density the average is bounded below on the whole vertical segment above it, and `m` is bounded there,
if the profile is bounded below or if `m` is bounded in `L²(π)` on the segment, see
`ProbLib.QVE.Regularity.Bulk`.

Only a bound for `m` at the one point `z` is needed. If `m` is bounded on the half-plane, then
`ProbLib.QVE.Cubic.LinearRegime` covers the bulk and the outside of the support with one linear operator for
the averages; its header has a table of the stability theorems and their hypotheses.

The printed proof of [ajanki_erdos_kruger2019], Theorem 2.12 (i), gives a radius proportional to the
square of the average. We compare `g` and `m` through the kernel scaled by `√(‖m‖ ‖g‖)` instead of
the one scaled by `‖m‖`; this gives the radius of the statement.

## Main statements

* `QVE.exists_forall_norm_sub_le_of_isPerturbedSolution`: stability in the supremum norm.
* `QVE.exists_forall_norm_integral_sub_le`: the averaged bound.
* `QVE.exists_forall_norm_sub_le_of_isBoundedSolution`: Lipschitz dependence on `z`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.12 and Section 5.3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace QVE

universe u

/-- The difference of two perturbed solutions solves a linear equation. -/
@[blueprint "lem:qve-difference"
  (title := /-- Equation for the difference -/)
  (statement := /-- Let $\kappa$ be finite and let $g_1,g_2$ solve the perturbed equations, \cref{def:qve-perturbed}, at $z_1,z_2$ with errors $d_1,d_2$. Then $\frac{g_2-g_1}{g_1g_2}-\kappa(g_2-g_1)=z_2-z_1+d_2-d_1$ at every point. -/)
  (proof := /-- The left side of the first term is $\frac1{g_1}-\frac1{g_2}$. Subtract the equations, using integrability, \cref{lem:qve-perturbed-integrable}. -/)
  (latexEnv := "lemma")]
theorem IsPerturbedSolution.sub_div_sub_eq {X : Type*} [MeasurableSpace X] {κ : Kernel X X}
    [IsFiniteKernel κ] {a : X → ℝ} {z₁ z₂ : ℂ} {d₁ d₂ g₁ g₂ : X → ℂ}
    (h₁ : IsPerturbedSolution κ a z₁ d₁ g₁) (h₂ : IsPerturbedSolution κ a z₂ d₂ g₂) (x : X) :
    (g₂ x - g₁ x) / (g₁ x * g₂ x) - ∫ y, (g₂ y - g₁ y) ∂κ x = z₂ - z₁ + (d₂ x - d₁ x) := by
  have e : (g₂ x - g₁ x) / (g₁ x * g₂ x) = (g₁ x)⁻¹ - (g₂ x)⁻¹ := by
    have := h₁.ne_zero x
    have := h₂.ne_zero x
    field_simp
  rw [e, integral_sub (h₂.integrable _) (h₁.integrable _)]
  linear_combination h₂.neg_inv_eq x - h₁.neg_inv_eq x

/-- **Lipschitz dependence on the spectral parameter.** Two bounded solutions at `z₁` and `z₂` with
positive density differ by at most a constant times `‖z₂ - z₁‖` over the square of the sum of the
densities. In particular, at a given point there is at most one bounded solution with positive
density. -/
@[blueprint "thm:qve-lipschitz"
  (title := /-- Dependence of the solution on the spectral parameter -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$, \cref{def:qve-profile}, whose kernel is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, $|a|\le A$, and let $m_1,m_2$ be bounded solutions at $z_1,z_2$ with $|m_i|\le\Phi$, \cref{def:qve-bounded-solution}, and $r_i=\int\operatorname{Im}m_i\,d\pi>0$. Then $|m_2(x)-m_1(x)|\le C(r_1+r_2)^{-2}|z_2-z_1|$ for all $x$. -/)
  (proof := /-- Apply \cref{prop:qve-linear-estimate} to $m_1,m_2$ with $\delta=0$, to the equation of \cref{lem:qve-difference}. By \cref{lem:qve-scale}, $|m_1||m_2|$ is comparable to $\frac1{(1+|z_1|)(1+|z_2|)}$, and the sum of $\operatorname{Im}m_i/|m_i|$ is at least a multiple of $r_1+r_2$. The superharmonicity is \cref{lem:qve-bounded-superharmonic}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_sub_le_of_isBoundedSolution (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {z₁ z₂ : ℂ} {m₁ m₂ : X → ℂ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → (∀ x, |a x| ≤ A) →
      IsBoundedSolution (profileKernel π S) a Φ z₁ m₁ →
      IsBoundedSolution (profileKernel π S) a Φ z₂ m₂ →
      0 < ∫ y, (m₁ y).im ∂π → 0 < ∫ y, (m₂ y).im ∂π → ∀ x,
        ‖m₂ x - m₁ x‖ ≤ C / (∫ y, (m₁ y).im ∂π + ∫ y, (m₂ y).im ∂π) ^ 2 * ‖z₂ - z₁‖ := by
  obtain ⟨C₁, hC₁, h⟩ := exists_forall_isBoundedSolution_scale.{u} M A Φ ρ L
  have hC0 : (0 : ℝ) < C₁ := by exact_mod_cast zero_lt_one.trans_le hC₁
  obtain ⟨C₂, hC₂, h'⟩ := exists_forall_norm_le_of_div_sub_eq.{u} M C₁
    (q := ((C₁ : ℝ) ^ 2)⁻¹) (by positivity) ρ L
  refine ⟨1 + C₁ ^ 2 * C₂, by linarith [show 0 ≤ C₁ ^ 2 * C₂ by positivity], ?_⟩
  intro X _ π _ S a z₁ z₂ m₁ m₂ hS hp ha hm₁ hm₂ hr₁ hr₂ x₀
  have := hS.isFiniteKernel
  have b₁ := h hS hp ha hm₁
  have b₂ := h hS hp ha hm₂
  set r₁ := ∫ y, (m₁ y).im ∂π
  set r₂ := ∫ y, (m₂ y).im ∂π
  have ht (z : ℂ) : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
  set t₁ := 1 + ‖z₁‖
  set t₂ := 1 + ‖z₂‖
  have ht₁ : 1 ≤ t₁ := ht z₁
  have ht₂ : 1 ≤ t₂ := ht z₂
  have hT : 1 ≤ √(t₁ * t₂) := Real.one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le ht₁ ht₂)
  have hT2 : √(t₁ * t₂) ^ 2 = t₁ * t₂ := Real.sq_sqrt (by positivity)
  let p : ℝ≥0 := ⟨C₁ / √(t₁ * t₂), by positivity⟩
  have hp' : (p : ℝ) = C₁ / √(t₁ * t₂) := rfl
  have key := h' hS hp (h := fun x ↦ m₂ x - m₁ x) (p := p) (δ := 0) (s := (r₁ + r₂) / C₁)
    (E := ‖z₂ - z₁‖) hm₁.measurable hm₂.measurable
    (hm₂.measurable.sub hm₁.measurable) ⟨Φ, fun x ↦ ⟨hm₁.norm_le x, hm₂.norm_le x⟩⟩
    ⟨Φ + Φ, fun x ↦ (norm_sub_le _ _).trans (add_le_add (hm₂.norm_le x) (hm₁.norm_le x))⟩
    (fun x ↦ (b₁ x).2.2.2 hr₁) (fun x ↦ (b₂ x).2.2.2 hr₂)
    (by exact_mod_cast (show (0 : ℝ) < p by rw [hp']; positivity))
    (by exact_mod_cast (show (p : ℝ) ≤ C₁ from div_le_self hC0.le hT)) (fun x ↦ ?_)
    (fun x ↦ ?_) le_rfl (by positivity) (by rw [mul_zero]; positivity)
    hm₁.norm_sq_mul_integral_im_le (fun x ↦ by simpa using hm₂.norm_sq_mul_integral_im_le x)
    (fun x ↦ ?_) (fun x ↦ ?_) x₀
  · refine key.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    calc C₂ / ((r₁ + r₂) / C₁) ^ 2 = C₁ ^ 2 * C₂ / (r₁ + r₂) ^ 2 := by field_simp
      _ ≤ _ := by gcongr; linarith
  · calc _ = (C₁ * t₁)⁻¹ * (C₁ * t₂)⁻¹ := by
          rw [hp', mul_pow, div_pow, hT2]; field_simp
      _ ≤ _ := mul_le_mul (b₁ x).1 (b₂ x).1 (by positivity) (norm_nonneg _)
  · calc _ ≤ C₁ / t₁ * (C₁ / t₂) :=
          mul_le_mul (b₁ x).2.1 (b₂ x).2.1 (norm_nonneg _) (by positivity)
      _ = _ := by rw [hp', div_pow, hT2]; field_simp
  · refine le_trans ?_ (add_le_add (b₁ x).2.2.1 (b₂ x).2.2.1)
    calc (r₁ + r₂) / C₁ = 1 / C₁ * r₁ + 1 / C₁ * r₂ := by ring
      _ ≤ _ := by gcongr
  · have h1 := hm₁.toIsPerturbedSolution.sub_div_sub_eq hm₂.toIsPerturbedSolution x
    simp only [Pi.zero_apply, sub_zero, add_zero] at h1
    rw [h1]

/-- A perturbed solution close to a bounded solution inherits the bounds of the latter. -/
@[blueprint "lem:qve-perturbed-close"
  (title := /-- Bounds for a nearby perturbed solution -/)
  (statement := /-- Let $C,t\ge1$, $v>0$, $m,g\in\mathbb C$ with $\frac1{Ct}\le|m|\le\frac Ct$, $\frac{tv}C\le\frac{\operatorname{Im}m}{|m|}$ and $|g-m|\le\frac v{2C^2}$. Then $\frac12|m|\le|g|\le2|m|$ and $\operatorname{Im}g\ge\frac v{2C^2}$. -/)
  (proof := /-- Since $\operatorname{Im}m\le|m|$, $tv\le C$, hence $\frac v{C^2}\le\frac1{Ct}\le|m|$. Moreover $\operatorname{Im}m\ge\frac{tv}C|m|\ge\frac v{C^2}$. -/)
  (latexEnv := "lemma")]
private theorem bounds_of_norm_sub_le {C t v : ℝ} {m g : ℂ} (hC : 0 < C) (ht : 0 < t) (hv : 0 < v)
    (h₁ : (C * t)⁻¹ ≤ ‖m‖) (h₂ : t / C * v ≤ m.im / ‖m‖) (h : ‖g - m‖ ≤ (2 * C ^ 2)⁻¹ * v) :
    ‖m‖ / 2 ≤ ‖g‖ ∧ ‖g‖ ≤ 2 * ‖m‖ ∧ (2 * C ^ 2)⁻¹ * v ≤ g.im := by
  have hm : 0 < ‖m‖ := lt_of_lt_of_le (by positivity) h₁
  have h3 : t / C * v ≤ 1 := h₂.trans (div_le_one_of_le₀ (Complex.im_le_norm m) hm.le)
  have h4 : (C ^ 2)⁻¹ * v ≤ ‖m‖ := by
    refine le_trans ?_ h₁
    calc (C ^ 2)⁻¹ * v = (C * t)⁻¹ * (t / C * v) := by field_simp
      _ ≤ (C * t)⁻¹ := mul_le_of_le_one_right (by positivity) h3
  have h5 : (C ^ 2)⁻¹ * v ≤ m.im := by
    rw [le_div_iff₀ hm] at h₂
    refine le_trans ?_ h₂
    calc (C ^ 2)⁻¹ * v = t / C * v * (C * t)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  have h6 : (2 * C ^ 2)⁻¹ * v = (C ^ 2)⁻¹ * v / 2 := by rw [mul_inv]; ring
  have h7 := abs_le.1 (Complex.abs_im_le_norm (g - m))
  have h8 := norm_sub_norm_le m g
  have h9 := norm_sub_norm_le g m
  rw [norm_sub_rev] at h8
  rw [Complex.sub_im] at h7
  exact ⟨by linarith, by linarith, by linarith [h7.1]⟩

/-- The scale of the product of a bounded solution and a nearby perturbed solution. -/
@[blueprint "lem:qve-product-scale"
  (title := /-- Scale of the product -/)
  (statement := /-- Let $C,t>0$ and $u,w\in\mathbb R$ with $\frac1{Ct}\le u\le\frac Ct$ and $\frac12u\le w\le2u$. Then $\left(\frac1{4C^2}\cdot\frac{2C}t\right)^2\le uw\le\left(\frac{2C}t\right)^2$. -/)
  (proof := /-- The product lies between $\frac12u^2$ and $2u^2$. -/)
  (latexEnv := "lemma")]
private theorem scale_bounds {C t u w : ℝ} (hC : 0 < C) (ht : 0 < t) (h₁ : (C * t)⁻¹ ≤ u)
    (h₂ : u ≤ C / t) (h₃ : u / 2 ≤ w) (h₄ : w ≤ 2 * u) :
    ((4 * C ^ 2)⁻¹ * (2 * C / t)) ^ 2 ≤ u * w ∧ u * w ≤ (2 * C / t) ^ 2 := by
  have hu : 0 < u := lt_of_lt_of_le (by positivity) h₁
  have h5 := pow_le_pow_left₀ (by positivity) h₁ 2
  have h6 := pow_le_pow_left₀ hu.le h₂ 2
  have e₁ : ((4 * C ^ 2)⁻¹ * (2 * C / t)) ^ 2 = (C * t)⁻¹ ^ 2 / 4 := by field_simp; norm_num
  have e₂ : (2 * C / t) ^ 2 = 4 * (C / t) ^ 2 := by ring
  rw [e₁, e₂]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₃ hu.le, mul_le_mul_of_nonneg_left h₄ hu.le]

/-- The imaginary part of a perturbed solution is almost superharmonic. -/
@[blueprint "lem:qve-perturbed-superharmonic"
  (title := /-- Almost superharmonicity for a perturbed solution -/)
  (statement := /-- Let $\kappa$ be finite, let $g$ solve the equation at $z$, $\operatorname{Im}z\ge0$, with error $d$, \cref{def:qve-perturbed}, and let $|d|\le D$, $|g|\le2C$ and $\operatorname{Im}g\ge\frac v{2C^2}$ with $C,v>0$. Then $|g|^2\int\operatorname{Im}g\,d\kappa\le\left(1+\frac{8C^4D}v\right)\operatorname{Im}g$. -/)
  (proof := /-- By \cref{lem:qve-perturbed-im} the left side is at most $\operatorname{Im}g+|g|^2D$. -/)
  (latexEnv := "lemma")]
private theorem IsPerturbedSolution.norm_sq_mul_integral_im_le {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} [IsFiniteKernel κ] {a : X → ℝ} {z : ℂ} {d g : X → ℂ} {C D v : ℝ}
    (hg : IsPerturbedSolution κ a z d g) (hz : 0 ≤ z.im) (hC : 0 < C) (hv : 0 < v)
    (hd : ∀ x, ‖d x‖ ≤ D) (hgC : ∀ x, ‖g x‖ ≤ 2 * C) (hgv : ∀ x, (2 * C ^ 2)⁻¹ * v ≤ (g x).im)
    (x : X) :
    ‖g x‖ ^ 2 * ∫ y, (g y).im ∂κ x ≤ (1 + 8 * C ^ 4 * D / v) * (g x).im := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (hd x)
  have h1 := hg.im_eq x
  have h2 : -(d x).im ≤ D := (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (hd x))
  have h3 : ‖g x‖ ^ 2 * D ≤ (2 * C) ^ 2 * D := by gcongr; exact hgC x
  have h4 : (2 * C) ^ 2 * D ≤ 8 * C ^ 4 * D / v * (g x).im := by
    calc (2 * C) ^ 2 * D = 8 * C ^ 4 * D / v * ((2 * C ^ 2)⁻¹ * v) := by field_simp; ring
      _ ≤ _ := by gcongr; exact hgv x
  nlinarith [mul_nonneg (sq_nonneg ‖g x‖) hz, mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖g x‖)]

/-- The arithmetic of the case of a large error. -/
@[blueprint "lem:qve-large-error"
  (title := /-- Large errors -/)
  (statement := /-- If $v>0$ and $v^3<KD$, then $v\le Kv^{-2}D$. -/)
  (proof := /-- Divide by $v^2$. -/)
  (latexEnv := "lemma")]
private theorem le_div_sq_mul_of_pow_lt {v K D : ℝ} (hv : 0 < v) (h : v ^ 3 < K * D) :
    v ≤ K / v ^ 2 * D := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith [show v * v ^ 2 = v ^ 3 by ring]

/-- **Bulk stability.** If `g` solves the equation with error `d` and is close to a bounded solution
`m` with positive density, then `‖g - m‖` is at most a constant times the bound for `d` over the
square of the density. The allowed distance is proportional to the density. -/
@[blueprint "thm:qve-bulk-stability"
  (title := /-- Stability in the bulk -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there are $\lambda>0$ and $C\ge1$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$, \cref{def:qve-profile}, whose kernel $\kappa$ is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, $|a|\le A$, and let $m$ be a bounded solution at $z$, $\operatorname{Im}z\ge0$, with $|m|\le\Phi$, \cref{def:qve-bounded-solution}, and $r=\int\operatorname{Im}m\,d\pi>0$. Let $g$ solve the equation at $z$ with error $d$, \cref{def:qve-perturbed}, $|d|\le D$, and $|g-m|\le\lambda r$. Then $|g-m|\le Cr^{-2}D$. -/)
  (proof := /-- By \cref{lem:qve-scale,lem:qve-perturbed-close,lem:qve-product-scale}, $g$ satisfies the same bounds as $m$, and $\operatorname{Im}g$ is at least a multiple of $r$. By \cref{lem:qve-perturbed-superharmonic}, $|g|^2\int\operatorname{Im}g\,d\kappa\le(1+\delta)\operatorname{Im}g$ with $\delta$ a multiple of $D/r$. If $D$ is at most a small multiple of $r^3$, then $\delta$ is at most a small multiple of $r^2$, and \cref{prop:qve-linear-estimate} applies to the equation of \cref{lem:qve-difference}, with \cref{lem:qve-bounded-superharmonic} for $m$. Otherwise $\lambda r$ is at most a multiple of $r^{-2}D$, \cref{lem:qve-large-error}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_sub_le_of_isPerturbedSolution (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ lam C : ℝ, 0 < lam ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m g d : X → ℂ} {D : ℝ},
      IsProfile π S M → (profileKernel π S).IsUniformlyPrimitive π ρ L → (∀ x, |a x| ≤ A) →
      IsBoundedSolution (profileKernel π S) a Φ z m → 0 < ∫ y, (m y).im ∂π →
      IsPerturbedSolution (profileKernel π S) a z d g → (∀ x, ‖d x‖ ≤ D) →
      (∀ x, ‖g x - m x‖ ≤ lam * ∫ y, (m y).im ∂π) → ∀ x,
        ‖g x - m x‖ ≤ C / (∫ y, (m y).im ∂π) ^ 2 * D := by
  obtain ⟨C₁, hC₁, h⟩ := exists_forall_isBoundedSolution_scale.{u} M A Φ ρ L
  have hC1 : (1 : ℝ) ≤ C₁ := by exact_mod_cast hC₁
  have hC0 : (0 : ℝ) < C₁ := zero_lt_one.trans_le hC1
  obtain ⟨C₂, hC₂, h'⟩ := exists_forall_norm_le_of_div_sub_eq.{u} M (2 * C₁)
    (q := (4 * (C₁ : ℝ) ^ 2)⁻¹) (by positivity) ρ L
  have hle : (C₁ : ℝ) ^ 2 * C₂ ≤ 8 * C₁ ^ 6 * C₂ := by
    have := pow_le_pow_right₀ hC1 (show 2 ≤ 6 by norm_num)
    gcongr
    linarith [show 0 ≤ (C₁ : ℝ) ^ 6 by positivity]
  refine ⟨(2 * C₁ ^ 2)⁻¹, 1 + 8 * C₁ ^ 6 * C₂, by positivity,
    by linarith [show 0 ≤ 8 * (C₁ : ℝ) ^ 6 * C₂ by positivity], ?_⟩
  intro X _ π _ S a z m g d D hS hp ha hm hv hg hd hgm x₀
  have := hS.isFiniteKernel
  have hb := h hS hp ha hm
  set v := ∫ y, (m y).im ∂π
  have hD : 0 ≤ D := (norm_nonneg _).trans (hd x₀)
  set t := 1 + ‖z‖
  have ht : 1 ≤ t := by simp only [t]; linarith [norm_nonneg z]
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hgb (x) := bounds_of_norm_sub_le hC0 ht0 hv (hb x).1 (hb x).2.2.1 (hgm x)
  rcases lt_or_ge (v ^ 3) (8 * C₁ ^ 6 * C₂ * D) with hDv | hDv
  · refine (hgm x₀).trans ((mul_le_of_le_one_left hv.le
      (inv_le_one_of_one_le₀ (by nlinarith))).trans ((le_div_sq_mul_of_pow_lt hv hDv).trans ?_))
    gcongr
    linarith
  have hs2 : ((C₁ : ℝ)⁻¹ * v) ^ 2 = v ^ 2 / C₁ ^ 2 := by field_simp
  let p : ℝ≥0 := ⟨2 * C₁ / t, by positivity⟩
  have hp' : (p : ℝ) = 2 * C₁ / t := rfl
  have hΦ : 0 ≤ Φ := (norm_nonneg _).trans (hm.norm_le x₀)
  have key := h' hS hp (h := fun x ↦ g x - m x) (p := p) (δ := 8 * C₁ ^ 4 * D / v)
    (s := (C₁ : ℝ)⁻¹ * v) (E := D) hm.measurable hg.measurable (hg.measurable.sub hm.measurable)
    ⟨2 * Φ, fun x ↦ ⟨by linarith [hm.norm_le x], (hgb x).2.1.trans (by linarith [hm.norm_le x])⟩⟩
    ⟨_, hgm⟩ (fun x ↦ (hb x).2.2.2 hv) (fun x ↦ lt_of_lt_of_le (by positivity) (hgb x).2.2)
    (by exact_mod_cast (show (0 : ℝ) < p by rw [hp']; positivity))
    (by exact_mod_cast (show (p : ℝ) ≤ 2 * C₁ from div_le_self (by positivity) ht))
    (fun x ↦ ?_) (fun x ↦ ?_) (by positivity) (by positivity) ?_ hm.norm_sq_mul_integral_im_le
    (hg.norm_sq_mul_integral_im_le hm.im_param_nonneg hC0 hv hd (fun x ↦ (hgb x).2.1.trans (by
      linarith [(hb x).2.1.trans (div_le_self hC0.le ht)])) fun x ↦ (hgb x).2.2)
    (fun x ↦ ?_) (fun x ↦ ?_) x₀
  · refine key.trans (mul_le_mul_of_nonneg_right ?_ hD)
    calc C₂ / ((C₁ : ℝ)⁻¹ * v) ^ 2 = C₁ ^ 2 * C₂ / v ^ 2 := by field_simp
      _ ≤ _ := by gcongr; linarith
  · rw [hp']
    exact (scale_bounds hC0 ht0 (hb x).1 (hb x).2.1 (hgb x).1 (hgb x).2.1).1
  · rw [hp']
    exact (scale_bounds hC0 ht0 (hb x).1 (hb x).2.1 (hgb x).1 (hgb x).2.1).2
  · rw [hs2, le_div_iff₀ (by positivity), mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hv]
    linarith
  · refine le_trans ?_ (le_add_of_nonneg_right (div_nonneg ?_ (norm_nonneg _)))
    · refine le_trans ?_ (hb x).2.2.1
      gcongr
      rw [inv_eq_one_div]
      gcongr
    · exact le_trans (by positivity) (hgb x).2.2
  · have h1 := hm.toIsPerturbedSolution.sub_div_sub_eq hg x
    simp only [Pi.zero_apply, sub_zero, sub_self, zero_add] at h1
    rw [h1]
    exact hd x

/-- The second order expansion of the equation around a solution. -/
@[blueprint "lem:qve-second-order"
  (title := /-- Second order expansion -/)
  (statement := /-- Let $\kappa$ be finite, let $m$ and $g$ solve the equation at $z$ with errors $0$ and $d$, \cref{def:qve-perturbed}, and let $h=g-m$. Then $\frac h{m^2}-\kappa h=d+g\,(\kappa h+d)^2$ at every point. -/)
  (proof := /-- By \cref{lem:qve-difference}, $\frac h{mg}=\kappa h+d$. Hence $\frac h{m^2}-\frac h{mg}=\frac{h^2}{m^2g}=g(\kappa h+d)^2$. -/)
  (latexEnv := "lemma")]
private theorem IsPerturbedSolution.sub_div_sq_sub_eq {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} [IsFiniteKernel κ] {a : X → ℝ} {z : ℂ} {d m g : X → ℂ}
    (hm : IsPerturbedSolution κ a z 0 m) (hg : IsPerturbedSolution κ a z d g) (x : X) :
    (g x - m x) / m x ^ 2 - ∫ y, (g y - m y) ∂κ x =
      d x + g x * (∫ y, (g y - m y) ∂κ x + d x) ^ 2 := by
  have h1 := hm.sub_div_sub_eq hg x
  simp only [Pi.zero_apply, sub_zero, sub_self, zero_add] at h1
  have h2 : ∫ y, (g y - m y) ∂κ x + d x = (g x - m x) / (m x * g x) := by rw [← h1]; ring
  have h3 : ∫ y, (g y - m y) ∂κ x = (g x - m x) / (m x * g x) - d x := by rw [← h2]; ring
  have := hm.ne_zero x
  have := hg.ne_zero x
  rw [h2, h3]
  field_simp
  ring

/-- The average of the difference of two solutions, in terms of the solution `t` of the dual linear
equation. -/
-- leanbrowse: supporting = duality
@[blueprint "lem:qve-duality"
  (title := /-- Duality for averages -/)
  (statement := /-- Let $\pi$ be a probability measure, $S$ a profile with kernel $\kappa$, \cref{def:qve-profile,def:qve-profile-kernel}, and let $m$, $g$ solve the equation at $z$ with errors $0$ and $d$, \cref{def:qve-perturbed}, where $d$ is bounded. Let $h=g-m$, and let $w,t$ be bounded and measurable with $t-m^2\kappa t=m^2w$. Then $\int wh\,d\pi-\int t\,d\,d\pi=\int t\,g\,(\kappa h+d)^2\,d\pi$. -/)
  (proof := /-- By \cref{lem:qve-second-order}, $wh-td-tg(\kappa h+d)^2=t\,\kappa h-h\,\kappa t$ at every point, and the integral of the right side vanishes by \cref{lem:profile-symmetric}. -/)
  (latexEnv := "lemma")]
theorem integral_mul_sub_eq_of_dual {X : Type*} [MeasurableSpace X] {π : Measure X}
    [IsProbabilityMeasure π] {S : X → X → ℝ} {M : ℝ≥0} (hS : IsProfile π S M) {a : X → ℝ} {z : ℂ}
    {d m g w t : X → ℂ} (hm : IsPerturbedSolution (profileKernel π S) a z 0 m)
    (hg : IsPerturbedSolution (profileKernel π S) a z d g) {D W T : ℝ} (hd : ∀ x, ‖d x‖ ≤ D)
    (hwm : Measurable w) (hw : ∀ x, ‖w x‖ ≤ W) (htm : Measurable t) (ht : ∀ x, ‖t x‖ ≤ T)
    (he : ∀ x, t x - m x ^ 2 * ∫ y, t y ∂profileKernel π S x = m x ^ 2 * w x) :
    ∫ x, w x * (g x - m x) ∂π - ∫ x, t x * d x ∂π =
      ∫ x, t x * (g x * (∫ y, (g y - m y) ∂profileKernel π S x + d x) ^ 2) ∂π := by
  have := hS.isFiniteKernel
  let BM (f : X → ℂ) : Prop := Measurable f ∧ ∃ B, ∀ x, ‖f x‖ ≤ B
  have mul {f₁ f₂ : X → ℂ} (h₁ : BM f₁) (h₂ : BM f₂) : BM fun x ↦ f₁ x * f₂ x := by
    obtain ⟨h₁, B₁, hB₁⟩ := h₁
    obtain ⟨h₂, B₂, hB₂⟩ := h₂
    exact ⟨h₁.mul h₂, B₁ * B₂, fun x ↦ (norm_mul_le _ _).trans (mul_le_mul (hB₁ x) (hB₂ x)
      (norm_nonneg _) ((norm_nonneg _).trans (hB₁ x)))⟩
  have int {f : X → ℂ} (h₁ : BM f) : Integrable f π :=
    .of_bound h₁.1.aestronglyMeasurable h₁.2.choose (.of_forall h₁.2.choose_spec)
  have ker {f : X → ℂ} (h₁ : BM f) : BM fun x ↦ ∫ y, f y ∂profileKernel π S x := by
    obtain ⟨h₁, B, hB⟩ := h₁
    refine ⟨(StronglyMeasurable.integral_kernel h₁.stronglyMeasurable).measurable, B * M,
      fun x ↦ ?_⟩
    exact hS.norm_integral_profileKernel_le hB x
  obtain ⟨Bm, hBm⟩ := hm.bounded
  obtain ⟨Bg, hBg⟩ := hg.bounded
  have bw : BM w := ⟨hwm, W, hw⟩
  have bt : BM t := ⟨htm, T, ht⟩
  have bg : BM g := ⟨hg.measurable, Bg, hBg⟩
  have bh : BM fun x ↦ g x - m x := ⟨hg.measurable.sub hm.measurable, Bg + Bm, fun x ↦
    (norm_sub_le _ _).trans (add_le_add (hBg x) (hBm x))⟩
  have bk := ker bh
  have bd : BM d := by
    refine ⟨?_, D, hd⟩
    have h1 : d = fun x ↦ (g x - m x) / (m x * g x) - ∫ y, (g y - m y) ∂profileKernel π S x := by
      ext x
      have h2 := hm.sub_div_sub_eq hg x
      simp only [Pi.zero_apply, sub_zero, sub_self, zero_add] at h2
      exact h2.symm
    rw [h1]
    exact (bh.1.div (hm.measurable.mul hg.measurable)).sub bk.1
  have bs : BM fun x ↦ ∫ y, (g y - m y) ∂profileKernel π S x + d x := ⟨bk.1.add bd.1, _,
    fun x ↦ (norm_add_le _ _).trans (add_le_add (bk.2.choose_spec x) (hd x))⟩
  have bq := mul bt (mul bg (mul bs bs))
  simp only [← sq] at bq
  have hsymm := hS.integral_mul_integralTransform htm bh.1 ht bh.2.choose_spec
  simp only [integralTransform, ← hS.integral_profileKernel] at hsymm
  have key (x : X) : w x * (g x - m x) - t x * d x -
      t x * (g x * (∫ y, (g y - m y) ∂profileKernel π S x + d x) ^ 2) =
      t x * ∫ y, (g y - m y) ∂profileKernel π S x -
        (∫ y, t y ∂profileKernel π S x) * (g x - m x) := by
    have h1 := hm.sub_div_sq_sub_eq hg x
    have h2 : w x = t x / m x ^ 2 - ∫ y, t y ∂profileKernel π S x := by
      have := hm.ne_zero x
      field_simp
      linear_combination -he x
    rw [h2]
    linear_combination t x * h1
  have i₁ : Integrable (fun x ↦ w x * (g x - m x) - t x * d x) π :=
    (int (mul bw bh)).sub (int (mul bt bd))
  rw [← sub_eq_zero, ← integral_sub (int (mul bw bh)) (int (mul bt bd)),
    ← integral_sub i₁ (int bq)]
  simp only [key]
  rw [integral_sub (int (mul bt bk)) (int (mul (ker bt) bh)), hsymm, sub_self]

/-- **Averaged stability.** For every bounded weight `w` there is a bounded function `t`, which does
not depend on the perturbation, such that `∫ w (g - m)` equals `∫ t d` up to an error that is
quadratic in `d`, for all perturbed solutions `g` close to `m`. In [ajanki_erdos_kruger2019] the function
`t` is the image of `w` under a bounded linear operator that depends on `z`. The statement here gives
one `t` for each `w` and does not mention linearity. In the proof `t` is the unique bounded solution
of `t / m² - κ t = w`, so it does depend linearly on `w`. -/
@[blueprint "thm:qve-averaged-stability"
  (title := /-- Averaged stability in the bulk -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there are $\lambda>0$ and $C\ge1$ such that for all data $\pi,S,a,z,m$ and $r=\int\operatorname{Im}m\,d\pi>0$ as in \cref{thm:qve-bulk-stability} and every measurable $w\colon X\to\mathbb C$ with $|w|\le W$ there is a measurable $t\colon X\to\mathbb C$ with $|t|\le Cr^{-2}W$ and the following property. If $g$ solves the equation at $z$ with error $d$, \cref{def:qve-perturbed}, $|d|\le D$ and $|g-m|\le\lambda r$, then $\left|\int w\,(g-m)\,d\pi-\int t\,d\,d\pi\right|\le Cr^{-6}WD^2$. -/)
  (proof := /-- Let $\frac t{m^2}-\kappa t=w$, which has a solution with the stated bound by \cref{thm:qve-linearised-sup}. With $h=g-m$, \cref{lem:qve-duality} gives $\int wh\,d\pi=\int t\,d\,d\pi+\int t\,g\,(\kappa h+d)^2\,d\pi$. By \cref{thm:qve-bulk-stability,lem:profile-kernel-bounded}, $|\kappa h+d|$ is at most a multiple of $r^{-2}D$. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_integral_sub_le (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ lam C : ℝ, 0 < lam ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m w : X → ℂ} {W : ℝ},
      IsProfile π S M → (profileKernel π S).IsUniformlyPrimitive π ρ L → (∀ x, |a x| ≤ A) →
      IsBoundedSolution (profileKernel π S) a Φ z m → 0 < ∫ y, (m y).im ∂π →
      Measurable w → (∀ x, ‖w x‖ ≤ W) →
      ∃ t : X → ℂ, Measurable t ∧ (∀ x, ‖t x‖ ≤ C / (∫ y, (m y).im ∂π) ^ 2 * W) ∧
        ∀ {g d : X → ℂ} {D : ℝ}, IsPerturbedSolution (profileKernel π S) a z d g →
          (∀ x, ‖d x‖ ≤ D) → (∀ x, ‖g x - m x‖ ≤ lam * ∫ y, (m y).im ∂π) →
          ‖∫ x, w x * (g x - m x) ∂π - ∫ x, t x * d x ∂π‖ ≤
            C / (∫ y, (m y).im ∂π) ^ 6 * (W * D ^ 2) := by
  obtain ⟨lam, C₁, hlam, hC₁, h⟩ := exists_forall_norm_sub_le_of_isPerturbedSolution.{u} M A Φ ρ L
  obtain ⟨C₂, hC₂, h'⟩ := exists_forall_existsUnique_sub_sq_mul_eq.{u} M A Φ ρ L
  set K := C₂ * |Φ| ^ 2 * ((lam + 1) * |Φ| * (C₁ * M + |Φ| ^ 2) ^ 2)
  have hK : 0 ≤ K := by positivity
  have hK' : 0 ≤ C₂ * |Φ| ^ 2 := by positivity
  refine ⟨lam, 1 + C₂ * |Φ| ^ 2 + K, hlam, by linarith, ?_⟩
  intro X _ π _ S a z m w W hS hp ha hm hv hwm hw
  have := hS.isFiniteKernel
  obtain ⟨x₀⟩ : Nonempty X := π.nonempty_of_neZero
  set v := ∫ y, (m y).im ∂π
  have hW : 0 ≤ W := (norm_nonneg _).trans (hw x₀)
  have hmΦ (x) : ‖m x‖ ≤ |Φ| := (hm.norm_le x).trans (le_abs_self _)
  have hvΦ : v ≤ |Φ| := by
    have h1 := norm_integral_le_of_norm_le_const (μ := π) (f := fun y ↦ (m y).im)
      (.of_forall fun x ↦ (Complex.abs_im_le_norm _).trans (hmΦ x))
    rw [probReal_univ, mul_one] at h1
    exact (le_abs_self _).trans h1
  have hmw (x) : ‖m x ^ 2 * w x‖ ≤ |Φ| ^ 2 * W := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hmΦ x) 2) (hw x) (norm_nonneg _)
      (by positivity)
  obtain ⟨hex, hbd⟩ := h' hS hp ha hm hv
  obtain ⟨t, ⟨⟨htm, htb⟩, hte⟩, -⟩ := hex (fun x ↦ m x ^ 2 * w x)
    ((hm.measurable.pow_const 2).mul hwm) ⟨_, hmw⟩
  have ht : ∀ x, ‖t x‖ ≤ C₂ / v ^ 2 * (|Φ| ^ 2 * W) :=
    hbd t (|Φ| ^ 2 * W) htm htb fun x ↦ by rw [hte]; exact hmw x
  refine ⟨t, htm, fun x ↦ (ht x).trans ?_, fun {g d D} hg hd hgm ↦ ?_⟩
  · calc _ = C₂ * |Φ| ^ 2 / v ^ 2 * W := by ring
      _ ≤ _ := by gcongr; linarith
  have hD : 0 ≤ D := (norm_nonneg _).trans (hd x₀)
  have hh := h hS hp ha hm hv hg hd hgm
  rw [integral_mul_sub_eq_of_dual hS hm.toIsPerturbedSolution hg hd hwm hw htm ht hte]
  have h1 (x) : ‖∫ y, (g y - m y) ∂profileKernel π S x + d x‖ ≤ (C₁ * M + |Φ| ^ 2) / v ^ 2 * D := by
    refine (norm_add_le _ _).trans ((add_le_add (hS.norm_integral_profileKernel_le hh x)
      ((hd x).trans (le_mul_of_one_le_left hD ((one_le_div (by positivity)).2
        (pow_le_pow_left₀ hv.le hvΦ 2))))).trans_eq ?_)
    ring
  have h2 (x) : ‖g x‖ ≤ (lam + 1) * |Φ| := by
    have h3 := norm_le_norm_sub_add (g x) (m x)
    linarith [hgm x, hmΦ x, mul_le_mul_of_nonneg_left hvΦ hlam.le]
  have h4 := norm_integral_le_of_norm_le_const (μ := π) (f := fun x ↦
    t x * (g x * (∫ y, (g y - m y) ∂profileKernel π S x + d x) ^ 2)) (.of_forall fun x ↦ by
      rw [norm_mul, norm_mul, norm_pow]
      exact mul_le_mul (ht x) (mul_le_mul (h2 x) (pow_le_pow_left₀ (norm_nonneg _) (h1 x) 2)
        (by positivity) (by positivity)) (by positivity) (by positivity))
  rw [probReal_univ, mul_one] at h4
  refine h4.trans ?_
  calc _ = K / v ^ 6 * (W * D ^ 2) := by simp only [K]; field_simp
    _ ≤ _ := by gcongr; linarith

/-- The hypotheses of the theorems of this file can be met at a real point: for the one point space,
`S = 1`, `a = 0` and `z = 0` the constant `I` is a bounded solution with positive density. -/
example : ∃ m : Unit → ℂ, IsProfile (Measure.dirac ()) (fun _ _ ↦ (1 : ℝ)) 1 ∧
    (profileKernel (Measure.dirac ()) fun _ _ ↦ (1 : ℝ)).IsUniformlyPrimitive
      (Measure.dirac ()) 1 1 ∧
    IsBoundedSolution (profileKernel (Measure.dirac ()) fun _ _ ↦ (1 : ℝ)) 0 1 0 m ∧
    0 < ∫ y, (m y).im ∂Measure.dirac () := by
  have hS : IsProfile (Measure.dirac ()) (fun _ _ ↦ (1 : ℝ)) 1 :=
    ⟨⟨measurable_const, fun _ ↦ by simp [eLpNorm_const]⟩, fun _ _ ↦ zero_le_one, fun _ _ ↦ rfl⟩
  refine ⟨fun _ ↦ Complex.I, hS, ⟨by simp, one_ne_zero, fun x ↦ ?_⟩,
    ⟨⟨measurable_const, ⟨1, by simp⟩, by simp, fun x ↦ ?_⟩, by simp, by simp, by simp⟩, by simp⟩
  · rw [pow_one, hS.profileKernel_apply]; simp
  · rw [hS.integral_profileKernel]; simp

end QVE

end

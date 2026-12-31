/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import ProbLib.Analysis.BoundedMeasurable
public import ProbLib.QVE.Defs
public import ProbLib.QVE.Profile
public import ProbLib.QVE.Regularity.Extension

import Architect
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import ProbLib.Analysis.ImplicitContinuation
import ProbLib.Operator.BoundedMeasurable
import ProbLib.QVE.Bounds
import ProbLib.QVE.SaturatedOperator
import ProbLib.QVE.ScaledKernel
import ProbLib.QVE.Stability

/-!
# Holomorphic continuation of the solution through the real axis

A bounded solution with positive mean imaginary part `r` extends holomorphically to
a disc of radius `c r³`. At a real centre this continues the solution through the real
axis. Stability keeps nearby solutions within distance `C r⁻² |w - z|` of the initial
one, so the implicit solution continues throughout the disc.

## Main statements

* `QVE.exists_forall_holomorphic_continuation`: continuation of one bounded solution.
* `QVE.exists_forall_holomorphic_extendedSolution`: the solution on the closed upper half-plane agrees with the
  continuation on the whole disc.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Proposition 7.5 and Corollary 7.6. The radius there is smaller.

## Tags

quadratic vector equation, holomorphic continuation, stability
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace QVE

universe u

/-- Size of a function near a bounded solution. -/
private theorem size_of_norm_sub_le {b r : ℝ} {m g : ℂ} (hb : 1 ≤ b) (hr : 0 < r) (hrb : r ≤ b ^ 2)
    (h₁ : b⁻¹ ≤ ‖m‖) (h₂ : ‖m‖ ≤ b) (h₃ : b⁻¹ * r ≤ m.im) (h : ‖g - m‖ ≤ (2 * b ^ 3)⁻¹ * r) :
    (2 * b)⁻¹ ≤ ‖g‖ ∧ ‖g‖ ≤ 2 * b ∧ (2 * b)⁻¹ * r ≤ g.im := by
  have hb0 : 0 < b := by linarith
  have e₁ : (2 * b ^ 3)⁻¹ * r ≤ (2 * b)⁻¹ := by
    calc _ ≤ (2 * b ^ 3)⁻¹ * b ^ 2 := by gcongr
      _ = _ := by field_simp
  have e₂ : (2 * b ^ 3)⁻¹ * r ≤ (2 * b)⁻¹ * r := by
    gcongr
    exact le_self_pow₀ hb (by norm_num)
  have e₃ : (2 * b)⁻¹ = b⁻¹ / 2 := by rw [mul_inv]; ring
  have e₄ : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have a₁ := norm_sub_norm_le m g
  have a₂ := norm_sub_norm_le g m
  have a₃ := abs_le.1 (Complex.abs_im_le_norm (g - m))
  rw [norm_sub_rev] at a₁
  rw [Complex.sub_im] at a₃
  rw [e₃] at e₁ e₂ ⊢
  exact ⟨by linarith, by linarith, by linarith [a₃.1]⟩

/-- The imaginary part of a solution slightly below the real axis is almost superharmonic. -/
@[blueprint "lem:qve-superharmonic-below-axis"
  (title := /-- Almost superharmonicity below the real axis -/)
  (statement := /-- Let $\kappa$ be finite, let $g$ solve the equation at $w$ with error zero, \cref{def:qve-perturbed}, and let $\operatorname{Im}w\ge-\varepsilon$, $\varepsilon\ge0$, $|g|\le2b$ and $\operatorname{Im}g\ge\frac r{2b}$ with $b,r>0$. Then $|g|^2\int\operatorname{Im}g\,d\kappa\le\big(1+\frac{8b^3\varepsilon}r\big)\operatorname{Im}g$. -/)
  (proof := /-- By \cref{lem:qve-perturbed-im} the left side is at most $\operatorname{Im}g+|g|^2\varepsilon$. -/)
  (latexEnv := "lemma")]
private theorem IsPerturbedSolution.superharmonic_below {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} [IsFiniteKernel κ] {a : X → ℝ} {w : ℂ} {g : X → ℂ} {b r ε : ℝ}
    (hg : IsPerturbedSolution κ a w 0 g) (hb : 0 < b) (hr : 0 < r) (hε : 0 ≤ ε) (hw : -ε ≤ w.im)
    {x : X} (h₁ : ‖g x‖ ≤ 2 * b) (h₂ : (2 * b)⁻¹ * r ≤ (g x).im) :
    ‖g x‖ ^ 2 * ∫ y, (g y).im ∂κ x ≤ (1 + 8 * b ^ 3 * ε / r) * (g x).im := by
  have e := hg.im_eq x
  rw [Pi.zero_apply, Complex.zero_im, add_zero] at e
  have e₁ : ‖g x‖ ^ 2 * -ε ≤ ‖g x‖ ^ 2 * w.im := by gcongr
  have e₂ : ‖g x‖ ^ 2 * ε ≤ (2 * b) ^ 2 * ε := by gcongr
  have e₃ : (2 * b) ^ 2 * ε ≤ 8 * b ^ 3 * ε / r * (g x).im := by
    calc (2 * b) ^ 2 * ε = 8 * b ^ 3 * ε / r * ((2 * b)⁻¹ * r) := by field_simp; ring
      _ ≤ _ := by gcongr
  linarith

/-- The error in the linear equation after division of the first function by `1 + δ`. -/
private theorem norm_div_scaled_sub_le {b δ E H : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) {g₁ g₂ h k : ℂ}
    (h₁ : (2 * b)⁻¹ ≤ ‖g₁‖) (h₂ : (2 * b)⁻¹ ≤ ‖g₂‖) (hH : ‖h‖ ≤ H) (he : ‖h / (g₁ * g₂) - k‖ ≤ E) :
    ‖h / (((1 + δ)⁻¹ : ℝ) * g₁ * g₂) - k‖ ≤ E + δ * (4 * b ^ 2 * H) := by
  have n₁ : g₁ ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h₁)
  have n₂ : g₂ ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h₂)
  have hH0 : 0 ≤ H := (norm_nonneg _).trans hH
  have e : h / (((1 + δ)⁻¹ : ℝ) * g₁ * g₂) = h / (g₁ * g₂) + δ * (h / (g₁ * g₂)) := by
    have e₂ : (1 + δ : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < 1 + δ by positivity).ne'
    push_cast
    field_simp
  rw [e, add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add he ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ, norm_div, norm_mul]
  gcongr
  rw [div_le_iff₀ (mul_pos (norm_pos_iff.2 n₁) (norm_pos_iff.2 n₂))]
  calc ‖h‖ ≤ H := hH
    _ = 4 * b ^ 2 * H * ((2 * b)⁻¹ * (2 * b)⁻¹) := by field_simp; norm_num
    _ ≤ _ := by gcongr

/-- Division by `1 + δ` makes an almost superharmonic function superharmonic. -/
private theorem scaled_superharmonic {δ n I q : ℝ} (hδ : 0 ≤ δ) (hq : 0 ≤ q)
    (h : n ^ 2 * I ≤ (1 + δ) * q) :
    ((1 + δ)⁻¹ * n) ^ 2 * ((1 + δ)⁻¹ * I) ≤ (1 + δ)⁻¹ * q := by
  have h₁ : (1 + δ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  calc _ = (1 + δ)⁻¹ ^ 3 * (n ^ 2 * I) := by ring
    _ ≤ (1 + δ)⁻¹ ^ 3 * ((1 + δ) * q) := by gcongr
    _ = (1 + δ)⁻¹ ^ 2 * q := by field_simp
    _ ≤ (1 + δ)⁻¹ * q := by
      gcongr
      exact pow_le_of_le_one (by positivity) h₁ two_ne_zero

/-- Absorption of the error in the linear estimate. -/
private theorem le_of_le_div_mul_add {b C r δ E H : ℝ} (hb : 1 ≤ b) (hC : 1 ≤ C) (hr : 0 < r)
    (hE : 0 ≤ E) (hH : 0 ≤ H) (hδ : 128 * (C * b ^ 6) * δ ≤ r ^ 2)
    (h : H ≤ C / ((4 * b ^ 2)⁻¹ * r) ^ 2 * (E + δ * (4 * b ^ 2 * H))) :
    H ≤ 128 * (C * b ^ 6) / r ^ 2 * E := by
  have hb0 : 0 < b := by linarith
  have e : C / ((4 * b ^ 2)⁻¹ * r) ^ 2 * (E + δ * (4 * b ^ 2 * H)) =
      16 * C * b ^ 4 / r ^ 2 * E + 64 * (C * b ^ 6) * δ / r ^ 2 * H := by field_simp; ring
  have e₁ : 64 * (C * b ^ 6) * δ / r ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have e₂ := mul_le_mul_of_nonneg_right e₁ hH
  have e₃ : 16 * C * b ^ 4 / r ^ 2 * E ≤ 128 * (C * b ^ 6) / r ^ 2 * E / 2 := by
    have : b ^ 4 ≤ b ^ 6 := pow_le_pow_right₀ hb (by norm_num)
    calc _ ≤ 64 * C * b ^ 6 / r ^ 2 * E := by gcongr; norm_num
      _ = _ := by ring
  rw [e] at h
  linarith

/-- The linear estimate for a pair of almost superharmonic functions. It follows from the case in which
the first function is superharmonic, applied to `g₁ / (1 + δ)`. -/
@[blueprint "lem:pair-both-almost"
  (title := /-- Linear estimate for two almost superharmonic functions -/)
  (statement := /-- For all $M,\rho,L$ and $b\ge1$ there is $C\ge1$ with the following property. Let $S$ be a profile with bound $M$, \cref{def:qve-profile}, whose kernel $\kappa$ is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}. Let $0<r\le b^2$, $\delta\ge0$ and let $g_1,g_2$ be measurable with $\frac1{2b}\le|g_i|\le2b$, $\operatorname{Im}g_i\ge\frac r{2b}$ and $|g_i|^2\int\operatorname{Im}g_i\,d\kappa\le(1+\delta)\operatorname{Im}g_i$. If $C\delta\le r^2$, $h\in\mathcal B(X)$, \cref{def:bounded-measurable}, and $\big|\frac h{g_1g_2}-\int h\,d\kappa\big|\le E$, then $\|h\|\le Cr^{-2}E$. -/)
  (proof := /-- Let $C_2$ be the constant of \cref{prop:qve-linear-estimate} for $P=2b$, $q=\frac1{8b^2}$. Apply the proposition to $\frac{g_1}{1+\delta}$ and $g_2$ with $s=\frac r{4b^2}$. The error is $E+\delta\big|\frac h{g_1g_2}\big|\le E+4b^2\delta\|h\|$, and $16C_2b^4r^{-2}\cdot4b^2\delta\le\frac12$ if $C\ge128C_2b^6$. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_norm_le_of_pair (M : ℝ≥0) (ρ : ℝ≥0∞) (L : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ}, IsProfile π S M → (profileKernel π S).IsUniformlyPrimitive π ρ L →
      ∀ {g₁ g₂ : X → ℂ} {r δ E : ℝ}, Measurable g₁ → Measurable g₂ → 0 < r → 0 ≤ δ →
      C * δ ≤ r ^ 2 → r ≤ b ^ 2 →
      (∀ x, (2 * b)⁻¹ ≤ ‖g₁ x‖ ∧ ‖g₁ x‖ ≤ 2 * b ∧ (2 * b)⁻¹ * r ≤ (g₁ x).im) →
      (∀ x, (2 * b)⁻¹ ≤ ‖g₂ x‖ ∧ ‖g₂ x‖ ≤ 2 * b ∧ (2 * b)⁻¹ * r ≤ (g₂ x).im) →
      (∀ x, ‖g₁ x‖ ^ 2 * ∫ y, (g₁ y).im ∂profileKernel π S x ≤ (1 + δ) * (g₁ x).im) →
      (∀ x, ‖g₂ x‖ ^ 2 * ∫ y, (g₂ y).im ∂profileKernel π S x ≤ (1 + δ) * (g₂ x).im) →
      ∀ h : BoundedMeasurable X, 0 ≤ E →
        (∀ x, ‖h x / (g₁ x * g₂ x) - ∫ y, h y ∂profileKernel π S x‖ ≤ E) →
        ‖h‖ ≤ C / r ^ 2 * E := by
  have hb0 : 0 < b := by linarith
  obtain ⟨C₂, hC₂, hmain⟩ := exists_forall_norm_le_of_div_sub_eq.{u} M ⟨2 * b, by positivity⟩
    (q := (8 * b ^ 2)⁻¹) (by positivity) ρ L
  have h1b (k : ℕ) : 1 ≤ b ^ k := one_le_pow₀ hb
  have hC1 : 1 ≤ C₂ * b ^ 6 := one_le_mul_of_one_le_of_one_le hC₂ (h1b 6)
  refine ⟨128 * (C₂ * b ^ 6), by linarith, ?_⟩
  intro X _ π _ S hS hp g₁ g₂ r δ E hg₁ hg₂ hr hδ hCδ hrb b₁ b₂ hκ₁ hκ₂ h hE he
  have ht0 : 0 < (1 + δ)⁻¹ := by positivity
  have hδ1 : δ ≤ 1 := by
    have e₁ : r ^ 2 ≤ b ^ 4 := (pow_le_pow_left₀ hr.le hrb 2).trans_eq (by ring)
    have e₂ : b ^ 4 ≤ C₂ * b ^ 6 :=
      (pow_le_pow_right₀ hb (by norm_num)).trans (le_mul_of_one_le_left (by positivity) hC₂)
    by_contra hc
    nlinarith
  have ht2 : 2⁻¹ ≤ (1 + δ)⁻¹ := inv_anti₀ (by positivity) (by linarith)
  have ht1 : (1 + δ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set t : ℝ := (1 + δ)⁻¹ with ht
  have htδ : t * (1 + δ) = 1 := inv_mul_cancel₀ (by positivity)
  have him (x) : ((t : ℂ) * g₁ x).im = t * (g₁ x).im := Complex.im_ofReal_mul _ _
  have hnt (x) : ‖(t : ℂ) * g₁ x‖ = t * ‖g₁ x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have key (x) : ‖h x‖ ≤ C₂ / ((4 * b ^ 2)⁻¹ * r) ^ 2 * (E + δ * (4 * b ^ 2 * ‖h‖)) := by
    refine hmain hS hp (g₁ := fun x ↦ t * g₁ x) (g₂ := g₂) (p := ⟨2 * b, by positivity⟩) (δ := δ)
      (measurable_const.mul hg₁) hg₂ h.measurable ⟨2 * b, fun x ↦ ⟨?_, (b₂ x).2.1⟩⟩
      ⟨‖h‖, h.norm_apply_le⟩ (fun x ↦ ?_)
      (fun x ↦ lt_of_lt_of_le (by positivity) (b₂ x).2.2) (show (0 : ℝ) < 2 * b by positivity)
      le_rfl (fun x ↦ ?_) (fun x ↦ ?_) hδ (by positivity) ?_ (fun x ↦ ?_) hκ₂ (fun x ↦ ?_)
      (fun x ↦ ?_) x
    · rw [hnt]; exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans (b₁ x).2.1
    · rw [him]; exact mul_pos ht0 (lt_of_lt_of_le (by positivity) (b₁ x).2.2)
    · rw [hnt]
      change ((8 * b ^ 2)⁻¹ * (2 * b)) ^ 2 ≤ _
      calc _ = 2⁻¹ * (2 * b)⁻¹ * (2 * b)⁻¹ * 2⁻¹ := by field_simp; norm_num
        _ ≤ 2⁻¹ * (2 * b)⁻¹ * (2 * b)⁻¹ := mul_le_of_le_one_right (by positivity) (by norm_num)
        _ ≤ _ := by gcongr; exacts [(b₁ x).1, (b₂ x).1]
    · rw [hnt]
      change _ ≤ (2 * b) ^ 2
      calc _ ≤ 1 * (2 * b) * (2 * b) := by gcongr; exacts [(b₁ x).2.1, (b₂ x).2.1]
        _ = _ := by ring
    · have e : ((4 * b ^ 2)⁻¹ * r) ^ 2 = r ^ 2 / (16 * b ^ 4) := by field_simp; norm_num
      rw [e, le_div_iff₀ (by positivity)]
      refine le_trans ?_ hCδ
      have e₂ : b ^ 4 ≤ b ^ 6 := pow_le_pow_right₀ hb (by norm_num)
      calc C₂ * δ * (16 * b ^ 4) ≤ C₂ * δ * (128 * b ^ 6) := by gcongr; norm_num
        _ = _ := by ring
    · simp only [him, integral_const_mul]
      rw [hnt]
      exact scaled_superharmonic hδ (le_trans (by positivity) (b₁ x).2.2) (hκ₁ x)
    · refine le_trans ?_ (le_add_of_nonneg_left (div_nonneg ?_ (norm_nonneg _)))
      · rw [le_div_iff₀ (lt_of_lt_of_le (by positivity) (b₂ x).1)]
        calc (4 * b ^ 2)⁻¹ * r * ‖g₂ x‖ ≤ (4 * b ^ 2)⁻¹ * r * (2 * b) := by
              gcongr; exact (b₂ x).2.1
          _ = (2 * b)⁻¹ * r := by field_simp; norm_num
          _ ≤ _ := (b₂ x).2.2
      · rw [him]; exact mul_nonneg ht0.le (le_trans (by positivity) (b₁ x).2.2)
    · exact norm_div_scaled_sub_le hb0 hδ (b₁ x).1 (b₂ x).1
        (h.norm_apply_le x) (he x)
  exact le_of_le_div_mul_add hb hC₂ hr hE (norm_nonneg h) hCδ
    (BoundedMeasurable.norm_le_of_forall_le (by positivity) key)

/-- **A priori estimate near a bounded solution.** Solutions `g₁`, `g₂` at points near `z`, not
necessarily in the upper half-plane, that are close to a bounded solution `m` at `z`. -/
@[blueprint "lem:qve-pair-near-solution"
  (title := /-- Linear estimate near a bounded solution -/)
  (statement := /-- For all $M,A,\Phi,\rho,L,R$ there are $c,\lambda>0$ and $K\ge1$ with the following property. Let $S$ be a profile with bound $M$, \cref{def:qve-profile}, whose kernel $\kappa$ is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, $|a|\le A$, $|z|\le R$, and let $m$ be a bounded solution at $z$ with bound $\Phi$, \cref{def:qve-bounded-solution}, and $r=\int\operatorname{Im}m\,d\pi>0$. For $i=1,2$ let $|w_i-z|\le cr^3$, and let $g_i$ solve the equation at $w_i$ with error zero, \cref{def:qve-perturbed}, with $|g_i-m|\le\lambda r$. Then $|g_1|\ge\frac1K$. If $h\in\mathcal B(X)$, \cref{def:bounded-measurable}, and $\big|\frac h{g_1g_2}-\int h\,d\kappa\big|\le E$, then $\|h\|\le Kr^{-2}E$. -/)
  (proof := /-- By \cref{prop:qve-bounds} there is $b\ge1$ with $\frac1b\le|m|\le b$ and $\operatorname{Im}m\ge\frac rb$. For $\lambda=\frac1{2b^3}$ the $g_i$ satisfy the same bounds with $2b$. By \cref{lem:qve-superharmonic-below-axis} with $\varepsilon=cr^3$ one can apply \cref{lem:pair-both-almost} with $\delta=8b^3cr^2$. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_pair_near_solution (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) (R : ℝ) :
    ∃ c lam K : ℝ, 0 < c ∧ 0 < lam ∧ 1 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z w₁ w₂ : ℂ} {m g₁ g₂ : X → ℂ},
      IsProfile π S M → (profileKernel π S).IsUniformlyPrimitive π ρ L → (∀ x, |a x| ≤ A) →
      ‖z‖ ≤ R → IsBoundedSolution (profileKernel π S) a Φ z m → 0 < ∫ y, (m y).im ∂π →
      ‖w₁ - z‖ ≤ c * (∫ y, (m y).im ∂π) ^ 3 → ‖w₂ - z‖ ≤ c * (∫ y, (m y).im ∂π) ^ 3 →
      IsPerturbedSolution (profileKernel π S) a w₁ 0 g₁ →
      IsPerturbedSolution (profileKernel π S) a w₂ 0 g₂ →
      (∀ x, ‖g₁ x - m x‖ ≤ lam * ∫ y, (m y).im ∂π) →
      (∀ x, ‖g₂ x - m x‖ ≤ lam * ∫ y, (m y).im ∂π) →
      (∀ x, K⁻¹ ≤ ‖g₁ x‖) ∧ ∀ (h : BoundedMeasurable X) (E : ℝ), 0 ≤ E →
        (∀ x, ‖h x / (g₁ x * g₂ x) - ∫ y, h y ∂profileKernel π S x‖ ≤ E) →
        ‖h‖ ≤ K / (∫ y, (m y).im ∂π) ^ 2 * E := by
  obtain ⟨C, hC, hbd⟩ := exists_forall_isBoundedSolution_bounds.{u} M A Φ ρ L
  set b := C * (1 + |R|)
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le hC (by linarith [abs_nonneg R])
  have hb0 : 0 < b := by linarith
  have hCb : C ≤ b := le_mul_of_one_le_right (by linarith) (by linarith [abs_nonneg R])
  obtain ⟨K, hK, hpair⟩ := exists_forall_norm_le_of_pair.{u} M ρ L hb
  refine ⟨(8 * b ^ 3 * K)⁻¹, (2 * b ^ 3)⁻¹, 2 * b * K, by positivity, by positivity,
    one_le_mul_of_one_le_of_one_le (by linarith) hK, ?_⟩
  intro X _ π _ S a z w₁ w₂ m g₁ g₂ hS hp ha hz hm hr hw₁ hw₂ hg₁ hg₂ hd₁ hd₂
  have := hS.isFiniteKernel
  set r := ∫ y, (m y).im ∂π
  have hzR : 1 + ‖z‖ ≤ 1 + |R| := by linarith [le_abs_self R]
  have B (x) : b⁻¹ ≤ ‖m x‖ ∧ ‖m x‖ ≤ b ∧ b⁻¹ * r ≤ (m x).im := by
    obtain ⟨e₁, e₂, e₃, -⟩ := hbd hS hp ha hm x
    refine ⟨?_, ?_, ?_⟩
    · rw [inv_le_iff_one_le_mul₀ hb0, mul_comm]
      refine e₁.trans ?_
      rw [← mul_assoc]
      gcongr
      exact mul_le_mul_of_nonneg_left hzR (by linarith)
    · exact ((le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg z])).trans e₂).trans
        hCb
    · rw [inv_mul_le_iff₀ hb0]
      exact e₃.trans (mul_le_mul_of_nonneg_right hCb (hm.im_nonneg x))
  have hb1 : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have hε : 0 ≤ (8 * b ^ 3 * K)⁻¹ * r ^ 3 := by positivity
  have im_ge {w : ℂ} (hw : ‖w - z‖ ≤ (8 * b ^ 3 * K)⁻¹ * r ^ 3) :
      -((8 * b ^ 3 * K)⁻¹ * r ^ 3) ≤ w.im := by
    have e₁ := (abs_le.1 ((Complex.abs_im_le_norm (w - z)).trans hw)).1
    rw [Complex.sub_im] at e₁
    linarith [hm.im_param_nonneg]
  have hδ : 8 * b ^ 3 * ((8 * b ^ 3 * K)⁻¹ * r ^ 3) / r = r ^ 2 / K := by field_simp
  have hrX (x : X) : r ≤ b ^ 2 := by
    have e₁ := (B x).2.2.trans ((Complex.im_le_norm _).trans (B x).2.1)
    rw [inv_mul_le_iff₀ hb0] at e₁
    exact e₁.trans_eq (sq b).symm
  have s₁ (x) := size_of_norm_sub_le hb hr (hrX x) (B x).1 (B x).2.1 (B x).2.2 (hd₁ x)
  have s₂ (x) := size_of_norm_sub_le hb hr (hrX x) (B x).1 (B x).2.1 (B x).2.2 (hd₂ x)
  refine ⟨fun x ↦ le_trans ?_ (s₁ x).1, fun h E hE he ↦ ?_⟩
  · exact inv_anti₀ (by positivity) (le_mul_of_one_le_right (by positivity) hK)
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact BoundedMeasurable.norm_le_of_forall_le (by positivity) fun x ↦ hX.elim x
  refine (hpair hS hp (δ := r ^ 2 / K) hg₁.measurable hg₂.measurable hr (by positivity)
    (by field_simp; rfl) (hrX x₀) s₁ s₂ (fun x ↦ ?_) (fun x ↦ ?_) h hE he).trans ?_
  · rw [← hδ]
    exact hg₁.superharmonic_below hb0 hr hε (im_ge hw₁) (s₁ x).2.1 (s₁ x).2.2
  · rw [← hδ]
    exact hg₂.superharmonic_below hb0 hr hε (im_ge hw₂) (s₂ x).2.1 (s₂ x).2.2
  · gcongr
    exact le_mul_of_one_le_left (by linarith) (by linarith)

/-! ### The equation in the algebra of bounded measurable functions -/

section Equation

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ}
  {M : ℝ≥0} {a : X → ℝ}

/-- The kernel of a profile acts on bounded measurable functions as a bounded operator. -/
@[blueprint "lem:profile-kernel-operator"
  (title := /-- The kernel as a bounded operator -/)
  (statement := /-- Let $S$ be a profile with bound $M$ and kernel $\kappa$ on a probability space, \cref{def:qve-profile}. There is a bounded linear operator $T$ on $\mathcal B(X)$, \cref{def:bounded-measurable}, with $(Th)_x=\int h\,d\kappa_x$ and $\|Th\|\le M\|h\|$. -/)
  (proof := /-- This is the map of \cref{def:integral-transform-linear-map}, bounded by \cref{lem:profile-kernel-bounded}. -/)
  (latexEnv := "lemma")]
theorem IsProfile.exists_continuousLinearMap_integral (hS : IsProfile π S M) :
    ∃ T : BoundedMeasurable X →L[ℂ] BoundedMeasurable X,
      (∀ h x, T h x = ∫ y, h y ∂profileKernel π S x) ∧ ∀ h, ‖T h‖ ≤ M * ‖h‖ := by
  have hT (h : BoundedMeasurable X) (x : X) :
      integralTransformLinearMap hS.toHasL2Rows h x = ∫ y, h y ∂profileKernel π S x :=
    (integralTransformLinearMap_apply _ _ _).trans (hS.integral_profileKernel x _).symm
  have hle (h : BoundedMeasurable X) : ‖integralTransformLinearMap hS.toHasL2Rows h‖ ≤ M * ‖h‖ :=
    BoundedMeasurable.norm_le_of_forall_le (by positivity) fun x ↦
      ((congrArg norm (hT h x)).trans_le (hS.norm_integral_profileKernel_le
        h.norm_apply_le x)).trans_eq (mul_comm _ _)
  exact ⟨(integralTransformLinearMap hS.toHasL2Rows).mkContinuous M hle, hT, hle⟩

/-- The equation as the zero set of a smooth map, with its derivative in the second variable. -/
@[blueprint "lem:qve-smooth-map"
  (title := /-- The equation as a smooth map -/)
  (statement := /-- Let $S$ be a profile, \cref{def:qve-profile}, with kernel $\kappa$, and let $a$ be bounded and measurable. The map $F(w,g)=g\,(w+a+\kappa g)+1$ from $\mathbb C\times\mathcal B(X)$ to $\mathcal B(X)$, \cref{def:bounded-measurable}, is continuously differentiable over $\mathbb C$. Its zeros are the pairs for which $g$ solves the equation at $w$ with error zero, \cref{def:qve-perturbed}, and $\partial_gF(w,g)h=h\,(w+a+\kappa g)+g\,\kappa h$. -/)
  (proof := /-- $F$ is a polynomial of degree two in bounded linear maps, \cref{lem:profile-kernel-operator,lem:to-bounded-real}. If $F(w,g)=0$ then $g$ has no zeros. -/)
  (latexEnv := "lemma")]
private theorem exists_equation_map (hS : IsProfile π S M) (ham : Measurable a) {A : ℝ}
    (ha : ∀ x, |a x| ≤ A) :
    ∃ F : ℂ × BoundedMeasurable X → BoundedMeasurable X, ContDiff ℂ 1 F ∧
      (∀ w g, F (w, g) = 0 ↔ IsPerturbedSolution (profileKernel π S) a w 0 g) ∧
      ∀ w g h x, fderiv ℂ F (w, g) (0, h) x =
        h x * (w + a x + ∫ y, g y ∂profileKernel π S x) + g x * ∫ y, h y ∂profileKernel π S x := by
  obtain ⟨T, hTx, -⟩ := hS.exists_continuousLinearMap_integral
  let α : BoundedMeasurable X := toBounded fun x ↦ (a x : ℂ)
  have hα : ∀ x, α x = a x := (toBounded_real ham ha).1
  let N : ℂ × BoundedMeasurable X →L[ℂ] BoundedMeasurable X :=
    (ContinuousLinearMap.fst ℂ ℂ (BoundedMeasurable X)).smulRight 1 +
      T ∘L .snd ℂ ℂ (BoundedMeasurable X)
  have hN (w : ℂ) (g : BoundedMeasurable X) (x : X) :
      N (w, g) x = w + ∫ y, g y ∂profileKernel π S x := by
    change (w • (1 : BoundedMeasurable X) + T g) x = _
    simp [hTx, mul_one]
  have e0 (x : X) : (0 : BoundedMeasurable X) x = 0 := rfl
  refine ⟨fun p ↦ p.2 * (N p + α) + 1,
    (contDiff_snd.mul (N.contDiff.add contDiff_const)).add contDiff_const, fun w g ↦ ⟨fun h ↦ ?_,
      fun h ↦ ?_⟩, fun w g h x ↦ ?_⟩
  · have e (x : X) : g x * (w + a x + ∫ y, g y ∂profileKernel π S x) = -1 := by
      rw [← add_eq_zero_iff_eq_neg]
      simpa [hN, hα, e0, add_right_comm w] using congrArg (fun u : BoundedMeasurable X ↦ u x) h
    have hne (x : X) : g x ≠ 0 := fun h0 ↦ by simpa [h0] using e x
    refine ⟨g.measurable, ⟨‖g‖, g.norm_apply_le⟩, hne, fun x ↦ ?_⟩
    have e₁ := e x
    have e₂ := hne x
    rw [Pi.zero_apply, add_zero]
    field_simp
    linear_combination -e₁
  · ext x
    have hx := h.ne_zero x
    have eq := h.neg_inv_eq x
    rw [Pi.zero_apply, add_zero] at eq
    simp [hN, hα, e0, add_right_comm w, ← eq, hx]
  · have h₁ : HasFDerivAt (fun p : ℂ × BoundedMeasurable X ↦ p.2 * (N p + α) + 1) _ (w, g) :=
      ((hasFDerivAt_snd (𝕜 := ℂ) (p := (w, g))).mul
        ((N.hasFDerivAt (x := (w, g))).add_const α)).add_const (1 : BoundedMeasurable X)
    refine (congrArg (fun T : ℂ × BoundedMeasurable X →L[ℂ] BoundedMeasurable X ↦ T (0, h) x)
      h₁.fderiv).trans ?_
    change (g * N (0, h) + (N (w, g) + α) * h) x = _
    simp [hN, hα]
    ring

variable {κ : Kernel X X} {w w₁ w₂ : ℂ}

/-- The difference of two solutions, if the linear equation for the pair is stable with constant `Q`. -/
private theorem norm_sub_le_of_linear_estimate [IsFiniteKernel κ] {g₁ g₂ : X → ℂ} {Q : ℝ}
    (e₁ : IsPerturbedSolution κ a w₁ 0 g₁) (e₂ : IsPerturbedSolution κ a w₂ 0 g₂)
    (hQ : ∀ (h : BoundedMeasurable X) (E : ℝ), 0 ≤ E →
      (∀ x, ‖h x / (g₁ x * g₂ x) - ∫ y, h y ∂κ x‖ ≤ E) → ‖h‖ ≤ Q * E) (x : X) :
    ‖g₂ x - g₁ x‖ ≤ Q * ‖w₂ - w₁‖ := by
  obtain ⟨B₁, hB₁⟩ := e₁.bounded
  obtain ⟨B₂, hB₂⟩ := e₂.bounded
  let u := BoundedMeasurable.ofFunction (g₂ - g₁) (e₂.measurable.sub e₁.measurable)
    ⟨B₂ + B₁, fun x ↦ norm_sub_le_of_le (hB₂ x) (hB₁ x)⟩
  refine (u.norm_apply_le x).trans (hQ u _ (norm_nonneg _) fun y ↦ ?_)
  simp [u, BoundedMeasurable.ofFunction, e₁.sub_div_sub_eq e₂]

/-- The lower bound for the derivative of the equation at a solution. -/
private theorem norm_le_of_linear_estimate {g h u : BoundedMeasurable X} {Q K : ℝ} (hK : 0 < K)
    (e : IsPerturbedSolution κ a w 0 g) (hg : ∀ x, K⁻¹ ≤ ‖g x‖)
    (hu : ∀ x, u x = h x * (w + a x + ∫ y, g y ∂κ x) + g x * ∫ y, h y ∂κ x)
    (hQ : ∀ E : ℝ, 0 ≤ E → (∀ x, ‖h x / (g x * g x) - ∫ y, h y ∂κ x‖ ≤ E) → ‖h‖ ≤ Q * E) :
    ‖h‖ ≤ Q * K * ‖u‖ := by
  rw [mul_assoc]
  refine hQ _ (by positivity) fun x ↦ ?_
  have e₂ := e.neg_inv_eq x
  have e₃ := e.ne_zero x
  rw [Pi.zero_apply, add_zero] at e₂
  have e₄ : h x / (g x * g x) - ∫ y, h y ∂κ x = -(g x)⁻¹ * u x := by
    rw [hu, ← e₂]; field_simp; ring
  rw [e₄, norm_mul, norm_neg, norm_inv]
  gcongr
  · exact inv_le_of_inv_le₀ hK (hg x)
  · exact BoundedMeasurable.norm_apply_le _ x

/-- A solution of the linearised equation gives a preimage under the derivative of the equation. -/
private theorem exists_linearised_eq {m : X → ℂ} (e : IsPerturbedSolution κ a w 0 m)
    (y : BoundedMeasurable X) (hy : ∃ h : X → ℂ, (Measurable h ∧ ∃ B, ∀ x, ‖h x‖ ≤ B) ∧
      ∀ x, h x - m x ^ 2 * ∫ y, h y ∂κ x = -(m x * y x)) :
    ∃ h : BoundedMeasurable X,
      ∀ x, h x * (w + a x + ∫ y, m y ∂κ x) + m x * ∫ y, h y ∂κ x = y x := by
  obtain ⟨h, ⟨hh, hb⟩, he⟩ := hy
  refine ⟨.ofFunction h hh hb, fun x ↦ ?_⟩
  have hx := e.ne_zero x
  have eq := e.neg_inv_eq x
  rw [Pi.zero_apply, add_zero] at eq
  change h x * _ + m x * (∫ y, h y ∂κ x) = _
  rw [← eq]
  field_simp
  linear_combination -(he x)

/-- The continuation on a disc, from the linear estimate for pairs of solutions. -/
@[blueprint "lem:qve-continuation-disc"
  (title := /-- Continuation on a disc -/)
  (statement := /-- Let $S$ be a profile, \cref{def:qve-profile}, with kernel $\kappa$, let $a$ be bounded and measurable, and let $m\in\mathcal B(X)$, \cref{def:bounded-measurable}, solve the equation at $z$ with error zero, \cref{def:qve-perturbed}. Let $s>0$, $Q\ge0$, $K\ge1$ and let $D$ be a disc around $z$ with $Q|w-z|<s$ on $D$. For all solutions $g_1,g_2$ with error zero at points of $D$ and $|g_i-m|\le s$ let $|g_1|\ge\frac1K$, and let $\big|\frac h{g_1g_2}-\kappa h\big|\le E$ imply $\|h\|\le QE$ for $h\in\mathcal B(X)$. Let the equation $h-m^2\kappa h=-my$ have a solution $h\in\mathcal B(X)$ for every $y\in\mathcal B(X)$. There is a holomorphic $G\colon D\to\mathcal B(X)$ such that $G(w)$ solves the equation at $w$ with error zero and $|G(w)-m|\le Q|w-z|$, and every solution $g$ at $w\in D$ with error zero and $|g-m|\le s$ is equal to $G(w)$. -/)
  (proof := /-- Apply \cref{thm:implicit-continuation} to the map $F$ of \cref{lem:qve-smooth-map}, with $\varrho=s$. If $g_1,g_2$ are solutions at $w_1,w_2$, then $h=g_2-g_1$ satisfies $\frac h{g_1g_2}-\kappa h=w_2-w_1$ by \cref{lem:qve-difference}, so $\|g_2-g_1\|\le Q|w_2-w_1|$. At a zero, $\partial_gF(w,g)h=-g\big(\frac h{g^2}-\kappa h\big)$, so $\|h\|\le QK\|\partial_gF(w,g)h\|$. Use \cref{def:bounded-measurable-mk} to regard pointwise solutions as elements of the algebra. The last assumption shows that $\partial_gF(z,m)$ is surjective. -/)
  (latexEnv := "lemma")]
private theorem exists_continuation_on_ball (hS : IsProfile π S M) (ham : Measurable a) {A : ℝ}
    (ha : ∀ x, |a x| ≤ A) {z : ℂ} {m : BoundedMeasurable X}
    (hm : IsPerturbedSolution (profileKernel π S) a z 0 m) {R s Q K : ℝ} (hR : 0 < R) (hs : 0 < s)
    (hQ : 0 ≤ Q) (hK : 1 ≤ K) (hD : ∀ w ∈ Metric.ball z R, Q * ‖w - z‖ < s)
    (hpair : ∀ w₁ ∈ Metric.ball z R, ∀ w₂ ∈ Metric.ball z R, ∀ g₁ g₂ : X → ℂ,
      IsPerturbedSolution (profileKernel π S) a w₁ 0 g₁ →
      IsPerturbedSolution (profileKernel π S) a w₂ 0 g₂ →
      (∀ x, ‖g₁ x - m x‖ ≤ s) → (∀ x, ‖g₂ x - m x‖ ≤ s) →
      (∀ x, K⁻¹ ≤ ‖g₁ x‖) ∧ ∀ (h : BoundedMeasurable X) (E : ℝ), 0 ≤ E →
        (∀ x, ‖h x / (g₁ x * g₂ x) - ∫ y, h y ∂profileKernel π S x‖ ≤ E) → ‖h‖ ≤ Q * E)
    (hinv : ∀ y : BoundedMeasurable X, ∃ h : X → ℂ, (Measurable h ∧ ∃ B, ∀ x, ‖h x‖ ≤ B) ∧
      ∀ x, h x - m x ^ 2 * ∫ y, h y ∂profileKernel π S x = -(m x * y x)) :
    ∃ G : ℂ → BoundedMeasurable X, DifferentiableOn ℂ G (Metric.ball z R) ∧
      ∀ w ∈ Metric.ball z R, IsPerturbedSolution (profileKernel π S) a w 0 (G w) ∧
        (∀ x, ‖G w x - m x‖ ≤ Q * ‖w - z‖) ∧
        ∀ g : X → ℂ, IsPerturbedSolution (profileKernel π S) a w 0 g →
          (∀ x, ‖g x - m x‖ ≤ s) → g = G w := by
  have := hS.isFiniteKernel
  have hK0 : 0 < K := by linarith
  have hzD : z ∈ Metric.ball z R := Metric.mem_ball_self hR
  have hmm (x : X) : ‖m x - m x‖ ≤ s := by rw [sub_self, norm_zero]; exact hs.le
  obtain ⟨F, hF, hF0, hF'⟩ := exists_equation_map hS ham ha
  have near {g : BoundedMeasurable X} (h : ‖g - m‖ ≤ s) (x : X) : ‖g x - m x‖ ≤ s :=
    (BoundedMeasurable.norm_apply_le (g - m) x).trans h
  have hlin {w : ℂ} (hw : w ∈ Metric.ball z R) {g : BoundedMeasurable X} (h0 : F (w, g) = 0)
      (hg : ‖g - m‖ ≤ s) (h : BoundedMeasurable X) :
      ‖h‖ ≤ Q * K * ‖fderiv ℂ F (w, g) (0, h)‖ := by
    have e₁ := (hF0 w g).1 h0
    obtain ⟨p₁, p₂⟩ := hpair w hw w hw g g e₁ e₁ (near hg) (near hg)
    exact norm_le_of_linear_estimate hK0 e₁ p₁ (hF' w g h) (p₂ h)
  have hz0 : F (z, m) = 0 := (hF0 _ _).2 hm
  have hbij : Function.Bijective fun h ↦ fderiv ℂ F (z, m) (0, h) := by
    refine ⟨fun h h' hh ↦ ?_, fun y ↦ ?_⟩
    · have e₁ := hlin hzD hz0 (by rw [sub_self, norm_zero]; exact hs.le) (h - h')
      have e₂ : fderiv ℂ F (z, m) (0, h - h') = 0 := by
        have e₃ : ((0, h - h') : ℂ × BoundedMeasurable X) = (0, h) - (0, h') := by simp
        rw [e₃, ContinuousLinearMap.map_sub, sub_eq_zero]
        exact hh
      rwa [e₂, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at e₁
    · obtain ⟨h, hh⟩ := exists_linearised_eq hm y (hinv y)
      exact ⟨h, BoundedMeasurable.ext fun x ↦ (hF' z m h x).trans (hh x)⟩
  have hlip {w₁ w₂ : ℂ} (h₁ : w₁ ∈ Metric.ball z R) (h₂ : w₂ ∈ Metric.ball z R) {g₁ g₂ : X → ℂ}
      (e₁ : IsPerturbedSolution (profileKernel π S) a w₁ 0 g₁)
      (e₂ : IsPerturbedSolution (profileKernel π S) a w₂ 0 g₂)
      (d₁ : ∀ x, ‖g₁ x - m x‖ ≤ s) (d₂ : ∀ x, ‖g₂ x - m x‖ ≤ s) (x : X) :
      ‖g₂ x - g₁ x‖ ≤ Q * ‖w₂ - w₁‖ :=
    norm_sub_le_of_linear_estimate e₁ e₂ (hpair w₁ h₁ w₂ h₂ g₁ g₂ e₁ e₂ d₁ d₂).2 x
  obtain ⟨G, hG, hG'⟩ := exists_differentiableOn_implicit_of_forall_norm_le hF Metric.isOpen_ball
    (convex_ball z _).isPreconnected hzD hz0 hbij hs.le (K := Q * K)
    (fun w hw g h0 hg ↦ (BoundedMeasurable.norm_le_of_forall_le (by positivity)
      (hlip hzD hw hm ((hF0 _ _).1 h0) hmm (near hg))).trans_lt (hD w hw))
    (fun w hw w' hw' g g' h0 h0' hg hg' ↦ (BoundedMeasurable.norm_le_of_forall_le (by positivity)
      (hlip hw' hw ((hF0 _ _).1 h0') ((hF0 _ _).1 h0) (near hg') (near hg))).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hQ hK) (norm_nonneg _)))
    fun w hw g h0 hg h ↦ hlin hw h0 hg h
  refine ⟨G, hG, fun w hw ↦ ?_⟩
  obtain ⟨e₁, e₂⟩ := hG' w hw
  have e₃ := (hF0 _ _).1 e₁
  refine ⟨e₃, hlip hzD hw hm e₃ hmm (near e₂.le), fun g hg hgm ↦ funext fun x ↦ ?_⟩
  have := hlip hw hw e₃ hg (near e₂.le) hgm x
  rwa [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at this

end Equation

/-- **Holomorphic continuation of a bounded solution.** Let `m` be a bounded solution at the point `z` of
the closed upper half-plane, and let the average `r` of its imaginary part be positive. On the disc of
radius `c r ^ 3` around `z`, which contains points of the lower half-plane if `z` is real, there is a
holomorphic family `G w` of solutions with `‖G w - m‖ ≤ C r ^ (-2) |w - z|`. It is the only family of
solutions at distance at most `λ r` from `m`. The constants do not depend on `m` and `z`, except for the
bounds `Φ` and `R`. -/
@[blueprint "thm:qve-holomorphic-continuation"
  (title := /-- Holomorphic continuation through the real axis -/)
  (statement := /-- For all $M,A,\Phi,\rho,L,R$ there are $c,\lambda>0$ and $C\ge1$ with the following property. Let $S$ be a profile with bound $M$, \cref{def:qve-profile}, whose kernel is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, $a$ measurable with $|a|\le A$, $\operatorname{Im}z\ge0$, $|z|\le R$, and let $m$ be a bounded solution at $z$ with bound $\Phi$, \cref{def:qve-bounded-solution}, with $r=\int\operatorname{Im}m\,d\pi>0$. There is a holomorphic map $G$ from the disc $\{|w-z|<cr^3\}$ to $\mathcal B(X)$, \cref{def:bounded-measurable}, such that $G(w)$ solves the equation at $w$ with error zero, \cref{def:qve-perturbed}, and $|G(w)-m|\le Cr^{-2}|w-z|$. Every solution $g$ of the equation at a point $w$ of the disc with error zero and $|g-m|\le\lambda r$ is equal to $G(w)$. -/)
  (proof := /-- Let $c,\lambda,K$ be the constants of \cref{lem:qve-pair-near-solution}. Apply \cref{lem:qve-continuation-disc} with $s=\lambda r$ and $Q=Kr^{-2}$ to the disc of radius $\min\{c,\frac\lambda{2K}\}r^3$, on which $Q|w-z|\le\frac12\lambda r$. The linear equation is solvable by \cref{thm:qve-linearised-sup}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_holomorphic_continuation (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) (R : ℝ) :
    ∃ c lam C : ℝ, 0 < c ∧ 0 < lam ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ},
      IsProfile π S M → (profileKernel π S).IsUniformlyPrimitive π ρ L → Measurable a →
      (∀ x, |a x| ≤ A) → ‖z‖ ≤ R → IsBoundedSolution (profileKernel π S) a Φ z m →
      0 < ∫ y, (m y).im ∂π →
      ∃ G : ℂ → BoundedMeasurable X,
        DifferentiableOn ℂ G (Metric.ball z (c * (∫ y, (m y).im ∂π) ^ 3)) ∧
        ∀ w ∈ Metric.ball z (c * (∫ y, (m y).im ∂π) ^ 3),
          IsPerturbedSolution (profileKernel π S) a w 0 (G w) ∧
          (∀ x, ‖G w x - m x‖ ≤ C / (∫ y, (m y).im ∂π) ^ 2 * ‖w - z‖) ∧
          ∀ g : X → ℂ, IsPerturbedSolution (profileKernel π S) a w 0 g →
            (∀ x, ‖g x - m x‖ ≤ lam * ∫ y, (m y).im ∂π) → g = G w := by
  obtain ⟨c, lam, K, hc, hlam, hK, hpair⟩ :=
    exists_forall_pair_near_solution.{u} M A Φ ρ L R
  obtain ⟨C, -, hinv⟩ := exists_forall_existsUnique_sub_sq_mul_eq.{u} M A Φ ρ L
  refine ⟨min c (lam / (2 * K)), lam, K, by positivity, hlam, hK, ?_⟩
  intro X _ π _ S a z m hS hp ham ha hz hm hr
  have := hS.isFiniteKernel
  set r := ∫ y, (m y).im ∂π
  set D := Metric.ball z (min c (lam / (2 * K)) * r ^ 3)
  have hDc {w : ℂ} (hw : w ∈ D) : ‖w - z‖ ≤ c * r ^ 3 := by
    refine (mem_ball_iff_norm.1 hw).le.trans ?_
    gcongr
    exact min_le_left _ _
  have hDl {w : ℂ} (hw : w ∈ D) : K / r ^ 2 * ‖w - z‖ < lam * r := by
    have e₁ : ‖w - z‖ ≤ lam / (2 * K) * r ^ 3 := (mem_ball_iff_norm.1 hw).le.trans (by
      gcongr; exact min_le_right _ _)
    calc _ ≤ K / r ^ 2 * (lam / (2 * K) * r ^ 3) := by gcongr
      _ = lam * r / 2 := by field_simp
      _ < _ := half_lt_self (by positivity)
  let m' := BoundedMeasurable.ofFunction m hm.measurable hm.bounded
  exact exists_continuation_on_ball hS ham ha (m := m') hm.toIsPerturbedSolution
    (by positivity) (by positivity) (by positivity) hK
    (fun w hw ↦ hDl hw) (fun w₁ h₁ w₂ h₂ g₁ g₂ e₁ e₂ d₁ d₂ ↦
      hpair hS hp ha hz hm hr (hDc h₁) (hDc h₂) e₁ e₂ d₁ d₂)
    fun y ↦ ((hinv hS hp ha hm hr).1 (fun x ↦ -(m' x * y x))
      (m'.measurable.mul y.measurable).neg ⟨Φ * ‖y‖, fun x ↦ by
        rw [norm_neg]
        exact norm_mul_le_of_le (hm.norm_le x) (y.norm_apply_le x)⟩).exists

/-- **Holomorphic continuation of the solution.** Suppose that the solution is bounded by `Φ` on the upper
half-plane, and let `z` be a point of the closed upper half-plane at which the average `q` of `Im m` is
positive. There is a holomorphic family `G` of solutions on the disc of radius `c q ^ 3` around `z` which is
equal to the solution at all points of the disc in the closed upper half-plane. -/
@[blueprint "thm:qve-solution-continuation"
  (title := /-- Holomorphic continuation of the solution -/)
  (statement := /-- For all $M,A,\Phi,\rho,L,R$ there are $c>0$ and $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $\operatorname{Im}z\ge0$, $|z|\le R$ and $q=\int\operatorname{Im}m_x(z)\,\pi(dx)>0$, where $m$ is the extension to the closed upper half-plane, \cref{def:qve-extended-solution}. There is a holomorphic map $G$ from the disc $\{|w-z|<cq^3\}$ to $\mathcal B(X)$, \cref{def:bounded-measurable}, such that $G(w)$ solves the equation at $w$ with error zero, \cref{def:qve-perturbed}, $|G(w)-m(z)|\le Cq^{-2}|w-z|$, and $G(w)=m(w)$ for all $w$ in the disc with $\operatorname{Im}w\ge0$. -/)
  (proof := /-- Apply \cref{thm:qve-holomorphic-continuation} to the bounded solution $m(z)$, \cref{thm:qve-extended-solves}. By \cref{thm:qve-extended-holder} $|m(w)-m(z)|\le H|w-z|^{1/3}\le\lambda q$ on the disc if $c\le(\lambda/(H+1))^3$, so $m(w)=G(w)$ by uniqueness. -/)
  (latexEnv := "theorem")]
theorem exists_forall_holomorphic_extendedSolution (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ)
    (R : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ},
      HasBoundedSolution π S a M A ρ L Φ → ∀ z : ℂ, 0 ≤ z.im →
      ‖z‖ ≤ R → 0 < ∫ x, (extendedSolution (profileKernel π S) a z x).im ∂π →
      ∃ G : ℂ → BoundedMeasurable X,
        DifferentiableOn ℂ G (Metric.ball z
          (c * (∫ x, (extendedSolution (profileKernel π S) a z x).im ∂π) ^ 3)) ∧
        ∀ w ∈ Metric.ball z (c * (∫ x, (extendedSolution (profileKernel π S) a z x).im ∂π) ^ 3),
          IsPerturbedSolution (profileKernel π S) a w 0 (G w) ∧
          (∀ x, ‖G w x - extendedSolution (profileKernel π S) a z x‖ ≤
            C / (∫ x, (extendedSolution (profileKernel π S) a z x).im ∂π) ^ 2 * ‖w - z‖) ∧
          (0 ≤ w.im → extendedSolution (profileKernel π S) a w = G w) := by
  obtain ⟨c, lam, C, hc, hlam, hC, h⟩ := exists_forall_holomorphic_continuation.{u} M A Φ ρ L R
  obtain ⟨H, hH⟩ := exists_forall_holderOnWith_extendedSolution.{u} M A Φ ρ L
  have hH0 : (0 : ℝ) < H + 1 := by positivity
  refine ⟨min c ((lam / (H + 1)) ^ 3), C, by positivity, hC, ?_⟩
  intro X _ π _ S a hQ z hz hzR hq
  have hm := isBoundedSolution_extendedSolution hQ trivial hz
  obtain ⟨G, hG, hG'⟩ := h hQ.isProfile hQ.isUniformlyPrimitive hQ.measurable hQ.abs_le hzR hm hq
  set q := ∫ x, (extendedSolution (profileKernel π S) a z x).im ∂π
  have hsub : Metric.ball z (min c ((lam / (H + 1)) ^ 3) * q ^ 3) ⊆ Metric.ball z (c * q ^ 3) :=
    Metric.ball_subset_ball (by gcongr; exact min_le_left _ _)
  refine ⟨G, hG.mono hsub, fun w hw ↦ ?_⟩
  obtain ⟨heq, hbound, huniq⟩ := hG' w (hsub hw)
  refine ⟨heq, hbound, fun hwi ↦ huniq _
    (isBoundedSolution_extendedSolution hQ trivial hwi).toIsPerturbedSolution fun x ↦ ?_⟩
  rw [← dist_eq_norm]
  refine ((hH hQ x).dist_le ⟨trivial, hwi⟩ ⟨trivial, hz⟩).trans ?_
  have h₁ : dist w z ≤ (lam / (H + 1) * q) ^ 3 := by
    refine (Metric.mem_ball.1 hw).le.trans ?_
    rw [mul_pow]; gcongr; exact min_le_right _ _
  have h₂ : dist w z ^ ((3⁻¹ : ℝ≥0) : ℝ) ≤ lam / (H + 1) * q := by
    refine (Real.rpow_le_rpow dist_nonneg h₁ (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  calc (H : ℝ) * dist w z ^ ((3⁻¹ : ℝ≥0) : ℝ) ≤ (H + 1) * (lam / (H + 1) * q) := by
        gcongr; linarith
    _ = lam * q := by field_simp

end QVE

end

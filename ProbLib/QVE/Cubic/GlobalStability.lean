/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import ProbLib.Analysis.BoundedMeasurable
public import ProbLib.QVE.Cubic.PointwiseStability
public import ProbLib.QVE.Cubic.VerticalLine

import Architect
import ProbLib.QVE.Cubic.DualOperator
import ProbLib.QVE.Cubic.Stability
import ProbLib.QVE.Cubic.SupportDistance

/-!
# Stability of the quadratic vector equation near small minima and edges

A sufficiently close approximate solution stays within a uniform error bound even at
an edge or a small minimum. The bound depends on the residual, two weighted averages
of it, the density at the real part of the parameter and the distance to the support.
At small average imaginary part we use the cubic equation. Elsewhere we invert the
linearised equation.

## Main statements

* `QVE.exists_forall_norm_sub_le_stabilityScale`: the stability estimate.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.12

## Tags

quadratic vector equation, cubic equation, stability, edge, cusp
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal

namespace QVE

universe u

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ}
  {M : ℝ≥0} {a : X → ℝ} {z : ℂ} {m : X → ℂ} {q P lam K Φ : ℝ}

/-! ### Points where the average of the imaginary part is small -/

/-- The linear coefficient of the cubic equation dominates the scales of the stability estimate. -/
private theorem scales_le {α β s B C : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hs : 0 ≤ s) (hsC : s ≤ C) (hB : 1 ≤ B) (hC : 1 ≤ C) (hq : 0 ≤ q) (hqB : q ≤ B * α)
    (hP : 0 ≤ P) (hPB : P ≤ B * (β + α ^ 2)) :
    (P + q) * (α + s) ≤ 8 * B ^ 2 * (1 + C) * (β + α * s + α ^ 2) ∧
      (P + q) ^ 2 ≤ 8 * B ^ 2 * (1 + C) * (β + α * s + α ^ 2) ∧
      P ≤ B ^ 2 * (β + α * s + α ^ 2) ∧ q ^ 2 ≤ B ^ 2 * (β + α * s + α ^ 2) ∧ P + q ≤ 3 * B := by
  have hB0 : 0 < B := by linarith
  have hB2 : B ≤ B ^ 2 := le_self_pow₀ hB two_ne_zero
  have hαs : 0 ≤ α * s := by positivity
  have hα2 : α ^ 2 ≤ α := pow_le_of_le_one hα hα1 two_ne_zero
  set A := β + α * s + α ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  have h₁ : P + q ≤ B * (β + 2 * α) := by nlinarith
  have h₂ : (β + 2 * α) * (α + s) ≤ 2 * (1 + C) * A := by
    have e₁ : β * (α + s) ≤ β * (1 + C) := by gcongr
    have e₂ : 0 ≤ C * (α * s + α ^ 2) := by positivity
    have e₃ : 0 ≤ β * (1 + C) := by positivity
    rw [hA]; nlinarith
  have h₃ : (β + 2 * α) ^ 2 ≤ 8 * A := by
    have e₁ : β ^ 2 ≤ β := pow_le_of_le_one hβ hβ1 two_ne_zero
    nlinarith [sq_nonneg (β - 2 * α)]
  refine ⟨?_, ?_, ?_, ?_, h₁.trans (by nlinarith)⟩
  · calc (P + q) * (α + s) ≤ B * (β + 2 * α) * (α + s) := by gcongr
      _ = B * ((β + 2 * α) * (α + s)) := by ring
      _ ≤ (4 * B ^ 2) * (2 * (1 + C) * A) := by gcongr; linarith [sq_nonneg B]
      _ = _ := by ring
  · calc (P + q) ^ 2 ≤ (B * (β + 2 * α)) ^ 2 := by gcongr
      _ = B ^ 2 * (β + 2 * α) ^ 2 := by ring
      _ ≤ B ^ 2 * (8 * A) := by gcongr
      _ = 8 * B ^ 2 * 1 * A := by ring
      _ ≤ _ := by gcongr; linarith
  · exact hPB.trans (mul_le_mul hB2 (by linarith) (by positivity) (by positivity))
  · calc q ^ 2 ≤ (B * α) ^ 2 := by gcongr
      _ = B ^ 2 * α ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith

/-- The three inequalities for `Θ + D ^ 2`, where `Θ` satisfies the cubic inequality. -/
private theorem cubic_bounds {θ D δ A Q K B : ℝ} (hθ : 0 ≤ θ) (hD : 0 ≤ D) (hD1 : D ≤ 1)
    (hDδ : D ^ 2 ≤ δ) (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hK : 1 ≤ K) (hB : 1 ≤ B)
    (h : θ ^ 3 + Q * θ ^ 2 + A * θ ≤ K * δ) :
    (∀ y, 0 ≤ y → y ≤ B * A → y ≤ B → (θ + D ^ 2) * y ≤ 8 * B * K * δ) ∧
      (θ + D ^ 2) ^ 3 ≤ 8 * B * K * δ := by
  have hδ : 0 ≤ δ := (sq_nonneg D).trans hDδ
  have h₁ : 0 ≤ Q * θ ^ 2 := by positivity
  have h₂ : 0 ≤ A * θ := by positivity
  have h₃ : 0 ≤ θ ^ 3 := by positivity
  have hKδ : δ ≤ K * δ := le_mul_of_one_le_left hδ hK
  have hBK : K * δ ≤ B * (K * δ) := le_mul_of_one_le_left (by positivity) hB
  refine ⟨fun y hy h₄ h₅ ↦ ?_, ?_⟩
  · calc (θ + D ^ 2) * y = θ * y + D ^ 2 * y := by ring
      _ ≤ θ * (B * A) + δ * B := by gcongr
      _ = B * (A * θ) + B * δ := by ring
      _ ≤ B * (K * δ) + B * (K * δ) :=
          add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
            (mul_le_mul_of_nonneg_left hKδ (by linarith))
      _ ≤ _ := by nlinarith
  · have e₁ : (θ + D ^ 2) ^ 3 ≤ 4 * θ ^ 3 + 4 * (D ^ 2) ^ 3 := by
      nlinarith [mul_nonneg (add_nonneg hθ (sq_nonneg D)) (sq_nonneg (θ - D ^ 2))]
    have e₂ : (D ^ 2) ^ 3 ≤ D ^ 2 := pow_le_of_le_one (sq_nonneg _) (pow_le_one₀ hD hD1)
      three_ne_zero
    nlinarith

/-- The averages where the dual equation is solvable up to a multiple of `f / ‖m‖`. -/
private theorem average_bound {θ D W V c τ G H K₁ K₂ E : ℝ} {N : ℝ≥0} (hθ : 0 ≤ θ) (hθE : θ ≤ E)
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) (hW : 0 ≤ W) (hV : 0 ≤ V)
    (hc : c ≤ K₂ * W) (hτ : τ ≤ K₂ * W) (hH0 : 0 ≤ H) (hH : H ≤ K₁ * (θ + D)) :
    c * θ + V + τ * G * (H * N + D) ^ 2 ≤
      (K₂ + 2 * K₂ * G * (K₁ * N + 1) ^ 2 * (1 + E)) * ((θ + D ^ 2) * W + V) := by
  have hE : 0 ≤ E := hθ.trans hθE
  set J := 2 * K₂ * G * (K₁ * N + 1) ^ 2 * (1 + E) with hJ
  have hJ0 : 0 ≤ J := by positivity
  have h₁ : (H * N + D) ^ 2 ≤ 2 * (K₁ * N + 1) ^ 2 * ((1 + E) * (θ + D ^ 2)) := by
    calc (H * N + D) ^ 2 ≤ (K₁ * (θ + D) * N + (θ + D)) ^ 2 := by gcongr; linarith
      _ = (K₁ * N + 1) ^ 2 * (θ + D) ^ 2 := by ring
      _ ≤ (K₁ * N + 1) ^ 2 * (2 * ((1 + E) * (θ + D ^ 2))) := by
          gcongr
          nlinarith [sq_nonneg (θ - D), mul_nonneg hθ (sub_nonneg.2 hθE), mul_nonneg hE
            (sq_nonneg D)]
      _ = _ := by ring
  calc c * θ + V + τ * G * (H * N + D) ^ 2
      ≤ K₂ * W * θ + V +
          K₂ * W * G * (2 * (K₁ * N + 1) ^ 2 * ((1 + E) * (θ + D ^ 2))) := by gcongr
    _ = K₂ * (θ * W) + V + J * ((θ + D ^ 2) * W) := by rw [hJ]; ring
    _ ≤ K₂ * ((θ + D ^ 2) * W) + (K₂ + J) * V + J * ((θ + D ^ 2) * W) := by
        gcongr
        · linarith [sq_nonneg D]
        · exact le_mul_of_one_le_left hV (by linarith)
    _ = _ := by ring

/-- The estimates for one error `d`, where `θ` is the size of the bad component `∫ u (g - m)`. -/
private theorem exists_bound_of_cubic (hS : IsProfile π S M) {g u : X → ℂ} {d : BoundedMeasurable X}
    {T : BoundedMeasurable X → BoundedMeasurable X} {A Q B K₁ K₂ E G U δ : ℝ}
    (hm : IsPerturbedSolution (profileKernel π S) a z 0 m)
    (hg : IsPerturbedSolution (profileKernel π S) a z d g) (hB : 1 ≤ B) (hK₁ : 1 ≤ K₁)
    (hK₂ : 1 ≤ K₂) (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hD1 : ‖d‖ ≤ 1) (hδ : ‖d‖ ^ 2 ≤ δ)
    (e₁ : ‖∫ x, u x * (g x - m x) ∂π‖ ^ 3 + Q * ‖∫ x, u x * (g x - m x) ∂π‖ ^ 2 +
      A * ‖∫ x, u x * (g x - m x) ∂π‖ ≤ K₁ * δ)
    (e₂ : ∀ x, ‖g x - m x‖ ≤ K₁ * (‖∫ x, u x * (g x - m x) ∂π‖ + ‖d‖))
    (hPA : P ≤ B ^ 2 * A) (hqA : q ^ 2 ≤ B ^ 2 * A) (hP3 : P ≤ 3 * B) (hq : 0 ≤ q)
    (hq3 : q ≤ 3 * B) (hP : 0 ≤ P) (hE : ‖∫ x, u x * (g x - m x) ∂π‖ ≤ E) (hu : Measurable u)
    (hU : ∀ x, ‖u x‖ ≤ U) (hgG : ∀ x, ‖g x‖ ≤ G) (hK : 8 * (9 * B ^ 2) * K₁ ≤ K)
    (hK' : K₂ + 2 * K₂ * G * (K₁ * M + 1) ^ 2 * (1 + E) ≤ K) (hT : ∀ w, ‖T w‖ ≤ K₂ * ‖w‖)
    (hTe : ∀ w, ∃ c : ℂ, ‖c‖ ≤ K₂ * ‖w‖ ∧ ∀ x,
      T w x - m x ^ 2 * ∫ y, T w y ∂profileKernel π S x = m x ^ 2 * (w x - c * u x)) :
    ∃ Θ : ℝ, 0 ≤ Θ ∧ Θ * q ^ 2 ≤ K * δ ∧ Θ * P ≤ K * δ ∧ Θ ^ 3 ≤ K * δ ∧
      (∀ x, ‖g x - m x‖ ≤ K * (Θ + ‖d‖)) ∧ ∀ w : BoundedMeasurable X,
        ‖∫ x, w x * (g x - m x) ∂π‖ ≤ K * (Θ * ‖w‖ + ‖∫ x, T w x * d x ∂π‖) := by
  set θ := ‖∫ x, u x * (g x - m x) ∂π‖
  have hθ : 0 ≤ θ := norm_nonneg _
  have hD0 := norm_nonneg d
  have hδ0 : 0 ≤ δ := (sq_nonneg _).trans hδ
  have hG : 0 ≤ G := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
    exact (norm_nonneg _).trans (hgG x)
  have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have hBB : B ≤ B ^ 2 := le_self_pow₀ hB two_ne_zero
  obtain ⟨c₁, c₂⟩ := cubic_bounds (B := 9 * B ^ 2) hθ hD0 hD1 hδ hA hQ hK₁ (by linarith) e₁
  have up {y : ℝ} (h : y ≤ 8 * (9 * B ^ 2) * K₁ * δ) : y ≤ K * δ := h.trans (by gcongr)
  have hA9 : B ^ 2 * A ≤ 9 * B ^ 2 * A := by gcongr; linarith
  have hK₁K : K₁ ≤ K :=
    (le_mul_of_one_le_left (by linarith) (by linarith : 1 ≤ 8 * (9 * B ^ 2))).trans hK
  refine ⟨θ + ‖d‖ ^ 2, by positivity, up (c₁ _ (sq_nonneg q) (hqA.trans hA9) ?_),
    up (c₁ _ hP (hPA.trans hA9) (by linarith)), up c₂, fun x ↦ (e₂ x).trans ?_, fun w ↦ ?_⟩
  · calc q ^ 2 ≤ (3 * B) ^ 2 := by gcongr
      _ = _ := by ring
  · exact mul_le_mul hK₁K (by linarith [sq_nonneg ‖d‖]) (by positivity) (by linarith)
  obtain ⟨c, hc, hce⟩ := hTe w
  refine (norm_integral_mul_sub_le_of_dual_sub hS hm hg d.norm_apply_le
    hgG e₂ hu hU hce).trans ?_
  refine (average_bound hθ hE hD0 hG hK₁ hK₂ (norm_nonneg w) (norm_nonneg _) hc (hT w)
    (by positivity) le_rfl).trans ?_
  exact mul_le_mul_of_nonneg_right hK' (by positivity)

/-- The cubic inequality in a neighbourhood of size `P + q`. -/
private theorem exists_forall_sum_le_of_scales {C c₀ B : ℝ} (hC : 1 ≤ C) (hc₀ : 0 < c₀)
    (hB : 1 ≤ B) :
    ∃ ε lam K : ℝ, 0 < ε ∧ 0 < lam ∧ lam ≤ 1 ∧ 1 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X]
      {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ}
      {f : X → ℝ} {b t : X → ℂ} {μ₁ μ₂ μ₃ : ℂ} {q P : ℝ},
      IsCubicExpansion π S a z m f b t μ₁ μ₂ μ₃ C → (∀ x, c₀ ≤ ‖m x‖) → cubicAlpha π m f ≤ ε →
      cubicAlpha π m f ≤ 1 → 0 ≤ q → q ≤ B * cubicAlpha π m f → 0 ≤ P →
      P ≤ B * (cubicBeta π S m + cubicAlpha π m f ^ 2) →
      P ≤ B ^ 2 * cubicLinearSize π S m f ∧ q ^ 2 ≤ B ^ 2 * cubicLinearSize π S m f ∧
      P + q ≤ 3 * B ∧ ∀ {g : X → ℂ} {d : BoundedMeasurable X},
        IsPerturbedSolution (profileKernel π S) a z d g → ‖d‖ ≤ 1 →
        (∀ x, ‖g x - m x‖ ≤ lam * (P + q)) →
        ‖badComponent π m f (g - m)‖ ^ 3 +
            cubicQuadraticSize π m f * ‖badComponent π m f (g - m)‖ ^ 2 +
            cubicLinearSize π S m f * ‖badComponent π m f (g - m)‖ ≤
          K * (‖d‖ ^ 2 + ‖∫ x, ‖m x‖ * b x * d x ∂π‖ + ‖∫ x, t x * d x ∂π‖) ∧
        ∀ x, ‖g x - m x‖ ≤ K * (‖badComponent π m f (g - m)‖ + ‖d‖) := by
  obtain ⟨ε, lam₀, K, hε, hlam₀, hK, h₁⟩ := exists_forall_sum_le_of_norm_sub_le.{u} hC hc₀
  have hB0 : 0 < B := by linarith
  set C₃ := 8 * B ^ 2 * (1 + C)
  have hC₃ : 1 ≤ C₃ := by nlinarith [one_le_pow₀ hB (n := 2)]
  refine ⟨ε, min 1 (lam₀ / C₃), K, hε, by positivity, min_le_left _ _, hK, ?_⟩
  intro X _ π _ S a z m f b t μ₁ μ₂ μ₃ q P h hmc hα hα1 hq hqα hP hPβ
  obtain ⟨hβ, hβ1⟩ := h.cubicBeta_mem_Icc
  obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := scales_le h.cubicAlpha_nonneg hα1 hβ hβ1 (abs_nonneg _)
    h.abs_sigma_le hB hC hq hqα hP hPβ
  obtain ⟨hA, -, -, -, -⟩ := h.size_bounds
  rw [← cubicLinearSize_eq] at s₁ s₂ s₃ s₄
  change _ * cubicQuadraticSize π m f ≤ _ at s₁
  refine ⟨s₃, s₄, s₅, fun {g d} hg hD1 hgm ↦ h₁ h hmc hα (q := (P + q) / C₃) (by positivity)
    (by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith) ?_
    hg hD1 d.norm_apply_le fun x ↦ (hgm x).trans ?_⟩
  · rw [div_pow, div_le_iff₀ (by positivity)]
    refine s₂.trans ((mul_comm _ _).trans_le ?_)
    gcongr
    exact le_self_pow₀ hC₃ two_ne_zero
  · calc _ ≤ lam₀ / C₃ * (P + q) := by gcongr; exact min_le_right _ _
      _ = _ := by ring

/-- The stability estimate at a point with a cubic expansion and small `α`. -/
private theorem exists_forall_isStableAt_of_isCubicExpansion (M : ℝ≥0) (Φ : ℝ) {C c₀ B : ℝ}
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hB : 1 ≤ B) :
    ∃ ε lam K : ℝ, 0 < ε ∧ 0 < lam ∧ lam ≤ 1 ∧ 1 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X]
      {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ}
      {f : X → ℝ} {b t : X → ℂ} {μ₁ μ₂ μ₃ : ℂ} {q P : ℝ}, IsProfile π S M →
      IsBoundedSolution (profileKernel π S) a Φ z m → (∀ x, c₀ ≤ ‖m x‖) →
      IsCubicExpansion π S a z m f b t μ₁ μ₂ μ₃ C → cubicAlpha π m f ≤ ε →
      0 ≤ q → q ≤ B * cubicAlpha π m f → 0 ≤ P →
      P ≤ B * (cubicBeta π S m + cubicAlpha π m f ^ 2) → IsStableAt π S a z m q P lam K := by
  obtain ⟨ε₁, lam, K₁, hε₁, hlam₀, hlam, hK₁, h₁⟩ := exists_forall_sum_le_of_scales.{u} hC hc₀ hB
  obtain ⟨ε₂, K₂, hε₂, hK₂, h₂⟩ := exists_forall_dual_operator_of_alpha_le.{u} M Φ C hc₀
  have hB0 : 0 < B := by linarith
  set G := |Φ| + 3 * B
  set E := C / c₀ * (3 * B)
  set J := 2 * K₂ * G * (K₁ * M + 1) ^ 2 * (1 + E)
  have hJ : 0 ≤ J := by positivity
  set K₀ := 8 * (9 * B ^ 2) * K₁ + K₂ + J + |Φ| * C + C
  have p₁ : 0 ≤ 8 * (9 * B ^ 2) * K₁ := by positivity
  have p₂ : 0 ≤ |Φ| * C := by positivity
  have p₃ : K₁ ≤ 8 * (9 * B ^ 2) * K₁ :=
    le_mul_of_one_le_left (by positivity) (by linarith [one_le_pow₀ hB (n := 2)])
  refine ⟨min 1 (min ε₁ ε₂), lam, K₀ + 8 * (3 * B) ^ 5, by positivity, hlam₀, hlam,
    by linarith [show 0 ≤ 8 * (3 * B) ^ 5 by positivity], ?_⟩
  intro X _ π _ S a z m f b t μ₁ μ₂ μ₃ q P hS hm hmc h hα hq hqα hP hPβ
  have hα1 := hα.trans (min_le_left _ _)
  obtain ⟨s₃, s₄, s₅, h₁⟩ := h₁ h hmc (hα.trans ((min_le_right _ _).trans (min_le_left _ _))) hα1
    hq hqα hP hPβ
  obtain ⟨hA, hQ, -, -, -⟩ := h.size_bounds
  obtain ⟨T, hT, hTe⟩ := h₂ hS hm hmc h.perron (sub_nonneg.1 h.beta_nonneg)
    (hα.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hmΦ (x : X) : ‖m x‖ ≤ |Φ| := (hm.norm_le x).trans (le_abs_self Φ)
  obtain ⟨v₁, w₁⟩ := toBounded_apply (u := fun x ↦ (‖m x‖ : ℂ) * b x) (B := |Φ| * C)
    ((measurable_ofReal.comp hm.measurable.norm).mul h.measurable_b) fun x ↦
      norm_mul_le_of_le (((norm_real _).trans (norm_norm _)).trans_le (hmΦ x)) (h.norm_b_le x)
  obtain ⟨v₂, w₂⟩ := toBounded_apply h.measurable_t h.norm_t_le
  refine isStableAt_of_small_error le_rfl (B := 3 * B) (by linarith) hq (by linarith) hP
    (by linarith) hlam T (toBounded fun x ↦ (‖m x‖ : ℂ) * b x) (toBounded t)
    (fun w ↦ (hT w).trans (by gcongr; linarith)) ((w₁ p₂).trans (by linarith))
    ((w₂ (by linarith)).trans (by linarith)) fun g d hd hg hgm ↦ ?_
  have hD0 := norm_nonneg d
  have hD1 : ‖d‖ ≤ 1 := by nlinarith
  have hgm3 (x : X) : ‖g x - m x‖ ≤ 3 * B :=
    (hgm x).trans ((mul_le_of_le_one_left (by positivity) hlam).trans s₅)
  obtain ⟨e₁, e₂⟩ := h₁ hg hD1 hgm
  have hθE : ‖badComponent π m f (g - m)‖ ≤ E := norm_badComponent_le hc₀ (fun x ↦ by
    rw [abs_of_pos (h.perron.pos_and_norm_le x).1]; exact h.perron.le x) hmc hgm3
  have hδ : ‖d‖ ^ 2 ≤ ‖d‖ ^ 2 + ‖∫ x, ‖m x‖ * b x * d x ∂π‖ + ‖∫ x, t x * d x ∂π‖ := by
    linarith [norm_nonneg (∫ x, ‖m x‖ * b x * d x ∂π), norm_nonneg (∫ x, t x * d x ∂π)]
  obtain ⟨Θ, hΘ⟩ := exists_bound_of_cubic (G := G) (E := E) (K := K₀) hS hm.toIsPerturbedSolution hg
    hB hK₁ hK₂ hA hQ
    hD1 hδ e₁ e₂ s₃ s₄ (by linarith) hq (by linarith) hP hθE
    (measurable_ofReal.comp (h.perron.measurable.div hm.measurable.norm)) (U := C / c₀)
    (fun x ↦ by
      rw [norm_real, norm_div, norm_norm]
      exact div_le_div₀ (by linarith)
        ((norm_real _).symm.trans_le (h.perron.pos_and_norm_le x).2) hc₀ (hmc x))
    (fun x ↦ by
      calc ‖g x‖ = ‖m x + (g x - m x)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le_of_le (hmΦ x) (hgm3 x))
    (by linarith) (by linarith) hT hTe
  exact ⟨Θ, _, by simp only [v₁, v₂], hΘ⟩

/-! ### The estimate on the closed half-plane -/

/-- The distance to the support of the density of states grows at most linearly. -/
private theorem infDist_support_rpow_le (hS : IsProfile π S M) (ham : Measurable a) {A : ℝ}
    (ha : ∀ x, |a x| ≤ A) {s : ℝ} (hs : 1 ≤ s) (hz : ‖z‖ ≤ s ^ 3) :
    Metric.infDist z (ofReal '' (densityOfStates (profileKernel π S) a π).support) ^
      (2 / 3 : ℝ) ≤ (1 + (|A| + 2 * √M)) * s ^ 2 := by
  have := hS.isFiniteKernel
  set ν := densityOfStates (profileKernel π S) a π
  obtain ⟨t, ht⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
  have hsub : ν.support ⊆ Icc (-(|A| + 2 * √M)) (|A| + 2 * √M) :=
    Measure.support_subset_of_isClosed isClosed_Icc (mem_ae_iff.2 (densityOfStates_compl_Icc ham
      (fun x ↦ (ha x).trans (le_abs_self A))
      (fun x ↦ ENNReal.toReal_le_coe_of_le_coe (hS.profileKernel_univ_le x)) π))
  have hs3 : 1 ≤ s ^ 3 := one_le_pow₀ hs
  have hs0 : 0 ≤ s := by linarith
  set c := 1 + (|A| + 2 * √M) with hc
  have hc1 : 1 ≤ c := by linarith [show 0 ≤ |A| + 2 * √M by positivity]
  have h₁ : Metric.infDist z (ofReal '' ν.support) ≤ c * s ^ 3 := by
    calc _ ≤ dist z t := Metric.infDist_le_dist_of_mem (mem_image_of_mem _ ht)
      _ ≤ ‖z‖ + ‖(t : ℂ)‖ := dist_le_norm_add_norm _ _
      _ ≤ s ^ 3 + (c - 1) * s ^ 3 := by
          rw [norm_real]
          refine add_le_add hz ((abs_le.2 (hsub ht)).trans ?_)
          rw [show |A| + 2 * √M = c - 1 by rw [hc]; ring]
          exact le_mul_of_one_le_right (by linarith) hs3
      _ = _ := by ring
  calc _ ≤ (c * s ^ 3) ^ (2 / 3 : ℝ) := by gcongr; exact Metric.infDist_nonneg
    _ = c ^ (2 / 3 : ℝ) * s ^ 2 := by
        rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast s 3,
          ← Real.rpow_mul hs0, ← Real.rpow_natCast s 2]
        norm_num
    _ ≤ c ^ (1 : ℝ) * s ^ 2 := by
        gcongr
        norm_num
    _ = _ := by rw [Real.rpow_one]

/-- The stability estimate at points where the average of `Im m` is small. -/
@[blueprint "lem:qve-stable-small-average"
  (title := /-- Stability at small mean imaginary part -/)
  (statement := /-- For every $R$ there are $\varepsilon>0$, $0<\lambda\le1$ and $K\ge1$ depending only on $R,M,A,\rho,L,\Phi$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Suppose $\operatorname{Im}z\ge0$, $|z|\le R$ and $v(z)\le\varepsilon$. Then $\hat m(z)$ is stable in the sense of \cref{def:qve-stable-at} with $q=v(\operatorname{Re}z)$, \cref{def:qve-average-im}, and $P$ the distance from $z$ to the support of the density of states raised to the power $2/3$, \cref{def:density-of-states}. -/)
  (proof := /-- Apply \cref{thm:qve-extended-solves,prop:saturated-perron-uniform,thm:qve-cubic-expansion-boundary}. By \cref{lem:qve-cubic-alpha-nonneg,lem:bad-component-comparable} the nonnegative projected imaginary part is comparable to the average. Use \cref{thm:qve-average-im-vertical,thm:qve-support-distance} to bound the boundary density and the distance term in the cubic stability estimate. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_isStableAt_of_averageIm_le (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞)
    (L : ℕ) :
    ∃ ε lam K : ℝ, 0 < ε ∧ 0 < lam ∧ lam ≤ 1 ∧ 1 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X]
      {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ},
      HasBoundedSolution π S a M A ρ L Φ →
      ∀ z : ℂ, 0 ≤ z.im → ‖z‖ ≤ R → averageIm π S a z ≤ ε →
        IsStableAt π S a z (extendedSolution (profileKernel π S) a z)
          (averageIm π S a z.re)
          (Metric.infDist z (ofReal '' (densityOfStates (profileKernel π S) a π).support) ^
            (2 / 3 : ℝ)) lam K := by
  obtain ⟨ε₁, C, hε₁, hC, h₁⟩ :=
    exists_forall_isCubicExpansion_extendedSolution.{u} M A Φ R ρ L
  obtain ⟨C₁, hC₁, h₂⟩ := exists_forall_isPerronFunction_saturatedPerron.{u} M A Φ R ρ L
  obtain ⟨C₂, hC₂, h₃⟩ := exists_forall_averageIm_le.{u} M A Φ R ρ L
  obtain ⟨C₃, hC₃, h₄⟩ := exists_forall_infDist_support_rpow_le.{u} M A Φ R ρ L
  have hC₁0 : 0 < C₁ := by linarith
  set y := C₁ * |Φ|
  have hy : 0 ≤ y := by positivity
  have p₁ : 0 ≤ C₂ * y := by positivity
  have p₂ : C₃ ≤ C₃ * (1 + y ^ 2) :=
    le_mul_of_one_le_right (by linarith) (by linarith [sq_nonneg y])
  obtain ⟨ε₂, lam, K, hε₂, hlam, hlam1, hK, h₅⟩ :=
    exists_forall_isStableAt_of_isCubicExpansion.{u} M Φ (B := C₂ * y + C₃ * (1 + y ^ 2)) hC
      (inv_pos.2 hC₁0) (by linarith)
  refine ⟨min ε₁ (ε₂ / C₁ ^ 2), lam, K, by positivity, hlam, hlam1, hK, ?_⟩
  intro X _ π _ S a hQ z hz hzR hv
  have hm := isBoundedSolution_extendedSolution hQ trivial hz
  have hm₀ := isBoundedSolution_extendedSolution hQ trivial (z := (z.re : ℂ)) (by simp)
  obtain ⟨b, t, μ₁, μ₂, μ₃, hex⟩ := h₁ hQ z trivial hz hzR (hv.trans (min_le_left _ _))
  obtain ⟨hmc, hf⟩ := h₂ hQ z trivial hz hzR
  obtain ⟨e₁, e₂⟩ := hf.im_badComponent_comparable hm.measurable hmc
    (fun x ↦ (hm.norm_le x).trans (le_abs_self Φ)) hm.measurable hm.norm_le hm.im_nonneg
  change averageIm π S a z ≤ y * cubicAlpha π _ (saturatedPerron π S a z) at e₁
  change cubicAlpha π _ (saturatedPerron π S a z) ≤ C₁ ^ 2 * averageIm π S a z at e₂
  have hα := hex.cubicAlpha_nonneg
  have hv0 : 0 ≤ averageIm π S a z := integral_nonneg hm.im_nonneg
  have hq0 : 0 ≤ averageIm π S a z.re := integral_nonneg hm₀.im_nonneg
  refine h₅ hQ.isProfile hm hmc hex (e₂.trans ?_) hq0 ?_
    (Real.rpow_nonneg Metric.infDist_nonneg _) ((h₄ hQ z hz hzR).trans ?_)
  · calc _ ≤ C₁ ^ 2 * (ε₂ / C₁ ^ 2) := by gcongr; exact hv.trans (min_le_right _ _)
      _ = ε₂ := by field_simp
  · set α := cubicAlpha π (extendedSolution (profileKernel π S) a z) (saturatedPerron π S a z)
    calc averageIm π S a z.re ≤ C₂ * averageIm π S a z :=
          h₃ hQ z.re z trivial (by simp) (by simp) (by simpa) hzR
      _ ≤ C₂ * (y * α) := by gcongr
      _ = C₂ * y * α := by ring
      _ ≤ _ := by gcongr; linarith
  · set α := cubicAlpha π (extendedSolution (profileKernel π S) a z) (saturatedPerron π S a z)
    have hβ := hex.beta_nonneg
    set β := cubicBeta π S (extendedSolution (profileKernel π S) a z)
    calc _ ≤ C₃ * (β + (y * α) ^ 2) := by gcongr
      _ ≤ C₃ * ((1 + y ^ 2) * (β + α ^ 2)) := by
          gcongr
          nlinarith [sq_nonneg α, mul_nonneg (sq_nonneg y) hβ]
      _ = C₃ * (1 + y ^ 2) * (β + α ^ 2) := by ring
      _ ≤ _ := by gcongr; linarith

/-- The stability estimate at every point of the closed half-plane, before the choice of the scale. -/
@[blueprint "lem:qve-stable-all"
  (title := /-- Stability on the closed upper half-plane -/)
  (statement := /-- There are $\lambda>0$ and $K\ge1$ depending only on $M,A,\rho,L,\Phi$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $\operatorname{Im}z\ge0$. Then $\hat m(z)$ is stable in the sense of \cref{def:qve-stable-at} with $q=v(\operatorname{Re}z)$, \cref{def:qve-average-im}, and $P$ the distance from $z$ to the support of the density of states raised to the power $2/3$, \cref{def:density-of-states}. -/)
  (proof := /-- Apply \cref{thm:qve-extended-solves} at $z$ and its real part. Use \cref{prop:qve-stable-at-large} for large $|z|$. On the remaining disk use \cref{lem:qve-stable-small-average,prop:qve-stable-at-bulk} according to the size of $v(z)$ and choose common constants by \cref{lem:qve-stable-at-mono}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_isStableAt (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ lam K : ℝ, 0 < lam ∧ 1 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X]
      {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ},
      HasBoundedSolution π S a M A ρ L Φ →
      ∀ z : ℂ, 0 ≤ z.im →
        IsStableAt π S a z (extendedSolution (profileKernel π S) a z)
          (averageIm π S a z.re)
          (Metric.infDist z (ofReal '' (densityOfStates (profileKernel π S) a π).support) ^
            (2 / 3 : ℝ)) lam K := by
  set c := 1 + (|A| + 2 * √M)
  have hc : 0 ≤ c := by positivity
  obtain ⟨s₀, K₁, hs₀, hK₁, h₁⟩ :=
    exists_forall_isStableAt_of_large.{u} M A Φ ρ L (B := 4 + |Φ| + c)
      (by linarith [abs_nonneg Φ])
  obtain ⟨ε, lam₂, K₂, hε, hlam₂, hlam₂1, hK₂, h₂⟩ :=
    exists_forall_isStableAt_of_averageIm_le.{u} M A Φ (s₀ ^ 3) ρ L
  have p₁ : 0 ≤ c * s₀ ^ 2 := by positivity
  obtain ⟨lam₃, K₃, hlam₃, -, hK₃, h₃⟩ := exists_forall_isStableAt_of_le.{u} M A Φ ρ L
    (B := 1 + |Φ| + c * s₀ ^ 2) (by linarith [abs_nonneg Φ]) hε
  refine ⟨min lam₂ lam₃, K₁ + K₂ + K₃, by positivity, by linarith, ?_⟩
  intro X _ π _ S a hQ z hz
  have hm := isBoundedSolution_extendedSolution hQ trivial hz
  have hm₀ := isBoundedSolution_extendedSolution hQ trivial (z := (z.re : ℂ)) (by simp)
  have hP {s : ℝ} := infDist_support_rpow_le (z := z) (s := s) hQ.isProfile hQ.measurable hQ.abs_le
  set P := Metric.infDist z (ofReal '' (densityOfStates (profileKernel π S) a π).support) ^
    (2 / 3 : ℝ)
  have hP0 : 0 ≤ P := Real.rpow_nonneg Metric.infDist_nonneg _
  have hq : 0 ≤ averageIm π S a z.re := integral_nonneg hm₀.im_nonneg
  have hqΦ : averageIm π S a z.re ≤ |Φ| := by
    refine (le_abs_self _).trans ?_
    have := norm_integral_le_of_norm_le_const (μ := π)
      (f := fun x ↦ (extendedSolution (profileKernel π S) a z.re x).im) (.of_forall fun x ↦
        (abs_im_le_norm _).trans ((hm₀.norm_le x).trans (le_abs_self Φ)))
    rwa [probReal_univ, mul_one] at this
  rcases le_or_gt ‖z‖ (s₀ ^ 3) with hzs | hzs
  · rcases le_or_gt (averageIm π S a z) ε with hv | hv
    · exact (h₂ hQ z hz hzs hv).mono (by positivity) (min_le_left _ _) (by linarith)
    · exact (h₃ hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le hm hv.le hq (by linarith) hP0
        ((hP hs₀ hzs).trans (by linarith [abs_nonneg Φ]))).mono (by positivity)
        (min_le_right _ _) (by linarith)
  · have hs0 : 0 ≤ s₀ := by linarith
    set s := ‖z‖ ^ (1 / 3 : ℝ)
    have hs : ‖z‖ = s ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]; norm_num
    have hss : s₀ ≤ s := le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (hs ▸ hzs.le)
    refine (h₁ hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le hm hss hs hq (by linarith) hP0
      ((hP (hs₀.trans hss) hs.le).trans ?_)).mono (by positivity)
      ((min_le_left _ _).trans hlam₂1) (by linarith)
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg s)
    linarith [abs_nonneg Φ]

/-- **Stability of the quadratic vector equation near small minima and edges.** Let `m` be the solution at a
point `z` of the closed upper half-plane, `q` the average of `Im m` at `Re z` and `ϖ` the distance of `z` to the
support of the density of states. The number `q` is `π` times `QVE.densityAt`. Let `g` solve the equation with error `d` in a small neighbourhood of `m` of size
`ϖ ^ (2 / 3) + q`. Then `g - m` is at most of order `Υ + ‖d‖`, and averages of `g - m` are at most of order `Υ`
plus an average of `d`. Here `Υ = min {δ / q², δ / ϖ ^ (2 / 3), δ ^ (1 / 3)}`, `QVE.stabilityScale`, and `δ` is
`‖d‖²` plus two averages of `d`. The operator `T` and the functions `t₁`, `t₂` depend only on the data and on
`z`, and the constants only on the bounds in the hypotheses. All integrals are bilinear, without a complex
conjugate. If `q = ϖ = 0`, the hypothesis on `g` is `g = m`. -/
@[blueprint "thm:qve-stability-closed-half-plane"
  (title := /-- Stability near small minima and edges -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there are $\lambda>0$ and $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Write $\kappa$ for the profile kernel. Let $\operatorname{Im}z\ge0$, let $m$ be the boundary value of the solution at $z$, \cref{def:qve-extended-solution}, $q=v(\operatorname{Re}z)$, \cref{def:qve-average-im}, and $\varpi$ the distance of $z$ to the support of the density of states, \cref{def:density-of-states}. There are a linear operator $T$ on $\mathcal B(X)$, \cref{def:bounded-measurable}, with $\|Tw\|\le C\|w\|$ and $t_1,t_2\in\mathcal B(X)$ bounded by $C$ such that for all $d\in\mathcal B(X)$ and all $g$ that solve the equation at $z$ with error $d$, \cref{def:qve-perturbed}, and satisfy $|g-m|\le\lambda(\varpi^{2/3}+q)$, \[|g-m|\le C(\Upsilon+\|d\|),\qquad\Bigl|\int w(g-m)\,d\pi\Bigr|\le C\Bigl(\Upsilon\|w\|+\Bigl|\int(Tw)d\,d\pi\Bigr|\Bigr)\] for all $w\in\mathcal B(X)$, where $\Upsilon=\Upsilon(q,\varpi,\delta)$ is the scale of \cref{def:qve-stability-scale} and $\delta=\|d\|^2+|\int t_1d\,d\pi|+|\int t_2d\,d\pi|$. -/)
  (proof := /-- Use the uniform stability estimate of \cref{lem:qve-stable-all}. Apply \cref{lem:qve-le-stability-scale} to the three bounds on the projected error and substitute the result into the pointwise and averaged estimates. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_sub_le_stabilityScale (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ lam C : ℝ, 0 < lam ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ (z : ℂ) (q ϖ : ℝ), 0 ≤ z.im → q = averageIm π S a z.re →
        ϖ = Metric.infDist z (ofReal '' (densityOfStates (profileKernel π S) a π).support) →
        ∃ (T : BoundedMeasurable X →L[ℂ] BoundedMeasurable X) (t₁ t₂ : BoundedMeasurable X),
          (∀ w, ‖T w‖ ≤ C * ‖w‖) ∧ ‖t₁‖ ≤ C ∧ ‖t₂‖ ≤ C ∧
          ∀ (g : X → ℂ) (d : BoundedMeasurable X) (δ : ℝ),
            IsPerturbedSolution (profileKernel π S) a z d g →
            (∀ x, ‖g x - extendedSolution (profileKernel π S) a z x‖ ≤
              lam * (ϖ ^ (2 / 3 : ℝ) + q)) →
            δ = ‖d‖ ^ 2 + ‖∫ x, t₁ x * d x ∂π‖ + ‖∫ x, t₂ x * d x ∂π‖ →
            (∀ x, ‖g x - extendedSolution (profileKernel π S) a z x‖ ≤
              C * (stabilityScale q ϖ δ + ‖d‖)) ∧
            ∀ w : BoundedMeasurable X,
              ‖∫ x, w x * (g x - extendedSolution (profileKernel π S) a z x) ∂π‖ ≤
                C * (stabilityScale q ϖ δ * ‖w‖ + ‖∫ x, T w x * d x ∂π‖) := by
  obtain ⟨lam, K, hlam, hK, h⟩ := exists_forall_isStableAt.{u} M A Φ ρ L
  have hK0 : 0 ≤ K := by linarith
  have hKK : K ≤ K ^ 2 := le_self_pow₀ hK two_ne_zero
  refine ⟨lam, K ^ 2, hlam, hK.trans hKK, ?_⟩
  rintro X _ π _ S a hQ z q ϖ hz rfl rfl
  obtain ⟨T, t₁, t₂, hT, h₁, h₂, key⟩ := h hQ z hz
  refine ⟨T, t₁, t₂, fun w ↦ (hT w).trans (by gcongr), h₁.trans hKK, h₂.trans hKK,
    fun g d δ hg hgm hδ ↦ ?_⟩
  obtain ⟨Θ, δ', hδ', hΘ, c₁, c₂, c₃, c₄, c₅⟩ := key g d hg hgm
  obtain rfl : δ = δ' := hδ.trans hδ'.symm
  have hΥ := le_mul_stabilityScale hΘ (by rw [hδ]; positivity) hK c₁ c₂ c₃
  set Υ := stabilityScale (averageIm π S a z.re) _ δ
  have aux {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : K * (Θ * x + y) ≤ K ^ 2 * (Υ * x + y) := by
    calc K * (Θ * x + y) ≤ K * (K * Υ * x + K * y) := by
          gcongr; exact le_mul_of_one_le_left hy hK
      _ = _ := by ring
  refine ⟨fun x ↦ (c₄ x).trans ?_, fun w ↦ (c₅ w).trans (aux (norm_nonneg w) (norm_nonneg _))⟩
  simpa only [mul_one] using aux zero_le_one (norm_nonneg d)

end QVE

end

end

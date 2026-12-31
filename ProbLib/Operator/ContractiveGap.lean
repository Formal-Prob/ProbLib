/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Operator.Perron
public import ProbLib.Operator.Transfer

import Architect
import ProbLib.Operator.Inverse
import ProbLib.Operator.SpectralGap

/-!
# Inverse bounds for primitive contractions

For a symmetric nonnegative kernel with operator norm at most one, the spectral gap estimate
can use the operator norm in the power of order `L`. This leaves just a quadratic dependence on
the row bound, even when the primitivity index is large.

## Main statements

* `MeasureTheory.HasL2Rows.norm_inverse_le_of_contraction` bounds the inverse of a unimodular
  multiplication minus the integral operator in terms of the phase on its Perron eigenfunction.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Section 5.
-/

public section

open scoped NNReal InnerProductSpace

namespace MeasureTheory

variable {X 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [RCLike 𝕜] {k : X → X → ℝ} {M : ℝ≥0} {ρ : ℝ} {L : ℕ} {f : X → ℝ}

/-! ### Gap on the orthogonal complement -/

/-- A primitive contraction has an absolute spectral gap of at least `ρ³ / (L M²)`. -/
@[blueprint "lem:contractive-kernel-gap"
  (title := /-- Spectral gap of a primitive contraction -/)
  (statement := /-- Let $k$ satisfy \cref{def:l2-rows,def:kernel-function-primitive} with constants $M,\rho,L$ on a probability space. Assume $k$ is symmetric and nonnegative, $r=\|T_k\|\le1$ and $kf=rf$ pointwise with $f\ge0$ measurable and $\int f^2=1$. Then $g=\rho^3/(LM^2)\le1$ and $\|T_ku\|\le(1-g)\|u\|$ for $u\perp f$. -/)
  (proof := /-- By \cref{lem:primitive-norm-lower,lem:l2-rows-operator-norm}, $\rho\le r^L\le r\le M$. In \cref{thm:gap-primitive-kernel} take $B=M/r$ by \cref{lem:eigenfunction-upper}. Use $r^L\le1$ and $r\ge\rho$. -/)
  (latexEnv := "lemma")]
private theorem contractive_gap (hk : HasL2Rows μ k M) (hk₀ : ∀ x y, 0 ≤ k x y)
    (hsymm : ∀ x y, k x y = k y x) (hp : IsUniformlyPrimitive μ k ρ L)
    (hf : MemLp f 2 μ) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∫ x, f x ^ 2 ∂μ = 1)
    (hkf : ∀ x, ∫ y, k x y * f y ∂μ = ‖integralOperator ℝ μ k‖ * f x)
    (hT : ‖integralOperator ℝ μ k‖ ≤ 1) :
    ρ ^ 3 / (L * (M : ℝ) ^ 2) ≤ 1 ∧ ∀ u : Lp 𝕜 2 μ, (∫ x, (f x : 𝕜) * u x ∂μ) = 0 →
      ‖integralOperator 𝕜 μ k u‖ ≤ (1 - ρ ^ 3 / (L * (M : ℝ) ^ 2)) * ‖u‖ := by
  set r := ‖integralOperator ℝ μ k‖
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hp.ne_zero
  have hρ := hp.pos
  have hr : ρ ≤ r := (hk.le_norm_integralOperator_pow (𝕜 := ℝ) hp).trans
    (pow_le_of_le_one (norm_nonneg _) hT hp.ne_zero)
  have hr₀ := hρ.trans_le hr
  have hM : ρ ≤ M := hr.trans hk.norm_integralOperator_le
  have hg : ρ ^ 3 / (L * (M : ℝ) ^ 2) ≤ 1 := by
    apply div_le_one_of_le₀ _ (by positivity)
    calc ρ ^ 3 = ρ * ρ ^ 2 := by ring
      _ ≤ L * (M : ℝ) ^ 2 := by gcongr; exact (hr.trans hT).trans hL
  refine ⟨hg, fun u hu ↦ ?_⟩
  have hB := hk.apply_le_of_eigenfunction hf hf₁ hr₀ hkf
  refine (norm_integralOperator_apply_le_of_primitive hk.memLp_uncurry hk₀ hsymm hp hf
    (.of_forall hf₀) (.of_forall hB) hf₁ hr₀ (.of_forall hkf) hu).trans ?_
  have hM₀ := hρ.trans_le hM
  have hgap : ρ ^ 3 / (L * (M : ℝ) ^ 2) ≤ ρ / (((M : ℝ) / r) ^ 2 * L * r ^ L) := by
    calc ρ ^ 3 / (L * (M : ℝ) ^ 2) = ρ / (((M : ℝ) / ρ) ^ 2 * L * 1) := by
            field_simp
        _ ≤ _ := by gcongr; exact pow_le_one₀ hr₀.le hT
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (sub_le_sub_left hgap 1) hr₀.le).trans
      (mul_le_of_le_one_right (sub_nonneg.2 hg) hT)) (norm_nonneg _)

/-! ### Unimodular multipliers -/

/-- For a primitive contraction, the inverse bound grows quadratically in the row bound.
The positive lower bound on the phase excludes the singular case. -/
@[blueprint "lem:contractive-kernel-inverse"
  (title := /-- Inverse bound quadratic in the row bound -/)
  (statement := /-- Under the hypotheses of \cref{lem:contractive-kernel-gap}, let $d$ be measurable with $|d|=1$, and $0<\theta\le|1-r\int d f^2|$. Then $D-T_k$ for the multiplier of \cref{def:multiplication-operator} is invertible with inverse norm at most $10LM^2/(\rho^3\theta)$. -/)
  (proof := /-- Apply \cref{thm:unitary-inverse} with \cref{lem:contractive-kernel-gap,lem:multiplication-unitary,lem:integral-operator-symmetric}. The Perron eigenvector is normalised by \cref{lem:normalised-memlp,lem:norm-of-real-one,lem:eigenfunction-to-eigenvector}. Evaluate its inner product using \cref{lem:multiplication-operator-coe}. -/)
  (latexEnv := "lemma")]
theorem HasL2Rows.norm_inverse_le_of_contraction (hk : HasL2Rows μ k M)
    (hk₀ : ∀ x y, 0 ≤ k x y) (hsymm : ∀ x y, k x y = k y x)
    (hp : IsUniformlyPrimitive μ k ρ L) (hfm : Measurable f)
    (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∫ x, f x ^ 2 ∂μ = 1)
    (hkf : ∀ x, ∫ y, k x y * f y ∂μ = ‖integralOperator ℝ μ k‖ * f x)
    (hT : ‖integralOperator ℝ μ k‖ ≤ 1) {d : X → 𝕜} (hd : Measurable d)
    (hd₁ : ∀ x, ‖d x‖ = 1) {θ : ℝ} (hθ : 0 < θ)
    (hsep : θ ≤ ‖1 - (‖integralOperator ℝ μ k‖ : 𝕜) * ∫ x, d x * (f x : 𝕜) ^ 2 ∂μ‖) :
    IsUnit (mulOperator μ d - integralOperator 𝕜 μ k) ∧
      ‖Ring.inverse (mulOperator μ d - integralOperator 𝕜 μ k)‖ ≤
        10 / (ρ ^ 3 / (L * (M : ℝ) ^ 2) * θ) := by
  have hf := memLp_two_of_integral_sq_eq_one hfm hf₁
  obtain ⟨hg, hgap⟩ := contractive_gap (𝕜 := 𝕜) hk hk₀ hsymm hp hf hf₀ hf₁ hkf hT
  have hρ := hp.pos
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hp.ne_zero
  have hM := (hk.norm_integralOperator_pos (𝕜 := ℝ) hp).trans_le hk.norm_integralOperator_le
  have hin : ⟪(hf.ofReal (K := 𝕜)).toLp _, mulOperator μ d ((hf.ofReal (K := 𝕜)).toLp _)⟫_𝕜 =
      ∫ x, d x * (f x : 𝕜) ^ 2 ∂μ := by
    rw [inner_toLp_ofReal hf]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulOperator (memLp_top_of_bound hd.aestronglyMeasurable 1
      (.of_forall fun x ↦ (hd₁ x).le)) ((hf.ofReal (K := 𝕜)).toLp _),
      (hf.ofReal (K := 𝕜)).coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]
    ring
  have hne := (sub_ne_zero.1 (norm_pos_iff.1 (hθ.trans_le hsep))).symm
  obtain ⟨hu, hb⟩ := ContinuousLinearMap.isUnit_unitary_sub_and_norm_inverse_le
    (mulOperator_mem_unitary hd.aestronglyMeasurable (.of_forall hd₁))
    (isSymmetric_integralOperator hsymm) (norm_toLp_ofReal_eq_one hf hf₁)
    (integralOperator_toLp_ofReal_eq_smul hk.memLp_uncurry hf (.of_forall hkf))
    (by rwa [abs_norm]) (by positivity) hg
    (fun u hu ↦ hgap u (by rwa [inner_toLp_ofReal hf] at hu)) (by rwa [hin])
  rw [hin] at hb
  exact ⟨hu, hb.trans (by gcongr)⟩

end MeasureTheory

end

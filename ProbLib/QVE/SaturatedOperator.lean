/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Bounds
public import ProbLib.QVE.ScaledKernel

import Architect
import ProbLib.Operator.Perron

/-!
# The saturated self-energy operator

Let `m` be a bounded solution of the quadratic vector equation for a variance profile `S`. The
operator `F u = ‖m‖ S (‖m‖ u)`, that is the integral operator of `scaledKernel S (‖m ·‖)`, has norm
at most `1` on `L²(π)`, and its norm tends to `1` at the real axis inside the support of the
spectral measure. Its Perron eigenfunction gives an exact formula for `1 - ‖F‖`, and its spectral
gap gives a bound for the inverse of `1 - m² S`, the linearisation of the equation.

## Main statements

* `QVE.IsBoundedSolution.norm_saturated_le`: the norm is at most `1`, with a quantitative version.
* `QVE.IsBoundedSolution.one_sub_norm_saturated_mul`: the formula for `1 - ‖F‖`.
* `QVE.exists_forall_saturated_spectrum`: size of the norm, bounds for the Perron eigenfunction and
  spectral gap, uniformly in the spectral parameter.
* `QVE.exists_forall_norm_inverse_le`: the inverse of `1 - m² S` on `L²(π)`.
* `QVE.exists_forall_existsUnique_sub_sq_mul_eq`: the inverse on bounded functions.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Proposition 5.3 (iii)–(v), Lemmas 5.5 and 5.9.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace QVE

universe u

section Saturated

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
  {S : X → X → ℝ} {M : ℝ≥0} {a : X → ℝ} {z : ℂ} {m : X → ℂ} {Φ θ : ℝ}

/-- **Saturation.** The function `Im m / ‖m‖` is an approximate eigenfunction of the operator `F`
with eigenvalue `1`. -/
@[blueprint "lem:qve-saturation"
  (title := /-- Saturation identity -/)
  (statement := /-- Let $\pi$ be a probability measure, $S$ a profile, \cref{def:qve-profile}, and $m$ a bounded solution at $z$ for the kernel of $S$, \cref{def:qve-bounded-solution}. With $F=S^{(|m|)}$, \cref{def:scaled-kernel}, and $h=\operatorname{Im}m/|m|$ one has $Fh=h-(\operatorname{Im}z)|m|$ at every point. -/)
  (proof := /-- Divide the identity of \cref{lem:qve-bounded-im} by $|m_x|$ and use \cref{lem:scaled-kernel-transform,lem:profile-kernel-integral}. -/)
  (latexEnv := "lemma")]
theorem IsBoundedSolution.integralTransform_im_div_norm (hS : IsProfile π S M)
    (hm : IsBoundedSolution (profileKernel π S) a Φ z m) (x : X) :
    integralTransform π (scaledKernel S fun x ↦ ‖m x‖) (fun x ↦ (m x).im / ‖m x‖) x =
      (m x).im / ‖m x‖ - z.im * ‖m x‖ := by
  have := hS.isFiniteKernel
  have h0 (x) : ‖m x‖ ≠ 0 := norm_ne_zero_iff.2 (hm.ne_zero x)
  have h1 : (fun y ↦ ‖m y‖ • ((m y).im / ‖m y‖)) = fun y ↦ (m y).im := by
    ext y; rw [smul_eq_mul, mul_div_cancel₀ _ (h0 y)]
  have h2 := hm.im_eq x
  rw [hS.integral_profileKernel] at h2
  rw [integralTransform_scaledKernel, h1, integralTransform, smul_eq_mul]
  have h3 := h0 x
  field_simp
  linarith

/-- **The operator `F` is a contraction**, with a gap to `1` if `(Im z) ‖m‖²` controls `Im m`. For
`θ = 0` the condition is empty. -/
@[blueprint "lem:qve-saturated-norm"
  (title := /-- Norm of the saturated operator -/)
  (statement := /-- Let $\pi$ be a probability measure, $S$ a profile, \cref{def:qve-profile}, and $m$ a bounded solution at $z$ for the kernel of $S$, \cref{def:qve-bounded-solution}, with $\operatorname{Im}m_x>0$ for all $x$. Let $\theta\le1$ with $\theta\operatorname{Im}m_x\le(\operatorname{Im}z)|m_x|^2$ for all $x$. Then the operator of $S^{(|m|)}$, \cref{def:scaled-kernel}, has norm at most $1-\theta$ on $L^2(\pi)$. In particular the norm is at most $1$. -/)
  (proof := /-- By \cref{lem:qve-bounded-im}, $|m_x|^2\int\operatorname{Im}m\,d\kappa_x\le(1-\theta)\operatorname{Im}m_x$. Apply \cref{lem:scaled-kernel-schur} with $v_1=v_2=\operatorname{Im}m$. -/)
  (latexEnv := "lemma")]
theorem IsBoundedSolution.norm_saturated_le (𝕜 : Type*) [RCLike 𝕜] (hS : IsProfile π S M)
    (hm : IsBoundedSolution (profileKernel π S) a Φ z m) (hpos : ∀ x, 0 < (m x).im) (hθ₁ : θ ≤ 1)
    (hθ : ∀ x, θ * (m x).im ≤ z.im * ‖m x‖ ^ 2) :
    ‖integralOperator 𝕜 π (scaledKernel S fun x ↦ ‖m x‖)‖ ≤ 1 - θ := by
  have := hS.isFiniteKernel
  have hle (x) : (m x).im ≤ Φ := (Complex.im_le_norm _).trans (hm.norm_le x)
  have hvm : Measurable fun x ↦ (m x).im := Complex.measurable_im.comp hm.measurable
  refine hS.norm_integralOperator_scaledKernel_le 𝕜 (P := Φ.toNNReal) hm.measurable.norm
    (fun x ↦ norm_pos_iff.2 (hm.ne_zero x)) (fun x ↦ (hm.norm_le x).trans (Real.le_coe_toNNReal Φ))
    hvm hvm hpos hpos hle hle (by linarith) fun x ↦ ?_
  have h1 : ‖m x‖ ^ 2 * ∫ y, (m y).im ∂profileKernel π S x ≤ (1 - θ) * (m x).im := by
    have := hm.im_eq x
    linarith [hθ x]
  have h2 : 0 ≤ ‖m x‖ ^ 2 * ∫ y, (m y).im ∂profileKernel π S x :=
    mul_nonneg (by positivity) (integral_nonneg hm.im_nonneg)
  calc _ = (‖m x‖ ^ 2 * ∫ y, (m y).im ∂profileKernel π S x) ^ 2 := by ring
    _ ≤ ((1 - θ) * (m x).im) ^ 2 := pow_le_pow_left₀ h2 h1 2
    _ = _ := by ring

/-- **Formula for the norm of the operator `F`** in terms of its Perron eigenfunction `f`:
`(1 - ‖F‖) ⟨f, Im m / ‖m‖⟩ = (Im z) ⟨f, ‖m‖⟩`. -/
@[blueprint "thm:qve-saturated-norm-formula"
  (title := /-- Formula for the norm of the saturated operator -/)
  (statement := /-- Let $\pi$ be a probability measure, $S$ a profile, \cref{def:qve-profile}, and $m$ a bounded solution at $z$ for the kernel of $S$, \cref{def:qve-bounded-solution}. Let $F$ be the operator of $S^{(|m|)}$, \cref{def:scaled-kernel}, on $L^2(\pi)$, and $f$ a bounded measurable real function with $Ff=\|F\|f$ at every point. Then $(1-\|F\|)\int f\,\frac{\operatorname{Im}m}{|m|}\,d\pi=\operatorname{Im}z\int f\,|m|\,d\pi$. -/)
  (proof := /-- Integrate the identity of \cref{lem:qve-saturation} against $f$ and use the symmetry of $F$, \cref{lem:profile-symmetric,lem:scaled-kernel-profile}. -/)
  (latexEnv := "theorem")]
theorem IsBoundedSolution.one_sub_norm_saturated_mul (hS : IsProfile π S M)
    (hm : IsBoundedSolution (profileKernel π S) a Φ z m) {f : X → ℝ} (hfm : Measurable f)
    (hfb : ∃ B, ∀ x, ‖f x‖ ≤ B)
    (hf : ∀ x, ∫ y, scaledKernel S (fun x ↦ ‖m x‖) x y * f y ∂π =
      ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖m x‖)‖ * f x) :
    (1 - ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖m x‖)‖) *
      ∫ x, f x * ((m x).im / ‖m x‖) ∂π = z.im * ∫ x, f x * ‖m x‖ ∂π := by
  obtain ⟨B, hB⟩ := hfb
  set q := ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖m x‖)‖
  have hF := hS.scaledKernel (P := Φ.toNNReal) hm.measurable.norm (fun x ↦ norm_nonneg _)
    (fun x ↦ (hm.norm_le x).trans (Real.le_coe_toNNReal Φ))
  have hh : Measurable fun x ↦ (m x).im / ‖m x‖ :=
    (Complex.measurable_im.comp hm.measurable).div hm.measurable.norm
  have hh₁ (x) : ‖(m x).im / ‖m x‖‖ ≤ 1 := by
    rw [norm_div, norm_norm]
    exact div_le_one_of_le₀ (Complex.abs_im_le_norm _) (norm_nonneg _)
  have h1 := hF.integral_mul_integralTransform hfm hh hB hh₁
  have h2 : integralTransform π (scaledKernel S fun x ↦ ‖m x‖) f = fun x ↦ q * f x := funext hf
  have i1 : Integrable (fun x ↦ f x * ((m x).im / ‖m x‖)) π :=
    .of_bound (hfm.mul hh).aestronglyMeasurable (B * 1) (.of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul (hB x) (hh₁ x) (norm_nonneg _) ((norm_nonneg _).trans (hB x)))
  have i2 : Integrable (fun x ↦ z.im * (f x * ‖m x‖)) π :=
    (Integrable.of_bound (hfm.mul hm.measurable.norm).aestronglyMeasurable (B * Φ)
      (.of_forall fun x ↦ by
        rw [Pi.mul_apply, norm_mul, norm_norm]
        exact mul_le_mul (hB x) (hm.norm_le x) (norm_nonneg _)
          ((norm_nonneg _).trans (hB x)))).const_mul _
  rw [h2] at h1
  simp only [hm.integralTransform_im_div_norm hS, mul_assoc, integral_const_mul] at h1
  have h3 : ∀ x, f x * ((m x).im / ‖m x‖ - z.im * ‖m x‖) =
      f x * ((m x).im / ‖m x‖) - z.im * (f x * ‖m x‖) := fun x ↦ by ring
  simp only [h3] at h1
  rw [integral_sub i1 i2, integral_const_mul] at h1
  linarith

end Saturated

section Uniform

/-- The uniform bounds in the form in which they are used for the scaled kernel. -/
@[blueprint "lem:qve-scale"
  (title := /-- Common scale of the solution -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ such that for all data as in \cref{prop:qve-bounds} and $t=1+|z|$, $\frac1{Ct}\le|m_x|\le\frac Ct$ and $\frac tC\int\operatorname{Im}m\,d\pi\le\frac{\operatorname{Im}m_x}{|m_x|}$ for all $x$. In particular $\operatorname{Im}m_x>0$ for all $x$ if $\int\operatorname{Im}m\,d\pi>0$. -/)
  (proof := /-- Rewrite \cref{prop:qve-bounds} and replace the constant by its square. -/)
  (latexEnv := "lemma")]
theorem exists_forall_isBoundedSolution_scale (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → (∀ x, |a x| ≤ A) →
      IsBoundedSolution (profileKernel π S) a Φ z m → ∀ x,
        (C * (1 + ‖z‖))⁻¹ ≤ ‖m x‖ ∧ ‖m x‖ ≤ C / (1 + ‖z‖) ∧
        (1 + ‖z‖) / C * ∫ y, (m y).im ∂π ≤ (m x).im / ‖m x‖ ∧
        (0 < ∫ y, (m y).im ∂π → 0 < (m x).im) := by
  obtain ⟨C, hC, h⟩ := exists_forall_isBoundedSolution_bounds.{u} M A Φ ρ L
  lift C to ℝ≥0 using zero_le_one.trans hC
  have hC0 : (0 : ℝ) < C := zero_lt_one.trans_le hC
  have hCC : (C : ℝ) ≤ C ^ 2 := by nlinarith
  refine ⟨C ^ 2, one_le_pow₀ (by exact_mod_cast hC), fun {X _ π _ S a z m} hS hp ha hm x ↦ ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := h hS hp ha hm x
  have ht : 0 < 1 + ‖z‖ := by positivity
  have hmx : 0 < ‖m x‖ := norm_pos_iff.2 (hm.ne_zero x)
  push_cast
  refine ⟨?_, ?_, ?_, fun h0 ↦ pos_of_mul_pos_right (h0.trans_le h3) hC0.le⟩
  · rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc 1 ≤ C * ((1 + ‖z‖) * ‖m x‖) := h1
      _ ≤ C ^ 2 * ((1 + ‖z‖) * ‖m x‖) := by gcongr
      _ = _ := by ring
  · rw [le_div_iff₀ ht, mul_comm]
    exact h2.trans hCC
  · rw [le_div_iff₀ hmx, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc (1 + ‖z‖) * (∫ y, (m y).im ∂π) * ‖m x‖ = (1 + ‖z‖) * ‖m x‖ * ∫ y, (m y).im ∂π := by ring
      _ ≤ C * (C * (m x).im) := mul_le_mul h2 h3 (integral_nonneg hm.im_nonneg) hC0.le
      _ = _ := by ring

/-- The gap constant of a scaled kernel does not depend on the common scale. -/
@[blueprint "lem:scaled-gap-constant"
  (title := /-- Scale invariance of the gap constant -/)
  (statement := /-- For $C,t>0$ and $M,\rho\ge0$, $\frac{((Ct)^{-2L}\rho)^3}{L((C/t)^2M)^{3L}}=\frac{\rho^3}{L(C^4M)^{3L}}$. -/)
  (proof := /-- All powers of $t$ cancel. -/)
  (latexEnv := "lemma")]
private theorem gap_constant {C t M ρ : ℝ} (hC : 0 < C) (ht : 0 < t) (hM : 0 < M) {L : ℕ}
    (hL : L ≠ 0) : ((((C * t)⁻¹ ^ 2) ^ L * ρ) ^ 3) / (L * ((C / t) ^ 2 * M) ^ (3 * L)) =
      ρ ^ 3 / (L * (C ^ 4 * M) ^ (3 * L)) := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL
  simp only [mul_pow, div_pow, inv_pow, ← pow_mul, mul_inv]
  field_simp
  ring

/-- The bounds for the Perron eigenfunction of a scaled kernel do not depend on the common scale. -/
@[blueprint "lem:scaled-eigenfunction-constants"
  (title := /-- Scale invariance of the eigenfunction bounds -/)
  (statement := /-- For $C,t,M,\rho>0$, $\frac{((Ct)^{-2L}\rho)^2}{((C/t)^2M)^{2L}}=\frac{\rho^2}{(C^4M)^{2L}}$ and $\frac{((C/t)^2M)^L}{(Ct)^{-2L}\rho}=\frac{(C^4M)^L}\rho$. -/)
  (proof := /-- All powers of $t$ cancel. -/)
  (latexEnv := "lemma")]
private theorem eigenfunction_constants {C t M ρ : ℝ} (hC : 0 < C) (ht : 0 < t) (hM : 0 < M)
    (hρ : 0 < ρ) (L : ℕ) :
    (((C * t)⁻¹ ^ 2) ^ L * ρ) ^ 2 / ((C / t) ^ 2 * M) ^ (2 * L) = ρ ^ 2 / (C ^ 4 * M) ^ (2 * L) ∧
      ((C / t) ^ 2 * M) ^ L / (((C * t)⁻¹ ^ 2) ^ L * ρ) = (C ^ 4 * M) ^ L / ρ := by
  constructor <;>
  · simp only [mul_pow, div_pow, inv_pow, ← pow_mul, mul_inv]
    field_simp
    ring

/-- A lower bound for a number whose power is bounded below. -/
@[blueprint "lem:scaled-norm-lower"
  (title := /-- Lower bound for the norm from a power -/)
  (statement := /-- Let $C,t,\rho>0$, $q\ge0$, $L\ge1$ and $(Ct)^{-2L}\rho\le q^L$. Then $1\le C^2(1+\rho^{-1})t^2q$. -/)
  (proof := /-- For $y=(Ct)^2q$ one has $y^L\ge\rho$. If $y<1$ then $y\ge y^L\ge\rho$. -/)
  (latexEnv := "lemma")]
private theorem one_le_of_pow_scale {C t ρ q : ℝ} (hC : 0 < C) (ht : 0 < t) (hρ : 0 < ρ)
    (hq : 0 ≤ q) {L : ℕ} (hL : L ≠ 0) (h : ((C * t)⁻¹ ^ 2) ^ L * ρ ≤ q ^ L) :
    1 ≤ C ^ 2 * (1 + ρ⁻¹) * (t ^ 2 * q) := by
  set y := (C * t) ^ 2 * q with hy
  have hy₀ : 0 ≤ y := by positivity
  have h1 : ρ ≤ y ^ L := by
    calc ρ = ((C * t) ^ 2) ^ L * (((C * t)⁻¹ ^ 2) ^ L * ρ) := by
          simp only [inv_pow]; field_simp
      _ ≤ ((C * t) ^ 2) ^ L * q ^ L := by gcongr
      _ = y ^ L := (mul_pow _ _ _).symm
  have h2 : 1 ≤ (1 + ρ⁻¹) * y := by
    rcases le_total 1 y with h3 | h3
    · nlinarith [mul_nonneg (inv_pos.2 hρ).le hy₀]
    · have h4 := mul_le_mul_of_nonneg_left (h1.trans (pow_le_of_le_one hy₀ h3 hL)) (inv_pos.2 hρ).le
      rw [inv_mul_cancel₀ hρ.ne'] at h4
      linarith
  calc 1 ≤ (1 + ρ⁻¹) * y := h2
    _ = _ := by rw [hy]; ring

/-- **Spectrum of the operator `F`** at a bounded solution with positive density. The norm of `F` is
at most `1` and comparable to `(1 + ‖z‖)⁻²`, its Perron eigenfunction is comparable to `1`, and it has
a relative spectral gap. The constant depends on the model parameters only. -/
@[blueprint "prop:qve-saturated-spectrum"
  (title := /-- Spectrum of the saturated operator -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$, \cref{def:qve-profile}, whose kernel $\kappa$ is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, let $|a|\le A$, and let $m$ be a bounded solution at $z$ with $|m|\le\Phi$, \cref{def:qve-bounded-solution}, and $\int\operatorname{Im}m\,d\pi>0$. Then the operator $F$ of $S^{(|m|)}$, \cref{def:scaled-kernel}, satisfies $\|F\|\le1$ and $C^{-1}\le(1+|z|)^2\|F\|\le C$, and there is a measurable $f$ with $C^{-1}\le f\le C$, $\int f^2\,d\pi=1$, $Ff=\|F\|f$ at every point, and $\|Fu\|\le(1-C^{-1})\|F\|\|u\|$ for all $u\in L^2(\pi;\mathbb C)$ with $\int fu\,d\pi=0$. -/)
  (proof := /-- By \cref{lem:qve-scale} the function $|m|$ is comparable to $1/(1+|z|)$, so \cref{lem:scaled-kernel-profile,lem:scaled-kernel-primitive} apply with $c/P$ bounded below. Use \cref{thm:perron-kernel,thm:gap-uniform,lem:primitive-norm-lower,lem:scaled-norm-lower}; the constants are scale invariant, \cref{lem:scaled-gap-constant,lem:scaled-eigenfunction-constants}. The bound $\|F\|\le1$ is \cref{lem:qve-saturated-norm}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_saturated_spectrum (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → (∀ x, |a x| ≤ A) →
      IsBoundedSolution (profileKernel π S) a Φ z m → 0 < ∫ y, (m y).im ∂π →
        ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖m x‖)‖ ≤ 1 ∧
        1 ≤ C * ((1 + ‖z‖) ^ 2 * ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖m x‖)‖) ∧
        (1 + ‖z‖) ^ 2 * ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖m x‖)‖ ≤ C ∧
        ∃ f : X → ℝ, Measurable f ∧ (∀ x, C⁻¹ ≤ f x ∧ f x ≤ C) ∧ ∫ x, f x ^ 2 ∂π = 1 ∧
          (∀ x, ∫ y, scaledKernel S (fun x ↦ ‖m x‖) x y * f y ∂π =
            ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖m x‖)‖ * f x) ∧
          ∀ u : Lp ℂ 2 π, ∫ x, (f x : ℂ) * u x ∂π = 0 →
            ‖integralOperator ℂ π (scaledKernel S fun x ↦ ‖m x‖) u‖ ≤
              (1 - C⁻¹) * ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖m x‖)‖ * ‖u‖ := by
  obtain ⟨C, hC, h⟩ := exists_forall_isBoundedSolution_scale.{u} M A Φ ρ L
  have hC0 : (0 : ℝ) < C := by exact_mod_cast zero_lt_one.trans_le hC
  set r := ρ.toReal with hrdef
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  set K₁ := C ^ 2 * M + C ^ 2 * (1 + r⁻¹)
  set K₂ := (C ^ 4 * M) ^ (2 * L) / r ^ 2 + (C ^ 4 * M) ^ L / r
  set K₃ := L * (C ^ 4 * M) ^ (3 * L) / r ^ 3
  refine ⟨1 + K₁ + K₂ + K₃, by linarith [show 0 ≤ K₁ + K₂ + K₃ by positivity], ?_⟩
  intro X _ π _ S a z m hS hp ha hm hpos
  obtain ⟨x₀⟩ : Nonempty X := π.nonempty_of_neZero
  have := hS.isFiniteKernel
  have hr₀ : 0 < r := hp.toReal_pos
  have hM : 0 < (M : ℝ) := (hS.norm_integralOperator_pos (𝕜 := ℝ)
    (hS.isUniformlyPrimitive hp)).trans_le hS.norm_integralOperator_le
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp.ne_zero
  have hb := h hS hp ha hm
  set t : ℝ := 1 + ‖z‖
  have ht : 0 < t := by positivity
  have hc : 0 < (C * t)⁻¹ := by positivity
  let P : ℝ≥0 := ⟨C / t, by positivity⟩
  have hF := hS.scaledKernel (P := P) hm.measurable.norm (fun x ↦ norm_nonneg _) fun x ↦ (hb x).2.1
  have hprim := hS.isUniformlyPrimitive_scaledKernel (P := P) hp hm.measurable.norm hc
    (fun x ↦ (hb x).1) fun x ↦ (hb x).2.1
  rw [← hrdef] at hprim
  have hPM : ((P ^ 2 * M : ℝ≥0) : ℝ) = (C / t) ^ 2 * M := by push_cast; rfl
  have hle := hF.norm_integralOperator_le (𝕜 := ℝ)
  have hlow := hF.le_norm_integralOperator_pow (𝕜 := ℝ) hprim
  obtain ⟨f, hfm, hf₀, hf₁, hkf, hfb⟩ :=
    hF.exists_perron_eigenfunction hF.nonneg hF.symm hprim
  have hgap := fun u : Lp ℂ 2 π ↦
    hF.norm_integralOperator_apply_le (u := u) hF.nonneg hF.symm hprim hfm hf₀ hf₁ hkf
  rw [hPM] at hle
  simp only [hPM, (eigenfunction_constants hC0 ht hM hr₀ L).1,
    (eigenfunction_constants hC0 ht hM hr₀ L).2] at hfb
  simp only [hPM, gap_constant hC0 ht hM hp.ne_zero, norm_integralOperator_eq_real (𝕜 := ℂ)] at hgap
  set q := ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖m x‖)‖
  have hq : 0 ≤ q := norm_nonneg _
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have hK₃ : 0 < K₃ := by positivity
  refine ⟨?_, ?_, ?_, f, hfm, fun x ↦ ⟨?_, ?_⟩, hf₁, hkf, fun u hu ↦ ?_⟩
  · simpa using hm.norm_saturated_le ℝ hS (θ := 0) (fun x ↦ (hb x).2.2.2 hpos) zero_le_one
      fun x ↦ by
        have := hm.im_param_nonneg; rw [zero_mul]; positivity
  · have h1 := one_le_of_pow_scale hC0 ht hr₀ hq hp.ne_zero hlow
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith [show 0 ≤ (C : ℝ) ^ 2 * M by positivity]
  · calc t ^ 2 * q ≤ t ^ 2 * (((C : ℝ) / t) ^ 2 * M) := by gcongr
      _ = (C : ℝ) ^ 2 * M := by field_simp
      _ ≤ _ := by linarith [show 0 ≤ (C : ℝ) ^ 2 * (1 + r⁻¹) by positivity]
  · refine le_trans ?_ (hfb x).1
    rw [← inv_div]
    refine inv_anti₀ (by positivity) ?_
    linarith [show 0 ≤ ((C : ℝ) ^ 4 * M) ^ L / r by positivity]
  · refine (hfb x).2.trans ?_
    linarith [show 0 ≤ ((C : ℝ) ^ 4 * M) ^ (2 * L) / r ^ 2 by positivity]
  · refine (hgap u hu).trans ?_
    gcongr
    rw [← inv_div]
    exact inv_anti₀ hK₃ (by linarith)

/-! ### The inverse of the linearised equation -/

/-- The inverse of the rotated operator `‖m‖² / m² - F`. -/
@[blueprint "lem:qve-rotated-inverse"
  (title := /-- Inverse of the rotated saturated operator -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$, \cref{def:qve-profile}, whose kernel $\kappa$ is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, let $|a|\le A$, and let $m$ be a bounded solution at $z$ with $|m|\le\Phi$, \cref{def:qve-bounded-solution}, and $\int\operatorname{Im}m\,d\pi>0$. Then the operator $U-F$ on $L^2(\pi;\mathbb C)$ is invertible, where $U$ is the multiplication by $|m|^2/m^2$ and $F$ the operator of $S^{(|m|)}$, \cref{def:scaled-kernel}, and $\|(U-F)^{-1}\|\le C\left((1+|z|)\int\operatorname{Im}m\,d\pi\right)^{-2}$. -/)
  (proof := /-- By \cref{lem:phase-separation,lem:qve-scale}, $|1-|m|^2/m^2|\ge2\operatorname{Im}m/|m|$ is bounded below by a multiple of $(1+|z|)\int\operatorname{Im}m\,d\pi$. Apply \cref{lem:scaled-kernel-inverse,lem:scaled-gap-constant}, with the bound for the norm from \cref{lem:qve-saturated-norm}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_isUnit_sub_saturated (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → (∀ x, |a x| ≤ A) →
      IsBoundedSolution (profileKernel π S) a Φ z m → 0 < ∫ y, (m y).im ∂π →
        IsUnit (mulOperator π (fun x ↦ (‖m x‖ * ‖m x‖ : ℝ) / (m x * m x)) -
          integralOperator ℂ π (scaledKernel S fun x ↦ ‖m x‖)) ∧
        ‖Ring.inverse (mulOperator π (fun x ↦ (‖m x‖ * ‖m x‖ : ℝ) / (m x * m x)) -
          integralOperator ℂ π (scaledKernel S fun x ↦ ‖m x‖))‖ ≤
          C / ((1 + ‖z‖) * ∫ y, (m y).im ∂π) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_forall_isBoundedSolution_scale.{u} M A Φ ρ L
  have hC0 : (0 : ℝ) < C := by exact_mod_cast zero_lt_one.trans_le hC
  set K := 10 * C ^ 2 * (L * (C ^ 4 * M) ^ (3 * L) / ρ.toReal ^ 3)
  refine ⟨1 + K, by linarith [show 0 ≤ K by positivity], ?_⟩
  intro X _ π _ S a z m hS hp ha hm hpos
  have := hS.isFiniteKernel
  have hr₀ : 0 < ρ.toReal := hp.toReal_pos
  have hM : 0 < (M : ℝ) := (hS.norm_integralOperator_pos (𝕜 := ℝ)
    (hS.isUniformlyPrimitive hp)).trans_le hS.norm_integralOperator_le
  have hb := h hS hp ha hm
  set t : ℝ := 1 + ‖z‖
  set v := ∫ y, (m y).im ∂π
  have ht : 0 < t := by positivity
  let P : ℝ≥0 := ⟨C / t, by positivity⟩
  have hn (x) : 0 < ‖m x‖ := norm_pos_iff.2 (hm.ne_zero x)
  have him (x) : 0 < (m x).im := (hb x).2.2.2 hpos
  have hT : ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖m x‖)‖ ≤ 1 := by
    simpa using hm.norm_saturated_le ℝ hS (θ := 0) him zero_le_one fun x ↦ by
      have := hm.im_param_nonneg; rw [zero_mul]; positivity
  have hs : 0 < 2 * (t / C * v) := by positivity
  obtain ⟨h1, h2⟩ := hS.isUnit_mulOperator_sub_scaledKernel (P := P) hp hm.measurable.norm
    (c := (C * t)⁻¹) (by positivity) (fun x ↦ (hb x).1) (fun x ↦ (hb x).2.1) hT
    (d := fun x ↦ (‖m x‖ * ‖m x‖ : ℝ) / (m x * m x))
    ((Complex.measurable_ofReal.comp (hm.measurable.norm.mul hm.measurable.norm)).div
      (hm.measurable.mul hm.measurable))
    (fun x ↦ by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_self (mul_pos (hn x) (hn x)).ne')
    hs fun x ↦
      le_trans (by linarith [(hb x).2.2.1]) (im_div_norm_add_le (hm.ne_zero x) (hm.ne_zero x))
  refine ⟨h1, h2.trans ?_⟩
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp.ne_zero
  have hPe : (P : ℝ) = C / t := rfl
  rw [hPe, gap_constant hC0 ht hM hp.ne_zero]
  calc _ = K / (t * v) ^ 2 := by simp only [K]; field_simp; norm_num
    _ ≤ _ := by gcongr; linarith

/-- Conjugation of the linearised operator to the rotated saturated operator. -/
@[blueprint "lem:qve-linearisation-conjugation"
  (title := /-- Conjugation of the linearised operator -/)
  (statement := /-- Let $\pi$ be a probability measure, $S$ a profile, \cref{def:qve-profile}, and $m\colon X\to\mathbb C$ measurable with $0<c\le|m|\le P$. With $F$ the operator of $S^{(|m|)}$, \cref{def:scaled-kernel}, $\kappa$ the operator of $S$, and multiplication operators denoted by their functions, $1-m^2\kappa=\frac{m^2}{|m|}\left(\frac{|m|^2}{m^2}-F\right)\frac1{|m|}$. -/)
  (proof := /-- By \cref{lem:multiplication-operator-mul,lem:multiplication-operator-one} the first term on the right is the identity. For the second use \cref{lem:scaled-kernel-transform,lem:integral-operator-coe,lem:multiplication-operator-coe}. -/)
  (latexEnv := "lemma")]
private theorem one_sub_mul_eq {X : Type*} [MeasurableSpace X] {π : Measure X}
    [IsProbabilityMeasure π] {S : X → X → ℝ} {M P : ℝ≥0} {c : ℝ} {m : X → ℂ} (hS : IsProfile π S M)
    (hm : Measurable m) (hc : 0 < c) (hcm : ∀ x, c ≤ ‖m x‖) (hmP : ∀ x, ‖m x‖ ≤ P) :
    1 - mulOperator π (fun x ↦ m x ^ 2) * integralOperator ℂ π S =
      mulOperator π (fun x ↦ m x ^ 2 / (‖m x‖ : ℂ)) *
        (mulOperator π (fun x ↦ (‖m x‖ * ‖m x‖ : ℝ) / (m x * m x)) -
          integralOperator ℂ π (scaledKernel S fun x ↦ ‖m x‖)) *
        mulOperator π (fun x ↦ (‖m x‖ : ℂ)⁻¹) := by
  have hn (x) : 0 < ‖m x‖ := hc.trans_le (hcm x)
  have hne (x) : (‖m x‖ : ℂ) ≠ 0 := by exact_mod_cast (hn x).ne'
  have hm0 (x) : m x ≠ 0 := norm_pos_iff.1 (hn x)
  have hF := hS.scaledKernel hm.norm (fun x ↦ norm_nonneg _) hmP
  have bd {d : X → ℂ} (hd : Measurable d) {B : ℝ} (h : ∀ x, ‖d x‖ ≤ B) : MemLp d ∞ π :=
    memLp_top_of_bound hd.aestronglyMeasurable B (.of_forall h)
  have hN : Measurable fun x ↦ (‖m x‖ : ℂ) := Complex.measurable_ofReal.comp hm.norm
  have h₁ : MemLp (fun x ↦ m x ^ 2 / (‖m x‖ : ℂ)) ∞ π := bd ((hm.pow_const 2).div hN) (B := P)
    fun x ↦ by
      rw [norm_div, norm_pow, Complex.norm_real, norm_norm, sq, mul_div_cancel_right₀ _ (hn x).ne']
      exact hmP x
  have h₂ : MemLp (fun x ↦ (‖m x‖ * ‖m x‖ : ℝ) / (m x * m x)) ∞ π :=
    bd ((Complex.measurable_ofReal.comp (hm.norm.mul hm.norm)).div (hm.mul hm)) (B := 1) fun x ↦ by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (div_self (mul_pos (hn x) (hn x)).ne').le
  have h₃ : MemLp (fun x ↦ (‖m x‖ : ℂ)⁻¹) ∞ π := bd hN.inv (B := c⁻¹) fun x ↦ by
    rw [norm_inv, Complex.norm_real, norm_norm]
    exact inv_anti₀ hc (hcm x)
  have h₄ : MemLp (fun x ↦ m x ^ 2) ∞ π := bd (hm.pow_const 2) (B := P ^ 2) fun x ↦ by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hmP x) 2
  have h₁₂ : MemLp (fun x ↦ m x ^ 2 / (‖m x‖ : ℂ) * ((‖m x‖ * ‖m x‖ : ℝ) / (m x * m x))) ∞ π :=
    h₁.fun_mul h₂
  have e : (fun x ↦ m x ^ 2 / (‖m x‖ : ℂ) * ((‖m x‖ * ‖m x‖ : ℝ) / (m x * m x)) *
      (‖m x‖ : ℂ)⁻¹) = fun _ ↦ 1 := funext fun x ↦ by
    have h5 := hne x
    have h6 := hm0 x
    push_cast
    field_simp
  rw [mul_sub, sub_mul, mulOperator_mul h₁ h₂, mulOperator_mul h₁₂ h₃, e, mulOperator_one]
  congr 1
  ext1 u
  refine Lp.ext ?_
  filter_upwards [coeFn_mulOperator h₄ (integralOperator ℂ π S u),
    coeFn_integralOperator hS.memLp_uncurry u,
    coeFn_mulOperator h₁ (integralOperator ℂ π (QVE.scaledKernel S fun x ↦ ‖m x‖)
      (mulOperator π (fun x ↦ (‖m x‖ : ℂ)⁻¹) u)),
    coeFn_integralOperator hF.memLp_uncurry (mulOperator π (fun x ↦ (‖m x‖ : ℂ)⁻¹) u)]
    with x k₁ k₂ k₃ k₄
  have k₅ : integralTransform π S (fun y ↦ ‖m y‖ • ((‖m y‖ : ℂ)⁻¹ * u y)) x =
      integralTransform π S u x := integral_congr_ae (.of_forall fun y ↦ by
    simp only [Complex.real_smul, mul_inv_cancel_left₀ (hne y)])
  simp only [mul_apply_eq_comp, k₁, k₂, k₃, k₄]
  rw [integralTransform_congr_ae (coeFn_mulOperator h₃ u), integralTransform_scaledKernel, k₅,
    Complex.real_smul]
  have h5 := hne x
  field_simp

/-- **The inverse of the linearised equation in `L²(π)`.** At a bounded solution with positive
density the operator `1 - m² κ` is invertible, with a bound that is quadratic in the inverse
density and otherwise depends on the model parameters only. -/
@[blueprint "thm:qve-linearised-inverse"
  (title := /-- Inverse of the linearised equation in L² -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$, \cref{def:qve-profile}, whose kernel $\kappa$ is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, let $|a|\le A$, and let $m$ be a bounded solution at $z$ with $|m|\le\Phi$, \cref{def:qve-bounded-solution}, and $\int\operatorname{Im}m\,d\pi>0$. Then the operator $1-m^2\kappa$ on $L^2(\pi;\mathbb C)$ is invertible, where $\kappa$ also denotes the operator of $S$, \cref{def:integral-operator}, and $m^2$ the multiplication operator, \cref{def:multiplication-operator}, and $\|(1-m^2\kappa)^{-1}\|\le C\left(\int\operatorname{Im}m\,d\pi\right)^{-2}$. -/)
  (proof := /-- By \cref{lem:qve-linearisation-conjugation} the operator is conjugate, up to multiplications, to the one in \cref{lem:qve-rotated-inverse}. The multiplications are invertible, \cref{lem:multiplication-operator-unit}, and those by $|m|/m^2$ and $|m|$ have norms at most $C(1+|z|)$ and $C/(1+|z|)$, by \cref{lem:qve-scale,lem:multiplication-operator-norm}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_inverse_le (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → (∀ x, |a x| ≤ A) →
      IsBoundedSolution (profileKernel π S) a Φ z m → 0 < ∫ y, (m y).im ∂π →
        IsUnit (1 - mulOperator π (fun x ↦ m x ^ 2) * integralOperator ℂ π S) ∧
        ‖Ring.inverse (1 - mulOperator π (fun x ↦ m x ^ 2) * integralOperator ℂ π S)‖ ≤
          C / (∫ y, (m y).im ∂π) ^ 2 := by
  obtain ⟨C₁, hC₁, h⟩ := exists_forall_isBoundedSolution_scale.{u} M A Φ ρ L
  obtain ⟨C₂, hC₂, h'⟩ := exists_forall_isUnit_sub_saturated.{u} M A Φ ρ L
  have hC0 : (1 : ℝ) ≤ C₁ := by exact_mod_cast hC₁
  have hC0' : (0 : ℝ) < C₁ := zero_lt_one.trans_le hC0
  refine ⟨C₁ ^ 2 * C₂, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC0) hC₂, ?_⟩
  intro X _ π _ S a z m hS hp ha hm hpos
  have hb := h hS hp ha hm
  obtain ⟨hu, hi⟩ := h' hS hp ha hm hpos
  set t : ℝ := 1 + ‖z‖
  have ht : 1 ≤ t := by simp only [t]; linarith [norm_nonneg z]
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let P : ℝ≥0 := ⟨C₁ / t, by positivity⟩
  have hc : 0 < (C₁ * t)⁻¹ := by positivity
  have key := one_sub_mul_eq (P := P) hS hm.measurable hc (fun x ↦ (hb x).1) fun x ↦ (hb x).2.1
  have hn (x) : (‖m x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hm.ne_zero x)
  have hN : Measurable fun x ↦ (‖m x‖ : ℂ) := Complex.measurable_ofReal.comp hm.measurable.norm
  have hN' (x) : ‖(‖m x‖ : ℂ)‖ ≤ C₁ / t := by simpa using (hb x).2.1
  have hI (x) : ‖(‖m x‖ : ℂ)⁻¹‖ ≤ C₁ * t := by
    rw [norm_inv, Complex.norm_real, norm_norm]
    exact inv_le_of_inv_le₀ (by positivity) (hb x).1
  have e₁ (x) : ‖m x ^ 2 / (‖m x‖ : ℂ)‖ = ‖(‖m x‖ : ℂ)‖ := by
    have := norm_ne_zero_iff.2 (hm.ne_zero x)
    rw [norm_div, norm_pow, Complex.norm_real, norm_norm]; field_simp
  have e₂ (x) : ‖(‖m x‖ : ℂ) / m x ^ 2‖ = ‖(‖m x‖ : ℂ)⁻¹‖ := by
    rw [← inv_div, norm_inv, e₁, norm_inv]
  have m₁ := (hm.measurable.pow_const 2).div hN
  have m₂ := hN.div (hm.measurable.pow_const 2)
  obtain ⟨u₁, h₁, h₁'⟩ := exists_units_mulOperator (μ := π) m₁ m₂ (fun x ↦ (e₁ x).trans_le (hN' x))
    (fun x ↦ (e₂ x).trans_le (hI x)) fun x ↦ by
      have h5 := hn x; have h6 := hm.ne_zero x; simp only [Pi.div_apply]; field_simp
  obtain ⟨u₃, h₃, h₃'⟩ :=
    exists_units_mulOperator (μ := π) hN.inv hN hI hN' fun x ↦ inv_mul_cancel₀ (hn x)
  obtain ⟨u₂, h₂⟩ := hu
  rw [← h₂, Ring.inverse_unit] at hi
  have key' : 1 - mulOperator π (fun x ↦ m x ^ 2) * integralOperator ℂ π S =
      ((u₁ * u₂ * u₃ : (Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π)ˣ) : Lp ℂ 2 π →L[ℂ] Lp ℂ 2 π) := by
    rw [key, Units.val_mul, Units.val_mul, h₁, h₂, h₃]; rfl
  refine ⟨key' ▸ Units.isUnit _, ?_⟩
  rw [key', Ring.inverse_unit, mul_inv_rev, mul_inv_rev, Units.val_mul, Units.val_mul, h₁', h₃']
  have hv₀ : 0 < ∫ y, (m y).im ∂π := hpos
  calc _ ≤ C₁ / t * (C₂ / (t * ∫ y, (m y).im ∂π) ^ 2 * (C₁ * t)) := by
        refine (norm_mul_le _ _).trans (mul_le_mul (norm_mulOperator_le hN (by positivity) hN')
          ((norm_mul_le _ _).trans (mul_le_mul hi (norm_mulOperator_le m₂ (by positivity)
            fun x ↦ (e₂ x).trans_le (hI x)) (norm_nonneg _) (by positivity))) (norm_nonneg _)
          (by positivity))
    _ = C₁ ^ 2 * C₂ / (∫ y, (m y).im ∂π) ^ 2 / t ^ 2 := by field_simp
    _ ≤ _ := div_le_self (by positivity) (one_le_pow₀ ht)

/-- The a priori bound for the linearised equation. -/
@[blueprint "lem:qve-linearised-apriori"
  (title := /-- A priori bound for the linearised equation -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$, \cref{def:qve-profile}, whose kernel $\kappa$ is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, let $|a|\le A$, and let $m$ be a bounded solution at $z$ with $|m|\le\Phi$, \cref{def:qve-bounded-solution}, and $\int\operatorname{Im}m\,d\pi>0$. If $h$ is bounded and measurable and $\left|h_x-m_x^2\int h\,d\kappa_x\right|\le W$ for all $x$, then $|h_x|\le C\left(\int\operatorname{Im}m\,d\pi\right)^{-2}W$ for all $x$. -/)
  (proof := /-- Apply \cref{prop:qve-linear-estimate} with $g_1=g_2=m$ and $\delta=0$, with the scale from \cref{lem:qve-scale} and the superharmonicity from \cref{lem:qve-bounded-superharmonic}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_norm_le_of_sub_sq_mul (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → (∀ x, |a x| ≤ A) →
      IsBoundedSolution (profileKernel π S) a Φ z m → 0 < ∫ y, (m y).im ∂π →
        ∀ (h : X → ℂ) (W : ℝ), Measurable h → (∃ B, ∀ x, ‖h x‖ ≤ B) →
          (∀ x, ‖h x - m x ^ 2 * ∫ y, h y ∂profileKernel π S x‖ ≤ W) →
          ∀ x, ‖h x‖ ≤ C / (∫ y, (m y).im ∂π) ^ 2 * W := by
  obtain ⟨C₁, hC₁, h⟩ := exists_forall_isBoundedSolution_scale.{u} M A Φ ρ L
  have hC0 : (0 : ℝ) < C₁ := by exact_mod_cast zero_lt_one.trans_le hC₁
  obtain ⟨C₂, hC₂, h'⟩ := exists_forall_norm_le_of_div_sub_eq.{u} M C₁
    (q := ((C₁ : ℝ) ^ 2)⁻¹) (by positivity) ρ L
  refine ⟨1 + C₁ ^ 4 * C₂, by linarith [show 0 ≤ C₁ ^ 4 * C₂ by positivity], ?_⟩
  intro X _ π _ S a z m hS hp ha hm hpos h₀ W hh hhb hW x₀
  have := hS.isFiniteKernel
  have hb := h hS hp ha hm
  set t : ℝ := 1 + ‖z‖
  set v := ∫ y, (m y).im ∂π
  have ht : 1 ≤ t := by simp only [t]; linarith [norm_nonneg z]
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  let P : ℝ≥0 := ⟨C₁ / t, by positivity⟩
  have hP : (P : ℝ) = C₁ / t := rfl
  have hn (x) : 0 < ‖m x‖ := norm_pos_iff.2 (hm.ne_zero x)
  have him (x) : 0 < (m x).im := (hb x).2.2.2 hpos
  have hs : 0 < 2 * (t / C₁ * v) := by positivity
  have hW₀ : 0 ≤ W := (norm_nonneg _).trans (hW x₀)
  have hle := hm.norm_sq_mul_integral_im_le
  have key := h' hS hp hm.measurable hm.measurable hh ⟨Φ, fun x ↦ ⟨hm.norm_le x, hm.norm_le x⟩⟩ hhb
    him him (p := P) (δ := 0) (E := (C₁ * t) ^ 2 * W) (by exact_mod_cast div_pos hC0 ht0)
    (by exact_mod_cast div_le_self hC0.le ht) (fun x ↦ ?_) (fun x ↦ ?_) le_rfl hs
    (by rw [mul_zero]; positivity) hle
    (fun x ↦ by simpa using hle x) (fun x ↦ by linarith [(hb x).2.2.1]) (fun x ↦ ?_) x₀
  · refine key.trans ?_
    calc _ = C₁ ^ 4 * C₂ / v ^ 2 * W / 4 := by field_simp; ring
      _ ≤ C₁ ^ 4 * C₂ / v ^ 2 * W := div_le_self (by positivity) (by norm_num)
      _ ≤ _ := by gcongr; linarith
  · rw [hP, ← sq]
    refine (le_of_eq ?_).trans (pow_le_pow_left₀ (by positivity) (hb x).1 2)
    field_simp
  · rw [hP, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb x).2.1 2
  · have e : h₀ x / (m x * m x) - ∫ y, h₀ y ∂profileKernel π S x =
        (m x)⁻¹ ^ 2 * (h₀ x - m x ^ 2 * ∫ y, h₀ y ∂profileKernel π S x) := by
      have := hm.ne_zero x; field_simp
    rw [e, norm_mul, norm_pow, norm_inv]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ 2) (hW x) (norm_nonneg _) (by positivity)
    exact inv_le_of_inv_le₀ (by positivity) (hb x).1

/-- Existence for the linearised equation, if the rotated saturated operator is invertible. -/
-- leanbrowse: supporting = existence
@[blueprint "lem:qve-linearised-existence"
  (title := /-- Existence for the linearised equation -/)
  (statement := /-- Let $\pi$ be a probability measure, $S$ a profile with kernel $\kappa$, \cref{def:qve-profile,def:qve-profile-kernel}, and $m$ a bounded solution at $z$, \cref{def:qve-bounded-solution}, such that the operator $U-F$ on $L^2(\pi;\mathbb C)$ is invertible, where $U$ is the multiplication by $|m|^2/m^2$ and $F$ the operator of $S^{(|m|)}$, \cref{def:scaled-kernel}, and $|m|$ is bounded below. Then for every bounded measurable $w$ there is a bounded measurable $h$ with $h_x-m_x^2\int h\,d\kappa_x=w_x$ for all $x$. -/)
  (proof := /-- By \cref{thm:resolvent-bounded-functions} there is a bounded solution $y$ of $\frac{|m|^2}{m^2}y-S^{(|m|)}y=\frac{|m|}{m^2}w$. Put $h=|m|y$ and use \cref{lem:scaled-kernel-transform,lem:profile-kernel-integral}. -/)
  (latexEnv := "lemma")]
theorem exists_sub_sq_mul_eq {X : Type*} [MeasurableSpace X] {π : Measure X}
    [IsProbabilityMeasure π] {S : X → X → ℝ} {M : ℝ≥0} {a : X → ℝ} {z : ℂ} {m : X → ℂ} {Φ c : ℝ}
    (hS : IsProfile π S M) (hm : IsBoundedSolution (profileKernel π S) a Φ z m) (hc : 0 < c)
    (hcm : ∀ x, c ≤ ‖m x‖)
    (hu : IsUnit (mulOperator π (fun x ↦ (‖m x‖ * ‖m x‖ : ℝ) / (m x * m x)) -
      integralOperator ℂ π (scaledKernel S fun x ↦ ‖m x‖))) {w : X → ℂ} (hw : Measurable w)
    (hW : ∃ W, ∀ x, ‖w x‖ ≤ W) :
    ∃ h : X → ℂ, Measurable h ∧ (∃ B, ∀ x, ‖h x‖ ≤ B) ∧
      ∀ x, h x - m x ^ 2 * ∫ y, h y ∂profileKernel π S x = w x := by
  obtain ⟨W, hW⟩ := hW
  have hn (x) : 0 < ‖m x‖ := hc.trans_le (hcm x)
  have hne (x) : (‖m x‖ : ℂ) ≠ 0 := by exact_mod_cast (hn x).ne'
  have hF := hS.scaledKernel (P := Φ.toNNReal) hm.measurable.norm (fun x ↦ norm_nonneg _)
    fun x ↦ (hm.norm_le x).trans (Real.le_coe_toNNReal Φ)
  have hN : Measurable fun x ↦ (‖m x‖ : ℂ) := Complex.measurable_ofReal.comp hm.measurable.norm
  have hU (x) := norm_phase (hm.ne_zero x) (hm.ne_zero x)
  obtain ⟨y, ⟨⟨hy, B, hB⟩, he⟩, -⟩ := hF.existsUnique_sub_integralTransform_eq
    (d := fun x ↦ (‖m x‖ * ‖m x‖ : ℝ) / (m x * m x))
    ((Complex.measurable_ofReal.comp (hm.measurable.norm.mul hm.measurable.norm)).div
      (hm.measurable.mul hm.measurable)) ⟨1, fun x ↦ (hU x).le⟩ one_pos (fun x ↦ (hU x).ge) hu
    (w := fun x ↦ (‖m x‖ : ℂ) / m x ^ 2 * w x) ((hN.div (hm.measurable.pow_const 2)).mul hw)
    ⟨c⁻¹ * W, fun x ↦ by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, norm_norm]
      refine mul_le_mul ?_ (hW x) (norm_nonneg _) (by positivity)
      rw [sq, div_mul_cancel_left₀ (hn x).ne']
      exact inv_anti₀ hc (hcm x)⟩
  refine ⟨fun x ↦ ‖m x‖ * y x, hN.mul hy, ⟨Φ * B, fun x ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [norm_mul, Complex.norm_real, norm_norm]
    exact mul_le_mul (hm.norm_le x) (hB x) (norm_nonneg _) ((norm_nonneg _).trans (hm.norm_le x))
  · have h1 := he x
    have h2 := hne x
    have h3 := hm.ne_zero x
    have h4 : integralTransform π S (fun t ↦ ‖m t‖ • y t) x =
        ∫ t, (‖m t‖ : ℂ) * y t ∂profileKernel π S x := by
      rw [hS.integral_profileKernel, integralTransform]
      simp only [Complex.real_smul]
    rw [integralTransform_scaledKernel, Complex.real_smul, h4] at h1
    push_cast at h1
    field_simp at h1
    linear_combination h1

/-- **The inverse of the linearised equation on bounded functions.** At a bounded solution with positive
density the equation `h - m² κ h = w` has exactly one bounded solution `h` for every bounded `w`, and
`h` is bounded by a constant times the inverse square of the density times the bound for `w`. -/
@[blueprint "thm:qve-linearised-sup"
  (title := /-- Inverse of the linearised equation on bounded functions -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$, \cref{def:qve-profile}, whose kernel $\kappa$ is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, let $|a|\le A$, and let $m$ be a bounded solution at $z$ with $|m|\le\Phi$, \cref{def:qve-bounded-solution}, and $\int\operatorname{Im}m\,d\pi>0$. For every bounded measurable $w\colon X\to\mathbb C$ there is exactly one bounded measurable $h$ with $h_x-m_x^2\int h\,d\kappa_x=w_x$ for all $x$. If $h$ is bounded and measurable and $\left|h_x-m_x^2\int h\,d\kappa_x\right|\le W$ for all $x$, then $|h_x|\le C\left(\int\operatorname{Im}m\,d\pi\right)^{-2}W$ for all $x$. -/)
  (proof := /-- The bound is \cref{lem:qve-linearised-apriori}, and it gives uniqueness. For the existence apply \cref{lem:qve-linearised-existence}, where the operator is invertible by \cref{lem:qve-rotated-inverse} and $|m|$ is bounded below by \cref{lem:qve-scale}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_existsUnique_sub_sq_mul_eq (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → (∀ x, |a x| ≤ A) →
      IsBoundedSolution (profileKernel π S) a Φ z m → 0 < ∫ y, (m y).im ∂π →
        (∀ w : X → ℂ, Measurable w → (∃ W, ∀ x, ‖w x‖ ≤ W) →
          ∃! h : X → ℂ, (Measurable h ∧ ∃ B, ∀ x, ‖h x‖ ≤ B) ∧
            ∀ x, h x - m x ^ 2 * ∫ y, h y ∂profileKernel π S x = w x) ∧
        ∀ (h : X → ℂ) (W : ℝ), Measurable h → (∃ B, ∀ x, ‖h x‖ ≤ B) →
          (∀ x, ‖h x - m x ^ 2 * ∫ y, h y ∂profileKernel π S x‖ ≤ W) →
          ∀ x, ‖h x‖ ≤ C / (∫ y, (m y).im ∂π) ^ 2 * W := by
  obtain ⟨C, hC, hb⟩ := exists_forall_norm_le_of_sub_sq_mul.{u} M A Φ ρ L
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_isBoundedSolution_scale.{u} M A Φ ρ L
  obtain ⟨C₂, -, h'⟩ := exists_forall_isUnit_sub_saturated.{u} M A Φ ρ L
  refine ⟨C, hC, fun {X _ π _ S a z m} hS hp ha hm hpos ↦
    ⟨fun w hw hW ↦ ?_, hb hS hp ha hm hpos⟩⟩
  have := hS.isFiniteKernel
  have hc : 0 < (C₁ * (1 + ‖z‖))⁻¹ := by
    have : (0 : ℝ) < C₁ := by exact_mod_cast zero_lt_one.trans_le hC₁
    positivity
  obtain ⟨h, hhm, hhb, hhe⟩ := exists_sub_sq_mul_eq hS hm hc (fun x ↦ (h₁ hS hp ha hm x).1)
    (h' hS hp ha hm hpos).1 hw hW
  refine ⟨h, ⟨⟨hhm, hhb⟩, hhe⟩, fun g ⟨⟨hgm, hgb⟩, hge⟩ ↦ funext fun x ↦ ?_⟩
  obtain ⟨B, hB⟩ := hhb
  obtain ⟨D, hD⟩ := hgb
  have h1 := hb hS hp ha hm hpos (fun x ↦ g x - h x) 0 (hgm.sub hhm)
    ⟨D + B, fun x ↦ (norm_sub_le _ _).trans (add_le_add (hD x) (hB x))⟩ (fun x ↦ ?_) x
  · rwa [mul_zero, norm_le_zero_iff, sub_eq_zero] at h1
  · rw [integral_sub (.of_bound hgm.aestronglyMeasurable D (.of_forall hD))
      (.of_bound hhm.aestronglyMeasurable B (.of_forall hB)), norm_le_zero_iff]
    linear_combination hge x - hhe x

end Uniform

end QVE

end

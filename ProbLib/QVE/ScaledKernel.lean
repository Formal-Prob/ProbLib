/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Operator.Transfer
public import ProbLib.QVE.Profile

import Architect
import ProbLib.Analysis.CauchySchwarz
import ProbLib.Operator.Perron
import ProbLib.Operator.SchurTest

/-!
# Scaled variance profiles

For a variance profile `S` and a positive function `r` we study the kernel function
`r x * S x y * r y`. The stability of the quadratic vector equation is governed by such kernels:

* for `r = ‖m ·‖` one gets the operator `F` of Ajanki, Erdős and Krüger, see
  `ProbLib.QVE.SaturatedOperator`;
* for `r = √(‖m ·‖ * ‖g ·‖)` one gets the operator that controls the difference of two solutions
  `m` and `g`. Using it for both solutions at once, instead of `F` for one of them, gives stability
  in a ball whose radius is proportional to the imaginary part.

## Main definitions

* `QVE.scaledKernel`.

## Main statements

* `QVE.IsProfile.scaledKernel`, `QVE.IsProfile.isUniformlyPrimitive_scaledKernel`: the scaled kernel
  is a profile, and primitivity is preserved.
* `QVE.IsProfile.norm_integralOperator_scaledKernel_le`: a Schur test with a pair of functions.
* `QVE.IsProfile.isUnit_mulOperator_sub_scaledKernel`: the inverse of a unimodular multiplication
  minus a contractive scaled kernel.
* `QVE.exists_forall_norm_le_of_div_sub_eq`: the linear estimate for differences of solutions.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Lemma 5.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace QVE

universe u

section Scaled

variable {X : Type*} [MeasurableSpace X] {π : Measure X} {S : X → X → ℝ} {M P : ℝ≥0} {c θ : ℝ}
  {r : X → ℝ}

/-- The kernel function `r x * S x y * r y`. -/
@[blueprint "def:scaled-kernel"
  (title := /-- Scaled kernel function -/)
  (statement := /-- For $S\colon X\times X\to\mathbb R$ and $r\colon X\to\mathbb R$ let $S^{(r)}_{xy}=r_xS_{xy}r_y$. -/)]
def scaledKernel (S : X → X → ℝ) (r : X → ℝ) (x y : X) : ℝ := r x * S x y * r y

/-- The transform of the scaled kernel is the transform of the kernel between multiplications. -/
-- leanbrowse: supporting = conjugation
@[blueprint "lem:scaled-kernel-transform"
  (title := /-- Transform of the scaled kernel -/)
  (statement := /-- For the kernel function of \cref{def:scaled-kernel} and the transform of \cref{def:integral-transform}, $S^{(r)}u=r\,S(ru)$ at every point. -/)
  (proof := /-- The factor $r_x$ does not depend on the integration variable. -/)
  (latexEnv := "lemma")]
theorem integralTransform_scaledKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : X → E) (x : X) : integralTransform π (scaledKernel S r) u x =
      r x • integralTransform π S (fun y ↦ r y • u y) x := by
  rw [integralTransform, integralTransform, ← integral_smul]
  exact integral_congr_ae (.of_forall fun y ↦ by simp only [scaledKernel, smul_smul, mul_assoc])

/-- A bounded scaling of a profile is a profile. -/
@[blueprint "lem:scaled-kernel-profile"
  (title := /-- Scaled profiles are profiles -/)
  (statement := /-- If $S$ is a profile with bound $M$, \cref{def:qve-profile}, and $r$ is measurable with $0\le r\le P$, then $S^{(r)}$, \cref{def:scaled-kernel}, is a profile with bound $P^2M$. -/)
  (proof := /-- Every row is bounded by $P^2S_{x\cdot}$. -/)
  (latexEnv := "lemma")]
theorem IsProfile.scaledKernel (h : IsProfile π S M) (hr : Measurable r) (hr₀ : ∀ x, 0 ≤ r x)
    (hrP : ∀ x, r x ≤ P) : IsProfile π (scaledKernel S r) (P ^ 2 * M) where
  measurable := ((hr.comp measurable_fst).mul h.measurable).mul (hr.comp measurable_snd)
  nonneg x y := mul_nonneg (mul_nonneg (hr₀ x) (h.nonneg x y)) (hr₀ y)
  symm x y := by simp only [QVE.scaledKernel, h.symm x y]; ring
  eLpNorm_le x := by
    have h1 : eLpNorm (QVE.scaledKernel S r x) 2 π ≤ eLpNorm (((P : ℝ) ^ 2) • S x) 2 π := by
      refine eLpNorm_mono_ae ?_ (.of_forall fun y ↦ ?_)
      · exact (((h.measurable_row x).const_mul _).mul hr).aestronglyMeasurable
      · change ‖r x * S x y * r y‖ ≤ _
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hr₀ x) (h.nonneg x y)) (hr₀ y)),
          Pi.smul_apply, smul_eq_mul,
          Real.norm_of_nonneg (mul_nonneg (by positivity) (h.nonneg x y))]
        have := h.nonneg x y
        calc r x * S x y * r y ≤ P * S x y * P := by
              gcongr
              exacts [hr₀ y, hrP x, hrP y]
          _ = _ := by ring
    refine h1.trans ?_
    rw [eLpNorm_const_smul]
    push_cast
    gcongr
    · simp [Real.eNorm_eq_ofReal]
    · exact h.eLpNorm_le x

/-- The transform of the scaled kernel on a quotient by the scaling. -/
-- leanbrowse: supporting = conjugation
@[blueprint "lem:scaled-kernel-quotient"
  (title := /-- The scaled kernel on quotients -/)
  (statement := /-- Let $\pi$ be a probability measure, $S$ a profile with kernel $\kappa$, \cref{def:qve-profile,def:qve-profile-kernel}, and $r\colon X\to\mathbb R$ without zeros. With $S^{(r)}$ as in \cref{def:scaled-kernel}, $S^{(r)}\frac hr=r\int h\,d\kappa$ at every point, for every $h\colon X\to\mathbb C$. -/)
  (proof := /-- Combine \cref{lem:scaled-kernel-transform,lem:profile-kernel-integral}. -/)
  (latexEnv := "lemma")]
theorem IsProfile.integralTransform_scaledKernel_div [IsProbabilityMeasure π]
    (hS : IsProfile π S M) (hr : ∀ x, r x ≠ 0) (h : X → ℂ) (x : X) :
    integralTransform π (QVE.scaledKernel S r) (fun x ↦ h x / r x) x =
      r x * ∫ y, h y ∂profileKernel π S x := by
  rw [integralTransform_scaledKernel, hS.integral_profileKernel, Complex.real_smul]
  congr 1
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have : (r t : ℂ) ≠ 0 := by exact_mod_cast hr t
  simp only [Complex.real_smul]
  field_simp

/-- **The rotated equation.** For `(1 + δ) r ^ 2 = ‖g₁‖ ‖g₂‖`, the linear equation
`h / (g₁ g₂) - κ h = e` becomes an equation for `h / r` with a unimodular multiplier. -/
-- leanbrowse: supporting = change of variables
@[blueprint "lem:scaled-kernel-rotated"
  (title := /-- The rotated equation -/)
  (statement := /-- Let $\pi,S,\kappa$ and $r$ be as in \cref{lem:scaled-kernel-quotient}, let $w_1,w_2\in\mathbb C\setminus\{0\}$, $x\in X$ and $(1+\delta)r_x^2=|w_1||w_2|$. With $y=h/r$ and $U=\frac{|w_1||w_2|}{w_1w_2}$ one has $Uy_x-(S^{(r)}y)_x=(1+\delta)r_x\left(\frac{h_x}{w_1w_2}-\int h\,d\kappa_x\right)+\delta\,(S^{(r)}y)_x$. -/)
  (proof := /-- Insert \cref{lem:scaled-kernel-quotient}. -/)
  (latexEnv := "lemma")]
theorem IsProfile.mul_div_sub_integralTransform_eq [IsProbabilityMeasure π] (hS : IsProfile π S M)
    (hr : ∀ x, r x ≠ 0) (h : X → ℂ) {δ : ℝ} {w₁ w₂ : ℂ} (h₁ : w₁ ≠ 0) (h₂ : w₂ ≠ 0) {x : X}
    (hrg : (1 + δ) * r x ^ 2 = ‖w₁‖ * ‖w₂‖) :
    ((‖w₁‖ * ‖w₂‖ : ℝ) : ℂ) / (w₁ * w₂) * (h x / r x) -
        integralTransform π (QVE.scaledKernel S r) (fun x ↦ h x / r x) x =
      ((1 + δ) * r x : ℝ) * (h x / (w₁ * w₂) - ∫ y, h y ∂profileKernel π S x) +
        (δ : ℝ) * integralTransform π (QVE.scaledKernel S r) (fun x ↦ h x / r x) x := by
  have h3 : (r x : ℂ) ≠ 0 := by exact_mod_cast hr x
  rw [hS.integralTransform_scaledKernel_div hr, ← hrg]
  push_cast
  field_simp
  ring

/-- The phase `‖w₁‖ ‖w₂‖ / (w₁ w₂)` has modulus one. -/
-- leanbrowse: supporting = phase
@[blueprint "lem:phase-norm"
  (title := /-- The phase has modulus one -/)
  (statement := /-- For $w_1,w_2\in\mathbb C\setminus\{0\}$, $\left|\frac{|w_1||w_2|}{w_1w_2}\right|=1$. -/)
  (proof := /-- The absolute value is multiplicative. -/)
  (latexEnv := "lemma")]
theorem norm_phase {w₁ w₂ : ℂ} (h₁ : w₁ ≠ 0) (h₂ : w₂ ≠ 0) :
    ‖((‖w₁‖ * ‖w₂‖ : ℝ) : ℂ) / (w₁ * w₂)‖ = 1 := by
  simp only [norm_div, norm_mul, Complex.norm_real, norm_norm]
  exact div_self (mul_ne_zero (norm_ne_zero_iff.2 h₁) (norm_ne_zero_iff.2 h₂))

variable [IsProbabilityMeasure π]

/-- A scaling that is bounded below preserves uniform primitivity. -/
@[blueprint "lem:scaled-kernel-primitive"
  (title := /-- Scaled profiles are primitive -/)
  (statement := /-- Let $\pi$ be a probability measure and $S$ a profile, \cref{def:qve-profile}, whose kernel is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}. If $r$ is measurable and bounded with $r\ge c>0$, then $S^{(r)}$, \cref{def:scaled-kernel}, is uniformly primitive with constants $c^{2L}\rho,L$ in the sense of \cref{def:kernel-function-primitive}. -/)
  (proof := /-- The kernel of $S^{(r)}$ dominates $c^2$ times the kernel of $S$, by \cref{lem:profile-kernel-apply,lem:scaled-kernel-profile}. Use \cref{lem:uniformly-primitive-of-smul-le,lem:profile-primitive}. -/)
  (latexEnv := "lemma")]
theorem IsProfile.isUniformlyPrimitive_scaledKernel {ρ : ℝ≥0∞} {L : ℕ} (h : IsProfile π S M)
    (hp : (profileKernel π S).IsUniformlyPrimitive π ρ L) (hr : Measurable r) (hc : 0 < c)
    (hcr : ∀ x, c ≤ r x) (hrP : ∀ x, r x ≤ P) :
    IsUniformlyPrimitive π (QVE.scaledKernel S r) ((c ^ 2) ^ L * ρ.toReal) L := by
  have hF := h.scaledKernel hr (fun x ↦ hc.le.trans (hcr x)) hrP
  have key (x : X) : ENNReal.ofReal (c ^ 2) • profileKernel π S x ≤
      profileKernel π (QVE.scaledKernel S r) x := by
    rw [h.profileKernel_apply, hF.profileKernel_apply,
      ← withDensity_smul _ (h.measurable_row x).ennreal_ofReal]
    refine withDensity_mono (.of_forall fun y ↦ ?_)
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := h.nonneg x y
    have h2 := hc.le.trans (hcr x)
    calc c ^ 2 * S x y = c * S x y * c := by ring
      _ ≤ r x * S x y * r y := by
        gcongr
        exacts [hcr x, hcr y]
  have h2 := hF.isUniformlyPrimitive (hp.of_smul_le (by simpa using hc.ne') key)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at h2

/-- **Schur test with a pair of functions.** If `r ^ 4 (κ v₁) (κ v₂) ≤ θ ^ 2 v₁ v₂` for two positive
bounded functions, the operator of the scaled kernel has norm at most `θ`. -/
@[blueprint "lem:scaled-kernel-schur"
  (title := /-- Schur test for a scaled profile -/)
  (statement := /-- Let $\pi$ be a probability measure, $S$ a profile with kernel $\kappa$, \cref{def:qve-profile,def:qve-profile-kernel}, $r$ measurable with $0<r\le P$, and let $v_1,v_2>0$ be bounded and measurable with $r_x^4\int v_1\,d\kappa_x\int v_2\,d\kappa_x\le\theta^2v_1(x)v_2(x)$ for all $x$, where $\theta\ge0$. Then the operator of $S^{(r)}$, \cref{def:scaled-kernel}, on $L^2(\pi)$ has norm at most $\theta$. -/)
  (proof := /-- Apply \cref{thm:schur-test} with the test function $h=\sqrt{v_1v_2}/r$. By \cref{lem:integral-sq-le-mul}, $(S^{(r)}h)^2=r^2(S\sqrt{v_1v_2})^2\le r^2(Sv_1)(Sv_2)\le\theta^2h^2$. -/)
  (latexEnv := "lemma")]
theorem IsProfile.norm_integralOperator_scaledKernel_le (𝕜 : Type*) [RCLike 𝕜]
    (h : IsProfile π S M) (hr : Measurable r) (hr₀ : ∀ x, 0 < r x) (hrP : ∀ x, r x ≤ P)
    {v₁ v₂ : X → ℝ} (hv₁ : Measurable v₁) (hv₂ : Measurable v₂)
    (h₁ : ∀ x, 0 < v₁ x) (h₂ : ∀ x, 0 < v₂ x) {B : ℝ} (hB₁ : ∀ x, v₁ x ≤ B) (hB₂ : ∀ x, v₂ x ≤ B)
    (hθ : 0 ≤ θ) (hle : ∀ x, r x ^ 4 * ((∫ y, v₁ y ∂profileKernel π S x) *
      ∫ y, v₂ y ∂profileKernel π S x) ≤ θ ^ 2 * (v₁ x * v₂ x)) :
    ‖integralOperator 𝕜 π (QVE.scaledKernel S r)‖ ≤ θ := by
  have hF := h.scaledKernel hr (fun x ↦ (hr₀ x).le) hrP
  have hw : Measurable fun x ↦ √(v₁ x * v₂ x) := (hv₁.mul hv₂).sqrt
  have hint {v : X → ℝ} (hv : Measurable v) (h0 : ∀ x, 0 < v x) (hb : ∀ x, v x ≤ B) (x : X) :
      Integrable (fun y ↦ S x y * v y) π := by
    simpa using h.integrable_smul (.of_bound hv.aestronglyMeasurable B (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (h0 y).le]; exact hb y)) x
  have hwb (x) : √(v₁ x * v₂ x) ≤ B := Real.sqrt_le_iff.2 ⟨(h₁ x).le.trans (hB₁ x), by
    rw [sq]; exact mul_le_mul (hB₁ x) (hB₂ x) (h₂ x).le ((h₁ x).le.trans (hB₁ x))⟩
  have e (x y) : QVE.scaledKernel S r x y * (√(v₁ y * v₂ y) / r y) =
      r x * (S x y * √(v₁ y * v₂ y)) := by
    have := (hr₀ y).ne'
    simp only [QVE.scaledKernel]; field_simp
  refine norm_integralOperator_le_of_schur hF.memLp_uncurry hF.nonneg hF.symm
    (h := fun x ↦ √(v₁ x * v₂ x) / r x) (hw.div hr).aemeasurable
    (.of_forall fun x ↦ div_pos (Real.sqrt_pos.2 (mul_pos (h₁ x) (h₂ x))) (hr₀ x)) hθ
    (.of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
  · simp only [e]
    exact (hint hw (fun x ↦ Real.sqrt_pos.2 (mul_pos (h₁ x) (h₂ x))) hwb x).const_mul _
  simp only [e]
  rw [integral_const_mul, mul_div_assoc', le_div_iff₀ (hr₀ x)]
  have hCS := norm_integral_sq_le_of_sq_le_mul (f := fun y ↦ S x y * √(v₁ y * v₂ y))
    (hint hv₁ h₁ hB₁ x) (hint hv₂ h₂ hB₂ x)
    (.of_forall fun y ↦ mul_nonneg (h.nonneg x y) (h₁ y).le)
    (.of_forall fun y ↦ mul_nonneg (h.nonneg x y) (h₂ y).le) (.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (mul_pos (h₁ y) (h₂ y)).le]
      exact le_of_eq (by ring))
  have hle' := hle x
  simp only [h.integral_profileKernel, smul_eq_mul] at hle'
  rw [Real.norm_eq_abs, sq_abs] at hCS
  have hr2 : 0 ≤ r x ^ 4 := by have := hr₀ x; positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (r x * (∫ y, S x y * √(v₁ y * v₂ y) ∂π) * r x) ^ 2
      = r x ^ 4 * (∫ y, S x y * √(v₁ y * v₂ y) ∂π) ^ 2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hCS hr2).trans hle'
    _ = (θ * √(v₁ x * v₂ x)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_pos (h₁ x) (h₂ x)).le]

/-- Averages of a unimodular function that stays away from `1` stay away from `1`. -/
-- leanbrowse: supporting = phase separation
@[blueprint "lem:unimodular-average"
  (title := /-- Averages of unimodular functions -/)
  (statement := /-- Let $\pi$ be a probability measure, $d\colon X\to\mathbb C$ measurable with $|d|=1$ and $|1-d|\ge s>0$, $f$ measurable with $\int f^2\,d\pi=1$, and $0\le q\le1$. Then $\left|1-q\int d\,f^2\,d\pi\right|\ge\frac14s^2$. -/)
  (proof := /-- Since $\operatorname{Re}d=1-\frac12|1-d|^2\le1-\frac12s^2$, the real part of the integral is at most $1-\frac12s^2$. Moreover $s\le2$. -/)
  (latexEnv := "lemma")]
theorem le_norm_one_sub_mul_integral {d : X → ℂ} (hd : Measurable d)
    (hd₁ : ∀ x, ‖d x‖ = 1) {s : ℝ} (hs : 0 < s) (hds : ∀ x, s ≤ ‖1 - d x‖) {f : X → ℝ}
    (hfm : Measurable f) (hf₁ : ∫ x, f x ^ 2 ∂π = 1) {q : ℝ} (hq : 0 ≤ q) (hT : q ≤ 1) :
    s ^ 2 / 4 ≤ ‖1 - (q : ℂ) * ∫ x, d x * (f x : ℂ) ^ 2 ∂π‖ := by
  have hf2 : Integrable (fun x ↦ f x ^ 2) π :=
    (memLp_two_of_integral_sq_eq_one hfm hf₁).integrable_sq
  have hre (x) : (d x).re ≤ 1 - s ^ 2 / 2 := by
    have h1 := pow_le_pow_left₀ hs.le (hds x) 2
    have h2 := congrArg (· ^ 2) (hd₁ x)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im] at h1 h2
    nlinarith
  have hdf : Integrable (fun x ↦ d x * (f x : ℂ) ^ 2) π := by
    refine .mono' hf2 (by fun_prop) (.of_forall fun x ↦ ?_)
    rw [norm_mul, hd₁, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hI : (∫ x, d x * (f x : ℂ) ^ 2 ∂π).re ≤ 1 - s ^ 2 / 2 := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hdf]
    calc _ ≤ ∫ x, (1 - s ^ 2 / 2) * f x ^ 2 ∂π := by
          refine integral_mono hdf.re (hf2.const_mul _) fun x ↦ ?_
          have : (d x * (f x : ℂ) ^ 2).re = (d x).re * f x ^ 2 := by
            rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
          simp only [RCLike.re_eq_complex_re, this]
          exact mul_le_mul_of_nonneg_right (hre x) (sq_nonneg _)
      _ = _ := by rw [integral_const_mul, hf₁, mul_one]
  have hs2 : s ^ 2 ≤ 4 := by
    obtain ⟨x⟩ : Nonempty X := π.nonempty_of_neZero
    have h1 := (hds x).trans (norm_sub_le 1 (d x))
    rw [hd₁, norm_one] at h1
    nlinarith
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul]
  rcases le_total (∫ x, d x * (f x : ℂ) ^ 2 ∂π).re 0 with h0 | h0
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hq h0]
  · nlinarith [mul_le_mul_of_nonneg_right hT h0]

/-- **Inverse of a unimodular multiplication minus a scaled profile.** The bound is quadratic in the
distance of the multiplier from `1`, and depends on the scaling only through `c / P`. -/
@[blueprint "lem:scaled-kernel-inverse"
  (title := /-- Unimodular multiplication minus a scaled profile -/)
  (statement := /-- Let $\pi$ be a probability measure and $S$ a profile with bound $M$, \cref{def:qve-profile}, whose kernel is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}. Let $r$ be measurable with $0<c\le r\le P$, let the operator $T$ of $S^{(r)}$, \cref{def:scaled-kernel}, have norm at most $1$ on $L^2(\pi)$, and let $d\colon X\to\mathbb C$ be measurable with $|d_x|=1$ and $|1-d_x|\ge s>0$ for all $x$. Then $d-T$ is invertible and $\|(d-T)^{-1}\|\le40\gamma^{-1}s^{-2}$ with $\gamma=(c^{2L}\rho)^3/(L(P^2M)^{3L})$. -/)
  (proof := /-- By \cref{lem:scaled-kernel-profile,lem:scaled-kernel-primitive} there is an eigenfunction $f$ as in \cref{thm:perron-kernel}. Apply \cref{cor:unimodular-minus-kernel}. The number $1-\|T\|\int d\,f^2\,d\pi$ is bounded below by \cref{lem:unimodular-average}. -/)
  (latexEnv := "lemma")]
theorem IsProfile.isUnit_mulOperator_sub_scaledKernel {ρ : ℝ≥0∞} {L : ℕ} (h : IsProfile π S M)
    (hp : (profileKernel π S).IsUniformlyPrimitive π ρ L) (hr : Measurable r) (hc : 0 < c)
    (hcr : ∀ x, c ≤ r x) (hrP : ∀ x, r x ≤ P)
    (hT : ‖integralOperator ℝ π (QVE.scaledKernel S r)‖ ≤ 1) {d : X → ℂ} (hd : Measurable d)
    (hd₁ : ∀ x, ‖d x‖ = 1) {s : ℝ} (hs : 0 < s) (hds : ∀ x, s ≤ ‖1 - d x‖) :
    IsUnit (mulOperator π d - integralOperator ℂ π (QVE.scaledKernel S r)) ∧
      ‖Ring.inverse (mulOperator π d - integralOperator ℂ π (QVE.scaledKernel S r))‖ ≤
        40 / (((c ^ 2) ^ L * ρ.toReal) ^ 3 / (L * (P ^ 2 * M) ^ (3 * L)) * s ^ 2) := by
  have hF := h.scaledKernel hr (fun x ↦ hc.le.trans (hcr x)) hrP
  have hprim := h.isUniformlyPrimitive_scaledKernel hp hr hc hcr hrP
  obtain ⟨f, hfm, hf₀, hf₁, hkf, -⟩ :=
    hF.exists_perron_eigenfunction hF.nonneg hF.symm hprim
  set q := ‖integralOperator ℝ π (QVE.scaledKernel S r)‖
  have hlow : s ^ 2 / 4 ≤ ‖1 - (q : ℂ) * ∫ x, d x * (f x : ℂ) ^ 2 ∂π‖ :=
    le_norm_one_sub_mul_integral hd hd₁ hs hds hfm hf₁ (norm_nonneg _) hT
  have hpos : 0 < s ^ 2 / 4 := by positivity
  obtain ⟨h1, h2⟩ := hF.isUnit_mulOperator_sub_and_norm_inverse_le hF.nonneg hF.symm hprim hfm hf₀
    hf₁ hkf hT hd.aestronglyMeasurable (.of_forall hd₁) fun h0 ↦ by
      have h0' : (q : ℂ) * ∫ x, d x * (f x : ℂ) ^ 2 ∂π = 1 := h0
      rw [h0', sub_self, norm_zero] at hlow
      linarith
  refine ⟨h1, h2.trans ?_⟩
  have hM : 0 < (((P ^ 2 * M : ℝ≥0) : ℝ)) :=
    (hF.norm_integralOperator_pos (𝕜 := ℝ) hprim).trans_le hF.norm_integralOperator_le
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp.ne_zero
  have h3 := hprim.pos
  push_cast at hM ⊢
  rw [show (40 : ℝ) / (((c ^ 2) ^ L * ρ.toReal) ^ 3 / (L * (P ^ 2 * M) ^ (3 * L)) * s ^ 2) =
    10 / (((c ^ 2) ^ L * ρ.toReal) ^ 3 / (L * (P ^ 2 * M) ^ (3 * L)) * (s ^ 2 / 4)) by
      field_simp; norm_num]
  gcongr
  exact hlow

/-! ### Differences of solutions -/

/-- The phases of two numbers in the upper half-plane add up in the distance of the phase of their
product from `1`. -/
-- leanbrowse: supporting = phases
@[blueprint "lem:phase-separation"
  (title := /-- Separation of the phase -/)
  (statement := /-- For $w_1,w_2\in\mathbb C\setminus\{0\}$, $\frac{\operatorname{Im}w_1}{|w_1|}+\frac{\operatorname{Im}w_2}{|w_2|}\le\left|1-\frac{|w_1||w_2|}{w_1w_2}\right|$. -/)
  (proof := /-- With $u_i=w_i/|w_i|$ the right side is $|u_1u_2-1|=|u_1-\bar u_2|$, and the left side is the imaginary part of $u_1-\bar u_2$. -/)
  (latexEnv := "lemma")]
theorem im_div_norm_add_le {w₁ w₂ : ℂ} (h₁ : w₁ ≠ 0) (h₂ : w₂ ≠ 0) :
    w₁.im / ‖w₁‖ + w₂.im / ‖w₂‖ ≤ ‖1 - (‖w₁‖ * ‖w₂‖ : ℝ) / (w₁ * w₂)‖ := by
  have n₁ : (‖w₁‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h₁
  have n₂ : (‖w₂‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h₂
  have hc : w₂ * starRingEnd ℂ w₂ = (‖w₂‖ : ℂ) ^ 2 := Complex.mul_conj' _
  have e : 1 - ((‖w₁‖ * ‖w₂‖ : ℝ) : ℂ) / (w₁ * w₂) =
      (‖w₁‖ / w₁) * (w₁ / ‖w₁‖ - starRingEnd ℂ w₂ / ‖w₂‖) := by
    push_cast
    field_simp
    linear_combination (‖w₁‖ : ℂ) * hc
  have hu : ‖(‖w₁‖ : ℂ) / w₁‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h₁)]
  rw [e, norm_mul, hu, one_mul]
  refine le_trans (le_of_eq ?_) (Complex.im_le_norm _)
  rw [Complex.sub_im, Complex.div_ofReal_im, Complex.div_ofReal_im, Complex.conj_im, neg_div,
    sub_neg_eq_add]

/-- The operator of the kernel scaled by `√(‖g₁‖ ‖g₂‖ / (1 + δ))` is a contraction, if the imaginary
parts of `g₁` and `g₂` are almost superharmonic. -/
-- leanbrowse: supporting = Schur test for pairs
@[blueprint "lem:pair-contraction"
  (title := /-- Contraction for a pair of functions -/)
  (statement := /-- Let $\pi$ be a probability measure, $S$ a profile with kernel $\kappa$, \cref{def:qve-profile,def:qve-profile-kernel}, and $g_1,g_2\colon X\to\mathbb C$ bounded measurable with positive imaginary parts, $|g_1|^2\int\operatorname{Im}g_1\,d\kappa\le\operatorname{Im}g_1$ and $|g_2|^2\int\operatorname{Im}g_2\,d\kappa\le(1+\delta)\operatorname{Im}g_2$, $\delta\ge0$. Let $r$ be measurable, $0<r\le P$ and $(1+\delta)r^2=|g_1||g_2|$. Then the operator of $S^{(r)}$, \cref{def:scaled-kernel}, has norm at most $1$ on $L^2(\pi)$. -/)
  (proof := /-- Multiply the two inequalities and apply \cref{lem:scaled-kernel-schur} with $\theta=1$. -/)
  (latexEnv := "lemma")]
theorem norm_integralOperator_pair_le_one (h : IsProfile π S M) {g₁ g₂ : X → ℂ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hb : ∃ B, ∀ x, ‖g₁ x‖ ≤ B ∧ ‖g₂ x‖ ≤ B)
    (h₁ : ∀ x, 0 < (g₁ x).im) (h₂ : ∀ x, 0 < (g₂ x).im) {δ : ℝ} (hδ : 0 ≤ δ)
    (hκ₁ : ∀ x, ‖g₁ x‖ ^ 2 * ∫ y, (g₁ y).im ∂profileKernel π S x ≤ (g₁ x).im)
    (hκ₂ : ∀ x, ‖g₂ x‖ ^ 2 * ∫ y, (g₂ y).im ∂profileKernel π S x ≤ (1 + δ) * (g₂ x).im)
    (hr : Measurable r) (hr₀ : ∀ x, 0 < r x) (hrP : ∀ x, r x ≤ P)
    (hrg : ∀ x, (1 + δ) * r x ^ 2 = ‖g₁ x‖ * ‖g₂ x‖) :
    ‖integralOperator ℝ π (QVE.scaledKernel S r)‖ ≤ 1 := by
  obtain ⟨B, hB⟩ := hb
  have him (w : ℂ) : w.im ≤ ‖w‖ := Complex.im_le_norm w
  refine h.norm_integralOperator_scaledKernel_le ℝ hr hr₀ hrP
    (Complex.measurable_im.comp hg₁) (Complex.measurable_im.comp hg₂) h₁ h₂
    (fun x ↦ (him _).trans (hB x).1) (fun x ↦ (him _).trans (hB x).2) zero_le_one fun x ↦ ?_
  simp only [Function.comp_apply, one_pow, one_mul]
  have hk₁ : 0 ≤ ∫ y, (g₁ y).im ∂profileKernel π S x := integral_nonneg fun y ↦ (h₁ y).le
  have hk₂ : 0 ≤ ∫ y, (g₂ y).im ∂profileKernel π S x := integral_nonneg fun y ↦ (h₂ y).le
  set k₁ := ∫ y, (g₁ y).im ∂profileKernel π S x
  set k₂ := ∫ y, (g₂ y).im ∂profileKernel π S x
  have h3 := mul_le_mul (hκ₁ x) (hκ₂ x) (by positivity) (h₁ x).le
  have h4 : (1 + δ) * ((1 + δ) * (r x ^ 4 * (k₁ * k₂))) ≤
      (1 + δ) * ((g₁ x).im * (g₂ x).im) := by
    calc _ = ((1 + δ) * r x ^ 2) ^ 2 * (k₁ * k₂) := by ring
      _ = ‖g₁ x‖ ^ 2 * k₁ * (‖g₂ x‖ ^ 2 * k₂) := by rw [hrg]; ring
      _ ≤ _ := h3.trans_eq (by ring)
  have h5 := le_of_mul_le_mul_left h4 (by linarith)
  refine le_trans ?_ h5
  exact le_mul_of_one_le_left (by positivity) (by linarith)

/-- The linear estimate before absorbing the term with `δ`, in terms of an a priori bound `Y`. -/
@[blueprint "lem:pair-estimate"
  (title := /-- A priori form of the linear estimate -/)
  (statement := /-- In the setting of \cref{lem:pair-contraction} with $r=\sqrt{|g_1||g_2|/(1+\delta)}$ and $\delta\le1$, let the kernel of $S$ be uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, let $0<s\le\frac{\operatorname{Im}g_1}{|g_1|}+\frac{\operatorname{Im}g_2}{|g_2|}$, and let $h$ be bounded and measurable with $\left|\frac{h_x}{g_1g_2(x)}-\int h\,d\kappa_x\right|\le E$ and $|h|\le Yr$. Then $|h|\le(1+P^2MK)(2PE+\delta P^2MY)\,r$, where $K$ is the constant of \cref{lem:scaled-kernel-inverse}. -/)
  (proof := /-- With $U=|g_1||g_2|/(g_1g_2)$, $T$ the operator of $S^{(r)}$ and $y=h/r$, \cref{lem:scaled-kernel-rotated} turns the equation into $(U-T)y=(1+\delta)re+\delta Ty$, where $|e|\le E$ and $|Ty|\le P^2MY$ by \cref{lem:l2-to-sup,lem:scaled-kernel-profile}. By \cref{lem:pair-contraction,lem:phase-separation} one can apply \cref{lem:scaled-kernel-inverse}, and \cref{thm:resolvent-sup-bound} gives the bound for $y$. -/)
  (latexEnv := "lemma")]
private theorem norm_le_of_pair {ρ : ℝ≥0∞} {L : ℕ} (hS : IsProfile π S M)
    (hp : (profileKernel π S).IsUniformlyPrimitive π ρ L) {g₁ g₂ h : X → ℂ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hh : Measurable h)
    (hb : ∃ B, ∀ x, ‖g₁ x‖ ≤ B ∧ ‖g₂ x‖ ≤ B)
    (h₁ : ∀ x, 0 < (g₁ x).im) (h₂ : ∀ x, 0 < (g₂ x).im) {δ s E Y : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hκ₁ : ∀ x, ‖g₁ x‖ ^ 2 * ∫ y, (g₁ y).im ∂profileKernel π S x ≤ (g₁ x).im)
    (hκ₂ : ∀ x, ‖g₂ x‖ ^ 2 * ∫ y, (g₂ y).im ∂profileKernel π S x ≤ (1 + δ) * (g₂ x).im)
    (hr : Measurable r) (hc : 0 < c) (hcr : ∀ x, c ≤ r x) (hrP : ∀ x, r x ≤ P)
    (hrg : ∀ x, (1 + δ) * r x ^ 2 = ‖g₁ x‖ * ‖g₂ x‖) (hs : 0 < s)
    (hsep : ∀ x, s ≤ (g₁ x).im / ‖g₁ x‖ + (g₂ x).im / ‖g₂ x‖)
    (he : ∀ x, ‖h x / (g₁ x * g₂ x) - ∫ y, h y ∂profileKernel π S x‖ ≤ E)
    (hY : ∀ x, ‖h x‖ ≤ Y * r x) (x : X) :
    ‖h x‖ ≤ (1 + P ^ 2 * M *
      (40 / (((c ^ 2) ^ L * ρ.toReal) ^ 3 / (L * (P ^ 2 * M) ^ (3 * L)) * s ^ 2))) *
      (2 * P * E + δ * (P ^ 2 * M * Y)) * r x := by
  have hr₀ (x) : 0 < r x := hc.trans_le (hcr x)
  have hF := hS.scaledKernel hr (fun x ↦ (hr₀ x).le) hrP
  have n₁ (x) : g₁ x ≠ 0 := fun h0 ↦ by simpa [h0] using h₁ x
  have n₂ (x) : g₂ x ≠ 0 := fun h0 ↦ by simpa [h0] using h₂ x
  set U : X → ℂ := fun x ↦ (‖g₁ x‖ * ‖g₂ x‖ : ℝ) / (g₁ x * g₂ x)
  have hU : Measurable U :=
    (Complex.measurable_ofReal.comp (hg₁.norm.mul hg₂.norm)).div (hg₁.mul hg₂)
  have hU₁ (x) : ‖U x‖ = 1 := norm_phase (n₁ x) (n₂ x)
  obtain ⟨hunit, hK⟩ := hS.isUnit_mulOperator_sub_scaledKernel hp hr hc hcr hrP
    (norm_integralOperator_pair_le_one hS hg₁ hg₂ hb h₁ h₂ hδ hκ₁ hκ₂ hr hr₀ hrP hrg) hU hU₁ hs
    fun x ↦ (hsep x).trans (im_div_norm_add_le (n₁ x) (n₂ x))
  set y : X → ℂ := fun x ↦ h x / r x
  have hyY (x) : ‖y x‖ ≤ Y := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr₀ x).le, div_le_iff₀ (hr₀ x)]
    exact hY x
  have hy : Measurable y := hh.div (Complex.measurable_ofReal.comp hr)
  have hy2 : MemLp y 2 π := .of_bound hy.aestronglyMeasurable Y (.of_forall hyY)
  have hyn : (eLpNorm y 2 π).toReal ≤ Y := by
    refine ENNReal.toReal_le_of_le_ofReal ((norm_nonneg _).trans (hyY x)) ?_
    simpa using eLpNorm_le_of_ae_bound (μ := π) (p := 2) (f := y) hy.aestronglyMeasurable
      (Filter.Eventually.of_forall hyY)
  have hT (x) : ‖integralTransform π (QVE.scaledKernel S r) y x‖ ≤ P ^ 2 * M * Y := by
    refine (hF.norm_integralTransform_le hy2 x).trans ?_
    push_cast
    gcongr
  have key := hF.norm_le_of_sub_integralTransform_eq (w := fun x ↦ U x * y x -
      integralTransform π (QVE.scaledKernel S r) y x) (W := 2 * P * E + δ * (P ^ 2 * M * Y))
    hU ⟨1, fun x ↦ (hU₁ x).le⟩ one_pos (fun x ↦ (hU₁ x).ge) hunit hK (fun x ↦ ?_) hy2
    (fun x ↦ rfl) x
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hr₀ x).le, div_le_iff₀ (hr₀ x),
      div_one] at key
    push_cast at key
    exact key
  · have e := hS.mul_div_sub_integralTransform_eq (fun x ↦ (hr₀ x).ne') h (n₁ x) (n₂ x) (hrg x)
    have hE : 0 ≤ E := (norm_nonneg _).trans (he x)
    refine (congrArg norm e).trans_le ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := hr₀ x; positivity)]
      have h6 := hr₀ x
      gcongr
      exacts [by linarith, hrP x, he x]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ]
      gcongr
      exact hT x

end Scaled

section Uniform

/-- The arithmetic of absorbing the term with `δ`. -/
@[blueprint "lem:pair-absorb"
  (title := /-- Absorbing the error term -/)
  (statement := /-- Let $\gamma,s>0$, $s^2\le4$, $0\le p\le P$, $M,\delta,E,Y\ge0$, $B=4+40P^2M/\gamma$ and $C=4+2BP^2M+4P^2B$. If $C\delta\le s^2$ and $Y\le\left(1+p^2M\frac{40}{\gamma s^2}\right)(2pE+\delta p^2MY)$, then $Yp\le Cs^{-2}E$. -/)
  (proof := /-- The first factor is at most $B/s^2$, so the term with $Y$ on the right is at most $\frac12Y$. -/)
  (latexEnv := "lemma")]
private theorem mul_le_of_absorb {M P p γ s δ E Y : ℝ} (hM : 0 ≤ M) (hp : 0 ≤ p) (hpP : p ≤ P)
    (hγ : 0 < γ) (hs : 0 < s) (hs2 : s ^ 2 ≤ 4) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hY : 0 ≤ Y)
    (hCδ : (4 + 2 * (4 + 40 * P ^ 2 * M / γ) * P ^ 2 * M +
      4 * P ^ 2 * (4 + 40 * P ^ 2 * M / γ)) * δ ≤ s ^ 2)
    (h : Y ≤ (1 + p ^ 2 * M * (40 / (γ * s ^ 2))) * (2 * p * E + δ * (p ^ 2 * M * Y))) :
    Y * p ≤ (4 + 2 * (4 + 40 * P ^ 2 * M / γ) * P ^ 2 * M +
      4 * P ^ 2 * (4 + 40 * P ^ 2 * M / γ)) / s ^ 2 * E := by
  have hP : 0 ≤ P := hp.trans hpP
  set B := 4 + 40 * P ^ 2 * M / γ
  have hB : 0 ≤ B := by positivity
  set F := 1 + p ^ 2 * M * (40 / (γ * s ^ 2))
  have hF₀ : 0 ≤ F := by positivity
  have hF : F ≤ B / s ^ 2 := by
    have h3 : (1 : ℝ) ≤ 4 / s ^ 2 := by rwa [one_le_div (by positivity)]
    have h4 : p ^ 2 * M * (40 / (γ * s ^ 2)) ≤ P ^ 2 * M * (40 / (γ * s ^ 2)) := by gcongr
    calc F ≤ 4 / s ^ 2 + P ^ 2 * M * (40 / (γ * s ^ 2)) := by simp only [F]; linarith
      _ = _ := by simp only [B]; field_simp
  have h4 : F * (δ * (p ^ 2 * M)) ≤ 1 / 2 := by
    calc F * (δ * (p ^ 2 * M)) ≤ B / s ^ 2 * (δ * (P ^ 2 * M)) := by gcongr
      _ = (2 * B * P ^ 2 * M * δ) / s ^ 2 / 2 := by ring
      _ ≤ s ^ 2 / s ^ 2 / 2 := by
        gcongr
        nlinarith [show 0 ≤ 4 * P ^ 2 * B * δ by positivity]
      _ = 1 / 2 := by rw [div_self (by positivity)]
  have h5 : Y ≤ 4 * p * F * E := by nlinarith [mul_le_mul_of_nonneg_right h4 hY]
  calc Y * p ≤ 4 * p * F * E * p := by gcongr
    _ = 4 * p ^ 2 * F * E := by ring
    _ ≤ 4 * P ^ 2 * (B / s ^ 2) * E := by gcongr
    _ = 4 * P ^ 2 * B / s ^ 2 * E := by ring
    _ ≤ _ := by
      gcongr
      linarith [show 0 ≤ 2 * B * P ^ 2 * M by positivity]

/-- **Linear estimate for differences of solutions.** Let `g₁`, `g₂` have positive imaginary parts that
are superharmonic for the kernel, up to a factor `1 + δ` for `g₂`. If `h / (g₁ g₂) - κ h = e`, then
`h` is bounded by `C / s ^ 2` times a bound for `e`, where `s` is a lower bound for the sum of the
sines of the two phases. For `g₁ = g₂` and `δ = 0` this is a bound for the inverse of
`1 - g₁ ^ 2 κ`. -/
@[blueprint "prop:qve-linear-estimate"
  (title := /-- Linear estimate for differences of solutions -/)
  (statement := /-- For all $M,P\ge0$, $q>0$, $\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$, \cref{def:qve-profile}, whose kernel $\kappa$ is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}. Let $g_1,g_2$ be bounded measurable functions with $\operatorname{Im}g_i>0$ and $(qp)^2\le|g_1||g_2|\le p^2$ for some $p\in(0,P]$. Let $\delta\ge0$, $s>0$ with $|g_1|^2\int\operatorname{Im}g_1\,d\kappa\le\operatorname{Im}g_1$, $|g_2|^2\int\operatorname{Im}g_2\,d\kappa\le(1+\delta)\operatorname{Im}g_2$, $C\delta\le s^2$ and $s\le\frac{\operatorname{Im}g_1}{|g_1|}+\frac{\operatorname{Im}g_2}{|g_2|}$. If $h$ is bounded and measurable and $\left|\frac{h_x}{g_1g_2(x)}-\int h\,d\kappa_x\right|\le E$ for all $x$, then $|h_x|\le Cs^{-2}E$ for all $x$. -/)
  (proof := /-- Let $r^2=|g_1||g_2|/(1+\delta)$, so that $\frac q2p\le r\le p$, and let $Y=\sup|h|/r$. By \cref{lem:pair-estimate}, $Y\le(1+p^2MK)(2pE+\delta p^2MY)$, where $K$ is a multiple of $s^{-2}$ that does not depend on $p$. The constants are finite and positive by \cref{lem:profile-primitive,lem:uniformly-primitive-toreal-pos,lem:primitive-norm-pos}. The last term is absorbed on the left by \cref{lem:pair-absorb}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_norm_le_of_div_sub_eq (M P : ℝ≥0) {q : ℝ} (hq : 0 < q) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ}, IsProfile π S M → (profileKernel π S).IsUniformlyPrimitive π ρ L →
      ∀ {g₁ g₂ h : X → ℂ} {p : ℝ≥0} {δ s E : ℝ}, Measurable g₁ → Measurable g₂ → Measurable h →
      (∃ B, ∀ x, ‖g₁ x‖ ≤ B ∧ ‖g₂ x‖ ≤ B) → (∃ B, ∀ x, ‖h x‖ ≤ B) →
      (∀ x, 0 < (g₁ x).im) → (∀ x, 0 < (g₂ x).im) → 0 < p → p ≤ P →
      (∀ x, (q * p) ^ 2 ≤ ‖g₁ x‖ * ‖g₂ x‖) → (∀ x, ‖g₁ x‖ * ‖g₂ x‖ ≤ p ^ 2) →
      0 ≤ δ → 0 < s → C * δ ≤ s ^ 2 →
      (∀ x, ‖g₁ x‖ ^ 2 * ∫ y, (g₁ y).im ∂profileKernel π S x ≤ (g₁ x).im) →
      (∀ x, ‖g₂ x‖ ^ 2 * ∫ y, (g₂ y).im ∂profileKernel π S x ≤ (1 + δ) * (g₂ x).im) →
      (∀ x, s ≤ (g₁ x).im / ‖g₁ x‖ + (g₂ x).im / ‖g₂ x‖) →
      (∀ x, ‖h x / (g₁ x * g₂ x) - ∫ y, h y ∂profileKernel π S x‖ ≤ E) →
      ∀ x, ‖h x‖ ≤ C / s ^ 2 * E := by
  set γ := (((q / 2) ^ 2) ^ L * ρ.toReal) ^ 3 / (L * M ^ (3 * L))
  have hγ : 0 ≤ γ := by positivity
  set B := 4 + 40 * P ^ 2 * M / γ
  have hB : 4 ≤ B := by simp only [B]; linarith [show 0 ≤ 40 * P ^ 2 * M / γ by positivity]
  refine ⟨4 + 2 * B * P ^ 2 * M + 4 * P ^ 2 * B, ?_, ?_⟩
  · linarith [show 0 ≤ 2 * B * P ^ 2 * M + 4 * P ^ 2 * B by positivity]
  intro X _ π _ S hS hp g₁ g₂ h p δ s E hg₁ hg₂ hh hgb hhb h₁ h₂ hp₀ hpP hq₁ hq₂ hδ hs hCδ hκ₁ hκ₂
    hsep he
  have h2 : ∀ x, s ≤ 2 := fun x ↦ (hsep x).trans <| by
    linarith [div_le_one_of_le₀ (Complex.im_le_norm (g₁ x)) (norm_nonneg _),
      div_le_one_of_le₀ (Complex.im_le_norm (g₂ x)) (norm_nonneg _)]
  intro x₀
  have hX : Nonempty X := ⟨x₀⟩
  have hs2 : s ^ 2 ≤ 4 := by nlinarith [h2 x₀]
  have hE : 0 ≤ E := (norm_nonneg _).trans (he x₀)
  have hδ₁ : δ ≤ 1 := by nlinarith [show 0 ≤ (2 * B * P ^ 2 * M + 4 * P ^ 2 * B) * δ by positivity]
  set r : X → ℝ := fun x ↦ √(‖g₁ x‖ * ‖g₂ x‖ / (1 + δ))
  have hr : Measurable r := ((hg₁.norm.mul hg₂.norm).div_const _).sqrt
  have hr2 (x) : r x ^ 2 = ‖g₁ x‖ * ‖g₂ x‖ / (1 + δ) := Real.sq_sqrt (by positivity)
  have hc : 0 < q / 2 * p := by positivity
  have hcr (x) : q / 2 * p ≤ r x := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by linarith)]
    nlinarith [hq₁ x, sq_nonneg (q * p)]
  have hrP (x) : r x ≤ p := by
    refine Real.sqrt_le_iff.2 ⟨p.coe_nonneg, ?_⟩
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hq₂ x, sq_nonneg (p : ℝ)]
  have hrg (x) : (1 + δ) * r x ^ 2 = ‖g₁ x‖ * ‖g₂ x‖ := by
    rw [hr2]; field_simp
  -- the constant of the inverse does not depend on `p`
  have := hS.isFiniteKernel
  have hprim := hS.isUniformlyPrimitive hp
  have hM : 0 < (M : ℝ) :=
    (hS.norm_integralOperator_pos (𝕜 := ℝ) hprim).trans_le hS.norm_integralOperator_le
  have hρ := hp.toReal_pos
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp.ne_zero
  have hγ₀ : 0 < γ := by positivity
  have hp₀' : (0 : ℝ) < p := by exact_mod_cast hp₀
  have hγe : (((q / 2 * p) ^ 2) ^ L * ρ.toReal) ^ 3 / (L * (p ^ 2 * M) ^ (3 * L)) = γ := by
    simp only [γ, mul_pow, ← pow_mul]
    field_simp
    ring
  -- absorb the last term
  obtain ⟨H, hH⟩ := hhb
  have hr₀ (x) : 0 < r x := hc.trans_le (hcr x)
  have hbd : BddAbove (Set.range fun x ↦ ‖h x‖ / r x) := ⟨H / (q / 2 * p), by
    rintro _ ⟨x, rfl⟩
    exact div_le_div₀ ((norm_nonneg _).trans (hH x)) (hH x) hc (hcr x)⟩
  set Y := ⨆ x, ‖h x‖ / r x
  have hY (x) : ‖h x‖ ≤ Y * r x := (div_le_iff₀ (hr₀ x)).1 (le_ciSup hbd x)
  have hY₀ : 0 ≤ Y := (div_nonneg (norm_nonneg _) (hr₀ x₀).le).trans (le_ciSup hbd x₀)
  have h3 : Y ≤ (1 + p ^ 2 * M * (40 / (γ * s ^ 2))) *
      (2 * p * E + δ * (p ^ 2 * M * Y)) := ciSup_le fun x ↦ by
    have := norm_le_of_pair hS hp hg₁ hg₂ hh hgb h₁ h₂ hδ hδ₁ hκ₁ hκ₂ hr hc hcr hrP hrg hs hsep
      he hY x
    rwa [hγe, ← div_le_iff₀ (hr₀ x)] at this
  exact (hY x₀).trans ((mul_le_mul_of_nonneg_left (hrP x₀) hY₀).trans
    (mul_le_of_absorb hM.le p.coe_nonneg (by exact_mod_cast hpP) hγ₀ hs hs2 hδ hE hY₀ hCδ h3))

end Uniform

end QVE

end

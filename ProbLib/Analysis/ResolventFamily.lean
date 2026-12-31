/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Architect
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ProbLib.Analysis.QuadraticDerivative

/-!
# Resolvents of affine families and integrals of their traces

Let `a x = a₀ + a' x` be an affine family of elements of a Banach algebra, and let
`G x y = (a x - (E + i y))⁻¹`. If `p (a' u) p = a' u` for all `u`, then the derivative of the
compressed resolvent `R = p G p` is `-R (a' u) R`. So all derivatives of `R` at `x` are controlled
by `‖R x‖`. For a projection `p` of small rank this norm can be much smaller than that of `G x`.

For a tracial functional `ρ` the derivative of `∫ y in η..Y, ρ (G x y)` in `x` is an expression in
the resolvents at the two end points of the path, because `∂_x ρ(G) u = -ρ(a' u G ^ 2)` and
`∂_y G = i G ^ 2`.

## Main statements

* `contDiff_and_norm_iteratedFDeriv_compression_le`: derivatives of the compressed resolvent.
* `contDiff_and_norm_iteratedFDeriv_integral_trace_le`: derivatives of the integral of the trace.

## Tags

resolvent, trace, iterated derivative, parametric integral
-/

public section

open Complex ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped ContDiff Interval Nat

variable {F 𝔸 : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The derivative of an inverse. -/
@[blueprint "lem:derivative-inverse"
  (title := /-- Derivative of an inverse -/)
  (statement := /-- Let $b$ be a function with values in a Banach algebra that is differentiable at $x$ with derivative $b'$, and let $b(x)$ be invertible. Then the derivative of $b^{-1}$ at $x$ is $u\mapsto-b(x)^{-1}\,b'(u)\,b(x)^{-1}$. -/)
  (proof := /-- The derivative of the inversion is known. Apply the chain rule. -/)
  (latexEnv := "lemma")]
private theorem hasFDerivAt_inverse [CompleteSpace 𝔸] {b : F → 𝔸} {b' : F →L[ℝ] 𝔸} {x : F}
    (hb : HasFDerivAt b b' x) (hx : IsUnit (b x)) :
    HasFDerivAt (fun x ↦ Ring.inverse (b x))
      (-(mulLeftRight ℝ 𝔸 (Ring.inverse (b x)) (Ring.inverse (b x))).comp b') x := by
  obtain ⟨v, hv⟩ := hx
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) v
  rw [← Ring.inverse_unit v, hv] at h
  exact (h.comp x hb).congr_fderiv (ContinuousLinearMap.neg_comp _ _)

/-- The quadratic map of the resolvent equation. -/
private theorem exists_quadratic (a' : F →L[ℝ] 𝔸) :
    ∃ B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] F →L[ℝ] 𝔸, ‖B‖ ≤ ‖a'‖ ∧ ∀ r s u, B r s u = -(r * a' u * s) := by
  let ψ : (𝔸 →L[ℝ] 𝔸) →L[ℝ] F →L[ℝ] 𝔸 := (compL ℝ F 𝔸 𝔸).flip a'
  let B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] F →L[ℝ] 𝔸 := -((compL ℝ 𝔸 (𝔸 →L[ℝ] 𝔸) (F →L[ℝ] 𝔸) ψ).comp
    (mulLeftRight ℝ 𝔸))
  have hB (r s : 𝔸) (u : F) : B r s u = -(r * a' u * s) := rfl
  refine ⟨B, opNorm_le_bound₂ _ (norm_nonneg _) fun r s ↦ ?_, hB⟩
  refine opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [hB, norm_neg]
  calc ‖r * a' u * s‖ ≤ ‖r‖ * ‖a' u‖ * ‖s‖ := norm_mul₃_le
    _ ≤ ‖r‖ * (‖a'‖ * ‖u‖) * ‖s‖ := by gcongr; exact a'.le_opNorm u
    _ = _ := by ring

/-- Compressions with the same tangent map solve the same quadratic equation. -/
-- leanbrowse: supporting = derivatives of differences
@[blueprint "lem:compression-quadratic"
  (title := /-- A common quadratic differential equation -/)
  (statement := /-- For an affine family with derivative $T$ supported on $p$, the compression $R=p b^{-1}p$ satisfies $DR=B(R,R)$ for one bilinear map depending only on $T$, with $\|B\|\le\|T\|$. -/)
  (proof := /-- Insert $pTp=T$ in \cref{lem:derivative-inverse}. -/)
  (latexEnv := "lemma")]
theorem exists_compression_quadratic [CompleteSpace 𝔸] {a' : F →L[ℝ] 𝔸} {p : 𝔸}
    (hp : ∀ u, p * a' u * p = a' u) :
    ∃ B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] F →L[ℝ] 𝔸, ‖B‖ ≤ ‖a'‖ ∧
      ∀ {b : F → 𝔸}, (∀ x, HasFDerivAt b a' x) → (∀ x, IsUnit (b x)) → ∀ x,
        HasFDerivAt (fun x ↦ p * Ring.inverse (b x) * p)
          (B (p * Ring.inverse (b x) * p) (p * Ring.inverse (b x) * p)) x := by
  obtain ⟨B, hB, hB'⟩ := exists_quadratic a'
  refine ⟨B, hB, ?_⟩
  intro b hb hu x
  refine ((mulLeftRight ℝ 𝔸 p p).hasFDerivAt.comp x
    (hasFDerivAt_inverse (hb x) (hu x))).congr_fderiv ?_
  ext u
  rw [hB']
  change p * -(Ring.inverse (b x) * a' u * Ring.inverse (b x)) * p = _
  have e (G : 𝔸) : p * G * p * a' u * (p * G * p) = p * G * (p * a' u * p) * G * p := by
    noncomm_ring
  rw [e, hp]
  noncomm_ring

/-- **Derivatives of a compressed resolvent.** Let `b` be a family of invertible elements with
constant derivative `a'`, where `p * a' u * p = a' u` for all `u`. The `i`-th derivative of
`p * b⁻¹ * p` at `x` is at most `i! ‖a'‖ ^ i ‖p * (b x)⁻¹ * p‖ ^ (i + 1)`. -/
@[blueprint "lem:compressed-resolvent-derivatives"
  (title := /-- Derivatives of a compressed resolvent -/)
  (statement := /-- Let $\mathcal A$ be a Banach algebra, $F$ a normed space, $a'\colon F\to\mathcal A$ bounded and linear, $p\in\mathcal A$ with $p\,a'(u)\,p=a'(u)$ for all $u$, and $b\colon F\to\mathcal A$ with invertible values and derivative $a'$ at every point. Then $R(x)=p\,b(x)^{-1}p$ is infinitely differentiable and $\|D^iR(x)\|\le i!\,\|a'\|^i\|R(x)\|^{i+1}$. -/)
  (proof := /-- By \cref{lem:compression-quadratic}, $DR(x)u=-p\,b^{-1}a'(u)b^{-1}p=-p\,b^{-1}p\,a'(u)\,p\,b^{-1}p=-R\,a'(u)R$. Apply \cref{lem:quadratic-derivative}. -/)
  (latexEnv := "lemma")]
theorem contDiff_and_norm_iteratedFDeriv_compression_le [CompleteSpace 𝔸] {a' : F →L[ℝ] 𝔸} {p : 𝔸}
    (hp : ∀ u, p * a' u * p = a' u) {b : F → 𝔸} (hb : ∀ x, HasFDerivAt b a' x)
    (hu : ∀ x, IsUnit (b x)) :
    ContDiff ℝ ∞ (fun x ↦ p * Ring.inverse (b x) * p) ∧ ∀ (i : ℕ) (x : F),
      ‖iteratedFDeriv ℝ i (fun x ↦ p * Ring.inverse (b x) * p) x‖ ≤
        i ! * ‖a'‖ ^ i * ‖p * Ring.inverse (b x) * p‖ ^ (i + 1) := by
  obtain ⟨B, hB, h⟩ := exists_compression_quadratic hp
  obtain ⟨h₁, h₂⟩ := contDiff_and_norm_iteratedFDeriv_le_of_quadratic B (h hb hu)
  refine ⟨h₁, fun i x ↦ (h₂ i x).trans ?_⟩
  gcongr

/-- The bilinear map `(M, u) ↦ ρ (a' u * M)`. -/
private theorem exists_pairing (a' : F →L[ℝ] 𝔸) (ρ : 𝔸 →L[ℂ] ℂ) :
    ∃ Λ : 𝔸 →L[ℝ] F →L[ℝ] ℂ, ∀ M u, Λ M u = ρ (a' u * M) :=
  ⟨((compL ℝ F 𝔸 ℂ (ρ.restrictScalars ℝ)).comp ((compL ℝ F 𝔸 𝔸).flip a')).comp
    (ContinuousLinearMap.mul ℝ 𝔸).flip, fun _ _ ↦ rfl⟩

section Integral

variable [CompleteSpace 𝔸] {a' : F →L[ℝ] 𝔸} {a : F → 𝔸} {E : ℝ}

/-- The derivative of the resolvent along a vertical line. -/
@[blueprint "lem:resolvent-vertical-derivative"
  (title := /-- The resolvent along a vertical line -/)
  (statement := /-- Let $b$ be an element of a Banach algebra such that $b-(E+\mathrm iy)$ is invertible for all $y>0$, with inverse $G(y)$. Then $G$ is continuous on $(0,\infty)$, $G'=\mathrm iG^2$ and $\int_\eta^YG(y)^2\,dy=-\mathrm i(G(Y)-G(\eta))$ for $0<\eta\le Y$. -/)
  (proof := /-- \cref{lem:derivative-inverse} and the fundamental theorem of calculus. -/)
  (latexEnv := "lemma")]
private theorem resolvent_vertical {b : 𝔸}
    (hu : ∀ y : ℝ, 0 < y → IsUnit (b - (E + y * I : ℂ) • (1 : 𝔸))) {η Y : ℝ} (hη : 0 < η)
    (hY : η ≤ Y) :
    ContinuousOn (fun y : ℝ ↦ Ring.inverse (b - (E + y * I : ℂ) • (1 : 𝔸))) (Icc η Y) ∧
      ∫ y in η..Y, Ring.inverse (b - (E + y * I : ℂ) • (1 : 𝔸)) *
        Ring.inverse (b - (E + y * I : ℂ) • (1 : 𝔸)) =
          (-I) • (Ring.inverse (b - (E + Y * I : ℂ) • (1 : 𝔸)) -
            Ring.inverse (b - (E + η * I : ℂ) • (1 : 𝔸))) := by
  set G : ℝ → 𝔸 := fun y ↦ Ring.inverse (b - (E + y * I : ℂ) • (1 : 𝔸)) with hG
  have hd (y : ℝ) (hy : 0 < y) : HasDerivAt G (I • (G y * G y)) y := by
    have h₁ : HasDerivAt (fun y : ℝ ↦ b - (E + y * I : ℂ) • (1 : 𝔸)) (-(I • (1 : 𝔸))) y := by
      have h₂ : HasDerivAt (fun y : ℝ ↦ (E + y * I : ℂ)) I y := by
        simpa using ((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (E : ℂ)
      exact (h₂.smul_const (1 : 𝔸)).const_sub b
    refine (hasFDerivAt_inverse h₁.hasFDerivAt (hu y hy)).hasDerivAt.congr_deriv ?_
    change -(G y * ((1 : ℝ) • -(I • (1 : 𝔸))) * G y) = _
    simp
  have hc : ContinuousOn G (Icc η Y) := fun y hy ↦
    (hd y (hη.trans_le hy.1)).continuousAt.continuousWithinAt
  refine ⟨hc, ?_⟩
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := η) (b := Y) (f := G)
    (f' := fun y ↦ I • (G y * G y)) (fun y hy ↦ by
      rw [uIcc_of_le hY] at hy
      exact hd y (hη.trans_le hy.1))
    (((hc.mul hc).const_smul I).intervalIntegrable_of_Icc hY)
  rw [intervalIntegral.integral_smul] at hft
  change ∫ y in η..Y, G y * G y = (-I) • (G Y - G η)
  rw [← hft, smul_smul]
  simp

/-- The derivative of the integral of the trace of the resolvent is given by the end points. -/
@[blueprint "lem:resolvent-trace-integral-derivative"
  (title := /-- The derivative of the integrated trace -/)
  (statement := /-- Let $a\colon F\to\mathcal A$ have the derivative $a'$ everywhere, and suppose that $a(x)-(E+\mathrm iy)$ is invertible with an inverse $G(x,y)$ of norm at most $1/y$ for all $x$ and $y>0$. Let $\rho$ be a bounded linear functional with $\rho(cd)=\rho(dc)$. For $0<\eta\le Y$ the derivative of $x\mapsto\int_\eta^Y\rho(G(x,y))\,dy$ in the direction $u$ is $\rho\big(a'(u)\,\mathrm i(G(x,Y)-G(x,\eta))\big)$. -/)
  (proof := /-- By \cref{lem:derivative-inverse} the derivative of $\rho(G(x,y))$ is $-\rho(Ga'(u)G)=-\rho(a'(u)G^2)$, with norm at most $C\eta^{-2}$. Differentiate under the integral and use \cref{lem:resolvent-vertical-derivative}. -/)
  (latexEnv := "lemma")]
private theorem hasFDerivAt_integral_trace (ha : ∀ x, HasFDerivAt a a' x)
    (hu : ∀ x, ∀ y : ℝ, 0 < y → IsUnit (a x - (E + y * I : ℂ) • (1 : 𝔸)))
    (hn : ∀ x, ∀ y : ℝ, 0 < y → ‖Ring.inverse (a x - (E + y * I : ℂ) • (1 : 𝔸))‖ ≤ y⁻¹)
    {ρ : 𝔸 →L[ℂ] ℂ} (hρ : ∀ c d, ρ (c * d) = ρ (d * c)) {Λ : 𝔸 →L[ℝ] F →L[ℝ] ℂ}
    (hΛ : ∀ M u, Λ M u = ρ (a' u * M)) {η Y : ℝ} (hη : 0 < η) (hY : η ≤ Y) (x : F) :
    HasFDerivAt (fun x ↦ ∫ y in η..Y, ρ (Ring.inverse (a x - (E + y * I : ℂ) • (1 : 𝔸))))
      (Λ (I • (Ring.inverse (a x - (E + Y * I : ℂ) • (1 : 𝔸)) -
        Ring.inverse (a x - (E + η * I : ℂ) • (1 : 𝔸))))) x := by
  set G : F → ℝ → 𝔸 := fun x y ↦ Ring.inverse (a x - (E + y * I : ℂ) • (1 : 𝔸)) with hG
  have hc (x : F) := (resolvent_vertical (E := E) (hu x) hη hY).1
  have hsub : Ι η Y ⊆ Icc η Y := by rw [uIoc_of_le hY]; exact Ioc_subset_Icc_self
  have hpos {y : ℝ} (hy : y ∈ Ι η Y) : 0 < y := hη.trans_le (hsub hy).1
  have hd (x : F) (y : ℝ) (hy : 0 < y) :
      HasFDerivAt (fun x ↦ ρ (G x y)) (-(Λ (G x y * G x y))) x := by
    refine ((ρ.restrictScalars ℝ).hasFDerivAt.comp x
      (hasFDerivAt_inverse ((ha x).sub_const _) (hu x y hy))).congr_fderiv ?_
    ext u
    change ρ (-(G x y * a' u * G x y)) = -(Λ (G x y * G x y) u)
    rw [hΛ, map_neg, hρ, ← mul_assoc, hρ (G x y * G x y)]
  have hbound (x : F) (y : ℝ) (hy : y ∈ Ι η Y) : ‖-(Λ (G x y * G x y))‖ ≤ ‖Λ‖ * (η⁻¹ * η⁻¹) := by
    have h₁ : ‖G x y‖ ≤ η⁻¹ :=
      (hn x y (hpos hy)).trans (inv_anti₀ hη (hsub hy).1)
    rw [norm_neg]
    refine (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (norm_mul_le _ _).trans (mul_le_mul h₁ h₁ (norm_nonneg _) (by positivity))
  have hF : HasFDerivAt (fun x ↦ ∫ y in η..Y, ρ (G x y)) (∫ y in η..Y, -(Λ (G x y * G x y))) x := by
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (bound := fun _ ↦ ‖Λ‖ * (η⁻¹ * η⁻¹)) univ_mem (.of_forall fun x ↦ ?_) ?_ ?_
      (.of_forall fun y hy x _ ↦ hbound x y hy) intervalIntegrable_const
      (.of_forall fun y hy x _ ↦ hd x y (hpos hy))
    · exact ((ρ.continuous.comp_continuousOn (hc x)).mono hsub).aestronglyMeasurable
        measurableSet_uIoc
    · exact (ρ.continuous.comp_continuousOn (hc x)).intervalIntegrable_of_Icc hY
    · exact ((Λ.continuous.comp_continuousOn ((hc x).mul (hc x))).neg.mono
        hsub).aestronglyMeasurable measurableSet_uIoc
  refine hF.congr_fderiv ?_
  have h₁ : ∫ y in η..Y, Λ (G x y * G x y) = Λ (∫ y in η..Y, G x y * G x y) :=
    Λ.intervalIntegral_comp_comm
      (((hc x).mul (hc x)).intervalIntegrable_of_Icc hY)
  have h₂ : ∫ y in η..Y, G x y * G x y = (-I) • (G x Y - G x η) :=
    (resolvent_vertical (hu x) hη hY).2
  rw [intervalIntegral.integral_neg, h₁, h₂, ← map_neg, neg_smul, neg_neg]

/-- The linear functional in the derivative is the same at every energy. -/
-- leanbrowse: supporting = subtraction at two energies
@[blueprint "lem:integral-trace-pairing"
  (title := /-- A common pairing for vertical integrals -/)
  (statement := /-- For an affine family with derivative $T=pTp$ and trace $\rho$ satisfying $|\rho(Tu M)|\le c\|u\|\|M\|$, there is a linear map $L$ of norm at most $c$ such that the derivative of the integrated real trace at every admissible energy is $L(pG_Yp-pG_\eta p)$. Here $0<\eta\le Y$ and the resolvent norm is at most $1/y$ at height $y>0$. -/)
  (proof := /-- Compress the pairing in \cref{lem:resolvent-trace-integral-derivative} by cyclicity. -/)
  (latexEnv := "lemma")]
theorem exists_hasFDerivAt_integral_trace (ha : ∀ x, HasFDerivAt a a' x)
    {ρ : 𝔸 →L[ℂ] ℂ} (hρ : ∀ c d, ρ (c * d) = ρ (d * c)) {p : 𝔸} (hp : ∀ u, p * a' u * p = a' u)
    {c : ℝ} (hc : 0 ≤ c)
    (hρ' : ∀ u M, ‖ρ (a' u * M)‖ ≤ c * ‖u‖ * ‖M‖) :
    ∃ L : 𝔸 →L[ℝ] F →L[ℝ] ℝ, ‖L‖ ≤ c ∧ ∀ E : ℝ,
      (∀ x, ∀ y : ℝ, 0 < y → IsUnit (a x - (E + y * I : ℂ) • (1 : 𝔸))) →
      (∀ x, ∀ y : ℝ, 0 < y → ‖Ring.inverse (a x - (E + y * I : ℂ) • (1 : 𝔸))‖ ≤ y⁻¹) →
      ∀ {η Y : ℝ}, 0 < η → η ≤ Y → ∀ x,
        HasFDerivAt (fun x ↦ ∫ y in η..Y,
          (ρ (Ring.inverse (a x - (E + y * I : ℂ) • (1 : 𝔸)))).re)
          (L (p * Ring.inverse (a x - (E + Y * I : ℂ) • (1 : 𝔸)) * p -
            p * Ring.inverse (a x - (E + η * I : ℂ) • (1 : 𝔸)) * p)) x := by
  obtain ⟨Λ, hΛ⟩ := exists_pairing a' ρ
  -- the real part of the pairing, applied to `i M`
  let Λ' : 𝔸 →L[ℝ] F →L[ℝ] ℝ :=
    ((compL ℝ F ℂ ℝ reCLM).comp Λ).comp ((I • ContinuousLinearMap.id ℂ 𝔸).restrictScalars ℝ)
  have hΛ' (M : 𝔸) (u : F) : Λ' M u = (ρ (a' u * (I • M))).re := congrArg re (hΛ _ _)
  have hΛn : ‖Λ'‖ ≤ c := by
    refine opNorm_le_bound _ hc fun M ↦ opNorm_le_bound _ (by positivity) fun u ↦ ?_
    rw [hΛ', Real.norm_eq_abs]
    refine (abs_re_le_norm _).trans ((hρ' u _).trans_eq ?_)
    rw [norm_smul, norm_I, one_mul]
    ring
  have hpp (M : 𝔸) (u : F) : ρ (a' u * (p * M * p)) = ρ (a' u * M) := by
    rw [show a' u * (p * M * p) = (a' u * (p * M)) * p by noncomm_ring, hρ,
      show p * (a' u * (p * M)) = p * a' u * p * M by noncomm_ring, hp]
  refine ⟨Λ', hΛn, ?_⟩
  intro E hu hn η Y hη hY
  let G (x : F) (y : ℝ) := Ring.inverse (a x - (E + y * I : ℂ) • (1 : 𝔸))
  have hre (x : F) : ∫ y in η..Y, (ρ (G x y)).re = (∫ y in η..Y, ρ (G x y)).re :=
    reCLM.intervalIntegral_comp_comm ((ρ.continuous.comp_continuousOn
      (resolvent_vertical (hu x) hη hY).1).intervalIntegrable_of_Icc hY)
  have hf (x : F) : HasFDerivAt (fun x ↦ ∫ y in η..Y, (ρ (G x y)).re)
      (Λ' (p * G x Y * p - p * G x η * p)) x := by
    simp only [hre]
    refine (reCLM.hasFDerivAt.comp x
      (hasFDerivAt_integral_trace ha hu hn hρ hΛ hη hY x)).congr_fderiv ?_
    ext u
    change (Λ (I • (G x Y - G x η)) u).re = _
    rw [hΛ, hΛ', mul_smul_comm, mul_smul_comm, map_smul, map_smul, mul_sub, mul_sub, map_sub,
      map_sub, hpp, hpp]
  exact hf

/-- **Derivatives of the integrated trace of a resolvent.** Let `a` be a family with constant
derivative `a'`, where `‖a' u‖ ≤ c ‖u‖` and `p * a' u * p = a' u`, let `G x y = (a x - (E + i y))⁻¹`
have norm at most `1 / y`, and let `ρ` be a tracial functional with `‖ρ (a' u * M)‖ ≤ c ‖u‖ ‖M‖`.
The real part of `∫ y in η..Y, ρ (G x y)` is smooth in `x`. For `i ≥ 1` its `i`-th derivative at `x`
is at most `2 (i - 1)! (c Γ) ^ i`, if `Γ` bounds the norms of `p (G x η) p` and `p (G x Y) p`. -/
@[blueprint "lem:integrated-trace-derivatives"
  (title := /-- Derivatives of the integrated trace -/)
  (statement := /-- In the situation of \cref{lem:integral-trace-pairing} let $\|a'(u)\|\le c\|u\|$, $p\,a'(u)\,p=a'(u)$ and $|\rho(a'(u)M)|\le c\|u\|\|M\|$ for all $u,M$. Then $f(x)=\operatorname{Re}\int_\eta^Y\rho(G(x,y))\,dy$ is infinitely differentiable. If $\|p\,G(x,\eta)p\|\le\Gamma$ and $\|p\,G(x,Y)p\|\le\Gamma$, then $\|D^{i+1}f(x)\|\le2\,i!\,(c\Gamma)^{i+1}$ for all $i\ge0$. -/)
  (proof := /-- Since $\rho(a'(u)M)=\rho(p\,a'(u)\,p\,M)=\rho(a'(u)\,pMp)$, \cref{lem:integral-trace-pairing} gives $Df(x)u=\operatorname{Re}\rho(a'(u)\,\mathrm i(R_Y(x)-R_\eta(x)))$ with $R_y=p\,G(\cdot,y)\,p$. This is a linear function of $R_Y-R_\eta$ of norm at most $c$. Apply \cref{lem:compressed-resolvent-derivatives}. -/)
  (latexEnv := "lemma")]
theorem contDiff_and_norm_iteratedFDeriv_integral_trace_le (ha : ∀ x, HasFDerivAt a a' x)
    (hu : ∀ x, ∀ y : ℝ, 0 < y → IsUnit (a x - (E + y * I : ℂ) • (1 : 𝔸)))
    (hn : ∀ x, ∀ y : ℝ, 0 < y → ‖Ring.inverse (a x - (E + y * I : ℂ) • (1 : 𝔸))‖ ≤ y⁻¹)
    {ρ : 𝔸 →L[ℂ] ℂ} (hρ : ∀ c d, ρ (c * d) = ρ (d * c)) {p : 𝔸} (hp : ∀ u, p * a' u * p = a' u)
    {c : ℝ} (hc : 0 ≤ c) (ha' : ∀ u, ‖a' u‖ ≤ c * ‖u‖)
    (hρ' : ∀ u M, ‖ρ (a' u * M)‖ ≤ c * ‖u‖ * ‖M‖) {η Y : ℝ} (hη : 0 < η) (hY : η ≤ Y) :
    ContDiff ℝ ∞ (fun x ↦
      ∫ y in η..Y, (ρ (Ring.inverse (a x - (E + y * I : ℂ) • (1 : 𝔸)))).re) ∧
    ∀ {x : F} {Γ : ℝ}, ‖p * Ring.inverse (a x - (E + η * I : ℂ) • (1 : 𝔸)) * p‖ ≤ Γ →
      ‖p * Ring.inverse (a x - (E + Y * I : ℂ) • (1 : 𝔸)) * p‖ ≤ Γ → ∀ i : ℕ,
      ‖iteratedFDeriv ℝ (i + 1) (fun x ↦
        ∫ y in η..Y, (ρ (Ring.inverse (a x - (E + y * I : ℂ) • (1 : 𝔸)))).re) x‖ ≤
          2 * (i ! * (c * Γ) ^ (i + 1)) := by
  obtain ⟨Λ', hΛn, hΛ⟩ := exists_hasFDerivAt_integral_trace ha hρ hp hc hρ'
  have hf := hΛ E hu hn hη hY
  let G (x : F) (y : ℝ) := Ring.inverse (a x - (E + y * I : ℂ) • (1 : 𝔸))
  have hb (y : ℝ) (x : F) : HasFDerivAt (fun x ↦ a x - (E + y * I : ℂ) • (1 : 𝔸)) a' x :=
    (ha x).sub_const _
  obtain ⟨s₁, b₁⟩ := contDiff_and_norm_iteratedFDeriv_compression_le hp (hb Y)
    fun x ↦ hu x Y (hη.trans_le hY)
  obtain ⟨s₂, b₂⟩ := contDiff_and_norm_iteratedFDeriv_compression_le hp (hb η) fun x ↦ hu x η hη
  have hfd : fderiv ℝ (fun x ↦ ∫ y in η..Y, (ρ (G x y)).re) =
      Λ' ∘ fun x ↦ p * G x Y * p - p * G x η * p := funext fun x ↦ (hf x).fderiv
  refine ⟨contDiff_infty_iff_fderiv.2 ⟨fun x ↦ (hf x).differentiableAt, ?_⟩, ?_⟩
  · rw [hfd]; exact Λ'.contDiff.comp (s₁.sub s₂)
  intro x Γ h₁ h₂ i
  have hΓ : 0 ≤ Γ := (norm_nonneg _).trans h₁
  have ha'n : ‖a'‖ ≤ c := opNorm_le_bound _ hc ha'
  rw [← norm_iteratedFDeriv_fderiv, hfd]
  refine (Λ'.norm_iteratedFDeriv_comp_left (s₁.sub s₂).contDiffAt (n := i)
    (by exact_mod_cast le_top)).trans ?_
  have hb₁ : ‖iteratedFDeriv ℝ i (fun x ↦ p * G x Y * p) x‖ ≤ i ! * c ^ i * Γ ^ (i + 1) :=
    (b₁ i x).trans (by gcongr)
  have hb₂ : ‖iteratedFDeriv ℝ i (fun x ↦ p * G x η * p) x‖ ≤ i ! * c ^ i * Γ ^ (i + 1) :=
    (b₂ i x).trans (by gcongr)
  have hs : iteratedFDeriv ℝ i (fun x ↦ p * G x Y * p - p * G x η * p) x =
      iteratedFDeriv ℝ i (fun x ↦ p * G x Y * p) x -
        iteratedFDeriv ℝ i (fun x ↦ p * G x η * p) x :=
    congrFun (iteratedFDeriv_sub (i := i) (s₁.of_le (by exact_mod_cast le_top))
      (s₂.of_le (by exact_mod_cast le_top))) x
  rw [hs]
  calc _ ≤ c * (i ! * c ^ i * Γ ^ (i + 1) + i ! * c ^ i * Γ ^ (i + 1)) :=
        mul_le_mul hΛn ((norm_sub_le _ _).trans (add_le_add hb₁ hb₂)) (norm_nonneg _) hc
    _ = _ := by ring

end Integral

end

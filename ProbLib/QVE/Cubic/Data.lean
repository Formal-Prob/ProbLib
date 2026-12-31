/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Operator.BoundedMeasurable
public import ProbLib.QVE.Cubic.Auxiliary
public import ProbLib.QVE.Cubic.Reduction

import Architect
import ProbLib.QVE.SaturatedOperator

/-!
# Cubic data of a bounded solution

`QVE.exists_forall_cubicData` transfers the real equations for the phase, Perron function and
auxiliary function to the algebra of bounded measurable functions. The bounds are uniform in the
solution and do not require its imaginary part to be small.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal

namespace QVE

universe u

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]

/-! ## From real functions to the complex algebra -/

omit [IsProbabilityMeasure π] in
/-- The integral transform of a real function, as a complex function. -/
@[blueprint "lem:integral-transform-real"
  (title := /-- Integral transform of a real function -/)
  (statement := /-- For real $u$ the integral transform, \cref{def:integral-transform}, does not depend on whether $u$ is regarded as a real or as a complex function. -/)
  (proof := /-- The inclusion $\mathbb R\subset\mathbb C$ commutes with the integral. -/)
  (latexEnv := "lemma")]
private theorem integralTransform_coe (k : X → X → ℝ) (u : X → ℝ) (x : X) :
    integralTransform π k (fun y ↦ (u y : ℂ)) x = ((∫ y, k x y * u y ∂π : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  simp [integralTransform]

/-- The gap and the solution of the deflated equation in the algebra of bounded functions. -/
@[blueprint "lem:cubic-data-gap"
  (title := /-- Spectral gap in the algebra of bounded functions -/)
  (statement := /-- Let $k$ be a profile with bound $N$, \cref{def:qve-profile}, with Perron function $f$ with constant $C$, \cref{def:perron-function}, and $\lambda\le1$. Let $K\ge C(1+NC^2)(1+C^2)$ and $K\ge1+(N+C^3)C$. In $\mathcal B(X)$, \cref{def:bounded-measurable}, with $\varphi$ and $F$ from \cref{def:integral-functional,def:integral-transform-linear-map}, $\varphi(ft)=0$ implies $\|t\|\le K\|t-Ft-af\|$ for all $a\in\mathbb C$. If $|d|=1$, then for every $y$ there is $t$ with $\|t\|\le K\|y\|$ and $dt-Ft+\lambda\varphi(ft)f=y$. -/)
  (proof := /-- Evaluate with \cref{lem:to-bounded-real,lem:to-bounded-apply} and use \cref{prop:perron-complement-inverse} with $\theta=1$ and \cref{prop:perron-deflated-solution}. -/)
  (latexEnv := "lemma")]
private theorem gap_and_solution {k : X → X → ℝ} {f : X → ℝ} {N : ℝ≥0} {C K : ℝ}
    (hk : IsProfile π k N) (h : IsPerronFunction π k f C) (hle : ‖integralOperator ℝ π k‖ ≤ 1)
    (hK₁ : C * (1 + N * C ^ 2) * (1 + C ^ 2) ≤ K) (hK₂ : 1 + (N + C ^ 3) * C ≤ K) :
    (∀ (t : BoundedMeasurable X) (a : ℂ),
      integralLinearMap π (toBounded (fun x ↦ (f x : ℂ)) * t) = 0 →
      ‖t‖ ≤ K *
        ‖t - integralTransformLinearMap hk.toHasL2Rows t - a • toBounded (fun x ↦ (f x : ℂ))‖) ∧
    ∀ (d y : BoundedMeasurable X), (∀ x, ‖d x‖ = 1) →
      ∃ t : BoundedMeasurable X, ‖t‖ ≤ K * ‖y‖ ∧
        d * t - integralTransformLinearMap hk.toHasL2Rows t +
          (‖integralOperator ℝ π k‖ * integralLinearMap π (toBounded (fun x ↦ (f x : ℂ)) * t)) •
            toBounded (fun x ↦ (f x : ℂ)) = y := by
  have hC := h.one_le
  have hf := (toBounded_real h.measurable fun x ↦
    (abs_of_pos (h.pos_and_norm_le x).1).trans_le (h.le x)).1
  have hφ (t : BoundedMeasurable X) : integralLinearMap π (toBounded (fun x ↦ (f x : ℂ)) * t) =
      ∫ x, (f x : ℂ) * t x ∂π :=
    integral_congr_ae (.of_forall fun x ↦ congrArg (· * t x) (hf x))
  constructor
  · intro t a ht
    rw [hφ] at ht
    set w := t - integralTransformLinearMap hk.toHasL2Rows t - a • toBounded (fun x ↦ (f x : ℂ))
    have hK : 0 ≤ K := le_trans (by positivity) hK₂
    refine BoundedMeasurable.norm_le_of_forall_le (by positivity) fun x ↦ ?_
    refine (h.norm_le_of_sub_eq hk hle t.measurable ⟨_, t.norm_apply_le⟩ ht (a := a)
      (W := ‖w‖) (fun x ↦ ?_) x).trans (mul_le_mul_of_nonneg_right hK₁ (norm_nonneg _))
    rw [ofReal_one, one_mul, ← hf x]
    exact w.norm_apply_le x
  · intro d y hd
    obtain ⟨t, htm, htb, hte⟩ :=
      h.exists_solution hk hle d.measurable hd y.measurable y.norm_apply_le
    obtain ⟨h1, h2⟩ := toBounded_apply htm htb
    refine ⟨toBounded t, (h2 (by positivity)).trans (by gcongr), ?_⟩
    ext x
    simpa [hφ, integralTransformLinearMap_apply, h1, funext h1, hf] using hte x

/-- Bounds for a point of the unit circle. -/
@[blueprint "lem:unit-circle-bounds"
  (title := /-- A point of the unit circle -/)
  (statement := /-- If $c,s\in\mathbb R$ and $c^2+s^2=1$, then $|c|\le1$, $|s|\le1$ and $|c-is|=1$. -/)
  (proof := /-- Elementary. -/)
  (latexEnv := "lemma")]
private theorem unit_circle {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    |c| ≤ 1 ∧ |s| ≤ 1 ∧ ‖(c : ℂ) - I * s‖ = 1 := by
  refine ⟨abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg s]),
    abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg c]), ?_⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← h, ← normSq_eq_norm_sq, normSq_apply]
  simp
  ring

/-- Cubic data from real functions with the required relations. -/
@[blueprint "lem:cubic-data-assembly"
  (title := /-- Cubic data from real functions -/)
  (statement := /-- In the setting of \cref{lem:cubic-data-gap} let $r,c,s,t\colon X\to\mathbb R$ be measurable with $|r|,|t|\le K$, $C\le K$, $c^2+s^2=1$, and let $\eta,\alpha,\psi\in\mathbb R$ satisfy, with $\sigma=\int cf^3\,d\pi$, $s-Ts=\eta r$, $\alpha=\int fs\,d\pi\ge0$, $0\le\eta\le K\alpha(1-\lambda)$, $\int ft\,d\pi=0$, $t-Tt=cf^2-\sigma f$ and $2\int cf^2t\,d\pi=\psi+\int c^2f^4\,d\pi-\sigma^2$. Then $(f,r,c,s,t,\lambda,\alpha,\eta,\sigma,\psi)$ are cubic data with constant $K$, \cref{def:cubic-data}, in $\mathcal B(X)$. -/)
  (proof := /-- The gap and the solution are \cref{lem:cubic-data-gap}, the symmetry is \cref{lem:profile-symmetric}, and the other identities hold at every point by \cref{lem:to-bounded-real,lem:unit-circle-bounds,lem:integral-transform-real}. -/)
  (latexEnv := "lemma")]
private theorem cubicData_of_real {k : X → X → ℝ} {f r c s t : X → ℝ} {N : ℝ≥0} {C K η α ψ : ℝ}
    (hk : IsProfile π k N) (h : IsPerronFunction π k f C) (hle : ‖integralOperator ℝ π k‖ ≤ 1)
    (hK₁ : C * (1 + N * C ^ 2) * (1 + C ^ 2) ≤ K) (hK₂ : 1 + (N + C ^ 3) * C ≤ K) (hKC : C ≤ K)
    -- Modulus and phase
    (hrm : Measurable r) (hrK : ∀ x, |r x| ≤ K)
    (hcm : Measurable c) (hsm : Measurable s) (hcs : ∀ x, c x ^ 2 + s x ^ 2 = 1)
    -- Imaginary part of the equation and its Perron projection
    (hs : ∀ x, s x - ∫ y, k x y * s y ∂π = η * r x) (hα : ∫ x, f x * s x ∂π = α) (hα0 : 0 ≤ α)
    (hη0 : 0 ≤ η) (hη : η ≤ K * (α * (1 - ‖integralOperator ℝ π k‖)))
    -- Auxiliary equation on the Perron complement and its quadratic form
    (htm : Measurable t) (htK : ∀ x, |t x| ≤ K) (hto : ∫ x, f x * t x ∂π = 0)
    (ht : ∀ x, t x - ∫ y, k x y * t y ∂π = c x * f x ^ 2 - (∫ x, c x * f x ^ 3 ∂π) * f x)
    (hψ : 2 * ∫ x, c x * f x ^ 2 * t x ∂π =
      ψ + ∫ x, c x ^ 2 * f x ^ 4 ∂π - (∫ x, c x * f x ^ 3 ∂π) ^ 2) :
    CubicData (integralLinearMap π) (integralTransformLinearMap hk.toHasL2Rows)
      (toBounded fun x ↦ (f x : ℂ)) (toBounded fun x ↦ (r x : ℂ)) (toBounded fun x ↦ (c x : ℂ))
      (toBounded fun x ↦ (s x : ℂ)) (toBounded fun x ↦ (t x : ℂ)) ‖integralOperator ℝ π k‖ α η
      (∫ x, c x * f x ^ 3 ∂π) ψ K := by
  have hK := h.one_le.trans hKC
  obtain ⟨vf, nf⟩ := toBounded_real h.measurable fun x ↦
    (abs_of_pos (h.pos_and_norm_le x).1).trans_le (h.le x)
  obtain ⟨vr, nr⟩ := toBounded_real hrm hrK
  obtain ⟨vt, nt⟩ := toBounded_real htm htK
  obtain ⟨vc, nc⟩ := toBounded_real hcm fun x ↦ (unit_circle (hcs x)).1
  obtain ⟨vs, ns⟩ := toBounded_real hsm fun x ↦ (unit_circle (hcs x)).2.1
  have phase (x) := (unit_circle (hcs x)).2.2
  obtain ⟨gap, solve⟩ := gap_and_solution hk h hle hK₁ hK₂
  exact
    { one_le := hK, lam_nonneg := norm_nonneg _, lam_le_one := hle
      alpha_nonneg := hα0, eta_nonneg := hη0, eta_le := hη
      norm_f_le := (nf (zero_le_one.trans h.one_le)).trans hKC
      norm_r_le := nr (zero_le_one.trans hK), norm_k_le := nt (zero_le_one.trans hK)
      norm_c_le := nc zero_le_one, norm_s_le := ns zero_le_one
      -- Unit circle identities
      norm_phase_le := BoundedMeasurable.norm_le_of_forall_le zero_le_one fun x ↦ by
        simp [vc, vs, phase]
      sq_add_sq := BoundedMeasurable.ext fun x ↦ by
        simpa [vc, vs] using congrArg ofReal (hcs x)
      -- Real integrals embedded in ℂ
      norm_le := fun u ↦ by
        simpa [integralLinearMap_apply] using
          norm_integral_le_of_norm_le_const (μ := π) (.of_forall u.norm_apply_le)
      map_sq := by simp [integralLinearMap_apply, vf, ← ofReal_pow, integral_complex_ofReal,
        h.integral_sq]
      map_mul_s := by
        simp [integralLinearMap_apply, vf, vs, ← ofReal_mul, integral_complex_ofReal, hα]
      map_mul_k := by
        simp [integralLinearMap_apply, vf, vt, ← ofReal_mul, integral_complex_ofReal, hto]
      sigma_eq := by simp [integralLinearMap_apply, vc, vf, ← ofReal_mul, ← ofReal_pow,
        integral_complex_ofReal]
      psi_eq := by
        simp only [integralLinearMap_apply, BoundedMeasurable.mul_apply,
          BoundedMeasurable.pow_apply, vc, vf, vt, ← ofReal_mul, ← ofReal_pow,
          integral_complex_ofReal]
        exact_mod_cast hψ
      -- Operator equations, symmetry and inversion
      eigen := BoundedMeasurable.ext fun x ↦ by
        simp only [integralTransformLinearMap_apply, BoundedMeasurable.smul_apply, vf, funext vf,
          integralTransform_coe, h.eigen, ofReal_mul]
      im_eq := BoundedMeasurable.ext fun x ↦ by
        simp only [BoundedMeasurable.sub_apply, integralTransformLinearMap_apply,
          BoundedMeasurable.smul_apply, vs, vr, funext vs, integralTransform_coe]
        exact_mod_cast hs x
      k_eq := BoundedMeasurable.ext fun x ↦ by
        simp only [BoundedMeasurable.sub_apply, integralTransformLinearMap_apply,
          BoundedMeasurable.smul_apply, BoundedMeasurable.mul_apply, BoundedMeasurable.pow_apply,
          vt, vc, vf, funext vt, integralTransform_coe]
        exact_mod_cast ht x
      symm := fun u v ↦ hk.integral_mul_integralTransform u.measurable v.measurable
        u.norm_apply_le v.norm_apply_le
      gap := gap
      exists_solution := fun y ↦ solve _ y fun x ↦ by simp [vc, vs, norm_pow, phase] }

/-! ## Application to a bounded solution -/

/-- The phase of a function without zeros. -/
-- leanbrowse: supporting = phase identities
@[blueprint "lem:cubic-phase-functions"
  (title := /-- The phase of a function without zeros -/)
  (statement := /-- For $m\in\mathbb C\setminus\{0\}$ the numbers $c=\operatorname{Re}m/|m|$ and $s=\operatorname{Im}m/|m|$ satisfy $|c|\le1$ and $c^2+s^2=1$. -/)
  (proof := /-- Elementary. -/)
  (latexEnv := "lemma")]
theorem abs_phase_le_and_sq_add_sq {w : ℂ} (hw : 0 < ‖w‖) :
    |w.re / ‖w‖| ≤ 1 ∧ (w.re / ‖w‖) ^ 2 + (w.im / ‖w‖) ^ 2 = 1 := by
  refine ⟨abs_re_div_norm_le_one w, ?_⟩
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hw.ne'),
    ← normSq_eq_norm_sq, normSq_apply, sq, sq]

/-- For `λ` the saturated operator norm, `c₀ Im z ≤ C (∫ f Im m / ‖m‖) (1 - λ)`. -/
@[blueprint "lem:cubic-im-param"
  (title := /-- Bound for the imaginary part of the spectral parameter -/)
  (statement := /-- Let $S$ be a profile, \cref{def:qve-profile}, $m$ a bounded solution at $z$, \cref{def:qve-bounded-solution}, with $|m|\ge c_0>0$, and let the operator of the scaled kernel $S^{(|m|)}$, \cref{def:scaled-kernel}, have norm $\lambda$ and Perron function $f$ with constant $C$, \cref{def:perron-function}. Then $c_0\eta\le C\alpha(1-\lambda)$ for $\eta=\operatorname{Im}z$ and $\alpha=\int f\operatorname{Im}m/|m|\,d\pi$. -/)
  (proof := /-- By \cref{thm:qve-saturated-norm-formula}, $(1-\lambda)\alpha=\eta\int f|m|\,d\pi\ge\eta c_0C^{-1}$. -/)
  (latexEnv := "lemma")]
private theorem mul_im_param_le {S : X → X → ℝ} {M : ℝ≥0} {a : X → ℝ} {Φ : ℝ} {z : ℂ} {m : X → ℂ}
    {f : X → ℝ} {C c₀ : ℝ} (hS : IsProfile π S M)
    (hm : IsBoundedSolution (profileKernel π S) a Φ z m) (hc₀ : 0 < c₀) (hmc : ∀ x, c₀ ≤ ‖m x‖)
    (h : IsPerronFunction π (scaledKernel S fun x ↦ ‖m x‖) f C) :
    z.im * c₀ ≤ C * ((∫ x, f x * ((m x).im / ‖m x‖) ∂π) *
      (1 - ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖m x‖)‖)) := by
  have hC0 : 0 < C := by linarith [h.one_le]
  have hf0 (x) := (h.pos_and_norm_le x).1
  have hf (x) : ‖f x‖ ≤ C := by simpa using (h.pos_and_norm_le x).2
  have h1 := hm.one_sub_norm_saturated_mul hS h.measurable ⟨C, hf⟩ h.eigen
  have h2 : C⁻¹ * c₀ ≤ ∫ x, f x * ‖m x‖ ∂π := by
    have i1 : Integrable (fun x ↦ f x * ‖m x‖) π :=
      .of_bound (h.measurable.mul hm.measurable.norm).aestronglyMeasurable (C * Φ)
        (.of_forall fun x ↦ norm_mul_le_of_le (hf x)
          ((norm_norm _).trans_le (hm.norm_le x)))
    calc C⁻¹ * c₀ = ∫ _, C⁻¹ * c₀ ∂π := by simp
      _ ≤ _ := integral_mono (integrable_const _) i1 fun x ↦
        mul_le_mul (h.inv_le x) (hmc x) hc₀.le (hf0 x).le
  have h3 := mul_le_mul_of_nonneg_left h2 hm.im_param_nonneg
  rw [← h1, inv_mul_eq_div, ← mul_div_assoc, div_le_iff₀ hC0] at h3
  linarith

/-- **Cubic data of a bounded solution.** The constant depends on the bounds for the profile, for
the solution from both sides and for the Perron function only. -/
@[blueprint "thm:cubic-data-exists"
  (title := /-- Cubic data of a bounded solution -/)
  (statement := /-- For all $M,\Phi,C$ and $c_0>0$ there is $K\ge1$ with the following property. Let $S$ be a profile with bound $M$, \cref{def:qve-profile}, on a probability space, $m$ a bounded solution at $z$ with bound $\Phi$, \cref{def:qve-bounded-solution}, and $|m|\ge c_0$. Let the scaled kernel $S^{(|m|)}$, \cref{def:scaled-kernel}, have norm $\lambda\le1$ and Perron function $f$ with constant $C$, \cref{def:perron-function}. Put $r=|m|$, $c=\operatorname{Re}m/|m|$, $s=\operatorname{Im}m/|m|$, $\alpha=\int fs\,d\pi$, $\eta=\operatorname{Im}z$ and let $\sigma,\psi$ be the coefficients of \cref{def:qve-cubic-sigma,def:qve-cubic-psi}. Then $0\le\psi\le K$ and $\int c^2\,d\pi\le K(\psi+\sigma^2)$, and there is $k\colon X\to\mathbb R$ such that $(f,r,c,s,k,\lambda,\alpha,\eta,\sigma,\psi)$ are cubic data with constant $K$, \cref{def:cubic-data}, in the algebra of bounded measurable functions, \cref{def:bounded-measurable}, with the maps of \cref{def:integral-functional,def:integral-transform-linear-map}. -/)
  (proof := /-- Let $k$ be the auxiliary function of \cref{def:cubic-auxiliary}. Its properties are \cref{lem:cubic-auxiliary-bounds}, and the gap and the solution of the deflated equation are \cref{lem:cubic-data-gap}. The equation $s-Fs=\eta r$ is \cref{lem:qve-saturation}. The bound for $\eta$ is \cref{lem:cubic-im-param}. The relation $c^2+s^2=1$ is \cref{lem:cubic-phase-functions}, and the data are assembled in \cref{lem:cubic-data-assembly}. The operator is symmetric by \cref{lem:profile-symmetric}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_cubicData (M : ℝ≥0) (Φ C : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ} {f : X → ℝ}, IsProfile π S M →
      IsBoundedSolution (profileKernel π S) a Φ z m → (∀ x, c₀ ≤ ‖m x‖) →
      IsPerronFunction π (scaledKernel S fun x ↦ ‖m x‖) f C →
      ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖m x‖)‖ ≤ 1 →
      ∀ hF : HasL2Rows π (scaledKernel S fun x ↦ ‖m x‖) (Φ.toNNReal ^ 2 * M),
      0 ≤ cubicPsi π S m f ∧ cubicPsi π S m f ≤ K ∧
        ∫ x, ((m x).re / ‖m x‖) ^ 2 ∂π ≤ K * (cubicPsi π S m f + cubicSigma π m f ^ 2) ∧
        ∃ k : X → ℝ, CubicData (integralLinearMap π) (integralTransformLinearMap hF)
          (toBounded fun x ↦ (f x : ℂ)) (toBounded fun x ↦ (‖m x‖ : ℂ))
          (toBounded fun x ↦ (((m x).re / ‖m x‖ : ℝ) : ℂ))
          (toBounded fun x ↦ (((m x).im / ‖m x‖ : ℝ) : ℂ)) (toBounded fun x ↦ (k x : ℂ))
          ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖m x‖)‖
          (∫ x, f x * ((m x).im / ‖m x‖) ∂π) z.im (cubicSigma π m f) (cubicPsi π S m f) K := by
  obtain ⟨K₀, hK₀, haux⟩ := exists_forall_cubic_auxiliary.{u} (Φ.toNNReal ^ 2 * M) C
  set N : ℝ≥0 := Φ.toNNReal ^ 2 * M
  set K₁ := |C| * (1 + N * |C| ^ 2) * (1 + |C| ^ 2)
  set K₂ := (N + |C| ^ 3) * |C|
  have hp : 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ |C| ∧ 0 ≤ |Φ| ∧ 0 ≤ |C| / c₀ :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  refine ⟨K₀ + K₁ + K₂ + |C| + |Φ| + |C| / c₀, by linarith, ?_⟩
  intro X _ π _ S a z m f hS hm hmc h hle hF
  have hCa : |C| = C := abs_of_nonneg (by linarith [h.one_le])
  simp only [K₁, K₂, hCa] at *
  set K := K₀ + C * (1 + N * C ^ 2) * (1 + C ^ 2) + (N + C ^ 3) * C + C + |Φ| + C / c₀ with hK
  have hC1 := h.one_le
  have hk : IsProfile π (scaledKernel S fun x ↦ ‖m x‖) N := hS.scaledKernel hm.measurable.norm
    (fun x ↦ norm_nonneg _) fun x ↦ (hm.norm_le x).trans (Real.le_coe_toNNReal Φ)
  have hc (x) := abs_phase_le_and_sq_add_sq (hc₀.trans_le (hmc x))
  have hcm : Measurable fun x ↦ (m x).re / ‖m x‖ :=
    (measurable_re.comp hm.measurable).div hm.measurable.norm
  have hsm : Measurable fun x ↦ (m x).im / ‖m x‖ :=
    (measurable_im.comp hm.measurable).div hm.measurable.norm
  obtain ⟨ψ, hkm, hkb, hko, hke, hkψ, hψ0, hψK, hψ⟩ := haux hk h hle hcm fun x ↦ (hc x).1
  have hψe : cubicPsi π S m f = ψ := by rw [cubicPsi, cubicSigma]; linarith
  have hKK : K₀ ≤ K := by linarith
  have hα0 : 0 ≤ ∫ x, f x * ((m x).im / ‖m x‖) ∂π := integral_nonneg fun x ↦
    mul_nonneg (h.pos_and_norm_le x).1.le (div_nonneg (hm.im_nonneg x) (norm_nonneg _))
  rw [hψe]
  refine ⟨hψ0, hψK.trans hKK, hψ.trans (by rw [cubicSigma]; gcongr), _,
    cubicData_of_real hk h hle (by linarith) (by linarith) (by linarith) hm.measurable.norm
      (fun x ↦ ?_) hcm hsm (fun x ↦ (hc x).2) (fun x ↦ ?_) rfl hα0 hm.im_param_nonneg ?_
      hkm (fun x ↦ (hkb x).trans hKK) hko hke hkψ⟩
  · rw [abs_norm]
    exact (hm.norm_le x).trans ((le_abs_self Φ).trans (by linarith))
  · have h1 : ∫ y, scaledKernel S (fun x ↦ ‖m x‖) x y * ((m y).im / ‖m y‖) ∂π =
        (m x).im / ‖m x‖ - z.im * ‖m x‖ := hm.integralTransform_im_div_norm hS x
    rw [h1]
    ring
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (show C / c₀ ≤ K by linarith)
      (mul_nonneg hα0 (sub_nonneg.2 hle)))
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
    exact mul_im_param_le hS hm hc₀ hmc h

end QVE

end

end

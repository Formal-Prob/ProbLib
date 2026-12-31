/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Cubic.Expansion
public import ProbLib.QVE.Regularity.Extension

import Architect
import ProbLib.QVE.SaturatedOperator

/-!
# Regularity of the coefficients of the cubic equation

A bound above a set of energies gives Hölder estimates for the saturated norm, its Perron
function and the cubic coefficient on the corresponding closed rays in a bounded disc.
Passing down a ray bounds the norm by one even at its endpoint. This gives the cubic
expansion wherever the average imaginary part is small on these rays. Under a global
bound we also identify the support of the density of states.

## Main definitions

* `QVE.perronFunction`: the Perron function of a kernel function.
* `QVE.saturatedPerron`: the Perron function of the saturated operator of the extended solution.
* `QVE.shapeSigma`: the coefficient `σ` as a function on the closed half-plane.

## Main statements

* `QVE.exists_forall_isPerronFunction_saturatedPerron`: `f` is a Perron function with one constant.
* `QVE.exists_forall_abs_saturated_sub_le`: Hölder continuity of the norm, of `f` and of `σ`.
* `QVE.norm_saturated_extendedSolution_le_one`, `QVE.norm_saturated_extendedSolution_eq_one`.
* `QVE.exists_forall_isCubicExpansion_extendedSolution`: the cubic equation on closed rays.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Sections 8 and 9.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal NNReal Topology

namespace QVE

universe u

section Def

variable {X : Type*} [MeasurableSpace X]

open Classical in
/-- The Perron function of a kernel function. It is unique, see
`QVE.IsPerronFunction.perronFunction_eq`. If there is none, the value is `0`. -/
@[blueprint "def:the-perron-function"
  (title := /-- The Perron function of a kernel function -/)
  (statement := /-- Let $\pi$ be a measure on $X$ and $k$ a real kernel function. If $k$ has a Perron function with some constant, \cref{def:perron-function}, then $f_k$ is such a function. Otherwise $f_k=0$. -/)]
def perronFunction (π : Measure X) [SFinite π] (k : X → X → ℝ) : X → ℝ :=
  if h : ∃ f, ∃ C, IsPerronFunction π k f C then h.choose else 0

/-- The Perron function of the saturated operator of the extended solution at `z`. It has a meaning if
`Im z ≥ 0` and the solution is bounded. -/
@[blueprint "def:saturated-perron"
  (title := /-- Perron function of the saturated operator -/)
  (statement := /-- Let $\hat m(z)$ be the extended solution, \cref{def:qve-extended-solution}, for the kernel of a real function $S$ and $a\colon X\to\mathbb R$. The function $f_z$ is the Perron function, \cref{def:the-perron-function}, of the scaled kernel $S^{(|\hat m(z)|)}$, \cref{def:scaled-kernel}. -/)]
def saturatedPerron (π : Measure X) [SFinite π] (S : X → X → ℝ) (a : X → ℝ) (z : ℂ) : X → ℝ :=
  perronFunction π (scaledKernel S fun x ↦ ‖extendedSolution (profileKernel π S) a z x‖)

/-- The coefficient `σ` of the cubic equation as a function on the closed half-plane. -/
@[blueprint "def:shape-sigma"
  (title := /-- The coefficient $\sigma$ on the closed half-plane -/)
  (statement := /-- In the setting of \cref{def:saturated-perron} let $\sigma(z)=\int\frac{\operatorname{Re}\hat m(z)}{|\hat m(z)|}f_z^3\,d\pi$, which is the coefficient of \cref{def:qve-cubic-sigma} for $\hat m(z)$ and $f_z$. -/)]
def shapeSigma (π : Measure X) [SFinite π] (S : X → X → ℝ) (a : X → ℝ) (z : ℂ) : ℝ :=
  cubicSigma π (extendedSolution (profileKernel π S) a z) (saturatedPerron π S a z)

end Def

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
  {S : X → X → ℝ} {M : ℝ≥0} {a : X → ℝ} {A Φ : ℝ} {ρ : ℝ≥0∞} {L : ℕ} {z : ℂ}

/-- **Uniqueness of the Perron function.** -/
@[blueprint "lem:perron-function-unique"
  (title := /-- Uniqueness of the Perron function -/)
  (statement := /-- Let $k$ be a profile, \cref{def:qve-profile}, on a probability space with Perron function $f$, \cref{def:perron-function}. Then the function of \cref{def:the-perron-function} is $f$. -/)
  (proof := /-- Two Perron functions with constants $C$ and $C'$ are Perron functions with constant $\max(C,C')$, \cref{lem:perron-mono}. By \cref{prop:perron-lipschitz} with $k'=k$ they agree. -/)
  (latexEnv := "lemma")]
theorem IsPerronFunction.perronFunction_eq {k : X → X → ℝ} {f : X → ℝ} {C : ℝ} {N : ℝ≥0}
    (h : IsPerronFunction π k f C) (hk : IsProfile π k N) : perronFunction π k = f := by
  have hex : ∃ f, ∃ C, IsPerronFunction π k f C := ⟨f, C, h⟩
  rw [perronFunction, dite_eq_left hex]
  obtain ⟨C', h'⟩ := hex.choose_spec
  ext x
  have h1 := (h'.mono (le_max_right C C')).abs_sub_le (h.mono (le_max_left C C')) hk (δ := 0)
    (fun x ↦ by simp) x
  rw [mul_zero, mul_zero, mul_zero] at h1
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)

/-- Dependence of the scaled kernel on the scaling. -/
@[blueprint "lem:scaled-kernel-difference"
  (title := /-- Dependence of the scaled kernel on the scaling -/)
  (statement := /-- Let $S$ be a profile with bound $M$, \cref{def:qve-profile}, on a probability space, let $r,r',f$ be measurable with $|r|,|r'|\le P$, $|f|\le C$ and $|r-r'|\le h$. Then $|S^{(r)}f-S^{(r')}f|\le2PCMh$ for the scaled kernels of \cref{def:scaled-kernel}. -/)
  (proof := /-- The difference at $x$ is $(r-r')(x)\int rf\,d\kappa_x+r'(x)\int(r-r')f\,d\kappa_x$, where $\kappa_x$ has mass at most $M$ by \cref{lem:profile-kernel-bounded}. -/)
  (latexEnv := "lemma")]
theorem IsProfile.abs_integral_scaledKernel_sub_le (hS : IsProfile π S M) {r r' f : X → ℝ}
    (hr : Measurable r) (hr' : Measurable r') (hf : Measurable f) {P C h : ℝ}
    (hrP : ∀ x, ‖r x‖ ≤ P) (hrP' : ∀ x, ‖r' x‖ ≤ P) (hfC : ∀ x, ‖f x‖ ≤ C)
    (hh : ∀ x, ‖r x - r' x‖ ≤ h) (x : X) :
    |∫ y, QVE.scaledKernel S r x y * f y ∂π - ∫ y, QVE.scaledKernel S r' x y * f y ∂π| ≤
      2 * P * C * M * h := by
  have := hS.isFiniteKernel
  have e {r : X → ℝ} : ∫ y, QVE.scaledKernel S r x y * f y ∂π =
      r x * ∫ y, r y * f y ∂profileKernel π S x := by
    rw [hS.integral_profileKernel, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [QVE.scaledKernel, smul_eq_mul]
    ring
  have hi {r : X → ℝ} (hr : Measurable r) (hrP : ∀ x, ‖r x‖ ≤ P) :
      Integrable (fun y ↦ r y * f y) (profileKernel π S x) :=
    .of_bound (hr.mul hf).aestronglyMeasurable (P * C)
      (.of_forall fun y ↦ norm_mul_le_of_le (hrP y) (hfC y))
  have e2 : r x * ∫ y, r y * f y ∂profileKernel π S x -
      r' x * ∫ y, r' y * f y ∂profileKernel π S x =
      (r x - r' x) * ∫ y, r y * f y ∂profileKernel π S x +
        r' x * ∫ y, (r y - r' y) * f y ∂profileKernel π S x := by
    simp only [sub_mul]
    rw [integral_sub (hi hr hrP) (hi hr' hrP')]
    ring
  rw [e, e, e2]
  refine (norm_add_le_of_le
    (norm_mul_le_of_le (hh x) (hS.norm_integral_profileKernel_le
      (fun y ↦ norm_mul_le_of_le (hrP y) (hfC y)) x))
    (norm_mul_le_of_le (hrP' x) (hS.norm_integral_profileKernel_le
      (fun y ↦ norm_mul_le_of_le (hh y) (hfC y)) x))).trans_eq ?_
  ring

/-- **The Perron function of the extended solution**, with one constant on bounded sets. -/
@[blueprint "prop:saturated-perron-uniform"
  (title := /-- Perron function of the extended solution -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-lines}. All spectral parameters below have real part in $J$. If $\operatorname{Im}z\ge0$ and $|z|\le R$, then $|\hat m(z)|\ge C^{-1}$, \cref{def:qve-extended-solution}, and $f_z$, \cref{def:saturated-perron}, is a Perron function of $S^{(|\hat m(z)|)}$ with constant $C$, \cref{def:perron-function}. -/)
  (proof := /-- By \cref{thm:qve-extended-solves,prop:qve-bounds} the extension is bounded below. The scaled kernel is a uniformly primitive profile by \cref{lem:scaled-kernel-profile,lem:scaled-kernel-primitive}. Apply \cref{prop:perron-function-exists,lem:perron-function-unique} and enlarge the constant by \cref{lem:perron-mono}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_isPerronFunction_saturatedPerron (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {J : Set ℝ},
      HasBoundedSolutionOn π S a M A ρ L Φ J →
      ∀ z : ℂ, z.re ∈ J → 0 ≤ z.im → ‖z‖ ≤ R →
        (∀ x, C⁻¹ ≤ ‖extendedSolution (profileKernel π S) a z x‖) ∧
        IsPerronFunction π (scaledKernel S fun x ↦ ‖extendedSolution (profileKernel π S) a z x‖)
          (saturatedPerron π S a z) C := by
  obtain ⟨C₂, hC₂, hbd⟩ := exists_forall_isBoundedSolution_bounds.{u} M A Φ ρ L
  set K := C₂ * (1 + |R|)
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hC₂ (by linarith [abs_nonneg R])
  have hc₀ : 0 < K⁻¹ := by positivity
  obtain ⟨C₁, hC₁, hpf⟩ := exists_forall_isPerronFunction.{u} (Φ.toNNReal ^ 2 * M)
    ((K⁻¹ ^ 2) ^ L * ρ.toReal) L
  refine ⟨max C₁ K, hC₁.trans (le_max_left _ _), ?_⟩
  intro X _ π _ S a J hQ z hj hz hzR
  have hm := isBoundedSolution_extendedSolution hQ hj hz
  have hmc (x) : K⁻¹ ≤ ‖extendedSolution (profileKernel π S) a z x‖ := by
    rw [inv_le_iff_one_le_mul₀' (by positivity), mul_assoc]
    refine (hbd hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le hm x).1.trans ?_
    gcongr
    exact hzR.trans (le_abs_self R)
  have hmP (x) : ‖extendedSolution (profileKernel π S) a z x‖ ≤ Φ.toNNReal :=
    (hm.norm_le x).trans (Real.le_coe_toNNReal Φ)
  have hk := hQ.isProfile.scaledKernel hm.measurable.norm (fun x ↦ norm_nonneg _) hmP
  obtain ⟨f, hf⟩ := hpf hk
    (hQ.isProfile.isUniformlyPrimitive_scaledKernel hQ.isUniformlyPrimitive
      hm.measurable.norm hc₀ hmc hmP)
  refine ⟨fun x ↦ (inv_anti₀ (by positivity) (le_max_right _ _)).trans (hmc x), ?_⟩
  rw [saturatedPerron, hf.perronFunction_eq hk]
  exact hf.mono (le_max_left _ _)

/-- The phase of a complex number away from zero is Lipschitz continuous. -/
@[blueprint "lem:re-div-norm-lipschitz"
  (title := /-- The real part of the phase -/)
  (statement := /-- If $|v|,|w|\ge c>0$, then $\bigl|\frac{\operatorname{Re}v}{|v|}-\frac{\operatorname{Re}w}{|w|}\bigr|\le\frac2c|v-w|$. -/)
  (proof := /-- The difference is $\frac{\operatorname{Re}(v-w)}{|v|}+\frac{\operatorname{Re}w}{|w|}\cdot\frac{|w|-|v|}{|v|}$. -/)
  (latexEnv := "lemma")]
private theorem abs_re_div_norm_sub_le {v w : ℂ} {c : ℝ} (hc : 0 < c) (hv : c ≤ ‖v‖)
    (hw : c ≤ ‖w‖) : |v.re / ‖v‖ - w.re / ‖w‖| ≤ 2 / c * ‖v - w‖ := by
  have hv0 := hc.trans_le hv
  have hw0 := hc.trans_le hw
  have e : v.re / ‖v‖ - w.re / ‖w‖ =
      ((v - w).re + w.re / ‖w‖ * (‖w‖ - ‖v‖)) / ‖v‖ := by
    rw [sub_re]; field_simp; ring
  have h1 : |w.re / ‖w‖| ≤ 1 := by
    rw [abs_div, abs_norm]; exact div_le_one_of_le₀ (abs_re_le_norm _) (norm_nonneg _)
  have h2 : |‖w‖ - ‖v‖| ≤ ‖v - w‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le v w
  have h3 : |(v - w).re + w.re / ‖w‖ * (‖w‖ - ‖v‖)| ≤ 2 * ‖v - w‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    linarith [abs_re_le_norm (v - w)]
  rw [e, abs_div, abs_norm, show 2 / c * ‖v - w‖ = 2 * ‖v - w‖ / c by ring]
  exact div_le_div₀ (by positivity) h3 hc hv

/-- Dependence of `σ` on the solution and on the Perron function. -/
@[blueprint "lem:cubic-sigma-lipschitz"
  (title := /-- Dependence of $\sigma$ on the solution -/)
  (statement := /-- Let $f,f'$ be Perron functions with constant $C$ of two kernel functions, \cref{def:perron-function}, and $m,m'$ measurable with $|m|,|m'|\ge C^{-1}$. If $|m-m'|\le h$ and $|f-f'|\le e$, then the coefficients of \cref{def:qve-cubic-sigma} differ by at most $\frac2{C^{-1}}hC^3+3C^2e$. -/)
  (proof := /-- Use \cref{lem:re-div-norm-lipschitz} and $|f^3-f'^3|\le3C^2|f-f'|$. -/)
  (latexEnv := "lemma")]
private theorem abs_cubicSigma_sub_le {k k' : X → X → ℝ} {f f' : X → ℝ} {C h e : ℝ}
    (hf : IsPerronFunction π k f C) (hf' : IsPerronFunction π k' f' C) {m m' : X → ℂ}
    (hm : Measurable m) (hm' : Measurable m') (hmc : ∀ x, C⁻¹ ≤ ‖m x‖) (hmc' : ∀ x, C⁻¹ ≤ ‖m' x‖)
    (hh : ∀ x, ‖m x - m' x‖ ≤ h) (he : ∀ x, |f x - f' x| ≤ e) :
    |cubicSigma π m f - cubicSigma π m' f'| ≤ 2 / C⁻¹ * h * C ^ 3 + 3 * C ^ 2 * e := by
  have hC : 0 < C := by linarith [hf.one_le]
  have h1 (v : ℂ) : |v.re / ‖v‖| ≤ 1 := by
    rw [abs_div, abs_norm]; exact div_le_one_of_le₀ (abs_re_le_norm _) (norm_nonneg _)
  have hi {m : X → ℂ} {f : X → ℝ} {k : X → X → ℝ} (hm : Measurable m)
      (hf : IsPerronFunction π k f C) : Integrable (fun x ↦ (m x).re / ‖m x‖ * f x ^ 3) π := by
    refine .of_bound (((measurable_re.comp hm).div hm.norm).mul
      (hf.measurable.pow_const 3)).aestronglyMeasurable (1 * C ^ 3)
      (.of_forall fun x ↦ norm_mul_le_of_le (h1 _) ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (hf.pos_and_norm_le x).1.le 3)]
    exact pow_le_pow_left₀ (hf.pos_and_norm_le x).1.le (hf.le x) 3
  rw [cubicSigma, cubicSigma, ← integral_sub (hi hm hf) (hi hm' hf')]
  have h2 := norm_integral_le_of_norm_le_const (μ := π)
    (f := fun x ↦ (m x).re / ‖m x‖ * f x ^ 3 - (m' x).re / ‖m' x‖ * f' x ^ 3)
    (C := 2 / C⁻¹ * h * C ^ 3 + 3 * C ^ 2 * e) (.of_forall fun x ↦ ?_)
  · rwa [probReal_univ, mul_one] at h2
  have hx := (hf.pos_and_norm_le x).1.le
  have hx' := (hf'.pos_and_norm_le x).1.le
  have e1 : (m x).re / ‖m x‖ * f x ^ 3 - (m' x).re / ‖m' x‖ * f' x ^ 3 =
      ((m x).re / ‖m x‖ - (m' x).re / ‖m' x‖) * f x ^ 3 +
        (m' x).re / ‖m' x‖ * ((f x ^ 2 + f x * f' x + f' x ^ 2) * (f x - f' x)) := by ring
  rw [e1]
  have h4 : ‖f x ^ 3‖ ≤ C ^ 3 := by
    rw [Real.norm_of_nonneg (pow_nonneg hx 3)]; exact pow_le_pow_left₀ hx (hf.le x) 3
  have h5 : ‖f x ^ 2 + f x * f' x + f' x ^ 2‖ ≤ 3 * C ^ 2 := by
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [hf.le x, hf'.le x, mul_le_mul (hf.le x) (hf'.le x) hx' hC.le,
      pow_le_pow_left₀ hx (hf.le x) 2, pow_le_pow_left₀ hx' (hf'.le x) 2]
  refine (norm_add_le_of_le (norm_mul_le_of_le ((abs_re_div_norm_sub_le (inv_pos.2 hC) (hmc x)
    (hmc' x)).trans (mul_le_mul_of_nonneg_left (hh x) (by positivity))) h4)
    (norm_mul_le_of_le (h1 _) (norm_mul_le_of_le h5 (he x)))).trans_eq (by ring)

/-- The weight of the bad component is bounded. -/
-- leanbrowse: supporting = bad component
@[blueprint "lem:bad-component-weight"
  (title := /-- The weight of the bad component -/)
  (statement := /-- If $f$ is a Perron function with constant $C$, \cref{def:perron-function}, and $|m_x|\ge C^{-1}$, then $0\le f_x/|m_x|\le C^2$. -/)
  (proof := /-- Use $0<f\le C$. -/)
  (latexEnv := "lemma")]
theorem IsPerronFunction.norm_div_norm_le {k : X → X → ℝ} {f : X → ℝ} {C : ℝ}
    (hf : IsPerronFunction π k f C) {m : X → ℂ} {x : X} (hm : C⁻¹ ≤ ‖m x‖) :
    ‖((f x / ‖m x‖ : ℝ) : ℂ)‖ ≤ C ^ 2 := by
  have hC : 0 < C := by linarith [hf.one_le]
  have h1 : 1 ≤ C * ‖m x‖ := (inv_le_iff_one_le_mul₀' hC).1 hm
  rw [norm_real, norm_div, norm_norm, Real.norm_of_nonneg (hf.pos_and_norm_le x).1.le,
    div_le_iff₀ ((inv_pos.2 hC).trans_le hm)]
  calc f x ≤ C * 1 := by rw [mul_one]; exact hf.le x
    _ ≤ C * (C * ‖m x‖) := by gcongr
    _ = _ := by ring

/-- Perturbation of the weight `f / ‖m‖` and of the product `‖m‖ f`. -/
-- leanbrowse: supporting = bounds for the Perron weight
@[blueprint "lem:perron-weight-perturbation"
  (title := /-- Perturbation of the weights -/)
  (statement := /-- Let $C\ge1$, $0\le f'\le C$, $|m|,|m'|\ge C^{-1}$, $|m|\le B$, $|f-f'|\le h_1$ and $|m-m'|\le h_2$. Then $\bigl|\frac f{|m|}-\frac{f'}{|m'|}\bigr|\le Ch_1+C^3h_2$ and $\bigl||m|f-|m'|f'\bigr|\le Bh_1+Ch_2$. -/)
  (proof := /-- Write the difference as a sum of two differences. -/)
  (latexEnv := "lemma")]
theorem weight_sub_le {f f' B C h₁ h₂ : ℝ} {m m' : ℂ} (hC : 1 ≤ C) (hf : 0 ≤ f')
    (hf' : f' ≤ C) (hm : C⁻¹ ≤ ‖m‖) (hm' : C⁻¹ ≤ ‖m'‖) (hB : ‖m‖ ≤ B)
    (h1 : |f - f'| ≤ h₁) (h2 : ‖m - m'‖ ≤ h₂) :
    |f / ‖m‖ - f' / ‖m'‖| ≤ C * h₁ + C ^ 3 * h₂ ∧ |‖m‖ * f - ‖m'‖ * f'| ≤ B * h₁ + C * h₂ := by
  have hC0 : 0 < C := by linarith
  have h0 : 0 < ‖m‖ := (inv_pos.2 hC0).trans_le hm
  have h0' : 0 < ‖m'‖ := (inv_pos.2 hC0).trans_le hm'
  have hi : ‖m‖⁻¹ ≤ C := inv_le_of_inv_le₀ hC0 hm
  have hi' : ‖m'‖⁻¹ ≤ C := inv_le_of_inv_le₀ hC0 hm'
  have h3 : |‖m‖ - ‖m'‖| ≤ h₂ := (abs_norm_sub_norm_le _ _).trans h2
  have h4 : |‖m'‖ - ‖m‖| ≤ h₂ := by rwa [abs_sub_comm]
  have h5 : 0 ≤ h₁ := (abs_nonneg _).trans h1
  constructor
  · have e : f / ‖m‖ - f' / ‖m'‖ = ‖m‖⁻¹ * (f - f') + f' * ‖m‖⁻¹ * ‖m'‖⁻¹ * (‖m'‖ - ‖m‖) := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 h0),
      abs_of_nonneg (show 0 ≤ f' * ‖m‖⁻¹ * ‖m'‖⁻¹ by positivity)]
    calc _ ≤ C * h₁ + C * C * C * h₂ := by gcongr
      _ = _ := by ring
  · have e : ‖m‖ * f - ‖m'‖ * f' = ‖m‖ * (f - f') + f' * (‖m‖ - ‖m'‖) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_nonneg hf]
    have := h0.le.trans hB
    gcongr

/-- The integrand of `QVE.badComponent` is integrable. -/
-- leanbrowse: supporting = bounds for the Perron weight
@[blueprint "lem:bad-component-integrable"
  (title := /-- The integrand of the component -/)
  (statement := /-- Let $f$ be a Perron function with constant $C$, \cref{def:perron-function}, $m$ measurable with $|m|\ge C^{-1}$, and $g$ measurable and bounded. Then $\frac f{|m|}g$ is integrable. -/)
  (proof := /-- It is measurable, and it is bounded by \cref{lem:bad-component-weight}. -/)
  (latexEnv := "lemma")]
theorem integrable_weight_mul {f : X → ℝ} {m g : X → ℂ} {C B : ℝ} {k : X → X → ℝ}
    (hf : IsPerronFunction π k f C) (hm : Measurable m) (hmc : ∀ x, C⁻¹ ≤ ‖m x‖) (hg : Measurable g)
    (hB : ∀ x, ‖g x‖ ≤ B) : Integrable (fun x ↦ ((f x / ‖m x‖ : ℝ) : ℂ) * g x) π :=
  .of_bound ((measurable_ofReal.comp (hf.measurable.div hm.norm)).mul hg).aestronglyMeasurable
    (C ^ 2 * B) (.of_forall fun x ↦ norm_mul_le_of_le (hf.norm_div_norm_le (hmc x)) (hB x))

/-- The bad component of a function with nonnegative imaginary part is comparable to its average. -/
@[blueprint "lem:bad-component-comparable"
  (title := /-- The bad component and the average -/)
  (statement := /-- Let $m$ be measurable with $C^{-1}\le|m|\le\Phi$ and $f$ a Perron function with constant $C$, \cref{def:perron-function}. Let $g$ be bounded and measurable with $\operatorname{Im}g\ge0$. Then $\int\operatorname{Im}g\,d\pi\le C\Phi\operatorname{Im}\Theta(g)$ and $\operatorname{Im}\Theta(g)\le C^2\int\operatorname{Im}g\,d\pi$, \cref{def:qve-bad-component}. -/)
  (proof := /-- By \cref{lem:qve-bad-component-im}, $\operatorname{Im}\Theta(g)=\int\frac f{|m|}\operatorname{Im}g\,d\pi$, and $(C\Phi)^{-1}\le\frac f{|m|}\le C^2$ by \cref{lem:bad-component-weight}. -/)
  (latexEnv := "lemma")]
theorem IsPerronFunction.im_badComponent_comparable {k : X → X → ℝ} {f : X → ℝ} {C : ℝ}
    (hf : IsPerronFunction π k f C) {m g : X → ℂ} (hm : Measurable m) (hmc : ∀ x, C⁻¹ ≤ ‖m x‖)
    (hmP : ∀ x, ‖m x‖ ≤ Φ) (hg : Measurable g) {B : ℝ} (hgB : ∀ x, ‖g x‖ ≤ B)
    (hg0 : ∀ x, 0 ≤ (g x).im) :
    ∫ x, (g x).im ∂π ≤ C * Φ * (badComponent π m f g).im ∧
      (badComponent π m f g).im ≤ C ^ 2 * ∫ x, (g x).im ∂π := by
  have hC : 0 < C := by linarith [hf.one_le]
  have hm0 (x) : 0 < ‖m x‖ := (inv_pos.2 hC).trans_le (hmc x)
  have hw (x) := hf.norm_div_norm_le (hmc x)
  have i1 : Integrable (fun x ↦ (g x).im) π :=
    (Integrable.of_bound hg.aestronglyMeasurable B (.of_forall hgB)).im
  have i2 : Integrable (fun x ↦ ((f x / ‖m x‖ : ℝ) : ℂ) * g x) π :=
    integrable_weight_mul hf hm hmc hg hgB
  have i3 : Integrable (fun x ↦ f x * ((g x).im / ‖m x‖)) π :=
    i2.im.congr (.of_forall fun x ↦ by
      simp only [RCLike.im_eq_complex_im, im_ofReal_mul]; ring)
  rw [im_badComponent i2]
  constructor
  · rw [← integral_const_mul]
    refine integral_mono i1 (i3.const_mul _) fun x ↦ ?_
    have h1 : 1 ≤ C * f x := (inv_le_iff_one_le_mul₀' hC).1 (hf.inv_le x)
    have h2 : (g x).im ≤ Φ * ((g x).im / ‖m x‖) := by
      rw [← mul_div_assoc, le_div_iff₀ (hm0 x), mul_comm]
      exact mul_le_mul_of_nonneg_right (hmP x) (hg0 x)
    calc (g x).im ≤ (C * f x) * (g x).im := le_mul_of_one_le_left (hg0 x) h1
      _ ≤ (C * f x) * (Φ * ((g x).im / ‖m x‖)) :=
        mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)
      _ = _ := by ring
  · rw [← integral_const_mul]
    refine integral_mono i3 (i1.const_mul _) fun x ↦ ?_
    have h1 := (Real.le_norm_self _).trans ((norm_real _).symm.trans_le (hw x))
    calc _ = f x / ‖m x‖ * (g x).im := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (hg0 x)

/-- **Hölder continuity of the saturated operator.** The norm, the Perron function and the coefficient
`σ` have a common cube root estimate on the closed rays in a bounded disc. -/
@[blueprint "thm:saturated-holder"
  (title := /-- Hölder continuity of the norm, of the Perron function and of $\sigma$ -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there is $C\ge0$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-lines}. All spectral parameters below have real part in $J$. Let $z,w$ have nonnegative imaginary parts and modulus at most $R$. Let $\lambda_z$ be the norm of the operator of the scaled kernel $S^{(|\hat m(z)|)}$, \cref{def:scaled-kernel}. Then $|\lambda_z-\lambda_w|$, $|\sigma(z)-\sigma(w)|$ and $|f_z(x)-f_w(x)|$ for all $x$ are at most $C|z-w|^{1/3}$, \cref{def:saturated-perron,def:shape-sigma}. -/)
  (proof := /-- Use \cref{thm:qve-extended-solves,prop:saturated-perron-uniform,lem:perron-norm-le}. The extension is Hölder continuous by \cref{thm:qve-extended-holder}. By \cref{lem:scaled-kernel-profile,lem:scaled-kernel-difference} the transforms of $f_w$ under the two scaled kernels differ by at most $C|z-w|^{1/3}$, and \cref{prop:perron-eigenvalue-lipschitz,prop:perron-lipschitz} give the norm and function bounds. The coefficient bound follows from \cref{lem:cubic-sigma-lipschitz}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_saturated_sub_le (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {J : Set ℝ},
      HasBoundedSolutionOn π S a M A ρ L Φ J →
      ∀ z w : ℂ, z.re ∈ J → w.re ∈ J → 0 ≤ z.im → 0 ≤ w.im → ‖z‖ ≤ R → ‖w‖ ≤ R →
        |‖integralOperator ℝ π
            (scaledKernel S fun x ↦ ‖extendedSolution (profileKernel π S) a z x‖)‖ -
          ‖integralOperator ℝ π
            (scaledKernel S fun x ↦ ‖extendedSolution (profileKernel π S) a w x‖)‖| ≤
          C * ‖z - w‖ ^ (3⁻¹ : ℝ) ∧
        (∀ x, |saturatedPerron π S a z x - saturatedPerron π S a w x| ≤
          C * ‖z - w‖ ^ (3⁻¹ : ℝ)) ∧
        |shapeSigma π S a z - shapeSigma π S a w| ≤ C * ‖z - w‖ ^ (3⁻¹ : ℝ) := by
  obtain ⟨C₁, hC₁, hpf⟩ := exists_forall_isPerronFunction_saturatedPerron.{u} M A Φ R ρ L
  obtain ⟨H, hH⟩ := exists_forall_holderOnWith_extendedSolution.{u} M A Φ ρ L
  have hC0 : 0 < C₁ := by linarith
  set N := Φ.toNNReal ^ 2 * M
  set δ₀ := 2 * |Φ| * C₁ * M * H
  set D₁ := C₁ ^ 3 * δ₀
  set D₂ := (1 + 2 * C₁ ^ 2) * (C₁ * (1 + N * C₁ ^ 2) * (1 + C₁ ^ 2) * ((1 + C₁ ^ 4) * δ₀))
  set D₃ := 2 / C₁⁻¹ * H * C₁ ^ 3 + 3 * C₁ ^ 2 * D₂
  have hD : 0 ≤ D₁ ∧ 0 ≤ D₂ ∧ 0 ≤ D₃ := ⟨by positivity, by positivity, by positivity⟩
  refine ⟨D₁ + D₂ + D₃, by linarith, ?_⟩
  intro X _ π _ S a J hQ z w hj hk hz hw hzR hwR
  have hmz := isBoundedSolution_extendedSolution hQ hj hz
  have hmw := isBoundedSolution_extendedSolution hQ hk hw
  obtain ⟨hcz, hfz⟩ := hpf hQ z hj hz hzR
  obtain ⟨hcw, hfw⟩ := hpf hQ w hk hw hwR
  set d := ‖z - w‖ ^ (3⁻¹ : ℝ)
  have hd0 : 0 ≤ d := by positivity
  have hle {D : ℝ} (hD' : D ≤ D₁ + D₂ + D₃) : D * d ≤ (D₁ + D₂ + D₃) * d :=
    mul_le_mul_of_nonneg_right hD' hd0
  have hh (x) : ‖extendedSolution (profileKernel π S) a z x -
      extendedSolution (profileKernel π S) a w x‖ ≤ H * d := by
    have := (hH hQ x).dist_le ⟨hj, hz⟩ ⟨hk, hw⟩
    rwa [dist_eq_norm, dist_eq_norm] at this
  have hP {v : ℂ} (hv : IsBoundedSolution (profileKernel π S) a Φ v
      (extendedSolution (profileKernel π S) a v)) (x) :
      ‖‖extendedSolution (profileKernel π S) a v x‖‖ ≤ |Φ| :=
    (norm_norm _).trans_le ((hv.norm_le x).trans (le_abs_self Φ))
  have hδ := hQ.isProfile.abs_integral_scaledKernel_sub_le hmz.measurable.norm hmw.measurable.norm
    hfw.measurable (hP hmz) (hP hmw)
    (fun x ↦ (Real.norm_of_nonneg (hfw.pos_and_norm_le x).1.le).trans_le (hfw.le x))
    (fun x ↦ (abs_norm_sub_norm_le _ _).trans (hh x))
  have hk := hQ.isProfile.scaledKernel hmz.measurable.norm (fun x ↦ norm_nonneg _)
    (P := Φ.toNNReal) (fun x ↦ (hmz.norm_le x).trans (Real.le_coe_toNNReal Φ))
  have hf2 (x) := (hfz.abs_sub_le hfw hk hδ x).trans_eq
    (by simp only [D₂, δ₀, N]; ring : _ = D₂ * d)
  refine ⟨((hfz.abs_norm_sub_le hfw hk hδ).trans_eq (by simp only [D₁, δ₀]; ring)).trans
    (hle (D := D₁) (by linarith)), fun x ↦ (hf2 x).trans (hle (by linarith)), ?_⟩
  refine (abs_cubicSigma_sub_le hfz hfw hmz.measurable hmw.measurable hcz hcw hh hf2).trans ?_
  refine le_trans (le_of_eq ?_) (hle (D := D₃) (by linarith))
  simp only [D₃]
  ring

/-- **The saturated operator has norm at most one on each bounded ray.** -/
@[blueprint "prop:saturated-norm-le-one"
  (title := /-- The norm of the saturated operator on closed rays -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-lines}. All spectral parameters below have real part in $J$. If $\operatorname{Im}z\ge0$, then the operator of the scaled kernel $S^{(|\hat m(z)|)}$, \cref{def:scaled-kernel,def:qve-extended-solution}, has norm at most $1$. -/)
  (proof := /-- At $z+i\eta$ with $\eta>0$ use \cref{lem:profile-kernel-finite,prop:qve-saturated-spectrum}. Let $\eta\to0$ and use \cref{thm:saturated-holder,thm:qve-solution-spec,lem:qve-solution-bounded-solution,lem:qve-solution-average-pos,lem:qve-extended-solution-eq}. -/)
  (latexEnv := "proposition")]
theorem norm_saturated_extendedSolution_le_one
    {J : Set ℝ} (hQ : HasBoundedSolutionOn π S a M A ρ L Φ J) (hj : z.re ∈ J) (hz : 0 ≤ z.im) :
    ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖extendedSolution (profileKernel π S) a z x‖)‖ ≤
      1 := by
  have := hQ.isProfile.isFiniteKernel
  obtain ⟨C, hC, h⟩ := exists_forall_abs_saturated_sub_le M A Φ (‖z‖ + 1) ρ L
  obtain ⟨_, -, hsp⟩ := exists_forall_saturated_spectrum M A Φ ρ L
  have hlim : Tendsto (fun η : ℝ ↦ 1 + C * η ^ (3⁻¹ : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Continuous fun η : ℝ ↦ 1 + C * η ^ (3⁻¹ : ℝ) :=
      continuous_const.add (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with η hη
  have him : (z + η * I).im = z.im + η := by simp
  have hw : 0 < (z + η * I).im := by rw [him]; linarith [hη.1]
  have hn : ‖z - (z + η * I)‖ = η := by
    rw [sub_add_cancel_left, norm_neg, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg hη.1.le]
  have hR : ‖z + η * I‖ ≤ ‖z‖ + 1 := by
    refine norm_add_le_of_le le_rfl ?_
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hη.1.le]
    exact hη.2.le
  have h1 := (h hQ z _ hj (by simpa using hj) hz hw.le (by linarith) hR).1
  have hsol := isSolution_solution (profileKernel π S) hQ.measurable hw
  have h2 := (hsp hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le
    (hsol.isBoundedSolution hw (hQ.norm_solution_le _ (by simpa using hj) hw))
    (hsol.integral_im_pos π)).1
  rw [← extendedSolution_of_im_pos hQ.measurable hw] at h2
  rw [hn] at h1
  linarith [(abs_le.1 h1).2]

/-- **The support of the density of states** is the closure of the set on which the average of the
imaginary part of the extended solution is positive. -/
@[blueprint "prop:density-of-states-support"
  (title := /-- The support of the density of states as a closure -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. The support of the density of states, \cref{def:density-of-states}, is the closure of the set of $\tau\in\mathbb R$ with $\int\operatorname{Im}\hat m(\tau)\,d\pi>0$, \cref{def:qve-extended-solution}. -/)
  (proof := /-- By \cref{thm:qve-density-extended} the spectral measure at $x$ has the density $\frac1\pi\operatorname{Im}\hat m_x$, which is continuous by \cref{thm:qve-extended-holder}. By \cref{lem:profile-kernel-finite,thm:qve-extended-solves,prop:qve-bounds} it is positive at $\tau$ for every $x$ if the average is positive, and zero for every $x$ otherwise. -/)
  (latexEnv := "proposition")]
theorem support_densityOfStates_eq_closure (hQ : HasBoundedSolution π S a M A ρ L Φ) :
    (densityOfStates (profileKernel π S) a π).support =
      closure {t : ℝ | 0 < ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π} := by
  have := hQ.isProfile.isFiniteKernel
  obtain ⟨C, hC, h⟩ := exists_forall_isBoundedSolution_bounds M A Φ ρ L
  obtain ⟨H, hH⟩ := exists_forall_holderOnWith_extendedSolution M A Φ ρ L
  have hm (t : ℝ) := isBoundedSolution_extendedSolution hQ (Set.mem_univ _) (z := t) (by simp)
  have bounds (t : ℝ) := h hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le (hm t)
  have hdos {U : Set ℝ} (hU : MeasurableSet U) : (densityOfStates (profileKernel π S) a π) U =
      ∫⁻ x, (∫⁻ (t : ℝ), ENNReal.ofReal
        (Real.pi⁻¹ * (extendedSolution (profileKernel π S) a t x).im) ∂volume.restrict U) ∂π := by
    rw [densityOfStates, Measure.bind_apply hU (Kernel.aemeasurable _)]
    refine lintegral_congr fun x ↦ ?_
    rw [spectralMeasure_eq_withDensity_spectralDensity hQ x,
      withDensity_apply _ hU]
    rfl
  ext τ
  rw [Measure.mem_support_iff_forall, mem_closure_iff_nhds]
  constructor
  · intro h1 U hU
    obtain ⟨V, hVU, hVo, hτ⟩ := mem_nhds_iff.1 hU
    by_contra hne
    refine (h1 V (hVo.mem_nhds hτ)).ne' ?_
    rw [hdos hVo.measurableSet]
    refine (lintegral_congr fun x ↦ (setLIntegral_congr_fun hVo.measurableSet
      fun t ht ↦ ?_)).trans (by simp :
        ∫⁻ _ : X, (∫⁻ (_ : ℝ), 0 ∂volume.restrict V) ∂π = 0)
    have h2 : ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π ≤ 0 :=
      not_lt.1 fun h3 ↦ hne ⟨t, hVU ht, h3⟩
    have h3 := (bounds t x).2.2.2
    have h4 := (hm t).im_nonneg x
    have h5 : (extendedSolution (profileKernel π S) a t x).im = 0 :=
      le_antisymm (h3.trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) h2)) h4
    simp only [h5, mul_zero, ENNReal.ofReal_zero]
  · intro h1 U hU
    obtain ⟨V, hVU, hVo, hτ⟩ := mem_nhds_iff.1 hU
    obtain ⟨t₀, htV, ht₀⟩ := h1 V (hVo.mem_nhds hτ)
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    have hpos (x) : spectralMeasure (profileKernel π S) a x V ≠ 0 := by
      have h2 : 0 < (extendedSolution (profileKernel π S) a t₀ x).im :=
        (pos_iff_pos_of_mul_pos (ht₀.trans_le (bounds t₀ x).2.2.1)).1 (by linarith)
      have hc : Continuous fun t : ℝ ↦ (extendedSolution (profileKernel π S) a t x).im :=
        continuous_im.comp (((hH hQ x).continuousOn (by norm_num)).comp_continuous
          continuous_ofReal fun t ↦ by simp)
      rw [spectralMeasure_eq_withDensity_spectralDensity hQ x,
        withDensity_apply _ hVo.measurableSet]
      refine (setLIntegral_pos_iff (ENNReal.continuous_ofReal.comp
        (continuous_const.mul hc)).measurable).2 ?_ |>.ne'
      refine lt_of_lt_of_le ((hVo.inter (isOpen_lt continuous_const hc)).measure_pos volume
        ⟨t₀, htV, h2⟩) (measure_mono fun t ht ↦ ⟨?_, ht.1⟩)
      exact (ENNReal.ofReal_pos.2 (mul_pos (inv_pos.2 Real.pi_pos) ht.2)).ne'
    rw [densityOfStates, Measure.bind_apply hVo.measurableSet (Kernel.aemeasurable _),
      pos_iff_ne_zero, ne_eq, lintegral_eq_zero_iff (Kernel.measurable_coe _ hVo.measurableSet)]
    intro h0
    obtain ⟨x, hx⟩ := h0.exists
    exact hpos x hx

/-- If the average of the imaginary part of the extended solution vanishes at a real point, then the
solution is real there. -/
-- leanbrowse: supporting = zeros of the density
@[blueprint "lem:solution-real-of-average"
  (title := /-- The solution is real where the average density vanishes -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. If $r\in\mathbb R$ and $\int\operatorname{Im}\hat m(r)\,d\pi=0$ for the extended solution, \cref{def:qve-extended-solution}, then $\hat m_x(r)$ is real for every $x$. -/)
  (proof := /-- The imaginary part is nonnegative by \cref{thm:qve-extended-solves} and at most a multiple of its average by \cref{prop:qve-bounds}. -/)
  (latexEnv := "lemma")]
theorem im_extendedSolution_eq_zero (hQ : HasBoundedSolution π S a M A ρ L Φ) {r : ℝ}
    (hr : ∫ x, (extendedSolution (profileKernel π S) a r x).im ∂π = 0) (x : X) :
    (extendedSolution (profileKernel π S) a r x).im = 0 := by
  have hm := isBoundedSolution_extendedSolution hQ (Set.mem_univ _) (z := r) (by simp)
  obtain ⟨B, -, hB⟩ := exists_forall_isBoundedSolution_bounds M A Φ ρ L
  have h1 := (hB hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le hm x).2.2.2
  rw [hr, mul_zero] at h1
  exact h1.antisymm (hm.im_nonneg x)

/-- **The saturated operator has norm one on the support.** -/
@[blueprint "prop:saturated-norm-eq-one"
  (title := /-- The norm of the saturated operator on the support -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. The operator of the scaled kernel $S^{(|\hat m(\tau)|)}$ has norm $1$ for every real $\tau$ in the support of the density of states, \cref{def:density-of-states}. -/)
  (proof := /-- The upper bound is \cref{prop:saturated-norm-le-one}. The Perron function exists by \cref{prop:saturated-perron-uniform}. If $\int\operatorname{Im}\hat m(\tau)\,d\pi>0$, then $1-\lambda\le0$ by \cref{thm:qve-extended-solves,lem:bad-component-comparable,lem:qve-expansion-size} with $\operatorname{Im}z=0$. By \cref{prop:density-of-states-support} such points are dense in the support, and the norm is continuous by \cref{thm:saturated-holder}. -/)
  (latexEnv := "proposition")]
theorem norm_saturated_extendedSolution_eq_one (hQ : HasBoundedSolution π S a M A ρ L Φ) {τ : ℝ}
    (hτ : τ ∈ (densityOfStates (profileKernel π S) a π).support) :
    ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖extendedSolution (profileKernel π S) a τ x‖)‖ =
      1 := by
  refine le_antisymm (norm_saturated_extendedSolution_le_one hQ (mem_univ _) (by simp)) ?_
  obtain ⟨C, hC, h⟩ := exists_forall_abs_saturated_sub_le M A Φ (‖(τ : ℂ)‖ + 1) ρ L
  obtain ⟨C₁, hC₁, hpf⟩ :=
    exists_forall_isPerronFunction_saturatedPerron M A Φ (‖(τ : ℂ)‖ + 1) ρ L
  rw [support_densityOfStates_eq_closure hQ] at hτ
  have hlim : Tendsto (fun η : ℝ ↦ 1 - C * η ^ (3⁻¹ : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Continuous fun η : ℝ ↦ 1 - C * η ^ (3⁻¹ : ℝ) :=
      continuous_const.sub (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with η hη
  obtain ⟨t, ht, htη⟩ := Metric.mem_closure_iff.1 hτ η hη.1
  have hn : ‖(τ : ℂ) - t‖ < η := by rwa [← ofReal_sub, norm_real, ← dist_eq_norm]
  have hR : ‖(t : ℂ)‖ ≤ ‖(τ : ℂ)‖ + 1 := by
    have := norm_sub_norm_le (t : ℂ) τ
    rw [norm_sub_rev] at this
    linarith [hη.2]
  have h1 := (h hQ τ t trivial trivial (by simp) (by simp) (by linarith) hR).1
  have hmt := isBoundedSolution_extendedSolution hQ (Set.mem_univ _) (z := t) (by simp)
  obtain ⟨hct, hft⟩ := hpf hQ t trivial (by simp) hR
  have h2 := (im_badComponent_self hQ.isProfile hmt hft (inv_pos.2 (by linarith)) hct).2
  have h3 := (hft.im_badComponent_comparable hmt.measurable hct hmt.norm_le hmt.measurable
    hmt.norm_le hmt.im_nonneg).1
  obtain ⟨x₀⟩ : Nonempty X := π.nonempty_of_neZero
  have hΦ : 0 ≤ Φ := (norm_nonneg _).trans (hmt.norm_le x₀)
  rw [ofReal_im, mul_zero] at h2
  have h4 := lt_of_not_ge fun h4 ↦ (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by linarith) hΦ) h4).not_gt (ht.trans_le h3)
  have h5 := nonpos_of_mul_nonpos_left h2 h4
  rw [cubicBeta] at h5
  have h6 : C * ‖(τ : ℂ) - t‖ ^ (3⁻¹ : ℝ) ≤ C * η ^ (3⁻¹ : ℝ) := by gcongr
  linarith [(abs_le.1 h1).1]

/-- **The cubic equation on the closed rays.** It holds at every point at which the average of
the imaginary part of the extended solution is small, including the real points at which it vanishes. -/
@[blueprint "thm:qve-cubic-expansion-boundary"
  (title := /-- The cubic equation on closed rays -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there are $\varepsilon>0$ and $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-lines}. All spectral parameters below have real part in $J$. If $\operatorname{Im}z\ge0$, $|z|\le R$ and $\int\operatorname{Im}\hat m(z)\,d\pi\le\varepsilon$, then there is a cubic expansion at $\hat m(z)$, \cref{def:qve-extended-solution}, with the function $f_z$ of \cref{def:saturated-perron} and constant $C$, \cref{def:qve-cubic-expansion}. -/)
  (proof := /-- Apply \cref{thm:qve-cubic-expansion}. The hypotheses hold by \cref{thm:qve-extended-solves,prop:saturated-perron-uniform,prop:saturated-norm-le-one}, and $\alpha$ is small by \cref{lem:bad-component-comparable}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_isCubicExpansion_extendedSolution (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞)
    (L : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {J : Set ℝ},
      HasBoundedSolutionOn π S a M A ρ L Φ J →
      ∀ z : ℂ, z.re ∈ J → 0 ≤ z.im → ‖z‖ ≤ R →
        ∫ x, (extendedSolution (profileKernel π S) a z x).im ∂π ≤ ε →
        ∃ (b t : X → ℂ) (μ₁ μ₂ μ₃ : ℂ),
          IsCubicExpansion π S a z (extendedSolution (profileKernel π S) a z)
            (saturatedPerron π S a z) b t μ₁ μ₂ μ₃ C := by
  obtain ⟨C₁, hC₁, hpf⟩ := exists_forall_isPerronFunction_saturatedPerron.{u} M A Φ R ρ L
  obtain ⟨ε, C, hε, hC, hex⟩ := exists_forall_isCubicExpansion.{u} M Φ C₁
    (inv_pos.2 (zero_lt_one.trans_le hC₁))
  refine ⟨ε / C₁ ^ 2, C, by positivity, hC, ?_⟩
  intro X _ π _ S a J hQ z hj hz hzR hv
  have hm := isBoundedSolution_extendedSolution hQ hj hz
  obtain ⟨hc, hf⟩ := hpf hQ z hj hz hzR
  refine hex hQ.isProfile hm hc hf (norm_saturated_extendedSolution_le_one hQ hj hz) ?_
  refine (hf.im_badComponent_comparable hm.measurable hc hm.norm_le hm.measurable hm.norm_le
    hm.im_nonneg).2.trans ?_
  rw [le_div_iff₀ (by positivity)] at hv
  linarith

end QVE

end

end

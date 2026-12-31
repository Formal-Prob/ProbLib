/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Boundedness.Indecomposable

import Architect
import Mathlib.Probability.Kernel.WithDensity
import ProbLib.Analysis.ContinuityArgument
import ProbLib.Probability.Kernel.SubMarkov
import ProbLib.QVE.Measure

/-!
# Boundedness near the imaginary axis

For a block fully indecomposable kernel, the solution `m` of the quadratic vector equation without
shift is bounded on a strip `|Re z| ≤ δ` around the imaginary axis, where `δ` and the bound depend
only on the constants of the kernel. In particular it is bounded near `z = 0`.

On the axis `m = iv`, and `v` is bounded above and below. For `z = τ + iη` write `m = v (i + u)`.
Then

`u + P u = -τ v + i u (τ v + P u)`, where `P x (dy) = v x v y κ x (dy)`.

The kernel `P` has total masses at most one, and two consecutive powers of it dominate a multiple of
`π`, so `1 + P` has a bounded inverse on bounded functions. The equation therefore excludes a range
of sizes of `u`, and `u = 0` for `τ = 0`. As `u` is continuous in `τ`, it stays small.

## Main statements

* `QVE.exists_forall_im_solution_strip`: on the strip and for `Im z ≤ 1`, the solution is bounded
  and its imaginary part is bounded below.
* `QVE.exists_forall_norm_solution_le_of_abs_re_le`: the solution is bounded on the strip.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 6.1 (i) and its proof in Section 6.2

## Tags

quadratic vector equation, stability, continuity argument
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace QVE

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} {π : Measure X} {φ : ℝ≥0} {K : ℕ}
  {η τ : ℝ}

/-- The kernel `v x v y κ x (dy)` on the imaginary axis: its total masses are at most one, and two
consecutive powers dominate a multiple of `π`. -/
-- leanbrowse: supporting = kernel of the linearisation
@[blueprint "lem:qve-axis-kernel"
  (title := /-- The kernel of the linearisation on the axis -/)
  (statement := /-- Let $\kappa$ be a finite kernel that is block fully indecomposable with constants $\varphi$ and $K$, \cref{def:qve-block-indecomposable}, let $\eta>0$, $V>0$ and let $v$ be measurable with $V^{-1}\le v\le V$ and $v_x(\eta+\int v\,d\kappa_x)=1$ for all $x$. There is a finite kernel $P$ with $\int f\,dP_x=v_x\int v f\,d\kappa_x$ for all $f\colon X\to\mathbb C$, $P_x(X)\le1$, and $P^k_x\ge(V^{-2}\varphi)^kK^{-(k-1)}\pi$ for $k\in\{K+1,K+2\}$. -/)
  (proof := /-- Let $P_x(dy)=v_xv_y\kappa_x(dy)$. The total mass is $v_x\int v\,d\kappa_x=1-\eta v_x$. Since $P_x\ge V^{-2}\kappa_x$, \cref{lem:qve-block-indecomposable-mono} shows that $P$ is block fully indecomposable, and \cref{lem:qve-block-indecomposable-pow} applies. -/)
  (latexEnv := "lemma")]
private theorem exists_axis_kernel [IsFiniteKernel κ] (h : IsBlockFullyIndecomposable κ π φ K)
    (hη : 0 < η) {V : ℝ≥0} {v : X → ℝ≥0} (hvm : Measurable v)
    (hv : ∀ x, V⁻¹ ≤ v x ∧ v x ≤ V) (heq : ∀ x, (v x : ℝ) * (η + ∫ y, (v y : ℝ) ∂κ x) = 1) :
    ∃ P : Kernel X X, (∀ (f : X → ℂ) x, ∫ y, f y ∂P x = v x * ∫ y, v y * f y ∂κ x) ∧
      (∀ x, P x univ ≤ 1) ∧ ∀ k, K ≤ k + 2 → ∀ x,
        ((V⁻¹ ^ 2 * φ) ^ (k + 1) * (K : ℝ≥0)⁻¹ ^ k) • π ≤ (P ^ (k + 1)) x := by
  have hg : Measurable (Function.uncurry fun x y ↦ v x * v y) := by fun_prop
  have hg' : Measurable (Function.uncurry fun x y ↦ ((v x * v y : ℝ≥0) : ℝ≥0∞)) :=
    hg.coe_nnreal_ennreal
  refine ⟨κ.withDensity fun x y ↦ (v x * v y : ℝ≥0), fun f x ↦ ?_, fun x ↦ ?_, fun k hk x ↦
    (h.mono fun x ↦ ?_).smul_le_pow hk x⟩
  · rw [Kernel.integral_withDensity hg, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [NNReal.smul_def, Complex.real_smul]
    push_cast
    ring
  · rw [Kernel.withDensity_apply' _ hg', Measure.restrict_univ]
    have h1 : Integrable (fun y ↦ (v x : ℝ) * v y) (κ x) :=
      (Integrable.of_bound (μ := κ x) (by fun_prop) (V : ℝ) (.of_forall fun y ↦ by
        simpa using (hv y).2)).const_mul (v x : ℝ)
    have h2 : ∫⁻ y, ((v x * v y : ℝ≥0) : ℝ≥0∞) ∂κ x =
        ENNReal.ofReal (∫ y, (v x : ℝ) * v y ∂κ x) := by
      rw [ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun y ↦ by positivity)]
      refine lintegral_congr fun y ↦ ?_
      rw [← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal]
    rw [h2, integral_const_mul]
    refine ENNReal.ofReal_le_one.2 ?_
    nlinarith [heq x, mul_nonneg (v x).coe_nonneg hη.le]
  · rw [Kernel.withDensity_apply _ hg']
    refine Measure.le_iff.2 fun A hA ↦ ?_
    rw [withDensity_apply _ hA, smul_apply, ENNReal.smul_def, smul_eq_mul, ← setLIntegral_const]
    refine lintegral_mono fun y ↦ ENNReal.coe_le_coe.2 ?_
    rw [sq]
    exact mul_le_mul' (hv x).1 (hv y).1

/-- The equation for the relative deviation `u` of the solution from its value on the imaginary
axis. -/
-- leanbrowse: supporting = equation of the deviation
@[blueprint "lem:qve-axis-deviation"
  (title := /-- Equation for the deviation from the axis -/)
  (statement := /-- Let $m,s,t\in\mathbb C$, $v\ne0$, $\eta,\tau\in\mathbb R$ with $m(\tau+i\eta+is+t)=-1$ and $v(\eta+s)=1$. Then $u=m/v-i$ satisfies $u+vt=-\tau v+iu(\tau v+vt)$. -/)
  (proof := /-- Insert $m=v(i+u)$. -/)
  (latexEnv := "lemma")]
private theorem deviation_eq {m v s t : ℂ} (hv : v ≠ 0)
    (hm : m * (τ + η * Complex.I + (s * Complex.I + t)) = -1) (h : v * (η + s) = 1) :
    (m / v - Complex.I) + v * t =
      -(τ * v) + Complex.I * (m / v - Complex.I) * (τ * v + v * t) := by
  obtain ⟨u, rfl⟩ : ∃ u, m = v * (Complex.I + u) := ⟨m / v - Complex.I, by field_simp; ring⟩
  have hu : v * (Complex.I + u) / v - Complex.I = u := by field_simp; ring
  rw [hu]
  linear_combination (-Complex.I) * hm - (Complex.I + u) * h +
    (v * (τ + t) + (Complex.I + u) * (v * (η + s))) * Complex.I_sq

/-- The gap in the possible sizes of the deviation. -/
-- leanbrowse: supporting = gap of sizes
@[blueprint "lem:qve-deviation-gap"
  (title := /-- Gap of the deviation -/)
  (statement := /-- Let $\pi$ be a probability measure and $P$ a kernel with $P_x(X)\le1$, $P^L_x\ge\varepsilon\pi$ and $P^{L+1}_x\ge\varepsilon\pi$ for all $x$, where $\varepsilon>0$. Let $C\ge1$, $C\ge(L+1)/\varepsilon$, $0\le v\le V$ and $20C^2V|\tau|\le1$. If $u\colon X\to\mathbb C$ is measurable with $u+Pu=-\tau v+iu(\tau v+Pu)$ and $|u|\le1/(4C)$, then $|u|\le1/(8C)$. -/)
  (proof := /-- Let $r=1/(4C)$. Then $|Pu|\le r$, so $|u+Pu|\le V|\tau|(1+r)+r^2\le\frac r{2C}$, and \cref{prop:sub-markov-one-add} gives the claim. -/)
  (latexEnv := "lemma")]
private theorem norm_deviation_le [IsProbabilityMeasure π] {P : Kernel X X}
    (hP1 : ∀ x, P x univ ≤ 1) {ε : ℝ≥0} (hε : 0 < ε) {L : ℕ} (h₁ : ∀ x, ε • π ≤ (P ^ L) x)
    (h₂ : ∀ x, ε • π ≤ (P ^ (L + 1)) x) {C V : ℝ} (hC : 1 ≤ C) (hCε : (L + 1) / ε ≤ C)
    (hτ : 20 * C ^ 2 * V * |τ| ≤ 1) {v : X → ℝ} (hv0 : ∀ x, 0 ≤ v x) (hvV : ∀ x, v x ≤ V)
    {u : X → ℂ} (hu : Measurable u) (heq : ∀ x, u x + ∫ y, u y ∂P x =
      -(τ * v x) + Complex.I * u x * (τ * v x + ∫ y, u y ∂P x))
    (hr : ∀ x, ‖u x‖ ≤ 1 / (4 * C)) (x : X) : ‖u x‖ ≤ 1 / (4 * C) / 2 := by
  have hC0 : 0 < C := one_pos.trans_le hC
  set r : ℝ := 1 / (4 * C) with hrdef
  have hr0 : 0 < r := by positivity
  have hrC : C * r = 1 / 4 := by rw [hrdef]; field_simp
  have hr4 : r ≤ 1 / 4 := by nlinarith
  have hτr : V * |τ| * (5 * C) ≤ r := by
    rw [hrdef, le_div_iff₀ (by positivity)]
    linarith
  have : ∀ x, IsFiniteMeasure (P x) := fun x ↦ ⟨(hP1 x).trans_lt ENNReal.one_lt_top⟩
  have hG : ∀ x, ‖u x + ∫ y, u y ∂P x‖ ≤ V * |τ| * (1 + r) + r ^ 2 := fun x ↦ by
    have h1 : ‖∫ y, u y ∂P x‖ ≤ r :=
      (norm_integral_le_of_norm_le_const (.of_forall hr)).trans (mul_le_of_le_one_right hr0.le
        (ENNReal.toReal_mono ENNReal.one_ne_top (hP1 x)))
    have h2 : ‖(τ * v x : ℂ)‖ ≤ V * |τ| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hv0 x), mul_comm]
      exact mul_le_mul_of_nonneg_right (hvV x) (abs_nonneg _)
    rw [heq x]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul (Complex.I * u x), norm_mul Complex.I, Complex.norm_I, one_mul]
    have h3 := mul_le_mul (hr x) ((norm_add_le _ _).trans (add_le_add h2 h1)) (norm_nonneg _) hr0.le
    linarith
  have h4 := Kernel.norm_le_of_norm_add_integral_le hP1 hε h₁ h₂ hu.stronglyMeasurable
    ⟨r, hr⟩ hG x
  have hG0 : 0 ≤ V * |τ| * (1 + r) + r ^ 2 := (norm_nonneg _).trans (hG x)
  refine h4.trans ((mul_le_mul_of_nonneg_right hCε hG0).trans ?_)
  have hV0 : 0 ≤ V * |τ| := mul_nonneg ((hv0 x).trans (hvV x)) (abs_nonneg _)
  have h5 : C * r ^ 2 = r / 4 := by rw [sq, ← mul_assoc, hrC]; ring
  have h6 : C * (V * |τ| * (1 + r)) ≤ r / 4 := by
    have : C * (V * |τ|) * (1 + r) ≤ C * (V * |τ|) * (5 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC0.le hV0)
    linarith
  linarith

/-- The equation for the relative deviation of the solution, written with the kernel
`v x v y κ x (dy)`. -/
-- leanbrowse: supporting = equation of the deviation
@[blueprint "lem:qve-solution-deviation"
  (title := /-- Equation for the relative deviation of the solution -/)
  (statement := /-- Let $\kappa$ be a finite kernel, $\eta>0$, $\tau\in\mathbb R$, and let $v>0$ be bounded and measurable with $v_x(\eta+\int v\,d\kappa_x)=1$ for all $x$. Let $P$ be a kernel with $\int f\,dP_x=v_x\int vf\,d\kappa_x$ for $f\colon X\to\mathbb C$, and let $m$ be the function of \cref{def:qve-the-solution} for $a=0$. Then $u=m(\tau+i\eta)/v-i$ satisfies $u+Pu=-\tau v+iu(\tau v+Pu)$. -/)
  (proof := /-- Since $m(\tau+i\eta)$ is bounded, \cref{cor:qve-solution-norm}, it is integrable, and $(Pu)_x=v_x\left(\int m\,d\kappa_x-i\int v\,d\kappa_x\right)$. Insert this and the equation of \cref{thm:qve-solution-spec} in \cref{lem:qve-axis-deviation}. -/)
  (latexEnv := "lemma")]
private theorem solution_deviation_eq [IsFiniteKernel κ] (hη : 0 < η) {v : X → ℝ}
    (hvm : Measurable v) (hv0 : ∀ x, 0 < v x) {D : ℝ} (hvD : ∀ x, ‖v x‖ ≤ D)
    (heq : ∀ x, v x * (η + ∫ y, v y ∂κ x) = 1) {P : Kernel X X}
    (hP : ∀ (f : X → ℂ) x, ∫ y, f y ∂P x = (v x : ℂ) * ∫ y, (v y : ℂ) * f y ∂κ x) (τ : ℝ) (x : X) :
    solution κ 0 (τ + η * Complex.I) x / v x - Complex.I +
      ∫ y, (solution κ 0 (τ + η * Complex.I) y / v y - Complex.I) ∂P x =
      -(τ * v x) + Complex.I * (solution κ 0 (τ + η * Complex.I) x / v x - Complex.I) *
        (τ * v x + ∫ y, (solution κ 0 (τ + η * Complex.I) y / v y - Complex.I) ∂P x) := by
  have hz : 0 < ((τ : ℂ) + η * Complex.I).im := by simpa
  have hm := isSolution_solution κ (a := 0) measurable_const hz
  have hvc : ∀ x, (v x : ℂ) ≠ 0 := fun x ↦ by exact_mod_cast (hv0 x).ne'
  have hvi : Integrable (fun y ↦ (v y : ℂ)) (κ x) :=
    .of_bound (by fun_prop) D (.of_forall fun y ↦ by simpa using hvD y)
  have hmi : Integrable (solution κ 0 (τ + η * Complex.I)) (κ x) :=
    .of_bound hm.measurable.aestronglyMeasurable _ (.of_forall (norm_solution_le hz))
  have hPu : ∫ y, (solution κ 0 (τ + η * Complex.I) y / v y - Complex.I) ∂P x =
      v x * (∫ y, solution κ 0 (τ + η * Complex.I) y ∂κ x -
        (∫ y, v y ∂κ x : ℝ) * Complex.I) := by
    rw [hP, ← integral_complex_ofReal, ← integral_mul_const, ← integral_sub hmi
      (hvi.mul_const _)]
    congr 1
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    field_simp [hvc y]
  have hne : solution κ 0 (τ + η * Complex.I) x ≠ 0 := fun h ↦ by
    have := hm.im_pos x
    simp [h] at this
  rw [hPu]
  refine deviation_eq (s := (∫ y, v y ∂κ x : ℝ)) (hvc x) ?_ (by exact_mod_cast heq x)
  have h1 := hm.neg_inv_eq x
  simp only [Pi.zero_apply, Complex.ofReal_zero, add_zero] at h1
  rw [add_sub_cancel, ← h1]
  field_simp

/-- The deviation of the solution from its value on the imaginary axis is small on a strip. -/
-- leanbrowse: supporting = the strip with explicit constants
@[blueprint "lem:qve-strip-deviation"
  (title := /-- Small deviation on a strip -/)
  (statement := /-- Let $\pi$ be a probability measure, $\kappa$ a finite kernel, $\eta>0$, $v=\operatorname{Im}m(i\eta)$ for the function of \cref{def:qve-the-solution} with $a=0$, and $v\le V$. Let $P$ be a kernel with $\int f\,dP_x=v_x\int vf\,d\kappa_x$ for $f\colon X\to\mathbb C$, $P_x(X)\le1$, $P^L_x\ge\varepsilon\pi$ and $P^{L+1}_x\ge\varepsilon\pi$ for all $x$, where $\varepsilon>0$. If $C\ge1$, $C\ge(L+1)/\varepsilon$ and $20C^2V|\tau|\le1$, then $|m_x(\tau+i\eta)-iv_x|\le v_x/8$ for all $x$. -/)
  (proof := /-- Let $u=m(\tau+i\eta)/v-i$. By \cref{lem:qve-solution-deviation,lem:qve-imaginary-axis-equation}, $u+Pu=-\tau v+iu(\tau v+Pu)$, so \cref{lem:qve-deviation-gap} excludes sizes between $1/(8C)$ and $1/(4C)$. Moreover $u=0$ for $\tau=0$ by \cref{lem:qve-imaginary-axis}, and $u$ is Lipschitz continuous in $\tau$ by \cref{lem:qve-solution-lipschitz-height}, since $v$ is bounded below, \cref{lem:qve-imaginary-axis-log}. Conclude with \cref{lem:continuity-argument}, applied to $\theta\mapsto u$ at $\theta\tau$ for $0\le\theta\le1$. -/)
  (latexEnv := "lemma")]
private theorem norm_solution_sub_le_of_strip [IsFiniteKernel κ] [IsProbabilityMeasure π]
    (hη : 0 < η) {V : ℝ} (hV : ∀ x, (solution κ 0 (η * Complex.I) x).im ≤ V) {P : Kernel X X}
    (hP : ∀ (f : X → ℂ) x, ∫ y, f y ∂P x = ((solution κ 0 (η * Complex.I) x).im : ℂ) *
      ∫ y, ((solution κ 0 (η * Complex.I) y).im : ℂ) * f y ∂κ x)
    (hP1 : ∀ x, P x univ ≤ 1) {ε : ℝ≥0} (hε : 0 < ε) {L : ℕ} (h₁ : ∀ x, ε • π ≤ (P ^ L) x)
    (h₂ : ∀ x, ε • π ≤ (P ^ (L + 1)) x) {C : ℝ} (hC : 1 ≤ C) (hCε : (L + 1) / ε ≤ C)
    (hτ : 20 * C ^ 2 * V * |τ| ≤ 1) (x : X) :
    ‖solution κ 0 (τ + η * Complex.I) x - (solution κ 0 (η * Complex.I) x).im * Complex.I‖ ≤
      (solution κ 0 (η * Complex.I) x).im / 8 := by
  have hz : ∀ τ : ℝ, ((τ : ℂ) + η * Complex.I).im = η := fun τ ↦ by simp
  have hm := fun τ : ℝ ↦ isSolution_solution κ (a := 0) measurable_const
    (z := (τ : ℂ) + η * Complex.I) (by rwa [hz])
  have hm0 := isSolution_solution κ (a := 0) measurable_const (z := η * Complex.I) (by simpa)
  obtain ⟨hle, ⟨c, hc, hcv⟩, -⟩ := im_solution_mul_I_bounds (κ := κ) (π := π) hη
  have heq := im_solution_mul_I_mul_add (κ := κ) hη
  have hI := solution_zero_mul_I (κ := κ) η
  set v : X → ℝ := fun x ↦ (solution κ 0 (η * Complex.I) x).im with hv
  have hv0 : ∀ x, 0 < v x := hm0.im_pos
  have hvc : ∀ x, (v x : ℂ) ≠ 0 := fun x ↦ by exact_mod_cast (hv0 x).ne'
  have hvm : Measurable v := Complex.measurable_im.comp hm0.measurable
  have hC0 : 0 < C := one_pos.trans_le hC
  have hdiv : ∀ (w : ℂ) x, ‖w / v x‖ ≤ c⁻¹ * ‖w‖ := fun w x ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hv0 x).le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc (hcv x)) (norm_nonneg _)
  have hθ {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : |θ * τ| ≤ |τ| := by
    rw [abs_mul, abs_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hθ.2
  have key := norm_le_of_forall_norm_le_two_mul (b := 1 / (4 * C) / 2)
    (K := c⁻¹ * ((η * η)⁻¹ * |τ|))
    (u := fun θ x ↦ solution κ 0 ((θ * τ : ℝ) + η * Complex.I) x / v x - Complex.I) (by positivity)
    (fun θ _ θ' _ x ↦ ?_) (fun x ↦ ?_) (fun θ h hr ↦ ?_) x
  · rw [one_mul] at key
    have h1 : solution κ 0 (τ + η * Complex.I) x - v x * Complex.I =
        v x * (solution κ 0 (τ + η * Complex.I) x / v x - Complex.I) := by
      field_simp [hvc x]
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hv0 x).le,
      show v x / 8 = v x * (1 / 8) by ring]
    refine mul_le_mul_of_nonneg_left (key.trans ?_) (hv0 x).le
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [sub_sub_sub_cancel_right, ← sub_div]
    refine (hdiv _ x).trans ?_
    rw [mul_assoc, mul_assoc, ← abs_mul, mul_comm τ, sub_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hc).le
    refine (norm_solution_sub_solution_le measurable_zero (by rwa [hz]) (by rwa [hz]) x).trans_eq ?_
    rw [hz, hz, add_sub_add_right_eq_sub, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, div_eq_inv_mul]
  · simp only [zero_mul, Complex.ofReal_zero, zero_add]
    rw [hI x, mul_div_cancel_left₀ _ (hvc x), sub_self]
  · have hV0 : 0 ≤ V := (hv0 x).le.trans (hV x)
    exact norm_deviation_le hP1 hε h₁ h₂ hC hCε ((mul_le_mul_of_nonneg_left (hθ h)
      (by positivity)).trans hτ) (fun x ↦ (hv0 x).le) hV
      (((hm (θ * τ)).measurable.div (by fun_prop)).sub_const _)
      (solution_deviation_eq hη hvm hv0 hle heq hP (θ * τ))
      fun x ↦ (hr x).trans_eq (mul_div_cancel₀ _ two_ne_zero)

/-- **Bound on a strip around the imaginary axis.** For block fully indecomposable kernels and
without shift, the solution is bounded and its imaginary part is bounded below for `|Re z| ≤ δ` and
`0 < Im z ≤ 1`. The constants depend only on `φ`, `K` and on a bound `M` for the total masses. -/
@[blueprint "thm:qve-strip"
  (title := /-- Bound on a strip around the imaginary axis -/)
  (statement := /-- For all $\varphi>0$, $K\in\mathbb N$ and $M\ge0$ there are $\delta>0$ and $C\ge1$ such that the following holds. Let $\pi$ be a probability measure on $X$ and $\kappa$ a finite kernel that is reversible with respect to $\pi$, block fully indecomposable with constants $\varphi$ and $K$, \cref{def:qve-block-indecomposable}, and satisfies $\kappa_x(X)\le M$ for all $x$. Then $|m_x(z)|\le C$ and $\operatorname{Im}m_x(z)\ge C^{-1}$ for all $x\in X$ and all $z$ with $|\operatorname{Re}z|\le\delta$ and $0<\operatorname{Im}z\le1$, where $m$ is the function of \cref{def:qve-the-solution} for $a=0$. -/)
  (proof := /-- Let $z=\tau+i\eta$ and $v=\operatorname{Im}m(i\eta)$. By \cref{thm:qve-imaginary-axis-bound}, $V^{-1}\le v\le V$ with $V$ depending only on $\varphi,K,M$. \Cref{lem:qve-axis-kernel}, with \cref{lem:qve-imaginary-axis-equation}, gives the kernel needed in \cref{lem:qve-strip-deviation}, with $L=K+1$ and $\varepsilon$ depending only on $\varphi,K,V$. Hence $|m_x(z)-iv_x|\le v_x/8$ if $|\tau|\le\delta$. -/)
  (latexEnv := "theorem")]
theorem exists_forall_im_solution_strip (hφ : 0 < φ) (K : ℕ) (M : ℝ≥0) :
    ∃ δ > 0, ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type*} [MeasurableSpace X] (π : Measure X)
      [IsProbabilityMeasure π] (κ : Kernel X X) [IsFiniteKernel κ], κ.IsReversible π →
      (∀ x, κ x univ ≤ M) → IsBlockFullyIndecomposable κ π φ K → ∀ z : ℂ, |z.re| ≤ δ → 0 < z.im →
        z.im ≤ 1 → ∀ x, ‖solution κ 0 z x‖ ≤ C ∧ C⁻¹ ≤ (solution κ 0 z x).im := by
  rcases K.eq_zero_or_pos with rfl | hK
  · exact ⟨1, one_pos, 1, le_rfl, fun _ _ _ _ _ _ ⟨b, _⟩ _ _ _ _ x ↦ (b x).elim0⟩
  obtain ⟨V, hV1, hV⟩ := exists_forall_im_solution_mul_I_mem_Icc hφ K M
  lift V to ℝ≥0 using zero_le_one.trans hV1
  have hV0 : 0 < V := one_pos.trans_le (by exact_mod_cast hV1)
  have hK0 : (0 : ℝ≥0) < K := by exact_mod_cast hK
  set ε : ℕ → ℝ≥0 := fun k ↦ (V⁻¹ ^ 2 * φ) ^ (k + 1) * (K : ℝ≥0)⁻¹ ^ k with hε
  have hε0 : 0 < min (ε K) (ε (K + 1)) := lt_min (by positivity) (by positivity)
  set C : ℝ := max 1 (((K + 1 : ℕ) + 1) / (min (ε K) (ε (K + 1)) : ℝ≥0)) with hC
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC0 : 0 < C := one_pos.trans_le hC1
  refine ⟨(20 * C ^ 2 * V)⁻¹, by positivity, 2 * V, by linarith, ?_⟩
  intro X _ π _ κ _ hκ hM h z hzδ hz hz1 x
  have hvV := hV π κ hκ hM h z.im hz hz1
  have hm0 := isSolution_solution κ (a := 0) measurable_const (z := z.im * Complex.I) (by simpa)
  have heq := im_solution_mul_I_mul_add (κ := κ) hz
  have hv0 := hm0.im_pos
  obtain ⟨P, hP, hP1, hPk⟩ := exists_axis_kernel h hz (V := V)
    (v := fun x ↦ (solution κ 0 (z.im * Complex.I) x).im.toNNReal)
    (Complex.measurable_im.comp hm0.measurable).real_toNNReal
    (fun x ↦ ⟨by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hv0 x).le]; exact_mod_cast (hvV x).1, by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hv0 x).le]; exact (hvV x).2⟩)
    (fun x ↦ by simpa only [Real.coe_toNNReal _ (hv0 _).le] using heq x)
  simp only [Real.coe_toNNReal _ (hv0 _).le] at hP
  have hmono : ∀ {s t : ℝ≥0}, s ≤ t → s • π ≤ t • π := fun hst ↦ Measure.le_iff.2 fun A _ ↦ by
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
    gcongr
  have hdev := norm_solution_sub_le_of_strip hz (fun x ↦ (hvV x).2) hP hP1 hε0 (L := K + 1)
    (fun x ↦ (hmono (min_le_left _ _)).trans (hPk K (by omega) x))
    (fun x ↦ (hmono (min_le_right _ _)).trans
      (hPk (K + 1) (by omega) x)) hC1 (le_max_right _ _)
    (by rwa [← le_inv_mul_iff₀ (by positivity), mul_one]) x
  rw [Complex.re_add_im] at hdev
  have hv := hvV x
  set v := (solution κ 0 (z.im * Complex.I) x).im with hvdef
  have hvx : 0 < v := hv0 x
  constructor
  · have h1 := norm_le_norm_add_norm_sub' (solution κ 0 z x) (v * Complex.I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hvx.le] at h1
    linarith [hv.2]
  · have h2 := (Complex.abs_im_le_norm _).trans hdev
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at h2
    have h3 := (abs_le.1 h2).1
    have h4 : (2 * (V : ℝ))⁻¹ = (V : ℝ)⁻¹ / 2 := by rw [mul_inv, div_eq_inv_mul]
    rw [h4]
    linarith [hv.1]

/-- **Boundedness near the imaginary axis.** For block fully indecomposable kernels and without
shift, the solution is bounded for `|Re z| ≤ δ`. The constants depend only on `φ`, `K` and on a
bound `M` for the total masses. -/
@[blueprint "cor:qve-strip"
  (title := /-- Boundedness near the imaginary axis -/)
  (statement := /-- For all $\varphi>0$, $K\in\mathbb N$ and $M\ge0$ there are $\delta>0$ and $\Phi\ge1$ such that for all $\pi$ and $\kappa$ as in \cref{thm:qve-strip}, all $z\in\mathbb C$ with $|\operatorname{Re}z|\le\delta$ and all $x\in X$ one has $|m_x(z)|\le\Phi$, where $m$ is the function of \cref{def:qve-the-solution} for $a=0$. -/)
  (proof := /-- For $0<\operatorname{Im}z\le1$ this is \cref{thm:qve-strip}. For $\operatorname{Im}z>1$ use $|m_x(z)|\le1/\operatorname{Im}z$, \cref{cor:qve-solution-norm}, and for $\operatorname{Im}z\le0$ use $m=0$, \cref{lem:qve-solution-junk}. -/)
  (latexEnv := "corollary")]
theorem exists_forall_norm_solution_le_of_abs_re_le (hφ : 0 < φ) (K : ℕ) (M : ℝ≥0) :
    ∃ δ > 0, ∃ Φ : ℝ, 1 ≤ Φ ∧ ∀ {X : Type*} [MeasurableSpace X] (π : Measure X)
      [IsProbabilityMeasure π] (κ : Kernel X X) [IsFiniteKernel κ], κ.IsReversible π →
      (∀ x, κ x univ ≤ M) → IsBlockFullyIndecomposable κ π φ K → ∀ z : ℂ, |z.re| ≤ δ →
        ∀ x, ‖solution κ 0 z x‖ ≤ Φ := by
  obtain ⟨δ, hδ, C, hC, h⟩ := exists_forall_im_solution_strip hφ K M
  refine ⟨δ, hδ, C, hC, fun π _ κ _ hκ hM hb z hz x ↦ ?_⟩
  rcases le_or_gt z.im 0 with h0 | h0
  · simpa [solution_of_im_nonpos h0] using zero_le_one.trans hC
  rcases le_or_gt z.im 1 with h1 | h1
  · exact (h π κ hκ hM hb z hz h0 h1 x).1
  · exact ((norm_solution_le h0 x).trans (inv_le_one_of_one_le₀ h1.le)).trans hC

end QVE

end

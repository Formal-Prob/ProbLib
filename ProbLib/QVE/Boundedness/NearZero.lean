/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Invariance
public import ProbLib.QVE.Existence

import Architect
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import ProbLib.Probability.Kernel.Bound
import ProbLib.Probability.Kernel.Integrable
import ProbLib.Probability.Kernel.Reversible

/-!
# The variational principle on the imaginary axis

Without shift, the solution of the quadratic vector equation at `z = iη` is `i v` with `v > 0` and

`v x * (η + ∫ v dκ x) = 1`.

For `η = 0` this asks for a scaling that makes `v x κ(x, dy) v y` doubly stochastic. If `κ` is
reversible with respect to `π` and `η > 0`, the function `v` is the unique minimizer of the
functional

`J w = ∫ w (κ w) dπ - 2 ∫ log w dπ + 2 η ∫ w dπ`

on positive integrable functions. The proof is the identity

`J w - J v = ∬ v x v y G(u x u y) κ(x, dy) π(dx) + 2 η ∫ v G(u) dπ`, `u = w / v`,

with `G t = t - 1 - log t ≥ 0`. It needs no compactness, in contrast to the proof of Ajanki, Erdős
and Krüger, in which a claim of weak continuity is not correct.

## Main definitions

* `QVE.scalingEnergy`: the functional `J`.

## Main statements

* `QVE.im_solution_mul_I_mul_add`: the equation for `v`.
* `QVE.scalingEnergy_le_of_mul_add_eq_one`: a bounded solution minimizes `J`, also for `η = 0`.
* `QVE.scalingEnergy_solution_le`, `QVE.ae_eq_of_scalingEnergy_le`: `v` is the unique minimizer.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Lemma 6.8

## Tags

quadratic vector equation, matrix scaling, variational principle
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

namespace QVE

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} {π : Measure X} {η : ℝ}

/-- Without shift, the solution at a point of the imaginary axis is purely imaginary. -/
@[blueprint "lem:qve-imaginary-axis"
  (title := /-- The solution on the imaginary axis -/)
  (statement := /-- Let $\kappa$ be a finite kernel, $a=0$ and $\eta\in\mathbb R$. The function of \cref{def:qve-the-solution} satisfies $m_x(i\eta)=i\operatorname{Im}m_x(i\eta)$ for all $x$. -/)
  (proof := /-- Since $-\overline{i\eta}=i\eta$, \cref{cor:qve-symmetry} gives $m_x(i\eta)=-\overline{m_x(i\eta)}$. -/)
  (latexEnv := "lemma")]
theorem solution_zero_mul_I [IsFiniteKernel κ] (η : ℝ) (x : X) :
    solution κ 0 (η * Complex.I) x = (solution κ 0 (η * Complex.I) x).im * Complex.I := by
  have h := solution_zero_neg_conj (κ := κ) (η * Complex.I) x
  have h1 : -conj ((η : ℂ) * Complex.I) = η * Complex.I := by simp
  rw [h1] at h
  have hre := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.conj_re] at hre
  exact Complex.ext (by simpa using by linarith) (by simp)

/-- The equation on the imaginary axis, for the imaginary part of the solution. -/
@[blueprint "lem:qve-imaginary-axis-equation"
  (title := /-- The equation on the imaginary axis -/)
  (statement := /-- Let $\kappa$ be a finite kernel, $a=0$, $\eta>0$ and $v=\operatorname{Im}m(i\eta)$ for the function of \cref{def:qve-the-solution}. Then $v_x\left(\eta+\int v\,d\kappa_x\right)=1$ for all $x$. -/)
  (proof := /-- Insert $m=iv$, \cref{lem:qve-imaginary-axis}, into the equation for the imaginary part, \cref{lem:qve-im-eq}, which holds by \cref{thm:qve-solution-spec}. -/)
  (latexEnv := "lemma")]
theorem im_solution_mul_I_mul_add [IsFiniteKernel κ] (hη : 0 < η) (x : X) :
    (solution κ 0 (η * Complex.I) x).im * (η + ∫ y, (solution κ 0 (η * Complex.I) y).im ∂κ x) =
      1 := by
  have hm := isSolution_solution κ (a := 0) measurable_const (z := η * Complex.I) (by simpa)
  have h := hm.im_eq x
  have hv := hm.im_pos x
  have hn : ‖solution κ 0 (η * Complex.I) x‖ = (solution κ 0 (η * Complex.I) x).im := by
    conv_lhs => rw [solution_zero_mul_I]
    simp [abs_of_pos hv]
  rw [hn] at h
  have h1 : ((η : ℂ) * Complex.I).im = η := by simp
  rw [h1, sq, mul_assoc] at h
  exact mul_left_cancel₀ hv.ne' (h.symm.trans (mul_one _).symm)

/-- The functional `J w = ∫ w (κ w) dπ - 2 ∫ log w dπ + 2 η ∫ w dπ` on positive functions. If one of
the three integrals diverges, the integral has the junk value `0`; the theorems assume that they
exist. For a positive integrable `w` the value of the functional is `+∞` in the reference if one of
the other two diverges. -/
@[blueprint "def:qve-scaling-energy"
  (title := /-- Scaling functional -/)
  (statement := /-- For a kernel $\kappa$ on $X$, a measure $\pi$, $\eta\in\mathbb R$ and $w\colon X\to(0,\infty)$ let $J_\eta(w)=\int w_x\int w_y\,\kappa_x(dy)\,\pi(dx)-2\int\log w\,d\pi+2\eta\int w\,d\pi$. -/)]
noncomputable def scalingEnergy (κ : Kernel X X) (π : Measure X) (η : ℝ) (w : X → ℝ) : ℝ :=
  ∫ x, w x * ∫ y, w y ∂κ x ∂π - 2 * ∫ x, Real.log (w x) ∂π + 2 * η * ∫ x, w x ∂π

/-- The difference of the functional at `w` and at a bounded solution `v` of
`v x * (η + ∫ v dκ x) = 1` is a sum of two integrals of non-negative functions. -/
@[blueprint "lem:qve-scaling-energy-sub"
  (title := /-- Difference to the solution -/)
  (statement := /-- Let $\kappa$ be a finite kernel that is reversible with respect to a finite measure $\pi$, let $\eta\in\mathbb R$ and let $v>0$ be bounded and measurable with $\log v$ integrable and $v_x(\eta+\int v\,d\kappa_x)=1$ for all $x$. Let $w>0$ be measurable such that $w$ and $\log w$ are $\pi$-integrable and $w_xw_y$ is integrable against $\pi(dx)\,\kappa_x(dy)$. With $u=w/v$, $G(t)=t-1-\log t$ and $J_\eta$ from \cref{def:qve-scaling-energy}, $J_\eta(w)-J_\eta(v)=\iint v_xv_yG(u_xu_y)\,\kappa_x(dy)\,\pi(dx)+2\eta\int vG(u)\,d\pi$. -/)
  (proof := /-- Let $\ell=\log u$. The first integrand is $w_xw_y-v_xv_y-v_xv_y(\ell_x+\ell_y)$. By \cref{lem:compprod-integrable-mul,lem:reversible-integrable,lem:reversible-integral-integrable} the last two terms both integrate to $\int\ell v\,(\kappa v)\,d\pi$. The second integrand is $w-v-v\ell$. By the equation for $v$ the terms with $\ell$ add up to $-2\int\ell\,d\pi$. -/)
  (latexEnv := "lemma")]
private theorem scalingEnergy_sub_eq [IsFiniteKernel κ] [IsFiniteMeasure π] (hκ : κ.IsReversible π)
    {v w : X → ℝ} (hvm : Measurable v) (hv0 : ∀ x, 0 < v x) {D : ℝ} (hvD : ∀ x, ‖v x‖ ≤ D)
    (hvl : Integrable (fun x ↦ Real.log (v x)) π) (hv : ∀ x, v x * (η + ∫ y, v y ∂κ x) = 1)
    (hwm : Measurable w) (hw0 : ∀ x, 0 < w x) (hwi : Integrable w π)
    (hwl : Integrable (fun x ↦ Real.log (w x)) π)
    (hww : Integrable (fun p : X × X ↦ w p.1 * w p.2) (π ⊗ₘ κ)) :
    scalingEnergy κ π η w - scalingEnergy κ π η v =
      ∫ p, v p.1 * v p.2 * (w p.1 / v p.1 * (w p.2 / v p.2) - 1 -
        Real.log (w p.1 / v p.1 * (w p.2 / v p.2))) ∂(π ⊗ₘ κ) +
      2 * η * ∫ x, v x * (w x / v x - 1 - Real.log (w x / v x)) ∂π := by
  set ℓ : X → ℝ := fun x ↦ Real.log (w x) - Real.log (v x) with hℓ
  have hℓm : Measurable ℓ := by fun_prop
  have hℓi : Integrable ℓ π := hwl.sub hvl
  have hlog : ∀ x, Real.log (w x / v x) = ℓ x := fun x ↦ Real.log_div (hw0 x).ne' (hv0 x).ne'
  have hvi : Integrable v π := .of_bound hvm.aestronglyMeasurable D (.of_forall hvD)
  have hvℓ : Integrable (fun x ↦ v x * ℓ x) π :=
    hℓi.bdd_mul (c := D) hvm.aestronglyMeasurable (.of_forall hvD)
  have hvv := κ.integrable_fst_mul_snd hvm hvi hvm hvD
  have h1 := κ.integrable_fst_mul_snd (u := fun x ↦ v x * ℓ x) (by fun_prop) hvℓ hvm hvD
  have h2 := hκ.integrable_snd_mul_fst (u := fun x ↦ v x * ℓ x) (by fun_prop) hvℓ hvm hvD
  have h2' := hκ.integral_snd_mul_fst (u := fun x ↦ v x * ℓ x) (by fun_prop) hvℓ hvm hvD
  have e1 : ∀ p : X × X, v p.1 * v p.2 * (w p.1 / v p.1 * (w p.2 / v p.2) - 1 -
      Real.log (w p.1 / v p.1 * (w p.2 / v p.2))) =
      w p.1 * w p.2 - v p.1 * v p.2 - (v p.1 * ℓ p.1) * v p.2 - v p.1 * (v p.2 * ℓ p.2) := by
    intro p
    have ha := (hv0 p.1).ne'
    have hb := (hv0 p.2).ne'
    rw [Real.log_mul (div_pos (hw0 _) (hv0 _)).ne' (div_pos (hw0 _) (hv0 _)).ne', hlog, hlog]
    field_simp
    ring
  have e2 : ∀ x, v x * (w x / v x - 1 - Real.log (w x / v x)) = w x - v x - v x * ℓ x := by
    intro x
    have ha := (hv0 x).ne'
    rw [hlog]
    field_simp
  have e3 : ∫ x, v x * ℓ x * ∫ y, v y ∂κ x ∂π = ∫ x, ℓ x ∂π - η * ∫ x, v x * ℓ x ∂π := by
    rw [← integral_const_mul, ← integral_sub hℓi (hvℓ.const_mul η)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    linear_combination ℓ x * hv x
  have i1 : Integrable (fun p : X × X ↦ w p.1 * w p.2 - v p.1 * v p.2) (π ⊗ₘ κ) := hww.sub hvv
  have i2 : Integrable (fun p : X × X ↦ w p.1 * w p.2 - v p.1 * v p.2 - v p.1 * ℓ p.1 * v p.2)
    (π ⊗ₘ κ) := i1.sub h1
  have i3 : Integrable (fun x ↦ w x - v x) π := hwi.sub hvi
  simp_rw [e1, e2]
  rw [integral_sub i2 h2, integral_sub i1 h1, integral_sub hww hvv,
    integral_sub i3 hvℓ, integral_sub hwi hvi, h2', Measure.integral_compProd h1,
    Measure.integral_compProd hww, Measure.integral_compProd hvv]
  simp only [integral_const_mul, scalingEnergy]
  rw [e3, integral_sub hwl hvl]
  ring

/-- **Minimality of a scaling.** Let `η ≥ 0`. Every bounded function `v > 0` with integrable
logarithm and `v x * (η + ∫ v dκ x) = 1` minimizes the scaling functional among all positive
functions at which its three integrals exist. For `η = 0` this is the case of a doubly stochastic
scaling, and the minimizer need not be unique: if `κ` is the exchange of two points and `π` is
uniform, `v = (t, 1 / t)` is a solution for every `t > 0`. -/
@[blueprint "thm:qve-scaling-minimal"
  (title := /-- Minimality of a scaling -/)
  (statement := /-- Let $\kappa$ be a finite kernel that is reversible with respect to a finite measure $\pi$ and let $\eta\ge0$. Let $v>0$ be bounded and measurable with $\log v$ integrable and $v_x(\eta+\int v\,d\kappa_x)=1$ for all $x$. Let $w>0$ be measurable such that $w$ and $\log w$ are $\pi$-integrable and $w_xw_y$ is integrable against $\pi(dx)\,\kappa_x(dy)$. Then $J_\eta(v)\le J_\eta(w)$ for the functional of \cref{def:qve-scaling-energy}. -/)
  (proof := /-- Both integrands on the right side of \cref{lem:qve-scaling-energy-sub} are non-negative because $\log t\le t-1$. -/)
  (latexEnv := "theorem")]
theorem scalingEnergy_le_of_mul_add_eq_one [IsFiniteKernel κ] [IsFiniteMeasure π]
    (hκ : κ.IsReversible π) (hη : 0 ≤ η) {v w : X → ℝ} (hvm : Measurable v) (hv0 : ∀ x, 0 < v x)
    {D : ℝ} (hvD : ∀ x, ‖v x‖ ≤ D) (hvl : Integrable (fun x ↦ Real.log (v x)) π)
    (hv : ∀ x, v x * (η + ∫ y, v y ∂κ x) = 1) (hwm : Measurable w) (hw0 : ∀ x, 0 < w x)
    (hwi : Integrable w π) (hwl : Integrable (fun x ↦ Real.log (w x)) π)
    (hww : Integrable (fun p : X × X ↦ w p.1 * w p.2) (π ⊗ₘ κ)) :
    scalingEnergy κ π η v ≤ scalingEnergy κ π η w := by
  have hG : ∀ {t : ℝ}, 0 < t → 0 ≤ t - 1 - Real.log t := fun ht ↦
    sub_nonneg.2 (Real.log_le_sub_one_of_pos ht)
  rw [← sub_nonneg, scalingEnergy_sub_eq hκ hvm hv0 hvD hvl hv hwm hw0 hwi hwl hww]
  have hu := fun x ↦ div_pos (hw0 x) (hv0 x)
  exact add_nonneg (integral_nonneg fun p ↦ mul_nonneg (mul_pos (hv0 _) (hv0 _)).le
    (hG (mul_pos (hu _) (hu _)))) (mul_nonneg (by positivity)
    (integral_nonneg fun x ↦ mul_nonneg (hv0 _).le (hG (hu x))))

/-- Bounds for the solution on the imaginary axis that depend on `η`, and integrability of its
logarithm. -/
-- leanbrowse: supporting = rough bounds
@[blueprint "lem:qve-imaginary-axis-log"
  (title := /-- Rough bounds on the imaginary axis -/)
  (statement := /-- Let $\kappa$ be a finite kernel, $\pi$ a finite measure, $a=0$, $\eta>0$ and $v=\operatorname{Im}m(i\eta)$ for the function of \cref{def:qve-the-solution}. Then $v\le1/\eta$, there is $c>0$ with $v\ge c$, and $\log v$ is $\pi$-integrable. -/)
  (proof := /-- The upper bound is \cref{prop:qve-solution-norm}. With \cref{lem:qve-kernel-bound} it bounds $\int v\,d\kappa_x$, and the equation of \cref{lem:qve-imaginary-axis-equation} gives the lower bound. -/)
  (latexEnv := "lemma")]
theorem im_solution_mul_I_bounds [IsFiniteKernel κ] [IsFiniteMeasure π] (hη : 0 < η) :
    (∀ x, ‖(solution κ 0 (η * Complex.I) x).im‖ ≤ η⁻¹) ∧
      (∃ c > 0, ∀ x, c ≤ (solution κ 0 (η * Complex.I) x).im) ∧
      Integrable (fun x ↦ Real.log (solution κ 0 (η * Complex.I) x).im) π := by
  have hz : 0 < ((η : ℂ) * Complex.I).im := by simpa
  have hm := isSolution_solution κ (a := 0) measurable_const hz
  have hle : ∀ x, ‖(solution κ 0 (η * Complex.I) x).im‖ ≤ η⁻¹ := fun x ↦
    (Complex.abs_im_le_norm _).trans (by simpa using hm.norm_le hz x)
  have hc : ∀ x, (η + η⁻¹ * κ.bound.toReal)⁻¹ ≤ (solution κ 0 (η * Complex.I) x).im := fun x ↦ by
    have h1 : ∫ y, (solution κ 0 (η * Complex.I) y).im ∂κ x ≤ η⁻¹ * κ.bound.toReal :=
      (le_abs_self _).trans ((norm_integral_le_of_norm_le_const (.of_forall hle)).trans
        (mul_le_mul_of_nonneg_left (κ.measureReal_univ_le_bound x) (inv_pos.2 hη).le))
    have hv := hm.im_pos x
    rw [inv_le_iff_one_le_mul₀ (by positivity), ← im_solution_mul_I_mul_add (κ := κ) hη x]
    gcongr
  have hc0 : 0 < (η + η⁻¹ * κ.bound.toReal)⁻¹ := by positivity
  refine ⟨hle, ⟨_, hc0, hc⟩, .of_bound
    (Complex.measurable_im.comp hm.measurable).log.aestronglyMeasurable
    (|Real.log η⁻¹| + |Real.log (η + η⁻¹ * κ.bound.toReal)⁻¹|) (.of_forall fun x ↦ ?_)⟩
  have h1 := Real.log_le_log hc0 (hc x)
  have h2 := Real.log_le_log (hm.im_pos x) ((le_abs_self _).trans (hle x))
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le (Real.log (η + η⁻¹ * κ.bound.toReal)⁻¹), abs_nonneg (Real.log η⁻¹)]
  · linarith [le_abs_self (Real.log η⁻¹), abs_nonneg (Real.log (η + η⁻¹ * κ.bound.toReal)⁻¹)]

section Minimizer

variable [IsFiniteKernel κ] [IsFiniteMeasure π] {w : X → ℝ}

/-- **Variational principle.** Without shift, the imaginary part of the solution at `iη` minimizes
the scaling functional among all positive functions at which its three integrals exist. -/
@[blueprint "thm:qve-variational"
  (title := /-- Variational principle on the imaginary axis -/)
  (statement := /-- Let $\kappa$ be a finite kernel that is reversible with respect to a finite measure $\pi$, let $a=0$, $\eta>0$ and $v=\operatorname{Im}m(i\eta)$ for the function of \cref{def:qve-the-solution}. Let $w>0$ be measurable such that $w$ and $\log w$ are $\pi$-integrable and $w_xw_y$ is integrable against $\pi(dx)\,\kappa_x(dy)$. Then $J_\eta(v)\le J_\eta(w)$ for the functional of \cref{def:qve-scaling-energy}. -/)
  (proof := /-- This is \cref{thm:qve-scaling-minimal} for $v=\operatorname{Im}m(i\eta)$. The hypotheses hold by \cref{lem:qve-imaginary-axis-equation,lem:qve-imaginary-axis-log,thm:qve-solution-spec}. -/)
  (latexEnv := "theorem")]
theorem scalingEnergy_solution_le (hκ : κ.IsReversible π) (hη : 0 < η) (hwm : Measurable w)
    (hw0 : ∀ x, 0 < w x) (hwi : Integrable w π) (hwl : Integrable (fun x ↦ Real.log (w x)) π)
    (hww : Integrable (fun p : X × X ↦ w p.1 * w p.2) (π ⊗ₘ κ)) :
    scalingEnergy κ π η (fun x ↦ (solution κ 0 (η * Complex.I) x).im) ≤ scalingEnergy κ π η w := by
  have hm := isSolution_solution κ (a := 0) measurable_const (z := η * Complex.I) (by simpa)
  obtain ⟨hle, -, hvl⟩ := im_solution_mul_I_bounds (κ := κ) (π := π) hη
  exact scalingEnergy_le_of_mul_add_eq_one hκ hη.le (Complex.measurable_im.comp hm.measurable)
    hm.im_pos hle hvl (im_solution_mul_I_mul_add hη) hwm hw0 hwi hwl hww

/-- **Uniqueness of the minimizer.** A positive function at which the scaling functional is not
larger than at the solution is almost everywhere equal to it. -/
@[blueprint "prop:qve-variational-unique"
  (title := /-- Uniqueness of the minimizer -/)
  (statement := /-- In the situation of \cref{thm:qve-variational}, if $J_\eta(w)\le J_\eta(v)$ then $w=v$ almost everywhere with respect to $\pi$. -/)
  (proof := /-- Both integrals on the right side of \cref{lem:qve-scaling-energy-sub} vanish. Since $v>0$ and $t-1-\log t>0$ for $t\ne1$, the second gives $w/v=1$ almost everywhere. The hypotheses hold by \cref{lem:qve-imaginary-axis-equation,lem:qve-imaginary-axis-log}. -/)
  (latexEnv := "proposition")]
theorem ae_eq_of_scalingEnergy_le (hκ : κ.IsReversible π) (hη : 0 < η) (hwm : Measurable w)
    (hw0 : ∀ x, 0 < w x) (hwi : Integrable w π) (hwl : Integrable (fun x ↦ Real.log (w x)) π)
    (hww : Integrable (fun p : X × X ↦ w p.1 * w p.2) (π ⊗ₘ κ))
    (h : scalingEnergy κ π η w ≤ scalingEnergy κ π η fun x ↦ (solution κ 0 (η * Complex.I) x).im) :
    w =ᵐ[π] fun x ↦ (solution κ 0 (η * Complex.I) x).im := by
  have hm := isSolution_solution κ (a := 0) measurable_const (z := η * Complex.I) (by simpa)
  obtain ⟨hle, -, hvl⟩ := im_solution_mul_I_bounds (κ := κ) (π := π) hη
  set v : X → ℝ := fun x ↦ (solution κ 0 (η * Complex.I) x).im with hv
  have hv0 : ∀ x, 0 < v x := hm.im_pos
  have hvm : Measurable v := by have := hm.measurable; fun_prop
  have hu := fun x ↦ div_pos (hw0 x) (hv0 x)
  have hG : ∀ {t : ℝ}, 0 < t → 0 ≤ t - 1 - Real.log t := fun ht ↦
    sub_nonneg.2 (Real.log_le_sub_one_of_pos ht)
  have hsub := scalingEnergy_sub_eq hκ hvm hv0 hle hvl (im_solution_mul_I_mul_add hη) hwm hw0
    hwi hwl hww
  have h1 : 0 ≤ ∫ p, v p.1 * v p.2 * (w p.1 / v p.1 * (w p.2 / v p.2) - 1 -
      Real.log (w p.1 / v p.1 * (w p.2 / v p.2))) ∂(π ⊗ₘ κ) := integral_nonneg fun p ↦
    mul_nonneg (mul_pos (hv0 _) (hv0 _)).le (hG (mul_pos (hu _) (hu _)))
  have h2 : ∀ x, 0 ≤ v x * (w x / v x - 1 - Real.log (w x / v x)) := fun x ↦
    mul_nonneg (hv0 _).le (hG (hu x))
  have hvi : Integrable v π := .of_bound hvm.aestronglyMeasurable _ (.of_forall hle)
  have hi : Integrable (fun x ↦ v x * (w x / v x - 1 - Real.log (w x / v x))) π := by
    refine ((hwi.sub hvi).sub ((hwl.sub hvl).bdd_mul (c := η⁻¹) hvm.aestronglyMeasurable
      (.of_forall hle))).congr (.of_forall fun x ↦ ?_)
    have ha := (hv0 x).ne'
    change w x - v x - v x * (Real.log (w x) - Real.log (v x)) =
      v x * (w x / v x - 1 - Real.log (w x / v x))
    rw [Real.log_div (hw0 x).ne' ha]
    field_simp
  have h3 : ∫ x, v x * (w x / v x - 1 - Real.log (w x / v x)) ∂π = 0 := by
    refine le_antisymm ?_ (integral_nonneg h2)
    by_contra! h0
    nlinarith [mul_pos hη h0]
  filter_upwards [(integral_eq_zero_iff_of_nonneg h2 hi).1 h3] with x hx
  have hx' : w x / v x - 1 - Real.log (w x / v x) = 0 :=
    (mul_eq_zero.1 hx).resolve_left (hv0 x).ne'
  by_contra hne
  have := Real.log_lt_sub_one_of_pos (hu x) fun h1 ↦ hne ((div_eq_one_iff_eq (hv0 x).ne').1 h1)
  linarith

/-- The value of the scaling functional at the solution is at most its value at the constant
function `1`. -/
@[blueprint "cor:qve-scaling-energy-le"
  (title := /-- Value at the solution -/)
  (statement := /-- Let $\kappa$ be a finite kernel with $\kappa_x(X)\le M$ for all $x$ that is reversible with respect to a probability measure $\pi$, let $a=0$, $\eta>0$ and $v=\operatorname{Im}m(i\eta)$ for the function of \cref{def:qve-the-solution}. Then $J_\eta(v)\le M+2\eta$ for the functional of \cref{def:qve-scaling-energy}. -/)
  (proof := /-- Take $w=1$ in \cref{thm:qve-variational}. -/)
  (latexEnv := "corollary")]
theorem scalingEnergy_solution_le_add [IsProbabilityMeasure π] (hκ : κ.IsReversible π) (hη : 0 < η)
    {M : ℝ} (hM : ∀ x, (κ x).real Set.univ ≤ M) :
    scalingEnergy κ π η (fun x ↦ (solution κ 0 (η * Complex.I) x).im) ≤ M + 2 * η := by
  refine (scalingEnergy_solution_le hκ hη (w := fun _ ↦ 1) measurable_const (fun _ ↦ one_pos)
    (integrable_const _) (by simp) (by simp)).trans ?_
  have h1 : ∫ x, (κ x).real Set.univ ∂π ≤ M := by
    refine (integral_mono_of_nonneg (.of_forall fun x ↦ measureReal_nonneg)
      (integrable_const M) (.of_forall hM)).trans_eq (by simp)
  simpa [scalingEnergy] using h1

end Minimizer

end QVE

end

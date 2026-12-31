/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import ProbLib.Analysis.BoundedMeasurable
public import ProbLib.QVE.Cubic.Expansion

import Architect
import ProbLib.Operator.BoundedMeasurable
import ProbLib.QVE.Regularity.Continuation
import ProbLib.QVE.SaturatedOperator
import ProbLib.QVE.Stability

/-!
# The dual of the linearised quadratic vector equation

Let `m` solve the quadratic vector equation at `z` and let `g` solve it up to an error `d`. An average
`∫ w (g - m)` is, up to quadratic errors, a linear function of `d`: it is `∫ (T w) d` for the solution
`t = T w` of the dual equation `t - m² κ t = m² w`. Where the density is small this equation is almost
singular, and one solves `t - m² κ t = m² (w - a f / ‖m‖)` instead, where `f` is the Perron function of the
saturated operator and `a` is a number that depends on `w`. Then the average contains also the term `a Θ`,
where `Θ` is the bad component of `g - m`.

This file constructs `T` as a bounded linear operator on the bounded measurable functions. The operator
depends only on `m`, and not on `w`, `g` or `d`.

## Main statements

* `QVE.norm_integral_mul_sub_le_of_dual`, `QVE.norm_integral_mul_sub_le_of_dual_sub`: the average in terms
  of a solution of the dual equation.
* `QVE.exists_dual_operator`: the operator `T` if `1 - m² κ` is invertible.
* `QVE.exists_forall_dual_operator_of_average_pos`: the operator `T` where the average of `Im m` is positive.
* `QVE.exists_forall_dual_operator_of_alpha_le`: the operator `T` where the density is small.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.12 and Proposition 10.1

## Tags

quadratic vector equation, stability, dual equation
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace QVE

universe u

/-- A linear relation that is solvable with a bound is the graph of a bounded operator. -/
@[blueprint "lem:bounded-operator-of-graph"
  (title := /-- Operator with a given graph -/)
  (statement := /-- Let $V$ be a normed space over $\mathbb C$, $G\subseteq V\times V$ a linear subspace and $C\in\mathbb R$. Suppose that for every $w$ there is $t$ with $(w,t)\in G$, and that $\|t\|\le C\|w\|$ for all $(w,t)\in G$. There is a bounded linear operator $T$ on $V$ with $(w,Tw)\in G$ and $\|Tw\|\le C\|w\|$ for all $w$. -/)
  (proof := /-- By the bound for $w=0$ the element $t$ is unique. -/)
  (latexEnv := "lemma")]
private theorem exists_continuousLinearMap_of_graph {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (G : Submodule ℂ (V × V)) {C : ℝ} (h₁ : ∀ w, ∃ t, (w, t) ∈ G)
    (h₂ : ∀ p ∈ G, ‖p.2‖ ≤ C * ‖p.1‖) :
    ∃ T : V →L[ℂ] V, (∀ w, ‖T w‖ ≤ C * ‖w‖) ∧ ∀ w, (w, T w) ∈ G := by
  choose T hT using h₁
  have huniq {w t t' : V} (h : (w, t) ∈ G) (h' : (w, t') ∈ G) : t = t' := by
    have := h₂ _ (G.sub_mem h h')
    simp only [Prod.mk_sub_mk, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  let T' : V →ₗ[ℂ] V :=
    { toFun := T
      map_add' := fun u v ↦ huniq (hT _) (G.add_mem (hT u) (hT v))
      map_smul' := fun c u ↦ huniq (hT _) (G.smul_mem c (hT u)) }
  exact ⟨T'.mkContinuous C fun w ↦ h₂ _ (hT w), fun w ↦ h₂ _ (hT w), hT⟩

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ}
  {M : ℝ≥0} {a : X → ℝ} {z : ℂ}

/-- Let `t` solve the dual equation for `w - c u`. Then the average of
`g - m` against `w` is `∫ t d` up to `c ∫ u (g - m)` and a quadratic error. -/
@[blueprint "lem:qve-average-dual-sub"
  (title := /-- Averages from the dual equation up to a multiple -/)
  (statement := /-- Let $S$ be a profile with bound $M$ and kernel $\kappa$, \cref{def:qve-profile}, and let $m,g$ solve the equation at $z$ with errors $0$ and $d$, \cref{def:qve-perturbed}, where $|d|\le D$, $|g|\le G$ and $|g-m|\le H$. Let $w,t\in\mathcal B(X)$, \cref{def:bounded-measurable}, $u$ bounded and measurable, and $c\in\mathbb C$ with $t-m^2\kappa t=m^2(w-cu)$. Then $\big|\int w(g-m)\,d\pi\big|\le|c|\big|\int u(g-m)\,d\pi\big|+\big|\int td\,d\pi\big|+\|t\|G(HM+D)^2$. -/)
  (proof := /-- Apply \cref{lem:qve-duality} to $w-cu$, and bound the integrand on the right side. -/)
  (latexEnv := "lemma")]
theorem norm_integral_mul_sub_le_of_dual_sub (hS : IsProfile π S M) {m g d : X → ℂ}
    (hm : IsPerturbedSolution (profileKernel π S) a z 0 m)
    (hg : IsPerturbedSolution (profileKernel π S) a z d g) {D G H U : ℝ} (hd : ∀ x, ‖d x‖ ≤ D)
    (hG : ∀ x, ‖g x‖ ≤ G) (hH : ∀ x, ‖g x - m x‖ ≤ H) {u : X → ℂ} (hu : Measurable u)
    (hU : ∀ x, ‖u x‖ ≤ U) {w t : BoundedMeasurable X} {c : ℂ}
    (he : ∀ x, t x - m x ^ 2 * ∫ y, t y ∂profileKernel π S x = m x ^ 2 * (w x - c * u x)) :
    ‖∫ x, w x * (g x - m x) ∂π‖ ≤ ‖c‖ * ‖∫ x, u x * (g x - m x) ∂π‖ + ‖∫ x, t x * d x ∂π‖ +
      ‖t‖ * G * (H * M + D) ^ 2 := by
  have hwn := w.norm_apply_le
  have key := integral_mul_sub_eq_of_dual hS hm hg hd (w := fun x ↦ w x - c * u x)
    (W := ‖w‖ + ‖c‖ * U) (w.measurable.sub (hu.const_mul c))
    (fun x ↦ (norm_sub_le _ _).trans (add_le_add (hwn x) (norm_mul_le_of_le le_rfl (hU x))))
    t.measurable t.norm_apply_le he
  have hhm : Measurable fun x ↦ g x - m x := hg.measurable.sub hm.measurable
  have i₁ : Integrable (fun x ↦ w x * (g x - m x)) π :=
    .of_bound (w.measurable.mul hhm).aestronglyMeasurable (‖w‖ * H)
      (.of_forall fun x ↦ norm_mul_le_of_le (hwn x) (hH x))
  have i₂ : Integrable (fun x ↦ c * (u x * (g x - m x))) π :=
    (Integrable.of_bound (hu.mul hhm).aestronglyMeasurable (U * H)
      (.of_forall fun x ↦ norm_mul_le_of_le (hU x) (hH x))).const_mul c
  have e₁ : ∫ x, (w x - c * u x) * (g x - m x) ∂π =
      ∫ x, w x * (g x - m x) ∂π - c * ∫ x, u x * (g x - m x) ∂π := by
    rw [← integral_const_mul, ← integral_sub i₁ i₂]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [e₁] at key
  have e₂ : ‖∫ x, t x * (g x * (∫ y, (g y - m y) ∂profileKernel π S x + d x) ^ 2) ∂π‖ ≤
      ‖t‖ * G * (H * M + D) ^ 2 := by
    refine (norm_integral_le_of_norm_le_const (μ := π) (.of_forall fun x ↦ ?_)).trans_eq
      (by rw [probReal_univ, mul_one])
    rw [mul_assoc]
    refine norm_mul_le_of_le (t.norm_apply_le x)
      (norm_mul_le_of_le (hG x) ?_)
    rw [norm_pow]
    gcongr
    exact norm_add_le_of_le (hS.norm_integral_profileKernel_le hH x) (hd x)
  rw [← key] at e₂
  have e₃ := norm_add₃_le (a := c * ∫ x, u x * (g x - m x) ∂π) (b := ∫ x, t x * d x ∂π)
    (c := ∫ x, w x * (g x - m x) ∂π - c * ∫ x, u x * (g x - m x) ∂π - ∫ x, t x * d x ∂π)
  rw [norm_mul] at e₃
  have e₄ : c * ∫ x, u x * (g x - m x) ∂π + ∫ x, t x * d x ∂π +
      (∫ x, w x * (g x - m x) ∂π - c * ∫ x, u x * (g x - m x) ∂π - ∫ x, t x * d x ∂π) =
      ∫ x, w x * (g x - m x) ∂π := by ring
  rw [e₄] at e₃
  linarith

/-- **Averages from the dual equation.** Let `t` solve the dual equation for `w`. Then the average of `g - m`
against `w` is `∫ t d` up to a quadratic error. -/
@[blueprint "lem:qve-average-dual"
  (title := /-- Averages from the dual equation -/)
  (statement := /-- Let $S$ be a profile with bound $M$ and kernel $\kappa$, \cref{def:qve-profile}, and let $m,g$ solve the equation at $z$ with errors $0$ and $d\in\mathcal B(X)$, \cref{def:qve-perturbed,def:bounded-measurable}, where $|g|\le G$ and $|g-m|\le H$. If $w,t\in\mathcal B(X)$ satisfy $t-m^2\kappa t=m^2w$, then $\big|\int w(g-m)\,d\pi\big|\le\big|\int td\,d\pi\big|+\|t\|G(HM+\|d\|)^2$. -/)
  (proof := /-- This is \cref{lem:qve-average-dual-sub} with $c=0$. -/)
  (latexEnv := "lemma")]
theorem norm_integral_mul_sub_le_of_dual (hS : IsProfile π S M) {m g : X → ℂ}
    {d w t : BoundedMeasurable X} (hm : IsPerturbedSolution (profileKernel π S) a z 0 m)
    (hg : IsPerturbedSolution (profileKernel π S) a z d g) {G H : ℝ}
    (hG : ∀ x, ‖g x‖ ≤ G) (hH : ∀ x, ‖g x - m x‖ ≤ H)
    (he : ∀ x, t x - m x ^ 2 * ∫ y, t y ∂profileKernel π S x = m x ^ 2 * w x) :
    ‖∫ x, w x * (g x - m x) ∂π‖ ≤ ‖∫ x, t x * d x ∂π‖ + ‖t‖ * G * (H * M + ‖d‖) ^ 2 := by
  have := norm_integral_mul_sub_le_of_dual_sub hS hm hg d.norm_apply_le hG hH
    (u := fun _ ↦ 0) (U := 0) measurable_const (fun _ ↦ norm_zero.le) (w := w) (t := t) (c := 0)
    fun x ↦ by rw [he x, zero_mul, sub_zero]
  rwa [norm_zero, zero_mul, zero_add] at this

/-- **The dual operator where the linearisation is invertible.** -/
@[blueprint "lem:qve-dual-operator"
  (title := /-- The dual operator -/)
  (statement := /-- Let $S$ be a profile with kernel $\kappa$, \cref{def:qve-profile}, and $m\colon X\to\mathbb C$ measurable with $|m|\le\Phi$. Suppose that for every $y\in\mathcal B(X)$, \cref{def:bounded-measurable}, there is $t\in\mathcal B(X)$ with $t-m^2\kappa t=y$, and that $\|t\|\le Q\|t-m^2\kappa t\|$ for all $t\in\mathcal B(X)$, where $Q\in\mathbb R$. There is a bounded linear operator $T$ on $\mathcal B(X)$ with $\|Tw\|\le Q\Phi^2\|w\|$ such that $t=Tw$ solves $t-m^2\kappa t=m^2w$ for all $w$. -/)
  (proof := /-- Apply \cref{lem:bounded-operator-of-graph} to the space of all $(w,t)$ with $t-m^2\kappa t=m^2w$. -/)
  (latexEnv := "lemma")]
theorem exists_dual_operator (hS : IsProfile π S M) {m : X → ℂ} (hm : Measurable m) {Φ Q : ℝ}
    (hΦ : ∀ x, ‖m x‖ ≤ Φ)
    (h₁ : ∀ y : BoundedMeasurable X, ∃ t : BoundedMeasurable X,
      ∀ x, t x - m x ^ 2 * ∫ y, t y ∂profileKernel π S x = y x)
    (h₂ : ∀ (t : BoundedMeasurable X) (W : ℝ), 0 ≤ W →
      (∀ x, ‖t x - m x ^ 2 * ∫ y, t y ∂profileKernel π S x‖ ≤ W) → ‖t‖ ≤ Q * W) :
    ∃ T : BoundedMeasurable X →L[ℂ] BoundedMeasurable X, (∀ w, ‖T w‖ ≤ Q * Φ ^ 2 * ‖w‖) ∧
      ∀ w x, T w x - m x ^ 2 * ∫ y, T w y ∂profileKernel π S x = m x ^ 2 * w x := by
  obtain ⟨P, hP, -⟩ := hS.exists_continuousLinearMap_integral
  have hmb := (toBounded_apply hm hΦ).1
  let square := LinearMap.mulLeft ℂ (toBounded m ^ 2)
  let N : BoundedMeasurable X × BoundedMeasurable X →ₗ[ℂ] BoundedMeasurable X :=
    LinearMap.snd ℂ _ _ - square.comp (P.toLinearMap.comp (.snd ℂ _ _)) -
      square.comp (.fst ℂ _ _)
  have hN (w t : BoundedMeasurable X) (x : X) : N (w, t) x =
      t x - m x ^ 2 * ∫ y, t y ∂profileKernel π S x - m x ^ 2 * w x := by
    change (t - toBounded m ^ 2 * P t - toBounded m ^ 2 * w) x = _
    simp [hmb, hP]
  have hker (w t : BoundedMeasurable X) : (w, t) ∈ LinearMap.ker N ↔
      ∀ x, t x - m x ^ 2 * ∫ y, t y ∂profileKernel π S x = m x ^ 2 * w x := by
    rw [LinearMap.mem_ker]
    refine ⟨fun h x ↦ ?_, fun h ↦ BoundedMeasurable.ext fun x ↦ ?_⟩
    · rw [← sub_eq_zero, ← hN, h]; rfl
    · rw [hN, h x, sub_self]; rfl
  have ex (w : BoundedMeasurable X) : ∃ t, (w, t) ∈ LinearMap.ker N := by
    obtain ⟨t, ht⟩ := h₁ (toBounded m ^ 2 * w)
    refine ⟨t, (hker _ _).2 fun x ↦ ?_⟩
    rw [ht x, BoundedMeasurable.mul_apply, BoundedMeasurable.pow_apply, hmb]
  have bd : ∀ p ∈ LinearMap.ker N, ‖p.2‖ ≤ Q * Φ ^ 2 * ‖p.1‖ := fun ⟨w, t⟩ hp ↦ by
    rw [mul_assoc]
    refine h₂ t _ (by positivity) fun x ↦ ?_
    rw [(hker _ _).1 hp x, norm_mul, norm_pow]
    gcongr
    exacts [hΦ x, w.norm_apply_le x]
  obtain ⟨T, hT, hT'⟩ := exists_continuousLinearMap_of_graph (LinearMap.ker N) ex bd
  exact ⟨T, hT, fun w ↦ (hker _ _).1 (hT' w)⟩

/-- The inverse of the linearised equation is bounded by `2`, if `m` is small. -/
@[blueprint "lem:qve-linearised-small"
  (title := /-- The linearised equation at a small function -/)
  (statement := /-- Let $S$ be a profile with bound $M$ and kernel $\kappa$, \cref{def:qve-profile}, and $m\colon X\to\mathbb C$ with $|m|\le\Psi$ and $\Psi^2M\le\frac12$. If $t\in\mathcal B(X)$, \cref{def:bounded-measurable}, and $|t-m^2\kappa t|\le W$, then $\|t\|\le2W$. -/)
  (proof := /-- By \cref{lem:profile-kernel-bounded}, $|m^2\kappa t|\le\frac12\|t\|$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = small solutions
theorem norm_le_two_mul_of_small (hS : IsProfile π S M) {m : X → ℂ} {Ψ : ℝ} (hm : ∀ x, ‖m x‖ ≤ Ψ)
    (hΨ : Ψ ^ 2 * M ≤ 1 / 2) {t : BoundedMeasurable X} {W : ℝ} (hW : 0 ≤ W)
    (ht : ∀ x, ‖t x - m x ^ 2 * ∫ y, t y ∂profileKernel π S x‖ ≤ W) : ‖t‖ ≤ 2 * W := by
  have : ‖t‖ ≤ W + 1 / 2 * ‖t‖ := by
    refine BoundedMeasurable.norm_le_of_forall_le (by positivity) fun x ↦ ?_
    rw [← sub_add_cancel (t x) (m x ^ 2 * ∫ y, t y ∂profileKernel π S x)]
    refine norm_add_le_of_le (ht x) ?_
    calc _ ≤ Ψ ^ 2 * (‖t‖ * M) := norm_mul_le_of_le (by rw [norm_pow]; gcongr; exact hm x)
          (hS.norm_integral_profileKernel_le t.norm_apply_le x)
      _ = Ψ ^ 2 * M * ‖t‖ := by ring
      _ ≤ _ := by gcongr
  linarith

/-- **The dual operator where the average of `Im m` is positive.** The norm of the operator is at most of order
`s⁻²`, where `s` is a lower bound for the average. Only a bound of `m` at the point `z` is needed. -/
@[blueprint "thm:qve-dual-operator-average"
  (title := /-- The dual operator where the average is positive -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$ and kernel $\kappa$, \cref{def:qve-profile}, uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, $|a|\le A$, and $m$ a bounded solution at $z$ with bound $\Phi$, \cref{def:qve-bounded-solution}. If $\int\operatorname{Im}m\,d\pi\ge s>0$, then there is a bounded linear operator $T$ on $\mathcal B(X)$, \cref{def:bounded-measurable}, with $\|Tw\|\le Cs^{-2}\|w\|$ such that $t=Tw$ solves $t-m^2\kappa t=m^2w$ for all $w$. -/)
  (proof := /-- Combine \cref{lem:qve-dual-operator,thm:qve-linearised-sup}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_dual_operator_of_average_pos (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ} {s : ℝ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → (∀ x, |a x| ≤ A) →
      IsBoundedSolution (profileKernel π S) a Φ z m → 0 < s → s ≤ ∫ x, (m x).im ∂π →
      ∃ T : BoundedMeasurable X →L[ℂ] BoundedMeasurable X, (∀ w, ‖T w‖ ≤ C / s ^ 2 * ‖w‖) ∧
        ∀ w x, T w x - m x ^ 2 * ∫ y, T w y ∂profileKernel π S x = m x ^ 2 * w x := by
  obtain ⟨C, hC, h⟩ := exists_forall_existsUnique_sub_sq_mul_eq.{u} M A Φ ρ L
  refine ⟨1 + C * Φ ^ 2, by linarith [show 0 ≤ C * Φ ^ 2 by positivity],
    fun {X _ π _ S a z m s} hS hp ha hm hs hv ↦ ?_⟩
  obtain ⟨hex, hle⟩ := h hS hp ha hm (hs.trans_le hv)
  obtain ⟨T, hT, hTe⟩ := exists_dual_operator hS hm.measurable hm.norm_le (Q := C / s ^ 2)
    (fun y ↦ by
      obtain ⟨t, ⟨⟨htm, htb⟩, ht⟩, -⟩ := hex y y.measurable ⟨_, y.norm_apply_le⟩
      exact ⟨.ofFunction t htm htb, ht⟩)
    fun t W hW ht ↦ BoundedMeasurable.norm_le_of_forall_le (by positivity) fun x ↦
      (hle t W t.measurable ⟨_, t.norm_apply_le⟩ ht x).trans (by gcongr)
  refine ⟨T, fun w ↦ (hT w).trans ?_, hTe⟩
  rw [div_mul_eq_mul_div]
  gcongr
  linarith

/-- The dual operator in the algebraic setting of the reduction to the bad direction. -/
@[blueprint "lem:cubic-dual-operator"
  (title := /-- The dual operator for cubic data -/)
  (statement := /-- For cubic data with constant $K$ on $A$, \cref{def:cubic-data}, with $16K^6\alpha\le1$, there is a bounded linear operator $T$ on $A$ with $\|Tw\|\le2K^3\|w\|$ with the following property. For every $w$ there are $t\in A$ and $a\in\mathbb C$ with $Tw=rt$, $|a|\le3K^3\|w\|$ and $(c-is)^2t-Ft=rw-af$. -/)
  (proof := /-- Apply \cref{lem:bounded-operator-of-graph} to the space of all $(w,rt)$ for which $\varphi(ft)=0$ and $(c-is)^2t-Ft=rw-af$ for some $a$. Existence is \cref{lem:cubic-inverse-exists}, and the bound is \cref{lem:cubic-inverse}. Multiply the equation by $f$ and apply $\varphi$ to bound $a$. -/)
  (latexEnv := "lemma")]
private theorem CubicData.exists_dual_operator {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    {φ : A →ₗ[ℂ] ℂ} {F : A →ₗ[ℂ] A} {f r c s k : A} {lam α η σ ψ K : ℝ}
    (h : CubicData φ F f r c s k lam α η σ ψ K) (hα : 16 * K ^ 6 * α ≤ 1) :
    ∃ T : A →L[ℂ] A, (∀ w, ‖T w‖ ≤ 2 * K ^ 3 * ‖w‖) ∧ ∀ w, ∃ (t : A) (a : ℂ), T w = r * t ∧
      ‖a‖ ≤ 3 * K ^ 3 * ‖w‖ ∧ (c - Complex.I • s) ^ 2 * t - F t = r * w - a • f := by
  have hK := h.one_le
  have hK0 : 0 ≤ K := by linarith
  let G : Submodule ℂ (A × A) :=
    { carrier := {p | ∃ (t : A) (a : ℂ), p.2 = r * t ∧ φ (f * t) = 0 ∧
        (c - Complex.I • s) ^ 2 * t - F t = r * p.1 - a • f}
      add_mem' := by
        rintro ⟨w, u⟩ ⟨w', u'⟩ ⟨t, a, h₁, h₂, h₃⟩ ⟨t', a', h₁', h₂', h₃'⟩
        refine ⟨t + t', a + a', ?_, ?_, ?_⟩
        · change u + u' = _
          rw [mul_add]; exact congrArg₂ _ h₁ h₁'
        · rw [mul_add, map_add, h₂, h₂', add_zero]
        · change _ = r * (w + w') - _
          rw [map_add, add_smul]
          linear_combination h₃ + h₃'
      zero_mem' := ⟨0, 0, by simp, by simp, by simp⟩
      smul_mem' := by
        rintro e ⟨w, u⟩ ⟨t, a, h₁, h₂, h₃⟩
        refine ⟨e • t, e * a, ?_, ?_, ?_⟩
        · change e • u = _
          rw [mul_smul_comm]; exact congrArg _ h₁
        · rw [mul_smul_comm, map_smul, h₂, smul_zero]
        · change _ = r * (e • w) - _
          rw [map_smul, mul_smul_comm, mul_smul_comm, ← smul_sub, h₃, smul_sub, smul_smul] }
  have bound {w t : A} {a : ℂ} (h₂ : φ (f * t) = 0)
      (h₃ : (c - Complex.I • s) ^ 2 * t - F t = r * w - a • f) : ‖t‖ ≤ 2 * K * (K * ‖w‖) :=
    (h.norm_le_of_eq hα h₂ h₃).trans (by gcongr; exact norm_mul_le_of_le h.norm_r_le le_rfl)
  have ex (w : A) : ∃ t, (w, t) ∈ G := by
    obtain ⟨t, a, h₂, h₃⟩ := h.exists_inverse hα (r * w)
    exact ⟨r * t, t, a, rfl, h₂, h₃⟩
  have bd : ∀ p ∈ G, ‖p.2‖ ≤ 2 * K ^ 3 * ‖p.1‖ := by
    rintro ⟨w, u⟩ ⟨t, a, h₁, h₂, h₃⟩
    change ‖u‖ ≤ 2 * K ^ 3 * ‖w‖
    change u = _ at h₁
    rw [h₁]
    exact (norm_mul_le_of_le h.norm_r_le (bound h₂ h₃)).trans_eq (by ring)
  obtain ⟨T, hT, hTG⟩ := exists_continuousLinearMap_of_graph G ex bd
  refine ⟨T, hT, fun w ↦ ?_⟩
  obtain ⟨t, a, h₁, h₂, h₃⟩ := hTG w
  refine ⟨t, a, h₁, ?_, h₃⟩
  have e₁ : a = φ (f * (r * w)) - φ (f * ((c - Complex.I • s) ^ 2 * t)) := by
    have e₂ : a • f ^ 2 = f * (r * w) - f * ((c - Complex.I • s) ^ 2 * t) + f * F t := by
      have : a • f ^ 2 = f * (a • f) := by rw [mul_smul_comm, sq]
      rw [this]; linear_combination f * h₃
    have e₃ : φ (f * F t) = 0 := by
      rw [h.symm, h.eigen, smul_mul_assoc, map_smul, h₂, smul_zero]
    have e₄ := congrArg φ e₂
    rwa [map_smul, h.map_sq, smul_eq_mul, mul_one, map_add, map_sub, e₃, add_zero] at e₄
  have e₅ : ‖(c - Complex.I • s) ^ 2‖ ≤ 1 :=
    (norm_pow_le' _ two_pos).trans (pow_le_one₀ (norm_nonneg _) h.norm_phase_le)
  rw [e₁]
  calc _ ≤ K * (K * ‖w‖) + K * (1 * (2 * K * (K * ‖w‖))) :=
        norm_sub_le_of_le ((h.norm_le _).trans (norm_mul_le_of_le h.norm_f_le
          (norm_mul_le_of_le h.norm_r_le le_rfl))) ((h.norm_le _).trans
            (norm_mul_le_of_le h.norm_f_le (norm_mul_le_of_le e₅ (bound h₂ h₃))))
    _ = (K ^ 2 + 2 * K ^ 3) * ‖w‖ := by ring
    _ ≤ (K ^ 3 + 2 * K ^ 3) * ‖w‖ := by gcongr; norm_num
    _ = _ := by ring

/-- **The dual operator where the density is small.** The operator `T` solves the dual equation up to a multiple
of `f / ‖m‖`, where `f` is the Perron function of the saturated operator. All constants are uniform, also at
points where the average of `Im m` vanishes. -/
@[blueprint "thm:qve-dual-operator-small"
  (title := /-- The dual operator where the density is small -/)
  (statement := /-- For all $M,\Phi,C$ and $c_0>0$ there are $\varepsilon>0$ and $K\ge1$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$ and kernel $\kappa$, \cref{def:qve-profile}, $m$ a bounded solution at $z$ with bound $\Phi$, \cref{def:qve-bounded-solution}, $|m|\ge c_0$, and $f$ a Perron function with constant $C$ of the scaled kernel $S^{(|m|)}$, \cref{def:perron-function,def:scaled-kernel}, whose operator has norm at most $1$. If $\alpha\le\varepsilon$, \cref{def:qve-cubic-alpha}, there is a bounded linear operator $T$ on $\mathcal B(X)$, \cref{def:bounded-measurable}, with $\|Tw\|\le K\|w\|$, such that for every $w$ there is $c\in\mathbb C$ with $|c|\le K\|w\|$ for which $t=Tw$ solves $t-m^2\kappa t=m^2\big(w-c\frac f{|m|}\big)$. -/)
  (proof := /-- Apply \cref{lem:cubic-dual-operator} to the cubic data of \cref{thm:cubic-data-exists}. Here $c-is=\bar m/|m|$ and $r=|m|$, so the equation for $t$ becomes the equation for $rt$ after multiplication by $m^2/|m|$, \cref{lem:scaled-kernel-transform}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_dual_operator_of_alpha_le (M : ℝ≥0) (Φ C : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ ε K : ℝ, 0 < ε ∧ 1 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ} {f : X → ℝ},
      IsProfile π S M → IsBoundedSolution (profileKernel π S) a Φ z m → (∀ x, c₀ ≤ ‖m x‖) →
      IsPerronFunction π (scaledKernel S fun x ↦ ‖m x‖) f C →
      ‖integralOperator ℝ π (scaledKernel S fun x ↦ ‖m x‖)‖ ≤ 1 →
      cubicAlpha π m f ≤ ε →
      ∃ T : BoundedMeasurable X →L[ℂ] BoundedMeasurable X, (∀ w, ‖T w‖ ≤ K * ‖w‖) ∧
        ∀ w, ∃ c : ℂ, ‖c‖ ≤ K * ‖w‖ ∧ ∀ x,
          T w x - m x ^ 2 * ∫ y, T w y ∂profileKernel π S x =
            m x ^ 2 * (w x - c * ((f x / ‖m x‖ : ℝ) : ℂ)) := by
  obtain ⟨K, hK, hdata⟩ := exists_forall_cubicData.{u} M Φ C hc₀
  have hK3 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  refine ⟨(16 * K ^ 6)⁻¹, 3 * K ^ 3, by positivity, by linarith, ?_⟩
  intro X _ π _ S a z m f hS hm hmc hf hle hε
  have hF : HasL2Rows π (scaledKernel S fun x ↦ ‖m x‖) (Φ.toNNReal ^ 2 * M) :=
    (hS.scaledKernel hm.measurable.norm (fun x ↦ norm_nonneg _) fun x ↦
      (hm.norm_le x).trans (Real.le_coe_toNNReal Φ)).toHasL2Rows
  obtain ⟨-, -, -, k, hcd⟩ := hdata hS hm hmc hf hle hF
  rw [← (im_badComponent_self hS hm hf hc₀ hmc).1] at hcd
  have hα : 16 * K ^ 6 * cubicAlpha π m f ≤ 1 := by
    rwa [← le_inv_mul_iff₀ (by positivity), mul_one]
  obtain ⟨T, hT, hT'⟩ := hcd.exists_dual_operator hα
  obtain ⟨vf, vr, vc, vs⟩ := toBounded_values hm hf
  refine ⟨T, fun w ↦ (hT w).trans (by gcongr; norm_num), fun w ↦ ?_⟩
  obtain ⟨t, c, h₁, h₂, h₃⟩ := hT' w
  refine ⟨c, h₂, fun x ↦ ?_⟩
  have hTx (x : X) : T w x = ‖m x‖ * t x := by
    rw [h₁]; simp [vr]
  have e₁ := congrArg (fun u : BoundedMeasurable X ↦ u x) h₃
  simp only [sq, BoundedMeasurable.mul_apply, BoundedMeasurable.sub_apply,
    BoundedMeasurable.smul_apply, integralTransformLinearMap_apply, vf, vr, vc, vs] at e₁
  have e₂ : integralTransform π (scaledKernel S fun x ↦ ‖m x‖) t x =
      ‖m x‖ * ∫ y, T w y ∂profileKernel π S x := by
    refine (integralTransform_scaledKernel (t : X → ℂ) x).trans ?_
    rw [Complex.real_smul]
    refine congrArg _ ((hS.integral_profileKernel x _).trans ?_).symm
    exact congrArg (integralTransform π S · x) (funext fun y ↦ (hTx y).trans
      Complex.real_smul.symm)
  rw [e₂] at e₁
  have n₁ : (‖m x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hm.ne_zero x)
  have e₃ : ((((m x).re / ‖m x‖ : ℝ) : ℂ) - Complex.I * (((m x).im / ‖m x‖ : ℝ) : ℂ)) * m x =
      ‖m x‖ := by
    have hc : ((m x).re : ℂ) - (m x).im * Complex.I = starRingEnd ℂ (m x) :=
      (RCLike.conj_eq_re_sub_im (m x)).symm
    rw [Complex.ofReal_div, Complex.ofReal_div, ← mul_div_assoc, ← sub_div, mul_comm Complex.I,
      hc, div_mul_eq_mul_div, Complex.conj_mul']
    field_simp
  have e₅ : (‖m x‖ : ℂ) * ((f x / ‖m x‖ : ℝ) : ℂ) = f x := by
    rw [Complex.ofReal_div, mul_div_cancel₀ _ n₁]
  refine mul_left_cancel₀ n₁ ?_
  rw [hTx x]
  set p : ℂ := (((m x).re / ‖m x‖ : ℝ) : ℂ) - Complex.I * (((m x).im / ‖m x‖ : ℝ) : ℂ)
  linear_combination m x ^ 2 * e₁ - t x * (p * m x + ‖m x‖) * e₃ + m x ^ 2 * c * e₅

end QVE

end

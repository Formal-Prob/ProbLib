/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Diffusion.OneStep
public import ProbLib.RandomMatrix.DysonBrownian.Path

import Architect
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regularised Coulomb repulsion

The drift of Dyson Brownian motion is singular at collisions. For `ε > 0` we replace `u⁻¹` by
`regularizedInv ε u = (κ u)⁻¹`, where `κ` is a convex function of class `C¹` that is equal to `u` for
`u ≥ ε` and equal to `ε / 2` for `u ≤ 0`. The regularised drift is bounded and globally Lipschitz, and
it agrees with the drift of Dyson Brownian motion as long as all gaps are at least `ε`.

The point of this choice is that `κ` is subadditive. As a consequence the logarithmic energy of the
regularised system has a generator that is bounded from above on the whole space, uniformly in `ε`,
if `β ≥ 1`. No stopping times are needed.

## Main definitions

* `RandomMatrix.regularizedInv`: the regularised reciprocal.
* `RandomMatrix.regularizedDrift`: the regularised drift.

## Main statements

* `RandomMatrix.exists_lipschitzWith_regularizedDrift`, `RandomMatrix.norm_regularizedDrift_le`.
* `RandomMatrix.regularizedDrift_eq_dysonDrift`: agreement with the singular drift.
* `RandomMatrix.sum_sq_le_sum_sq_sum`: the inequality for triples of particles.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Section 4.3.

## Tags

Dyson Brownian motion, Coulomb repulsion, Lyapunov function
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped NNReal

namespace RandomMatrix

/-! ### The regularised reciprocal -/

/-- The convex function `κ` of class `C¹` that is equal to `ε / 2` for `u ≤ 0`, to
`ε / 2 + u² / (2 ε)` for `0 ≤ u ≤ ε` and to `u` for `u ≥ ε`. -/
@[blueprint "def:regularized-gap"
  (title := /-- The regularised gap -/)
  (statement := /-- For $\varepsilon>0$ let $\kappa_\varepsilon(u)=\frac\varepsilon2+\frac{(u^+)^2-((u-\varepsilon)^+)^2}{2\varepsilon}$. Thus $\kappa_\varepsilon(u)=\varepsilon/2$ for $u\le0$ and $\kappa_\varepsilon(u)=u$ for $u\ge\varepsilon$. -/)]
noncomputable def regularizedGap (ε u : ℝ) : ℝ :=
  ε / 2 + (max (u - 0) 0 ^ 2 - max (u - ε) 0 ^ 2) / (2 * ε)

/-- **The regularised reciprocal** `κ(u)⁻¹`. It is equal to `u⁻¹` for `u ≥ ε`, and at most `2 / ε`. -/
@[blueprint "def:regularized-inverse"
  (title := /-- The regularised reciprocal -/)
  (statement := /-- $K_\varepsilon(u)=1/\kappa_\varepsilon(u)$ with $\kappa_\varepsilon$ from \cref{def:regularized-gap}. -/)]
noncomputable def regularizedInv (ε u : ℝ) : ℝ := (regularizedGap ε u)⁻¹

section Reciprocal

variable {ε : ℝ}

/-- The derivative of `κ`. -/
@[blueprint "lem:regularized-gap-derivative"
  (title := /-- Slope of the regularised gap -/)
  (statement := /-- The function of \cref{def:regularized-gap} has the derivative $\kappa_\varepsilon'(u)=(u^+-(u-\varepsilon)^+)/\varepsilon$, which lies in $[0,1]$ and is $\varepsilon^{-1}$-Lipschitz. -/)
  (proof := /-- \cref{lem:positive-part-square}. The derivative is $u/\varepsilon$, truncated to $[0,1]$. -/)
  (latexEnv := "lemma")]
private theorem hasDerivAt_regularizedGap (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (regularizedGap ε) ((max u 0 - max (u - ε) 0) / ε) u ∧
      0 ≤ (max u 0 - max (u - ε) 0) / ε ∧ (max u 0 - max (u - ε) 0) / ε ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (((hasDerivAt_max_sub_zero_sq 0 u).sub (hasDerivAt_max_sub_zero_sq ε u)).div_const
      (2 * ε)).const_add (ε / 2)
    refine h.congr_deriv ?_
    rw [sub_zero]
    field_simp
  · refine div_nonneg (sub_nonneg.2 (max_le_max (by linarith) le_rfl)) hε.le
  · rw [div_le_one hε]
    rcases le_total u 0 with h | h
    · rw [max_eq_right h]; linarith [le_max_right (u - ε) 0]
    · rw [max_eq_left h]; linarith [le_max_left (u - ε) 0]

/-- Elementary properties of `κ`. -/
@[blueprint "lem:regularized-gap-properties"
  (title := /-- Properties of the regularised gap -/)
  (statement := /-- For $\varepsilon>0$ the function of \cref{def:regularized-gap} satisfies: $\kappa_\varepsilon(u)=u$ for $u\ge\varepsilon$; it is non-decreasing; $\kappa_\varepsilon(v)-\kappa_\varepsilon(u)\le v-u$ for $u\le v$; $\kappa_\varepsilon\ge\varepsilon/2$; $\kappa_\varepsilon(u)\ge u$; and $\kappa_\varepsilon(u+v)\le\kappa_\varepsilon(u)+\kappa_\varepsilon(v)$. -/)
  (proof := /-- The first claim is a computation, and the next two follow from \cref{lem:regularized-gap-derivative}. For $u\le0$ the value is $\varepsilon/2$, and $u-\kappa_\varepsilon(u)$ is non-decreasing and zero for $u\ge\varepsilon$. For the last claim, $\kappa_\varepsilon(u+v)\le\kappa_\varepsilon(u)+v^+$ and $v^+\le\kappa_\varepsilon(v)$. -/)
  (latexEnv := "lemma")]
private theorem regularizedGap_properties (hε : 0 < ε) :
    (∀ u, ε ≤ u → regularizedGap ε u = u) ∧ Monotone (regularizedGap ε) ∧
      (∀ u v, u ≤ v → regularizedGap ε v - regularizedGap ε u ≤ v - u) ∧
      (∀ u, ε / 2 ≤ regularizedGap ε u) ∧ (∀ u, u ≤ regularizedGap ε u) ∧
      ∀ u v, regularizedGap ε (u + v) ≤ regularizedGap ε u + regularizedGap ε v := by
  have hd := hasDerivAt_regularizedGap hε
  have h₁ (u : ℝ) (hu : ε ≤ u) : regularizedGap ε u = u := by
    rw [regularizedGap, sub_zero, max_eq_left (hε.le.trans hu), max_eq_left (by linarith)]
    field_simp
    ring
  have h₂ : Monotone (regularizedGap ε) :=
    monotone_of_deriv_nonneg (fun u ↦ (hd u).1.differentiableAt) fun u ↦ by
      rw [(hd u).1.deriv]; exact (hd u).2.1
  have h₃ : Monotone fun u ↦ u - regularizedGap ε u :=
    monotone_of_deriv_nonneg (fun u ↦ (differentiableAt_id.sub (hd u).1.differentiableAt))
      fun u ↦ by
        rw [((hasDerivAt_id' u).fun_sub (hd u).1).deriv]
        linarith [(hd u).2.2]
  have h₄ (u : ℝ) : ε / 2 ≤ regularizedGap ε u := by
    have h0 : regularizedGap ε (min u 0) = ε / 2 := by
      rw [regularizedGap, sub_zero, max_eq_right (min_le_right _ _),
        max_eq_right (by linarith [min_le_right u 0])]
      simp
    exact h0.symm.trans_le (h₂ (min_le_left _ _))
  have h₅ (u : ℝ) : u ≤ regularizedGap ε u := by
    have := h₃ (le_max_left u ε)
    simp only [h₁ _ (le_max_right u ε), sub_self] at this
    linarith
  refine ⟨h₁, h₂, fun u v huv ↦ by linarith [h₃ huv], h₄, h₅, fun u v ↦ ?_⟩
  rcases le_total v 0 with hv | hv
  · linarith [h₂ (show u + v ≤ u by linarith), h₄ v]
  · have := h₃ (show u ≤ u + v by linarith)
    simp only at this
    linarith [h₅ v]

/-- Elementary properties of the regularised reciprocal. -/
@[blueprint "lem:regularized-inverse-properties"
  (title := /-- Properties of the regularised reciprocal -/)
  (statement := /-- For $\varepsilon>0$ the function $K=K_\varepsilon$ of \cref{def:regularized-inverse} satisfies: $K(u)=1/u$ for $u\ge\varepsilon$; it is non-increasing; $0<K\le2/\varepsilon$; $uK(u)\le1$; and $K(u)K(v)\le K(u+v)(K(u)+K(v))$. -/)
  (proof := /-- Take reciprocals in \cref{lem:regularized-gap-properties}. The last inequality is $\kappa_\varepsilon(u+v)\le\kappa_\varepsilon(u)+\kappa_\varepsilon(v)$. -/)
  (latexEnv := "lemma")]
theorem regularizedInv_properties (hε : 0 < ε) :
    (∀ u, ε ≤ u → regularizedInv ε u = u⁻¹) ∧ Antitone (regularizedInv ε) ∧
      (∀ u, 0 < regularizedInv ε u) ∧ (∀ u, regularizedInv ε u ≤ 2 / ε) ∧
      (∀ u, u * regularizedInv ε u ≤ 1) ∧ ∀ u v, regularizedInv ε u * regularizedInv ε v ≤
        regularizedInv ε (u + v) * (regularizedInv ε u + regularizedInv ε v) := by
  obtain ⟨h₁, h₂, -, h₄, h₅, h₆⟩ := regularizedGap_properties hε
  have hp (u : ℝ) : 0 < regularizedGap ε u := (half_pos hε).trans_le (h₄ u)
  refine ⟨fun u hu ↦ by rw [regularizedInv, h₁ u hu], fun u v huv ↦ inv_anti₀ (hp u) (h₂ huv),
    fun u ↦ inv_pos.2 (hp u), fun u ↦ ?_, fun u ↦ ?_, fun u v ↦ ?_⟩
  · rw [regularizedInv, ← inv_div]
    exact inv_anti₀ (half_pos hε) (h₄ u)
  · rw [regularizedInv, mul_inv_le_iff₀ (hp u), one_mul]
    exact h₅ u
  · have e : (regularizedGap ε (u + v))⁻¹ * ((regularizedGap ε u)⁻¹ + (regularizedGap ε v)⁻¹) =
        (regularizedGap ε u + regularizedGap ε v) / regularizedGap ε (u + v) *
          ((regularizedGap ε u)⁻¹ * (regularizedGap ε v)⁻¹) := by
      have := (hp u).ne'
      have := (hp v).ne'
      have := (hp (u + v)).ne'
      field_simp
      ring
    simp only [regularizedInv]
    rw [e]
    refine le_mul_of_one_le_left (by have := hp u; have := hp v; positivity) ?_
    rw [one_le_div (hp _)]
    exact h₆ u v

/-- The regularised reciprocal is of class `C¹` with a Lipschitz derivative. -/
@[blueprint "lem:regularized-inverse-derivative"
  (title := /-- Smoothness of the regularised reciprocal -/)
  (statement := /-- For $\varepsilon>0$ the function $K$ of \cref{def:regularized-inverse} is differentiable, and there is $C$ such that $-K^2\le K'\le0$, $|K'|\le C$, and $K$ and $K'$ are $C$-Lipschitz. -/)
  (proof := /-- $K'=-\kappa_\varepsilon'K^2$ with $0\le\kappa_\varepsilon'\le1$ by \cref{lem:regularized-gap-derivative}, and $0<K\le2/\varepsilon$ by \cref{lem:regularized-inverse-properties}. Products of bounded Lipschitz functions are Lipschitz. The bounds for the regularised gap are in \cref{lem:regularized-gap-properties}. -/)
  (latexEnv := "lemma")]
theorem exists_hasDerivAt_regularizedInv (hε : 0 < ε) :
    ∃ (K' : ℝ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ u, HasDerivAt (regularizedInv ε) (K' u) u) ∧
      (∀ u, -K' u ≤ regularizedInv ε u ^ 2) ∧ (∀ u, |K' u| ≤ C) ∧
      (∀ u v, |regularizedInv ε u - regularizedInv ε v| ≤ C * |u - v|) ∧
      ∀ u v, |K' u - K' v| ≤ C * |u - v| := by
  obtain ⟨-, -, hpos, hle, -, -⟩ := regularizedInv_properties hε
  obtain ⟨-, -, -, h₄, -, -⟩ := regularizedGap_properties hε
  have hp (u : ℝ) : 0 < regularizedGap ε u := (half_pos hε).trans_le (h₄ u)
  set d : ℝ → ℝ := fun u ↦ (max u 0 - max (u - ε) 0) / ε
  have hd (u : ℝ) : HasDerivAt (regularizedGap ε) (d u) u ∧ 0 ≤ d u ∧ d u ≤ 1 :=
    hasDerivAt_regularizedGap hε u
  set K : ℝ → ℝ := regularizedInv ε
  set k := 2 / ε
  have hk : 0 < k := by positivity
  have hK (u : ℝ) : HasDerivAt K (-(d u * K u ^ 2)) u :=
    ((hd u).1.fun_inv (hp u).ne').congr_deriv (by
      simp only [K, regularizedInv, inv_pow]; field_simp)
  have hKb (u : ℝ) : |-(d u * K u ^ 2)| ≤ k ^ 2 := by
    rw [abs_neg, abs_of_nonneg (mul_nonneg (hd u).2.1 (sq_nonneg _))]
    calc d u * K u ^ 2 ≤ 1 * k ^ 2 := by
          gcongr
          exacts [(hd u).2.2, (hpos u).le, hle u]
      _ = k ^ 2 := one_mul _
  have hKL (u v : ℝ) : |K u - K v| ≤ k ^ 2 * |u - v| :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := K)
      (f' := fun u ↦ -(d u * K u ^ 2))
      (fun x _ ↦ (hK x).hasDerivWithinAt) (fun x _ ↦ hKb x) (mem_univ v) (mem_univ u)
  have hdL (u v : ℝ) : |d u - d v| ≤ k * |u - v| := by
    have e : d u - d v = ((max u 0 - max v 0) - (max (u - ε) 0 - max (v - ε) 0)) / ε := by
      simp only [d]; ring
    rw [e, abs_div, abs_of_pos hε, div_le_iff₀ hε]
    have h₁ := abs_max_sub_max_le_abs u v 0
    have h₂ := abs_max_sub_max_le_abs (u - ε) (v - ε) 0
    rw [sub_sub_sub_cancel_right] at h₂
    calc _ ≤ |u - v| + |u - v| := (abs_sub _ _).trans (add_le_add h₁ h₂)
      _ = k * |u - v| * ε := by simp only [k]; field_simp; ring
  refine ⟨fun u ↦ -(d u * K u ^ 2), k ^ 2 + 3 * k ^ 3, by positivity, hK, fun u ↦ ?_,
    fun u ↦ (hKb u).trans (by linarith [pow_pos hk 3]),
    fun u v ↦ (hKL u v).trans (by gcongr; linarith [pow_pos hk 3]), fun u v ↦ ?_⟩
  · rw [neg_neg]
    exact mul_le_of_le_one_left (sq_nonneg _) (hd u).2.2
  · have e : -(d u * K u ^ 2) - -(d v * K v ^ 2) =
        -((d u - d v) * K u ^ 2 + d v * ((K u - K v) * (K u + K v))) := by ring
    rw [e, abs_neg]
    have a₁ : |(d u - d v) * K u ^ 2| ≤ k * |u - v| * k ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (K u))]
      gcongr
      exacts [hdL u v, (hpos u).le, hle u]
    have a₂ : |d v * ((K u - K v) * (K u + K v))| ≤ 1 * (k ^ 2 * |u - v| * (k + k)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hd v).2.1,
        abs_of_pos (add_pos (hpos u) (hpos v))]
      have := (hpos u).le
      have := (hpos v).le
      gcongr
      exacts [(hd v).2.2, hKL u v, hle u, hle v]
    calc _ ≤ k * |u - v| * k ^ 2 + 1 * (k ^ 2 * |u - v| * (k + k)) :=
          (abs_add_le _ _).trans (add_le_add a₁ a₂)
      _ = 3 * k ^ 3 * |u - v| := by ring
      _ ≤ _ := by gcongr; linarith [pow_pos hk 2]

end Reciprocal

/-! ### The regularised drift -/

variable {ι : Type*} [LinearOrder ι]

/-- The regularised interaction of the particles `i` and `j`. The order of the indices decides which
of the two is pushed up, whatever the order of their positions. -/
@[blueprint "def:regularized-interaction"
  (title := /-- The regularised interaction -/)
  (statement := /-- For $x\in\mathbb R^N$ let $k_{ij}(x)=K_\varepsilon(x_i-x_j)$ for $i<j$, $k_{ij}(x)=-K_\varepsilon(x_j-x_i)$ for $i>j$, and $k_{ii}=0$, with $K_\varepsilon$ from \cref{def:regularized-inverse}. -/)]
noncomputable def regularizedInteraction (ε : ℝ) (x : ι → ℝ) (i j : ι) : ℝ :=
  if i < j then regularizedInv ε (x i - x j)
  else if j < i then -regularizedInv ε (x j - x i) else 0

/-- **The regularised drift** of Dyson Brownian motion. -/
@[blueprint "def:regularized-drift"
  (title := /-- The regularised drift -/)
  (statement := /-- $b^\varepsilon_i(x)=\frac1N\sum_jk_{ij}(x)$ with the interaction of \cref{def:regularized-interaction}. -/)]
noncomputable def regularizedDrift [Fintype ι] (ε : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ j, regularizedInteraction ε x i j

/-- The interaction is antisymmetric. -/
@[blueprint "lem:regularized-interaction-antisymmetric"
  (title := /-- Antisymmetry of the interaction -/)
  (statement := /-- The interaction of \cref{def:regularized-interaction} satisfies $k_{ij}=-k_{ji}$. -/)
  (proof := /-- Clear from the definition. -/)
  (latexEnv := "lemma")]
theorem regularizedInteraction_antisymm (ε : ℝ) (x : ι → ℝ) (i j : ι) :
    regularizedInteraction ε x i j = -regularizedInteraction ε x j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [regularizedInteraction, h, h.not_gt]
  · simp [regularizedInteraction]
  · simp [regularizedInteraction, h, h.not_gt]

/-- **The inequality for triples.** The sum of the squares of the total interactions is at least the
sum of the squares of the individual interactions. For the interaction `1 / (x i - x j)` there is
equality. -/
@[blueprint "lem:interaction-triples"
  (title := /-- The inequality for triples -/)
  (statement := /-- The interaction of \cref{def:regularized-interaction} satisfies $\sum_{i,j}k_{ij}^2\le\sum_i\big(\sum_jk_{ij}\big)^2$. -/)
  (proof := /-- Put $t_{ijl}=k_{ij}k_{il}+k_{jl}k_{ji}+k_{li}k_{lj}$. This is symmetric in its indices. For $i<j<l$, with $u=x_i-x_j$ and $v=x_j-x_l$, it equals $K(u+v)(K(u)+K(v))-K(u)K(v)$, which is not negative by \cref{lem:regularized-inverse-properties}. If two of the three indices coincide, $t_{ijl}$ is the square of the interaction of the two different ones. Sum over all triples, and divide by three. The interaction is antisymmetric, \cref{lem:regularized-interaction-antisymmetric}. -/)
  (latexEnv := "lemma")]
theorem sum_sq_le_sum_sq_sum [Fintype ι] {ε : ℝ} (hε : 0 < ε) (x : ι → ℝ) :
    ∑ i, ∑ j, regularizedInteraction ε x i j ^ 2 ≤
      ∑ i, (∑ j, regularizedInteraction ε x i j) ^ 2 := by
  set k := regularizedInteraction ε x
  have ha (i j : ι) : k i j = -k j i := regularizedInteraction_antisymm ε x i j
  have h0 (i : ι) : k i i = 0 := by simp [k, regularizedInteraction]
  have hlt {i j : ι} (h : i < j) : k i j = regularizedInv ε (x i - x j) := by
    simp [k, regularizedInteraction, h]
  -- the ordered case
  have h₁ {i j l : ι} (hij : i < j) (hjl : j < l) : 0 ≤ k i j * k i l - k j l * k i j +
      k i l * k j l := by
    obtain ⟨-, -, -, -, -, hsum⟩ := regularizedInv_properties hε
    have h := hsum (x i - x j) (x j - x l)
    rw [sub_add_sub_cancel, ← hlt hij, ← hlt hjl, ← hlt (hij.trans hjl)] at h
    linarith
  have h₂ (i j l : ι) : (if j = l then k i j ^ 2 else 0) + (if l = i then k j l ^ 2 else 0) +
      (if i = j then k l i ^ 2 else 0) ≤ k i j * k i l + k j l * k j i + k l i * k l j := by
    by_cases hjl : j = l
    · subst hjl
      by_cases hij : j = i
      · subst hij; simp [h0]
      · simp [hij, Ne.symm hij, h0, sq]
    by_cases hli : l = i
    · subst hli; simp [hjl, Ne.symm hjl, h0, sq]
    by_cases hij : i = j
    · subst hij; simp [hjl, h0, sq, Ne.symm hjl]
    simp only [hjl, hli, hij, ite_false, add_zero]
    rcases lt_or_gt_of_ne hij with a | a <;> rcases lt_or_gt_of_ne hjl with c | c <;>
      rcases lt_or_gt_of_ne hli with d | d
    · exact absurd (a.trans c) d.not_gt
    · rw [ha j i, ha l i, ha l j]; linarith [h₁ a c]
    · rw [ha j i, ha l i, ha j l]; rw [ha i l]; linarith [h₁ d a, ha i l, ha j l]
    · rw [ha j i, ha l i, ha j l]; linarith [h₁ d c]
    · rw [ha i j, ha i l, ha l j]; linarith [h₁ c d]
    · rw [ha i j, ha l i, ha l j]; linarith [h₁ a d]
    · rw [ha i j, ha i l, ha j l]; linarith [h₁ c a]
    · exact absurd (d.trans c) a.not_gt
  have h₃ := sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦
    sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) ↦
      sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset ι)) ↦ h₂ i j l
  simp only [sum_add_distrib] at h₃
  have e₀ : ∑ i, (∑ j, k i j) ^ 2 = ∑ i, ∑ j, ∑ l, k i j * k i l :=
    sum_congr rfl fun i _ ↦ by rw [sq, sum_mul_sum]
  have e₁ : ∑ i, ∑ j, ∑ l, k j l * k j i = ∑ i, ∑ j, ∑ l, k i j * k i l := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_comm
  have e₂ : ∑ i, ∑ j, ∑ l, k l i * k l j = ∑ i, ∑ j, ∑ l, k i j * k i l := by
    calc _ = ∑ i, ∑ l, ∑ j, k l i * k l j := sum_congr rfl fun i _ ↦ sum_comm
      _ = _ := sum_comm
  have f₁ : ∑ i, ∑ j, ∑ l, (if j = l then k i j ^ 2 else 0) = ∑ i, ∑ j, k i j ^ 2 := by simp
  have f₂ : ∑ i, ∑ j, ∑ l, (if l = i then k j l ^ 2 else 0) = ∑ i, ∑ j, k i j ^ 2 := by
    simp only [sum_ite_eq', Finset.mem_univ, ite_true]
    exact sum_comm
  have f₃ : ∑ i, ∑ j, ∑ l, (if i = j then k l i ^ 2 else 0) = ∑ i, ∑ j, k i j ^ 2 := by
    calc _ = ∑ i, ∑ l, k l i ^ 2 := sum_congr rfl fun i _ ↦ by rw [sum_comm]; simp
      _ = _ := sum_comm
  rw [e₀]
  rw [e₁, e₂, f₁, f₂, f₃] at h₃
  linarith

section Drift

variable [Fintype ι]

/-- The regularised drift is bounded. -/
@[blueprint "lem:regularized-drift-bounded"
  (title := /-- The regularised drift is bounded -/)
  (statement := /-- For $\varepsilon>0$ the drift of \cref{def:regularized-drift} satisfies $\|b^\varepsilon(x)\|_\infty\le2/\varepsilon$. -/)
  (proof := /-- $|k_{ij}|\le2/\varepsilon$ by \cref{lem:regularized-inverse-properties}. -/)
  (latexEnv := "lemma")]
theorem norm_regularizedDrift_le {ε : ℝ} (hε : 0 < ε) (x : ι → ℝ) :
    ‖regularizedDrift ε x‖ ≤ 2 / ε := by
  obtain ⟨-, -, hpos, hle, -, -⟩ := regularizedInv_properties hε
  have h2 : 0 ≤ 2 / ε := by positivity
  refine (pi_norm_le_iff_of_nonneg h2).2 fun i ↦ ?_
  have hk (j : ι) : ‖regularizedInteraction ε x i j‖ ≤ 2 / ε := by
    rw [regularizedInteraction]
    split_ifs
    · rw [Real.norm_of_nonneg (hpos _).le]; exact hle _
    · rw [norm_neg, Real.norm_of_nonneg (hpos _).le]; exact hle _
    · rw [norm_zero]; exact h2
  have hN : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  rw [regularizedDrift, norm_mul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _j : ι, 2 / ε := by
        gcongr; exact norm_sum_le_of_le _ fun j _ ↦ hk j
    _ = 2 / ε := by
        rw [sum_const, nsmul_eq_mul, card_univ, inv_mul_cancel_left₀ hN.ne']

/-- The regularised drift is Lipschitz. -/
@[blueprint "lem:regularized-drift-lipschitz"
  (title := /-- The regularised drift is Lipschitz -/)
  (statement := /-- For $\varepsilon>0$ the drift of \cref{def:regularized-drift} is Lipschitz in the maximum norm, with a constant that does not depend on $N$. -/)
  (proof := /-- $K_\varepsilon$ is Lipschitz by \cref{lem:regularized-inverse-derivative}, and $|(x_i-x_j)-(y_i-y_j)|\le2\|x-y\|_\infty$. -/)
  (latexEnv := "lemma")]
theorem exists_lipschitzWith_regularizedDrift {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ≥0, ∀ {ι : Type*} [LinearOrder ι] [Fintype ι],
      LipschitzWith L (regularizedDrift (ι := ι) ε) := by
  obtain ⟨-, C, hC, -, -, -, hL, -⟩ := exists_hasDerivAt_regularizedInv hε
  refine ⟨⟨C * 2, by positivity⟩, ?_⟩
  intro ι _ _
  refine .of_dist_le_mul fun x y ↦ ?_
  have hd : 0 ≤ C * 2 * dist x y := by positivity
  refine (dist_pi_le_iff hd).2 fun i ↦ ?_
  have hg (u v : ι) : |(x u - x v) - (y u - y v)| ≤ 2 * dist x y := by
    have h₁ := dist_le_pi_dist x y u
    have h₂ := dist_le_pi_dist x y v
    rw [Real.dist_eq] at h₁ h₂
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (by linarith)
  have hk (j : ι) : |regularizedInteraction ε x i j - regularizedInteraction ε y i j| ≤
      C * 2 * dist x y := by
    have key (u v : ι) : |regularizedInv ε (x u - x v) - regularizedInv ε (y u - y v)| ≤
        C * 2 * dist x y := (hL _ _).trans (by rw [mul_assoc]; gcongr; exact hg u v)
    rw [regularizedInteraction, regularizedInteraction]
    split_ifs
    · exact key i j
    · rw [neg_sub_neg, abs_sub_comm]; exact key j i
    · simpa using hd
  have hN : (0 : ℝ) < Fintype.card ι := by
    have : Nonempty ι := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  rw [Real.dist_eq, regularizedDrift, regularizedDrift, ← mul_sub, ← sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity)]
  calc _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _j : ι, C * 2 * dist x y := by
        gcongr; exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ hk j)
    _ = C * 2 * dist x y := by
        rw [sum_const, nsmul_eq_mul, card_univ, inv_mul_cancel_left₀ hN.ne']

/-- **Agreement with the drift of Dyson Brownian motion** for configurations with gaps at least `ε`. -/
@[blueprint "lem:regularized-drift-agrees"
  (title := /-- Agreement with the singular drift -/)
  (statement := /-- If $x_i-x_j\ge\varepsilon>0$ for all $i<j$, then the regularised drift, \cref{def:regularized-drift}, equals the drift of Dyson Brownian motion, \cref{def:dyson-drift}. -/)
  (proof := /-- $K_\varepsilon(u)=1/u$ for $u\ge\varepsilon$ by \cref{lem:regularized-inverse-properties}. -/)
  (latexEnv := "lemma")]
theorem regularizedDrift_eq_dysonDrift {ε : ℝ} (hε : 0 < ε) {x : ι → ℝ}
    (hx : ∀ i j, i < j → ε ≤ x i - x j) : regularizedDrift ε x = dysonDrift x := by
  obtain ⟨h, -⟩ := regularizedInv_properties hε
  ext i
  rw [regularizedDrift, dysonDrift]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [regularizedInteraction, ite_eq_left hij, h _ (hx i j hij)]
  · simp [regularizedInteraction]
  · rw [regularizedInteraction, ite_eq_right hij.not_gt, ite_eq_left hij, h _ (hx j i hij),
      ← neg_sub (x j), inv_neg]

end Drift

end RandomMatrix

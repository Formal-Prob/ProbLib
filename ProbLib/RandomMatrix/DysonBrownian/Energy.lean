/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Diffusion.OneStep
public import ProbLib.RandomMatrix.DysonBrownian.Regularization

import Architect
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The logarithmic energy as a Lyapunov function

For the system of `N` particles with the regularised repulsion and additive noise of strength `c`,
where `c² ≤ 2 / N`, the function

  `V x = ∑_{i < j} ψ (x_i - x_j) + 2 N ∑ i, √(1 + x_i²)`

has a generator that is at most `N² + 2 N` on the whole space, uniformly in the regularisation. Here
`ψ' = -regularizedInv ε`, so `ψ u = -log u` for `u ≥ ε`. The function `V` is at least `log (1 / ε)` as
soon as two particles have a distance less than `ε`, or have changed places.

The condition `c² ≤ 2 / N` corresponds to `β ≥ 1`, because the noise of Dyson Brownian motion has the
strength `c² = 2 / (β N)`. For `β < 1` collisions occur.

## Main statements

* `RandomMatrix.exists_energy`: existence of a function with these properties.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Section 4.3.

## Tags

Dyson Brownian motion, logarithmic energy, Lyapunov function, collision
-/

public section

open Finset MeasureTheory Set ProbabilityTheory
open scoped NNReal

namespace RandomMatrix

/-! ### Functions of one variable -/

/-- The primitive of the regularised reciprocal. -/
@[blueprint "lem:regularized-log"
  (title := /-- The regularised logarithm -/)
  (statement := /-- For $0<\varepsilon\le1$ there is $\psi:\mathbb R\to\mathbb R$ with $\psi'=-K_\varepsilon$, \cref{def:regularized-inverse}, with $\psi(u)=-\log u$ for $u\ge\varepsilon$, $\psi(u)\ge-\log\varepsilon$ for $u\le\varepsilon$, and $\psi(u)\ge-|u|$. -/)
  (proof := /-- $\psi(u)=-\log\varepsilon-\int_\varepsilon^uK_\varepsilon$. This is non-increasing, since $K_\varepsilon>0$ by \cref{lem:regularized-inverse-properties}, and $\log u\le u$. $K_\varepsilon$ is continuous by \cref{lem:regularized-inverse-derivative}. -/)
  (latexEnv := "lemma")]
private theorem exists_regularizedLog {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ ψ : ℝ → ℝ, (∀ u, HasDerivAt ψ (-regularizedInv ε u) u) ∧ (∀ u, ε ≤ u → ψ u = -Real.log u) ∧
      (∀ u, u ≤ ε → -Real.log ε ≤ ψ u) ∧ ∀ u, -|u| ≤ ψ u := by
  obtain ⟨h₁, -, hpos, -, -, -⟩ := regularizedInv_properties hε
  obtain ⟨K', C, -, hK', -⟩ := exists_hasDerivAt_regularizedInv hε
  have hc : Continuous (regularizedInv ε) :=
    continuous_iff_continuousAt.2 fun u ↦ (hK' u).continuousAt
  set ψ : ℝ → ℝ := fun u ↦ -Real.log ε - ∫ s in ε..u, regularizedInv ε s
  have hd (u : ℝ) : HasDerivAt ψ (-regularizedInv ε u) u :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_sub _
  have hlog (u : ℝ) (hu : ε ≤ u) : ψ u = -Real.log u := by
    have e : ∫ s in ε..u, regularizedInv ε s = ∫ s in ε..u, s⁻¹ :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hu] at hs; exact h₁ s hs.1
    simp only [ψ]
    rw [e, integral_inv_of_pos hε (hε.trans_le hu), Real.log_div (hε.trans_le hu).ne' hε.ne']
    ring
  have hanti : Antitone ψ := antitone_of_deriv_nonpos (fun u ↦ (hd u).differentiableAt) fun u ↦ by
    rw [(hd u).deriv]; exact neg_nonpos.2 (hpos u).le
  have hsmall (u : ℝ) (hu : u ≤ ε) : -Real.log ε ≤ ψ u := (hlog ε le_rfl).symm.trans_le (hanti hu)
  refine ⟨ψ, hd, hlog, hsmall, fun u ↦ ?_⟩
  rcases le_total ε u with hu | hu
  · have h0 := hε.trans_le hu
    rw [hlog u hu, abs_of_pos h0]
    linarith [Real.log_le_sub_one_of_pos h0]
  · linarith [hsmall u hu, abs_nonneg u, Real.log_nonpos hε.le hε1]

/-- The function `√(1 + s²)` and its derivatives. -/
@[blueprint "lem:japanese-bracket"
  (title := /-- The function $\sqrt{1+s^2}$ -/)
  (statement := /-- The function $q(s)=\sqrt{1+s^2}$ has the derivatives $q'(s)=s/q(s)$ and $q''(s)=q(s)^{-3}$. Moreover $q(s)\ge|s|$, $|q'|\le1$, $0<q''\le1$ and $q''$ is $3$-Lipschitz. -/)
  (proof := /-- $q'''(s)=-3sq(s)^{-5}$, and $|s|\le q(s)$, $q(s)\ge1$. -/)
  (latexEnv := "lemma")]
private theorem sqrt_one_add_sq_properties :
    (∀ s : ℝ, HasDerivAt (fun s ↦ √(1 + s ^ 2)) (s / √(1 + s ^ 2)) s) ∧
    (∀ s : ℝ, HasDerivAt (fun s ↦ s / √(1 + s ^ 2)) (√(1 + s ^ 2) ^ 3)⁻¹ s) ∧
    (∀ s : ℝ, |s| ≤ √(1 + s ^ 2)) ∧ (∀ s : ℝ, |s / √(1 + s ^ 2)| ≤ 1) ∧
    (∀ s : ℝ, 0 ≤ (√(1 + s ^ 2) ^ 3)⁻¹ ∧ (√(1 + s ^ 2) ^ 3)⁻¹ ≤ 1) ∧
    ∀ s t : ℝ, |(√(1 + s ^ 2) ^ 3)⁻¹ - (√(1 + t ^ 2) ^ 3)⁻¹| ≤ 3 * |s - t| := by
  set q : ℝ → ℝ := fun s ↦ √(1 + s ^ 2)
  have hq2 (s : ℝ) : q s ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hq0 (s : ℝ) : 0 ≤ q s := Real.sqrt_nonneg _
  have hq1 (s : ℝ) : 1 ≤ q s := by nlinarith [hq2 s, hq0 s, sq_nonneg s]
  have hqs (s : ℝ) : |s| ≤ q s := abs_le_of_sq_le_sq (by linarith [hq2 s]) (hq0 s)
  have hp (s : ℝ) : 0 < q s := one_pos.trans_le (hq1 s)
  have d₁ (s : ℝ) : HasDerivAt q (s / q s) s := by
    have h := ((hasDerivAt_pow 2 s).const_add 1).sqrt (by positivity)
    refine h.congr_deriv ?_
    have := (hp s).ne'
    change (2 : ℕ) * s ^ (2 - 1) / (2 * q s) = s / q s
    norm_num
    field_simp
  have d₂ (s : ℝ) : HasDerivAt (fun s ↦ s / q s) (q s ^ 3)⁻¹ s := by
    refine ((hasDerivAt_id' s).fun_div (d₁ s) (hp s).ne').congr_deriv ?_
    have := (hp s).ne'
    field_simp
    linarith [hq2 s]
  have d₃ (s : ℝ) : HasDerivAt (fun s ↦ (q s ^ 3)⁻¹) (-(3 * (s / q s) * (q s ^ 4)⁻¹)) s := by
    refine (((d₁ s).fun_pow 3).fun_inv (pow_ne_zero 3 (hp s).ne')).congr_deriv ?_
    have := (hp s).ne'
    norm_num
    field_simp
  have b₁ (s : ℝ) : |s / q s| ≤ 1 := by
    rw [abs_div, abs_of_pos (hp s), div_le_one (hp s)]; exact hqs s
  refine ⟨d₁, d₂, hqs, b₁, fun s ↦ ⟨by have := hq0 s; positivity,
    inv_le_one_of_one_le₀ (one_le_pow₀ (hq1 s))⟩, fun s t ↦ ?_⟩
  refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s ↦ (q s ^ 3)⁻¹)
    (fun x _ ↦ (d₃ x).hasDerivWithinAt) (fun x _ ↦ ?_) (mem_univ t) (mem_univ s)
  have h4 : (q x ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (hq1 x))
  have h4' : 0 ≤ (q x ^ 4)⁻¹ := by have := hq0 x; positivity
  rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h4', abs_of_pos three_pos]
  calc 3 * |x / q x| * (q x ^ 4)⁻¹ ≤ 3 * 1 * 1 := by gcongr; exact b₁ x
    _ = 3 := by norm_num

/-! ### The energy -/

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- Symmetric sums over ordered pairs. -/
@[blueprint "lem:symmetric-pair-sum"
  (title := /-- Symmetric sums over pairs -/)
  (statement := /-- If $s_{ij}=s_{ji}$ and $s_{ii}=0$, then $\sum_{i,j}s_{ij}=2\sum_{i<j}s_{ij}$. -/)
  (proof := /-- Split the sum according to the order of $i$ and $j$. -/)
  (latexEnv := "lemma")]
private theorem sum_sum_eq_two_mul_sum_lt {s : ι → ι → ℝ} (hs : ∀ i j, s i j = s j i)
    (h0 : ∀ i, s i i = 0) :
    ∑ i, ∑ j, s i j = 2 * ∑ p : ι × ι with p.1 < p.2, s p.1 p.2 := by
  have e : ∑ p : ι × ι with p.1 < p.2, s p.1 p.2 = ∑ i, ∑ j, if i < j then s i j else 0 := by
    rw [sum_filter, Fintype.sum_prod_type]
  have e' : ∑ i, ∑ j, (if i < j then s i j else 0) = ∑ i, ∑ j, if j < i then s i j else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hs]
  rw [e, two_mul]
  nth_rewrite 2 [e']
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.not_gt]
  · simp [h0]
  · simp [h, h.not_gt]

/-- The drift lowers the interaction energy. -/
@[blueprint "lem:energy-drift"
  (title := /-- The drift lowers the interaction energy -/)
  (statement := /-- Let $b$ be the drift of \cref{def:regularized-drift} and $K=K_\varepsilon$ from \cref{def:regularized-inverse}. Then $\sum_{i<j}K(x_i-x_j)(b_i-b_j)\ge\frac2N\sum_{i<j}K(x_i-x_j)^2$. -/)
  (proof := /-- Let $k_{ij}$ be the interaction of \cref{def:regularized-interaction}. By \cref{lem:antisymmetric-pairing,lem:symmetric-pair-sum,lem:regularized-interaction-antisymmetric} the first sum is $\sum_ib_i\sum_jk_{ij}=\frac1N\sum_i(\sum_jk_{ij})^2$. Use \cref{lem:interaction-triples}. -/)
  (latexEnv := "lemma")]
private theorem interaction_drift_ge {ε : ℝ} (hε : 0 < ε) (x : ι → ℝ) :
    (Fintype.card ι : ℝ)⁻¹ *
        (2 * ∑ p : ι × ι with p.1 < p.2, regularizedInv ε (x p.1 - x p.2) ^ 2) ≤
      ∑ p : ι × ι with p.1 < p.2, regularizedInv ε (x p.1 - x p.2) *
        (regularizedDrift ε x p.1 - regularizedDrift ε x p.2) := by
  set k := regularizedInteraction ε x
  have ha (i j : ι) : k i j = -k j i := regularizedInteraction_antisymm ε x i j
  have h0 (i : ι) : k i i = 0 := by simp [k, regularizedInteraction]
  have hlt {i j : ι} (h : i < j) : k i j = regularizedInv ε (x i - x j) := by
    simp [k, regularizedInteraction, h]
  have e₁ : 2 * ∑ p : ι × ι with p.1 < p.2, regularizedInv ε (x p.1 - x p.2) ^ 2 =
      ∑ i, ∑ j, k i j ^ 2 := by
    rw [sum_sum_eq_two_mul_sum_lt (s := fun i j ↦ k i j ^ 2)
      (fun i j ↦ by rw [ha i j, neg_sq]) fun i ↦ by simp [h0]]
    congr 1
    exact sum_congr rfl fun p hp ↦ by rw [hlt (Finset.mem_filter.1 hp).2]
  have e₂ : ∑ p : ι × ι with p.1 < p.2, regularizedInv ε (x p.1 - x p.2) *
      (regularizedDrift ε x p.1 - regularizedDrift ε x p.2) =
      ∑ i, regularizedDrift ε x i * ∑ j, k i j := by
    rw [sum_mul_sum_of_antisymm ha, sum_sum_eq_two_mul_sum_lt
      (s := fun i j ↦ (regularizedDrift ε x i - regularizedDrift ε x j) * k i j)
      (fun i j ↦ by rw [ha i j]; ring) fun i ↦ by simp, ← mul_assoc,
      inv_mul_cancel₀ two_ne_zero, one_mul]
    exact sum_congr rfl fun p hp ↦ by rw [hlt (Finset.mem_filter.1 hp).2, mul_comm]
  have e₃ : ∑ i, regularizedDrift ε x i * ∑ j, k i j =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, (∑ j, k i j) ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [regularizedDrift, sq, mul_assoc]
  rw [e₁, e₂, e₃]
  exact mul_le_mul_of_nonneg_left (sum_sq_le_sum_sq_sum hε x) (by positivity)

/-- The confinement and the drift. -/
@[blueprint "lem:energy-confinement-drift"
  (title := /-- The drift and the confining term -/)
  (statement := /-- Let $b$ be the drift of \cref{def:regularized-drift} and $q(s)=\sqrt{1+s^2}$. Then $2N\sum_iq'(x_i)b_i\le N^2$. -/)
  (proof := /-- With the interaction $k_{ij}$ of \cref{def:regularized-interaction} the sum is $\sum_{i,j}(q'(x_i)-q'(x_j))k_{ij}$ by \cref{lem:antisymmetric-pairing,lem:regularized-interaction-antisymmetric}. Every term is at most $1$, because $q'$ is non-decreasing with slope at most $1$ and $uK_\varepsilon(u)\le1$, \cref{lem:japanese-bracket,lem:regularized-inverse-properties}. -/)
  (latexEnv := "lemma")]
private theorem confinement_drift_le {ε : ℝ} (hε : 0 < ε) (x : ι → ℝ) :
    2 * (Fintype.card ι : ℝ) * ∑ i, x i / √(1 + x i ^ 2) * regularizedDrift ε x i ≤
      (Fintype.card ι : ℝ) ^ 2 := by
  obtain ⟨-, -, hpos, -, hu, -⟩ := regularizedInv_properties hε
  obtain ⟨-, d₂, -, -, b₂, -⟩ := sqrt_one_add_sq_properties
  set k := regularizedInteraction ε x
  have ha (i j : ι) : k i j = -k j i := regularizedInteraction_antisymm ε x i j
  have hlt {i j : ι} (h : i < j) : k i j = regularizedInv ε (x i - x j) := by
    simp [k, regularizedInteraction, h]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set r : ℝ → ℝ := fun s ↦ s / √(1 + s ^ 2)
  have hr : Monotone r := monotone_of_deriv_nonneg (fun s ↦ (d₂ s).differentiableAt) fun s ↦ by
    rw [(d₂ s).deriv]; exact (b₂ s).1
  have hr' : Monotone fun s ↦ s - r s :=
    monotone_of_deriv_nonneg (fun s ↦ differentiableAt_id.sub (d₂ s).differentiableAt) fun s ↦ by
      rw [((hasDerivAt_id' s).fun_sub (d₂ s)).deriv]; linarith [(b₂ s).2]
  have key (a b : ℝ) : (r a - r b) * regularizedInv ε (a - b) ≤ 1 := by
    rcases le_total b a with h | h
    · have := hr' h
      simp only at this
      calc (r a - r b) * regularizedInv ε (a - b) ≤ (a - b) * regularizedInv ε (a - b) :=
            mul_le_mul_of_nonneg_right (by linarith) (hpos _).le
        _ ≤ 1 := hu _
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hr h)) (hpos _).le).trans zero_le_one
  have hk (i j : ι) : (r (x i) - r (x j)) * k i j ≤ 1 := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [hlt h]; exact key _ _
    · simp
    · rw [ha i j, hlt h]
      calc _ = (r (x j) - r (x i)) * regularizedInv ε (x j - x i) := by ring
        _ ≤ 1 := key _ _
  have e : 2 * (Fintype.card ι : ℝ) * ∑ i, r (x i) * regularizedDrift ε x i =
      ∑ i, ∑ j, (r (x i) - r (x j)) * k i j := by
    have h := sum_mul_sum_of_antisymm ha fun i ↦ r (x i)
    have h' : ∑ i, r (x i) * regularizedDrift ε x i =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, r (x i) * ∑ j, k i j := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [regularizedDrift]; ring
    rw [h', h]
    field_simp
  rw [e]
  calc _ ≤ ∑ _i : ι, ∑ _j : ι, (1 : ℝ) := sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hk i j
    _ = _ := by simp [sq]

/-- The sum over the coordinate directions in the second order part of the generator. -/
@[blueprint "lem:energy-second-order-sum"
  (title := /-- Sums over the coordinate directions -/)
  (statement := /-- For numbers $a_{ij}$, $i<j$, and $d_i$ and the unit vectors $e_l$ of $\mathbb R^N$, $\sum_l\big(\sum_{i<j}a_{ij}(e_{l,i}-e_{l,j})^2+\sum_id_ie_{l,i}^2\big)=2\sum_{i<j}a_{ij}+\sum_id_i$. -/)
  (proof := /-- Exchange the sums. For $i<j$ there are two indices $l$ with $e_{l,i}\ne e_{l,j}$. -/)
  (latexEnv := "lemma")]
private theorem sum_single_mul_eq (a : ι × ι → ℝ) (d : ι → ℝ) :
    ∑ l, (∑ p : ι × ι with p.1 < p.2, a p *
      (((Pi.single l 1 : ι → ℝ) p.1 - (Pi.single l 1 : ι → ℝ) p.2) *
        ((Pi.single l 1 : ι → ℝ) p.1 - (Pi.single l 1 : ι → ℝ) p.2)) +
      ∑ i, d i * ((Pi.single l 1 : ι → ℝ) i * (Pi.single l 1 : ι → ℝ) i)) =
      2 * ∑ p : ι × ι with p.1 < p.2, a p + ∑ i, d i := by
  have o₁ (p : ι × ι) (hp : p.1 < p.2) (l : ι) : ((Pi.single l 1 : ι → ℝ) p.1 -
      (Pi.single l 1 : ι → ℝ) p.2) * ((Pi.single l 1 : ι → ℝ) p.1 - (Pi.single l 1 : ι → ℝ) p.2) =
      (if l = p.1 then 1 else 0) + if l = p.2 then 1 else 0 := by
    simp only [Pi.single_apply, eq_comm (b := l)]
    by_cases h₁ : l = p.1
    · have : l ≠ p.2 := h₁ ▸ hp.ne
      simp [h₁, hp.ne]
    · by_cases h₂ : l = p.2 <;> simp [h₁, h₂, hp.ne']
  have o₂ (i l : ι) : (Pi.single l 1 : ι → ℝ) i * (Pi.single l 1 : ι → ℝ) i =
      if l = i then 1 else 0 := by
    simp only [Pi.single_apply, eq_comm (b := l)]
    split_ifs <;> simp
  rw [sum_add_distrib]
  congr 1
  · rw [sum_comm, mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    rw [← mul_sum, sum_congr rfl fun l _ ↦ o₁ p (Finset.mem_filter.1 hp).2 l, sum_add_distrib]
    simp only [sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  · rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sum, sum_congr rfl fun l _ ↦ o₂ i l]
    simp

/-- The energy has a uniform Taylor expansion, and its generator is known. -/
@[blueprint "lem:energy-expansion"
  (title := /-- The expansion of the energy -/)
  (statement := /-- Let $\psi$ be a primitive of $-K_\varepsilon$, \cref{def:regularized-inverse}, let $K_\varepsilon'$ be bounded and Lipschitz, and let $V(x)=\sum_{i<j}\psi(x_i-x_j)+2N\sum_iq(x_i)$ with $q(s)=\sqrt{1+s^2}$. Then $V$ has a uniform Taylor expansion, \cref{def:taylor-bound}, and its generator, \cref{def:additive-generator}, for a drift $b$ is $-\sum_{i<j}K_\varepsilon(x_i-x_j)(b_i-b_j)+2N\sum_iq'(x_i)b_i+\frac{c^2}2\big(-2\sum_{i<j}K_\varepsilon'(x_i-x_j)+2N\sum_iq''(x_i)\big)$. -/)
  (proof := /-- $V$ is a sum of functions of one variable composed with linear forms. Use \cref{lem:taylor-bound-line,lem:taylor-bound-affine,lem:taylor-bound-sum,lem:taylor-bound-add} with the bounds of \cref{lem:regularized-inverse-properties,lem:japanese-bracket}. The second order part of the generator is computed with \cref{lem:energy-second-order-sum}. -/)
  (latexEnv := "lemma")]
private theorem exists_energy_expansion {ε : ℝ} (hε : 0 < ε) {ψ K' : ℝ → ℝ} {C : ℝ}
    (hψ : ∀ u, HasDerivAt ψ (-regularizedInv ε u) u) (hC : 0 ≤ C)
    (hK : ∀ u, HasDerivAt (regularizedInv ε) (K' u) u) (hKC : ∀ u, |K' u| ≤ C)
    (hKL : ∀ u v, |K' u - K' v| ≤ C * |u - v|) (b : (ι → ℝ) → ι → ℝ) (c : ℝ) :
    ∃ V₁ V₂ D, HasTaylorBound (fun x : ι → ℝ ↦ ∑ p : ι × ι with p.1 < p.2, ψ (x p.1 - x p.2) +
        ∑ i, 2 * (Fintype.card ι : ℝ) * √(1 + x i ^ 2)) V₁ V₂ D ∧
      ∀ x, additiveGenerator b c V₁ V₂ x =
        -(∑ p : ι × ι with p.1 < p.2, regularizedInv ε (x p.1 - x p.2) * (b x p.1 - b x p.2)) +
        2 * (Fintype.card ι : ℝ) * ∑ i, x i / √(1 + x i ^ 2) * b x i +
        c ^ 2 / 2 * (-(2 * ∑ p : ι × ι with p.1 < p.2, K' (x p.1 - x p.2)) +
          2 * (Fintype.card ι : ℝ) * ∑ i, (√(1 + x i ^ 2) ^ 3)⁻¹) := by
  obtain ⟨-, -, hpos, hle, -, -⟩ := regularizedInv_properties hε
  obtain ⟨d₁, d₂, -, b₁, b₂, l₂⟩ := sqrt_one_add_sq_properties
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have t₁ : HasTaylorBound ψ _ _ (2 / ε + C) := .of_hasDerivAt hψ (fun u ↦ (hK u).fun_neg)
    (fun u ↦ by rw [abs_neg, abs_of_pos (hpos u)]; linarith [hle u])
    (fun u ↦ by rw [abs_neg]; linarith [hKC u, div_pos two_pos hε])
    fun u v ↦ by
      rw [neg_sub_neg, abs_sub_comm]
      refine (hKL u v).trans ?_
      gcongr
      linarith [div_pos two_pos hε]
  have t₂ : HasTaylorBound (fun s : ℝ ↦ 2 * N * √(1 + s ^ 2)) _ _ (6 * N) :=
    .of_hasDerivAt (fun s ↦ (d₁ s).const_mul (2 * N)) (fun s ↦ (d₂ s).const_mul (2 * N))
      (fun s ↦ by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * N)]
        nlinarith [b₁ s, abs_nonneg (s / √(1 + s ^ 2))])
      (fun s ↦ by
        rw [abs_of_nonneg (mul_nonneg (by positivity) (b₂ s).1)]
        nlinarith [(b₂ s).2])
      fun s t ↦ by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * N)]
        calc 2 * N * _ ≤ 2 * N * (3 * |s - t|) := by gcongr; exact l₂ s t
          _ = 6 * N * |s - t| := by ring
  let L (p : ι × ι) : (ι → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) p.1 - LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p.2
  have hL (p : ι × ι) (v : ι → ℝ) : ‖L p v‖ ≤ 2 * ‖v‖ := by
    refine (norm_sub_le _ _).trans ?_
    have h₁ := norm_le_pi_norm v p.1
    have h₂ := norm_le_pi_norm v p.2
    simp only [LinearMap.proj_apply]
    linarith
  let Q (i : ι) : (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have hQ (i : ι) (v : ι → ℝ) : ‖Q i v‖ ≤ 1 * ‖v‖ := by
    rw [one_mul]; exact norm_le_pi_norm v i
  have s₁ := HasTaylorBound.sum (s := Finset.univ.filter fun p : ι × ι ↦ p.1 < p.2)
    fun p _ ↦ t₁.comp_affine 0 (L p) one_le_two (hL p)
  have s₂ := HasTaylorBound.sum (s := (Finset.univ : Finset ι))
    fun i _ ↦ t₂.comp_affine 0 (Q i) le_rfl (hQ i)
  have s₃ := s₁.add s₂
  refine ⟨_, _, _, by simpa only [zero_add, L, Q, LinearMap.sub_apply, LinearMap.proj_apply]
    using s₃, fun x ↦ ?_⟩
  have e₂ : -(2 * ∑ p : ι × ι with p.1 < p.2, K' (x p.1 - x p.2)) +
      2 * N * ∑ i, (√(1 + x i ^ 2) ^ 3)⁻¹ = 2 * ∑ p : ι × ι with p.1 < p.2, -K' (x p.1 - x p.2) +
        ∑ i, 2 * N * (√(1 + x i ^ 2) ^ 3)⁻¹ := by
    rw [sum_neg_distrib, mul_neg, mul_sum (s := Finset.univ) (f := fun i ↦ (√(1 + x i ^ 2) ^ 3)⁻¹)]
  rw [additiveGenerator, e₂, ← sum_single_mul_eq]
  congr 1
  · simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, LinearMap.sub_apply,
      LinearMap.proj_apply, neg_mul, sum_neg_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ ↦ by ring
  · simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.compl₁₂_apply,
      LinearMap.smul_apply, smul_eq_mul, LinearMap.sub_apply, LinearMap.mul_apply',
      LinearMap.proj_apply]

omit [LinearOrder ι] in
/-- Confinement pays for any subset of the pair interactions. -/
@[blueprint "lem:energy-pairs-nonneg"
  (title := /-- Nonnegativity for a subset of pairs -/)
  (statement := /-- If $\psi(u)\ge-|u|$, then for any set $P$ of ordered pairs, $\sum_{(i,j)\in P}\psi(x_i-x_j)+2N\sum_i\sqrt{1+x_i^2}\ge0$. -/)
  (proof := /-- Distribute the confinement term over all ordered pairs and use $\sqrt{1+x^2}\ge|x|$ from \cref{lem:japanese-bracket}. -/)
  (latexEnv := "lemma")]
private theorem energy_pairs_nonneg {ψ : ℝ → ℝ} (hψ : ∀ u, -|u| ≤ ψ u) (x : ι → ℝ)
    (P : Finset (ι × ι)) :
    0 ≤ ∑ p ∈ P, ψ (x p.1 - x p.2) + ∑ i, 2 * (Fintype.card ι : ℝ) * √(1 + x i ^ 2) := by
  obtain ⟨-, -, hq, -⟩ := sqrt_one_add_sq_properties
  let q (s : ℝ) := √(1 + s ^ 2)
  have hsum : ∑ i, 2 * (Fintype.card ι : ℝ) * q (x i) =
      ∑ p : ι × ι, (q (x p.1) + q (x p.2)) := by
    rw [Fintype.sum_prod_type]
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    ring
  rw [hsum]
  have hsub : ∑ p ∈ P, (q (x p.1) + q (x p.2)) ≤ ∑ p : ι × ι, (q (x p.1) + q (x p.2)) :=
    sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ ↦ by unfold q; positivity
  refine le_trans ?_ (add_le_add_right hsub _)
  rw [← sum_add_distrib]
  exact sum_nonneg fun p _ ↦ by
    unfold q
    linarith [hψ (x p.1 - x p.2), abs_sub (x p.1) (x p.2), hq (x p.1), hq (x p.2)]

/-- **The logarithmic energy is a Lyapunov function**, uniformly in the regularisation. The condition
`c² / 2 ≤ 1 / N` corresponds to `β ≥ 1`. The first property says that `V` is large if two particles
are close or in the wrong order. The last one says that for gaps of size at least `ε` the value of `V`
does not depend on `ε`. -/
@[blueprint "thm:energy-lyapunov"
  (title := /-- The logarithmic energy is a Lyapunov function -/)
  (statement := /-- Let $0<\varepsilon\le1$ and $\frac{c^2}2\le\frac1N$. There is a function $V\ge0$ on $\mathbb R^N$ with a uniform Taylor expansion, \cref{def:taylor-bound}, such that: its generator for the regularised drift, \cref{def:additive-generator,def:regularized-drift}, is at most $N^2+2N$ everywhere; $V(x)\ge-\log\varepsilon$ if $x_i-x_j\le\varepsilon$ for some $i<j$; and $V(x)=-\sum_{i<j}\log(x_i-x_j)+2N\sum_i\sqrt{1+x_i^2}$ if all gaps are at least $\varepsilon$. -/)
  (proof := /-- Take $V$ from \cref{lem:energy-expansion} with $\psi$ from \cref{lem:regularized-log}. By \cref{lem:energy-pairs-nonneg} the energy stays nonnegative even after removing a pair. By \cref{lem:regularized-inverse-derivative}, $-K_\varepsilon'\le K_\varepsilon^2$, so the second order term with $K_\varepsilon'$ is at most $\frac2N\sum_{i<j}K_\varepsilon(x_i-x_j)^2$, and this is compensated by the drift, \cref{lem:energy-drift}. The remaining terms are at most $N^2+2N$, \cref{lem:energy-confinement-drift}. The bounds for $q$ and its derivatives are in \cref{lem:japanese-bracket}. -/)
  (latexEnv := "theorem")]
theorem exists_energy {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {c : ℝ}
    (hc : c ^ 2 / 2 ≤ (Fintype.card ι : ℝ)⁻¹) :
    ∃ (V : (ι → ℝ) → ℝ) (V₁ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] ℝ)
      (V₂ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ) (C : ℝ),
      HasTaylorBound V V₁ V₂ C ∧ (∀ x, 0 ≤ V x) ∧
      (∀ x, additiveGenerator (regularizedDrift ε) c V₁ V₂ x ≤
        (Fintype.card ι : ℝ) ^ 2 + 2 * Fintype.card ι) ∧
      (∀ x i j, i < j → x i - x j ≤ ε → -Real.log ε ≤ V x) ∧
      ∀ x, (∀ i j, i < j → ε ≤ x i - x j) →
        V x = ∑ p : ι × ι with p.1 < p.2, -Real.log (x p.1 - x p.2) +
          ∑ i, 2 * (Fintype.card ι : ℝ) * √(1 + x i ^ 2) := by
  obtain ⟨ψ, hψ, hψlog, hψε, hψabs⟩ := exists_regularizedLog hε hε1
  obtain ⟨K', C, hC, hK, hK2, hKC, -, hKL⟩ := exists_hasDerivAt_regularizedInv hε
  obtain ⟨-, -, -, -, b₂, -⟩ := sqrt_one_add_sq_properties
  obtain ⟨V₁, V₂, D, hV, hgen⟩ := exists_energy_expansion (ι := ι) hε hψ hC hK hKC hKL
    (regularizedDrift ε) c
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hle := energy_pairs_nonneg (ι := ι) hψabs
  refine ⟨_, V₁, V₂, D, hV, fun x ↦ hle x _, fun x ↦ ?_, fun x i j hij hx ↦ ?_, fun x hx ↦ ?_⟩
  · -- The interaction drift cancels the singular part of the second derivative.
    have g₁ := interaction_drift_ge hε x
    have g₂ := confinement_drift_le hε x
    have hc0 : 0 ≤ c ^ 2 / 2 := by positivity
    have g₃ : c ^ 2 / 2 * -(2 * ∑ p : ι × ι with p.1 < p.2, K' (x p.1 - x p.2)) ≤
        N⁻¹ * (2 * ∑ p : ι × ι with p.1 < p.2, regularizedInv ε (x p.1 - x p.2) ^ 2) := by
      have : -(2 * ∑ p : ι × ι with p.1 < p.2, K' (x p.1 - x p.2)) ≤
          2 * ∑ p : ι × ι with p.1 < p.2, regularizedInv ε (x p.1 - x p.2) ^ 2 := by
        rw [← mul_neg, ← sum_neg_distrib]
        gcongr with p hp
        exact hK2 _
      calc _ ≤ c ^ 2 / 2 *
            (2 * ∑ p : ι × ι with p.1 < p.2, regularizedInv ε (x p.1 - x p.2) ^ 2) := by gcongr
        _ ≤ _ := by gcongr
    have g₄ : c ^ 2 / 2 * (2 * N * ∑ i, (√(1 + x i ^ 2) ^ 3)⁻¹) ≤ 2 * N := by
      have h₁ : ∑ i, (√(1 + x i ^ 2) ^ 3)⁻¹ ≤ N := by
        calc _ ≤ ∑ _i : ι, (1 : ℝ) := sum_le_sum fun i _ ↦ (b₂ (x i)).2
          _ = N := by simp [N]
      calc _ ≤ N⁻¹ * (2 * N * N) := by
            gcongr
        _ = 2 * (N⁻¹ * N * N) := by ring
        _ ≤ 2 * (1 * N) := by gcongr; exact inv_mul_le_one
        _ = 2 * N := by ring
    rw [hgen, mul_add]
    linarith
  · -- Isolate the close pair. The remaining energy is nonnegative.
    have hp : (i, j) ∈ Finset.univ.filter fun p : ι × ι ↦ p.1 < p.2 := by simpa using hij
    have h₁ := hle x ((Finset.univ.filter fun p : ι × ι ↦ p.1 < p.2).erase (i, j))
    have h₂ := add_sum_erase _ (fun p : ι × ι ↦ ψ (x p.1 - x p.2)) hp
    have h₃ := hψε _ hx
    simp only at h₂
    linarith
  · congr 1
    exact sum_congr rfl fun p hp ↦ hψlog _ (hx _ _ (Finset.mem_filter.1 hp).2)

end RandomMatrix

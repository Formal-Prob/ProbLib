/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.EdgeUniversality.Defs

import Architect
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The critical pair of a discrete spectrum

Above the largest entry, the sum of inverse squared distances decreases strictly. Its level
set gives the critical point. A tangent bound for the reciprocal compares the critical
value with every trial value, even for another spectrum.

## Main statements

* `RandomMatrix.exists_edgeSaddle_lipschitz` gives the unique critical pair and its
  dependence on the spectrum in the sup norm.

## Tags

random matrix, free convolution, critical point
-/

public section

open Finset

namespace RandomMatrix

variable {N : ℕ} {V W : Fin N → ℝ} {t ξ E x y : ℝ}

/-! ### Existence and comparison -/

/-- Bracket the critical point using the largest entry alone and then all entries. -/
@[blueprint "lem:edge-saddle-exists"
  (title := /-- Existence of a critical pair -/)
  (statement := /-- Every spectrum of size $N>0$ has a critical pair at each $t>0$ in the sense of \cref{def:edge-saddle}. -/)
  (proof := /-- At distance $\sqrt{t/N}$ above the maximum one summand suffices. At distance $\sqrt t$ the sum is at most one. Apply the intermediate value theorem. -/)
  (latexEnv := "lemma")]
private theorem exists_saddle (hN : 0 < N) (ht : 0 < t) (V : Fin N → ℝ) :
    ∃ ξ E, IsEdgeSaddle V t ξ E := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < t / N := by positivity
  obtain ⟨j, hj, hmax⟩ := exists_max_image univ V ⟨⟨0, hN⟩, mem_univ _⟩
  let a := V j + √(t / N)
  let b := V j + √t
  let g (x : ℝ) := t / N * ∑ k, 1 / (x - V k) ^ 2
  have hab : a ≤ b := by
    exact add_le_add_right (Real.sqrt_le_sqrt (div_le_self ht.le hn)) _
  have above (x : ℝ) (hx : x ∈ Set.Icc a b) (k : Fin N) : V k < x :=
    lt_of_le_of_lt (hmax k (mem_univ _))
      ((lt_add_of_pos_right _ (Real.sqrt_pos.2 hpos)).trans_le hx.1)
  have hc : ContinuousOn g (Set.Icc a b) := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun k _ ↦ ?_)
    exact continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      fun x hx ↦ pow_ne_zero _ (sub_pos.mpr (above x hx k)).ne'
  have ha : 1 ≤ g a := by
    have heq : (a - V j) ^ 2 = t / N := by
      simp only [a, add_sub_cancel_left, Real.sq_sqrt hpos.le]
    calc
      1 = t / N * (1 / (a - V j) ^ 2) := by rw [heq, mul_one_div, div_self hpos.ne']
      _ ≤ g a := mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun k ↦ 1 / (a - V k) ^ 2) (by intros; positivity) hj) hpos.le
  have hb : g b ≤ 1 := by
    have bound (k : Fin N) (_ : k ∈ univ) : 1 / (b - V k) ^ 2 ≤ 1 / t := by
      apply one_div_le_one_div_of_le ht
      have hk : √t ≤ b - V k := by unfold b; linarith [hmax k (mem_univ _)]
      exact (Real.sq_sqrt ht.le).symm.le.trans (pow_le_pow_left₀ (by positivity) hk 2)
    calc
      g b ≤ t / N * ∑ _k : Fin N, 1 / t :=
        mul_le_mul_of_nonneg_left (sum_le_sum bound) hpos.le
      _ = 1 := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  obtain ⟨ξ, hξ, heq⟩ := intermediate_value_Icc' hab hc (show 1 ∈ Set.Icc (g b) (g a) from
    ⟨hb, ha⟩)
  exact ⟨ξ, _, above ξ hξ, heq, rfl⟩

/-- The critical equation fixes the second inverse moment. -/
-- leanbrowse: supporting = critical equation
@[blueprint "lem:edge-saddle-second"
  (title := /-- Second inverse moment -/)
  (statement := /-- At a critical pair in \cref{def:edge-saddle}, the mean inverse squared distance is $1/t$. -/)
  (proof := /-- Factor out $t$ in \cref{def:edge-saddle} and divide. -/)
  (latexEnv := "lemma")]
theorem IsEdgeSaddle.mean_inv_sq (h : IsEdgeSaddle V t ξ E) :
    (N : ℝ)⁻¹ * ∑ k, 1 / (ξ - V k) ^ 2 = 1 / t := by
  have heq := h.critical
  rw [div_eq_mul_inv, mul_assoc] at heq
  exact (eq_div_iff (left_ne_zero_of_mul_eq_one heq)).2 (by rwa [mul_comm])

/-- Even without rigidity, the mean inverse distance times the variance is at most its
square root. -/
-- leanbrowse: supporting = deterministic bound for the critical value
@[blueprint "lem:edge-saddle-first"
  (title := /-- First inverse moment without rigidity -/)
  (statement := /-- For every critical pair of \cref{def:edge-saddle}, $\frac tN\sum_k(\xi-V_k)^{-1}\le\sqrt t$. -/)
  (proof := /-- Apply Cauchy--Schwarz to the sum and substitute the critical equation in \cref{def:edge-saddle}. -/)
  (latexEnv := "lemma")]
theorem IsEdgeSaddle.mul_mean_inv_le (h : IsEdgeSaddle V t ξ E) :
    t / N * ∑ k, 1 / (ξ - V k) ≤ √t := by
  have hN : (N : ℝ) ≠ 0 := by
    intro hn
    have := h.critical
    simp [hn] at this
  have hsq := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun k ↦ 1 / (ξ - V k))
  simp only [card_univ, Fintype.card_fin, div_pow, one_pow] at hsq
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans ?_
  calc
    _ = t * (t / N * ∑ k, 1 / (ξ - V k) ^ 2) := by field_simp
    _ ≤ t := by rw [h.critical, mul_one]

/-- Strict decrease of the second inverse moment orders trial points. -/
@[blueprint "lem:edge-saddle-order"
  (title := /-- Ordering trial points -/)
  (statement := /-- At a critical pair in \cref{def:edge-saddle}, if real numbers $d_k$ have mean inverse square at least $1/t$, some $d_k\le\xi-V_k$. -/)
  (proof := /-- Otherwise every term is strictly smaller than the corresponding term in \cref{lem:edge-saddle-second}. The critical equation excludes an empty spectrum. -/)
  (latexEnv := "lemma")]
private theorem IsEdgeSaddle.exists_le_gap (h : IsEdgeSaddle V t ξ E) (d : Fin N → ℝ)
    (hd : 1 / t ≤ (N : ℝ)⁻¹ * ∑ k, 1 / (d k) ^ 2) :
    ∃ k, d k ≤ ξ - V k := by
  have hn : 0 < N := by
    by_contra! hn
    have := h.critical
    simp [Nat.eq_zero_of_le_zero hn] at this
  by_contra! hlt
  rw [← h.mean_inv_sq] at hd
  refine (not_lt_of_ge hd) (mul_lt_mul_of_pos_left
    (sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, mem_univ _⟩ fun k _ ↦ ?_) (by positivity))
  have hk := sub_pos.mpr (h.lt k)
  exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ (hlt k) hk.le (by decide))

/-- The critical equation forces a positive coefficient in the trial value. -/
@[blueprint "lem:edge-saddle-coeff"
  (title := /-- Positivity of the coefficient -/)
  (statement := /-- A critical pair in \cref{def:edge-saddle} satisfies $t/N>0$. -/)
  (proof := /-- In \cref{def:edge-saddle} the product of the coefficient and a nonnegative sum is one. -/)
  (latexEnv := "lemma")]
private theorem IsEdgeSaddle.coeff_pos (h : IsEdgeSaddle V t ξ E) : 0 < t / N :=
  pos_of_mul_pos_left (h.critical.symm ▸ zero_lt_one) (by positivity)

/-- The tangent at a critical pair bounds the trial value for any other spectrum. -/
-- leanbrowse: supporting = variational inequality
@[blueprint "lem:edge-saddle-tangent"
  (title := /-- Supporting plane for the minimum -/)
  (statement := /-- For a critical pair as in \cref{def:edge-saddle} and $x>\max W$, the trial value for $W$ at $x$ is at least $E$ plus the drift in direction $W-V$ from \cref{def:edge-drift}. -/)
  (proof := /-- Using \cref{lem:edge-saddle-coeff}, sum the following inequality. For $a=\xi-V_k$ and $b=x-W_k$, use $1/a+(a-b)/a^2\le 1/b$. The terms in $\xi-x$ cancel by \cref{def:edge-saddle}. -/)
  (latexEnv := "lemma")]
theorem IsEdgeSaddle.add_drift_le (h : IsEdgeSaddle V t ξ E)
    (hx : ∀ k, W k < x) :
    E + edgeDrift V (W - V) t ξ ≤ x + t / N * ∑ k, 1 / (x - W k) := by
  have tangent (k : Fin N) :
      1 / (ξ - V k) + (W k - V k) / (ξ - V k) ^ 2 +
        (ξ - x) * (1 / (ξ - V k) ^ 2) ≤ 1 / (x - W k) := by
    have ha := sub_pos.mpr (h.lt k)
    have hb := sub_pos.mpr (hx k)
    field_simp
    nlinarith only [sq_nonneg ((ξ - V k) - (x - W k))]
  have bound := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun k _ ↦ tangent k)
    h.coeff_pos.le
  rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, mul_add, mul_add,
    mul_left_comm (t / N) (ξ - x), h.critical] at bound
  simp only [h.value, edgeDrift, Pi.sub_apply]
  linarith only [bound]

/-- A uniform one-sided displacement bounds both components of the critical pair. -/
@[blueprint "lem:edge-saddle-shift-bound"
  (title := /-- Comparison under displacement -/)
  (statement := /-- For two critical pairs in \cref{def:edge-saddle} at the same time, if $V_k-W_k\le r$ for all $k$, both components for $V$ exceed those for $W$ by at most $r$. -/)
  (proof := /-- Apply \cref{lem:edge-saddle-order,lem:edge-saddle-second} to the two sets of distances. For the value use \cref{lem:edge-saddle-tangent} and sum the nonnegative weights by \cref{lem:edge-saddle-coeff,def:edge-saddle}. -/)
  (latexEnv := "lemma")]
private theorem IsEdgeSaddle.sub_le (h : IsEdgeSaddle V t ξ E) (g : IsEdgeSaddle W t x y)
    {r : ℝ} (hr : ∀ k, V k - W k ≤ r) : ξ - x ≤ r ∧ E - y ≤ r := by
  obtain ⟨k, hk⟩ := g.exists_le_gap (fun i ↦ ξ - V i) h.mean_inv_sq.ge
  refine ⟨by linarith [hr k], ?_⟩
  have lower : -r ≤ edgeDrift V (W - V) t ξ := by
    calc
      -r = t / N * ∑ i, -r * (1 / (ξ - V i) ^ 2) := by
        rw [← Finset.mul_sum, mul_left_comm, h.critical, mul_one]
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) h.coeff_pos.le
        rw [Pi.sub_apply, mul_one_div]
        exact div_le_div_of_nonneg_right (by linarith [hr i]) (sq_nonneg _)
  linarith only [lower, h.add_drift_le g.lt, g.value]

/-- The critical pair is unique. -/
-- leanbrowse: supporting = uniqueness of the selectors
@[blueprint "lem:edge-saddle-unique"
  (title := /-- Uniqueness of the critical pair -/)
  (statement := /-- Two pairs satisfying \cref{def:edge-saddle} for the same spectrum and time agree. -/)
  (proof := /-- Apply \cref{lem:edge-saddle-shift-bound} in both directions with zero displacement. -/)
  (latexEnv := "lemma")]
theorem IsEdgeSaddle.unique (h : IsEdgeSaddle V t ξ E) (g : IsEdgeSaddle V t x y) :
    ξ = x ∧ E = y := by
  have h₁ := h.sub_le g (r := 0) (by simp)
  have h₂ := g.sub_le h (r := 0) (by simp)
  constructor <;> linarith

/-- **Critical pair of a discrete spectrum.** Both selectors are 1-Lipschitz in the sup norm. -/
@[blueprint "thm:edge-saddle-lipschitz"
  (title := /-- Lipschitz critical pair -/)
  (statement := /-- For $N>0$ and $t>0$, the pair of \cref{def:edge-saddle} exists uniquely and each component is $1$-Lipschitz in the sup norm. The critical value is the minimum above the spectrum. -/)
  (proof := /-- Choose pairs by \cref{lem:edge-saddle-exists,lem:edge-saddle-unique}. Apply \cref{lem:edge-saddle-shift-bound} in both directions. Set $W=V$ in \cref{lem:edge-saddle-tangent} for minimality. -/)
  (latexEnv := "theorem")]
theorem exists_edgeSaddle_lipschitz {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 < t) :
    ∃ ξ E : (Fin N → ℝ) → ℝ, LipschitzWith 1 ξ ∧ LipschitzWith 1 E ∧
      ∀ V : Fin N → ℝ, IsEdgeSaddle V t (ξ V) (E V) ∧
        (∀ x y, IsEdgeSaddle V t x y → x = ξ V ∧ y = E V) ∧
        ∀ x : ℝ, (∀ i, V i < x) → E V ≤ x + t / N * ∑ k, 1 / (x - V k) := by
  choose ξ E h using exists_saddle hN ht
  have bound (V W : Fin N → ℝ) : ξ V - ξ W ≤ dist V W ∧ E V - E W ≤ dist V W := by
    apply (h V).sub_le (h W)
    intro k
    exact (le_abs_self _).trans (by rw [← Real.dist_eq]; exact dist_le_pi_dist V W k)
  refine ⟨ξ, E, LipschitzWith.of_dist_le_mul ?_, LipschitzWith.of_dist_le_mul ?_, ?_⟩
  · intro V W
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_sub_le_iff.mpr ⟨(bound V W).1, (dist_comm W V) ▸ (bound W V).1⟩
  · intro V W
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_sub_le_iff.mpr ⟨(bound V W).2, (dist_comm W V) ▸ (bound W V).2⟩
  · intro V
    refine ⟨h V, fun _ _ g ↦ g.unique (h V), fun _ hx ↦ ?_⟩
    simpa [edgeDrift] using (h V).add_drift_le hx

/-! ### Changes of coordinates -/

/-- Translating the spectrum translates both critical coordinates. -/
-- leanbrowse: supporting = alignment of centres
@[blueprint "lem:edge-saddle-add"
  (title := /-- Translation of the critical pair -/)
  (statement := /-- Adding $b$ to every entry adds $b$ to both coordinates in \cref{def:edge-saddle}. -/)
  (proof := /-- All distances in \cref{def:edge-saddle} are unchanged. -/)
  (latexEnv := "lemma")]
theorem IsEdgeSaddle.add (h : IsEdgeSaddle V t ξ E) (b : ℝ) :
    IsEdgeSaddle (fun k ↦ V k + b) t (ξ + b) (E + b) := by
  refine ⟨fun k ↦ by simpa using h.lt k, ?_, ?_⟩
  · simpa only [add_sub_add_right_eq_sub] using h.critical
  · simp only [add_sub_add_right_eq_sub, h.value]
    ring

/-- Translating the spectrum and its edge preserves the rigidity parameters. -/
-- leanbrowse: supporting = alignment of rigid sequences
@[blueprint "lem:edge-rigid-add"
  (title := /-- Translation of a rigid sequence -/)
  (statement := /-- A common translation of the numbers and the edge preserves \cref{def:edge-rigid}. -/)
  (proof := /-- Subtracting the translated numbers from the translated edge gives the same depths in \cref{def:edge-rigid}. -/)
  (latexEnv := "lemma")]
theorem IsEdgeRigid.add {e γ C R : ℝ} (h : IsEdgeRigid V e γ C R) (b : ℝ) :
    IsEdgeRigid (fun k ↦ V k + b) (e + b) γ C R := by
  refine ⟨fun _ _ hij ↦ add_le_add_left (h.antitone hij) _, h.le_scale, h.scale_le, ?_⟩
  simpa only [add_sub_add_right_eq_sub] using h.abs_sub_le

/-- Increasing a positive rigidity constant preserves the bounds at nonnegative tolerance. -/
-- leanbrowse: supporting = comparison of rigidity constants
@[blueprint "lem:edge-rigid-enlarge"
  (title := /-- Increasing the rigidity constant -/)
  (statement := /-- In \cref{def:edge-rigid} a constant $C>0$ may be increased when the tolerance is nonnegative. -/)
  (proof := /-- All bounds in \cref{def:edge-rigid} are monotone in the constant. -/)
  (latexEnv := "lemma")]
theorem IsEdgeRigid.mono {e γ C D R : ℝ} (h : IsEdgeRigid V e γ C R) (hC : 0 < C) (hD : C ≤ D)
    (hR : 0 ≤ R) : IsEdgeRigid V e γ D R :=
  ⟨h.antitone, (one_div_le_one_div_of_le hC hD).trans h.le_scale, h.scale_le.trans hD,
    fun k ↦ (h.abs_sub_le k).trans (mul_le_mul_of_nonneg_right hD (by positivity))⟩

end RandomMatrix

end

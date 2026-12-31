/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card

import Architect
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Regular data

Numbers `V 1, …, V N` are regular near `E₀` down to a scale `ℓ` if every interval near `E₀` of
length at least `ℓ` contains a proportion of them that is comparable to its length. We bound
averages of the Poisson kernel over regular data.

## Main definitions

* `IsRegularNear`.

## Main statements

* `IsRegularNear.le_average_poisson`, `IsRegularNear.average_poisson_le`: the averages are bounded
  from above and below.

## Tags

Poisson kernel, Stieltjes transform, regularity
-/

@[expose] public section

open Finset

variable {n : Type*} [Fintype n]

/-- The numbers `V l` are regular near `E₀` down to the scale `ℓ`: every interval of length at least
`ℓ` in the window `[E₀ - c₀, E₀ + c₀]` contains a proportion of them between `c` and `C` times its
length. If `0 < c` and `0 < c₀`, this is false for `ℓ ≤ 0`, because there are short intervals
without points. It holds trivially if `2 * c₀ < ℓ`. -/
@[blueprint "def:regular-near"
  (title := /-- Regular data -/)
  (statement := /-- Let $c_0,c,C,\ell$ be real numbers. The numbers $V_1,\dots,V_N$ are regular near $E_0$ down to the scale $\ell$ if $c|J|\le\frac1N\#\{l:V_l\in J\}\le C|J|$ for every interval $J=[a,b]\subset[E_0-c_0,E_0+c_0]$ with $|J|\ge\ell$. -/)]
def IsRegularNear (V : n → ℝ) (E₀ c₀ c C ℓ : ℝ) : Prop :=
  ∀ a b, E₀ - c₀ ≤ a → b ≤ E₀ + c₀ → ℓ ≤ b - a →
    c * (b - a) ≤ (Fintype.card n : ℝ)⁻¹ * #{l | a ≤ V l ∧ V l ≤ b} ∧
      (Fintype.card n : ℝ)⁻¹ * #{l | a ≤ V l ∧ V l ≤ b} ≤ C * (b - a)

variable {V : n → ℝ} {E₀ c₀ c C ℓ x y : ℝ}

/-- Averages of the square of the Poisson kernel. -/
-- leanbrowse: supporting = average of the squared poisson kernel
@[blueprint "lem:regular-poisson-sq"
  (title := /-- Average of the squared Poisson kernel -/)
  (statement := /-- Let $V$ be regular as in \cref{def:regular-near}, $y>0$, $\ell\le2y$ and $|x-E_0|+y\le c_0$. Then $\frac1N\sum_l\Big(\frac y{(V_l-x)^2+y^2}\Big)^2\ge\frac c{2y}$. -/)
  (proof := /-- At least $2cyN$ of the $V_l$ lie in $[x-y,x+y]$, and there each term is at least $1/(4y^2)$. -/)
  (latexEnv := "lemma")]
theorem IsRegularNear.le_average_poisson_sq (h : IsRegularNear V E₀ c₀ c C ℓ) (hy : 0 < y)
    (hℓ : ℓ ≤ 2 * y) (hx : |x - E₀| + y ≤ c₀) :
    c / (2 * y) ≤ (Fintype.card n : ℝ)⁻¹ * ∑ l, (y / ((V l - x) ^ 2 + y ^ 2)) ^ 2 := by
  have hx' := abs_le.1 (by linarith : |x - E₀| ≤ c₀ - y)
  have h₁ := (h (x - y) (x + y) (by linarith) (by linarith) (by linarith)).1
  have h₂ : #{l | x - y ≤ V l ∧ V l ≤ x + y} * (1 / (4 * y ^ 2)) ≤
      ∑ l, (y / ((V l - x) ^ 2 + y ^ 2)) ^ 2 := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ fun l hl ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun _ _ _ ↦ by positivity)
    have hl := (mem_filter.1 hl).2
    have h₃ : (V l - x) ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith) (by linarith)
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((V l - x) ^ 2 + y ^ 2) ^ 2 ≤ (2 * y ^ 2) ^ 2 := by gcongr; linarith
    linarith
  calc c / (2 * y) = c * (x + y - (x - y)) * (1 / (4 * y ^ 2)) := by field_simp; ring
    _ ≤ (Fintype.card n : ℝ)⁻¹ * #{l | x - y ≤ V l ∧ V l ≤ x + y} * (1 / (4 * y ^ 2)) := by gcongr
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- Averages of the Poisson kernel, lower bound. -/
-- leanbrowse: supporting = average of the poisson kernel, lower bound
@[blueprint "lem:regular-poisson-lower"
  (title := /-- Average of the Poisson kernel, lower bound -/)
  (statement := /-- Let $V$ be regular as in \cref{def:regular-near}, $y>0$, $\ell\le2y$ and $|x-E_0|+y\le c_0$. Then $\frac1N\sum_l\frac y{(V_l-x)^2+y^2}\ge c$. -/)
  (proof := /-- At least $2cyN$ of the $V_l$ lie in $[x-y,x+y]$, and there each term is at least $1/(2y)$. -/)
  (latexEnv := "lemma")]
theorem IsRegularNear.le_average_poisson (h : IsRegularNear V E₀ c₀ c C ℓ) (hy : 0 < y)
    (hℓ : ℓ ≤ 2 * y) (hx : |x - E₀| + y ≤ c₀) :
    c ≤ (Fintype.card n : ℝ)⁻¹ * ∑ l, y / ((V l - x) ^ 2 + y ^ 2) := by
  have hx' := abs_le.1 (by linarith : |x - E₀| ≤ c₀ - y)
  have h₁ := (h (x - y) (x + y) (by linarith) (by linarith) (by linarith)).1
  have h₂ : #{l | x - y ≤ V l ∧ V l ≤ x + y} * (1 / (2 * y)) ≤
      ∑ l, y / ((V l - x) ^ 2 + y ^ 2) := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ fun l hl ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun _ _ _ ↦ by positivity)
    have hl := (mem_filter.1 hl).2
    have h₃ : (V l - x) ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith) (by linarith)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc c = c * (x + y - (x - y)) * (1 / (2 * y)) := by field_simp; ring
    _ ≤ (Fintype.card n : ℝ)⁻¹ * #{l | x - y ≤ V l ∧ V l ≤ x + y} * (1 / (2 * y)) := by gcongr
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- Dyadic majorant of the function `1 / (1 + u ^ 2)`. -/
@[blueprint "lem:dyadic-majorant"
  (title := /-- Dyadic majorant -/)
  (statement := /-- For $u\in\mathbb R$ and $K\in\mathbb N$, $\frac1{1+u^2}\le\sum_{k<K}4^{1-k}\mathbf 1(|u|\le2^k)+4^{1-K}$. -/)
  (proof := /-- Induction on $K$. -/)
  (latexEnv := "lemma")]
private theorem inv_one_add_sq_le (u : ℝ) (K : ℕ) :
    (1 + u ^ 2)⁻¹ ≤ (∑ k ∈ range K, 4 / 4 ^ k * if |u| ≤ 2 ^ k then 1 else 0) + 4 / 4 ^ K := by
  induction K with
  | zero =>
    have : (1 + u ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    simp only [range_zero, sum_empty, pow_zero]; linarith
  | succ K ih =>
    rw [sum_range_succ]
    have h₀ : 0 ≤ ∑ k ∈ range K, (4 : ℝ) / 4 ^ k * if |u| ≤ 2 ^ k then 1 else 0 :=
      sum_nonneg fun _ _ ↦ by positivity
    have h₁ : (4 : ℝ) / 4 ^ (K + 1) = (4 ^ K)⁻¹ := by rw [pow_succ]; field_simp
    split_ifs with h
    · have : (0 : ℝ) ≤ 4 / 4 ^ (K + 1) := by positivity
      linarith
    · have h₂ : (4 : ℝ) ^ K ≤ 1 + u ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) (not_le.1 h).le 2
        rw [sq_abs, ← pow_mul, mul_comm, pow_mul] at this
        norm_num at this
        linarith
      have h₃ := inv_anti₀ (by positivity) h₂
      rw [h₁]
      linarith

/-- Averages of the Poisson kernel, upper bound. -/
-- leanbrowse: supporting = average of the poisson kernel, upper bound
@[blueprint "lem:regular-poisson-upper"
  (title := /-- Average of the Poisson kernel, upper bound -/)
  (statement := /-- Let $V$ be regular as in \cref{def:regular-near} with $C\ge0$, and let $0<y\le c_0/2$, $\ell\le2y$, $|x-E_0|\le c_0/2$. Then $\frac1N\sum_l\frac y{(V_l-x)^2+y^2}\le16C+\frac8{c_0}$. -/)
  (proof := /-- Insert \cref{lem:dyadic-majorant} with $u=(V_l-x)/y$ and $2^Ky\le c_0/2<2^{K+1}y$, and count the $V_l$ in each dyadic interval. -/)
  (latexEnv := "lemma")]
theorem IsRegularNear.average_poisson_le (h : IsRegularNear V E₀ c₀ c C ℓ)
    (hC : 0 ≤ C) (hy : 0 < y) (hℓ : ℓ ≤ 2 * y) (hx : |x - E₀| ≤ c₀ / 2) (hy' : y ≤ c₀ / 2) :
    (Fintype.card n : ℝ)⁻¹ * ∑ l, y / ((V l - x) ^ 2 + y ^ 2) ≤ 16 * C + 8 / c₀ := by
  have hc₀ : 0 < c₀ := by linarith
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    positivity
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hx' := abs_le.1 hx
  -- The largest dyadic multiple of `y` below `c₀ / 2`.
  obtain ⟨K, hK, hK'⟩ : ∃ K : ℕ, 2 ^ K ≤ c₀ / 2 / y ∧ c₀ / 2 / y < 2 ^ (K + 1) :=
    exists_nat_pow_near ((one_le_div hy).2 hy') one_lt_two
  have h₁ (l : n) : y / ((V l - x) ^ 2 + y ^ 2) = y⁻¹ * (1 + ((V l - x) / y) ^ 2)⁻¹ := by
    field_simp; ring
  have h₂ (k : ℕ) (hk : k ∈ range (K + 1)) : (Fintype.card n : ℝ)⁻¹ *
      ∑ l, (if |(V l - x) / y| ≤ 2 ^ k then (1 : ℝ) else 0) ≤ C * (2 * (2 ^ k * y)) := by
    have hk' : (2 : ℝ) ^ k * y ≤ c₀ / 2 := by
      rw [← le_div_iff₀ hy]
      exact (pow_le_pow_right₀ one_le_two (by simpa [Nat.lt_succ_iff] using hk)).trans hK
    have hk₀ : y ≤ 2 ^ k * y := le_mul_of_one_le_left hy.le (one_le_pow₀ one_le_two)
    have := (h (x - 2 ^ k * y) (x + 2 ^ k * y) (by linarith) (by linarith) (by linarith)).2
    refine le_of_eq_of_le ?_ (this.trans_eq (by ring))
    rw [sum_boole]
    congr 3
    refine filter_congr fun l _ ↦ ?_
    rw [abs_div, abs_of_pos hy, div_le_iff₀ hy, abs_le]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  have h₃ : ∑ k ∈ range (K + 1), ((2 : ℝ) ^ k)⁻¹ ≤ 2 := by
    simpa only [one_div, inv_pow] using sum_geometric_two_le (K + 1)
  calc _ ≤ (Fintype.card n : ℝ)⁻¹ * ∑ l, y⁻¹ * ((∑ k ∈ range (K + 1),
          4 / 4 ^ k * if |(V l - x) / y| ≤ 2 ^ k then 1 else 0) + 4 / 4 ^ (K + 1)) := by
        simp only [h₁]; gcongr; exact inv_one_add_sq_le _ _
    _ = y⁻¹ * (∑ k ∈ range (K + 1), 4 / 4 ^ k * ((Fintype.card n : ℝ)⁻¹ *
          ∑ l, if |(V l - x) / y| ≤ 2 ^ k then 1 else 0) + 4 / 4 ^ (K + 1)) := by
        rw [← mul_sum, sum_add_distrib, sum_comm, sum_const, card_univ, nsmul_eq_mul,
          mul_left_comm, mul_add (Fintype.card n : ℝ)⁻¹, inv_mul_cancel_left₀ hN.ne', mul_sum]
        simp only [← mul_sum, mul_left_comm (Fintype.card n : ℝ)⁻¹]
    _ ≤ y⁻¹ * (∑ k ∈ range (K + 1), 4 / 4 ^ k * (C * (2 * (2 ^ k * y))) + 4 / 4 ^ (K + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add (sum_le_sum fun k hk ↦
          mul_le_mul_of_nonneg_left (h₂ k hk) (by positivity)) le_rfl) (by positivity)
    _ = 8 * C * ∑ k ∈ range (K + 1), ((2 : ℝ) ^ k)⁻¹ + 4 / (y * 4 ^ (K + 1)) := by
        rw [mul_add, mul_sum, mul_sum]
        congr 1
        · refine sum_congr rfl fun k _ ↦ ?_
          rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
          field_simp; ring
        · field_simp
    _ ≤ 8 * C * 2 + 8 / c₀ := by
        gcongr ?_ * ?_ + ?_
        rw [div_le_div_iff₀ (by positivity) hc₀]
        have h₄ : c₀ / 2 ≤ 2 ^ (K + 1) * y := ((div_lt_iff₀ hy).1 hK').le
        have h₅ : (2 : ℝ) ^ (K + 1) * y ≤ 4 ^ (K + 1) * y := by gcongr; norm_num
        linarith
    _ = _ := by ring

end

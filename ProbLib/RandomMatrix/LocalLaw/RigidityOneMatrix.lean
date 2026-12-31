/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Support
public import ProbLib.Analysis.Cubic.EdgeSize
public import ProbLib.RandomMatrix.LocalLaw.RigidityError

import Architect
import ProbLib.RandomMatrix.LocalLaw.Rigidity

/-!
# Rigidity up to the edges for one matrix

The deterministic part of the rigidity of the eigenvalues in
`ProbLib.RandomMatrix.LocalLaw.RigidityEdge`. The data are decreasing numbers `lam 0 ≥ lam 1 ≥ …`,
their counting function `F`, a probability measure `μ` on the line and a function `V`, which stands
for `π` times the density of `μ`. If the counting function is close to `N * μ (-∞, E]` and `μ` has
enough mass in short intervals, then `lam k` is close to `τ` for the label `k` that belongs to `τ`,
`N - k = ⌈N * μ (-∞, τ]⌉`.

## Main definitions

* `RandomMatrix.IsRigidityData`: the assumptions on the measure.
* `RandomMatrix.HasCountingBound`: the assumption on the counting function.
* `RandomMatrix.IsRigidityDimension`: the assumptions on the dimension.
* `RandomMatrix.gapRoots`: the lengths of the gaps close to a point.

## Main statements

* `RandomMatrix.IsRigidityData.abs_sub_le_of_ends`: the bound inside the support.
* `RandomMatrix.IsRigidityData.mem_Icc_of_internal_edge`: the bound near an internal gap.
* `RandomMatrix.IsRigidityData.abs_sub_le_of_isGreatest`,
  `RandomMatrix.IsRigidityData.abs_sub_le_of_isLeast`: the bounds at the extreme edges.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Corollary 1.11

## Tags

random matrix, rigidity, eigenvalues, spectral edge, spectral gap
-/

@[expose] public section

noncomputable section

open MeasureTheory
open CubicEquation (edgeSize edgeSize_nonneg_and_pow)

namespace RandomMatrix

-- leanbrowse: supporting = assumptions on the measure
/-- The properties of the density of states that are used below, for functions on the line. -/
@[blueprint "def:rigidity-data"
  (title := /-- Measures with enough mass in short intervals -/)
  (statement := /-- Let $\mu$ be a measure on $\mathbb R$ with support $K$, $V,\sigma:\mathbb R\to\mathbb R$, $0<\delta\le1$ and $C\ge1$, and let $\Psi_t$ be the function of \cref{def:edge-size} for $|\sigma(t)|^3$. Assume: $0\le V\le C$ and $V(x)\le V(y)+C|x-y|^{1/3}$; if $|s|\le\delta$ and the interval between $t$ and $t+s$ is contained in $K$, then its mass is at least $C^{-1}|s|(V(t)+\Psi_t(|s|))$, and $\Psi_t(|s|)\le CV(t+s)$ if $V(t)=0$; for every $t\in K$ there is an interval $(c,d)$ with $c-\delta\le t\le d+\delta$ that does not meet $K$ with $|\sigma(t)|\le C(\min\{1,d-c\}^{1/3}+V(t))$; if $e\in K$ is an end of an interval that does not meet $K$, then $V(e)=0$, and $|\sigma(e)|\le C\min\{1,\ell\}^{1/3}$ for the length $\ell$ of a longer interval of this kind with the same end; every point of $K$ is in an interval of length $\delta$ in $K$. -/)]
structure IsRigidityData (V σ : ℝ → ℝ) (μ : Measure ℝ) (δ C : ℝ) : Prop where
  delta_pos : 0 < δ
  delta_le_one : δ ≤ 1
  one_le : 1 ≤ C
  nonneg : ∀ x, 0 ≤ V x
  le : ∀ x, V x ≤ C
  sub_le : ∀ x y, V x ≤ V y + C * |x - y| ^ (3⁻¹ : ℝ)
  edge : ∀ e s, Set.uIcc e (e + s) ⊆ μ.support → V e = 0 → |s| ≤ δ →
    edgeSize (|σ e| ^ 3) |s| ≤ C * V (e + s)
  mass : ∀ t s, Set.uIcc t (t + s) ⊆ μ.support → |s| ≤ δ →
    |s| * (V t + edgeSize (|σ t| ^ 3) |s|) ≤ C * |μ.real (Set.Iic (t + s)) - μ.real (Set.Iic t)|
  gap : ∀ t ∈ μ.support, ∃ c d, c ≤ d ∧ c - δ ≤ t ∧ t ≤ d + δ ∧ (∀ r ∈ Set.Ioo c d, r ∉ μ.support) ∧
    |σ t| ≤ C * (min 1 (d - c) ^ (3⁻¹ : ℝ) + V t)
  right : ∀ e b, e ∈ μ.support → e < b → (∀ t ∈ Set.Ioo e b, t ∉ μ.support) → V e = 0 ∧
    ∃ b' ≥ b, (∀ t ∈ Set.Ioo e b', t ∉ μ.support) ∧ |σ e| ≤ C * min 1 (b' - e) ^ (3⁻¹ : ℝ)
  left : ∀ e b, e ∈ μ.support → b < e → (∀ t ∈ Set.Ioo b e, t ∉ μ.support) → V e = 0 ∧
    ∃ b' ≤ b, (∀ t ∈ Set.Ioo b' e, t ∉ μ.support) ∧ |σ e| ≤ C * min 1 (e - b') ^ (3⁻¹ : ℝ)
  long : ∀ t ∈ μ.support, ∃ c, t ∈ Set.Icc c (c + δ) ∧ Set.Icc c (c + δ) ⊆ μ.support

-- leanbrowse: supporting = assumption on the counting function
/-- The outcomes on which the bound for the counting function `F` of the numbers `lam k` holds. -/
@[blueprint "def:rigidity-counting"
  (title := /-- A bound for the counting function -/)
  (statement := /-- Let $\lambda_0\ge\dots\ge\lambda_{N-1}$ be real numbers, $F(E)$ the number of $k$ with $\lambda_k\le E$, $\mu$ a measure on $\mathbb R$ with support $K$, $V:\mathbb R\to\mathbb R$ and $\varepsilon,\delta\in\mathbb R$. The bound is $|F(E)-N\mu((-\infty,E])|\le N^{\varepsilon/5}\max\{\min\{1,b-a\}^{1/3}+V(E),N^{-1/5}\}^{-1}$ for all intervals $(a,b)$, $a\le b$, that do not meet $K$ and all $E\in[a-2\delta,b+2\delta]$. -/)]
structure HasCountingBound {N : ℕ} (lam : Fin N → ℝ) (F V : ℝ → ℝ) (μ : Measure ℝ) (ε δ : ℝ) :
    Prop where
  antitone : Antitone lam
  le_iff : ∀ k E, lam k ≤ E ↔ (N : ℝ) ≤ k + F E
  count : ∀ a b E, a ≤ b → (∀ t ∈ Set.Ioo a b, t ∉ μ.support) → a - 2 * δ ≤ E → E ≤ b + 2 * δ →
    |F E - N * μ.real (Set.Iic E)| ≤
      (N : ℝ) ^ (ε / 5) * (max (min 1 (b - a) ^ (3⁻¹ : ℝ) + V E) ((N : ℝ) ^ (-5⁻¹ : ℝ)))⁻¹

-- leanbrowse: supporting = assumptions on the dimension
/-- The dimension is large enough. -/
@[blueprint "def:rigidity-dimension"
  (title := /-- Large dimensions for rigidity -/)
  (statement := /-- The dimension $N\ge1$ is large for $\varepsilon,\delta,C$ if $N^{\varepsilon/5}>7776C^{11}$ and $N^{\varepsilon-3/5}\le\frac\delta2$. -/)]
structure IsRigidityDimension (N : ℕ) (ε δ C : ℝ) : Prop where
  one_le : (1 : ℝ) ≤ N
  lt_rpow : 7776 * C ^ 11 < (N : ℝ) ^ (ε / 5)
  rpow_le : (N : ℝ) ^ ε * (N : ℝ) ^ (-(3 / 5) : ℝ) ≤ δ / 2

-- leanbrowse: supporting = lengths of the gaps
/-- The numbers `min {1, Δ} ^ (1 / 3)` for the gaps close to `τ`. -/
@[blueprint "def:gap-roots"
  (title := /-- The lengths of the gaps close to a point -/)
  (statement := /-- For a measure $\mu$ on $\mathbb R$ with support $K$ and $\delta,\tau\in\mathbb R$ let $Q(\tau)$ be the set of the numbers $\min\{1,d-c\}^{1/3}$ for all intervals $(c,d)$, $c\le d$, that do not meet $K$ and satisfy $c-\delta\le\tau\le d+\delta$. -/)]
def gapRoots (μ : Measure ℝ) (δ τ : ℝ) : Set ℝ :=
  {q | ∃ c d, c ≤ d ∧ c - δ ≤ τ ∧ τ ≤ d + δ ∧ (∀ r ∈ Set.Ioo c d, r ∉ μ.support) ∧
    q = min 1 (d - c) ^ (3⁻¹ : ℝ)}

variable {N : ℕ} {lam : Fin N → ℝ} {F V σ : ℝ → ℝ} {μ : Measure ℝ} {ε δ C q τ : ℝ}

private theorem nonneg_and_le_one_of_mem_gapRoots (h : q ∈ gapRoots μ δ τ) : 0 ≤ q ∧ q ≤ 1 := by
  obtain ⟨c, d, hcd, -, -, -, rfl⟩ := h
  have : 0 ≤ min 1 (d - c) := le_min zero_le_one (sub_nonneg.2 hcd)
  exact ⟨Real.rpow_nonneg this _, Real.rpow_le_one this (min_le_left _ _) (by norm_num)⟩

private theorem zero_mem_gapRoots (hδ : 0 ≤ δ) : 0 ∈ gapRoots μ δ τ :=
  ⟨τ, τ, le_rfl, by linarith, by linarith, by simp, by simp⟩

private theorem max_mem_gapRoots {q q' : ℝ} (h : q ∈ gapRoots μ δ τ) (h' : q' ∈ gapRoots μ δ τ) :
    max q q' ∈ gapRoots μ δ τ := by
  rcases max_choice q q' with e | e <;> rwa [e]

/-- The dimension bound leaves room for the counting error and one more eigenvalue. -/
@[blueprint "lem:rigidity-count-slack"
  (title := /-- Slack in the mass estimate -/)
  (statement := /-- If $C\ge1$ and $k>7776C^{11}$, then $2592C^{10}(k+2C)<k^4$. -/)
  (proof := /-- Bound $k+2C$ by $3Ck$ and use the strict lower bound on $k$. -/)
  (latexEnv := "lemma")]
private theorem counting_error_lt_fourth_pow {C k : ℝ} (hC : 1 ≤ C) (hk : 7776 * C ^ 11 < k) :
    2592 * C ^ 10 * (k + 2 * C) < k ^ 4 := by
  have hk1 : 1 ≤ k := by linarith [one_le_pow₀ (n := 11) hC]
  have h3 : k + 2 * C ≤ 3 * C * k := by nlinarith
  calc 2592 * C ^ 10 * (k + 2 * C) ≤ 2592 * C ^ 10 * (3 * C * k) := by gcongr
    _ = 7776 * C ^ 11 * k := by ring
    _ < k * k := by gcongr
    _ = k ^ 2 := (sq k).symm
    _ ≤ _ := pow_le_pow_right₀ hk1 (by norm_num)

/-- Express the rigidity displacement in the variables of the mass bound. -/
@[blueprint "lem:rigidity-displacement"
  (title := /-- Normalized displacement -/)
  (statement := /-- For $N>0$, $x=N^{-1/5}$ and $k=N^{\varepsilon/5}$, the error of \cref{def:rigidity-error} satisfies $N^\varepsilon E_N(q,V)\max\{(q+V)V,x^2\}=k^5x^5$. -/)
  (proof := /-- Factor $N$ out of the maximum and use $Nx^5=1$. -/)
  (latexEnv := "lemma")]
private theorem rigidityErrorSize_mul_max {N : ℝ} (hN : 0 < N) (ε q V : ℝ) :
    N ^ ε * rigidityErrorSize N q V * max ((q + V) * V) ((N ^ (-5⁻¹ : ℝ)) ^ 2) =
      (N ^ (ε / 5)) ^ 5 * (N ^ (-5⁻¹ : ℝ)) ^ 5 := by
  have hx : N ^ (3 / 5 : ℝ) = N * (N ^ (-5⁻¹ : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hN.le]
    nth_rewrite 2 [← Real.rpow_one N]
    rw [← Real.rpow_add hN]
    norm_num
  have hm : 0 < max ((q + V) * V) ((N ^ (-5⁻¹ : ℝ)) ^ 2) := lt_max_of_lt_right (by positivity)
  rw [rigidityErrorSize, hx, ← mul_max_of_nonneg _ _ hN.le, mul_inv, mul_assoc, mul_assoc,
    inv_mul_cancel₀ hm.ne', mul_one, ← Real.rpow_mul_natCast hN.le,
    ← Real.rpow_mul_natCast hN.le]
  norm_num [Real.rpow_neg_one]

/-- The mass of the interval between `τ` and `τ + s`, `|s| = N ^ ε * E`, is larger than the error of
the counting function. -/
private theorem count_add_one_lt (h : IsRigidityData V σ μ δ C)
    (hF : HasCountingBound lam F V μ ε δ)
    (hN : IsRigidityDimension N ε δ C) (hq : q ∈ gapRoots μ δ τ) (hσ : |σ τ| ≤ C * (q + V τ))
    {s : ℝ}
    (hs : |s| = (N : ℝ) ^ ε * rigidityErrorSize N q (V τ))
    (hK : Set.uIcc τ (τ + s) ⊆ μ.support) :
    |F (τ + s) - N * μ.real (Set.Iic (τ + s))| + 1 <
      N * |μ.real (Set.Iic (τ + s)) - μ.real (Set.Iic τ)| := by
  have hC := h.one_le
  have hN1 := hN.one_le
  have hN0 : (0 : ℝ) < N := by linarith
  have hδ := h.delta_pos
  have hE := rigidityErrorSize_pos (q := q) (V := V τ) hN0
  have hs0 : 0 < |s| := by rw [hs]; positivity
  have hsδ : |s| ≤ δ := by
    rw [hs]
    refine (mul_le_mul_of_nonneg_left (rigidityErrorSize_le hN0).1 (by positivity)).trans ?_
    linarith [hN.rpow_le]
  -- Normalize the displacement so its cube root fits the mass estimate.
  set k := (N : ℝ) ^ (ε / 5) with hk
  set x := (N : ℝ) ^ (-5⁻¹ : ℝ) with hx
  have hx0 : 0 < x := by positivity
  have hNx : (N : ℝ) * x ^ 5 = 1 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num [Real.rpow_neg_one, hN0.ne']
  have hC11 : 1 ≤ C ^ 11 := one_le_pow₀ hC
  have hk1 : 1 ≤ k := by linarith [hN.lt_rpow]
  set r := |s| ^ (3⁻¹ : ℝ) with hr
  have hr0 : 0 < r := by positivity
  have hr3 : r ^ 3 = |s| := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    norm_num
  obtain ⟨hq0, hq1⟩ := nonneg_and_le_one_of_mem_gapRoots hq
  have hV := h.nonneg τ
  have hprofile := pow_mul_pow_le_mass (V' := V (τ + s)) hC hk1 hx0 hq0 hV (h.nonneg _) hr0 (by
    rw [hr3, hs]
    exact rigidityErrorSize_mul_max hN0 ε q (V τ)) (by simpa using h.sub_le τ (τ + s)) hσ
  rw [hr3] at hprofile
  have hm := h.mass τ s hK hsδ
  set M := max (q + V (τ + s)) x
  have hM : 0 < M := lt_max_of_lt_right hx0
  have hM2 : M ≤ 2 * C := max_le (by linarith [h.le (τ + s)])
    ((Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)).trans (by linarith))
  set m := |μ.real (Set.Iic (τ + s)) - μ.real (Set.Iic τ)|
  -- Convert the pointwise profile bound to a lower bound on the interval mass.
  have hmass : k ^ 4 ≤ 2592 * C ^ 10 * (N * m * M) := by
    calc k ^ 4 = N * (k ^ 4 * x ^ 5) := by linear_combination -(k ^ 4) * hNx
      _ ≤ N * (2592 * C ^ 9 * (|s| * (V τ + edgeSize (|σ τ| ^ 3) |s|) * M)) := by gcongr
      _ ≤ N * (2592 * C ^ 9 * (C * m * M)) := by gcongr
      _ = _ := by ring
  have hslack : k + 2 * C < N * m * M :=
    lt_of_mul_lt_mul_left ((counting_error_lt_fourth_pow hC hN.lt_rpow).trans_le hmass)
      (by positivity)
  -- Multiplication by M clears the reciprocal in the counting bound.
  obtain ⟨c, d, hcd, g1, g2, hg, rfl⟩ := hq
  have hs' := abs_le.1 hsδ
  have h4 := hF.count c d (τ + s) hcd hg (by linarith) (by linarith)
  refine lt_of_mul_lt_mul_right ?_ hM.le
  refine lt_of_le_of_lt ?_ hslack
  have h5 := mul_le_mul_of_nonneg_right h4 hM.le
  rw [mul_assoc, inv_mul_cancel₀ hM.ne', mul_one] at h5
  linarith

/-- The bound at a point for the best gap. -/
private theorem abs_sub_le_of_sigma (h : IsRigidityData V σ μ δ C) [IsFiniteMeasure μ]
    (hF : HasCountingBound lam F V μ ε δ) (hN : IsRigidityDimension N ε δ C)
    (hq : q ∈ gapRoots μ δ τ)
    (hσ : |σ τ| ≤ C * (q + V τ))
    (hK : Set.Icc (τ - (N : ℝ) ^ ε * rigidityErrorSize N q (V τ))
      (τ + (N : ℝ) ^ ε * rigidityErrorSize N q (V τ)) ⊆ μ.support) {k : Fin N}
    (hk : (N : ℤ) - k = ⌈N * μ.real (Set.Iic τ)⌉) :
    |lam k - τ| ≤ (N : ℝ) ^ ε * rigidityErrorSize N q (V τ) := by
  have hN0 : (0 : ℝ) < N := by linarith [hN.one_le]
  have hE := rigidityErrorSize_pos (q := q) (V := V τ) hN0
  set t := (N : ℝ) ^ ε * rigidityErrorSize N q (V τ) with ht
  have ht0 : 0 < t := by positivity
  have hk' : (N : ℝ) - k = ⌈N * μ.real (Set.Iic τ)⌉ := by exact_mod_cast hk
  have k1 := Int.le_ceil (N * μ.real (Set.Iic τ))
  have k2 := Int.ceil_lt_add_one (N * μ.real (Set.Iic τ))
  rw [← hk'] at k1 k2
  have h1 := count_add_one_lt h hF hN hq hσ (s := t) (abs_of_pos ht0) (by
    rw [Set.uIcc_of_le (by linarith)]
    exact (Set.Icc_subset_Icc_left (by linarith)).trans hK)
  have h2 := count_add_one_lt h hF hN hq hσ (s := -t) (by rw [abs_neg, abs_of_pos ht0]) (by
    rw [Set.uIcc_of_ge (by linarith), ← sub_eq_add_neg]
    exact (Set.Icc_subset_Icc_right (by linarith)).trans hK)
  have m1 : μ.real (Set.Iic τ) ≤ μ.real (Set.Iic (τ + t)) :=
    measureReal_mono (Set.Iic_subset_Iic.2 (by linarith))
  have m2 : μ.real (Set.Iic (τ + -t)) ≤ μ.real (Set.Iic τ) :=
    measureReal_mono (Set.Iic_subset_Iic.2 (by linarith))
  rw [abs_of_nonneg (sub_nonneg.2 m1), mul_sub] at h1
  rw [abs_of_nonpos (sub_nonpos.2 m2), mul_neg, mul_sub] at h2
  have e1 : lam k ≤ τ + t := (hF.le_iff _ _).2 (by
    linarith [neg_abs_le (F (τ + t) - N * μ.real (Set.Iic (τ + t)))])
  have e2 : τ + -t < lam k := by
    refine not_le.1 fun hle ↦ ?_
    have := (hF.le_iff _ _).1 hle
    linarith [le_abs_self (F (τ + -t) - N * μ.real (Set.Iic (τ + -t)))]
  rw [abs_le]
  constructor <;> linarith

-- leanbrowse: supporting = the bound for one matrix
/-- The bound at a point between `α` and `β`, if the errors for some gaps are at most the distances
to `α` and `β`. -/
@[blueprint "lem:rigidity-between-ends"
  (title := /-- Rigidity inside the support, one matrix -/)
  (statement := /-- Let $V,\sigma,\mu,\delta,C$ be as in \cref{def:rigidity-data}, let $\lambda_0\ge\lambda_1\ge\dots$ satisfy \cref{def:rigidity-counting}, and let $N$ satisfy \cref{def:rigidity-dimension}. Let $[\alpha,\beta]$ be contained in the support, and suppose that $N^\varepsilon E_N(q_1,V(\tau))\le\tau-\alpha$ and $N^\varepsilon E_N(q_2,V(\tau))\le\beta-\tau$ for some $q_1,q_2\in Q(\tau)$, \cref{def:rigidity-error,def:gap-roots}. If $N-k=\lceil N\mu((-\infty,\tau])\rceil$, then $|\lambda_k-\tau|\le N^\varepsilon E_N(q,V(\tau))$ for all $q\in Q(\tau)$, and $|\lambda_k-\tau|\le\min\{\tau-\alpha,\beta-\tau\}$. -/)
  (proof := /-- The error decreases in $q$, \cref{lem:rigidity-error-antitone}, so we can replace $q$ by the maximum of $q,q_1,q_2$ and of a number $q_3\in Q(\tau)$ with $|\sigma(\tau)|\le C(q_3+V(\tau))$. Let $t=N^\varepsilon E_N(q,V(\tau))>0$, \cref{lem:rigidity-error-pos}. By \cref{lem:rigidity-error-le}, $t\le\delta$. By \cref{lem:rigidity-mass} with $x=N^{-1/5}$, the mass of each of the intervals $[\tau-t,\tau]$ and $[\tau,\tau+t]$, multiplied by $N$, is larger than the error of the counting function at $\tau\pm t$ plus $1$. So at least $N-k$ of the numbers are at most $\tau+t$ and less than $N-k$ are at most $\tau-t$. -/)
  (latexEnv := "lemma")]
theorem IsRigidityData.abs_sub_le_of_ends (h : IsRigidityData V σ μ δ C) [IsFiniteMeasure μ]
    (hF : HasCountingBound lam F V μ ε δ) (hN : IsRigidityDimension N ε δ C) {α β : ℝ}
    (hαβ : Set.Icc α β ⊆ μ.support)
    (hα : ∃ q ∈ gapRoots μ δ τ, (N : ℝ) ^ ε * rigidityErrorSize N q (V τ) ≤ τ - α)
    (hβ : ∃ q ∈ gapRoots μ δ τ, (N : ℝ) ^ ε * rigidityErrorSize N q (V τ) ≤ β - τ) {k : Fin N}
    (hk : (N : ℤ) - k = ⌈N * μ.real (Set.Iic τ)⌉) :
    (∀ q ∈ gapRoots μ δ τ, |lam k - τ| ≤ (N : ℝ) ^ ε * rigidityErrorSize N q (V τ)) ∧
      |lam k - τ| ≤ τ - α ∧ |lam k - τ| ≤ β - τ := by
  obtain ⟨q₁, hq₁, h1⟩ := hα
  obtain ⟨q₂, hq₂, h2⟩ := hβ
  have hN0 : (0 : ℝ) < N := by linarith [hN.one_le]
  have hNε : 0 < (N : ℝ) ^ ε := by positivity
  have hV := h.nonneg τ
  have hpos (q : ℝ) : 0 < (N : ℝ) ^ ε * rigidityErrorSize N q (V τ) :=
    mul_pos hNε (rigidityErrorSize_pos hN0)
  obtain ⟨c, d, hcd, g1, g2, hg, hσ⟩ := h.gap τ (hαβ ⟨by linarith [hpos q₁], by linarith [hpos q₂]⟩)
  set q₃ := min 1 (d - c) ^ (3⁻¹ : ℝ) with hq₃
  have hq₃' : q₃ ∈ gapRoots μ δ τ := ⟨c, d, hcd, g1, g2, hg, rfl⟩
  have key {q : ℝ} (hq : q ∈ gapRoots μ δ τ) :
      |lam k - τ| ≤ (N : ℝ) ^ ε * rigidityErrorSize N q (V τ) ∧
        |lam k - τ| ≤ τ - α ∧ |lam k - τ| ≤ β - τ := by
    set q' := max (max q q₃) (max q₁ q₂) with hq'
    have hmem : q' ∈ gapRoots μ δ τ :=
      max_mem_gapRoots (max_mem_gapRoots hq hq₃') (max_mem_gapRoots hq₁ hq₂)
    have hle {p : ℝ} (hp : p ≤ q') : (N : ℝ) ^ ε * rigidityErrorSize N q' (V τ) ≤
        (N : ℝ) ^ ε * rigidityErrorSize N p (V τ) :=
      mul_le_mul_of_nonneg_left (rigidityErrorSize_antitone hN0 hV hp) hNε.le
    have l0 := hle (p := q) ((le_max_left _ _).trans (le_max_left _ _))
    have l1 := hle (p := q₁) ((le_max_left _ _).trans (le_max_right _ _))
    have l2 := hle (p := q₂) ((le_max_right _ _).trans (le_max_right _ _))
    have l3 : q₃ ≤ q' := (le_max_right _ _).trans (le_max_left _ _)
    have := abs_sub_le_of_sigma h hF hN hmem
      (hσ.trans (by gcongr; exact h.one_le.trans' zero_le_one))
      ((Set.Icc_subset_Icc (by linarith) (by linarith)).trans hαβ) hk
    exact ⟨this.trans l0, by linarith, by linarith⟩
  exact ⟨fun q hq ↦ (key hq).1, (key hq₁).2⟩

/-- The error is at most the distance to an end of an interval in the support that is not close. -/
private theorem exists_le_of_far (hδ : 0 < δ) (hN : IsRigidityDimension N ε δ C) {d : ℝ}
    (hd : δ / 2 ≤ d) :
    ∃ q ∈ gapRoots μ δ τ, (N : ℝ) ^ ε * rigidityErrorSize N q (V τ) ≤ d := by
  have hN0 : (0 : ℝ) < N := by linarith [hN.one_le]
  refine ⟨0, zero_mem_gapRoots hδ.le, le_trans ?_ (hN.rpow_le.trans hd)⟩
  exact mul_le_mul_of_nonneg_left (rigidityErrorSize_le hN0).1 (by positivity)

/-- At the distance `edgeMargin` from an edge the error is at most the distance to the edge. -/
private theorem exists_le_of_edgeMargin (h : IsRigidityData V σ μ δ C)
    (hN : IsRigidityDimension N ε δ C) {γ : ℝ}
    (hε : 0 ≤ ε) (hεγ : ε ≤ γ) (hγ : 2 * C ^ 9 * ((N : ℝ) ^ ε) ^ 7 ≤ ((N : ℝ) ^ γ) ^ 9)
    {e s ℓ c d : ℝ}
    (hK : Set.uIcc e (e + s) ⊆ μ.support) (hv : V e = 0) (hcd : c ≤ e ∧ e ≤ d)
    (hg : ∀ r ∈ Set.Ioo c d, r ∉ μ.support) (hσ : |σ e| ≤ C * min 1 (d - c) ^ (3⁻¹ : ℝ))
    (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ d - c) (hs : edgeMargin N γ ℓ ≤ |s|) :
    ∃ q ∈ gapRoots μ δ (e + s), (N : ℝ) ^ ε * rigidityErrorSize N q (V (e + s)) ≤ |s| := by
  rcases le_or_gt (δ / 2) |s| with h1 | h1
  · exact exists_le_of_far h.delta_pos hN h1
  have hs' := abs_lt.1 h1
  have hδ := h.delta_pos
  exact ⟨_, ⟨c, d, hcd.1.trans hcd.2, by linarith, by linarith, hg, rfl⟩,
    rigidityErrorSize_le_of_edgeMargin h.one_le hN.one_le hε hεγ hγ (h.nonneg _) hσ
      (h.edge e s hK hv (by linarith)) hℓ hℓ' hs⟩

-- leanbrowse: supporting = the error below a gap
/-- The error at a point below the lower end of a gap. -/
@[blueprint "lem:rigidity-error-right"
  (title := /-- The error below a gap -/)
  (statement := /-- Let $V,\sigma,\mu,\delta,C$ be as in \cref{def:rigidity-data}, and let $N$ satisfy \cref{def:rigidity-dimension}. Let $0\le\varepsilon\le\gamma$ with $2C^9N^{7\varepsilon}\le N^{9\gamma}$. Let $[\tau,\beta]$ be contained in the support and let $(\beta,b)$, $\beta<b$, not meet the support. If $\beta-\tau\ge\varepsilon_N(\gamma,b-\beta)$, \cref{def:edge-margin}, then $N^\varepsilon E_N(q,V(\tau))\le\beta-\tau$ for some $q\in Q(\tau)$, \cref{def:rigidity-error,def:gap-roots}. -/)
  (proof := /-- If $\beta-\tau\ge\frac\delta2$, take $q=0$, \cref{lem:rigidity-error-le}. Otherwise apply \cref{lem:rigidity-error-edge} to the longer interval in \cref{def:rigidity-data}. -/)
  (latexEnv := "lemma")]
theorem IsRigidityData.exists_le_of_right (h : IsRigidityData V σ μ δ C)
    (hN : IsRigidityDimension N ε δ C) {γ : ℝ}
    (hε : 0 ≤ ε) (hεγ : ε ≤ γ) (hγ : 2 * C ^ 9 * ((N : ℝ) ^ ε) ^ 7 ≤ ((N : ℝ) ^ γ) ^ 9) {β b : ℝ}
    (hK : Set.Icc τ β ⊆ μ.support) (hb : β < b) (hg : ∀ r ∈ Set.Ioo β b, r ∉ μ.support)
    (hs : edgeMargin N γ (b - β) ≤ β - τ) :
    ∃ q ∈ gapRoots μ δ τ, (N : ℝ) ^ ε * rigidityErrorSize N q (V τ) ≤ β - τ := by
  have hN0 : (0 : ℝ) < N := by linarith [hN.one_le]
  have h0 := (edgeMargin_pos (γ := γ) hN0 (sub_pos.2 hb)).trans_le hs
  obtain ⟨hv, b', hb', hg', hσ⟩ := h.right β b (hK (Set.right_mem_Icc.2 (by linarith))) hb hg
  have := exists_le_of_edgeMargin h hN hε hεγ hγ (e := β) (s := τ - β) (by
    rwa [add_sub_cancel, Set.uIcc_of_ge (by linarith)]) hv ⟨le_rfl, by linarith⟩ hg' hσ
      (sub_pos.2 hb)
    (by linarith) (by rwa [abs_sub_comm, abs_of_pos h0])
  rwa [add_sub_cancel, abs_sub_comm, abs_of_pos h0] at this

-- leanbrowse: supporting = the error above a gap
/-- The error at a point above the upper end of a gap. -/
@[blueprint "lem:rigidity-error-left"
  (title := /-- The error above a gap -/)
  (statement := /-- Let $V,\sigma,\mu,\delta,C$ be as in \cref{def:rigidity-data}, and let $N$ satisfy \cref{def:rigidity-dimension}. Let $0\le\varepsilon\le\gamma$ with $2C^9N^{7\varepsilon}\le N^{9\gamma}$. Let $[\alpha,\tau]$ be contained in the support and let $(a,\alpha)$, $a<\alpha$, not meet the support. If $\tau-\alpha\ge\varepsilon_N(\gamma,\alpha-a)$, \cref{def:edge-margin}, then $N^\varepsilon E_N(q,V(\tau))\le\tau-\alpha$ for some $q\in Q(\tau)$, \cref{def:rigidity-error,def:gap-roots}. -/)
  (proof := /-- If $\tau-\alpha\ge\frac\delta2$, take $q=0$, \cref{lem:rigidity-error-le}. Otherwise apply \cref{lem:rigidity-error-edge} to the longer interval in \cref{def:rigidity-data}. -/)
  (latexEnv := "lemma")]
theorem IsRigidityData.exists_le_of_left (h : IsRigidityData V σ μ δ C)
    (hN : IsRigidityDimension N ε δ C) {γ : ℝ}
    (hε : 0 ≤ ε) (hεγ : ε ≤ γ) (hγ : 2 * C ^ 9 * ((N : ℝ) ^ ε) ^ 7 ≤ ((N : ℝ) ^ γ) ^ 9) {α a : ℝ}
    (hK : Set.Icc α τ ⊆ μ.support) (ha : a < α) (hg : ∀ r ∈ Set.Ioo a α, r ∉ μ.support)
    (hs : edgeMargin N γ (α - a) ≤ τ - α) :
    ∃ q ∈ gapRoots μ δ τ, (N : ℝ) ^ ε * rigidityErrorSize N q (V τ) ≤ τ - α := by
  have hN0 : (0 : ℝ) < N := by linarith [hN.one_le]
  have h0 := (edgeMargin_pos (γ := γ) hN0 (sub_pos.2 ha)).trans_le hs
  obtain ⟨hv, b', hb', hg', hσ⟩ := h.left α a (hK (Set.left_mem_Icc.2 (by linarith))) ha hg
  have := exists_le_of_edgeMargin h hN hε hεγ hγ (e := α) (s := τ - α) (by
    rwa [add_sub_cancel, Set.uIcc_of_le (by linarith)]) hv ⟨by linarith, le_rfl⟩ hg' hσ
      (sub_pos.2 ha)
    (by linarith) (by rwa [abs_of_pos h0])
  rwa [add_sub_cancel, abs_of_pos h0] at this

/-- The support contains an interval of length `δ` below the lower end of a gap. -/
private theorem Icc_sub_subset (h : IsRigidityData V σ μ δ C) {e b : ℝ} (he : e ∈ μ.support)
    (hb : e < b) (hg : ∀ r ∈ Set.Ioo e b, r ∉ μ.support) : Set.Icc (e - δ) e ⊆ μ.support := by
  obtain ⟨c, hc, hK⟩ := h.long e he
  have : c + δ ≤ e := by
    by_contra! hlt
    have h1 := lt_min hb hlt
    have h2 := min_le_left b (c + δ)
    have h3 := min_le_right b (c + δ)
    exact hg ((e + min b (c + δ)) / 2) ⟨by linarith, by linarith⟩
      (hK ⟨by linarith [hc.1], by linarith⟩)
  exact (Set.Icc_subset_Icc (by linarith) hc.2).trans hK

/-- The support contains an interval of length `δ` above the upper end of a gap. -/
private theorem Icc_add_subset (h : IsRigidityData V σ μ δ C) {e b : ℝ} (he : e ∈ μ.support)
    (hb : b < e) (hg : ∀ r ∈ Set.Ioo b e, r ∉ μ.support) : Set.Icc e (e + δ) ⊆ μ.support := by
  obtain ⟨c, hc, hK⟩ := h.long e he
  have : e ≤ c := by
    by_contra! hlt
    have h1 := max_lt hb hlt
    have h2 := le_max_left b c
    have h3 := le_max_right b c
    exact hg ((e + max b c) / 2) ⟨by linarith, by linarith⟩ (hK ⟨by linarith, by linarith [hc.2]⟩)
  exact (Set.Icc_subset_Icc hc.1 (by linarith)).trans hK

/-- The labels decrease in the point. -/
private theorem label_le [IsFiniteMeasure μ] {x y : ℝ} (hxy : x ≤ y) {j k : Fin N}
    (hj : (N : ℤ) - j = ⌈(N : ℝ) * μ.real (Set.Iic x)⌉)
    (hk : (N : ℤ) - k = ⌈(N : ℝ) * μ.real (Set.Iic y)⌉) : k ≤ j := by
  have h1 : ⌈(N : ℝ) * μ.real (Set.Iic x)⌉ ≤ ⌈(N : ℝ) * μ.real (Set.Iic y)⌉ :=
    Int.ceil_mono (mul_le_mul_of_nonneg_left (measureReal_mono (Set.Iic_subset_Iic.2 hxy))
      (Nat.cast_nonneg _))
  exact Fin.le_def.2 (by omega)

/-- The bound below the lower end of a gap. -/
private theorem abs_sub_le_of_right (h : IsRigidityData V σ μ δ C) [IsFiniteMeasure μ]
    (hF : HasCountingBound lam F V μ ε δ) (hN : IsRigidityDimension N ε δ C) {γ : ℝ}
    (hε : 0 ≤ ε) (hεγ : ε ≤ γ) (hγ : 2 * C ^ 9 * ((N : ℝ) ^ ε) ^ 7 ≤ ((N : ℝ) ^ γ) ^ 9) {e b : ℝ}
    (he : e ∈ μ.support) (hb : e < b) (hg : ∀ r ∈ Set.Ioo e b, r ∉ μ.support)
    (h1 : e - δ / 2 ≤ τ) (h2 : edgeMargin N γ (b - e) ≤ e - τ) {k : Fin N}
    (hk : (N : ℤ) - k = ⌈N * μ.real (Set.Iic τ)⌉) :
    (∀ q ∈ gapRoots μ δ τ, |lam k - τ| ≤ (N : ℝ) ^ ε * rigidityErrorSize N q (V τ)) ∧
      |lam k - τ| ≤ e - τ := by
  have hK := Icc_sub_subset h he hb hg
  have hδ := h.delta_pos
  have := IsRigidityData.abs_sub_le_of_ends h hF hN hK (exists_le_of_far hδ hN (by linarith))
    (h.exists_le_of_right hN hε hεγ hγ
      ((Set.Icc_subset_Icc_left (by linarith)).trans hK) hb hg h2) hk
  exact ⟨this.1, this.2.2⟩

/-- The bound above the upper end of a gap. -/
private theorem abs_sub_le_of_left (h : IsRigidityData V σ μ δ C) [IsFiniteMeasure μ]
    (hF : HasCountingBound lam F V μ ε δ) (hN : IsRigidityDimension N ε δ C) {γ : ℝ}
    (hε : 0 ≤ ε) (hεγ : ε ≤ γ) (hγ : 2 * C ^ 9 * ((N : ℝ) ^ ε) ^ 7 ≤ ((N : ℝ) ^ γ) ^ 9) {e b : ℝ}
    (he : e ∈ μ.support) (hb : b < e) (hg : ∀ r ∈ Set.Ioo b e, r ∉ μ.support)
    (h1 : τ ≤ e + δ / 2) (h2 : edgeMargin N γ (e - b) ≤ τ - e) {k : Fin N}
    (hk : (N : ℤ) - k = ⌈N * μ.real (Set.Iic τ)⌉) :
    (∀ q ∈ gapRoots μ δ τ, |lam k - τ| ≤ (N : ℝ) ^ ε * rigidityErrorSize N q (V τ)) ∧
      |lam k - τ| ≤ τ - e := by
  have hK := Icc_add_subset h he hb hg
  have hδ := h.delta_pos
  have := IsRigidityData.abs_sub_le_of_ends h hF hN hK
    (h.exists_le_of_left hN hε hεγ hγ ((Set.Icc_subset_Icc_right (by linarith)).trans hK) hb hg h2)
    (exists_le_of_far hδ hN (by linarith)) hk
  exact ⟨this.1, this.2.1⟩

-- leanbrowse: supporting = the bound near a gap for one matrix
/-- The bounds near a gap, for one matrix. -/
@[blueprint "lem:rigidity-internal-edge-matrix"
  (title := /-- Rigidity near an internal gap, one matrix -/)
  (statement := /-- Let $V,\sigma,\mu,\delta,C$ be as in \cref{def:rigidity-data}, let $\lambda_0\ge\lambda_1\ge\dots$ satisfy \cref{def:rigidity-counting}, and let $N$ satisfy \cref{def:rigidity-dimension}. Let $0\le\varepsilon\le\gamma$ with $2C^9N^{7\varepsilon}\le N^{9\gamma}$. Suppose that $\mu$ is a probability measure. Let $a<b$ be points of the support such that $(a,b)$ does not meet the support, and let $m=\varepsilon_N(\gamma,b-a)$, \cref{def:edge-margin}. Suppose that $m\le\frac\delta2$. If $a-m<\tau<b+m$ and $N-k=\lceil N\mu((-\infty,\tau])\rceil$, then $a-2m\le\lambda_k\le b+2m$. -/)
  (proof := /-- The support contains intervals of length $\delta$ below $a$ and above $b$, so $a-m$ and $b+m$ are in the support. The labels $i$ and $j$ that belong to $a-m$ and $b+m$ exist, \cref{lem:label-above-support-point}, where $m>0$ by \cref{lem:edge-margin-pos}. By \cref{lem:rigidity-between-ends,lem:rigidity-error-right,lem:rigidity-error-left}, $|\lambda_i-(a-m)|\le m$ and $|\lambda_j-(b+m)|\le m$. Since $j\le k\le i$, the numbers are ordered as claimed. -/)
  (latexEnv := "lemma")]
theorem IsRigidityData.mem_Icc_of_internal_edge (h : IsRigidityData V σ μ δ C)
    [IsProbabilityMeasure μ]
    (hF : HasCountingBound lam F V μ ε δ) (hN : IsRigidityDimension N ε δ C) {γ : ℝ}
    (hε : 0 ≤ ε) (hεγ : ε ≤ γ) (hγ : 2 * C ^ 9 * ((N : ℝ) ^ ε) ^ 7 ≤ ((N : ℝ) ^ γ) ^ 9)
    {a b : ℝ} (hmδ : edgeMargin N γ (b - a) ≤ δ / 2) (ha : a ∈ μ.support)
    (hb : b ∈ μ.support) (hab : a < b) (hg : ∀ r ∈ Set.Ioo a b, r ∉ μ.support)
    (h1 : a - edgeMargin N γ (b - a) < τ) (h2 : τ < b + edgeMargin N γ (b - a)) {k : Fin N}
    (hk : (N : ℤ) - k = ⌈N * μ.real (Set.Iic τ)⌉) :
    lam k ∈ Set.Icc (a - 2 * edgeMargin N γ (b - a)) (b + 2 * edgeMargin N γ (b - a)) := by
  have hN0 : (0 : ℝ) < N := by linarith [hN.one_le]
  have hδ := h.delta_pos
  have hm := edgeMargin_pos (γ := γ) hN0 (sub_pos.2 hab)
  set m := edgeMargin N γ (b - a)
  have hNpos : 0 < N := by exact_mod_cast hN0
  have hKa := Icc_sub_subset h ha hab hg
  have hKb := Icc_add_subset h hb hab hg
  obtain ⟨i, hi⟩ := exists_label_of_mem_support hNpos (hKa ⟨le_rfl, by linarith⟩)
    (show a - δ < a - m by linarith)
  obtain ⟨j, hj⟩ := exists_label_of_mem_support hNpos hb (show b < b + m by linarith)
  have h3 := (abs_sub_le_of_right h hF hN hε hεγ hγ ha hab hg (τ := a - m) (by linarith)
    (by linarith) hi).2
  have h4 := (abs_sub_le_of_left h hF hN hε hεγ hγ hb hab hg (τ := b + m) (by linarith)
    (by linarith) hj).2
  have h5 := hF.antitone (label_le h1.le hi hk)
  have h6 := hF.antitone (label_le h2.le hk hj)
  have h7 := (abs_le.1 h3).1
  have h8 := (abs_le.1 h4).2
  exact ⟨by linarith, by linarith⟩

/-- The margin `N ^ (γ - 2 / 3)` at an extreme edge. -/
private theorem extremeMargin_bounds (hN : IsRigidityDimension N ε δ C) {γ : ℝ} (hγ : 0 ≤ γ)
    (hNγ : (N : ℝ) ^ γ * (N : ℝ) ^ (-(3 / 5) : ℝ) ≤ δ / 2) :
    0 < (N : ℝ) ^ γ * (N : ℝ) ^ (-(2 / 3) : ℝ) ∧
      (N : ℝ) ^ (-(2 / 3) : ℝ) ≤ (N : ℝ) ^ γ * (N : ℝ) ^ (-(2 / 3) : ℝ) ∧
      (N : ℝ) ^ γ * (N : ℝ) ^ (-(2 / 3) : ℝ) ≤ δ / 2 := by
  have hN0 : (0 : ℝ) < N := by linarith [hN.one_le]
  exact ⟨by positivity, le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hN.one_le hγ),
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN.one_le (by norm_num))
      (by positivity)).trans hNγ⟩

/-- The error at a point `τ` of the support whose distance to an edge `e` is at least `N ^ (-2 / 3)`, if
the gap at `e` is long. The point can be on either side of `e`. -/
private theorem rpow_mul_rigidityErrorSize_one_le (h : IsRigidityData V σ μ δ C)
    (hN : IsRigidityDimension N ε δ C) {γ e ℓ : ℝ} (hεγ : ε ≤ γ) (hv : V e = 0) (hℓ : 0 ≤ ℓ)
    (hσ : |σ e| ≤ C * min 1 ℓ ^ (3⁻¹ : ℝ)) (hK : Set.uIcc e τ ⊆ μ.support)
    (h1 : (N : ℝ) ^ (-(2 / 3) : ℝ) ≤ |τ - e|) (h2 : |τ - e| ≤ δ) :
    (N : ℝ) ^ ε * rigidityErrorSize N 1 (V τ) ≤
      2 * C ^ 2 * ((N : ℝ) ^ γ * (N : ℝ) ^ (-(2 / 3) : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by linarith [hN.one_le]
  have h3 := h.edge e (τ - e) (by rwa [add_sub_cancel]) hv h2
  rw [add_sub_cancel] at h3
  have h4 := rigidityErrorSize_one_le_of_edgeSize_le hN0 h.one_le (h.nonneg τ) (σ := σ e) (hσ.trans
    (mul_le_of_le_one_right (by linarith [h.one_le]) (Real.rpow_le_one
      (le_min zero_le_one hℓ) (min_le_left _ _) (by norm_num)))) h1
    (h2.trans h.delta_le_one) h3
  calc _ ≤ (N : ℝ) ^ γ * (2 * C ^ 2 * (N : ℝ) ^ (-(2 / 3) : ℝ)) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN.one_le hεγ) h4
          (rigidityErrorSize_pos hN0).le (by positivity)
    _ = _ := by ring

-- leanbrowse: supporting = the bound at an extreme edge for one matrix
/-- The bound at the upper end of the support, for one matrix. -/
@[blueprint "lem:rigidity-right-edge-matrix"
  (title := /-- Rigidity at the right edge, one matrix -/)
  (statement := /-- Let $V,\sigma,\mu,\delta,C$ be as in \cref{def:rigidity-data}, let $\lambda_0\ge\lambda_1\ge\dots$ satisfy \cref{def:rigidity-counting}, and let $N$ satisfy \cref{def:rigidity-dimension}. Let $0\le\varepsilon\le\gamma$ with $2C^9N^{7\varepsilon}\le N^{9\gamma}$. Suppose that $\mu$ is a probability measure and $N^{\gamma-3/5}\le\frac\delta2$. Let $e$ be the largest point of the support, $m=N^{\gamma-2/3}$, and suppose that $\lambda_l\le e+m$ for all $l$. If $e-\frac\delta2\le\tau\le e$ and $N-k=\lceil N\mu((-\infty,\tau])\rceil$, then $|\lambda_k-\tau|\le2C^2m$. -/)
  (proof := /-- By \cref{lem:edge-margin-one}, $m=\varepsilon_N(\gamma,1)$. If $|\tau-e|\ge m$, then \cref{lem:rigidity-between-ends,lem:rigidity-error-right} give $|\lambda_k-\tau|\le N^\varepsilon E_N(1,V(\tau))$, and \cref{lem:rigidity-error-long-gap} applies. Otherwise let $i$ be the label that belongs to $e-m$, \cref{lem:label-above-support-point}. By the same lemmas and monotonicity, $\lambda_k\ge\lambda_i\ge e-2m$. The other bound is an assumption. -/)
  (latexEnv := "lemma")]
theorem IsRigidityData.abs_sub_le_of_isGreatest (h : IsRigidityData V σ μ δ C)
    [IsProbabilityMeasure μ]
    (hF : HasCountingBound lam F V μ ε δ) (hN : IsRigidityDimension N ε δ C) {γ : ℝ}
    (hε : 0 ≤ ε) (hεγ : ε ≤ γ) (hγ : 2 * C ^ 9 * ((N : ℝ) ^ ε) ^ 7 ≤ ((N : ℝ) ^ γ) ^ 9)
    (hNγ : (N : ℝ) ^ γ * (N : ℝ) ^ (-(3 / 5) : ℝ) ≤ δ / 2) {e : ℝ} (he : IsGreatest μ.support e)
    (hlam : ∀ k, lam k ≤ e + (N : ℝ) ^ γ * (N : ℝ) ^ (-(2 / 3) : ℝ)) (h1 : e - δ / 2 ≤ τ)
    (h2 : τ ≤ e)
    {k : Fin N} (hk : (N : ℤ) - k = ⌈N * μ.real (Set.Iic τ)⌉) :
    |lam k - τ| ≤ 2 * C ^ 2 * ((N : ℝ) ^ γ * (N : ℝ) ^ (-(2 / 3) : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by linarith [hN.one_le]
  have hδ := h.delta_pos
  have hg : ∀ r ∈ Set.Ioo e (e + 1), r ∉ μ.support := fun r hr hrK ↦ (he.2 hrK).not_gt hr.1
  have hem := edgeMargin_one (γ := γ) hN.one_le
  obtain ⟨hm0, hm1, hmδ⟩ := extremeMargin_bounds hN (hε.trans hεγ) hNγ
  have h7 := mul_le_mul_of_nonneg_right (one_le_pow₀ h.one_le : 1 ≤ C ^ 2) hm0.le
  set m := (N : ℝ) ^ γ * (N : ℝ) ^ (-(2 / 3) : ℝ) with hm
  have hKe := Icc_sub_subset h he.1 (lt_add_one e) hg
  rcases le_or_gt m (e - τ) with h3 | h3
  · have habs : |τ - e| = e - τ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    obtain ⟨hv, b', hb', -, hσ⟩ := h.right e (e + 1) he.1 (lt_add_one e) hg
    refine ((abs_sub_le_of_right h hF hN hε hεγ hγ he.1 (lt_add_one e) hg h1
      (by rwa [add_sub_cancel_left, hem]) hk).1 1
      ⟨e, e + 1, by linarith, by linarith, by linarith, hg, by norm_num⟩).trans ?_
    refine rpow_mul_rigidityErrorSize_one_le h hN hεγ hv (by linarith) hσ ?_
      (by rw [habs]; exact hm1.trans h3) (by rw [habs]; linarith)
    rw [Set.uIcc_of_ge h2]
    exact (Set.Icc_subset_Icc_left (by linarith)).trans hKe
  · obtain ⟨i, hi⟩ := exists_label_of_mem_support (by exact_mod_cast hN0)
      (hKe ⟨le_rfl, by linarith⟩) (show e - δ < e - m by linarith)
    have h4 := (abs_le.1 (abs_sub_le_of_right h hF hN hε hεγ hγ he.1 (lt_add_one e) hg (τ := e - m)
      (by linarith) (by rw [add_sub_cancel_left, hem]; linarith) hi).2).1
    have h5 := hF.antitone (label_le (by linarith) hi hk)
    have h6 := hlam k
    rw [abs_le]
    constructor <;> linarith

-- leanbrowse: supporting = the bound at an extreme edge for one matrix
/-- The bound at the lower end of the support, for one matrix. -/
@[blueprint "lem:rigidity-left-edge-matrix"
  (title := /-- Rigidity at the left edge, one matrix -/)
  (statement := /-- Let $V,\sigma,\mu,\delta,C$ be as in \cref{def:rigidity-data}, let $\lambda_0\ge\lambda_1\ge\dots$ satisfy \cref{def:rigidity-counting}, and let $N$ satisfy \cref{def:rigidity-dimension}. Let $0\le\varepsilon\le\gamma$ with $2C^9N^{7\varepsilon}\le N^{9\gamma}$. Suppose that $\mu$ is a probability measure and $N^{\gamma-3/5}\le\frac\delta2$. Let $e$ be the smallest point of the support, $m=N^{\gamma-2/3}$, and suppose that $\lambda_l\ge e-m$ for all $l$. If $e\le\tau\le e+\frac\delta2$ and $N-k=\lceil N\mu((-\infty,\tau])\rceil$, then $|\lambda_k-\tau|\le2C^2m$. -/)
  (proof := /-- By \cref{lem:edge-margin-one}, $m=\varepsilon_N(\gamma,1)$. If $|\tau-e|\ge m$, then \cref{lem:rigidity-between-ends,lem:rigidity-error-left} give $|\lambda_k-\tau|\le N^\varepsilon E_N(1,V(\tau))$, and \cref{lem:rigidity-error-long-gap} applies. Otherwise let $i$ be the label that belongs to $e+m$, \cref{lem:label-above-support-point}. By the same lemmas and monotonicity, $\lambda_k\le\lambda_i\le e+2m$. The other bound is an assumption. -/)
  (latexEnv := "lemma")]
theorem IsRigidityData.abs_sub_le_of_isLeast (h : IsRigidityData V σ μ δ C) [IsProbabilityMeasure μ]
    (hF : HasCountingBound lam F V μ ε δ) (hN : IsRigidityDimension N ε δ C) {γ : ℝ}
    (hε : 0 ≤ ε) (hεγ : ε ≤ γ) (hγ : 2 * C ^ 9 * ((N : ℝ) ^ ε) ^ 7 ≤ ((N : ℝ) ^ γ) ^ 9)
    (hNγ : (N : ℝ) ^ γ * (N : ℝ) ^ (-(3 / 5) : ℝ) ≤ δ / 2) {e : ℝ} (he : IsLeast μ.support e)
    (hlam : ∀ k, e - (N : ℝ) ^ γ * (N : ℝ) ^ (-(2 / 3) : ℝ) ≤ lam k) (h1 : e ≤ τ)
    (h2 : τ ≤ e + δ / 2)
    {k : Fin N} (hk : (N : ℤ) - k = ⌈N * μ.real (Set.Iic τ)⌉) :
    |lam k - τ| ≤ 2 * C ^ 2 * ((N : ℝ) ^ γ * (N : ℝ) ^ (-(2 / 3) : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by linarith [hN.one_le]
  have hδ := h.delta_pos
  have hg : ∀ r ∈ Set.Ioo (e - 1) e, r ∉ μ.support := fun r hr hrK ↦ (he.2 hrK).not_gt hr.2
  have hem := edgeMargin_one (γ := γ) hN.one_le
  obtain ⟨hm0, hm1, hmδ⟩ := extremeMargin_bounds hN (hε.trans hεγ) hNγ
  have h7 := mul_le_mul_of_nonneg_right (one_le_pow₀ h.one_le : 1 ≤ C ^ 2) hm0.le
  set m := (N : ℝ) ^ γ * (N : ℝ) ^ (-(2 / 3) : ℝ) with hm
  have hKe := Icc_add_subset h he.1 (sub_one_lt e) hg
  rcases le_or_gt m (τ - e) with h3 | h3
  · have habs : |τ - e| = τ - e := abs_of_nonneg (by linarith)
    obtain ⟨hv, b', hb', -, hσ⟩ := h.left e (e - 1) he.1 (sub_one_lt e) hg
    refine ((abs_sub_le_of_left h hF hN hε hεγ hγ he.1 (sub_one_lt e) hg h2
      (by rwa [sub_sub_cancel, hem]) hk).1 1
      ⟨e - 1, e, by linarith, by linarith, by linarith, hg, by norm_num⟩).trans ?_
    refine rpow_mul_rigidityErrorSize_one_le h hN hεγ hv (by linarith) hσ ?_
      (by rw [habs]; exact hm1.trans h3) (by rw [habs]; linarith)
    rw [Set.uIcc_of_le h1]
    exact (Set.Icc_subset_Icc_right (by linarith)).trans hKe
  · obtain ⟨i, hi⟩ := exists_label_of_mem_support (by exact_mod_cast hN0) he.1
      (show e < e + m by linarith)
    have h4 := (abs_le.1 (abs_sub_le_of_left h hF hN hε hεγ hγ he.1 (sub_one_lt e) hg (τ := e + m)
      (by linarith) (by rw [sub_sub_cancel, hem]; linarith) hi).2).2
    have h5 := hF.antitone (label_le (by linarith) hk hi)
    have h6 := hlam k
    rw [abs_le]
    constructor <;> linarith

end RandomMatrix

end

end

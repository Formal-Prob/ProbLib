/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.MatrixStability
public import ProbLib.QVE.RightEdge.Defs

import Architect

/-!
# The transverse estimate at the right edge

The residual of the linearised equation bounds the part of a vector left after
subtracting its mean times the normalized null vector. This remainder has mean zero,
so we can subtract the common entry floor to obtain a contraction in a weighted norm.

## Main statements

* `RandomMatrix.exists_forall_norm_sub_weight_mul_mean_le` bounds the mean-zero remainder.

## Tags

quadratic vector equation, right edge, variance matrix
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter Topology

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  {s : Matrix n n ℝ} {C p e Φ : ℝ}

omit [DecidableEq n] in
/-- The weights can be chosen to have mean one. -/
-- leanbrowse: supporting = normalization
@[blueprint "lem:edge-weight-normalization"
  (title := /-- Normalizing the weights -/)
  (statement := /-- For a nonempty matrix satisfying \cref{def:edge-bound} one may require $\sum h_i=N$. -/)
  (proof := /-- Multiply the weights of \cref{def:right-edge-certificate} by $N/\sum h_i$. -/)
  (latexEnv := "lemma")]
theorem EdgeBound.normalized (hb : EdgeBound s e Φ) :
    ∃ c : EdgeCertificate s e, (∀ i, c.u i ≤ Φ) ∧ ∑ i, c.h i = (Fintype.card n : ℝ) := by
  obtain ⟨c, hc⟩ := hb
  have hpos := sum_pos (s := univ) (fun i _ ↦ c.weight_pos i) univ_nonempty
  let a := (Fintype.card n : ℝ) / ∑ i, c.h i
  have ha : 0 < a := by unfold a; positivity
  refine ⟨⟨c.u, fun i ↦ a * c.h i, c.pos, fun i ↦ mul_pos ha (c.weight_pos i),
    c.equation, fun i ↦ ?_⟩, hc, ?_⟩
  · simp_rw [mul_left_comm (s i _) a, ← mul_sum, c.linear, mul_div_assoc]
  · exact (mul_sum ..).symm.trans (div_mul_cancel₀ _ hpos.ne')

/-- The normalized weights divided by the squared solution lie between the entry bounds. -/
-- leanbrowse: supporting = entry bounds
@[blueprint "lem:edge-weight-bounds"
  (title := /-- Weight bounds -/)
  (statement := /-- For \cref{def:variance-profile} with $L=1$ and a certificate of \cref{def:right-edge-certificate} with $\sum h_i=N>0$, $p\le h_i/u_i^2\le C$. -/)
  (proof := /-- Bound the entries in the linear equation. -/)
  (latexEnv := "lemma")]
theorem EdgeCertificate.weight_bounds (c : EdgeCertificate s e) (hs : IsVarianceProfile s C p 1)
    (hn : ∑ i, c.h i = (Fintype.card n : ℝ)) (i : n) :
    p ≤ c.h i / c.u i ^ 2 ∧ c.h i / c.u i ^ 2 ≤ C := by
  have hl : ∀ i j, p / Fintype.card n ≤ s i j := by
    simpa using hs.isUniformlyPrimitive.div_card_le_pow
  have eq (a : ℝ) : ∑ j, a / Fintype.card n * c.h j = a := by
    rw [← mul_sum, hn, div_mul_cancel₀ _ (by positivity)]
  rw [← c.linear]
  exact ⟨(eq p).symm.trans_le (sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (hl i j) (c.weight_pos j).le),
    (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hs.isFlat i j)
      (c.weight_pos j).le).trans_eq (eq C)⟩

/-- The residual controls a zero-mean vector in the weighted maximum norm. -/
@[blueprint "lem:edge-weighted-maximum"
  (title := /-- Maximum principle -/)
  (statement := /-- For a nonempty matrix of \cref{def:variance-profile} with $L=1$ and certificate of \cref{def:right-edge-certificate} with $\sum h_i=N$, if $\sum g_i=0$ and $|g_i/u_i^2-(Sg)_i|\le D$, then $|g_i|\le(D/p)h_i$. -/)
  (proof := /-- At a maximum of $|g_i|/h_i$ subtract $p/N$ from each entry. The linear equation loses exactly $p$. -/)
  (latexEnv := "lemma")]
private theorem weighted_maximum (hs : IsVarianceProfile s C p 1) (c : EdgeCertificate s e)
    (hn : ∑ i, c.h i = (Fintype.card n : ℝ)) (g : n → ℂ) (hg : ∑ i, g i = 0)
    {D : ℝ} (hd : ∀ i, ‖g i / (c.u i : ℂ) ^ 2 - ∑ j, (s i j : ℂ) * g j‖ ≤ D)
    (k : n) : ‖g k‖ ≤ D / p * c.h k := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun j ↦ ‖g j‖ / c.h j) univ_nonempty
  let M := ‖g i‖ / c.h i
  have hM (j) : ‖g j‖ ≤ M * c.h j := (div_le_iff₀ (c.weight_pos j)).1 (hi j (mem_univ _))
  let a := p / (Fintype.card n : ℝ)
  have ha (j) : a ≤ s i j := by simpa [a] using hs.isUniformlyPrimitive.div_card_le_pow i j
  have hrow : ‖∑ j, (s i j : ℂ) * g j‖ ≤ M * (c.h i / c.u i ^ 2 - p) := by
    have hsub : ∑ j, (s i j : ℂ) * g j = ∑ j, ((s i j - a : ℝ) : ℂ) * g j := by
      simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← mul_sum, hg, mul_zero, sub_zero]
    have heq : ∑ j, a * c.h j = p := by
      rw [← mul_sum, hn, div_mul_cancel₀ _ (by positivity)]
    rw [hsub, ← c.linear, ← heq, ← sum_sub_distrib, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 (ha j)), ← sub_mul,
      mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (hM j) (sub_nonneg.2 (ha j))
  have h := (norm_le_norm_add_norm_sub' (g i / (c.u i : ℂ) ^ 2) (∑ j, (s i j : ℂ) * g j)).trans
    (add_le_add hrow (hd i))
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (c.pos i).le,
    show ‖g i‖ = M * c.h i from (div_mul_cancel₀ _ (c.weight_pos i).ne').symm, mul_div_assoc] at h
  exact (hM k).trans (mul_le_mul_of_nonneg_right
    ((le_div_iff₀ hs.isUniformlyPrimitive.pos).2 (by linarith)) (c.weight_pos k).le)

/-- The residual controls the difference from the null vector with the same mean. -/
@[blueprint "thm:edge-transverse"
  (title := /-- Transverse estimate -/)
  (statement := /-- Fix $C,p,\Phi$ with $p>0$. For nonempty matrices of \cref{def:variance-profile} with $L=1$ and certificates of \cref{def:right-edge-certificate} with $u_i\le\Phi,\sum h_i=N$, $|f_i/u_i^2-(Sf)_i|\le D$ implies $|f_i-h_i\langle f\rangle|\le KD$ for complex $f$, uniformly with $K\ge1$. -/)
  (proof := /-- Subtract $h\langle f\rangle$ and use \cref{lem:edge-weighted-maximum,lem:edge-weight-bounds}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_sub_weight_mul_mean_le.{u} (C p Φ : ℝ) (hp : 0 < p) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
      {s : Matrix n n ℝ} {e : ℝ}, IsVarianceProfile s C p 1 → ∀ c : EdgeCertificate s e,
      (∀ i, c.u i ≤ Φ) → (∑ i, c.h i) = (Fintype.card n : ℝ) →
      ∀ (f : n → ℂ) (D : ℝ),
      (∀ i, ‖f i / (c.u i : ℂ) ^ 2 - ∑ j, (s i j : ℂ) * f j‖ ≤ D) →
      ∀ i, ‖f i - (c.h i : ℂ) * ((Fintype.card n : ℂ)⁻¹ * ∑ j, f j)‖ ≤ K * D := by
  refine ⟨max 1 (|C| * Φ ^ 2 / p), le_max_left _ _, ?_⟩
  intro n _ _ _ s e hs c hc hn f D hd i
  let a := (Fintype.card n : ℂ)⁻¹ * ∑ j, f j
  let g := fun j ↦ f j - (c.h j : ℂ) * a
  have hg : ∑ j, g j = 0 := by
    have h : ∑ j, (c.h j : ℂ) = Fintype.card n := by exact_mod_cast hn
    simp only [g, sum_sub_distrib, ← sum_mul, h, a, mul_inv_cancel_left₀ (by simp :
      (Fintype.card n : ℂ) ≠ 0), sub_self]
  have hres (k) : ‖g k / (c.u k : ℂ) ^ 2 - ∑ j, (s k j : ℂ) * g j‖ ≤ D := by
    have h : ∑ j, (s k j : ℂ) * c.h j = c.h k / (c.u k : ℂ) ^ 2 := by
      exact_mod_cast c.linear k
    simp only [g, mul_sub, ← mul_assoc, sum_sub_distrib, ← sum_mul, h]
    convert hd k using 2
    ring
  have hu := c.pos i
  have hh : c.h i ≤ |C| * Φ ^ 2 := by
    refine ((div_le_iff₀ (by positivity)).1 (c.weight_bounds hs hn i).2).trans ?_
    exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ hu.le (hc i) 2) (sq_nonneg _) (abs_nonneg _)
  have hD := (norm_nonneg _).trans (hd i)
  refine (weighted_maximum hs c hn g hg hres i).trans ?_
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ D / p)).trans ?_
  rw [show D / p * (|C| * Φ ^ 2) = |C| * Φ ^ 2 / p * D by ring]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hD

end RandomMatrix

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.MatrixStability
public import ProbLib.QVE.RightEdge.Defs

import Architect
import ProbLib.QVE.RightEdge.Comparison
import ProbLib.QVE.RightEdge.EdgeBound
import ProbLib.QVE.RightEdge.Expansion
import ProbLib.QVE.RightEdge.Transverse

/-!
# Perturbing the right edge

Small changes of the rows change the right edge and its scale by at most a constant
times the row distance. The weighted excess controls the new reciprocal vector.
Comparing the null vectors bounds the mean displacement. We then use the transverse
estimate and the formula for the scale.

## Main statements

* `RandomMatrix.exists_forall_rightEdge_perturbation` gives a uniform radius
  and Lipschitz bounds for the edge location and scale.

## Tags

quadratic vector equation, right edge, variance matrix
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter Topology

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  {s : Matrix n n ℝ} {C p e Φ : ℝ}
variable {t : Matrix n n ℝ} {b r M : ℝ}

/-! ### The initial reciprocal estimate -/

/-- The positive solution has bounded mean even without an edge bound. -/
@[blueprint "lem:edge-mean-bound"
  (title := /-- Mean bound -/)
  (statement := /-- For a nonempty matrix of \cref{def:variance-profile} with $L=1$, any certificate of \cref{def:right-edge-certificate} satisfies $\sum u_i\le N(1+\lvert C\rvert)/p$. -/)
  (proof := /-- Bound a row below by $p/N$ in the real equation and apply \cref{lem:edge-inverse-upper}. -/)
  (latexEnv := "lemma")]
private theorem sum_solution_le (hs : IsVarianceProfile s C p 1) (c : EdgeCertificate s e) :
    ∑ j, c.u j ≤ (Fintype.card n : ℝ) * ((1 + |C|) / p) := by
  let i := Classical.arbitrary n
  have hp := hs.isUniformlyPrimitive.pos
  have h : p / Fintype.card n * ∑ j, c.u j ≤ 1 + |C| := by
    rw [mul_sum]
    refine (sum_le_sum (g := fun j ↦ s i j * c.u j) fun j _ ↦
      mul_le_mul_of_nonneg_right ?_ (c.pos j).le).trans ?_
    · simpa using hs.isUniformlyPrimitive.div_card_le_pow i j
    · linarith [(c.inv_le_and_le hs i).2, c.equation i, one_div_pos.2 (c.pos i)]
  field_simp at h ⊢
  linarith

/-- Moving the matrix difference onto the bounded weight avoids a maximum of the new solution. -/
@[blueprint "lem:edge-excess-bound"
  (title := /-- Excess estimate -/)
  (statement := /-- For two nonempty matrices of \cref{def:variance-profile} with $L=1$ at absolute row distance at most $r>0$ and certificates $(u,h),(v,k)$ of \cref{def:right-edge-certificate} at $e,b$, assume $\sum h_i=N$, $u_i,h_i\le M$. With $V=(1+\lvert C\rvert)/p$, $J=M+MV$, one has $\lvert b-e\rvert\le Jr$ and $\sum (v_i-u_i)^2/v_i\le N Jr/p$. -/)
  (proof := /-- Use \cref{lem:right-edge-test,prop:right-edge-excess}. By symmetry the perturbation pairs $v$ with $(S-T)h$, bounded by \cref{lem:edge-row-change}. Apply \cref{lem:edge-mean-bound,lem:edge-weight-bounds}. -/)
  (latexEnv := "lemma")]
private theorem excess_le (hs : IsVarianceProfile s C p 1) (ht : IsVarianceProfile t C p 1)
    (c : EdgeCertificate s e) (d : EdgeCertificate t b)
    (hn : ∑ i, c.h i = (Fintype.card n : ℝ)) (hu : ∀ i, c.u i ≤ M) (hh : ∀ i, c.h i ≤ M)
    (hr : ∀ i, ∑ j, |s i j - t i j| ≤ r) (hr₀ : 0 < r) :
    let J := M + M * ((1 + |C|) / p)
    |b - e| ≤ J * r ∧
      ∑ i, (d.u i - c.u i) ^ 2 / d.u i ≤ (Fintype.card n : ℝ) * (J / p * r) := by
  intro J
  let N : ℝ := Fintype.card n
  have hN : 0 < N := by unfold N; positivity
  have hp := hs.isUniformlyPrimitive.pos
  have hM := (c.pos _).trans_le (hu (Classical.arbitrary n))
  have hb := sub_le_of_certificate ht.symm d c.pos hu c.equation
    (fun i ↦ by simpa only [abs_sub_comm (t i _) (s i _)] using hr i)
  let L := ∑ i, (d.u i - c.u i) ^ 2 / d.u i
  have hL : 0 ≤ L := sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (d.pos i).le
  have h : p * L ≤ N * (b - e) + N * (M * ((1 + |C|) / p) * r) := by
    calc
      _ ≤ ∑ i, c.h i * (d.u i - c.u i) ^ 2 / (d.u i * c.u i ^ 2) := by
        unfold L
        rw [mul_sum]
        refine sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_right
          (c.weight_bounds hs hn i).1 (div_nonneg (sq_nonneg _) (d.pos i).le)).trans_eq ?_
        ring
      _ = N * (b - e) + ∑ i, d.u i * ((∑ j, s i j * c.h j) - ∑ j, t i j * c.h j) := by
        rw [← sum_mul_sub_eq_of_certificate hs.symm c.pos d.pos c.equation c.linear]
        have pair (i) : 1 / d.u i + ∑ j, s i j * d.u j - e =
            b - e + ∑ j, (s i j - t i j) * d.u j := by
          simp only [sub_mul, sum_sub_distrib]
          linarith [d.equation i]
        simp only [pair, mul_add, sum_add_distrib, ← sum_mul, hn]
        congr 1
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun j _ ↦ by rw [hs.symm j i, ht.symm j i]; ring
      _ ≤ _ := by
        refine add_le_add le_rfl ((sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (abs_row_sub_le c.weight_pos hh hr i)) (d.pos i).le).trans ?_)
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right (sum_solution_le ht d) (by positivity)).trans_eq
          (by unfold N; ring)
  constructor
  · rw [abs_le]
    have h₁ := mul_nonneg hp.le hL
    have h₂ := mul_nonneg (by positivity : 0 ≤ M * ((1 + |C|) / p)) hr₀.le
    unfold J
    exact ⟨le_of_mul_le_mul_left (by linarith only [h, h₁, mul_pos hN (mul_pos hM hr₀)]) hN,
      by linarith⟩
  · apply le_of_mul_le_mul_left _ hp
    calc
      _ ≤ _ := h
      _ ≤ N * (M * r) + N * (M * ((1 + |C|) / p) * r) :=
        add_le_add (mul_le_mul_of_nonneg_left hb hN.le) le_rfl
      _ = _ := by unfold J N; field_simp

/-- Flatness turns the weighted mean square bound into a uniform row bound. -/
@[blueprint "lem:edge-row-cauchy"
  (title := /-- Row Cauchy inequality -/)
  (statement := /-- For a nonempty matrix of \cref{def:variance-profile} with $L=1$, $v_i>0$, $\sum v_i\le NV$, $\sum f_i^2/v_i\le NX$, one has $\lvert(Tf)_i\rvert\le\lvert C\rvert\sqrt{XV}$. -/)
  (proof := /-- Use Cauchy--Schwarz on $\sum\lvert f_i\rvert$ with weights $v_i$. -/)
  (latexEnv := "lemma")]
private theorem row_cauchy (ht : IsVarianceProfile t C p 1) {v f : n → ℝ} {V X : ℝ}
    (hv : ∀ i, 0 < v i) (hv' : ∑ i, v i ≤ (Fintype.card n : ℝ) * V)
    (hf : ∑ i, f i ^ 2 / v i ≤ (Fintype.card n : ℝ) * X) (i : n) :
    |∑ j, t i j * f j| ≤ |C| * √(X * V) := by
  have h₀ (j) (_ : j ∈ univ) := div_nonneg (sq_nonneg (f j)) (hv j).le
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul (r := fun j ↦ |f j|) univ h₀
    (fun j _ ↦ (hv j).le) (fun j _ ↦ by rw [sq_abs, div_mul_cancel₀ _ (hv j).ne'])
  have h₁ := hcs.trans (mul_le_mul hf hv' (sum_nonneg fun j _ ↦ (hv j).le)
    ((sum_nonneg h₀).trans hf))
  have hn : 0 < (Fintype.card n : ℝ) := by positivity
  have h₂ : ∑ j, |f j| ≤ Fintype.card n * √(X * V) := by
    rw [show (Fintype.card n : ℝ) * X * (Fintype.card n * V) =
      (Fintype.card n : ℝ) ^ 2 * (X * V) by ring] at h₁
    simpa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn.le,
      Real.sqrt_sq (sum_nonneg fun j _ ↦ abs_nonneg (f j))] using Real.sqrt_le_sqrt h₁
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (show |C| / Fintype.card n * (∑ j, |f j|) ≤ _ from
      (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq (by field_simp)))
  rw [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (ht.nonneg i j)]
  exact mul_le_mul_of_nonneg_right ((ht.isFlat i j).trans
    (div_le_div_of_nonneg_right (le_abs_self _) hn.le)) (abs_nonneg _)


/-- The reciprocal changes by at most a constant times the square root of the row distance. -/
@[blueprint "lem:edge-reciprocal-change"
  (title := /-- First comparison -/)
  (statement := /-- Fix $C,p,M$ with $p,M>0$. For two nonempty matrices of \cref{def:variance-profile} with $L=1$, row distance at most $0<r\le1$, and certificates of \cref{def:right-edge-certificate} with $\sum h_i=N$, $u_i,h_i\le M$ for the first, $\lvert1/u_i-1/v_i\rvert\le B\sqrt r$ uniformly. -/)
  (proof := /-- Subtract the equations, using \cref{lem:edge-excess-bound,lem:edge-mean-bound,lem:edge-row-cauchy,lem:edge-row-change} on the location and row differences. -/)
  (latexEnv := "lemma")]
private theorem reciprocal_change.{u} (C p M : ℝ) (hp : 0 < p) (hM : 0 < M) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
      {s t : Matrix n n ℝ} {e b r : ℝ}, IsVarianceProfile s C p 1 → IsVarianceProfile t C p 1 →
      ∀ (c : EdgeCertificate s e) (d : EdgeCertificate t b), (∑ i, c.h i) = (Fintype.card n : ℝ) →
      (∀ i, c.u i ≤ M) → (∀ i, c.h i ≤ M) → (∀ i, ∑ j, |s i j - t i j| ≤ r) →
      0 < r → r ≤ 1 → ∀ i, |1 / c.u i - 1 / d.u i| ≤ B * √r := by
  let V := (1 + |C|) / p
  let J := M + M * V
  have hV : 0 < V := by unfold V; positivity
  have hJ : 0 < J := by unfold J; positivity
  refine ⟨J + M + |C| * √(J / p * V), by positivity, ?_⟩
  intro n _ _ _ s t e b r hs ht c d hn hu hh hr hr₀ hr₁ i
  obtain ⟨hl, hq⟩ := excess_le hs ht c d hn hu hh hr hr₀
  have h := row_cauchy ht d.pos (sum_solution_le ht d) (f := fun j ↦ d.u j - c.u j) hq i
  have heq : 1 / c.u i - 1 / d.u i = e - b -
      ((∑ j, s i j * c.u j) - ∑ j, t i j * c.u j) + ∑ j, t i j * (d.u j - c.u j) := by
    simp only [mul_sub, sum_sub_distrib]
    linarith [c.equation i, d.equation i]
  rw [heq]
  rw [abs_sub_comm] at hl
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add hl (abs_row_sub_le c.pos hu hr i))) h).trans ?_)
  change J * r + M * r + |C| * √(J / p * r * V) ≤ _
  rw [mul_right_comm (J / p), Real.sqrt_mul (by positivity), ← mul_assoc |C|, ← add_mul J,
    add_mul (J + M)]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((Real.le_sqrt hr₀.le hr₀.le).2 (by nlinarith)) (by positivity)) le_rfl

/-- A small change in the reciprocal prevents a component from increasing by one. -/
@[blueprint "lem:edge-bound-transfer"
  (title := /-- Transferring the bound -/)
  (statement := /-- For $0<u\le M$, $\lvert1/u-1/v\rvert\le1/(M(M+1))$ implies $v\le u+1$. -/)
  (proof := /-- Otherwise $1/u-1/v>1/u-1/(u+1)$. -/)
  (latexEnv := "lemma")]
private theorem transfer {u v : ℝ} (hu : 0 < u) (hm : u ≤ M)
    (h : |1 / u - 1 / v| ≤ 1 / (M * (M + 1))) : v ≤ u + 1 := by
  by_contra! hlt
  have hM := hu.trans_le hm
  have hi := one_div_lt_one_div_of_lt (by positivity) hlt
  have h₁ : 1 / (M * (M + 1)) ≤ 1 / (u * (u + 1)) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have h₂ : 1 / (u * (u + 1)) = 1 / u - 1 / (u + 1) := by field_simp; ring
  linarith [(abs_le.mp h).2]

/-! ### Controlling the displacement along the null vector -/

omit [DecidableEq n] in
/-- A maximum of the ratio of the weights bounds the displacement on at least one row. -/
@[blueprint "lem:edge-weight-ratio"
  (title := /-- Testing the weight ratio -/)
  (statement := /-- For nonempty certificates $(u,h),(v,k)$ of \cref{def:right-edge-certificate} with $u,v,h\le M$, $h\ge1/M$, $T\ge0$ and row distance at most $r>0$, some $v_i-u_i\le M^5r$. -/)
  (proof := /-- At a maximum of $h_i/k_i$ one has $(Th)_i\le h_i/v_i^2$. Apply \cref{lem:edge-row-change} and factor the difference of reciprocal squares. -/)
  (latexEnv := "lemma")]
private theorem exists_small_change (ht : ∀ i j, 0 ≤ t i j)
    (c : EdgeCertificate s e) (d : EdgeCertificate t b)
    (hu : ∀ i, c.u i ≤ M) (hv : ∀ i, d.u i ≤ M)
    (hl : ∀ i, 1 / M ≤ c.h i) (hh : ∀ i, c.h i ≤ M)
    (hr : ∀ i, ∑ j, |s i j - t i j| ≤ r) (hr₀ : 0 < r) :
    ∃ i, d.u i - c.u i ≤ M ^ 5 * r := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i ↦ c.h i / d.h i) univ_nonempty
  have h₁ : ∑ j, t i j * c.h j ≤ c.h i / d.u i ^ 2 := by
    calc
      _ ≤ ∑ j, t i j * (c.h i / d.h i * d.h j) := sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (d.weight_pos j)).1 (hi j (mem_univ _))) (ht i j)
      _ = _ := by
        simp_rw [mul_left_comm (t i _) (c.h i / d.h i), ← mul_sum, d.linear]
        have := d.weight_pos i
        field_simp
  have h₂ := (le_abs_self _).trans (abs_row_sub_le c.weight_pos hh hr i)
  rw [c.linear] at h₂
  have h₃ : c.h i / c.u i ^ 2 - c.h i / d.u i ^ 2 ≤ M * r := by linarith
  have hc := c.pos i
  have hd := d.pos i
  have hM := hc.trans_le (hu i)
  refine ⟨i, ?_⟩
  rcases le_total (d.u i) (c.u i) with h | h
  · exact (sub_nonpos.2 h).trans (by positivity)
  have h₄ : (d.u i - c.u i) / M ^ 4 ≤ c.h i / c.u i ^ 2 - c.h i / d.u i ^ 2 := by
    calc
      _ = 1 / M * (d.u i - c.u i) / (M ^ 2 * M) := by field_simp
      _ ≤ c.h i * (d.u i - c.u i) / (c.u i ^ 2 * d.u i) := by
        have := sub_nonneg.2 h
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hl i) this)
          (by positivity : 0 ≤ M ^ 2 * M)).trans ?_
        exact div_le_div_of_nonneg_left (mul_nonneg (c.weight_pos i).le this) (by positivity)
          (mul_le_mul (pow_le_pow_left₀ hc.le (hu i) 2) (hv i) hd.le (sq_nonneg _))
      _ ≤ _ := by
        have hp := mul_nonneg (c.weight_pos i).le (sub_nonneg.2 h)
        field_simp
        nlinarith [mul_nonneg hp hc.le]
  exact ((div_le_iff₀ (by positivity)).1 (h₄.trans h₃)).trans_eq (by ring)

omit [Fintype n] [DecidableEq n] [Nonempty n] in
/-- A projection estimate and one small component control every upward displacement. -/
@[blueprint "lem:edge-mean-change"
  (title := /-- Controlling the null direction -/)
  (statement := /-- If $\lvert f_i-h_i a\rvert\le Pr$, $1/M\le h_i\le M$, $M,r>0$, $P\ge0$ and some $f_i\le M^5r$, then every $f_j\le(M^2(M^5+P)+P)r$. -/)
  (proof := /-- Use the small component to bound the positive part of $a$. -/)
  (latexEnv := "lemma")]
private theorem mean_change {f h : n → ℝ} {P a : ℝ} (hM : 0 < M) (hP : 0 ≤ P) (hr : 0 < r)
    (hl : ∀ i, 1 / M ≤ h i) (hh : ∀ i, h i ≤ M)
    (he : ∃ i, f i ≤ M ^ 5 * r) (hf : ∀ i, |f i - h i * a| ≤ P * r) (j : n) :
    f j ≤ (M ^ 2 * (M ^ 5 + P) + P) * r := by
  obtain ⟨i, hi⟩ := he
  have ha : a ≤ M * ((M ^ 5 + P) * r) := by
    rcases le_total a 0 with h | h
    · exact h.trans (by positivity)
    have ht : 1 / M * a ≤ (M ^ 5 + P) * r := by
      linarith [(abs_le.mp (hf i)).1, mul_le_mul_of_nonneg_right (hl i) h]
    rwa [div_mul_eq_mul_div, one_mul, div_le_iff₀ hM, mul_comm _ M] at ht
  have h := (mul_le_mul_of_nonneg_left ha ((by positivity : 0 ≤ 1 / M).trans (hl j))).trans
    (mul_le_mul_of_nonneg_right (hh j) (by positivity))
  linarith [(abs_le.mp (hf j)).2]


/-- The residual of the solution displacement is quadratic in the reciprocal difference. -/
@[blueprint "lem:edge-displacement-residual"
  (title := /-- Residual of the displacement -/)
  (statement := /-- For certificates of \cref{def:right-edge-certificate} of nonempty matrices of \cref{def:variance-profile} with $L=1$ at row distance at most $r$, with $u_i,v_i\le M$ and $\lvert1/u_i-1/v_i\rvert\le B\sqrt r$ for $r>0$, $\lvert L(v-u)_i\rvert\le(2M+MB^2)r$, where $L=\mathrm{diag}(u^{-2})-S$. -/)
  (proof := /-- The reciprocal remainder is $v_i(1/u_i-1/v_i)^2$. Use \cref{prop:right-edge-comparison,lem:edge-row-change}. -/)
  (latexEnv := "lemma")]
private theorem displacement_residual (hs : IsVarianceProfile s C p 1)
    (ht : IsVarianceProfile t C p 1) (c : EdgeCertificate s e) (d : EdgeCertificate t b)
    (hu : ∀ i, c.u i ≤ M) (hv : ∀ i, d.u i ≤ M)
    (hr : ∀ i, ∑ j, |s i j - t i j| ≤ r) (hr₀ : 0 < r)
    {B : ℝ} (hi : ∀ i, |1 / c.u i - 1 / d.u i| ≤ B * √r) (i : n) :
    |(d.u i - c.u i) / c.u i ^ 2 - ∑ j, s i j * (d.u j - c.u j)| ≤
      (2 * M + M * B ^ 2) * r := by
  have hc := c.pos i
  have hd := d.pos i
  have heq : (d.u i - c.u i) / c.u i ^ 2 - ∑ j, s i j * (d.u j - c.u j) =
      e - b - ((∑ j, s i j * d.u j) - ∑ j, t i j * d.u j) +
        d.u i * (1 / c.u i - 1 / d.u i) ^ 2 := by
    simp only [mul_sub, sum_sub_distrib]
    have h : (d.u i - c.u i) / c.u i ^ 2 =
        1 / c.u i - 1 / d.u i + d.u i * (1 / c.u i - 1 / d.u i) ^ 2 := by
      field_simp
      ring
    linarith [c.equation i, d.equation i]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (hi i) 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hr₀.le] at hsq
  rw [heq]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
    (abs_sub_le_of_certificates hs.symm ht.symm c d hu hv hr)
    (abs_row_sub_le d.pos hv hr i))) ?_).trans_eq
      (show M * r + M * r + M * (B ^ 2 * r) = _ by ring))
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul (hv i) hsq (sq_nonneg _) (hd.le.trans (hv i))

/-- The transverse estimate and the two tests of the weight ratio give a linear displacement. -/
@[blueprint "lem:edge-linear-displacement"
  (title := /-- Linear displacement -/)
  (statement := /-- For two nonempty matrices of \cref{def:variance-profile} with $L=1$, certificates of \cref{def:right-edge-certificate} with $u,v,h,k\le M$, $h,k\ge1/M$, at row distance at most $r>0$, if $\lvert v_i-u_i-h_i a\rvert\le Pr$ for some real $a$ and $P\ge0$, then $\lvert v_i-u_i\rvert\le(M^2(M^5+P)+P)r$. -/)
  (proof := /-- Use \cref{lem:edge-weight-ratio} in both directions. Apply \cref{lem:edge-mean-change} to the displacement and its negative. -/)
  (latexEnv := "lemma")]
private theorem displacement_le (hs : IsVarianceProfile s C p 1) (ht : IsVarianceProfile t C p 1)
    (c : EdgeCertificate s e) (d : EdgeCertificate t b)
    (hu : ∀ i, c.u i ≤ M) (hv : ∀ i, d.u i ≤ M)
    (hl : ∀ i, 1 / M ≤ c.h i) (hh : ∀ i, c.h i ≤ M)
    (hl' : ∀ i, 1 / M ≤ d.h i) (hh' : ∀ i, d.h i ≤ M)
    (hr : ∀ i, ∑ j, |s i j - t i j| ≤ r) (hr₀ : 0 < r)
    {P a : ℝ} (hP : 0 ≤ P) (hf : ∀ i, |d.u i - c.u i - c.h i * a| ≤ P * r) (j : n) :
    |d.u j - c.u j| ≤ (M ^ 2 * (M ^ 5 + P) + P) * r := by
  have hM := (c.pos j).trans_le (hu j)
  have h₁ := exists_small_change ht.nonneg c d hu hv hl hh hr hr₀
  have h₂ := exists_small_change hs.nonneg d c hv hu hl' hh'
    (fun i ↦ by simpa only [abs_sub_comm (t i _) (s i _)] using hr i) hr₀
  rw [abs_sub_le_iff]
  refine ⟨mean_change (f := fun i ↦ d.u i - c.u i) hM hP hr₀ hl hh h₁ hf j,
    mean_change (f := fun i ↦ c.u i - d.u i) (a := -a) hM hP hr₀ hl hh h₂ ?_ j⟩
  intro i
  rw [show c.u i - d.u i - c.h i * -a = -(d.u i - c.u i - c.h i * a) by ring, abs_neg]
  exact hf i

omit [DecidableEq n] [Nonempty n] in
/-- The residual of the new weight is linear in the displacement and the row distance. -/
@[blueprint "lem:edge-weight-residual"
  (title := /-- Residual of the weight -/)
  (statement := /-- For certificates of \cref{def:right-edge-certificate} at row distance at most $r$, with $M>0$, $u_i,v_i\ge1/M$, $k_i\le M$ and $\lvert v_i-u_i\rvert\le Fr$, $\lvert L(k-h)_i\rvert\le(2M^4F+M)r$. -/)
  (proof := /-- Subtract the linear equations. Factor the difference of inverse squares and use \cref{lem:edge-row-change}. -/)
  (latexEnv := "lemma")]
private theorem weight_residual (c : EdgeCertificate s e) (d : EdgeCertificate t b)
    (hM : 0 < M) (hu : ∀ i, 1 / M ≤ c.u i) (hv : ∀ i, 1 / M ≤ d.u i)
    (hk : ∀ i, d.h i ≤ M) (hr : ∀ i, ∑ j, |s i j - t i j| ≤ r)
    {F : ℝ} (hf : ∀ i, |d.u i - c.u i| ≤ F * r) (i : n) :
    |(d.h i - c.h i) / c.u i ^ 2 - ∑ j, s i j * (d.h j - c.h j)| ≤
      (2 * M ^ 4 * F + M) * r := by
  have hc := c.pos i
  have hd := d.pos i
  have hi := d.weight_pos i
  have h₁ : (c.u i)⁻¹ ≤ M := (inv_le_comm₀ hc hM).2 (by simpa using hu i)
  have h₂ : (d.u i)⁻¹ ≤ M := (inv_le_comm₀ hd hM).2 (by simpa using hv i)
  let a := d.h i * (c.u i)⁻¹ * (d.u i)⁻¹ * ((c.u i)⁻¹ + (d.u i)⁻¹)
  have ha : a ≤ M * M * M * (M + M) := by unfold a; gcongr; exact hk i
  have heq : (d.h i - c.h i) / c.u i ^ 2 - ∑ j, s i j * (d.h j - c.h j) =
      a * (d.u i - c.u i) - ((∑ j, s i j * d.h j) - ∑ j, t i j * d.h j) := by
    simp only [mul_sub, sum_sub_distrib, c.linear, d.linear]
    unfold a
    field_simp
    ring
  rw [heq]
  refine (abs_sub _ _).trans ((add_le_add ?_ (abs_row_sub_le d.weight_pos hk hr i)).trans_eq
    (show M * M * M * (M + M) * (F * r) + M * r = _ by ring))
  rw [abs_mul, abs_of_nonneg (by unfold a; positivity : 0 ≤ a)]
  exact mul_le_mul ha (hf i) (abs_nonneg _) (by positivity)

/-! ### Comparing the scales -/

omit [DecidableEq n] in
/-- A cube mean of one forces a crossing of the two rescaled vectors. -/
@[blueprint "lem:edge-scale-crossing"
  (title := /-- Crossing of the scaled weights -/)
  (statement := /-- For nonempty positive vectors $x,y$ with $1/M\le x_i,y_i$, $M>0$, if $g>0$, $\gamma^3\sum x_i^3=g^3\sum y_i^3=N$ and $\lvert x_i-y_i\rvert\le D$, then $\gamma-g\le M^2D$. -/)
  (proof := /-- Some $gy_j\le1$ and some $\gamma x_i\le gy_i$, since otherwise the cube sums give contradictions. -/)
  (latexEnv := "lemma")]
private theorem scale_crossing {x y : n → ℝ} {γ g D : ℝ} (hM : 0 < M)
    (hx : ∀ i, 1 / M ≤ x i) (hy : ∀ i, 1 / M ≤ y i) (hg : 0 < g)
    (h₁ : γ ^ 3 * ∑ i, x i ^ 3 = (Fintype.card n : ℝ))
    (h₂ : g ^ 3 * ∑ i, y i ^ 3 = (Fintype.card n : ℝ))
    (hd : ∀ i, |x i - y i| ≤ D) : γ - g ≤ M ^ 2 * D := by
  have hsum : ∑ i, (g * y i) ^ 3 = (Fintype.card n : ℝ) := by
    simp only [mul_pow, ← mul_sum, h₂]
  have hgm : g ≤ M := by
    by_contra! h
    have ht : ∑ _i : n, (1 : ℝ) < ∑ i, (g * y i) ^ 3 := by
      refine sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ one_lt_pow₀ ?_ (by decide)
      exact lt_of_lt_of_le (by rwa [← mul_div_assoc, mul_one, one_lt_div hM] : 1 < g * (1 / M))
        (mul_le_mul_of_nonneg_left (hy i) hg.le)
    simp [hsum] at ht
  obtain ⟨i, hi⟩ : ∃ i, γ * x i ≤ g * y i := by
    by_contra! h
    have ht : ∑ i, (g * y i) ^ 3 < ∑ i, (γ * x i) ^ 3 :=
      sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ pow_lt_pow_left₀ (h i)
        (mul_nonneg hg.le ((by positivity : 0 ≤ 1 / M).trans (hy i))) (by decide)
    simp only [mul_pow, ← mul_sum, h₁, h₂, lt_self_iff_false] at ht
  have hD := (abs_nonneg _).trans (hd i)
  rcases le_total γ g with h | h
  · exact (sub_nonpos.2 h).trans (by positivity)
  have ht : (γ - g) * (1 / M) ≤ M * D := by
    linarith only [hi, mul_le_mul_of_nonneg_left (hx i) (sub_nonneg.2 h),
      mul_le_mul_of_nonneg_left (abs_sub_le_iff.mp (hd i)).2 hg.le,
      mul_le_mul_of_nonneg_right hgm hD]
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hM] at ht
  exact ht.trans_eq (by ring)


omit [DecidableEq n] [Nonempty n] in
/-- The ratio changes linearly when both certificate vectors do. -/
@[blueprint "lem:edge-ratio-change"
  (title := /-- Change of the ratio -/)
  (statement := /-- Given certificates of \cref{def:right-edge-certificate} with $u_i\ge1/M$ and $k_i/v_i\le M$, $M>0$, if $\lvert v_i-u_i\rvert\le Fr$ and $\lvert k_i-h_i\rvert\le Gr$ then $\lvert h_i/u_i-k_i/v_i\rvert\le M(G+MF)r$. -/)
  (proof := /-- Use $h/u-k/v=(h-k+(k/v)(v-u))/u$. -/)
  (latexEnv := "lemma")]
private theorem ratio_change (c : EdgeCertificate s e) (d : EdgeCertificate t b)
    (hM : 0 < M) (hu : ∀ i, 1 / M ≤ c.u i) (hk : ∀ i, d.h i / d.u i ≤ M)
    {F G : ℝ} (hf : ∀ i, |d.u i - c.u i| ≤ F * r) (hg : ∀ i, |d.h i - c.h i| ≤ G * r)
    (i : n) : |c.h i / c.u i - d.h i / d.u i| ≤ M * (G + M * F) * r := by
  have hc := c.pos i
  have hd := d.pos i
  have hi := d.weight_pos i
  have heq : c.h i / c.u i - d.h i / d.u i =
      (c.u i)⁻¹ * (c.h i - d.h i + d.h i / d.u i * (d.u i - c.u i)) := by
    field_simp
    ring
  rw [heq, abs_mul, abs_of_pos (inv_pos.2 hc)]
  have h₁ : (c.u i)⁻¹ ≤ M := (inv_le_comm₀ hc hM).2 (by simpa using hu i)
  refine (mul_le_mul h₁ (abs_add_le _ _) (abs_nonneg _) hM.le).trans ?_
  rw [abs_sub_comm, abs_mul, abs_of_pos (div_pos hi hd)]
  exact (mul_le_mul_of_nonneg_left (add_le_add (hg i) (mul_le_mul (hk i) (hf i)
    (abs_nonneg _) hM.le)) hM.le).trans_eq (by ring)

/-- Both certificate equations give linear estimates after removing the mean. -/
@[blueprint "lem:edge-linear-comparison"
  (title := /-- Linear comparison of the weights -/)
  (statement := /-- Fix $C,p,\Phi,M,B$ with $p,M,B>0$. For two nonempty matrices of \cref{def:variance-profile} with $L=1$ at row distance at most $r>0$, take certificates with $\sum h_i=\sum k_i=N$ of \cref{def:right-edge-certificate} with $u\le\Phi$, $u,v,h,k\in[1/M,M]$ and $k/v\le M$. If $\lvert1/u-1/v\rvert\le B\sqrt r$, then $\lvert h/u-k/v\rvert\le Dr$ uniformly. -/)
  (proof := /-- Apply \cref{thm:edge-transverse} to \cref{lem:edge-displacement-residual} and use \cref{lem:edge-linear-displacement}. Apply it again to \cref{lem:edge-weight-residual} with zero mean, then use \cref{lem:edge-ratio-change}. -/)
  (latexEnv := "lemma")]
private theorem linear_comparison.{u} (C p Φ M B : ℝ) (hp : 0 < p) (hM : 0 < M) (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
      {s t : Matrix n n ℝ} {e b r : ℝ}, IsVarianceProfile s C p 1 → IsVarianceProfile t C p 1 →
      ∀ (c : EdgeCertificate s e) (d : EdgeCertificate t b), (∑ i, c.h i) = (Fintype.card n : ℝ) →
      (∑ i, d.h i) = (Fintype.card n : ℝ) → (∀ i, c.u i ≤ Φ) →
      (∀ i, 1 / M ≤ c.u i ∧ c.u i ≤ M ∧ 1 / M ≤ c.h i ∧ c.h i ≤ M) →
      (∀ i, 1 / M ≤ d.u i ∧ d.u i ≤ M ∧ 1 / M ≤ d.h i ∧ d.h i ≤ M ∧ d.h i / d.u i ≤ M) →
      (∀ i, ∑ j, |s i j - t i j| ≤ r) → 0 < r →
      (∀ i, |1 / c.u i - 1 / d.u i| ≤ B * √r) →
      ∀ i, |c.h i / c.u i - d.h i / d.u i| ≤ D * r := by
  obtain ⟨K, hK, tr⟩ := exists_forall_norm_sub_weight_mul_mean_le.{u} C p Φ hp
  let P := K * (2 * M + M * B ^ 2)
  let F := M ^ 2 * (M ^ 5 + P) + P
  let G := K * (2 * M ^ 4 * F + M)
  have hP : 0 < P := by unfold P; positivity
  have hF : 0 < F := by unfold F; positivity
  refine ⟨M * (G + M * F), by unfold G; positivity, ?_⟩
  intro n _ _ _ s t e b r hs ht c d hn hn' hu hc hd hr hr₀ hi
  have real_bound (f : n → ℝ) (X : ℝ)
      (hf : ∀ i, |f i / c.u i ^ 2 - ∑ j, s i j * f j| ≤ X * r) (i) :
      |f i - c.h i * ((Fintype.card n : ℝ)⁻¹ * ∑ j, f j)| ≤ K * X * r := by
    have h := tr hs c hu hn (fun j ↦ (f j : ℂ)) (X * r) (by
      intro j
      have h := hf j
      rw [← Real.norm_eq_abs, ← Complex.norm_real] at h
      push_cast at h
      exact h) i
    rw [← Real.norm_eq_abs, ← Complex.norm_real, mul_assoc]
    push_cast
    exact h
  have u (i) := (hc i).2.1
  have v (i) := (hd i).2.1
  have hf : ∀ i, |d.u i - c.u i| ≤ F * r :=
    displacement_le hs ht c d u v (fun i ↦ (hc i).2.2.1) (fun i ↦ (hc i).2.2.2)
      (fun i ↦ (hd i).2.2.1) (fun i ↦ (hd i).2.2.2.1) hr hr₀ hP.le
      (real_bound (fun j ↦ d.u j - c.u j) _ (displacement_residual hs ht c d u v hr hr₀ hi))
  have hg := real_bound (fun j ↦ d.h j - c.h j) _ (weight_residual c d hM (fun i ↦ (hc i).1)
    (fun i ↦ (hd i).1) (fun i ↦ (hd i).2.2.2.1) hr hf)
  simp only [sum_sub_distrib, hn, hn', sub_self, mul_zero, sub_zero] at hg
  exact ratio_change c d hM (fun i ↦ (hc i).1) (fun i ↦ (hd i).2.2.2.2) hf hg

/-! ### Uniform perturbation theorem -/

/-- The edge bound persists and the location and scale are Lipschitz in absolute row distance. -/
@[blueprint "thm:right-edge-perturbation"
  (title := /-- Perturbation of the right edge -/)
  (statement := /-- Fix $C,p,\Phi$ with $p>0$. For nonempty matrices $S,T$ of \cref{def:variance-profile} with $L=1$, let $S$ satisfy \cref{def:edge-bound,def:right-edge} at $(e,\gamma)$ with bound $\Phi$. If $\sum_j\lvert S_{ij}-T_{ij}\rvert\le r$ for each row and $0<r\le r_0$, then $T$ has a right edge $(b,g)$ with bound $\Phi+1$ and $\lvert e-b\rvert,\lvert\gamma-g\rvert\le Ar$, uniformly for some $r_0>0,A\ge1$. -/)
  (proof := /-- Take normalized certificates by \cref{thm:right-edge-exists,lem:variance-profile-finite-bound,thm:right-edge-certificate,lem:edge-weight-normalization}. Use \cref{lem:edge-factors,lem:edge-reciprocal-change,lem:edge-bound-transfer} before applying \cref{prop:right-edge-comparison,lem:edge-linear-comparison}. Compare the scales by \cref{thm:edge-scale-formula,lem:edge-scale-crossing}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_rightEdge_perturbation.{u} (C p Φ : ℝ) (hp : 0 < p) :
    ∃ A r₀ : ℝ, 1 ≤ A ∧ 0 < r₀ ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [Nonempty n] {s s' : Matrix n n ℝ}
      {e γ r : ℝ}, IsVarianceProfile s C p 1 → EdgeBound s e Φ → IsRightEdge s e γ →
      (∀ i j, s' i j = s' j i) → (∀ i j, p / Fintype.card n ≤ s' i j) → Matrix.IsFlat s' C →
      (∀ i, ∑ j, |s i j - s' i j| ≤ r) → 0 < r → r ≤ r₀ →
      ∃ b g : ℝ, EdgeBound s' b (Φ + 1) ∧ IsRightEdge s' b g ∧
        |e - b| ≤ A * r ∧ |γ - g| ≤ A * r := by
  obtain ⟨M, hM, factors⟩ := exists_edge_factors.{u} C p (Φ + 1) hp
  have hM₀ := zero_lt_one.trans_le hM
  obtain ⟨B, hB, first⟩ := reciprocal_change.{u} C p M hp hM₀
  obtain ⟨D, _, compare⟩ := linear_comparison.{u} C p (Φ + 1) M B hp hM₀ hB
  let A := max M (M ^ 2 * D)
  refine ⟨A, min 1 ((1 / (M * (M + 1)) / B) ^ 2), hM.trans (le_max_left _ _),
    by positivity, ?_⟩
  intro n _ _ _ _ _ s t e γ r hs hb he hsym hlo hflat hr hr₀ hr'
  have ht : IsVarianceProfile t C p 1 := ⟨fun i j ↦ le_trans (by positivity) (hlo i j),
    hflat, ⟨hp, one_ne_zero, by simpa using hlo⟩, hsym⟩
  obtain ⟨b, g, hg⟩ := ht.exists_isRightEdge
  obtain ⟨c, hu, hn⟩ := hb.normalized
  obtain ⟨d, -, hn'⟩ := EdgeBound.normalized
    (exists_rightEdge_certificate hp ht.isVarianceProfileWithBoundedSolution hg)
  have hu' (i) : c.u i ≤ Φ + 1 := (hu i).trans (le_add_of_nonneg_right zero_le_one)
  have hc := factors hs c hu' hn
  have hi := first hs ht c d hn (fun i ↦ (hc i).2.1) (fun i ↦ (hc i).2.2.2.1)
    hr hr₀ (le_min_iff.mp hr').1
  have hsmall : B * √r ≤ 1 / (M * (M + 1)) := by
    rw [mul_comm, ← le_div_iff₀ hB]
    exact Real.sqrt_le_iff.2 ⟨by positivity, (le_min_iff.mp hr').2⟩
  have hv (i) : d.u i ≤ Φ + 1 :=
    (transfer (c.pos i) (hc i).2.1 ((hi i).trans hsmall)).trans (by gcongr; exact hu i)
  have hd := factors ht d hv hn'
  have hloc := abs_sub_le_of_certificates hs.symm ht.symm c d (fun i ↦ (hc i).2.1)
    (fun i ↦ (hd i).2.1) hr
  have hratio := compare hs ht c d hn hn' hu'
    (fun i ↦ ⟨(hc i).1, (hc i).2.1, (hc i).2.2.1, (hc i).2.2.2.1⟩)
    (fun i ↦ ⟨(hd i).1, (hd i).2.1, (hd i).2.2.1, (hd i).2.2.2.1, (hd i).2.2.2.2.2⟩)
    hr hr₀ hi
  have h₁ := he.scale_pow_mul_sum_eq_card hp hs c hn
  have h₂ := hg.scale_pow_mul_sum_eq_card hp ht d hn'
  have hx (i) := (hc i).2.2.2.2.1
  have hy (i) := (hd i).2.2.2.2.1
  refine ⟨b, g, ⟨d, hv⟩, hg, hloc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr₀.le),
    le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hr₀.le)⟩
  rw [mul_assoc, abs_sub_le_iff]
  exact ⟨scale_crossing hM₀ hx hy hg.pos h₁ h₂ hratio,
    scale_crossing hM₀ hy hx he.pos h₂ h₁ (fun i ↦ by rw [abs_sub_comm]; exact hratio i)⟩

end RandomMatrix

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import ProbLib.Analysis.Stieltjes.RegularData

import Architect
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Order.Interval.Finset.Fin

/-!
# A path between two rigid sequences

Two decreasing sequences `V` and `V'` of `n` real numbers with the same value at a label `i`, for
instance two ordered spectra after a shift, are joined by a path `Z ν`, `0 ≤ ν ≤ 1`. If both
sequences have the same density `ϱ` at the label `i`, then the velocity of the path vanishes
quadratically at `V i`, up to the rigidity error `e`, and `Z ν` is regular near `V i` uniformly in
`ν`. Labels near `i` move on straight lines. For the other labels the reciprocal of the distance to
`V i` moves on a straight line, so that arbitrarily large entries are allowed.

## Main definitions

* `RandomMatrix.IsRigidNear`: the numbers `V l` with labels near `i` are spaced like quantiles of a
  density that has the value `ϱ` at `V i`, up to the error `e`.

## Main statements

* `RandomMatrix.IsRigidNear.of_antitone`: a decreasing sequence close to quantiles is rigid.
* `RandomMatrix.exists_coupling_path`: the path.

## Tags

rigidity, eigenvalue, coupling, interpolation
-/

@[expose] public section

open Finset

namespace RandomMatrix

variable {n : ℕ} {V V' Z : Fin n → ℝ} {i : Fin n} {ϱ c₁ c C e : ℝ}

/-- The numbers `V l`, in decreasing order up to the error `e`, are rigid near the label `i`. The
labels with `|l - i| ≤ c₁ * n` are called near; they must all exist, so that `i` is in the bulk.
Differences of near numbers are comparable to the differences of their labels divided by `n`. The
expansion at `V i` has the slope `1 / ϱ` of the quantiles of a density with value `ϱ` at `V i` and a
quadratic error. Numbers with other labels have distance at least `c` from `V i`, on the correct side;
nothing else is assumed about them. For `0 ≤ c₁` the case `k = l = i` shows that `0 ≤ e`. For
`ϱ = 0` the slope is `0` by convention. -/
@[blueprint "def:rigid-near"
  (title := /-- Rigid sequences -/)
  (statement := /-- Let $V_0,\dots,V_{n-1}$ be real, $i$ a label and $\varrho,c_1,c,C,e$ real numbers. Call a label $l$ near if $|l-i|\le c_1n$. The sequence is rigid near the label $i$ with density $\varrho$ and error $e$ if (1) $c_1n\le i<n-c_1n$; (2) $c\frac{l-k}n-e\le V_k-V_l\le C\frac{l-k}n+e$ for near labels $k\le l$; (3) $\big|V_i-V_l-\frac{l-i}{n\varrho}\big|\le C\big(\frac{l-i}n\big)^2+e$ for near labels $l$; (4) $V_l\ge V_i+c$ for $l<i-c_1n$ and $V_l\le V_i-c$ for $l>i+c_1n$. -/)]
structure IsRigidNear (V : Fin n → ℝ) (i : Fin n) (ϱ c₁ c C e : ℝ) : Prop where
  /-- The near labels on the left exist. -/
  le_label : c₁ * n ≤ i
  /-- The near labels on the right exist. -/
  label_lt : i + c₁ * n < n
  /-- Near numbers are not closer than their labels indicate. -/
  le_sub : ∀ k l : Fin n, |(k : ℝ) - i| ≤ c₁ * n → |(l : ℝ) - i| ≤ c₁ * n → k ≤ l →
    c * ((l - k) / n) - e ≤ V k - V l
  /-- Near numbers are not farther apart than their labels indicate. -/
  sub_le : ∀ k l : Fin n, |(k : ℝ) - i| ≤ c₁ * n → |(l : ℝ) - i| ≤ c₁ * n → k ≤ l →
    V k - V l ≤ C * ((l - k) / n) + e
  /-- The expansion at the label `i`. -/
  abs_sub_le : ∀ l : Fin n, |(l : ℝ) - i| ≤ c₁ * n →
    |V i - V l - (l - i) / (n * ϱ)| ≤ C * ((l - i) / n) ^ 2 + e
  /-- The gap on the left. -/
  le_sub_left : ∀ l : Fin n, (l : ℝ) < i - c₁ * n → c ≤ V l - V i
  /-- The gap on the right. -/
  le_sub_right : ∀ l : Fin n, i + c₁ * n < l → c ≤ V i - V l

/-! ### Regularity of sequences with regular spacings -/

/-- The labels at distance `⌊c₁ * n⌋` from `i` are near, and their numbers are far from `V i`. -/
@[blueprint "lem:rigid-end-labels"
  (title := /-- The last near labels -/)
  (statement := /-- Let $0<c_1$, $0\le c$ and let $V$ satisfy (1) and the lower bound in (2) of \cref{def:rigid-near}. There are near labels $p\le i\le q$ with $V_p\ge V_i+cc_1-\frac cn-e$ and $V_q\le V_i-cc_1+\frac cn+e$ such that every near label $l$ satisfies $p\le l\le q$. -/)
  (proof := /-- Take $p=i-\lfloor c_1n\rfloor$ and $q=i+\lfloor c_1n\rfloor$. -/)
  (latexEnv := "lemma")]
private theorem exists_end_labels (hc₁ : 0 < c₁) (hc : 0 ≤ c) (hi : c₁ * n ≤ i)
    (hi' : i + c₁ * n < n)
    (h : ∀ k l : Fin n, |(k : ℝ) - i| ≤ c₁ * n → |(l : ℝ) - i| ≤ c₁ * n → k ≤ l →
      c * ((l - k) / n) - e ≤ V k - V l) :
    ∃ p q : Fin n, |(p : ℝ) - i| ≤ c₁ * n ∧ |(q : ℝ) - i| ≤ c₁ * n ∧
      c * c₁ - c / n - e ≤ V p - V i ∧ c * c₁ - c / n - e ≤ V i - V q ∧
        ∀ l : Fin n, |(l : ℝ) - i| ≤ c₁ * n → p ≤ l ∧ l ≤ q := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have h0 : 0 ≤ c₁ * n := by positivity
  set M := ⌊c₁ * n⌋₊
  have hM : (M : ℝ) ≤ c₁ * n := Nat.floor_le h0
  have hM' : c₁ * n < M + 1 := Nat.lt_floor_add_one _
  have hp : M ≤ (i : ℕ) := by exact_mod_cast hM.trans hi
  have hq : (i : ℕ) + M < n := by
    exact_mod_cast (show ((i : ℕ) : ℝ) + M < n by linarith)
  have hi0 : |((i : ℕ) : ℝ) - i| ≤ c₁ * n := by simpa using h0
  have hpc : (((⟨i - M, by omega⟩ : Fin n) : ℕ) : ℝ) = i - M := by
    push_cast [Nat.cast_sub hp]; rfl
  have hqc : (((⟨i + M, hq⟩ : Fin n) : ℕ) : ℝ) = i + M := by push_cast; rfl
  have hdiv : c * c₁ - c / n ≤ c * (M / n) := by
    rw [show c * c₁ - c / n = c * ((c₁ * n - 1) / n) by field_simp]
    gcongr
    linarith
  have hpn : |(((⟨i - M, by omega⟩ : Fin n) : ℕ) : ℝ) - i| ≤ c₁ * n := by
    rw [hpc, abs_le]; constructor <;> linarith
  have hqn : |(((⟨i + M, hq⟩ : Fin n) : ℕ) : ℝ) - i| ≤ c₁ * n := by
    rw [hqc, abs_le]; constructor <;> linarith
  refine ⟨⟨i - M, by omega⟩, ⟨i + M, hq⟩, hpn, hqn, ?_, ?_, fun l hl ↦ ?_⟩
  · have := h _ i hpn hi0 (Fin.mk_le_of_le_val (Nat.sub_le _ _))
    rw [hpc, sub_sub_cancel] at this
    linarith
  · have := h i _ hi0 hqn (Fin.le_def.2 (Nat.le_add_right _ _))
    rw [hqc, add_sub_cancel_left] at this
    linarith
  · have h₁ : ((l : ℕ) : ℝ) ≤ i + c₁ * n := by linarith [(abs_le.1 hl).2]
    have h₂ : ((i : ℕ) : ℝ) ≤ l + c₁ * n := by linarith [(abs_le.1 hl).1]
    have h₃ : ((l : ℕ) : ℝ) < ((i + M + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h₄ : ((i : ℕ) : ℝ) < ((l + M + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h₅ := Nat.cast_lt.1 h₃
    have h₆ := Nat.cast_lt.1 h₄
    exact ⟨Fin.le_def.2 (by change (i : ℕ) - M ≤ l; omega),
      Fin.le_def.2 (by change (l : ℕ) ≤ i + M; omega)⟩

/-- An interval contains at most the expected number of members of a sequence with regular spacings. -/
@[blueprint "lem:spacing-count-upper"
  (title := /-- Upper bound for the number of members -/)
  (statement := /-- Let $c>0$, and let $c\frac{l-k}n-e\le Z_k-Z_l$ for all $k\le l$ in a set $S$ of labels with $a\le Z_l\le b$ for $l\in S$. If $e\le b-a$ and $\frac1n\le b-a$, then $\frac1n|S|\le(\frac2c+1)(b-a)$. -/)
  (proof := /-- Apply the hypothesis to the smallest and the largest label in $S$. -/)
  (latexEnv := "lemma")]
private theorem card_le_of_le_sub {S : Finset (Fin n)} {a b : ℝ} (hc : 0 < c)
    (h : ∀ k ∈ S, ∀ l ∈ S, k ≤ l → c * ((l - k) / n) - e ≤ Z k - Z l)
    (hS : ∀ l ∈ S, a ≤ Z l ∧ Z l ≤ b) (he : e ≤ b - a) (hn : (n : ℝ)⁻¹ ≤ b - a) :
    (n : ℝ)⁻¹ * #S ≤ (2 / c + 1) * (b - a) := by
  have hab : 0 ≤ b - a := le_trans (by positivity) hn
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero, mul_zero]; positivity
  have hpq := S.min'_le _ (S.max'_mem hne)
  have h₁ := h _ (S.min'_mem hne) _ (S.max'_mem hne) hpq
  have h₂ := hS _ (S.min'_mem hne)
  have h₃ := hS _ (S.max'_mem hne)
  set p := S.min' hne
  set q := S.max' hne
  have h₄ : #S ≤ (q : ℕ) + 1 - p := by
    rw [← Fin.card_Icc]
    exact card_le_card fun l hl ↦ Finset.mem_Icc.2 ⟨S.min'_le l hl, S.le_max' l hl⟩
  have h₅ : (#S : ℝ) ≤ q - p + 1 := by
    have : #S + (p : ℕ) ≤ q + 1 := by have := Fin.le_def.1 hpq; omega
    have : (#S : ℝ) + p ≤ q + 1 := by exact_mod_cast this
    linarith
  have h₆ : ((q : ℝ) - p) / n ≤ 2 / c * (b - a) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
  calc _ ≤ (n : ℝ)⁻¹ * (q - p + 1) := by gcongr
    _ = (q - p) / n + (n : ℝ)⁻¹ := by ring
    _ ≤ _ := by linarith

/-- An interval contains at least the expected number of members of a sequence with regular spacings
that has members on both sides of it. -/
@[blueprint "lem:spacing-count-lower"
  (title := /-- Lower bound for the number of members -/)
  (statement := /-- Let $c\ge0$, $C>0$, let $T$ be an interval of labels, and let $c\frac{l-k}n-e\le Z_k-Z_l\le C\frac{l-k}n+e$ for $k\le l$ in $T$. Let some $Z_l$ with $l\in T$ be larger than $b$ and some be smaller than $a$. If $4e\le b-a$ and $\frac{4C}n\le b-a$, then $\frac1n\#\{l:a\le Z_l\le b\}\ge\frac1{2C}(b-a)$. -/)
  (proof := /-- Let $p$ be the last label in $T$ with $Z_p>b$ and $q$ the first with $Z_q<a$. The lower bound gives $p<q$, all labels between them count, and $q-p\ge\frac nC(b-a-e)$ by the upper bound. -/)
  (latexEnv := "lemma")]
private theorem le_card_of_sub_le {T : Finset (Fin n)} {a b : ℝ} (hc : 0 ≤ c) (hC : 0 < C)
    (hT : ∀ k ∈ T, ∀ l ∈ T, ∀ m, k ≤ m → m ≤ l → m ∈ T)
    (h : ∀ k ∈ T, ∀ l ∈ T, k ≤ l → c * ((l - k) / n) - e ≤ Z k - Z l)
    (h' : ∀ k ∈ T, ∀ l ∈ T, k ≤ l → Z k - Z l ≤ C * ((l - k) / n) + e)
    (hb : ∃ l ∈ T, b < Z l) (ha : ∃ l ∈ T, Z l < a) (hab : 0 < b - a) (he : 4 * e ≤ b - a)
    (hn : 4 * C * (n : ℝ)⁻¹ ≤ b - a) :
    1 / (2 * C) * (b - a) ≤ (n : ℝ)⁻¹ * #{l | a ≤ Z l ∧ Z l ≤ b} := by
  have hne₁ : (T.filter (b < Z ·)).Nonempty := by simpa [Finset.Nonempty] using hb
  have hne₂ : (T.filter (Z · < a)).Nonempty := by simpa [Finset.Nonempty] using ha
  have hp := mem_filter.1 ((T.filter (b < Z ·)).max'_mem hne₁)
  have hq := mem_filter.1 ((T.filter (Z · < a)).min'_mem hne₂)
  have hpm := (T.filter (b < Z ·)).le_max'
  have hqm := (T.filter (Z · < a)).min'_le
  set p := (T.filter (b < Z ·)).max' hne₁
  set q := (T.filter (Z · < a)).min' hne₂
  have hpq : p < q := by
    by_contra hqp
    have h₁ := h q hq.1 p hp.1 (not_lt.1 hqp)
    have h₂ : 0 ≤ c * (((p : ℕ) - (q : ℕ) : ℝ) / n) := by
      have : ((q : ℕ) : ℝ) ≤ p := Nat.cast_le.2 (Fin.le_def.1 (not_lt.1 hqp))
      have : (0 : ℝ) ≤ (p : ℕ) - (q : ℕ) := by linarith
      positivity
    linarith [hp.2, hq.2]
  have h₁ := h' p hp.1 q hq.1 hpq.le
  have h₂ : (q : ℕ) - p - 1 ≤ #{l | a ≤ Z l ∧ Z l ≤ b} := by
    rw [← Fin.card_Ioo]
    refine card_le_card fun l hl ↦ ?_
    obtain ⟨hl₁, hl₂⟩ := Finset.mem_Ioo.1 hl
    have hlT := hT p hp.1 q hq.1 l hl₁.le hl₂.le
    refine mem_filter.2 ⟨mem_univ _, not_lt.1 fun hl ↦ ?_, not_lt.1 fun hl ↦ ?_⟩
    · exact (hqm l (mem_filter.2 ⟨hlT, hl⟩)).not_gt hl₂
    · exact (hpm l (mem_filter.2 ⟨hlT, hl⟩)).not_gt hl₁
  have h₃ : (q : ℝ) - p - 1 ≤ #{l | a ≤ Z l ∧ Z l ≤ b} := by
    have h₄ : (q : ℕ) ≤ #{l | a ≤ Z l ∧ Z l ≤ b} + p + 1 := by omega
    have : ((q : ℕ) : ℝ) ≤ #{l | a ≤ Z l ∧ Z l ≤ b} + p + 1 := by exact_mod_cast h₄
    linarith
  calc 1 / (2 * C) * (b - a) = (b - a - (b - a) / 4 - (b - a) / 4) / C := by field_simp; ring
    _ ≤ (C * ((q - p) / n) + e - e - C * (n : ℝ)⁻¹) / C := by
        refine div_le_div_of_nonneg_right ?_ hC.le
        linarith [hp.2, hq.2]
    _ = (n : ℝ)⁻¹ * (q - p - 1) := by field_simp; ring
    _ ≤ _ := by gcongr

/-- A sequence with regular spacings near the label `i`, and no other members near its value there,
is regular. -/
@[blueprint "lem:regular-of-spacing"
  (title := /-- Regularity from regular spacings -/)
  (statement := /-- Let $c_1,c,C>0$ and $c_0=\frac12\min(c,cc_1)$. Let $Z$ satisfy (1) and (2) of \cref{def:rigid-near}, and $|Z_l-Z_i|\ge c$ for labels that are not near. If $4(1+c+C)(e+\frac1n)\le\ell$, then $Z$ is regular near $Z_i$ on the window of size $c_0$ down to the scale $\ell$, with constants $\frac1{2C}$ and $\frac2c+1$, \cref{def:regular-near}. -/)
  (proof := /-- An interval in the window contains only numbers with near labels. The numbers of \cref{lem:rigid-end-labels} lie on both sides of it. Use \cref{lem:spacing-count-upper,lem:spacing-count-lower}. -/)
  (latexEnv := "lemma")]
private theorem isRegularNear_of_spacing (hc₁ : 0 < c₁) (hc : 0 < c) (hC : 0 < C)
    (hi : c₁ * n ≤ i) (hi' : i + c₁ * n < n)
    (h : ∀ k l : Fin n, |(k : ℝ) - i| ≤ c₁ * n → |(l : ℝ) - i| ≤ c₁ * n → k ≤ l →
      c * ((l - k) / n) - e ≤ Z k - Z l)
    (h' : ∀ k l : Fin n, |(k : ℝ) - i| ≤ c₁ * n → |(l : ℝ) - i| ≤ c₁ * n → k ≤ l →
      Z k - Z l ≤ C * ((l - k) / n) + e)
    (hfar : ∀ l : Fin n, ¬|(l : ℝ) - i| ≤ c₁ * n → c ≤ |Z l - Z i|) {ℓ : ℝ}
    (hℓ : 4 * (1 + c + C) * (e + (n : ℝ)⁻¹) ≤ ℓ) :
    IsRegularNear Z (Z i) (min c (c * c₁) / 2) (1 / (2 * C)) (2 / c + 1) ℓ := by
  intro a b ha hb hab
  have hn : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 i.pos)
  have hi0 : |((i : ℕ) : ℝ) - i| ≤ c₁ * n := by
    rw [sub_self, abs_zero]; positivity
  have he : 0 ≤ e := by
    have := h i i hi0 hi0 le_rfl
    simpa using this
  have hm : 0 < min c (c * c₁) := lt_min hc (by positivity)
  have hm₁ := min_le_left c (c * c₁)
  have hm₂ := min_le_right c (c * c₁)
  have e₁ : 4 * (1 + c + C) * (e + (n : ℝ)⁻¹) = 4 * e + 4 * (n : ℝ)⁻¹ + 4 * (c * e) +
    4 * (c * (n : ℝ)⁻¹) + 4 * (C * e) + 4 * (C * (n : ℝ)⁻¹) := by ring
  have p₁ : 0 ≤ c * e := by positivity
  have p₂ : 0 < c * (n : ℝ)⁻¹ := by positivity
  have p₃ : 0 ≤ C * e := by positivity
  have p₄ : 0 < C * (n : ℝ)⁻¹ := by positivity
  rw [Fintype.card_fin]
  constructor
  · obtain ⟨p, q, hp, hq, hpi, hqi, -⟩ := exists_end_labels hc₁ hc.le hi hi' h
    rw [div_eq_mul_inv] at hpi hqi
    refine le_card_of_sub_le (T := {l | |(l : ℝ) - i| ≤ c₁ * n}) (e := e) hc.le hC ?_ ?_ ?_
      ⟨p, by simpa using hp, by linarith⟩ ⟨q, by simpa using hq, by linarith⟩ (by linarith)
      (by linarith) (by linarith)
    · intro k hk l hl m hkm hml
      simp only [mem_filter, mem_univ, true_and, abs_le] at hk hl ⊢
      have h₁ : ((k : ℕ) : ℝ) ≤ m := Nat.cast_le.2 hkm
      have h₂ : ((m : ℕ) : ℝ) ≤ l := Nat.cast_le.2 hml
      constructor <;> linarith
    · exact fun k hk l hl ↦ h k l (by simpa using hk) (by simpa using hl)
    · exact fun k hk l hl ↦ h' k l (by simpa using hk) (by simpa using hl)
  · have hnear (l : Fin n) (hl : l ∈ ({l | a ≤ Z l ∧ Z l ≤ b} : Finset (Fin n))) :
        |(l : ℝ) - i| ≤ c₁ * n := by
      by_contra hl'
      have h₁ := (mem_filter.1 hl).2
      have h₂ : |Z l - Z i| ≤ min c (c * c₁) / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith [hfar l hl']
    exact card_le_of_le_sub hc (fun k hk l hl ↦ h k l (hnear k hk) (hnear l hl))
      (fun l hl ↦ (mem_filter.1 hl).2) (by linarith) (by linarith)

/-! ### Sequences close to quantiles -/

/-- A decreasing sequence that is close to quantiles is rigid. Here `γ` stands for the quantiles, and
only near labels matter. The gap at the other labels follows from monotonicity. -/
@[blueprint "lem:rigid-of-quantiles"
  (title := /-- Sequences close to quantiles are rigid -/)
  (statement := /-- Let $c_1,c>0$, $c_1n\le i<n-c_1n$, and let $V$ be decreasing. Let $\gamma_l$ be numbers with $c\frac{l-k}n\le\gamma_k-\gamma_l\le C\frac{l-k}n$, $|V_l-\gamma_l|\le e$ and $|\gamma_i-\gamma_l-\frac{l-i}{n\varrho}|\le C(\frac{l-i}n)^2+e$ for labels $k\le l$ at distance at most $c_1n$ from $i$. If $2e+\frac cn\le\frac12cc_1$, then $V$ is rigid near $i$ with density $\varrho$ and error $3e$, \cref{def:rigid-near}, where $c$ is replaced by $\frac12cc_1$. -/)
  (proof := /-- The triangle inequality gives the statements for near labels. For the others compare with the numbers of \cref{lem:rigid-end-labels}. -/)
  (latexEnv := "lemma")]
theorem IsRigidNear.of_antitone {γ : Fin n → ℝ} (hc₁ : 0 < c₁) (hc : 0 < c) (hV : Antitone V)
    (hi : c₁ * n ≤ i) (hi' : i + c₁ * n < n)
    (hγ : ∀ k l : Fin n, |(k : ℝ) - i| ≤ c₁ * n → |(l : ℝ) - i| ≤ c₁ * n → k ≤ l →
      c * ((l - k) / n) ≤ γ k - γ l ∧ γ k - γ l ≤ C * ((l - k) / n))
    (hVγ : ∀ l : Fin n, |(l : ℝ) - i| ≤ c₁ * n → |V l - γ l| ≤ e)
    (hϱ : ∀ l : Fin n, |(l : ℝ) - i| ≤ c₁ * n →
      |γ i - γ l - (l - i) / (n * ϱ)| ≤ C * ((l - i) / n) ^ 2 + e)
    (he : 2 * e + c / n ≤ c * c₁ / 2) : IsRigidNear V i ϱ c₁ (c * c₁ / 2) C (3 * e) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have hi0 : |((i : ℕ) : ℝ) - i| ≤ c₁ * n := by
    rw [sub_self, abs_zero]; positivity
  have he0 : 0 ≤ e := (abs_nonneg _).trans (hVγ i hi0)
  have hsp (k l : Fin n) (hk : |(k : ℝ) - i| ≤ c₁ * n) (hl : |(l : ℝ) - i| ≤ c₁ * n)
      (hkl : k ≤ l) : c * ((l - k) / n) - 2 * e ≤ V k - V l := by
    linarith [(hγ k l hk hl hkl).1, (abs_le.1 (hVγ k hk)).1, (abs_le.1 (hVγ l hl)).2]
  obtain ⟨p, q, hp, hq, hpi, hqi, hpq⟩ := exists_end_labels hc₁ hc.le hi hi' hsp
  have hc₁1 : c₁ ≤ 1 := by
    by_contra hlt
    have : n < c₁ * n := by nlinarith [not_le.1 hlt]
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    linarith
  refine ⟨hi, hi', fun k l hk hl hkl ↦ ?_, fun k l hk hl hkl ↦ ?_, fun l hl ↦ ?_, fun l hl ↦ ?_,
    fun l hl ↦ ?_⟩
  · refine le_trans ?_ (hsp k l hk hl hkl)
    have h₁ : (0 : ℝ) ≤ ((l : ℕ) - (k : ℕ)) / n :=
      div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hkl)) hn.le
    have h₂ : c * c₁ / 2 ≤ c := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h₂ h₁]
  · linarith [(hγ k l hk hl hkl).2, (abs_le.1 (hVγ k hk)).2, (abs_le.1 (hVγ l hl)).1]
  · have h₁ := abs_le.1 (hϱ l hl)
    have h₂ := abs_le.1 (hVγ l hl)
    have h₃ := abs_le.1 (hVγ i hi0)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h₁ : l ≤ p := Fin.le_def.2 ((Nat.cast_le (α := ℝ)).1 (by linarith [(abs_le.1 hp).1]))
    linarith [hV h₁]
  · have h₁ : q ≤ l := Fin.le_def.2 ((Nat.cast_le (α := ℝ)).1 (by linarith [(abs_le.1 hq).2]))
    linarith [hV h₁]

/-! ### The path -/

/-- The path: linear for near labels, linear in the reciprocal of the distance to `V i` for the other
labels. -/
@[blueprint "def:coupling-path"
  (title := /-- The path -/)
  (statement := /-- $Z^\nu_l=(1-\nu)V_l+\nu V^\prime_l$ if $|l-i|\le c_1n$, and otherwise $\frac1{Z^\nu_l-V_i}=\frac{1-\nu}{V_l-V_i}+\frac\nu{V^\prime_l-V_i}$. -/)]
private noncomputable def path (V V' : Fin n → ℝ) (i : Fin n) (c₁ ν : ℝ) (l : Fin n) : ℝ :=
  if |(l : ℝ) - i| ≤ c₁ * n then (1 - ν) * V l + ν * V' l
  else V i + ((1 - ν) * (V l - V i)⁻¹ + ν * (V' l - V i)⁻¹)⁻¹

/-- The velocity of the path. -/
@[blueprint "def:coupling-velocity"
  (title := /-- The velocity -/)
  (statement := /-- $w^\nu_l=V^\prime_l-V_l$ if $|l-i|\le c_1n$, and otherwise $w^\nu_l=\big(\frac1{V_l-V_i}-\frac1{V^\prime_l-V_i}\big)(Z^\nu_l-V_i)^2$ with $Z^\nu$ from \cref{def:coupling-path}. -/)]
private noncomputable def velocity (V V' : Fin n → ℝ) (i : Fin n) (c₁ ν : ℝ) (l : Fin n) : ℝ :=
  if |(l : ℝ) - i| ≤ c₁ * n then V' l - V l
  else ((V l - V i)⁻¹ - (V' l - V i)⁻¹) * (path V V' i c₁ ν l - V i) ^ 2

/-- Interpolation of reciprocals stays away from zero. -/
@[blueprint "lem:reciprocal-interpolation"
  (title := /-- Interpolation of reciprocals -/)
  (statement := /-- If $x,y\ge c>0$ and $0\le\nu\le1$, then $d=\frac{1-\nu}x+\frac\nu y$ satisfies $0<d$ and $\frac1d\ge c$, and $|\frac1x-\frac1y|\le\frac1c$. -/)
  (proof := /-- $0<\frac1x,\frac1y\le\frac1c$. -/)
  (latexEnv := "lemma")]
private theorem interpolate_inv {x y ν : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) (h0 : 0 ≤ ν)
    (h1 : ν ≤ 1) : 0 < (1 - ν) * x⁻¹ + ν * y⁻¹ ∧ c ≤ ((1 - ν) * x⁻¹ + ν * y⁻¹)⁻¹ ∧
      |x⁻¹ - y⁻¹| ≤ c⁻¹ := by
  have hx' : 0 < x⁻¹ := inv_pos.2 (hc.trans_le hx)
  have hy' : 0 < y⁻¹ := inv_pos.2 (hc.trans_le hy)
  have hx₂ : x⁻¹ ≤ c⁻¹ := inv_anti₀ hc hx
  have hy₂ : y⁻¹ ≤ c⁻¹ := inv_anti₀ hc hy
  have hd : 0 < (1 - ν) * x⁻¹ + ν * y⁻¹ := by
    rcases h0.eq_or_lt with rfl | h
    · simpa using hx'
    · have := mul_nonneg (sub_nonneg.2 h1) hx'.le
      positivity
  refine ⟨hd, ?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
  rw [← inv_inv c]
  exact inv_anti₀ hd (by nlinarith)

/-- The path and its velocity at a label that is not near. -/
@[blueprint "lem:coupling-path-far"
  (title := /-- The path at the other labels -/)
  (statement := /-- Let $V,V^\prime$ be rigid near $i$, \cref{def:rigid-near}, with $c>0$ and $V_i=V^\prime_i$. Let $|l-i|>c_1n$ and $0\le\nu\le1$. For the path of \cref{def:coupling-path}, $Z^\nu_l-V_i\ge c$ if $l<i$ and $V_i-Z^\nu_l\ge c$ if $l>i$. Moreover, $\frac{1-\nu}{V_l-V_i}+\frac\nu{V^\prime_l-V_i}\ne0$ and $\big|\frac1{V_l-V_i}-\frac1{V^\prime_l-V_i}\big|\le\frac1c$. -/)
  (proof := /-- By \cref{lem:reciprocal-interpolation}, after a change of signs in the second case. -/)
  (latexEnv := "lemma")]
private theorem path_far (hc : 0 < c) (hV : IsRigidNear V i ϱ c₁ c C e)
    (hV' : IsRigidNear V' i ϱ c₁ c C e) (hVV' : V' i = V i) {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    {l : Fin n} (hl : ¬|(l : ℝ) - i| ≤ c₁ * n) :
    ((l : ℝ) < i - c₁ * n ∧ c ≤ path V V' i c₁ ν l - V i ∨
      i + c₁ * n < (l : ℝ) ∧ c ≤ V i - path V V' i c₁ ν l) ∧
      (1 - ν) * (V l - V i)⁻¹ + ν * (V' l - V i)⁻¹ ≠ 0 ∧
        |(V l - V i)⁻¹ - (V' l - V i)⁻¹| ≤ c⁻¹ := by
  rw [path, ite_eq_right hl, add_sub_cancel_left]
  rcases lt_abs.1 (not_le.1 hl) with h | h
  · have h' : i + c₁ * n < (l : ℝ) := by linarith
    have h₂ := hV'.le_sub_right l h'
    rw [hVV'] at h₂
    obtain ⟨g₁, g₂, g₃⟩ := interpolate_inv hc (hV.le_sub_right l h') h₂ hν.1 hν.2
    have e₁ : (V l - V i)⁻¹ = -(V i - V l)⁻¹ := by rw [← inv_neg, neg_sub]
    have e₂ : (V' l - V i)⁻¹ = -(V i - V' l)⁻¹ := by rw [← inv_neg, neg_sub]
    have e₃ : (1 - ν) * -(V i - V l)⁻¹ + ν * -(V i - V' l)⁻¹ =
        -((1 - ν) * (V i - V l)⁻¹ + ν * (V i - V' l)⁻¹) := by ring
    rw [e₁, e₂, e₃, inv_neg]
    refine ⟨.inr ⟨h', by linarith⟩, neg_ne_zero.2 g₁.ne', ?_⟩
    rwa [neg_sub_neg, abs_sub_comm]
  · have h' : (l : ℝ) < i - c₁ * n := by linarith
    have h₂ := hV'.le_sub_left l h'
    rw [hVV'] at h₂
    obtain ⟨g₁, g₂, g₃⟩ := interpolate_inv hc (hV.le_sub_left l h') h₂ hν.1 hν.2
    exact ⟨.inl ⟨h', g₂⟩, g₁.ne', g₃⟩

/-- Interpolation of reciprocals stays below the maximum. -/
@[blueprint "lem:reciprocal-interpolation-max"
  (title := /-- Interpolation of reciprocals, upper bound -/)
  (statement := /-- If $x,y>0$ and $0\le\nu\le1$, then $d=\frac{1-\nu}x+\frac\nu y$ satisfies $0<\frac1d\le\max(x,y)$. -/)
  (proof := /-- $\frac1x,\frac1y\ge\frac1{\max(x,y)}$. -/)
  (latexEnv := "lemma")]
private theorem inv_interpolate_le_max {x y ν : ℝ} (hx : 0 < x) (hy : 0 < y) (h0 : 0 ≤ ν)
    (h1 : ν ≤ 1) : 0 < ((1 - ν) * x⁻¹ + ν * y⁻¹)⁻¹ ∧
      ((1 - ν) * x⁻¹ + ν * y⁻¹)⁻¹ ≤ max x y := by
  have hm : 0 < max x y := lt_max_of_lt_left hx
  have hx₂ : (max x y)⁻¹ ≤ x⁻¹ := inv_anti₀ hx (le_max_left _ _)
  have hy₂ : (max x y)⁻¹ ≤ y⁻¹ := inv_anti₀ hy (le_max_right _ _)
  have h : (max x y)⁻¹ ≤ (1 - ν) * x⁻¹ + ν * y⁻¹ := by nlinarith
  refine ⟨inv_pos.2 ((inv_pos.2 hm).trans_le h), ?_⟩
  rw [← inv_inv (max x y)]
  exact inv_anti₀ (inv_pos.2 hm) h

/-- The path stays between its end points, in terms of the distance to `V i`. -/
@[blueprint "lem:coupling-path-max"
  (title := /-- The path stays between its end points -/)
  (statement := /-- Let $V,V^\prime$ be rigid near $i$, \cref{def:rigid-near}, with $c>0$ and $V_i=V^\prime_i$. For $0\le\nu\le1$ and all $l$ the path of \cref{def:coupling-path} satisfies $|Z^\nu_l-V_i|\le\max(|V_l-V_i|,|V^\prime_l-V_i|)$. -/)
  (proof := /-- For near labels $Z^\nu_l$ is a convex combination. For the others use \cref{lem:reciprocal-interpolation-max}, after a change of signs if $l>i$. -/)
  (latexEnv := "lemma")]
private theorem abs_path_sub_le (hc : 0 < c) (hV : IsRigidNear V i ϱ c₁ c C e)
    (hV' : IsRigidNear V' i ϱ c₁ c C e) (hVV' : V' i = V i) {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (l : Fin n) : |path V V' i c₁ ν l - V i| ≤ max |V l - V i| |V' l - V i| := by
  by_cases hl : |(l : ℝ) - i| ≤ c₁ * n
  · rw [path, ite_eq_left hl, show (1 - ν) * V l + ν * V' l - V i =
      (1 - ν) * (V l - V i) + ν * (V' l - V i) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hν.1, abs_of_nonneg (sub_nonneg.2 hν.2)]
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left |V l - V i| |V' l - V i|)
      (sub_nonneg.2 hν.2)
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right |V l - V i| |V' l - V i|) hν.1
    linarith
  rw [path, ite_eq_right hl, add_sub_cancel_left]
  rcases lt_abs.1 (not_le.1 hl) with h | h
  · have h₁ := hc.trans_le (hV.le_sub_right l (by linarith))
    have h₂ := hc.trans_le (hV'.le_sub_right l (by linarith))
    rw [hVV'] at h₂
    obtain ⟨g₁, g₂⟩ := inv_interpolate_le_max h₁ h₂ hν.1 hν.2
    have e₁ : (V l - V i)⁻¹ = -(V i - V l)⁻¹ := by rw [← inv_neg, neg_sub]
    have e₂ : (V' l - V i)⁻¹ = -(V i - V' l)⁻¹ := by rw [← inv_neg, neg_sub]
    have e₃ : (1 - ν) * -(V i - V l)⁻¹ + ν * -(V i - V' l)⁻¹ =
        -((1 - ν) * (V i - V l)⁻¹ + ν * (V i - V' l)⁻¹) := by ring
    rw [e₁, e₂, e₃, inv_neg, abs_neg, abs_of_pos g₁, abs_sub_comm (V l), abs_sub_comm (V' l),
      abs_of_pos h₁, abs_of_pos h₂]
    exact g₂
  · have h₁ := hc.trans_le (hV.le_sub_left l (by linarith))
    have h₂ := hc.trans_le (hV'.le_sub_left l (by linarith))
    rw [hVV'] at h₂
    obtain ⟨g₁, g₂⟩ := inv_interpolate_le_max h₁ h₂ hν.1 hν.2
    rw [abs_of_pos g₁, abs_of_pos h₁, abs_of_pos h₂]
    exact g₂

/-- The velocity is the derivative of the path. -/
@[blueprint "lem:coupling-path-derivative"
  (title := /-- Derivative of the path -/)
  (statement := /-- Let $V,V^\prime$ be rigid near $i$, \cref{def:rigid-near}, with $c>0$ and $V_i=V^\prime_i$. For $0\le\nu\le1$ the path of \cref{def:coupling-path} has the derivative of \cref{def:coupling-velocity}. -/)
  (proof := /-- Differentiate. The denominators do not vanish by \cref{lem:coupling-path-far}. -/)
  (latexEnv := "lemma")]
private theorem hasDerivAt_path (hc : 0 < c) (hV : IsRigidNear V i ϱ c₁ c C e)
    (hV' : IsRigidNear V' i ϱ c₁ c C e) (hVV' : V' i = V i) {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (l : Fin n) : HasDerivAt (path V V' i c₁ · l) (velocity V V' i c₁ ν l) ν := by
  have hlin (x y : ℝ) : HasDerivAt (fun ν : ℝ ↦ (1 - ν) * x + ν * y) (y - x) ν := by
    have h := (((hasDerivAt_id ν).const_sub 1).mul_const x).add ((hasDerivAt_id ν).mul_const y)
    refine h.congr_deriv (by ring)
  by_cases hl : |(l : ℝ) - i| ≤ c₁ * n
  · simp only [path, velocity, ite_eq_left hl]
    exact hlin _ _
  · obtain ⟨-, h₀, -⟩ := path_far hc hV hV' hVV' hν hl
    simp only [path, velocity, ite_eq_right hl, add_sub_cancel_left]
    refine (((hlin _ _).fun_inv h₀).const_add (V i)).congr_deriv ?_
    rw [inv_pow]
    ring

/-- The size of the velocity. -/
@[blueprint "lem:coupling-velocity-bound"
  (title := /-- Size of the velocity -/)
  (statement := /-- Let $V,V^\prime$ be rigid near $i$, \cref{def:rigid-near}, with $c>0$, $C\ge0$, $e\le1$ and $V_i=V^\prime_i$. For $0\le\nu\le1$ the numbers of \cref{def:coupling-path,def:coupling-velocity} satisfy $|w^\nu_l|\le\big(\frac{4C}{c^2}+2+\frac1c\big)\big(e+(Z^\nu_l-V_i)^2\big)$. -/)
  (proof := /-- Let $u=\frac{l-i}n$. For near labels the two expansions have the same slope, so $|w^\nu_l|\le2Cu^2+2e$, and $c|u|\le|Z^\nu_l-V_i|+e$. For the others use \cref{lem:coupling-path-far}. -/)
  (latexEnv := "lemma")]
private theorem abs_velocity_le (hc₁ : 0 ≤ c₁) (hc : 0 < c) (hC : 0 ≤ C) (he1 : e ≤ 1)
    (hV : IsRigidNear V i ϱ c₁ c C e)
    (hV' : IsRigidNear V' i ϱ c₁ c C e) (hVV' : V' i = V i) {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (l : Fin n) : |velocity V V' i c₁ ν l| ≤
      (4 * C / c ^ 2 + 2 + c⁻¹) * (e + (path V V' i c₁ ν l - V i) ^ 2) := by
  have hi0 : |((i : ℕ) : ℝ) - i| ≤ c₁ * n := by
    rw [sub_self, abs_zero]; positivity
  have he : 0 ≤ e := by simpa using hV.le_sub i i hi0 hi0 le_rfl
  by_cases hl : |(l : ℝ) - i| ≤ c₁ * n
  · set x := path V V' i c₁ ν l - V i with hx
    have hx' : x = (1 - ν) * (V l - V i) + ν * (V' l - V i) := by
      rw [hx, path, ite_eq_left hl]; ring
    rw [velocity, ite_eq_left hl]
    set u := ((l : ℝ) - i) / n with hu
    have h₁ := abs_le.1 (hV.abs_sub_le l hl)
    have h₂ := abs_le.1 (hV'.abs_sub_le l hl)
    rw [← hu, hVV'] at h₂
    rw [← hu] at h₁
    have h₃ : |V' l - V l| ≤ 2 * C * u ^ 2 + 2 * e := abs_le.2 ⟨by linarith, by linarith⟩
    have h₄ : c * |u| ≤ |x| + e := by
      have hconv {y a b : ℝ} (ha : y ≤ a) (hb : y ≤ b) : y ≤ (1 - ν) * a + ν * b := by
        nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 hν.2),
          mul_le_mul_of_nonneg_left hb hν.1]
      rcases le_total l i with hli | hli
      · have g₁ := hV.le_sub l i hl hi0 hli
        have g₂ := hV'.le_sub l i hl hi0 hli
        rw [hVV'] at g₂
        have hu0 : u ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 (Nat.cast_le.2 hli)) (Nat.cast_nonneg _)
        have e₁ : ((i : ℝ) - l) / n = -u := by rw [hu]; ring
        rw [e₁] at g₁ g₂
        have := hconv g₁ g₂
        rw [abs_of_nonpos hu0]
        linarith [le_abs_self x]
      · have g₁ := hV.le_sub i l hi0 hl hli
        have g₂ := hV'.le_sub i l hi0 hl hli
        rw [hVV'] at g₂
        have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hli)) (Nat.cast_nonneg _)
        have := hconv g₁ g₂
        rw [abs_of_nonneg hu0]
        linarith [neg_abs_le x]
    have h₅ : c ^ 2 * u ^ 2 ≤ 2 * (e + x ^ 2) := by
      have := pow_le_pow_left₀ (by positivity) h₄ 2
      rw [mul_pow, sq_abs] at this
      nlinarith [sq_nonneg (|x| - e), sq_abs x]
    have h₆ : u ^ 2 ≤ 2 / c ^ 2 * (e + x ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    calc _ ≤ 2 * C * (2 / c ^ 2 * (e + x ^ 2)) + 2 * e := h₃.trans (by gcongr)
      _ ≤ 2 * C * (2 / c ^ 2 * (e + x ^ 2)) + (2 + c⁻¹) * (e + x ^ 2) := by
          gcongr
          · linarith [inv_pos.2 hc]
          · linarith [sq_nonneg x]
      _ = _ := by ring
  · obtain ⟨-, -, h⟩ := path_far hc hV hV' hVV' hν hl
    rw [velocity, ite_eq_right hl, abs_mul, abs_sq]
    have : 0 ≤ 4 * C / c ^ 2 := by positivity
    exact mul_le_mul (by linarith) (by linarith) (sq_nonneg _) (by positivity)

/-- The path has regular spacings at the near labels. -/
@[blueprint "lem:coupling-path-spacing"
  (title := /-- Spacings of the path -/)
  (statement := /-- Let $V,V^\prime$ be rigid near $i$, \cref{def:rigid-near}, and $0\le\nu\le1$. Then the path of \cref{def:coupling-path} satisfies $c\frac{l-k}n-e\le Z^\nu_k-Z^\nu_l\le C\frac{l-k}n+e$ for near labels $k\le l$. -/)
  (proof := /-- It is a convex combination of $V$ and $V^\prime$ at these labels. -/)
  (latexEnv := "lemma")]
private theorem path_spacing (hV : IsRigidNear V i ϱ c₁ c C e) (hV' : IsRigidNear V' i ϱ c₁ c C e)
    {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1) {k l : Fin n} (hk : |(k : ℝ) - i| ≤ c₁ * n)
    (hl : |(l : ℝ) - i| ≤ c₁ * n) (hkl : k ≤ l) :
    c * ((l - k) / n) - e ≤ path V V' i c₁ ν k - path V V' i c₁ ν l ∧
      path V V' i c₁ ν k - path V V' i c₁ ν l ≤ C * ((l - k) / n) + e := by
  have h₁ := mul_le_mul_of_nonneg_left (hV.le_sub k l hk hl hkl) (sub_nonneg.2 hν.2)
  have h₂ := mul_le_mul_of_nonneg_left (hV'.le_sub k l hk hl hkl) hν.1
  have h₃ := mul_le_mul_of_nonneg_left (hV.sub_le k l hk hl hkl) (sub_nonneg.2 hν.2)
  have h₄ := mul_le_mul_of_nonneg_left (hV'.sub_le k l hk hl hkl) hν.1
  rw [path, path, ite_eq_left hk, ite_eq_left hl]
  constructor <;> linarith

/-- For decreasing sequences, a number of the path at distance less than `c` from `V i` has the
correct label. -/
@[blueprint "lem:coupling-path-order"
  (title := /-- Order of the path -/)
  (statement := /-- Let $V,V^\prime$ be decreasing and rigid near $i$, \cref{def:rigid-near}, with $c>0$ and $V_i=V^\prime_i$, and let $0\le\nu\le1$. If $|Z^\nu_k-V_i|<c$ for the path of \cref{def:coupling-path}, then $Z^\nu_l\ge Z^\nu_k$ for $l\le k$ and $Z^\nu_l\le Z^\nu_k$ for $l\ge k$. -/)
  (proof := /-- The label $k$ is near by \cref{lem:coupling-path-far}. For near labels $l$ take convex combinations. For the others use \cref{lem:coupling-path-far} again. -/)
  (latexEnv := "lemma")]
private theorem path_le_path (hc : 0 < c) (hV : IsRigidNear V i ϱ c₁ c C e)
    (hV' : IsRigidNear V' i ϱ c₁ c C e) (hVV' : V' i = V i) {ν : ℝ} (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (hVa : Antitone V) (hVa' : Antitone V') {k : Fin n} (hk : |path V V' i c₁ ν k - V i| < c)
    (l : Fin n) : (l ≤ k → path V V' i c₁ ν k ≤ path V V' i c₁ ν l) ∧
      (k ≤ l → path V V' i c₁ ν l ≤ path V V' i c₁ ν k) := by
  have hk' := abs_lt.1 hk
  have hkn : |(k : ℝ) - i| ≤ c₁ * n := by
    by_contra h
    rcases (path_far hc hV hV' hVV' hν h).1 with h | h <;> linarith [h.2]
  have hkn' := abs_le.1 hkn
  by_cases hl : |(l : ℝ) - i| ≤ c₁ * n
  · have hle {a b : Fin n} (h : a ≤ b) : (1 - ν) * V b + ν * V' b ≤ (1 - ν) * V a + ν * V' a :=
      add_le_add (mul_le_mul_of_nonneg_left (hVa h) (sub_nonneg.2 hν.2))
        (mul_le_mul_of_nonneg_left (hVa' h) hν.1)
    rw [path, path, ite_eq_left hkn, ite_eq_left hl]
    exact ⟨hle, hle⟩
  · rcases (path_far hc hV hV' hVV' hν hl).1 with h | h
    · refine ⟨fun _ ↦ by linarith [h.2], fun hkl ↦ ?_⟩
      have : (k : ℝ) ≤ l := Nat.cast_le.2 hkl
      linarith [h.1]
    · refine ⟨fun hkl ↦ ?_, fun _ ↦ by linarith [h.2]⟩
      have : (l : ℝ) ≤ k := Nat.cast_le.2 hkl
      linarith [h.1]

/-- **A path between two rigid sequences.** Let `V` and `V'` be rigid near the same label `i`, with the
same value `V i`, the same density and the error `e ≤ 1`. There is a continuously differentiable path
`Z` from `V` to `V'` with velocity `W` that is constant at the label `i`. Its velocity is at most
`K * (e + (Z ν l - V i) ^ 2)`, and `Z ν` is regular near `V i` down to the scale `K * (e + 1 / n)`,
uniformly in `ν`. Near labels keep their distance to `V i` up to constants, and if `V` and `V'` are
decreasing, then every number of `Z ν` in the window has the correct label. No number of `Z ν` is farther from `V i` than the
numbers of `V` and `V'` with the same label. The constants depend only on `c₁`, `c` and `C`. -/
@[blueprint "thm:coupling-path"
  (title := /-- A path between two rigid sequences -/)
  (statement := /-- Let $c_1,c,C>0$. There are $K,c_0,c^\prime,C^\prime>0$ such that the following holds for all $n$, $\varrho$ and $e\le1$. Let $V,V^\prime\in\mathbb R^n$ be rigid near the label $i$ with density $\varrho$, error $e$ and the constants $c_1,c,C$, \cref{def:rigid-near}, and let $V_i=V^\prime_i=E_0$. There is a path $Z^\nu\in\mathbb R^n$ with $Z^0=V$, $Z^1=V^\prime$ and $Z^\nu_i=E_0$ that has a continuous derivative $w^\nu$ for $0\le\nu\le1$, and for these $\nu$: (1) $|w^\nu_l|\le K\big(e+(Z^\nu_l-E_0)^2\big)$ for all $l$; (2) $Z^\nu$ is regular near $E_0$ on the window of size $c_0$ with constants $c^\prime,C^\prime$ down to every scale $\ell\ge K(e+\frac1n)$, \cref{def:regular-near}; (3) $|Z^\nu_l-E_0|\le C\frac{|l-i|}n+e$ for $|l-i|\le c_1n$; (4) if $V$ and $V^\prime$ are decreasing and $|Z^\nu_k-E_0|\le c_0$, then $Z^\nu_l\ge Z^\nu_k$ for $l\le k$ and $Z^\nu_l\le Z^\nu_k$ for $l\ge k$; (5) $|Z^\nu_l-E_0|\le\max(|V_l-E_0|,|V^\prime_l-E_0|)$ for all $l$. -/)
  (proof := /-- Take \cref{def:coupling-path,def:coupling-velocity}, with \cref{lem:coupling-path-derivative}. Then (1) is \cref{lem:coupling-velocity-bound}. The spacings at near labels are bounded by \cref{lem:coupling-path-spacing}, which gives (3), and the other labels keep the distance $c$ by \cref{lem:coupling-path-far}. So (2) is \cref{lem:regular-of-spacing}. (4) is \cref{lem:coupling-path-order}, and (5) is \cref{lem:coupling-path-max}. -/)
  (latexEnv := "theorem")]
theorem exists_coupling_path (hc₁ : 0 < c₁) (hc : 0 < c) (hC : 0 < C) :
    ∃ K > 0, ∃ c₀ > 0, ∃ c' > 0, ∃ C' > 0, ∀ {n : ℕ} {V V' : Fin n → ℝ} {i : Fin n} {ϱ e : ℝ},
      e ≤ 1 → IsRigidNear V i ϱ c₁ c C e → IsRigidNear V' i ϱ c₁ c C e → V' i = V i →
      ∃ Z W : ℝ → Fin n → ℝ, Z 0 = V ∧ Z 1 = V' ∧ (∀ ν, Z ν i = V i) ∧
        (∀ ν ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Z (W ν) ν) ∧ ContinuousOn W (Set.Icc 0 1) ∧
        ∀ ν ∈ Set.Icc (0 : ℝ) 1, (∀ l, |W ν l| ≤ K * (e + (Z ν l - V i) ^ 2)) ∧
          (∀ ℓ, K * (e + (n : ℝ)⁻¹) ≤ ℓ → IsRegularNear (Z ν) (V i) c₀ c' C' ℓ) ∧
          (∀ l : Fin n, |(l : ℝ) - i| ≤ c₁ * n → |Z ν l - V i| ≤ C * (|(l : ℝ) - i| / n) + e) ∧
          (Antitone V → Antitone V' → ∀ k l, |Z ν k - V i| ≤ c₀ →
            (l ≤ k → Z ν k ≤ Z ν l) ∧ (k ≤ l → Z ν l ≤ Z ν k)) ∧
          ∀ l, |Z ν l - V i| ≤ max |V l - V i| |V' l - V i| := by
  refine ⟨4 * C / c ^ 2 + 2 + c⁻¹ + 4 * (1 + c + C), by positivity, min c (c * c₁) / 2,
    half_pos (lt_min hc (by positivity)), 1 / (2 * C), by positivity, 2 / c + 1, by positivity, ?_⟩
  intro n V V' i ϱ e he1 hV hV' hVV'
  have hi0 : |((i : ℕ) : ℝ) - i| ≤ c₁ * n := by
    rw [sub_self, abs_zero]; positivity
  have he : 0 ≤ e := by simpa using hV.le_sub i i hi0 hi0 le_rfl
  have hd (ν : ℝ) (hν : ν ∈ Set.Icc (0 : ℝ) 1) (l : Fin n) := hasDerivAt_path hc hV hV' hVV' hν l
  have hZi (ν : ℝ) : path V V' i c₁ ν i = V i := by
    rw [path, ite_eq_left hi0, hVV']; ring
  have hsp₁ (ν : ℝ) (hν : ν ∈ Set.Icc (0 : ℝ) 1) (k l : Fin n) (hk : |(k : ℝ) - i| ≤ c₁ * n)
      (hl : |(l : ℝ) - i| ≤ c₁ * n) (hkl : k ≤ l) := (path_spacing hV hV' hν hk hl hkl).1
  have hsp₂ (ν : ℝ) (hν : ν ∈ Set.Icc (0 : ℝ) 1) (k l : Fin n) (hk : |(k : ℝ) - i| ≤ c₁ * n)
      (hl : |(l : ℝ) - i| ≤ c₁ * n) (hkl : k ≤ l) := (path_spacing hV hV' hν hk hl hkl).2
  refine ⟨path V V' i c₁, velocity V V' i c₁, ?_, ?_, hZi,
    fun ν hν ↦ hasDerivAt_pi.2 (hd ν hν), continuousOn_pi.2 fun l ↦ ?_,
    fun ν hν ↦ ⟨fun l ↦ ?_, fun ℓ hℓ ↦ ?_, fun l hl ↦ ?_, fun hVa hVa' k l hk ↦ ?_,
      abs_path_sub_le hc hV hV' hVV' hν⟩⟩
  · ext l
    by_cases hl : |(l : ℝ) - i| ≤ c₁ * n <;> simp [path, hl]
  · ext l
    by_cases hl : |(l : ℝ) - i| ≤ c₁ * n <;> simp [path, hl]
  · have hcont : ContinuousOn (path V V' i c₁ · l) (Set.Icc 0 1) :=
      fun ν hν ↦ (hd ν hν l).continuousAt.continuousWithinAt
    by_cases hl : |(l : ℝ) - i| ≤ c₁ * n
    · simp only [velocity, ite_eq_left hl]; exact continuousOn_const
    · simp only [velocity, ite_eq_right hl]
      exact continuousOn_const.mul ((hcont.sub continuousOn_const).pow 2)
  · refine (abs_velocity_le hc₁.le hc hC.le he1 hV hV' hVV' hν l).trans ?_
    have : 0 ≤ 4 * (1 + c + C) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [← hZi ν]
    refine isRegularNear_of_spacing hc₁ hc hC hV.le_label hV.label_lt (hsp₁ ν hν) (hsp₂ ν hν)
      (fun l hl ↦ ?_) (le_trans ?_ hℓ)
    · rw [hZi]
      rcases (path_far hc hV hV' hVV' hν hl).1 with h | h
      · exact h.2.trans (le_abs_self _)
      · rw [abs_sub_comm]; exact h.2.trans (le_abs_self _)
    · gcongr
      have : 0 ≤ 4 * C / c ^ 2 + 2 + c⁻¹ := by positivity
      linarith
  · rw [← hZi ν]
    have h0 {k l : Fin n} (h : k ≤ l) : 0 ≤ c * (((l : ℝ) - k) / n) :=
      mul_nonneg hc.le (div_nonneg (sub_nonneg.2 (Nat.cast_le.2 h)) (Nat.cast_nonneg _))
    have h1 {k l : Fin n} (h : k ≤ l) : 0 ≤ C * (((l : ℝ) - k) / n) :=
      mul_nonneg hC.le (div_nonneg (sub_nonneg.2 (Nat.cast_le.2 h)) (Nat.cast_nonneg _))
    rcases le_total l i with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 (Nat.cast_le.2 h) : (l : ℝ) - i ≤ 0), neg_sub]
      exact abs_le.2 ⟨by linarith [hsp₁ ν hν l i hl hi0 h, h0 h, h1 h], hsp₂ ν hν l i hl hi0 h⟩
    · rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h) : 0 ≤ (l : ℝ) - i), abs_sub_comm]
      exact abs_le.2 ⟨by linarith [hsp₁ ν hν i l hi0 hl h, h0 h, h1 h], hsp₂ ν hν i l hi0 hl h⟩
  · refine path_le_path hc hV hV' hVV' hν hVa hVa' (hk.trans_lt ?_) l
    linarith [min_le_left c (c * c₁)]

end RandomMatrix

end

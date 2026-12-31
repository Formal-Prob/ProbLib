/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.MixedDifference
public import ProbLib.LinearAlgebra.Resolvent.NearDiagonal

import Architect

/-!
# Mixed differences of Green functions of minors

Regard an entry of the Green function of a minor as a function of the set of removed rows. If the
Green functions are nearly diagonal with off-diagonal entries of size `ψ`, then a mixed difference
in the directions `A ≠ ∅` of an entry, or of an inverse diagonal entry, has size `ψ ^ (1 + |A|)`:
every additional direction gains a factor `ψ`. This is the deterministic half of fluctuation
averaging.

The constants depend only on `|A|` and on the constant `K` in `Matrix.IsNearDiagonal`.

## Main statements

* `Matrix.exists_forall_norm_mixedDiff_greenMinor_le`: entries and inverse diagonal entries.

## Tags

Green function, minor, finite difference, fluctuation averaging
-/

public section

open Finset

namespace Matrix

universe u

section Control

variable {α : Type*} [DecidableEq α] {ψ c e : ℝ} {D : Finset α} {m d b : ℕ} {f g : Finset α → ℂ}

/-- All mixed differences of `f` inside the cube `D`, with at most `m` directions, gain a factor `ψ`
for each direction. -/
private def Control (ψ : ℝ) (D : Finset α) (m : ℕ) (c : ℝ) (d : ℕ) (f : Finset α → ℂ) : Prop :=
  ∀ A V : Finset α, A ⊆ D → V ⊆ D → A.card ≤ m → ‖mixedDiff A f V‖ ≤ c * ψ ^ (d + A.card)

/-- Controlled functions can be multiplied, by the product rule. -/
private theorem Control.mul (hf : Control ψ D m c d f) (hg : Control ψ D m e b g) (hψ : 0 ≤ ψ)
    (hc : 0 ≤ c) (he : 0 ≤ e) : Control ψ D m (2 ^ m * (c * e)) (d + b) fun T ↦ f T * g T := by
  intro A V hA hV hm
  rw [mixedDiff_mul]
  calc _ ≤ ∑ _T ∈ A.powerset, c * e * ψ ^ (d + b + A.card) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun T hT ↦ ?_)
        have hT := mem_powerset.1 hT
        have hs : A \ T ⊆ A := sdiff_subset
        have h1 := hf T ((A \ T) ∪ V) (hT.trans hA) (union_subset (hs.trans hA) hV)
          ((card_le_card hT).trans hm)
        have h2 := hg (A \ T) V (hs.trans hA) hV ((card_le_card hs).trans hm)
        rw [norm_mul]
        refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq ?_
        have h3 := card_le_card hT
        rw [mul_mul_mul_comm, ← pow_add, card_sdiff_of_subset hT,
          show d + T.card + (b + (A.card - T.card)) = d + b + A.card by lia]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat, mul_assoc (2 ^ m)]
      gcongr
      norm_num

private theorem Control.mono_const (hf : Control ψ D m c d f) (hψ : 0 ≤ ψ) (h : c ≤ e) :
    Control ψ D m e d f :=
  fun A V hA hV hm ↦ (hf A V hA hV hm).trans (by gcongr)

private theorem Control.mono_set (hf : Control ψ D m c d f) {D' : Finset α} (h : D' ⊆ D) :
    Control ψ D' m c d f :=
  fun A V hA hV ↦ hf A V (hA.trans h) (hV.trans h)

private theorem Control.neg (hf : Control ψ D m c d f) : Control ψ D m c d fun T ↦ -f T := by
  intro A V hA hV hm
  rw [mixedDiff_neg, norm_neg]
  exact hf A V hA hV hm

private theorem Control.insert (hf : Control ψ D m c d f) {j : α} (hj : j ∈ D) :
    Control ψ (D.erase j) m c d fun T ↦ f (insert j T) := by
  intro A V hA hV hm
  have h : mixedDiff A (fun T ↦ f (Insert.insert j T)) V =
      mixedDiff A f (Insert.insert j V) := by
    simp [mixedDiff, union_insert]
  rw [h]
  exact hf A _ (hA.trans (erase_subset ..)) (insert_subset hj (hV.trans (erase_subset ..))) hm

/-- One difference creates two small factors, the others one factor each. -/
private theorem norm_mixedDiff_le_of_control (hψ : 0 ≤ ψ) (hc : 0 ≤ c)
    (hd : ∀ j ∈ D, Control ψ (D.erase j) m c 2 fun T ↦ f T - f (insert j T)) {A V : Finset α}
    (hA : A ⊆ D) (hV : V ⊆ D) (hne : A.Nonempty) (hm : A.card ≤ m + 1) :
    ‖mixedDiff A f V‖ ≤ c * ψ ^ (1 + A.card) := by
  obtain ⟨j, hj⟩ := hne
  by_cases hjV : j ∈ V
  · rw [mixedDiff_eq_zero_of_mem f V hj hjV, norm_zero]
    positivity
  have he := notMem_erase j A
  have hcard := card_erase_add_one hj
  have h1 := hd j (hA hj) (A.erase j) V (erase_subset_erase j hA) (subset_erase.2 ⟨hV, hjV⟩)
    (by lia)
  rwa [← mixedDiff_insert_eq_mixedDiff_sub f V he, insert_erase hj,
    show 2 + (A.erase j).card = 1 + A.card by lia] at h1

end Control

variable {n : Type u} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} {z : ℂ} {K ψ c : ℝ}
  {D : Finset n} {m : ℕ}

/-- The control of entries and inverse diagonal entries with at most `m` directions. -/
private structure Level (H : Matrix n n ℂ) (z : ℂ) (ψ : ℝ) (D : Finset n) (m : ℕ) (c : ℝ) :
    Prop where
  entry : ∀ a ∉ D, ∀ b ∉ D, a ≠ b → Control ψ D m c 1 fun T ↦ greenMinor H T z a b
  inv : ∀ a ∉ D, Control ψ D m c 0 fun T ↦ (greenMinor H T z a a)⁻¹

/-- The first difference of an entry or of an inverse diagonal entry is a product of controlled
functions, two of which are off-diagonal entries. -/
private theorem Level.sub_insert {j : n} (h : Level H z ψ D m c)
    (h' : Level H z ψ (D.erase j) m c) (hH : H.IsHermitian) (hz : z.im ≠ 0) (hψ : 0 ≤ ψ)
    (hc : 1 ≤ c) (hj : j ∈ D) {a : n} (ha : a ∉ D) :
    (∀ b ∉ D, Control ψ (D.erase j) m (2 ^ (4 * m) * c ^ 5) 2
      fun T ↦ greenMinor H T z a b - greenMinor H (insert j T) z a b) ∧
    Control ψ (D.erase j) m (2 ^ (4 * m) * c ^ 5) 2
      fun T ↦ (greenMinor H T z a a)⁻¹ - (greenMinor H (insert j T) z a a)⁻¹ := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  have hsub := erase_subset j D
  have hj' := notMem_erase j D
  have hne (b : n) (hb : b ∉ D) : j ≠ b := fun e ↦ hb (e ▸ hj)
  have h3 (b : n) (hb : b ∉ D) : Control ψ (D.erase j) m (2 ^ (2 * m) * c ^ 3) 2
      fun T ↦ greenMinor H T z a j * greenMinor H T z j b * (greenMinor H T z j j)⁻¹ := by
    have h1 := (h'.entry a (notMem_mono hsub ha) j hj' (hne a ha).symm).mul
      (h'.entry j hj' b (notMem_mono hsub hb) (hne b hb)) hψ hc0 hc0
    exact (h1.mul (h'.inv j hj') hψ (by positivity) hc0).mono_const hψ (by ring_nf; rfl)
  constructor
  · intro b hb
    have he : (fun T ↦ greenMinor H T z a b - greenMinor H (insert j T) z a b) = fun T ↦
        greenMinor H T z a j * greenMinor H T z j b * (greenMinor H T z j j)⁻¹ := by
      ext T
      rw [hH.greenMinor_sub_greenMinor_insert hz, div_eq_mul_inv]
    rw [he]
    refine (h3 b hb).mono_const hψ ?_
    gcongr <;> norm_num
  · have he : (fun T ↦ (greenMinor H T z a a)⁻¹ - (greenMinor H (insert j T) z a a)⁻¹) = fun T ↦
        -(greenMinor H T z a j * greenMinor H T z j a * (greenMinor H T z j j)⁻¹ *
          (greenMinor H T z a a)⁻¹ * (greenMinor H (insert j T) z a a)⁻¹) := by
      ext T
      rw [hH.inv_greenMinor_sub_inv_greenMinor_insert hz T (hne a ha).symm, div_eq_mul_inv,
        mul_inv, mul_inv]
      ring
    rw [he]
    have h4 := (h3 a ha).mul ((h.inv a ha).mono_set hsub) hψ (by positivity) hc0
    have h5 := h4.mul ((h.inv a ha).insert hj) hψ (by positivity) hc0
    exact h5.neg.mono_const hψ (by ring_nf; rfl)

/-- Control for every number of directions, by induction. -/
private theorem exists_level (K : ℝ) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧ ∀ {n : Type u} [Fintype n]
    [DecidableEq n] {H : Matrix n n ℂ} {z : ℂ} {ψ : ℝ} {D : Finset n}, H.IsHermitian → z.im ≠ 0 →
    0 ≤ ψ → ψ ≤ 1 → (∀ T ⊆ D, (greenMinor H T z).IsNearDiagonal K ψ) → Level H z ψ D m c := by
  induction m with
  | zero =>
    refine ⟨max 1 K, le_max_left .., fun {n} _ _ {H z ψ D} hH hz hψ hψ1 h ↦ ⟨?_, ?_⟩⟩
    · intro a ha b hb hab A V hA hV hm
      obtain rfl := card_eq_zero.1 (Nat.le_zero.1 hm)
      simp only [mixedDiff_empty, card_empty, add_zero, pow_one]
      exact ((h V hV).norm_offDiag_le a b hab).trans (le_mul_of_one_le_left hψ (le_max_left ..))
    · intro a ha A V hA hV hm
      obtain rfl := card_eq_zero.1 (Nat.le_zero.1 hm)
      simp only [mixedDiff_empty, card_empty, add_zero, pow_zero, mul_one]
      exact ((h V hV).norm_inv_diag_le a).trans (le_max_right ..)
  | succ m ih =>
    obtain ⟨c, hc, ih⟩ := ih
    have hc0 : 0 ≤ c := zero_le_one.trans hc
    have hcc : c ≤ 2 ^ (4 * m) * c ^ 5 :=
      (le_self_pow₀ hc (by norm_num)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    refine ⟨2 ^ (4 * m) * c ^ 5, hc.trans hcc, fun {n} _ _ {H z ψ D} hH hz hψ hψ1 h ↦ ?_⟩
    have hD := ih hH hz hψ hψ1 h
    have hD' (j : n) := ih hH hz hψ hψ1 fun T hT ↦ h T (hT.trans (erase_subset j D))
    refine ⟨fun a ha b hb hab A V hA hV hm ↦ ?_, fun a ha A V hA hV hm ↦ ?_⟩
    · by_cases hm' : A.card ≤ m
      · exact ((hD.entry a ha b hb hab).mono_const hψ hcc) A V hA hV hm'
      · exact norm_mixedDiff_le_of_control hψ (by positivity)
          (fun j hj ↦ (hD.sub_insert (hD' j) hH hz hψ hc hj ha).1 b hb) hA hV
          (card_pos.1 (by lia)) hm
    · by_cases hm' : A.card ≤ m
      · exact ((hD.inv a ha).mono_const hψ hcc) A V hA hV hm'
      · refine (norm_mixedDiff_le_of_control hψ (by positivity)
          (fun j hj ↦ (hD.sub_insert (hD' j) hH hz hψ hc hj ha).2) hA hV
          (card_pos.1 (by lia)) hm).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hψ hψ1 (by lia)) (by positivity)

/-- **Mixed differences of Green functions of minors.** If the Green functions of all minors with
removed indices in `A ∪ V` are nearly diagonal with off-diagonal entries of size `ψ`, then the mixed
difference in the directions `A` of an entry, or of an inverse diagonal entry, is of order
`ψ ^ (1 + |A|)`. The diagonal entries `a = b` are included. The set `A` must not be empty. -/
@[blueprint "thm:green-mixed-difference"
  (title := /-- Mixed differences of Green functions -/)
  (statement := /-- For every $K$ and $r\in\mathbb N$ there is $C\ge0$ such that the following holds for every Hermitian $H$, $\operatorname{Im}z\ne0$, $0\le\psi\le1$ and finite sets $A,V$ of indices with $|A|=r\ge1$. If $G^{(T)}$ is nearly diagonal with constants $K,\psi$, \cref{def:near-diagonal}, for every $T\subseteq A\cup V$, then for all $a,b\notin A\cup V$ the mixed differences of \cref{def:mixed-difference} satisfy $|\Delta_A(T\mapsto G^{(T)}_{ab})(V)|\le C\psi^{1+|A|}$ and $|\Delta_A(T\mapsto1/G^{(T)}_{aa})(V)|\le C\psi^{1+|A|}$. -/)
  (proof := /-- Induction on $|A|$, for all entries at once. By \cref{prop:green-minor-update-hermitian,prop:green-minor-inverse-update-hermitian} the first difference is a product of entries and inverse diagonal entries in which two factors are off-diagonal entries. Distribute the other differences with \cref{prop:mixed-difference-mul}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_mixedDiff_greenMinor_le (K : ℝ) (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {n : Type u} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ} {z : ℂ} {ψ : ℝ}
      {A V : Finset n}, H.IsHermitian → z.im ≠ 0 → 0 ≤ ψ → ψ ≤ 1 → A.Nonempty → A.card = r →
      (∀ T ⊆ A ∪ V, (greenMinor H T z).IsNearDiagonal K ψ) →
      (∀ a ∉ A ∪ V, ∀ b ∉ A ∪ V,
        ‖mixedDiff A (fun T ↦ greenMinor H T z a b) V‖ ≤ C * ψ ^ (1 + A.card)) ∧
      ∀ a ∉ A ∪ V, ‖mixedDiff A (fun T ↦ (greenMinor H T z a a)⁻¹) V‖ ≤ C * ψ ^ (1 + A.card) := by
  obtain ⟨c, hc, h⟩ := exists_level.{u} K r
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  refine ⟨2 ^ (4 * r) * c ^ 5, by positivity,
    fun {n} _ _ {H z ψ A V} hH hz hψ hψ1 hA hr hT ↦ ?_⟩
  have hD := h hH hz hψ hψ1 hT
  have hD' (j : n) := h hH hz hψ hψ1 fun T hT' ↦ hT T (hT'.trans (erase_subset j _))
  exact ⟨fun a ha b hb ↦ norm_mixedDiff_le_of_control hψ (by positivity)
      (fun j hj ↦ (hD.sub_insert (hD' j) hH hz hψ hc hj ha).1 b hb) subset_union_left
      subset_union_right hA (by lia),
    fun a ha ↦ norm_mixedDiff_le_of_control hψ (by positivity)
      (fun j hj ↦ (hD.sub_insert (hD' j) hH hz hψ hc hj ha).2) subset_union_left
      subset_union_right hA (by lia)⟩

end Matrix

end

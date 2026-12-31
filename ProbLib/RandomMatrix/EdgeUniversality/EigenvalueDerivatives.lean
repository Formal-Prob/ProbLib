/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.EdgeUniversality.EigenvalueRegularization
public import ProbLib.RandomMatrix.EdgeUniversality.ResolventDifference

import Architect

/-!
# Entry derivatives of regularized eigenvalues at the right edge

At the two endpoints of each count the compressed resolvents differ by a small amount.
Taking its cube root in the chain rule preserves the full gain in the third derivative.

## Main statements

* `RandomMatrix.exists_forall_norm_iteratedFDeriv_edgeRegularizedEigenvalue_le` bounds the third
  entry derivative on the regular event and everywhere.
-/

public section

open Complex Matrix
open scoped ContDiff Matrix.Norms.L2Operator Nat

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ} {F : (Fin m → ℝ) → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : V →ₗ[ℝ] Matrix n n ℂ}
variable {A : Matrix n n ℂ} {S W q e K c : ℝ}

/-- A cubic gain in an interval count gives a geometric bound through order three. -/
@[blueprint "lem:edge-count-geometric"
  (title := /-- Geometric derivative bounds -/)
  (statement := /-- For $c,B\ge0$, $0\le t\le1$ and $i<3$, $2c\,i!(2cB)^i Bt^3\le(4cBt)^{i+1}$. -/)
  (proof := /-- Use $i!\le2$ and $t^3\le t^{i+1}$. -/)
  (latexEnv := "lemma")]
private theorem geometric_bound {B t : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) {i : ℕ} (hi : i + 1 ≤ 3) :
    2 * c * (i ! * (2 * c * B) ^ i * (B * t ^ 3)) ≤ (4 * c * B * t) ^ (i + 1) := by
  have hi2 : i ≤ 2 := by omega
  have h : (i ! : ℝ) ≤ 2 := by interval_cases i <;> norm_num [Nat.factorial]
  calc _ ≤ 2 * c * (2 * (4 * c * B) ^ i * (B * t ^ (i + 1))) := by
          have ht' := pow_le_pow_of_le_one ht ht1 hi
          have hbase : 2 * c * B ≤ 4 * c * B := by gcongr; norm_num
          exact mul_le_mul_of_nonneg_left (mul_le_mul
            (mul_le_mul h (pow_le_pow_left₀ (by positivity) hbase i) (by positivity) (by norm_num))
            (mul_le_mul_of_nonneg_left ht' hB) (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow (4 * c * B), pow_succ (4 * c * B)]; ring

/-- The common chain rule for global and local derivative estimates. -/
@[blueprint "lem:edge-test-derivatives"
  (title := /-- Chain rule at the edge -/)
  (statement := /-- Suppose $SW=q^2$, $S,W>0$, $q\ge1$, $W/q^{32}\le N^6$. For a real linear $T$ with $A+Tx$ Hermitian for every $x$, $P(Tu)P=Tu$, $\|Tu\|\le c\|u\|$, $|\operatorname{tr}((Tu)M)|\le c\|u\|\|M\|$ for all $u,M$ and $c\ge0$, take a $C^3$ test bounded with its first three derivatives by $K$ of $S(\ell_k-e)$ from \cref{def:edge-regularized-eigenvalue}. The composition is $C^3$. If at a point the compressions by $P$ at $|E-e|\le3W$ and $e+3W$ at both cutoffs have norm at most $B\ge0$ and differ by at most $Bt^3$, $0\le t\le1$, its derivatives through order three are bounded by $K(Cq^2 c B t)^i$. -/)
  (proof := /-- Use \cref{lem:regularized-window-derivatives,lem:edge-count-geometric}, then \cref{lem:eigenvalue-from-count-derivatives,lem:edge-grid-length}. -/)
  (latexEnv := "lemma")]
private theorem exists_edge_chain_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n V : Type*} [Fintype n] [DecidableEq n]
      [NormedAddCommGroup V] [NormedSpace ℝ V] {A : Matrix n n ℂ} {T : V →ₗ[ℝ] Matrix n n ℂ},
      (∀ x, (A + T x).IsHermitian) → ∀ {P : Matrix n n ℂ}, (∀ u, P * T u * P = T u) →
      ∀ {c : ℝ}, 0 ≤ c → (∀ u, ‖T u‖ ≤ c * ‖u‖) →
      (∀ u M, ‖(T u * M).trace‖ ≤ c * ‖u‖ * ‖M‖) →
      ∀ {S W q : ℝ}, 0 < S → 0 < W → 1 ≤ q → S * W = q ^ 2 → W / q ^ 32 ≤ Fintype.card n ^ 6 →
      ∀ {m : ℕ} (k : Fin m → ℕ) (e : ℝ) {F : (Fin m → ℝ) → ℝ} {K : ℝ}, ContDiff ℝ 3 F →
      (∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i F x‖ ≤ K) →
      ContDiff ℝ 3 (fun x ↦ F fun j ↦ S * (edgeRegularizedEigenvalue (A + T x) (k j) e W q - e)) ∧
      ∀ {x : V} {B t : ℝ}, 0 ≤ B → 0 ≤ t → t ≤ 1 →
        (∀ E : ℝ, |E - e| ≤ 3 * W → ∀ y : ℝ, y = W / q ^ 32 ∨ y = Fintype.card n ^ 6 →
          let U := P * greenFunction (A + T x) (E + y * I) * P
          let D := P * greenFunction (A + T x) ((e + 3 * W : ℝ) + y * I) * P
          ‖U‖ ≤ B ∧ ‖D‖ ≤ B ∧ ‖U - D‖ ≤ B * t ^ 3) →
        ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (fun x ↦ F fun j ↦
          S * (edgeRegularizedEigenvalue (A + T x) (k j) e W q - e)) x‖ ≤
            K * (C * q ^ 2 * c * B * t) ^ i := by
  obtain ⟨C, hC, h⟩ := exists_forall_norm_iteratedFDeriv_comp_eigenvalueFromCount_le
  refine ⟨12 * C, by linarith, ?_⟩
  intro n V _ _ _ _ A T hA P hp c hc hT htr S W q hs hw hq hsw hY m k e F K hf hk
  let η := W / q ^ 32
  have hη : 0 < η := by unfold η; positivity
  let E (l : ℕ) := e - W + l * η
  let u (_ : Fin m) (l : ℕ) (x : V) := (Fintype.card n : ℝ) +
    (regularizedCount (A + T x) (E l) η (Fintype.card n ^ 6) -
      regularizedCount (A + T x) (e + 3 * W) η (Fintype.card n ^ 6))
  have hu (j : Fin m) (l : ℕ) : ContDiff ℝ 3 (u j l) := by
    have hd (a : ℝ) := contDiff_infty.1
      (contDiff_and_norm_iteratedFDeriv_regularizedCount_le hA hp hc hT htr a hη hY).1 3
    exact contDiff_const.add ((hd _).sub (hd _))
  have hg := (edge_grid_length hw hq).2
  have hm : S * (⌈2 * q ^ 32⌉₊ * η) ≤ 3 * q ^ 2 :=
    (mul_le_mul_of_nonneg_left hg hs.le).trans_eq (by linarith)
  obtain ⟨h₁, h₂⟩ := h (N := Fintype.card n) (k := k) (a := fun _ ↦ e - W)
    (g := fun _ ↦ e) (m := fun _ ↦ ⌈2 * q ^ 32⌉₊) hs.le hη.le
    (by nlinarith : 1 ≤ 3 * q ^ 2) (fun _ ↦ hm) hu hf hk
  refine ⟨h₁, fun {x B t} hb ht ht1 hG i hi ↦ ?_⟩
  rw [show 12 * C * q ^ 2 * c * B * t = C * (3 * q ^ 2 * (4 * c * B * t)) by ring]
  refine h₂ (by positivity) (fun j l hl i hi0 hi ↦ ?_) i hi
  have he : |E l - e| ≤ 3 * W := by
    have hl' : (l : ℝ) * η ≤ ⌈2 * q ^ 32⌉₊ * η := by gcongr
    unfold E
    rw [abs_le]
    constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hη.le]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact (norm_iteratedFDeriv_regularizedCount_sub_le hA hp hc hT htr _ _ _ hη hY
    (hG _ he) i).trans (geometric_bound hc hb ht ht1 hi)


/-- The global resolvent bound works at both cutoffs. -/
@[blueprint "lem:edge-global-compression"
  (title := /-- Global compression bound -/)
  (statement := /-- At height $y\ge\eta>0$ two compressed Hermitian resolvents with contractive compression have norm at most $2/\eta$ and distance at most $2/\eta$. -/)
  (proof := /-- Bound each norm by $1/y$ and add. -/)
  (latexEnv := "lemma")]
private theorem compression_le (hA : A.IsHermitian) {P : Matrix n n ℂ} (hp : ‖P‖ ≤ 1)
    (E R : ℝ) {η y : ℝ} (hη : 0 < η) (hy : η ≤ y) :
    let U := P * greenFunction A (E + y * I) * P
    let D := P * greenFunction A (R + y * I) * P
    ‖U‖ ≤ 2 * η⁻¹ ∧ ‖D‖ ≤ 2 * η⁻¹ ∧ ‖U - D‖ ≤ 2 * η⁻¹ * (1 : ℝ) ^ 3 := by
  have h (x : ℝ) : ‖P * greenFunction A (x + y * I) * P‖ ≤ η⁻¹ := by
    have hy0 := hη.trans_le hy
    have hg := hA.norm_greenFunction_le (z := x + y * I) (by simpa using hy0.ne')
    simp only [add_im, ofReal_im, zero_add, im_ofReal_mul, I_im, mul_one, abs_of_pos hy0] at hg
    refine norm_mul₃_le.trans ?_
    calc _ ≤ 1 * η⁻¹ * 1 := by gcongr; exact hg.trans (inv_anti₀ hη hy)
      _ = _ := by ring
  dsimp
  exact ⟨by linarith [h E, inv_pos.mpr hη], by linarith [h R, inv_pos.mpr hη],
    (norm_sub_le _ _).trans (by linarith [h E, h R])⟩

/-- Bounded smoothness of the edge test on a finite dimensional family. -/
-- leanbrowse: supporting = extension from Hermitian matrices
@[blueprint "lem:edge-test-smooth"
  (title := /-- Smoothness on the ambient space -/)
  (statement := /-- Let $SW=q^2$, $W,S>0$, $q\ge1$, $W/q^{32}\le N^6$, $N\ge1$. Along a finite dimensional linear Hermitian family a bounded $C^3$ test with bounded derivatives of the scaled regularized eigenvalues of \cref{def:edge-regularized-eigenvalue} has bounded derivatives through order three. -/)
  (proof := /-- Apply \cref{lem:edge-test-derivatives,lem:matrix-direction-bounds,lem:edge-global-compression} with the identity compression. -/)
  (latexEnv := "lemma")]
theorem exists_forall_norm_iteratedFDeriv_comp_edgeRegularizedEigenvalue_le [FiniteDimensional ℝ V]
    (hT : ∀ x, (T x).IsHermitian) (hN : (1 : ℝ) ≤ Fintype.card n) (hs : 0 < S)
    (hw : 0 < W) (hq : 1 ≤ q) (hsw : S * W = q ^ 2) (hY : W / q ^ 32 ≤ Fintype.card n ^ 6)
    (k : Fin m → ℕ) (e : ℝ) (hf : ContDiff ℝ 3 F)
    (hk : ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i F x‖ ≤ K) :
    ContDiff ℝ 3 (fun x ↦ F fun j ↦ S * (edgeRegularizedEigenvalue (T x) (k j) e W q - e)) ∧
    ∃ K' : ℝ, ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i (fun x ↦ F fun j ↦
      S * (edgeRegularizedEigenvalue (T x) (k j) e W q - e)) x‖ ≤ K' := by
  obtain ⟨C, hC, h⟩ := exists_edge_chain_bound
  obtain ⟨c, hc, hn, htr⟩ := exists_matrix_direction_bounds T hN
  have : Nonempty n := Fintype.card_pos_iff.mp (by exact_mod_cast hN : 1 ≤ Fintype.card n)
  obtain ⟨h₁, h₂⟩ := h (A := 0) (T := T) (P := 1) (fun x ↦ by rw [zero_add]; exact hT x)
    (fun _ ↦ by rw [one_mul, mul_one]) (zero_le_one.trans hc) hn htr hs hw hq hsw hY k e hf hk
  simp only [zero_add] at h₁ h₂
  have hη : 0 < W / q ^ 32 := by positivity
  have hK := (norm_nonneg _).trans (hk 0 (by norm_num) 0)
  let B := C * q ^ 2 * c * (2 * (W / q ^ 32)⁻¹) * 1
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨h₁, K * (max B 1) ^ 3, fun i hi x ↦ ?_⟩
  refine (h₂ (x := x) (B := 2 * (W / q ^ 32)⁻¹) (by positivity) zero_le_one le_rfl
    (fun E _ y hy ↦ compression_le (hT x) (P := 1) (by simp) _ _ hη
      (hy.elim Eq.ge fun h ↦ hY.trans_eq h.symm)) i hi).trans ?_
  change K * B ^ i ≤ _
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hb (le_max_left B 1) i).trans
    (pow_le_pow_right₀ (le_max_right _ _) hi)) hK

/-- The two bounds on a third derivative in one entry, with `t³` the edge gain. -/
@[blueprint "prop:edge-regularized-eigenvalue-derivative"
  (title := /-- Entry derivatives at the right edge -/)
  (statement := /-- Let $100\le q$, $q^{100}\le N$, $0<S\le N$, $0<W\le1$, $SW=q^2$, $0<t\le1$, $N^{-6}\le t^3\le q^{-40}$. For Hermitian $A$ take a $C^3$ test bounded through order three by $K$ of the scaled regularized eigenvalues in \cref{def:edge-regularized-eigenvalue} after adding $\Delta_{ab}(u)$ from \cref{def:hermitian-single}. For a uniform $C\ge1$ its third derivative in $u$ is bounded by $CKN^5$. Under the reference bounds of \cref{prop:edge-compressed-difference} with $d=t^3$, for $|u|\le qd$ it is bounded by $CKq^{108}d$. -/)
  (proof := /-- In \cref{lem:edge-test-derivatives} use \cref{lem:hermitian-single-norm,lem:hermitian-single-trace,lem:entry-pair-proj-norm,lem:entry-pair-proj-fix} and either \cref{lem:edge-global-compression} or \cref{prop:edge-compressed-difference} with $B=184q^{34}$. -/)
  (latexEnv := "proposition")]
theorem exists_forall_norm_iteratedFDeriv_edgeRegularizedEigenvalue_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : Type*} [Fintype n] [DecidableEq n] {S W q t : ℝ},
      100 ≤ q → q ^ 100 ≤ Fintype.card n → 0 < S → S ≤ Fintype.card n → 0 < W → W ≤ 1 →
      S * W = q ^ 2 → 0 < t → t ≤ 1 → q ^ 40 * t ^ 3 ≤ 1 →
      ((Fintype.card n : ℝ) ^ 6)⁻¹ ≤ t ^ 3 →
      ∀ {m : ℕ} (k : Fin m → ℕ) (e : ℝ) {F : (Fin m → ℝ) → ℝ} {K : ℝ}, ContDiff ℝ 3 F →
      (∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i F x‖ ≤ K) →
      ∀ {A : Matrix n n ℂ}, A.IsHermitian → ∀ (a b : n) (u : ℂ),
      ‖iteratedFDeriv ℝ 3 (fun u ↦ F fun j ↦ S *
        (edgeRegularizedEigenvalue (A + hermitianSingle a b u) (k j) e W q - e)) u‖ ≤
          K * (C * Fintype.card n ^ 5) ∧
      ((∀ i j, ‖greenFunction A (e + (3 * W : ℝ) * I) i j‖ ≤ q) →
        (∀ i, (greenFunction A (e + (3 * W : ℝ) * I) i i).im ≤ q ^ 2 * t ^ 3) →
        ‖u‖ ≤ q * t ^ 3 →
        ‖iteratedFDeriv ℝ 3 (fun u ↦ F fun j ↦ S *
          (edgeRegularizedEigenvalue (A + hermitianSingle a b u) (k j) e W q - e)) u‖ ≤
            K * (C * q ^ 108 * t ^ 3)) := by
  obtain ⟨C, hC, h⟩ := exists_edge_chain_bound
  refine ⟨(368 * C) ^ 3, one_le_pow₀ (by linarith), ?_⟩
  intro n _ _ S W q t hq hN hs hsN hw hw1 hsw ht ht1 hsmall htN m k e F K hf hk A hA a b u
  have hq1 : 1 ≤ q := by linarith
  have hn : (1 : ℝ) ≤ Fintype.card n := (one_le_pow₀ hq1).trans hN
  have hη : 0 < W / q ^ 32 := by positivity
  have hY := ((div_le_self hw.le (one_le_pow₀ hq1 (n := 32))).trans hw1).trans
    (one_le_pow₀ hn (n := 6))
  have ha (v : ℂ) := hA.add (isHermitian_hermitianSingle a b v)
  have H {B t : ℝ} := (h (A := A) (T := (hermitianSingle a b).toLinearMap) ha
    (pairProj_mul_hermitianSingle_mul a b) zero_le_two (norm_hermitianSingle_le a b)
    (norm_trace_hermitianSingle_mul_le a b) hs hw hq1 hsw hY k e hf hk).2
    (x := u) (B := B) (t := t)
  have hK := (norm_nonneg _).trans (hk 0 (by norm_num) 0)
  have hp := norm_pairProj_le_one a b
  refine ⟨?_, fun hg hi hu ↦ ?_⟩
  · refine (H (B := 2 * (W / q ^ 32)⁻¹) (by positivity) zero_le_one le_rfl
      (fun E _ y hy ↦ compression_le (ha u) hp _ _ hη (hy.elim Eq.ge fun h ↦ hY.trans_eq h.symm))
      3 le_rfl).trans (mul_le_mul_of_nonneg_left ?_ hK)
    have he : W = q ^ 2 / S := by rw [eq_div_iff hs.ne', mul_comm, hsw]
    have h₁ : q ^ 96 ≤ Fintype.card n := (pow_le_pow_right₀ hq1 (by norm_num)).trans hN
    calc _ = (4 * C) ^ 3 * S ^ 3 * q ^ 96 := by rw [he]; field_simp; ring
      _ ≤ (368 * C) ^ 3 * (Fintype.card n : ℝ) ^ 3 * (Fintype.card n : ℝ) ^ 2 := by
        have h₂ := h₁.trans (le_self_pow₀ hn two_ne_zero)
        gcongr
        norm_num
      _ = _ := by ring
  · refine (H (B := 184 * q ^ 34) (by positivity) ht.le ht1 (fun E hE y hy ↦ ?_)
      3 le_rfl).trans (mul_le_mul_of_nonneg_left (le_of_eq (by ring)) hK)
    have h₁ : 4 * q ≤ 184 * q ^ 34 := by
      linarith [le_self_pow₀ hq1 (by norm_num : 34 ≠ 0)]
    rcases hy with rfl | rfl
    · obtain ⟨h₂, h₃, h₄⟩ := norm_pairProj_greenFunction_sub_le hA hw hq (by positivity)
        hsmall hg hi a b hu hE (R := e + 3 * W) (by rw [add_sub_cancel_left, abs_of_pos
          (by positivity)])
      exact ⟨h₂.trans h₁, h₃.trans h₁, h₄.trans_eq (by ring)⟩
    · obtain ⟨h₂, h₃, h₄⟩ := compression_le (ha u) hp E (e + 3 * W)
        (show (0 : ℝ) < Fintype.card n ^ 6 by positivity) le_rfl
      have hh : 2 * ((Fintype.card n : ℝ) ^ 6)⁻¹ ≤ 184 * q ^ 34 := by
        linarith [inv_le_one_of_one_le₀ (one_le_pow₀ hn (n := 6))]
      exact ⟨h₂.trans hh, h₃.trans hh, h₄.trans (by
        rw [one_pow, mul_one]; gcongr; linarith [one_le_pow₀ hq1 (n := 34)])⟩

end RandomMatrix

end

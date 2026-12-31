/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import ProbLib.LinearAlgebra.HermitianSingle
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.RandomMatrix.Spectral.RegularizedEigenvalue

import Architect
import Mathlib.Analysis.Complex.ExponentialBounds
import ProbLib.LinearAlgebra.Resolvent.Perturbation
import ProbLib.LinearAlgebra.Resolvent.Ward
import ProbLib.LinearAlgebra.TraceNorm
import ProbLib.RandomMatrix.Spectral.Counting

/-!
# Smooth functions of the eigenvalues with given labels

Let `A` be a Hermitian `N × N` matrix, and let `g` be a point near the eigenvalue `λ_k` of `A`. We
fix a number `q ≥ 1`, which will be a small power of `N`, and call `A` regular near `g` if its
entries are at most `q / √N`, if `|λ_k - g| ≤ q / N`, and if the entries of its Green function are
at most `q` at all points `E + i y` with `|E - g| ≤ 4 q ^ 2 / N` and `q / N ≤ y ≤ 1`. Matrices of
Wigner type satisfy this in the bulk with overwhelming probability.

We choose the parameters of `Matrix.regularizedEigenvalue` as functions of `N` and `q`. For a
regular matrix the result differs from `λ_k` by much less than `1 / N`. The Green function enters
below the scale `1 / N`, at height `1 / (N q ^ 16)`. There its entries are at most `q ^ 18`, by the
monotonicity of `y Im G(E + i y)`. So all derivatives in one entry of the matrix are at most powers
of `q`.

## Main definitions

* `RandomMatrix.IsRegularMatrixNear`: regular matrices.
* `RandomMatrix.bulkRegularizedEigenvalue`: the smooth version of `λ_k`.

## Main statements

* `RandomMatrix.IsRegularMatrixNear.mul_abs_bulkRegularizedEigenvalue_sub_le`: the distance from the
  eigenvalue.
* `RandomMatrix.exists_forall_norm_iteratedFDeriv_bulkRegularizedEigenvalue_le`: the third
  derivative in one entry.
* `RandomMatrix.exists_forall_norm_iteratedFDeriv_comp_bulkRegularizedEigenvalue_le`: a bound at all
  matrices, which depends on the dimension.

## Tags

random matrix, eigenvalue, label, Green function comparison
-/

@[expose] public section

open Complex Finset Matrix
open scoped ContDiff

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Hermitian matrix `A` of dimension `N` is regular near the point `g` for the label `k`, with
constant `q`: its entries are at most `q / √N`, the entries of its Green function are at most `q` at
heights between `q / N` and `1` above the points at distance at most `4 q ^ 2 / N` from `g`, and the
`k`-th eigenvalue in decreasing order is at distance at most `q / N` from `g`. -/
@[blueprint "def:regular-matrix-near"
  (title := /-- Regular matrices -/)
  (statement := /-- Let $q,g\in\mathbb R$ and $0\le k<N$. A Hermitian $N\times N$ matrix $A$ with ordered eigenvalues $\lambda_0\ge\dots\ge\lambda_{N-1}$ is regular near $g$ for the label $k$ with constant $q$ if $|a_{ij}|\le q/\sqrt N$ for all $i,j$, if $|\lambda_k-g|\le q/N$, and if the entries of the Green function, \cref{def:green-function}, satisfy $|G_{ij}(E+\mathrm iy)|\le q$ whenever $|E-g|\le4q^2/N$ and $q/N\le y\le1$. -/)]
structure IsRegularMatrixNear (A : Matrix n n ℂ) (k : Fin (Fintype.card n)) (g q : ℝ) : Prop where
  /-- The matrix is Hermitian. -/
  isHermitian : A.IsHermitian
  /-- The entries are at most `q / √N`. -/
  norm_apply_le : ∀ a b, ‖A a b‖ ≤ q / √(Fintype.card n)
  /-- The entries of the Green function are at most `q` above the scale `q / N`. -/
  norm_greenFunction_apply_le : ∀ E : ℝ, |E - g| ≤ 4 * q ^ 2 / Fintype.card n →
    ∀ y : ℝ, q / Fintype.card n ≤ y → y ≤ 1 → ∀ a b, ‖greenFunction A (E + y * I) a b‖ ≤ q
  /-- The eigenvalue with label `k` is near `g`. -/
  abs_sortedEigenvalues_sub_le : |A.sortedEigenvalues k - g| ≤ q / Fintype.card n

/-- The regularized eigenvalue with label `k` on a grid of step `1 / (N q ^ 16)` that covers the
interval of radius `q ^ 2 / N` around `g`, with `η = 1 / (N q ^ 16)` and `Y = N ^ 6`. It has a
meaning for matrices that are regular near `g`. -/
@[blueprint "def:bulk-regularized-eigenvalue"
  (title := /-- Smooth version of a labelled eigenvalue -/)
  (statement := /-- For an $N\times N$ matrix $A$, $k\in\mathbb N$, $g\in\mathbb R$ and $q>0$ let $\ell_{k,g,q}(A)$ be the regularized eigenvalue of \cref{def:regularized-eigenvalue} with $m=\lceil2q^{18}\rceil$, $a=g-q^2/N$, $h=\eta=1/(Nq^{16})$ and $Y=N^6$. -/)]
noncomputable def bulkRegularizedEigenvalue (A : Matrix n n ℂ) (k : ℕ) (g q : ℝ) : ℝ :=
  regularizedEigenvalue A k ⌈2 * q ^ 18⌉₊ (g - q ^ 2 / Fintype.card n)
    (Fintype.card n * q ^ 16)⁻¹ (Fintype.card n * q ^ 16)⁻¹ (Fintype.card n ^ 6)

/-- The parameters of the grid. -/
private theorem grid_le {N q : ℝ} (hN : 0 < N) (hq : 1 ≤ q) :
    2 * q ^ 2 / N ≤ ⌈2 * q ^ 18⌉₊ * (N * q ^ 16)⁻¹ ∧
      ⌈2 * q ^ 18⌉₊ * (N * q ^ 16)⁻¹ ≤ 2 * q ^ 2 / N + (N * q ^ 16)⁻¹ ∧
      (N * q ^ 16)⁻¹ ≤ q ^ 2 / N := by
  have hq0 : 0 < q := by linarith
  have e : 2 * q ^ 18 * (N * q ^ 16)⁻¹ = 2 * q ^ 2 / N := by field_simp
  have hi : 0 < (N * q ^ 16)⁻¹ := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [← e]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hi.le
  · refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hi.le).trans_eq ?_
    rw [add_mul, e, one_mul]
  · rw [mul_inv, div_eq_inv_mul]
    gcongr
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ hq)).trans (one_le_pow₀ hq)

/-- The points of the grid are near `g`. -/
private theorem abs_grid_sub_le {N q g : ℝ} (hN : 0 < N) (hq : 1 ≤ q) {l : ℕ}
    (hl : l < ⌈2 * q ^ 18⌉₊) :
    |g - q ^ 2 / N + l * (N * q ^ 16)⁻¹ - g| ≤ 4 * q ^ 2 / N := by
  obtain ⟨-, h₂, h₃⟩ := grid_le hN hq
  have h₄ : (l : ℝ) * (N * q ^ 16)⁻¹ ≤ ⌈2 * q ^ 18⌉₊ * (N * q ^ 16)⁻¹ := by gcongr
  have h₅ : 0 ≤ (l : ℝ) * (N * q ^ 16)⁻¹ := by positivity
  have h₆ : 0 ≤ q ^ 2 / N := by positivity
  rw [mul_div_assoc] at h₂ ⊢
  rw [abs_le]
  constructor <;> linarith

/-- The Green function of a regular matrix below the scale `q / N`. -/
@[blueprint "lem:regular-green-small-height"
  (title := /-- The Green function of a regular matrix below the spacing -/)
  (statement := /-- Let $A$ be regular near $g$ with constant $q$, \cref{def:regular-matrix-near}, $1\le q\le N$, $r\ge1$ and $|E-g|\le4q^2/N$. Then $|G_{ij}(E+\mathrm iy)|\le q^2r$ for all $y\ge1/(Nr)$ and all $i,j$. -/)
  (proof := /-- For $y\le q/N$ use the bound at height $q/N$ and \cref{prop:green-form-lower-bound} with coordinate vectors, which gives the factor $\frac{q/N}y\le qr$. For $q/N\le y\le1$ the bound is part of the assumption, and for $y\ge1$ use \cref{lem:green-entry-norm}. -/)
  (latexEnv := "lemma")]
private theorem IsRegularMatrixNear.norm_greenFunction_apply_le_of_inv_le {A : Matrix n n ℂ}
    {k : Fin (Fintype.card n)} {g q : ℝ} (h : IsRegularMatrixNear A k g q) (hq : 1 ≤ q)
    (hqN : q ≤ Fintype.card n) {r : ℝ} (hr : 1 ≤ r) {E : ℝ}
    (hE : |E - g| ≤ 4 * q ^ 2 / Fintype.card n) {y : ℝ} (hy : (Fintype.card n * r)⁻¹ ≤ y)
    (a b : n) :
    ‖greenFunction A (E + y * I) a b‖ ≤ q ^ 2 * r := by
  have hN : (0 : ℝ) < Fintype.card n := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hqr : q ≤ q ^ 2 * r := by nlinarith [mul_le_mul hq hr zero_le_one (by linarith)]
  rcases le_total y (q / Fintype.card n) with h₁ | h₁
  · have hG := h.norm_greenFunction_apply_le E hE _ le_rfl ((div_le_one hN).2 hqN)
    have him (i : n) := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hG i i)
    have hlow := h.isHermitian.norm_dotProduct_greenFunction_mulVec_le_of_le E hy0 h₁
      (M := q) (x := Pi.single a 1) (y := Pi.single b 1) (by simpa [← Pi.single_star] using hG a b)
      (by simpa [← Pi.single_star] using him a) (by simpa [← Pi.single_star] using him b)
    refine le_trans (b := q / Fintype.card n / y * q) ?_ ?_
    · simpa [← Pi.single_star] using hlow
    have h₂ : q / Fintype.card n / y ≤ q * r := by
      rw [div_le_iff₀ hy0]
      calc q / Fintype.card n = q * r * (Fintype.card n * r)⁻¹ := by field_simp
        _ ≤ q * r * y := by gcongr
    calc _ ≤ q * r * q := by gcongr
      _ = _ := by ring
  · rcases le_total y 1 with h₂ | h₂
    · exact (h.norm_greenFunction_apply_le E hE y h₁ h₂ a b).trans hqr
    · have him : ((E : ℂ) + y * I).im = y := by simp
      refine (h.isHermitian.norm_greenFunction_apply_le (by rw [him]; exact hy0.ne') a b).trans ?_
      rw [him, abs_of_pos hy0]
      exact (inv_le_one_of_one_le₀ h₂).trans (hq.trans hqr)

omit [DecidableEq n] in
/-- The trace of a matrix with bounded entries. -/
private theorem im_trace_le {M : Matrix n n ℂ} {B : ℝ} (h : ∀ a b, ‖M a b‖ ≤ B) :
    M.trace.im ≤ Fintype.card n * B := by
  rw [trace, im_sum]
  refine (sum_le_sum fun a _ ↦ (le_abs_self _).trans ((abs_im_le_norm _).trans (h a a))).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

open scoped Matrix.Norms.L2Operator in
/-- The eigenvalues of a regular matrix, and the point `g`, are at most of order `N`. -/
private theorem IsRegularMatrixNear.abs_eigenvalues_le {A : Matrix n n ℂ} {k : Fin (Fintype.card n)}
    {g q : ℝ} (h : IsRegularMatrixNear A k g q) (hq : 1 ≤ q) (hqN : q ^ 2 ≤ Fintype.card n) :
    (∀ i, |h.isHermitian.eigenvalues i| ≤ Fintype.card n) ∧ |g| ≤ Fintype.card n + 1 := by
  have hN : (0 : ℝ) < Fintype.card n := by nlinarith
  have hA : ‖A‖ ≤ Fintype.card n := by
    refine (l2_opNorm_le_sqrt_sum_norm_sq A).trans (Real.sqrt_le_iff.2 ⟨hN.le, ?_⟩)
    calc ∑ a, ∑ b, ‖A a b‖ ^ 2 ≤ ∑ _a : n, ∑ _b : n, (q / √(Fintype.card n)) ^ 2 := by
          gcongr with a _ b _
          exact h.norm_apply_le a b
      _ = Fintype.card n * q ^ 2 := by
          simp only [sum_const, card_univ, nsmul_eq_mul, div_pow, Real.sq_sqrt hN.le]
          field_simp
      _ ≤ _ := by rw [sq (Fintype.card n : ℝ)]; gcongr
  have h₁ (i : Fin (Fintype.card n)) := (abs_sortedEigenvalues_le_norm A i).trans hA
  refine ⟨fun i ↦ ?_, ?_⟩
  · have := h₁ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)
    rwa [h.isHermitian.sortedEigenvalues_eq] at this
  · have h₂ : q / Fintype.card n ≤ 1 := (div_le_one hN).2 (by nlinarith)
    have h₃ := abs_le.1 (h.abs_sortedEigenvalues_sub_le.trans h₂)
    have h₄ := abs_le.1 (h₁ k)
    rw [abs_le]
    constructor <;> linarith

/-- The number of dyadic scales. -/
private theorem exists_scales {N q : ℝ} (hq : 100 ≤ q) (hN : q ^ 40 ≤ N)
    (hlog : 10 * Real.log N ≤ q) :
    ∃ J : ℕ, (J : ℝ) ≤ q ∧ 3 * N ^ 2 < 2 ^ J * (N * q ^ 8)⁻¹ ∧
      2 ^ J * (N * q ^ 8)⁻¹ ≤ 6 * N ^ 2 := by
  have hq1 : 1 ≤ q := by linarith
  have h1N : 1 ≤ N := (one_le_pow₀ hq1).trans hN
  have hκ : 0 < (N * q ^ 8)⁻¹ := by positivity
  have h₀ : 1 ≤ 3 * N ^ 3 * q ^ 8 := by
    have h₁ : 1 ≤ N ^ 3 := one_le_pow₀ h1N
    have h₂ : 1 ≤ q ^ 8 := one_le_pow₀ hq1
    nlinarith [mul_le_mul h₁ h₂ zero_le_one (by linarith)]
  have e : 3 * N ^ 3 * q ^ 8 * (N * q ^ 8)⁻¹ = 3 * N ^ 2 := by field_simp
  obtain ⟨j, h₁, h₂⟩ := exists_nat_pow_near h₀ one_lt_two
  refine ⟨j + 1, ?_, ?_, ?_⟩
  · have h₃ : 3 * q ^ 8 ≤ N ^ 2 := by
      calc 3 * q ^ 8 ≤ q * q ^ 8 := by gcongr; linarith
        _ = q ^ 9 := by ring
        _ ≤ q ^ 40 := pow_le_pow_right₀ hq1 (by norm_num)
        _ ≤ N := hN
        _ ≤ N ^ 2 := le_self_pow₀ h1N two_ne_zero
    have h₄ : (2 : ℝ) ^ j ≤ N ^ 5 := h₁.trans (by nlinarith [pow_pos (zero_lt_one.trans_le h1N) 3])
    have h₅ := Real.log_le_log (by positivity) h₄
    rw [Real.log_pow, Real.log_pow] at h₅
    have h₆ := Real.log_two_gt_d9
    have h₇ : (j : ℝ) * 0.69 ≤ 5 * Real.log N := by
      refine le_trans ?_ (h₅.trans_eq (by norm_num))
      gcongr
      linarith
    push_cast
    linarith
  · rw [← e]; gcongr
  · calc 2 ^ (j + 1) * (N * q ^ 8)⁻¹ = 2 * (2 ^ j * (N * q ^ 8)⁻¹) := by ring
      _ ≤ 2 * (3 * N ^ 3 * q ^ 8 * (N * q ^ 8)⁻¹) := by gcongr
      _ = _ := by rw [e]; ring

/-- The number of eigenvalues of a regular matrix near the grid. -/
private theorem IsRegularMatrixNear.eigenvalueCount_le {A : Matrix n n ℂ} {k : Fin (Fintype.card n)}
    {g q : ℝ} (h : IsRegularMatrixNear A k g q) (hq : 1 ≤ q) (hqN : 3 * q ^ 2 ≤ Fintype.card n)
    {s : Set ℝ} (hs : ∀ t ∈ s, |t - g| ≤ 3 * q ^ 2 / Fintype.card n) :
    (h.isHermitian.eigenvalueCount s : ℝ) ≤ 6 * q ^ 3 := by
  have hN : (0 : ℝ) < Fintype.card n := by nlinarith
  have hr : 0 < 3 * q ^ 2 / Fintype.card n := by positivity
  have h₁ : h.isHermitian.eigenvalueCount s ≤
      h.isHermitian.eigenvalueCount (Metric.closedBall g (3 * q ^ 2 / Fintype.card n)) :=
    h.isHermitian.eigenvalueCount_mono fun t ht ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq]; exact hs t ht
  have h₂ := im_trace_le (h.norm_greenFunction_apply_le g (by rw [sub_self, abs_zero]; positivity)
    (3 * q ^ 2 / Fintype.card n) (by gcongr; nlinarith) ((div_le_one hN).2 hqN))
  calc (h.isHermitian.eigenvalueCount s : ℝ) ≤ _ := by exact_mod_cast h₁
    _ ≤ _ := h.isHermitian.eigenvalueCount_closedBall_le_trace g hr
    _ ≤ 2 * (3 * q ^ 2 / Fintype.card n) * (Fintype.card n * q) := by gcongr
    _ = _ := by field_simp; ring

/-- **The smooth version of a labelled eigenvalue of a regular matrix.** It differs from the
eigenvalue by at most `1 / (N q ^ 4)`. -/
@[blueprint "prop:bulk-regularized-eigenvalue-error"
  (title := /-- Distance of the smooth version from the eigenvalue -/)
  (statement := /-- Let $A$ be regular near $g$ for the label $k$ with constant $q$, \cref{def:regular-matrix-near}, where $q\ge100$, $q^{40}\le N$ and $10\log N\le q$. Then the function of \cref{def:bulk-regularized-eigenvalue} satisfies $N|\ell_{k,g,q}(A)-\lambda_k|\le q^{-4}$. -/)
  (proof := /-- Apply \cref{prop:regularized-eigenvalue-error} with $\kappa=1/(Nq^8)$. All distances of eigenvalues from the grid are at most $3N^2$, so $J\le q$ dyadic scales suffice. By \cref{lem:regular-green-small-height} the trace of the Green function is at most $W=Nq^{10}$ at heights above $\kappa$, so $5\eta JW\le5q^{-5}$. The number of eigenvalues near the grid is at most $6q^3$ by the bound of the Green function at height $3q^2/N$. The error is at most $\frac1N(q^{-16}+6q^3(2q^{-8}+q^{-16}))$. -/)
  (latexEnv := "proposition")]
theorem IsRegularMatrixNear.mul_abs_bulkRegularizedEigenvalue_sub_le {A : Matrix n n ℂ}
    {k : Fin (Fintype.card n)} {g q : ℝ} (h : IsRegularMatrixNear A k g q) (hq : 100 ≤ q)
    (hN : q ^ 40 ≤ Fintype.card n) (hlog : 10 * Real.log (Fintype.card n) ≤ q) :
    Fintype.card n * |bulkRegularizedEigenvalue A k g q - A.sortedEigenvalues k| ≤ (q ^ 4)⁻¹ := by
  have hq1 : 1 ≤ q := by linarith
  have hqp (i : ℕ) (hi : i ≤ 40) : q ^ i ≤ Fintype.card n := (pow_le_pow_right₀ hq1 hi).trans hN
  have hq3 : 3 * q ^ 2 ≤ Fintype.card n := by
    refine le_trans ?_ (hqp 3 (by norm_num)); nlinarith [sq_nonneg q]
  obtain ⟨J, hJq, hJ₁, hJ₂⟩ := exists_scales hq hN hlog
  obtain ⟨hev, hg⟩ := h.abs_eigenvalues_le hq1 (hqp 2 (by norm_num))
  set N : ℝ := (Fintype.card n : ℝ) with hNdef
  have h1N : 100 ≤ N := hq.trans (by simpa using hqp 1 (by norm_num))
  have hN0 : 0 < N := by linarith
  obtain ⟨g₁, g₂, g₃⟩ := grid_le hN0 hq1
  have hκh : (N * q ^ 8)⁻¹ ≤ q ^ 2 / N := by
    rw [mul_inv, div_eq_inv_mul]
    gcongr
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ hq1)).trans (one_le_pow₀ hq1)
  have hq2N : 3 * (q ^ 2 / N) ≤ 1 := by rw [← mul_div_assoc]; exact (div_le_one hN0).2 hq3
  have hrig : q / N ≤ q ^ 2 / N := by gcongr; nlinarith
  have hk := abs_le.1 h.abs_sortedEigenvalues_sub_le
  rw [h.isHermitian.sortedEigenvalues_eq] at hk ⊢
  rw [mul_div_assoc] at g₁ g₂
  have hr1 : 1 ≤ q ^ 8 := one_le_pow₀ hq1
  have hmain := h.isHermitian.abs_regularizedEigenvalue_sub_le k (m := ⌈2 * q ^ 18⌉₊) (J := J)
    (a := g - q ^ 2 / N) (h := (N * q ^ 16)⁻¹) (κ := (N * q ^ 8)⁻¹) (η := (N * q ^ 16)⁻¹)
    (Y := N ^ 6) (w := 6 * q ^ 3) (W := N * (q ^ 2 * q ^ 8)) (by positivity) (by positivity)
    (by positivity) ?_ ⟨by linarith, by linarith⟩ ?_ (fun i E hE ↦ ?_) (fun l hl j _ ↦ ?_) ?_ ?_
  · refine (mul_le_mul_of_nonneg_left hmain hN0.le).trans ?_
    have e : N * ((N * q ^ 16)⁻¹ + 6 * q ^ 3 * (2 * (N * q ^ 8)⁻¹ + (N * q ^ 16)⁻¹)) =
        (1 + 12 * q ^ 11 + 6 * q ^ 3) / q ^ 16 := by field_simp; ring
    rw [e, div_le_iff₀ (by positivity), show (q ^ 4)⁻¹ * q ^ 16 = q * q ^ 11 by field_simp]
    have h₁ : 1 ≤ q ^ 11 := one_le_pow₀ hq1
    have h₂ : q ^ 3 ≤ q ^ 11 := pow_le_pow_right₀ hq1 (by norm_num)
    have h₃ : 100 * q ^ 11 ≤ q * q ^ 11 := by gcongr
    linarith
  · refine le_trans (inv_le_one_of_one_le₀ ?_) (one_le_pow₀ (by linarith))
    nlinarith [one_le_pow₀ hq1 (n := 16)]
  · refine h.eigenvalueCount_le hq1 hq3 fun t ht ↦ ?_
    rw [mul_div_assoc, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · have h₁ := abs_le.1 (hev i)
    have h₂ := abs_le.1 hg
    refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) hJ₁ <;> nlinarith [hE.1, hE.2]
  · refine im_trace_le fun a b ↦ ?_
    refine h.norm_greenFunction_apply_le_of_inv_le hq1 (by simpa using hqp 1 (by norm_num)) hr1
      (abs_grid_sub_le hN0 hq1 hl) ?_ a b
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  · have e : 5 * (N * q ^ 16)⁻¹ * J * (N * (q ^ 2 * q ^ 8)) = 5 * J / q ^ 6 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have h₁ : q ^ 2 ≤ q ^ 6 := pow_le_pow_right₀ hq1 (by norm_num)
    nlinarith
  · calc N * (2 ^ J * (N * q ^ 8)⁻¹) ≤ N * (6 * N ^ 2) := by gcongr
      _ = 6 * N ^ 3 := by ring
      _ ≤ N ^ 3 / 6 * N ^ 3 := by
          gcongr
          have : (100 : ℝ) ^ 3 ≤ N ^ 3 := by gcongr
          linarith
      _ = _ := by ring

section Derivatives

open scoped Matrix.Norms.L2Operator

/-- The coordinate projection onto two indices. -/
-- leanbrowse: supporting = compression
@[blueprint "def:entry-pair-proj"
  (title := /-- Two-coordinate projection -/)
  (statement := /-- The diagonal projection onto the coordinates indexed by $a,b$, of rank one if $a=b$. -/)]
noncomputable def pairProj (a b : n) : Matrix n n ℂ :=
  diagonal fun i ↦ if i = a ∨ i = b then 1 else 0

/-- The projection onto two coordinates is contractive. -/
-- leanbrowse: supporting = compression
@[blueprint "lem:entry-pair-proj-norm"
  (title := /-- The two-coordinate projection is contractive -/)
  (statement := /-- The projection $P$ of \cref{def:entry-pair-proj} satisfies $\|P\|\le1$. -/)
  (proof := /-- The operator norm of a diagonal matrix is the largest absolute value on the diagonal. -/)
  (latexEnv := "lemma")]
theorem norm_pairProj_le_one (a b : n) : ‖pairProj a b‖ ≤ 1 := by
  rw [pairProj, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
  split_ifs <;> simp

/-- Compression to two indices fixes the Hermitian matrix unit at these indices. -/
-- leanbrowse: supporting = compression
@[blueprint "lem:entry-pair-proj-fix"
  (title := /-- Compressing a Hermitian matrix unit -/)
  (statement := /-- The projection $P$ of \cref{def:entry-pair-proj} and the map $\Delta_{ab}$ of \cref{def:hermitian-single} satisfy $P\Delta_{ab}(u)P=\Delta_{ab}(u)$ for all $u\in\mathbb C$. -/)
  (proof := /-- All nonzero entries of $\Delta_{ab}(u)$ are in the rows and columns $a,b$. -/)
  (latexEnv := "lemma")]
theorem pairProj_mul_hermitianSingle_mul (a b : n) (u : ℂ) :
    pairProj a b * hermitianSingle a b u * pairProj a b = hermitianSingle a b u := by
  ext i j
  rw [pairProj, mul_diagonal, diagonal_mul, hermitianSingle_apply, Matrix.add_apply, single_apply,
    single_apply]
  by_cases hi : i = a <;> by_cases hi' : i = b <;> by_cases hj : j = a <;>
    by_cases hj' : j = b <;> simp [hi, hi', hj, hj', eq_comm] <;> grind

/-- The compression of a matrix to two indices has norm at most twice a bound for the entries. -/
-- leanbrowse: supporting = compression
@[blueprint "lem:entry-pair-compression"
  (title := /-- Compressing to an entry pair -/)
  (statement := /-- If $|M_{ij}|\le B$ for all $i,j$, where $B\ge0$, then the projection $P$ of \cref{def:entry-pair-proj} satisfies $\|PMP\|\le2B$. -/)
  (proof := /-- Bound the operator norm by the Hilbert--Schmidt norm, \cref{lem:opnorm-le-hs}. At most four entries of $PMP$ are nonzero. -/)
  (latexEnv := "lemma")]
theorem norm_pairProj_mul_mul_le (a b : n) {M : Matrix n n ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) : ‖pairProj a b * M * pairProj a b‖ ≤ 2 * B := by
  refine (l2_opNorm_le_sqrt_sum_norm_sq _).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  set c : n → ℝ := fun i ↦ if i = a ∨ i = b then 1 else 0 with hc
  have hcs : ∑ i, c i ≤ 2 := by
    calc ∑ i, c i ≤ ∑ i, ((if i = a then 1 else 0) + if i = b then 1 else 0) := by
          refine sum_le_sum fun i _ ↦ ?_
          simp only [hc]
          split_ifs <;> first | (exfalso; tauto) | norm_num
      _ = 2 := by rw [sum_add_distrib]; simp; norm_num
  have hc0 (i : n) : 0 ≤ c i := by simp only [hc]; split_ifs <;> norm_num
  calc ∑ i, ∑ j, ‖(pairProj a b * M * pairProj a b) i j‖ ^ 2 ≤ ∑ i, ∑ j, c i * c j * B ^ 2 := by
        refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
        rw [pairProj, mul_diagonal, diagonal_mul]
        have := pow_le_pow_left₀ (norm_nonneg _) (hM i j) 2
        by_cases hi : i = a ∨ i = b <;> by_cases hj : j = a ∨ j = b <;>
          simp [hc, hi, hj, this]
    _ = (∑ i, c i) * (∑ j, c j) * B ^ 2 := by
        rw [sum_mul_sum, sum_mul]; simp only [sum_mul]
    _ ≤ 2 * 2 * B ^ 2 := by gcongr
    _ = _ := by ring

/-- The entries of a Hermitian matrix unit have absolute values of sum at most `2 * ‖u‖`. -/
-- leanbrowse: supporting = entry directions
@[blueprint "lem:hermitian-single-sum"
  (title := /-- Entry sum of a Hermitian matrix unit -/)
  (statement := /-- The absolute values of the entries of the matrix $\Delta_{ab}(u)$ of \cref{def:hermitian-single} have sum at most $2|u|$. -/)
  (proof := /-- This is \cref{lem:entry-pair-size} for the entries $u$ and $\bar u$. -/)
  (latexEnv := "lemma")]
theorem _root_.Matrix.sum_norm_hermitianSingle_le (a b : n) (u : ℂ) :
    ∑ i, ∑ j, ‖hermitianSingle a b u i j‖ ≤ 2 * ‖u‖ := by
  refine (sum_norm_single_add_single_le a b u _).trans_eq ?_
  rw [RCLike.norm_conj, two_mul]

/-- The operator norm of a Hermitian matrix unit is at most `2 * ‖u‖`. -/
-- leanbrowse: supporting = entry directions
@[blueprint "lem:hermitian-single-norm"
  (title := /-- Operator norm of a Hermitian matrix unit -/)
  (statement := /-- The matrix $\Delta_{ab}(u)$ of \cref{def:hermitian-single} satisfies $\|\Delta_{ab}(u)\|\le2|u|$. -/)
  (proof := /-- The operator norm is at most the Hilbert--Schmidt norm, \cref{lem:opnorm-le-hs}, which is at most the sum of the absolute values of the entries, bounded in \cref{lem:hermitian-single-sum}. -/)
  (latexEnv := "lemma")]
theorem _root_.Matrix.norm_hermitianSingle_le (a b : n) (u : ℂ) :
    ‖hermitianSingle a b u‖ ≤ 2 * ‖u‖ := by
  refine (l2_opNorm_le_sqrt_sum_norm_sq _).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (sum_norm_hermitianSingle_le a b u) 2)
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _

/-- The trace of a matrix against a Hermitian matrix unit is at most `2 * ‖u‖ * ‖M‖`. -/
-- leanbrowse: supporting = entry directions
@[blueprint "lem:hermitian-single-trace"
  (title := /-- Traces against a Hermitian matrix unit -/)
  (statement := /-- The matrix $\Delta_{ab}(u)$ of \cref{def:hermitian-single} satisfies $|\operatorname{tr}(\Delta_{ab}(u)M)|\le2|u|\|M\|$ for every square matrix $M$. -/)
  (proof := /-- By \cref{lem:hermitian-single-apply} the trace is $uM_{ba}+\bar uM_{ab}$, and the entries of $M$ are at most $\|M\|$. -/)
  (latexEnv := "lemma")]
theorem _root_.Matrix.norm_trace_hermitianSingle_mul_le (a b : n) (u : ℂ) (M : Matrix n n ℂ) :
    ‖(hermitianSingle a b u * M).trace‖ ≤ 2 * ‖u‖ * ‖M‖ := by
  rw [hermitianSingle_apply, add_mul, trace_add, trace_single_mul, trace_single_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, RCLike.norm_conj]
  have := norm_apply_le_l2_opNorm M
  calc _ ≤ ‖u‖ * ‖M‖ + ‖u‖ * ‖M‖ := by gcongr <;> exact this _ _
    _ = _ := by ring

/-- The compressed Green function at height `y`. -/
private theorem norm_pairProj_mul_greenFunction_le {B : Matrix n n ℂ} (hB : B.IsHermitian) (a b : n)
    (E : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖pairProj a b * greenFunction B (E + y * I) * pairProj a b‖ ≤ y⁻¹ := by
  have him : ((E : ℂ) + y * I).im = y := by simp
  have h₁ := hB.norm_greenFunction_le (z := E + y * I) (by rw [him]; exact hy.ne')
  have p₁ := norm_pairProj_le_one a b
  rw [him, abs_of_pos hy] at h₁
  refine norm_mul₃_le.trans ?_
  calc _ ≤ 1 * y⁻¹ * 1 := by gcongr
    _ = _ := by ring

/-- The compressed Green function of a regular matrix after a change of one entry, at the points and
at the height that enter the smooth version of the eigenvalue. -/
@[blueprint "lem:regular-green-entry-change"
  (title := /-- Regular matrices after a change of one entry -/)
  (statement := /-- Let $A$ be regular near $g$ with constant $q\ge100$, \cref{def:regular-matrix-near}, where $q^{40}\le N$. Let $E$ be a point of the grid of \cref{def:bulk-regularized-eigenvalue}, $\eta=1/(Nq^{16})$ and $|u|\le q/\sqrt N$. Let $p$ be the projection onto the coordinates $a,b$ and $\Delta_{ab}$ as in \cref{def:hermitian-single}. Then the Green function $G$ of $A+\Delta_{ab}(u)$ satisfies $\|p\,G(E+\mathrm i\eta)\,p\|\le4q^{18}$. -/)
  (proof := /-- The entries of the Green function of $A$ at height $\eta$ are at most $q^{18}$ by \cref{lem:regular-green-small-height}. Those of $A+\Delta_{ab}(u)$ are at most $2q^{18}$ by \cref{prop:green-perturbed-bound}, since $q^{18}\cdot2q/\sqrt N\le\frac12$. -/)
  (latexEnv := "lemma")]
private theorem IsRegularMatrixNear.norm_pairProj_mul_greenFunction_le {A : Matrix n n ℂ}
    {k : Fin (Fintype.card n)} {g q : ℝ} (h : IsRegularMatrixNear A k g q) (hq : 100 ≤ q)
    (hN : q ^ 40 ≤ Fintype.card n) (a b : n) {u : ℂ} (hu : ‖u‖ ≤ q / √(Fintype.card n)) {l : ℕ}
    (hl : l < ⌈2 * q ^ 18⌉₊) :
    ‖pairProj a b * greenFunction (A + hermitianSingle a b u)
      ((g - q ^ 2 / Fintype.card n + l * (Fintype.card n * q ^ 16)⁻¹ : ℝ) +
        ((Fintype.card n * q ^ 16)⁻¹ : ℝ) * I) * pairProj a b‖ ≤ 4 * q ^ 18 := by
  have hq1 : 1 ≤ q := by linarith
  have hN0 : (0 : ℝ) < Fintype.card n := (pow_pos (by linarith) 40).trans_le hN
  have hη : (0 : ℝ) < (Fintype.card n * q ^ 16)⁻¹ := by positivity
  have hG := h.norm_greenFunction_apply_le_of_inv_le hq1
    ((le_self_pow₀ hq1 (by norm_num)).trans hN) (one_le_pow₀ hq1 (n := 16))
    (abs_grid_sub_le (g := g) hN0 hq1 hl) le_rfl
  have him : ∀ E : ℝ, ((E : ℂ) + ((Fintype.card n * q ^ 16)⁻¹ : ℝ) * I).im ≠ 0 := fun E ↦ by
    rw [add_im, ofReal_im, zero_add, im_ofReal_mul, I_im, mul_one]
    exact hη.ne'
  have hs : q ^ 2 * q ^ 16 * (2 * (q / √(Fintype.card n))) ≤ 1 / 2 := by
    have h₁ : q ^ 20 ≤ √(Fintype.card n) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← pow_mul]; exact hN
    have h₂ : 0 < √(Fintype.card n : ℝ) := Real.sqrt_pos.2 hN0
    rw [show q ^ 2 * q ^ 16 * (2 * (q / √(Fintype.card n))) =
      2 * q ^ 19 / √(Fintype.card n) by ring, div_le_iff₀ h₂]
    have h₃ : 100 * q ^ 19 ≤ q * q ^ 19 := by gcongr
    nlinarith [pow_pos (zero_lt_one.trans_le hq1) 19]
  have hG' := norm_greenFunction_add_apply_le (h.isHermitian.isUnit_sub_smul_one (him _))
    ((h.isHermitian.add (isHermitian_hermitianSingle a b u)).isUnit_sub_smul_one (him _)) hG
    ((sum_norm_hermitianSingle_le a b u).trans (mul_le_mul_of_nonneg_left hu zero_le_two))
    (by linarith)
  refine (norm_pairProj_mul_mul_le a b (B := 2 * q ^ 18) (by positivity)
    fun i j ↦ (hG' i j).trans ?_).trans_eq (by ring)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_pos (zero_lt_one.trans_le hq1) 18]

variable {m : ℕ} {F : (Fin m → ℝ) → ℝ} {K q : ℝ}

/-- **The third derivative in one entry.** Let `F` have derivatives up to order `3` of size at most
`K`, and let `φ(A) = F (N (ℓ_j(A) - g_j))_j`, where `ℓ_j` is the smooth version of the eigenvalue
with label `k_j` near `g_j`. If `A` is regular near all `g_j` with constant `q`, then the third
derivative of `φ` in one entry is at most `C K q ^ 60` for changes of the entry of size at most
`q / √N`. At all Hermitian matrices it is at most `C K N ^ 5`. The constant `C` is universal. -/
@[blueprint "prop:bulk-regularized-eigenvalue-derivative"
  (title := /-- The third derivative in one entry -/)
  (statement := /-- There is a universal constant $C\ge1$ with the following property. Let $q\ge100$ and $q^{40}\le N$. Let $k_j<N$ and $g_j\in\mathbb R$ for $1\le j\le m$, and let $F\colon\mathbb R^m\to\mathbb R$ be three times continuously differentiable with $\|D^iF\|_\infty\le K$ for $i\le3$. Put $\varphi(A)=F\big((N(\ell_{k_j,g_j,q}(A)-g_j))_j\big)$ with the functions of \cref{def:bulk-regularized-eigenvalue}. Let $A$ be a Hermitian $N\times N$ matrix, and let $\Delta_{ab}$ be as in \cref{def:hermitian-single}. Then $\|D^3_u\varphi(A+\Delta_{ab}(u))\|\le CKN^5$ for all $u\in\mathbb C$. If $A$ is regular near $g_j$ for the label $k_j$ with constant $q$ for all $j$, \cref{def:regular-matrix-near}, then $\|D^3_u\varphi(A+\Delta_{ab}(u))\|\le CKq^{60}$ for $|u|\le q/\sqrt N$. -/)
  (proof := /-- Apply \cref{thm:regularized-eigenvalue-derivatives} with $T=\Delta_{ab}$, the projection $p$ onto the coordinates $a,b$, $c=2$ and $N m h\le3q^2$. In the first case $\|pGp\|\le1/\eta=Nq^{16}$. In the second case $\|pGp\|\le4q^{18}$ by \cref{lem:regular-green-entry-change}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_norm_iteratedFDeriv_bulkRegularizedEigenvalue_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ} {F : (Fin m → ℝ) → ℝ}
      {K q : ℝ}, 100 ≤ q → q ^ 40 ≤ Fintype.card n → ContDiff ℝ 3 F →
      (∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i F x‖ ≤ K) →
      ∀ {A : Matrix n n ℂ}, A.IsHermitian → ∀ (k : Fin m → Fin (Fintype.card n)) (g : Fin m → ℝ)
        (a b : n) (u : ℂ),
      ‖iteratedFDeriv ℝ 3 (fun u ↦ F fun j ↦ Fintype.card n *
          (bulkRegularizedEigenvalue (A + hermitianSingle a b u) (k j) (g j) q - g j)) u‖ ≤
        K * (C * Fintype.card n ^ 5) ∧
      ((∀ j, IsRegularMatrixNear A (k j) (g j) q) → ‖u‖ ≤ q / √(Fintype.card n) →
        ‖iteratedFDeriv ℝ 3 (fun u ↦ F fun j ↦ Fintype.card n *
          (bulkRegularizedEigenvalue (A + hermitianSingle a b u) (k j) (g j) q - g j)) u‖ ≤
            K * (C * q ^ 60)) := by
  obtain ⟨C, hC, hmain⟩ := exists_forall_norm_iteratedFDeriv_comp_regularizedEigenvalue_le
  refine ⟨(24 * C) ^ 3, one_le_pow₀ (by linarith), ?_⟩
  intro n _ _ m F K q hq hN hF hK A hA k g a b u
  have hq1 : 1 ≤ q := by linarith
  have h1N : (1 : ℝ) ≤ Fintype.card n := (one_le_pow₀ hq1).trans hN
  have hN0 : (0 : ℝ) < Fintype.card n := by linarith
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by norm_num) 0)
  have hAu (u : ℂ) : (A + hermitianSingle a b u).IsHermitian :=
    hA.add (isHermitian_hermitianSingle a b u)
  have p₂ := pairProj_mul_hermitianSingle_mul a b
  have hη : (0 : ℝ) < (Fintype.card n * q ^ 16)⁻¹ := by positivity
  have hη1 : (Fintype.card n * q ^ 16 : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le h1N (one_le_pow₀ hq1))
  have hY1 : (1 : ℝ) ≤ Fintype.card n ^ 6 := one_le_pow₀ h1N
  have hm (j : Fin m) : (Fintype.card n : ℝ) * (⌈2 * q ^ 18⌉₊ * (Fintype.card n * q ^ 16)⁻¹) ≤
      3 * q ^ 2 := by
    obtain ⟨-, h₂, h₃⟩ := grid_le hN0 hq1
    calc _ ≤ Fintype.card n * (2 * q ^ 2 / Fintype.card n + q ^ 2 / Fintype.card n) := by
          gcongr; exact h₂.trans (by gcongr)
      _ = _ := by field_simp; norm_num
  have hbound {Γ : ℝ} := (hmain (A := A) (T := (hermitianSingle a b).toLinearMap) hAu p₂ zero_le_two
    (norm_hermitianSingle_le a b) (norm_trace_hermitianSingle_mul_le a b)
    hη.le (by nlinarith : 1 ≤ 3 * q ^ 2) hη (hη1.trans hY1) (k := fun j ↦ (k j : ℕ))
    (m := fun _ ↦ ⌈2 * q ^ 18⌉₊) (a := fun j ↦ g j - q ^ 2 / Fintype.card n) (g := g) hm hF hK).2
    (x := u) (Γ := Γ)
  have hp (E : ℝ) {y : ℝ} (hy : 0 < y) := norm_pairProj_mul_greenFunction_le (hAu u) a b E hy
  have hpY (E : ℝ) {Γ : ℝ} (hΓ : 1 ≤ Γ) : ‖pairProj a b * greenFunction
      (A + hermitianSingle a b u) (E + (Fintype.card n ^ 6 : ℝ) * I) * pairProj a b‖ ≤ Γ :=
    (hp E (by positivity)).trans ((inv_le_one_of_one_le₀ hY1).trans hΓ)
  refine ⟨?_, fun hreg hu ↦ ?_⟩
  · have hΓ : (1 : ℝ) ≤ Fintype.card n * q ^ 16 :=
      one_le_mul_of_one_le_of_one_le h1N (one_le_pow₀ hq1)
    refine (hbound (Γ := Fintype.card n * q ^ 16) (by linarith)
      (fun j l _ ↦ ⟨(hp _ hη).trans_eq (inv_inv _), hpY _ hΓ⟩) 3 le_rfl).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hK0
    have h₁ : q ^ 54 ≤ (Fintype.card n : ℝ) ^ 2 := by
      calc q ^ 54 ≤ (q ^ 40) ^ 2 := by
            rw [← pow_mul]; exact pow_le_pow_right₀ hq1 (by norm_num)
        _ ≤ _ := by gcongr
    calc _ = (6 * C) ^ 3 * (Fintype.card n ^ 3 * q ^ 54) := by ring
      _ ≤ (24 * C) ^ 3 * (Fintype.card n ^ 3 * Fintype.card n ^ 2) := by gcongr; norm_num
      _ = _ := by ring
  · have hΓ : 1 ≤ 4 * q ^ 18 := by nlinarith [one_le_pow₀ hq1 (n := 18)]
    refine (hbound (Γ := 4 * q ^ 18) (by linarith)
      (fun j l hl ↦ ⟨(hreg j).norm_pairProj_mul_greenFunction_le hq hN a b hu hl, hpY _ hΓ⟩) 3
      le_rfl).trans (mul_le_mul_of_nonneg_left (le_of_eq (by ring)) hK0)

/-- A common bound for a linear matrix family and its trace pairing. -/
-- leanbrowse: supporting = smoothness on the ambient space
@[blueprint "lem:matrix-direction-bounds"
  (title := /-- Bounds on a matrix family -/)
  (statement := /-- For a linear family $T$ on a finite dimensional space and matrix size $N\ge1$, some $c\ge1$ satisfies $\|Tu\|\le c\|u\|$ and $|\operatorname{tr}(Tu M)|\le c\|u\|\|M\|$. -/)
  (proof := /-- Sum the operator norm bound on the diagonal. -/)
  (latexEnv := "lemma")]
theorem exists_matrix_direction_bounds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] Matrix n n ℂ) (h1N : (1 : ℝ) ≤ Fintype.card n) :
    ∃ c : ℝ, 1 ≤ c ∧ (∀ u, ‖T u‖ ≤ c * ‖u‖) ∧
      ∀ u M, ‖(T u * M).trace‖ ≤ c * ‖u‖ * ‖M‖ := by
  set c : ℝ := Fintype.card n * (‖T.toContinuousLinearMap‖ + 1) with hc
  have hT₁ (u : V) : ‖T u‖ ≤ (‖T.toContinuousLinearMap‖ + 1) * ‖u‖ :=
    (T.toContinuousLinearMap.le_opNorm u).trans (by gcongr; linarith)
  have hTn : 0 ≤ ‖T.toContinuousLinearMap‖ := norm_nonneg _
  have hc1 : 1 ≤ c := one_le_mul_of_one_le_of_one_le h1N (by linarith)
  have hT₂ (u : V) : ‖T u‖ ≤ c * ‖u‖ := (hT₁ u).trans (by
    gcongr; exact le_mul_of_one_le_left (by positivity) h1N)
  have htr (u : V) (M : Matrix n n ℂ) : ‖(T u * M).trace‖ ≤ c * ‖u‖ * ‖M‖ := by
    rw [trace]
    refine (norm_sum_le_of_le (f := fun i ↦ (T u * M).diag i) _ fun i _ ↦
      norm_apply_le_l2_opNorm _ i i).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    calc _ ≤ Fintype.card n * ((‖T.toContinuousLinearMap‖ + 1) * ‖u‖ * ‖M‖) := by
          gcongr; exact (norm_mul_le _ _).trans (by gcongr; exact hT₁ u)
      _ = _ := by rw [hc]; ring
  exact ⟨c, hc1, hT₂, htr⟩

/-- **Smoothness at all matrices.** The function `φ` of
`exists_forall_norm_iteratedFDeriv_bulkRegularizedEigenvalue_le` is smooth along affine families of
Hermitian matrices, and its derivatives up to order `3` are bounded. The bound depends on the
dimension. -/
@[blueprint "prop:bulk-regularized-eigenvalue-smooth"
  (title := /-- Smoothness -/)
  (statement := /-- Let $q\ge1$ and $N\ge1$, and let $\varphi$ be as in \cref{prop:bulk-regularized-eigenvalue-derivative}. Let $T$ be a linear map from a finite-dimensional real normed space to the $N\times N$ matrices with Hermitian values. Then $\varphi\circ T$ is three times continuously differentiable, and its derivatives of order at most $3$ are bounded. -/)
  (proof := /-- Apply \cref{thm:regularized-eigenvalue-derivatives} with $p=1$, $c$ larger than $N$ times the norm of $T$, and $\Gamma=1/\eta$. -/)
  (latexEnv := "proposition")]
theorem exists_forall_norm_iteratedFDeriv_comp_bulkRegularizedEigenvalue_le {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {T : V →ₗ[ℝ] Matrix n n ℂ}
    (hT : ∀ x, (T x).IsHermitian) (hq : 1 ≤ q) (hN : 1 ≤ Fintype.card n) (hF : ContDiff ℝ 3 F)
    (hK : ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i F x‖ ≤ K) (k : Fin m → ℕ) (g : Fin m → ℝ) :
    ContDiff ℝ 3 (fun x ↦ F fun j ↦
      Fintype.card n * (bulkRegularizedEigenvalue (T x) (k j) (g j) q - g j)) ∧
    ∃ K' : ℝ, ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i (fun x ↦ F fun j ↦
      Fintype.card n * (bulkRegularizedEigenvalue (T x) (k j) (g j) q - g j)) x‖ ≤ K' := by
  obtain ⟨C, hC, hmain⟩ := exists_forall_norm_iteratedFDeriv_comp_regularizedEigenvalue_le
  have h1N : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < Fintype.card n := by linarith
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by norm_num) 0)
  obtain ⟨c, hc1, hT₂, htr⟩ := exists_matrix_direction_bounds T h1N
  have hη : (0 : ℝ) < (Fintype.card n * q ^ 16)⁻¹ := by positivity
  have hη0 : (1 : ℝ) ≤ Fintype.card n * q ^ 16 :=
    one_le_mul_of_one_le_of_one_le h1N (one_le_pow₀ hq)
  have hη1 : (Fintype.card n * q ^ 16 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hη0
  have hY1 : (1 : ℝ) ≤ Fintype.card n ^ 6 := one_le_pow₀ h1N
  set Q : ℝ := Fintype.card n * (⌈2 * q ^ 18⌉₊ * (Fintype.card n * q ^ 16)⁻¹) + 1 with hQ
  have hQ1 : 1 ≤ Q := by rw [hQ]; linarith [show (0 : ℝ) ≤ Fintype.card n *
    (⌈2 * q ^ 18⌉₊ * (Fintype.card n * q ^ 16)⁻¹) by positivity]
  obtain ⟨h₁, h₂⟩ := hmain (A := 0) (T := T) (fun x ↦ by rw [zero_add]; exact hT x) (p := 1)
    (fun u ↦ by rw [one_mul, mul_one]) (zero_le_one.trans hc1) hT₂ htr hη.le hQ1 hη
    (hη1.trans hY1) (k := k) (m := fun _ ↦ ⌈2 * q ^ 18⌉₊)
    (a := fun j ↦ g j - q ^ 2 / Fintype.card n) (g := g) (fun _ ↦ by rw [hQ]; linarith) hF hK
  simp only [zero_add] at h₁ h₂
  have hG (x : V) (E : ℝ) {y : ℝ} (hy : (Fintype.card n * q ^ 16 : ℝ)⁻¹ ≤ y) :
      ‖1 * greenFunction (T x) (E + y * I) * 1‖ ≤ Fintype.card n * q ^ 16 := by
    have him : ((E : ℂ) + y * I).im = y := by simp
    have hy0 : 0 < y := hη.trans_le hy
    rw [one_mul, mul_one]
    refine ((hT x).norm_greenFunction_le (by rw [him]; exact hy0.ne')).trans ?_
    rw [him, abs_of_pos hy0]
    exact inv_le_of_inv_le₀ (by positivity) hy
  set B : ℝ := C * (Q * (c * (Fintype.card n * q ^ 16))) with hB
  have hcΓ : 1 ≤ c * (Fintype.card n * q ^ 16) := one_le_mul_of_one_le_of_one_le hc1 hη0
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC (one_le_mul_of_one_le_of_one_le hQ1 hcΓ)
  refine ⟨h₁, K * B ^ 3, fun i hi x ↦ (h₂ hcΓ (fun j l _ ↦ ⟨hG x _ le_rfl,
    hG x _ (hη1.trans hY1)⟩) i hi).trans ?_⟩
  gcongr

end Derivatives

end RandomMatrix

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Symmetric

import Architect
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Powers and gaps of symmetric operators

Elementary facts on a symmetric bounded operator `T` of an inner product space, proved without the
spectral theorem.

## Main statements

* `ContinuousLinearMap.norm_apply_pow_le`: `‖T x‖ ^ (n + 1) ≤ ‖T ^ (n + 1) x‖ * ‖x‖ ^ n`.
* `ContinuousLinearMap.norm_apply_le_of_norm_pow_apply_le`: a gap of a power gives a gap.
* `ContinuousLinearMap.eq_smul_of_gap`: a gap makes the eigenvalue simple.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {T : E →L[𝕜] E}

/-- For a symmetric operator, `‖T x‖ ^ (n + 1) ≤ ‖T ^ (n + 1) x‖ * ‖x‖ ^ n`. -/
-- leanbrowse: supporting = powers
@[blueprint "lem:symmetric-power-norm"
  (title := /-- Norms along powers of a symmetric operator -/)
  (statement := /-- If $T$ is a symmetric bounded operator on an inner product space, then $\|Tx\|^{n+1}\le\|T^{n+1}x\|\,\|x\|^n$. -/)
  (proof := /-- Induction on $n$, applied to $Tx$, together with $\|Tx\|^2=\langle x,T^2x\rangle\le\|x\|\,\|T^2x\|$. No spectral theorem is used. -/)
  (latexEnv := "lemma")]
theorem norm_apply_pow_le (hT : T.IsSymmetric) (n : ℕ) (x : E) :
    ‖T x‖ ^ (n + 1) ≤ ‖(T ^ (n + 1)) x‖ * ‖x‖ ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne (T x) 0 with h | h
    · rw [h, norm_zero, zero_pow (by simp)]
      positivity
    have h₀ : 0 < ‖T x‖ ^ n := pow_pos (norm_pos_iff.2 h) n
    have h₁ : ‖T x‖ ^ 2 ≤ ‖x‖ * ‖T (T x)‖ := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
      exact (congrArg RCLike.re (hT x (T x))).trans_le (re_inner_le_norm _ _)
    have h₂ := ih (T x)
    refine le_of_mul_le_mul_right ?_ h₀
    calc
      ‖T x‖ ^ (n + 1 + 1) * ‖T x‖ ^ n = (‖T x‖ ^ 2) ^ (n + 1) := by ring
      _ ≤ (‖x‖ * ‖T (T x)‖) ^ (n + 1) := pow_le_pow_left₀ (sq_nonneg _) h₁ _
      _ = ‖x‖ ^ (n + 1) * ‖T (T x)‖ ^ (n + 1) := mul_pow _ _ _
      _ ≤ ‖x‖ ^ (n + 1) * (‖(T ^ (n + 1)) (T x)‖ * ‖T x‖ ^ n) := by gcongr
      _ = _ := by
        rw [show (T ^ (n + 1)) (T x) = (T ^ (n + 1 + 1)) x by rw [pow_succ T (n + 1)]; rfl]
        ring

/-- A gap for a power of a symmetric operator gives a gap for the operator. -/
@[blueprint "lem:gap-from-power"
  (title := /-- Gap from a power -/)
  (statement := /-- Let $T$ be symmetric, $L\ge1$ and $r>0$. If $\|T^Lx\|\le(r^L-\delta)\|x\|$, then $\|Tx\|\le\bigl(1-\tfrac{\delta}{Lr^L}\bigr)r\|x\|$. -/)
  (proof := /-- By \cref{lem:symmetric-power-norm}, $\|Tx\|^L\le(1-\delta r^{-L})r^L\|x\|^L$. Bernoulli's inequality bounds the first factor by $(1-\delta/(Lr^L))^L$. -/)
  (latexEnv := "lemma")]
theorem norm_apply_le_of_norm_pow_apply_le (hT : T.IsSymmetric) {L : ℕ} (hL : L ≠ 0) {r δ : ℝ}
    (hr : 0 < r) {x : E} (h : ‖(T ^ L) x‖ ≤ (r ^ L - δ) * ‖x‖) :
    ‖T x‖ ≤ (1 - δ / (L * r ^ L)) * r * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL
  have hL' : (1 : ℝ) ≤ (n + 1 : ℕ) := by simp
  have hrL : 0 < r ^ (n + 1) := pow_pos hr _
  have hδ : δ / r ^ (n + 1) ≤ 1 := by
    rw [div_le_one hrL]
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) hx')
  have hδ' : 0 ≤ 1 - δ / ((n + 1 : ℕ) * r ^ (n + 1)) := by
    rw [mul_comm, ← div_div, sub_nonneg, div_le_one (by positivity)]
    exact hδ.trans hL'
  refine le_of_pow_le_pow_left₀ hL (by positivity) ?_
  calc
    ‖T x‖ ^ (n + 1) ≤ ‖(T ^ (n + 1)) x‖ * ‖x‖ ^ n := norm_apply_pow_le hT n x
    _ ≤ (r ^ (n + 1) - δ) * ‖x‖ * ‖x‖ ^ n := by gcongr
    _ = (1 + (n + 1 : ℕ) * (-(δ / ((n + 1 : ℕ) * r ^ (n + 1))))) * (r * ‖x‖) ^ (n + 1) := by
      field_simp
      ring
    _ ≤ (1 + -(δ / ((n + 1 : ℕ) * r ^ (n + 1)))) ^ (n + 1) * (r * ‖x‖) ^ (n + 1) := by
      gcongr
      exact one_add_mul_le_pow (by linarith) _
    _ = _ := by rw [← mul_pow, ← sub_eq_add_neg, mul_assoc]

/-- If an operator contracts more strongly on the complement of a unit eigenvector `f`, the
eigenvalue is simple. -/
@[blueprint "lem:simple-from-gap"
  (title := /-- A gap makes the eigenvalue simple -/)
  (statement := /-- Let $\|f\|=1$, $Tf=rf$ and $\|Tu\|\le c\|u\|$ for all $u\perp f$, with $c<r$. If $Tu=ru$, then $u=\langle f,u\rangle f$. -/)
  (proof := /-- The vector $v=u-\langle f,u\rangle f$ is orthogonal to $f$ and $Tv=rv$, so $r\|v\|\le c\|v\|$ and $v=0$. -/)
  (latexEnv := "lemma")]
theorem eq_smul_of_gap {f : E} (hf : ‖f‖ = 1) {r c : ℝ}
    (hTf : T f = (r : 𝕜) • f) (hc : c < r) (hgap : ∀ u, ⟪f, u⟫_𝕜 = 0 → ‖T u‖ ≤ c * ‖u‖)
    {u : E} (hu : T u = (r : 𝕜) • u) : u = ⟪f, u⟫_𝕜 • f := by
  set v := u - ⟪f, u⟫_𝕜 • f with hv
  have hfv : ⟪f, v⟫_𝕜 = 0 := by
    rw [hv, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hf]
    simp
  have hTv : T v = (r : 𝕜) • v := by
    rw [hv, map_sub, map_smul, hu, hTf, smul_sub, smul_comm]
  have h := hgap v hfv
  rw [hTv, norm_smul, RCLike.norm_ofReal] at h
  have h0 : ‖v‖ ≤ 0 := by
    by_contra! h0
    exact absurd (le_of_mul_le_mul_right h h0) (not_le.2 (hc.trans_le (le_abs_self r)))
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

end ContinuousLinearMap

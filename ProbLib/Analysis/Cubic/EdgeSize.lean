/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Architect
import Mathlib.Tactic.FieldSimp

/-!
# The size of the density near an edge

The function `edgeSize Δ ω = ω ^ (1/2) / (Δ + ω) ^ (1/6)` describes the size of the density at the distance
`ω` from an edge next to a gap of length `Δ`. It is like a square root up to the distance `Δ`, and like a
cube root beyond it. This file has the definition and elementary bounds. All of them follow from
`(edgeSize Δ ω) ^ 6 = ω ^ 3 / (Δ + ω)`.

## Main definitions

* `CubicEquation.edgeSize`: the function `ω ^ (1/2) / (Δ + ω) ^ (1/6)`.

## Main statements

* `CubicEquation.edgeSize_nonneg_and_pow`: the sixth power.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Chapter 9.
-/

@[expose] public section

noncomputable section

namespace CubicEquation

variable {Δ ω k s q C : ℝ}

/-- The size of the density at the distance `ω ≥ 0` from an edge next to a gap of length comparable to
`Δ ≥ 0`. It is comparable to `ω ^ (1/2) Δ ^ (-1/6)` for `ω ≤ Δ` and to `ω ^ (1/3)` for `ω ≥ Δ`. For
`ω = 0` it is `0`. -/
@[blueprint "def:edge-size"
  (title := /-- Size of the density near an edge -/)
  (statement := /-- For $\Delta,\omega\ge0$ let $\Psi_\Delta(\omega)=\omega^{1/2}(\Delta+\omega)^{-1/6}$, and $\Psi_0(0)=0$. -/)]
def edgeSize (Δ ω : ℝ) : ℝ := ω ^ (1 / 2 : ℝ) / (Δ + ω) ^ (1 / 6 : ℝ)

/-- Comparison with `edgeSize` in terms of sixth powers. -/
@[blueprint "lem:edge-size-pow"
  (title := /-- Sixth power of the edge size -/)
  (statement := /-- For $\Delta,\omega\ge0$ one has $\Psi_\Delta(\omega)\ge0$ and $\Psi_\Delta(\omega)^6=\frac{\omega^3}{\Delta+\omega}$, \cref{def:edge-size}, with $\frac00=0$. -/)
  (proof := /-- Elementary. -/)
  (latexEnv := "lemma")]
theorem edgeSize_nonneg_and_pow {Δ ω : ℝ} (hΔ : 0 ≤ Δ) (hω : 0 ≤ ω) :
    0 ≤ edgeSize Δ ω ∧ edgeSize Δ ω ^ 6 = ω ^ 3 / (Δ + ω) := by
  refine ⟨by rw [edgeSize]; positivity, ?_⟩
  rw [edgeSize, div_pow, ← Real.rpow_mul_natCast hω, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

/-- `edgeSize` beyond a multiple of `Δ` is at least a multiple of the cube root. -/
-- leanbrowse: supporting = bounds for the size of an edge
@[blueprint "lem:edge-size-lower-far"
  (title := /-- The edge size far from the edge -/)
  (statement := /-- Let $\Delta,s\ge0$, $0\le k\le1$ and $k^3\Delta\le s^3$. Then $\Psi(s^3)\ge\frac k2s$ for the function $\Psi$ of \cref{def:edge-size}. -/)
  (proof := /-- Compare the sixth powers, \cref{lem:edge-size-pow}. -/)
  (latexEnv := "lemma")]
theorem mul_le_edgeSize (hΔ : 0 ≤ Δ) (hs : 0 ≤ s) (hk : 0 ≤ k) (hk1 : k ≤ 1)
    (h : k ^ 3 * Δ ≤ s ^ 3) : k / 2 * s ≤ edgeSize Δ (s ^ 3) := by
  have hs3 : 0 ≤ s ^ 3 := by positivity
  obtain ⟨h0, h1⟩ := edgeSize_nonneg_and_pow hΔ hs3
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) h0 ?_
  rw [h1]
  rcases hs.eq_or_lt with rfl | hs0
  · simp
  rw [le_div_iff₀ (by positivity)]
  have hk3 : k ^ 3 ≤ 1 := pow_le_one₀ hk hk1
  have hk30 : 0 ≤ k ^ 3 := by positivity
  have h2 : k ^ 6 * (Δ + s ^ 3) ≤ 2 * s ^ 3 := by
    calc k ^ 6 * (Δ + s ^ 3) = k ^ 3 * (k ^ 3 * Δ) + k ^ 3 * (k ^ 3 * s ^ 3) := by ring
      _ ≤ 1 * s ^ 3 + 1 * (1 * s ^ 3) := by gcongr
      _ = _ := by ring
  calc (k / 2 * s) ^ 6 * (Δ + s ^ 3) = s ^ 6 / 64 * (k ^ 6 * (Δ + s ^ 3)) := by ring
    _ ≤ s ^ 6 / 64 * (2 * s ^ 3) := by gcongr
    _ ≤ (s ^ 3) ^ 3 := by nlinarith [show 0 ≤ s ^ 9 by positivity]

/-- The size of an edge for a short gap is at least of the order of a cube root. -/
-- leanbrowse: supporting = bounds for the size of an edge
@[blueprint "lem:edge-size-short-gap"
  (title := /-- The edge size for a short gap -/)
  (statement := /-- If $0\le\Delta\le\omega$, then $\omega^2\le2\Psi(\omega)^6$ with the function of \cref{def:edge-size}. -/)
  (proof := /-- The sixth power is $\omega^3/(\Delta+\omega)$. -/)
  (latexEnv := "lemma")]
theorem sq_le_two_mul_edgeSize_pow {Δ ω : ℝ} (hΔ : 0 ≤ Δ) (hω : Δ ≤ ω) :
    ω ^ 2 ≤ 2 * edgeSize Δ ω ^ 6 := by
  rcases (hΔ.trans hω).eq_or_lt with h0 | h0
  · rw [← h0, zero_pow two_ne_zero]
    exact mul_nonneg two_pos.le (Even.pow_nonneg (by decide) _)
  rw [(edgeSize_nonneg_and_pow hΔ h0.le).2, mul_div_assoc', le_div_iff₀ (by linarith)]
  nlinarith [pow_pos h0 2]

/-- `edgeSize` is at most a multiple of `ω ^ (1/2) / Δ ^ (1/6)`. -/
-- leanbrowse: supporting = bounds for the size of an edge
@[blueprint "lem:edge-size-upper-near"
  (title := /-- The edge size near the edge -/)
  (statement := /-- Let $q>0$, $C\ge1$, $\omega\ge0$ and $q^3\le C\Delta$. Then $\Psi(\omega)\le Cq^{-1/2}\omega^{1/2}$ for the function $\Psi$ of \cref{def:edge-size}. -/)
  (proof := /-- Compare the sixth powers, \cref{lem:edge-size-pow}. -/)
  (latexEnv := "lemma")]
theorem edgeSize_le_mul_rpow (hq : 0 < q) (hC : 1 ≤ C) (hω : 0 ≤ ω) (h : q ^ 3 ≤ C * Δ) :
    edgeSize Δ ω ≤ C * (q ^ (-(1 / 2) : ℝ) * ω ^ (1 / 2 : ℝ)) := by
  have hq3 : 0 < q ^ 3 := by positivity
  have hC0 : 0 < C := by linarith
  have hΔ : 0 < Δ := (pos_iff_pos_of_mul_pos (hq3.trans_le h)).1 hC0
  obtain ⟨-, h1⟩ := edgeSize_nonneg_and_pow hΔ.le hω
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
  have h2 : (q ^ (-(1 / 2) : ℝ)) ^ 6 = (q ^ 3)⁻¹ := by
    rw [← Real.rpow_mul_natCast hq.le, ← Real.rpow_natCast q 3, ← Real.rpow_neg hq.le]
    norm_num
  have h3 : (ω ^ (1 / 2 : ℝ)) ^ 6 = ω ^ 3 := by
    rw [← Real.rpow_mul_natCast hω, ← Real.rpow_natCast ω 3]
    norm_num
  rw [h1, mul_pow, mul_pow, h2, h3, div_le_iff₀ (by positivity)]
  have h4 : C ≤ C ^ 6 := le_self_pow₀ hC (by norm_num)
  have h5 : q ^ 3 ≤ C ^ 6 * (Δ + ω) := by
    calc q ^ 3 ≤ C * Δ := h
      _ ≤ C ^ 6 * (Δ + ω) := by gcongr; linarith
  calc ω ^ 3 = (q ^ 3)⁻¹ * ω ^ 3 * q ^ 3 := by field_simp
    _ ≤ (q ^ 3)⁻¹ * ω ^ 3 * (C ^ 6 * (Δ + ω)) := by gcongr
    _ = _ := by ring

/-- Comparison of `edgeSize` with a number `Y` such that `ω` is at most of the order `Y² (v + Y)`. -/
-- leanbrowse: supporting = bounds for the size of an edge
@[blueprint "lem:edge-size-le"
  (title := /-- The edge size as a lower bound -/)
  (statement := /-- Let $K\ge1$, $v,Y,\omega\ge0$ and $\omega\le KY^2(v+Y)$. Then $\Psi_{v^3}(\omega)\le2KY$, \cref{def:edge-size}. -/)
  (proof := /-- Compare the sixth powers, \cref{lem:edge-size-pow}. If $Y^3\le\omega$, then $\omega^3\le4K^3Y^6(v^3+Y^3)\le4K^3Y^6(v^3+\omega)$. Otherwise $\omega^3\le Y^6\omega$. -/)
  (latexEnv := "lemma")]
theorem edgeSize_le_mul {K v Y ω : ℝ} (hK : 1 ≤ K) (hv : 0 ≤ v) (hY : 0 ≤ Y) (hω : 0 ≤ ω)
    (h : ω ≤ K * (Y ^ 2 * (v + Y))) : edgeSize (v ^ 3) ω ≤ 2 * K * Y := by
  obtain ⟨-, h1⟩ := edgeSize_nonneg_and_pow (pow_nonneg hv 3) hω
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
  rw [h1]
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  have hK3 : K ^ 3 ≤ K ^ 6 := pow_le_pow_right₀ hK (by norm_num)
  have hK1 : 1 ≤ K ^ 6 := one_le_pow₀ hK
  have h0 : 0 ≤ Y ^ 6 * (v ^ 3 + ω) := by positivity
  rw [show (2 * K * Y) ^ 6 * (v ^ 3 + ω) = 64 * K ^ 6 * (Y ^ 6 * (v ^ 3 + ω)) by ring]
  rcases le_total (Y ^ 3) ω with h2 | h2
  · have h3 : (v + Y) ^ 3 ≤ 4 * (v ^ 3 + Y ^ 3) := by
      nlinarith [mul_nonneg (add_nonneg hv hY) (sq_nonneg (v - Y))]
    calc ω ^ 3 ≤ (K * (Y ^ 2 * (v + Y))) ^ 3 := by gcongr
      _ = K ^ 3 * (Y ^ 6 * (v + Y) ^ 3) := by ring
      _ ≤ K ^ 6 * (Y ^ 6 * (4 * (v ^ 3 + ω))) := by gcongr; linarith
      _ = 4 * (K ^ 6 * (Y ^ 6 * (v ^ 3 + ω))) := by ring
      _ ≤ 64 * K ^ 6 * (Y ^ 6 * (v ^ 3 + ω)) := by
        rw [mul_assoc 64]; gcongr; norm_num
  · calc ω ^ 3 = ω ^ 2 * ω := by ring
      _ ≤ (Y ^ 3) ^ 2 * (v ^ 3 + ω) := by gcongr; linarith [pow_nonneg hv 3]
      _ = 1 * (Y ^ 6 * (v ^ 3 + ω)) := by ring
      _ ≤ _ := by gcongr; linarith

/-- Two upper bounds for `edgeSize`. -/
-- leanbrowse: supporting = bounds for the size of an edge
@[blueprint "lem:edge-size-le-of-le"
  (title := /-- Upper bounds for the edge size -/)
  (statement := /-- Let $m,\omega,v\ge0$ and $P\ge1$. If $\omega\le(Pv)^3$ or $\omega\le Pv^2m$, then $\Psi_{m^3}(\omega)\le Pv$, \cref{def:edge-size}. -/)
  (proof := /-- Compare the sixth powers, \cref{lem:edge-size-pow}: $\frac{\omega^3}{m^3+\omega}$ is at most $\omega^2$ and at most $(\omega/m)^3$. -/)
  (latexEnv := "lemma")]
theorem edgeSize_le_of_le {m ω v P : ℝ} (hm : 0 ≤ m) (hω : 0 ≤ ω) (hv : 0 ≤ v)
    (hP : 1 ≤ P) (h : ω ≤ (P * v) ^ 3 ∨ ω ≤ P * (v ^ 2 * m)) : edgeSize (m ^ 3) ω ≤ P * v := by
  obtain ⟨-, h1⟩ := edgeSize_nonneg_and_pow (pow_nonneg hm 3) hω
  have hPv : 0 ≤ P * v := by positivity
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) hPv ?_
  rw [h1]
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  rcases h with h | h
  · calc ω ^ 3 = ω ^ 2 * ω := by ring
      _ ≤ ((P * v) ^ 3) ^ 2 * (m ^ 3 + ω) := by gcongr; linarith [pow_nonneg hm 3]
      _ = _ := by ring
  · calc ω ^ 3 ≤ (P * (v ^ 2 * m)) ^ 3 := by gcongr
      _ = P ^ 3 * (v ^ 6 * m ^ 3) := by ring
      _ ≤ P ^ 6 * (v ^ 6 * (m ^ 3 + ω)) := by
        gcongr
        · norm_num
        · linarith
      _ = _ := by ring

/-- `edgeSize` on the outer half of an interval. -/
-- leanbrowse: supporting = bounds for the size of an edge
@[blueprint "lem:edge-size-half"
  (title := /-- The edge size on the outer half of an interval -/)
  (statement := /-- If $\Delta\ge0$ and $0\le\frac\omega2\le\omega^\prime\le\omega$, then $\frac12\Psi(\omega)\le\Psi(\omega^\prime)$ for the function $\Psi$ of \cref{def:edge-size}. -/)
  (proof := /-- Compare the sixth powers, \cref{lem:edge-size-pow}. -/)
  (latexEnv := "lemma")]
theorem half_mul_edgeSize_le {Δ ω ω' : ℝ} (hΔ : 0 ≤ Δ) (hω : 0 ≤ ω) (h1 : ω / 2 ≤ ω')
    (h2 : ω' ≤ ω) : 2⁻¹ * edgeSize Δ ω ≤ edgeSize Δ ω' := by
  have hω' : 0 ≤ ω' := by linarith
  obtain ⟨-, h3⟩ := edgeSize_nonneg_and_pow hΔ hω
  obtain ⟨h4, h5⟩ := edgeSize_nonneg_and_pow hΔ hω'
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) h4 ?_
  rw [mul_pow, h3, h5]
  rcases hω'.eq_or_lt with h6 | h6
  · have : ω = 0 := by linarith
    simp [this, ← h6]
  calc 2⁻¹ ^ 6 * (ω ^ 3 / (Δ + ω)) ≤ 2⁻¹ ^ 3 * (ω ^ 3 / (Δ + ω)) := by gcongr ?_ * _; norm_num
    _ = (ω / 2) ^ 3 / (Δ + ω) := by ring
    _ ≤ ω' ^ 3 / (Δ + ω') := by gcongr

end CubicEquation

end

end

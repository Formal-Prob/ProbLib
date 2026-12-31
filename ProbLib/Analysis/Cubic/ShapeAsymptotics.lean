/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.Shape

import Architect
import ProbLib.Analysis.Cubic.CubeRoot

/-!
# Asymptotics of the shape functions

The shape functions `CubicEquation.shapeEdge` and `CubicEquation.shapeMin` are compared with their
leading terms at infinity and at the origin. At infinity they differ from `2 ^ (-4 / 3) x ^ (1 / 3)`
and `2 ^ (-2 / 3) |x| ^ (1 / 3)` by a bounded amount, which is the emergence of a cube root cusp. The
last result controls the change of `shapeEdge` under a small relative error in the gap length.

All constants are numerical.

## Main statements

* `CubicEquation.abs_shapeEdge_sub_le`, `CubicEquation.abs_shapeMin_sub_le`: behaviour at infinity,
  with the constants `2 ^ (-4 / 3)` and `2 ^ (-2 / 3)`.
* `CubicEquation.abs_shapeEdge_sub_sqrt_le`, `CubicEquation.abs_shapeMin_sub_sq_le`: behaviour at the
  origin.
* `CubicEquation.abs_shapeEdge_dilation_sub_le`: the effect of a relative error in the gap length.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Definition 2.5 and Chapter 9

## Tags

cubic equation, shape function, cusp
-/

public section

namespace CubicEquation

variable {x ε : ℝ}

/-! ### Behaviour at infinity and at the origin -/

/-- The edge shape function differs from its cube root asymptotics by at most `1 / 2`. -/
@[blueprint "prop:shape-edge-asymptotic"
  (title := /-- Cube root asymptotics of the edge shape -/)
  (statement := /-- $|\Psi_{\rm edge}(\lambda)-2^{-4/3}\lambda^{1/3}|\le\frac12$ for $\lambda\ge0$, with \cref{def:shape-edge}. -/)
  (proof := /-- Compare cubes in \cref{prop:shape-edge-cubic}, using $\lambda\le\sqrt{(1+\lambda)\lambda}\le\lambda+\frac12$, \cref{lem:shape-edge-nonneg}, \cref{lem:cubic-real-cbrt} and $(2^{-4/3})^3=\frac1{16}$. -/)
  (latexEnv := "proposition")]
theorem abs_shapeEdge_sub_le (hx : 0 ≤ x) :
    |shapeEdge x - 2 ^ (-(4 / 3) : ℝ) * x ^ (1 / 3 : ℝ)| ≤ 1 / 2 := by
  have hE := shapeEdge_nonneg hx
  have h := shapeEdge_cubic hx
  set E := shapeEdge x
  set k := (2 : ℝ) ^ (-(4 / 3) : ℝ) * x ^ (1 / 3 : ℝ) with hk
  have hk0 : 0 ≤ k := by positivity
  have hk3 : k ^ 3 = x / 16 := by
    have h2 : ((2 : ℝ) ^ (-(4 / 3) : ℝ)) ^ 3 = 1 / 16 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg]
    rw [hk, mul_pow, h2, rpow_third_pow hx]; ring
  have hlow : x ≤ √((1 + x) * x) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hupp : √((1 + x) * x) ≤ x + 1 / 2 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  rw [abs_le]
  constructor
  · by_contra hcon
    have h1 : E < k - 1 / 2 := by linarith
    have h2 : E ^ 3 ≤ (k - 1 / 2) ^ 3 := by gcongr
    nlinarith [sq_nonneg (k - 5 / 16)]
  · rw [sub_le_iff_le_add']
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    nlinarith [sq_nonneg k]

/-- The minimum shape function differs from its cube root asymptotics by at most `1`. -/
@[blueprint "prop:shape-min-asymptotic"
  (title := /-- Cube root asymptotics of the minimum shape -/)
  (statement := /-- $|\Psi_{\min}(\lambda)-2^{-2/3}|\lambda|^{1/3}|\le1$ for $\lambda\in\mathbb R$, with \cref{def:shape-min}. -/)
  (proof := /-- With $k=2^{-2/3}|\lambda|^{1/3}$ and $M\ge0$ the value, \cref{prop:shape-min-cubic} gives $k\le1+M$ and \cref{lem:shape-min-sq} gives $M\le k$. Use also \cref{lem:shape-min-nonneg}, \cref{lem:cubic-real-cbrt} and $(2^{-2/3})^3=\frac14$. -/)
  (latexEnv := "proposition")]
theorem abs_shapeMin_sub_le (x : ℝ) :
    |shapeMin x - 2 ^ (-(2 / 3) : ℝ) * |x| ^ (1 / 3 : ℝ)| ≤ 1 := by
  have hM := shapeMin_nonneg x
  have h := shapeMin_cubic x
  have h2 := shapeMin_sq x
  set M := shapeMin x
  set k := (2 : ℝ) ^ (-(2 / 3) : ℝ) * |x| ^ (1 / 3 : ℝ) with hk
  have hk0 : 0 ≤ k := by positivity
  have hk3 : k ^ 3 = |x| / 4 := by
    have h3 : ((2 : ℝ) ^ (-(2 / 3) : ℝ)) ^ 3 = 1 / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg]
    rw [hk, mul_pow, h3, rpow_third_pow (abs_nonneg x)]; ring
  have hlow : |x| ≤ √(1 + x ^ 2) := Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
  rw [abs_le]
  constructor
  · have : k ≤ 1 + M := by
      refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
      nlinarith
    linarith
  · have : M ≤ k := by
      refine le_of_pow_le_pow_left₀ three_ne_zero hk0 ?_
      rw [hk3, le_div_iff₀ (by norm_num)]
      refine abs_le_of_sq_le_sq' ?_ (abs_nonneg x) |>.2
      rw [sq_abs, ← h2]
      have : (4 * M ^ 2) ^ 2 ≤ (4 * (1 + M) ^ 2 - 1) ^ 2 := by gcongr; nlinarith
      calc (M ^ 3 * 4) ^ 2 = M ^ 2 * (4 * M ^ 2) ^ 2 := by ring
        _ ≤ M * (M + 2) * (4 * (1 + M) ^ 2 - 1) ^ 2 := by gcongr; nlinarith
    linarith

/-- Square root behaviour of the edge shape function at the edge. -/
@[blueprint "prop:shape-edge-origin"
  (title := /-- Edge shape near the edge -/)
  (statement := /-- $|\Psi_{\rm edge}(\lambda)-\frac13\lambda^{1/2}|\le6\lambda^{3/2}$ for $\lambda\ge0$, with \cref{def:shape-edge}. -/)
  (proof := /-- Let $s=\lambda^{1/2}$. Then $s\le\sqrt{(1+\lambda)\lambda}\le s+s^3$ and $0\le E^3\le s^3$ by \cref{lem:shape-edge-nonneg}, \cref{lem:shape-edge-upper} and \cref{lem:cubic-real-sqrt}. Insert this into \cref{prop:shape-edge-cubic}. -/)
  (latexEnv := "proposition")]
theorem abs_shapeEdge_sub_sqrt_le (hx : 0 ≤ x) :
    |shapeEdge x - x ^ (1 / 2 : ℝ) / 3| ≤ 6 * x ^ (3 / 2 : ℝ) := by
  have hE := shapeEdge_nonneg hx
  have h := shapeEdge_cubic hx
  have hu := (shapeEdge_le hx).trans (min_le_left _ _)
  have h32 : x ^ (3 / 2 : ℝ) = (x ^ (1 / 2 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have hs := rpow_half_pow hx
  rw [h32]
  set s := x ^ (1 / 2 : ℝ)
  have hs0 : 0 ≤ s := by positivity
  set E := shapeEdge x
  have hE3 : E ^ 3 ≤ s ^ 3 := by gcongr
  have hlow : s ≤ √((1 + x) * x) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hupp : √((1 + x) * x) ≤ s + s ^ 3 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [← hs]
    nlinarith [pow_nonneg hs0 4, pow_nonneg hs0 6]
  have hE3' := pow_nonneg hE 3
  rw [abs_le]
  constructor <;> linarith

/-- Quadratic behaviour of the minimum shape function at the minimum. -/
@[blueprint "prop:shape-min-origin"
  (title := /-- Minimum shape near the minimum -/)
  (statement := /-- $|\Psi_{\min}(\lambda)-\frac1{18}\lambda^2|\le\lambda^4$ for $\lambda\in\mathbb R$, with \cref{def:shape-min}. -/)
  (proof := /-- By \cref{lem:shape-min-nonneg} and \cref{lem:shape-min-sq} the value $M$ satisfies $18M\le\lambda^2$, and $\lambda^2\le18M+657M^2$ if $M\le1$. -/)
  (latexEnv := "proposition")]
theorem abs_shapeMin_sub_sq_le (x : ℝ) : |shapeMin x - x ^ 2 / 18| ≤ x ^ 4 := by
  have hM := shapeMin_nonneg x
  have h := shapeMin_sq x
  set M := shapeMin x
  have h18 : 18 * M ≤ x ^ 2 := by
    rw [← h]
    have : 3 ^ 2 ≤ (4 * (1 + M) ^ 2 - 1) ^ 2 := by gcongr; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ M * (M + 2) by positivity)]
  have h4 : (18 * M) ^ 2 ≤ x ^ 4 := by
    calc (18 * M) ^ 2 ≤ (x ^ 2) ^ 2 := by gcongr
      _ = x ^ 4 := by ring
  rw [abs_le]
  constructor
  · rcases le_total M 1 with hM1 | hM1
    · have h2 : x ^ 2 ≤ 18 * M + 657 * M ^ 2 := by
        rw [← h]
        have e : M * (M + 2) * (4 * (1 + M) ^ 2 - 1) ^ 2 =
          18 * M + M ^ 2 * (105 + 224 * M + 216 * M ^ 2 + 96 * M ^ 3 + 16 * M ^ 4) := by ring
        rw [e]
        have h2 : M ^ 2 ≤ 1 := pow_le_one₀ hM hM1
        have h3 : M ^ 3 ≤ 1 := pow_le_one₀ hM hM1
        have h4 : M ^ 4 ≤ 1 := pow_le_one₀ hM hM1
        nlinarith [mul_le_mul_of_nonneg_left (show 105 + 224 * M + 216 * M ^ 2 + 96 * M ^ 3 +
          16 * M ^ 4 ≤ 657 by linarith) (sq_nonneg M)]
      nlinarith
    · nlinarith
  · nlinarith [sq_nonneg (x ^ 2)]

/-! ### Dilation -/

/-- The difference of the values of `16 E ^ 3 + 3 E` at the two sides of the dilation estimate. -/
@[blueprint "lem:shape-edge-dilation-identity"
  (title := /-- Identity for a dilation -/)
  (statement := /-- Let $\lambda\ge0$, $\varepsilon\ge-1$, $E=\Psi_{\rm edge}(\lambda)$, $Y=\Psi_{\rm edge}((1+\varepsilon)\lambda)$ and $q=\sqrt{1+\varepsilon}$. There are $A\ge\max\{1,\lambda^{1/2}\}$ and $B\ge0$ with $|B-A|(A+B)=|\varepsilon|\lambda$ and $(Y-qE)(3+16(Y^2+YqE+q^2E^2))=q(\lambda^{1/2}(B-A)-16\varepsilon E^3)$. -/)
  (proof := /-- Take $A=\sqrt{1+\lambda}$ and $B=\sqrt{1+(1+\varepsilon)\lambda}$, and subtract $q$ times \cref{prop:shape-edge-cubic} at $\lambda$ from the same equation at $(1+\varepsilon)\lambda$. -/)
  (latexEnv := "lemma")]
private theorem dilation_identity (hx : 0 ≤ x) (hε : -1 ≤ ε) :
    ∃ A B, 1 ≤ A ∧ x ^ (1 / 2 : ℝ) ≤ A ∧ 0 ≤ B ∧ |B - A| * (A + B) = |ε| * x ∧
      (shapeEdge ((1 + ε) * x) - √(1 + ε) * shapeEdge x) *
        (3 + 16 * (shapeEdge ((1 + ε) * x) ^ 2 +
          shapeEdge ((1 + ε) * x) * (√(1 + ε) * shapeEdge x) + (√(1 + ε) * shapeEdge x) ^ 2)) =
      √(1 + ε) * (x ^ (1 / 2 : ℝ) * (B - A) - 16 * ε * shapeEdge x ^ 3) := by
  have hε' : 0 ≤ 1 + ε := by linarith
  have hy : 0 ≤ (1 + ε) * x := mul_nonneg hε' hx
  have h1 := shapeEdge_cubic hx
  have h2 := shapeEdge_cubic hy
  have hA := Real.sq_sqrt (show 0 ≤ 1 + x by linarith)
  have hB := Real.sq_sqrt (show 0 ≤ 1 + (1 + ε) * x by linarith)
  have hq := Real.sq_sqrt hε'
  rw [Real.sqrt_mul (by linarith)] at h1
  rw [Real.sqrt_mul (by linarith), Real.sqrt_mul hε'] at h2
  rw [← Real.sqrt_eq_rpow]
  refine ⟨√(1 + x), √(1 + (1 + ε) * x), Real.one_le_sqrt.2 (by linarith),
    Real.sqrt_le_sqrt (by linarith), Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [← abs_of_nonneg (show 0 ≤ √(1 + x) + √(1 + (1 + ε) * x) by positivity), ← abs_mul,
      ← abs_of_nonneg hx, ← abs_mul, abs_of_nonneg hx]
    congr 1
    linear_combination hB - hA
  · linear_combination h2 - √(1 + ε) * h1 - 16 * √(1 + ε) * shapeEdge x ^ 3 * hq

/-- The identity for a dilation turns a bound `D` for its two terms into a bound for the difference. -/
@[blueprint "lem:shape-edge-dilation-bound"
  (title := /-- Bound from the identity for a dilation -/)
  (statement := /-- Let $0\le q\le\frac54$, $q^2=1+\varepsilon$, $\varepsilon\ge-\frac12$, $E,Y,s\ge0$ and $d\in\mathbb R$ satisfy $(Y-qE)(3+16(Y^2+YqE+q^2E^2))=q(sd-16\varepsilon E^3)$. If $s|d|\le|\varepsilon|D$ and $E^3\le D$, then $|Y-qE|(3+8E^2)\le22|\varepsilon|D$. -/)
  (proof := /-- The second factor on the left is at least $3+8E^2$, because $q^2\ge\frac12$. The right side is at most $17q|\varepsilon|D$. -/)
  (latexEnv := "lemma")]
private theorem dilation_bound {q E Y s d D : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 5 / 4)
    (hq2 : q ^ 2 = 1 + ε) (hε : -(1 / 2) ≤ ε) (hE : 0 ≤ E) (hY : 0 ≤ Y) (hs : 0 ≤ s)
    (hid : (Y - q * E) * (3 + 16 * (Y ^ 2 + Y * (q * E) + (q * E) ^ 2)) =
      q * (s * d - 16 * ε * E ^ 3)) (h1 : s * |d| ≤ |ε| * D) (h2 : E ^ 3 ≤ D) :
    |Y - q * E| * (3 + 8 * E ^ 2) ≤ 22 * |ε| * D := by
  have h3 : 3 + 8 * E ^ 2 ≤ 3 + 16 * (Y ^ 2 + Y * (q * E) + (q * E) ^ 2) := by
    have : 0 ≤ Y * (q * E) := by positivity
    rw [mul_pow, hq2]
    nlinarith [sq_nonneg Y, sq_nonneg E]
  have hD : 0 ≤ D := (pow_nonneg hE 3).trans h2
  calc |Y - q * E| * (3 + 8 * E ^ 2)
      ≤ |Y - q * E| * (3 + 16 * (Y ^ 2 + Y * (q * E) + (q * E) ^ 2)) := by gcongr
    _ = |(Y - q * E) * (3 + 16 * (Y ^ 2 + Y * (q * E) + (q * E) ^ 2))| := by
        rw [abs_mul, abs_of_pos (show 0 < 3 + 16 * (Y ^ 2 + Y * (q * E) + (q * E) ^ 2) by
          positivity)]
    _ = q * |s * d - 16 * ε * E ^ 3| := by rw [hid, abs_mul, abs_of_nonneg hq0]
    _ ≤ q * (s * |d| + 16 * |ε| * E ^ 3) := by
        gcongr
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg (pow_nonneg hE 3)]
        norm_num
    _ ≤ 5 / 4 * (|ε| * D + 16 * |ε| * D) := by gcongr
    _ ≤ 22 * |ε| * D := by nlinarith [mul_nonneg (abs_nonneg ε) hD]

/-- Effect of a small error in the gap length on the edge shape function. -/
@[blueprint "prop:shape-edge-dilation"
  (title := /-- Dilation of the edge shape -/)
  (statement := /-- For $\lambda\ge0$ and $|\varepsilon|\le\frac12$, $|\Psi_{\rm edge}((1+\varepsilon)\lambda)-(1+\varepsilon)^{1/2}\Psi_{\rm edge}(\lambda)|\le1000\,|\varepsilon|\min\{\lambda^{3/2},\lambda^{1/3}\}$, with \cref{def:shape-edge}. -/)
  (proof := /-- By \cref{lem:shape-edge-dilation-identity}, \cref{lem:shape-edge-dilation-bound}, \cref{lem:shape-edge-nonneg} and \cref{lem:shape-edge-upper} the difference times $3+8E^2$ is at most $22|\varepsilon|\lambda^{3/2}$ for $\lambda\le1$ and at most $22|\varepsilon|\lambda$ for $\lambda\ge1$. In the second case divide by $8E^2$, which is bounded below by \cref{lem:shape-edge-lower}. Powers are handled by \cref{lem:cubic-real-sqrt} and \cref{lem:cubic-real-cbrt}. -/)
  (latexEnv := "proposition")]
theorem abs_shapeEdge_dilation_sub_le (hx : 0 ≤ x) (hε : |ε| ≤ 1 / 2) :
    |shapeEdge ((1 + ε) * x) - √(1 + ε) * shapeEdge x| ≤
      1000 * |ε| * min (x ^ (3 / 2 : ℝ)) (x ^ (1 / 3 : ℝ)) := by
  obtain ⟨hε1, hε2⟩ := abs_le.1 hε
  have hq2 : √(1 + ε) ^ 2 = 1 + ε := Real.sq_sqrt (by linarith)
  have hq0 : 0 ≤ √(1 + ε) := Real.sqrt_nonneg _
  obtain ⟨A, B, hA1, hAs, hB, hAB, hid⟩ := dilation_identity hx (show -1 ≤ ε by linarith)
  set q := √(1 + ε)
  have hq : q ≤ 5 / 4 := le_of_sq_le_sq (by rw [hq2]; linarith) (by norm_num)
  have hE := shapeEdge_nonneg hx
  have hY := shapeEdge_nonneg (mul_nonneg (show 0 ≤ 1 + ε by linarith) hx)
  have hu := shapeEdge_le hx
  have hl := le_shapeEdge hx
  have h32 : x ^ (3 / 2 : ℝ) = (x ^ (1 / 2 : ℝ)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have hs := rpow_half_pow hx
  have hr := rpow_third_pow hx
  have hs0 : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
  have hr0 : 0 ≤ x ^ (1 / 3 : ℝ) := by positivity
  have hEs := hu.trans (min_le_left _ _)
  have hEr := hu.trans (min_le_right _ _)
  set E := shapeEdge x
  set Y := shapeEdge ((1 + ε) * x)
  have hrhs : ∀ D, x ^ (1 / 2 : ℝ) * |B - A| ≤ |ε| * D → E ^ 3 ≤ D →
      |Y - q * E| * (3 + 8 * E ^ 2) ≤ 22 * |ε| * D :=
    fun D ↦ dilation_bound hq0 hq hq2 hε1 hE hY hs0 hid
  have hT := abs_nonneg (Y - q * E)
  have hBA := abs_nonneg (B - A)
  rcases le_total x 1 with hx1 | hx1
  · have hmin : min (x ^ (3 / 2 : ℝ)) (x ^ (1 / 3 : ℝ)) = x ^ (3 / 2 : ℝ) :=
      min_eq_left (Real.rpow_le_rpow_of_exponent_ge' hx hx1 (by norm_num) (by norm_num))
    rw [hmin, h32]
    have h1 : |B - A| ≤ |ε| * x := by rw [← hAB]; nlinarith
    have h2 := hrhs ((x ^ (1 / 2 : ℝ)) ^ 3) (by
      calc x ^ (1 / 2 : ℝ) * |B - A| ≤ x ^ (1 / 2 : ℝ) * (|ε| * x) := by gcongr
        _ = |ε| * (x ^ (1 / 2 : ℝ)) ^ 3 := by
          nth_rw 2 [← hs]
          ring) (by gcongr)
    nlinarith [mul_nonneg hT (sq_nonneg E), mul_nonneg (abs_nonneg ε) (pow_nonneg hs0 3)]
  · have hmin : min (x ^ (3 / 2 : ℝ)) (x ^ (1 / 3 : ℝ)) = x ^ (1 / 3 : ℝ) :=
      min_eq_right (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
    have hmin' : min (x ^ (1 / 2 : ℝ)) (x ^ (1 / 3 : ℝ)) = x ^ (1 / 3 : ℝ) :=
      min_eq_right (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
    rw [hmin]
    rw [hmin'] at hl
    have hr1 : 1 ≤ x ^ (1 / 3 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    set r := x ^ (1 / 3 : ℝ)
    have h2 := hrhs (r ^ 3) (by rw [hr, ← hAB]; nlinarith) (by gcongr)
    have h3 : r ^ 2 ≤ 361 * E ^ 2 := by
      calc r ^ 2 ≤ (19 * E) ^ 2 := by gcongr
        _ = 361 * E ^ 2 := by ring
    have h4 := mul_le_mul_of_nonneg_left h3 hT
    have h5 := mul_nonneg (abs_nonneg ε) (pow_nonneg hr0 3)
    refine le_of_mul_le_mul_right ?_ (show 0 < r ^ 2 by positivity)
    linarith

end CubicEquation

end

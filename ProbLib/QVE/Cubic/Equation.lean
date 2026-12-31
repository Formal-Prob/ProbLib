/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Cubic.Coefficients

import Architect

/-!
# The cubic equation for the bad direction

Let `m` and `g` be solutions of the quadratic vector equation with errors `0` and `d`. Then
`u = (g - m) / ‖m‖` satisfies `j² u = (1 + j u) (F u + ‖m‖ d)`. We show that `u = Θ b + O(|Θ|² + ‖d‖)`
for the bad direction `b`, and that `Θ = φ (f u)` satisfies a cubic equation whose error is
quadratic in `d`, apart from two explicit averages of `d`.

## Main definitions

* `QVE.IsBadDirection`: the equations for the bad direction and the correction of second order.

## Main statements

* `QVE.CubicData.exists_isBadDirection`: existence and bounds.
* `QVE.IsBadDirection.norm_sub_smul_le`: the difference `u` is close to `Θ b`.
* `QVE.IsBadDirection.norm_cubic_le`: the cubic equation.
* `QVE.IsBadDirection.exists_norm_average_sub_le`: averages of `u`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Propositions 8.2 and 10.1.
-/

@[expose] public section

open Complex

namespace QVE

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
  {φ : A →ₗ[ℂ] ℂ} {F : A →ₗ[ℂ] A} {f r c s k b t u d : A} {μ a : ℂ} {lam α η σ ψ K : ℝ}

/-- The bad direction `b` and the correction `t` of second order. With `j = c - i s` the element `b` is
mapped to a multiple of `f` by `j² - F`, and `t` is orthogonal to `f` and is mapped to `j³ b²` up to a
multiple of `f`. For cubic data with small `α` these equations determine `b`, `t`, `μ`, `a`. -/
@[blueprint "def:cubic-bad-direction"
  (title := /-- Bad direction and correction -/)
  (statement := /-- In the setting of \cref{def:cubic-data} let $j=c-is$. The elements $b,t\in A$ and numbers $\mu,a\in\mathbb C$ are a \emph{bad direction} if $\varphi(fb)=1$, $j^2b-Fb=\mu f$, $\varphi(ft)=0$ and $j^2t-Ft=j^3b^2-af$. -/)]
structure IsBadDirection (φ : A →ₗ[ℂ] ℂ) (F : A →ₗ[ℂ] A) (f c s b t : A) (μ a : ℂ) : Prop where
  map_mul_b : φ (f * b) = 1
  b_eq : (c - I • s) ^ 2 * b - F b = μ • f
  map_mul_t : φ (f * t) = 0
  t_eq : (c - I • s) ^ 2 * t - F t = (c - I • s) ^ 3 * b ^ 2 - a • f

/-- **Existence of the bad direction.** -/
@[blueprint "prop:cubic-bad-direction-exists"
  (title := /-- Existence of the bad direction -/)
  (statement := /-- For cubic data, \cref{def:cubic-data}, with $16K^6\alpha\le1$ there is a bad direction, \cref{def:cubic-bad-direction}. -/)
  (proof := /-- The element $b$ is \cref{prop:cubic-bad-direction}, and $t$ is given by \cref{lem:cubic-inverse-exists}. -/)
  (latexEnv := "proposition")]
theorem CubicData.exists_isBadDirection (h : CubicData φ F f r c s k lam α η σ ψ K)
    (hα : 16 * K ^ 6 * α ≤ 1) : ∃ (b t : A) (μ a : ℂ), IsBadDirection φ F f c s b t μ a := by
  obtain ⟨b, μ, h1, h2, -⟩ := h.exists_bad_direction hα
  obtain ⟨t, a, h3, h4⟩ := h.exists_inverse hα ((c - I • s) ^ 3 * b ^ 2)
  exact ⟨b, t, μ, a, h1, h2, h3, h4⟩

namespace IsBadDirection

/-- **Bounds for the bad direction.** -/
@[blueprint "prop:cubic-bad-direction-bounds"
  (title := /-- Bounds for the bad direction -/)
  (statement := /-- For cubic data, \cref{def:cubic-data}, with $16K^6\alpha\le1$ every bad direction, \cref{def:cubic-bad-direction}, satisfies $\|b\|\le2K$, $\|b-f\|\le16K^5\alpha$, $\|b-f-2i\alpha k\|\le136K^9(\alpha^2+\eta)$ and $\|t\|\le8K^3$. -/)
  (proof := /-- By \cref{lem:cubic-inverse} the element $b$ is unique, so it is the one of \cref{prop:cubic-bad-direction}. For $t$ use \cref{lem:cubic-correction}. -/)
  (latexEnv := "proposition")]
theorem bounds (hb : IsBadDirection φ F f c s b t μ a)
    (h : CubicData φ F f r c s k lam α η σ ψ K) (hα : 16 * K ^ 6 * α ≤ 1) :
    ‖b‖ ≤ 2 * K ∧ ‖b - f‖ ≤ 16 * K ^ 5 * α ∧
      ‖b - f - (2 * I * α) • k‖ ≤ 136 * K ^ 9 * (α ^ 2 + η) ∧ ‖t‖ ≤ 8 * K ^ 3 := by
  obtain ⟨b', μ', h1, h2, h3, h4, h5⟩ := h.exists_bad_direction hα
  have h6 := h.norm_le_of_eq hα (t := b - b') (y := 0) (a := μ' - μ)
    (by rw [mul_sub, map_sub, hb.map_mul_b, h1, sub_self]) (by
      rw [map_sub, sub_smul]
      linear_combination (exp := 1) hb.b_eq - h2)
  rw [norm_zero, mul_zero] at h6
  obtain rfl := sub_eq_zero.1 (norm_le_zero_iff.1 h6)
  exact ⟨h3, h4, h5, (h.norm_correction_sub_le hα h3 h4 hb.map_mul_t hb.t_eq).1⟩

end IsBadDirection

/-- The equation for the scaled difference of two solutions, expanded to third order. -/
@[blueprint "lem:cubic-normal-form"
  (title := /-- Expansion of the equation -/)
  (statement := /-- For cubic data, \cref{def:cubic-data}, and $j=c-is$ let $j^2u=(1+ju)(Fu+rd)$ and $\|u\|\le\frac12$. Then $\|j^2u-Fu-(rd+j^3u^2-j^4u^3)\|\le2\|u\|^4$. -/)
  (proof := /-- With $w=Fu+rd$ one has $w=j^2u-juw$. Hence $\|w\|\le2\|u\|$, and iteration gives $j^2u-w=j^3u^2-j^4u^3+j^3u^3w$. -/)
  (latexEnv := "lemma")]
theorem CubicData.norm_normal_form_le (h : CubicData φ F f r c s k lam α η σ ψ K)
    (he : (c - I • s) ^ 2 * u = (1 + (c - I • s) * u) * (F u + r * d)) (hu : ‖u‖ ≤ 1 / 2) :
    ‖(c - I • s) ^ 2 * u - F u - (r * d + (c - I • s) ^ 3 * u ^ 2 - (c - I • s) ^ 4 * u ^ 3)‖ ≤
      2 * ‖u‖ ^ 4 := by
  have hj := h.norm_phase_le
  have hjp {n : ℕ} (hn : 0 < n) : ‖(c - I • s) ^ n‖ ≤ 1 :=
    (norm_pow_le' _ hn).trans (pow_le_one₀ (norm_nonneg _) hj)
  set j := c - I • s
  obtain ⟨w, hw⟩ : ∃ w, w = F u + r * d := ⟨_, rfl⟩
  rw [← hw] at he
  have h1 : w = j ^ 2 * u - j * u * w := by linear_combination (exp := 1) -he
  have h2 : ‖w‖ ≤ 2 * ‖u‖ := by
    have h3 : ‖w‖ ≤ 1 * ‖u‖ + 1 * ‖u‖ * ‖w‖ := by
      nth_rw 1 [h1]
      exact (norm_sub_le _ _).trans (add_le_add (norm_mul_le_of_le (hjp two_pos) le_rfl)
        (norm_mul_le_of_le (norm_mul_le_of_le hj le_rfl) le_rfl))
    nlinarith [norm_nonneg w]
  have e : j ^ 2 * u - F u - (r * d + j ^ 3 * u ^ 2 - j ^ 4 * u ^ 3) = j ^ 3 * u ^ 3 * w := by
    linear_combination (exp := 1) hw + (1 - j * u + j ^ 2 * u ^ 2) * he
  rw [e]
  refine (norm_mul_le_of_le (norm_mul_le_of_le (hjp three_pos) (norm_pow_le' u three_pos))
    h2).trans_eq (by ring)

/-- The expanded equation without its linear term. -/
@[blueprint "lem:cubic-normal-form-quadratic"
  (title := /-- Quadratic remainder of the equation -/)
  (statement := /-- In \cref{lem:cubic-normal-form} one has $\|j^2u-Fu-rd\|\le2\|u\|^2$. -/)
  (proof := /-- One has $\|u\|^2+\|u\|^3+2\|u\|^4\le2\|u\|^2$ for $\|u\|\le\frac12$. -/)
  (latexEnv := "lemma")]
theorem CubicData.norm_normal_form_sub_le (h : CubicData φ F f r c s k lam α η σ ψ K)
    (he : (c - I • s) ^ 2 * u = (1 + (c - I • s) * u) * (F u + r * d)) (hu : ‖u‖ ≤ 1 / 2) :
    ‖(c - I • s) ^ 2 * u - F u - r * d‖ ≤ 2 * ‖u‖ ^ 2 := by
  have hjp {n : ℕ} (hn : 0 < n) : ‖(c - I • s) ^ n‖ ≤ 1 :=
    (norm_pow_le' _ hn).trans (pow_le_one₀ (norm_nonneg _) h.norm_phase_le)
  have h1 := norm_add_le_of_le (h.norm_normal_form_le he hu) (norm_sub_le_of_le
    (norm_mul_le_of_le (hjp three_pos) (norm_pow_le' u two_pos))
    (norm_mul_le_of_le (hjp four_pos) (norm_pow_le' u three_pos)))
  rw [show ∀ x y z w : A, x - (y + z - w) + (z - w) = x - y by intros; ring] at h1
  refine h1.trans ?_
  have := norm_nonneg u
  nlinarith [mul_nonneg (sq_nonneg ‖u‖) (sub_nonneg.2 hu),
    mul_nonneg (pow_nonneg this 3) (sub_nonneg.2 hu)]

namespace IsBadDirection

/-- **The difference of two solutions is close to the bad direction.** -/
@[blueprint "prop:cubic-decomposition"
  (title := /-- Decomposition along the bad direction -/)
  (statement := /-- For cubic data, \cref{def:cubic-data}, with $16K^6\alpha\le1$ and a bad direction, \cref{def:cubic-bad-direction}, let $j^2u=(1+ju)(Fu+rd)$ with $\|u\|\le(32K^3)^{-1}$ and $\|d\|\le1$. With $\Theta=\varphi(fu)$ and $B=8K^3$ one has $\|u\|\le2B^2(|\Theta|+\|d\|)$ and $\|u-\Theta b\|\le17B^5(|\Theta|^2+\|d\|)$. -/)
  (proof := /-- The element $u-\Theta b$ is orthogonal to $f$, and $j^2-F$ maps it to $rd+O(\|u\|^2)$ up to a multiple of $f$, \cref{lem:cubic-normal-form-quadratic}. By \cref{lem:cubic-inverse} its norm is at most $B^2\|d\|+2B\|u\|^2$. -/)
  (latexEnv := "proposition")]
theorem norm_sub_smul_le (hb : IsBadDirection φ F f c s b t μ a)
    (h : CubicData φ F f r c s k lam α η σ ψ K) (hα : 16 * K ^ 6 * α ≤ 1)
    (he : (c - I • s) ^ 2 * u = (1 + (c - I • s) * u) * (F u + r * d))
    (hu : ‖u‖ ≤ (32 * K ^ 3)⁻¹) (hd : ‖d‖ ≤ 1) :
    ‖u‖ ≤ 2 * (8 * K ^ 3) ^ 2 * (‖φ (f * u)‖ + ‖d‖) ∧
      ‖u - φ (f * u) • b‖ ≤ 17 * (8 * K ^ 3) ^ 5 * (‖φ (f * u)‖ ^ 2 + ‖d‖) := by
  have hK := h.one_le
  have hK3 : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
  obtain ⟨B, hB⟩ : ∃ B, B = 8 * K ^ 3 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hu4 : B * ‖u‖ ≤ 1 / 4 := by
    calc B * ‖u‖ ≤ B * (4 * B)⁻¹ := by
          gcongr; exact hu.trans_eq (by rw [hB]; ring)
      _ = _ := by field_simp
  have hu2 : ‖u‖ ≤ 1 / 2 := by nlinarith [norm_nonneg u]
  have hbB : ‖b‖ ≤ B := (hb.bounds h hα).1.trans (by linarith)
  have hu0 := norm_nonneg u
  have hd0 := norm_nonneg d
  have hx0 := norm_nonneg (φ (f * u))
  rw [← hB]
  have h1 : ‖u - φ (f * u) • b‖ ≤ B * (B * ‖d‖ + 2 * ‖u‖ ^ 2) := by
    have h2 := h.norm_le_of_eq hα (t := u - φ (f * u) • b)
      (y := r * d + ((c - I • s) ^ 2 * u - F u - r * d)) (a := φ (f * u) * μ)
      (by rw [mul_sub, map_sub, mul_smul_comm, map_smul, hb.map_mul_b, smul_eq_mul, mul_one,
        sub_self])
      (by rw [map_sub, map_smul, mul_sub, mul_smul_comm, mul_smul, ← hb.b_eq, smul_sub]; abel)
    refine h2.trans ?_
    gcongr
    · linarith
    · exact norm_add_le_of_le (norm_mul_le_of_le (h.norm_r_le.trans (by linarith)) le_rfl)
        (h.norm_normal_form_sub_le he hu2)
  have h3 : ‖u‖ ≤ 2 * B ^ 2 * (‖φ (f * u)‖ + ‖d‖) := by
    have h4 : ‖u‖ ≤ ‖φ (f * u)‖ * B + B * (B * ‖d‖ + 2 * ‖u‖ ^ 2) := by
      have h5 := norm_add_le_of_le ((norm_smul_le (φ (f * u)) b).trans
        (mul_le_mul_of_nonneg_left hbB hx0)) h1
      rwa [add_sub_cancel] at h5
    have h6 : B * (2 * ‖u‖ ^ 2) ≤ ‖u‖ / 2 := by nlinarith
    have h7 : ‖φ (f * u)‖ * B ≤ ‖φ (f * u)‖ * B ^ 2 := by
      gcongr; exact le_self_pow₀ hB1 two_ne_zero
    linarith
  refine ⟨h3, h1.trans ?_⟩
  have h8 : ‖u‖ ^ 2 ≤ 8 * B ^ 4 * (‖φ (f * u)‖ ^ 2 + ‖d‖) := by
    have h9 := pow_le_pow_left₀ hu0 h3 2
    have h10 : (‖φ (f * u)‖ + ‖d‖) ^ 2 ≤ 2 * (‖φ (f * u)‖ ^ 2 + ‖d‖) := by
      nlinarith [sq_nonneg (‖φ (f * u)‖ - ‖d‖)]
    calc _ ≤ (2 * B ^ 2 * (‖φ (f * u)‖ + ‖d‖)) ^ 2 := h9
      _ = 4 * B ^ 4 * (‖φ (f * u)‖ + ‖d‖) ^ 2 := by ring
      _ ≤ 4 * B ^ 4 * (2 * (‖φ (f * u)‖ ^ 2 + ‖d‖)) := by gcongr
      _ = _ := by ring
  have h11 : B ^ 2 * ‖d‖ ≤ B ^ 5 * (‖φ (f * u)‖ ^ 2 + ‖d‖) := by
    gcongr
    · norm_num
    · linarith [sq_nonneg ‖φ (f * u)‖]
  nlinarith [mul_le_mul_of_nonneg_left h8 hB0.le]

/-- The square of the size of `u`. -/
@[blueprint "lem:cubic-square-bound"
  (title := /-- Square of the difference -/)
  (statement := /-- In \cref{prop:cubic-decomposition} one has $\|u\|^2\le8B^4(|\Theta|^2+\|d\|^2)$. -/)
  (proof := /-- Square the first bound of \cref{prop:cubic-decomposition}. -/)
  (latexEnv := "lemma")]
theorem norm_sq_le (hb : IsBadDirection φ F f c s b t μ a)
    (h : CubicData φ F f r c s k lam α η σ ψ K) (hα : 16 * K ^ 6 * α ≤ 1)
    (he : (c - I • s) ^ 2 * u = (1 + (c - I • s) * u) * (F u + r * d))
    (hu : ‖u‖ ≤ (32 * K ^ 3)⁻¹) (hd : ‖d‖ ≤ 1) :
    ‖u‖ ^ 2 ≤ 8 * (8 * K ^ 3) ^ 4 * (‖φ (f * u)‖ ^ 2 + ‖d‖ ^ 2) := by
  calc _ ≤ (2 * (8 * K ^ 3) ^ 2 * (‖φ (f * u)‖ + ‖d‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hb.norm_sub_smul_le h hα he hu hd).1 2
    _ = 4 * (8 * K ^ 3) ^ 4 * (‖φ (f * u)‖ + ‖d‖) ^ 2 := by ring
    _ ≤ 4 * (8 * K ^ 3) ^ 4 * (2 * (‖φ (f * u)‖ ^ 2 + ‖d‖ ^ 2)) := by
        gcongr; exact add_sq_le
    _ = _ := by ring

/-- The numerical estimate for the remainder of the second order decomposition. -/
@[blueprint "lem:cubic-remainder"
  (title := /-- Size of the remainder -/)
  (statement := /-- Let $B\ge1$, $0\le x\le1$, $\delta\ge0$, $0\le v\le\frac12$, $v^3\le32B^6(x^3+\delta^2)$ and $T=17B^5(x^2+\delta)$. Then $B\,(2v^4+T(T+2xB)+v^3)\le676B^{11}(x^3+x\delta+\delta^2)$. -/)
  (proof := /-- One has $2v^4\le v^3$, $(x^2+\delta)^2\le2(x^3+x\delta+\delta^2)$ and $B^6\le B^{10}$. -/)
  (latexEnv := "lemma")]
private theorem remainder_le {B x δ v : ℝ} (hB : 1 ≤ B) (hx : 0 ≤ x) (hx1 : x ≤ 1) (hδ : 0 ≤ δ)
    (hv : 0 ≤ v) (hv2 : v ≤ 1 / 2) (hv3 : v ^ 3 ≤ 32 * B ^ 6 * (x ^ 3 + δ ^ 2)) :
    B * (2 * v ^ 4 + (1 * (17 * B ^ 5 * (x ^ 2 + δ) *
      (17 * B ^ 5 * (x ^ 2 + δ) + (x * B + x * B))) + 1 * v ^ 3)) ≤
        676 * B ^ 11 * (x ^ 3 + x * δ + δ ^ 2) := by
  have h1 : 2 * v ^ 4 ≤ v ^ 3 := by nlinarith [pow_nonneg hv 3]
  have h2 : (x ^ 2 + δ) ^ 2 ≤ 2 * (x ^ 3 + x * δ + δ ^ 2) := by
    have h3 : x ^ 4 ≤ x ^ 3 := pow_le_pow_of_le_one hx hx1 (by norm_num)
    have h4 : x ^ 2 * δ ≤ x * δ := by gcongr; exact pow_le_of_le_one hx hx1 two_ne_zero
    nlinarith [pow_nonneg hx 3, sq_nonneg δ]
  have hP : 0 ≤ x ^ 3 + x * δ + δ ^ 2 := by positivity
  have h5 : B ^ 6 ≤ B ^ 10 := pow_le_pow_right₀ hB (by norm_num)
  have h6 : x ^ 3 + δ ^ 2 ≤ x ^ 3 + x * δ + δ ^ 2 := by linarith [mul_nonneg hx hδ]
  have h7 : x ^ 3 + x * δ ≤ x ^ 3 + x * δ + δ ^ 2 := by linarith [sq_nonneg δ]
  calc _ ≤ B * (2 * (32 * B ^ 6 * (x ^ 3 + δ ^ 2)) + (289 * B ^ 10 * (x ^ 2 + δ) ^ 2 +
        34 * B ^ 6 * (x ^ 3 + x * δ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        linear_combination h1 + 2 * hv3
    _ ≤ B * (2 * (32 * B ^ 10 * (x ^ 3 + x * δ + δ ^ 2)) + (289 * B ^ 10 *
        (2 * (x ^ 3 + x * δ + δ ^ 2)) + 34 * B ^ 10 * (x ^ 3 + x * δ + δ ^ 2))) := by gcongr
    _ = _ := by ring

/-- The cube of a sum in the second order decomposition. -/
@[blueprint "lem:cubic-cube-bound"
  (title := /-- Bound for the cube -/)
  (statement := /-- If $0\le u\le2B^2(x+d)$, $x\ge0$ and $0\le d\le1$, then $u^3\le32B^6(x^3+d^2)$. -/)
  (proof := /-- Use $(x+d)^3\le4(x^3+d^3)$. -/)
  (latexEnv := "lemma")]
private theorem cube_le {B u x d : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (h : u ≤ 2 * B ^ 2 * (x + d)) : u ^ 3 ≤ 32 * B ^ 6 * (x ^ 3 + d ^ 2) := by
  have h4 : (x + d) ^ 3 ≤ 4 * (x ^ 3 + d ^ 2) := by
    have h5 : d ^ 3 ≤ d ^ 2 := pow_le_pow_of_le_one hd hd1 (by norm_num)
    nlinarith [mul_nonneg (add_nonneg hx hd) (sq_nonneg (x - d))]
  calc _ ≤ (2 * B ^ 2 * (x + d)) ^ 3 := pow_le_pow_left₀ hu h 3
    _ = 8 * B ^ 6 * (x + d) ^ 3 := by ring
    _ ≤ 8 * B ^ 6 * (4 * (x ^ 3 + d ^ 2)) := by gcongr
    _ = _ := by ring

/-- **Second order decomposition.** The part of the difference that is linear in `d` is `e`, and the
part that is quadratic in the bad direction is `Θ² t`. -/
@[blueprint "prop:cubic-decomposition-second"
  (title := /-- Second order decomposition -/)
  (statement := /-- In \cref{prop:cubic-decomposition} let $\varphi(fe)=0$ and $j^2e-Fe=rd-a'f$ with $a'\in\mathbb C$. Then $\|e\|\le B^2\|d\|$, $\|u-\Theta b-e\|\le16B^5(|\Theta|^2+\|d\|^2)$ and $\|u-\Theta b-e-\Theta^2t\|\le676B^{11}(|\Theta|^3+|\Theta|\|d\|+\|d\|^2)$. -/)
  (proof := /-- Up to multiples of $f$, the operator $j^2-F$ maps $u-\Theta b-e$ to $O(\|u\|^2)$ and $u-\Theta b-e-\Theta^2t$ to $j^3(u^2-\Theta^2b^2)+O(\|u\|^3)$, \cref{lem:cubic-normal-form}. Here $u^2-\Theta^2b^2=(u-\Theta b)(u-\Theta b+2\Theta b)$. Use \cref{lem:cubic-inverse,prop:cubic-decomposition,lem:cubic-square-bound,lem:cubic-remainder,lem:cubic-cube-bound}. -/)
  (latexEnv := "proposition")]
theorem norm_sub_sub_le (hb : IsBadDirection φ F f c s b t μ a)
    (h : CubicData φ F f r c s k lam α η σ ψ K) (hα : 16 * K ^ 6 * α ≤ 1)
    (he : (c - I • s) ^ 2 * u = (1 + (c - I • s) * u) * (F u + r * d))
    (hu : ‖u‖ ≤ (32 * K ^ 3)⁻¹) (hd : ‖d‖ ≤ 1) {e : A} {a' : ℂ} (hfe : φ (f * e) = 0)
    (hee : (c - I • s) ^ 2 * e - F e = r * d - a' • f) :
    ‖e‖ ≤ (8 * K ^ 3) ^ 2 * ‖d‖ ∧
      ‖u - φ (f * u) • b - e‖ ≤ 16 * (8 * K ^ 3) ^ 5 * (‖φ (f * u)‖ ^ 2 + ‖d‖ ^ 2) ∧
      ‖u - φ (f * u) • b - e - φ (f * u) ^ 2 • t‖ ≤ 676 * (8 * K ^ 3) ^ 11 *
        (‖φ (f * u)‖ ^ 3 + ‖φ (f * u)‖ * ‖d‖ + ‖d‖ ^ 2) := by
  have hK := h.one_le
  have hK3 : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
  obtain ⟨h1, h2⟩ := hb.norm_sub_smul_le h hα he hu hd
  have h3 := hb.norm_sq_le h hα he hu hd
  have hbK := (hb.bounds h hα).1
  have hu2 : ‖u‖ ≤ 1 / 2 := hu.trans (by
    rw [one_div]; gcongr; linarith)
  have hinv {t y : A} {a : ℂ} (h1 : φ (f * t) = 0)
      (h2 : (c - I • s) ^ 2 * t - F t = y - a • f) : ‖t‖ ≤ 8 * K ^ 3 * ‖y‖ :=
    (h.norm_le_of_eq hα h1 h2).trans (by gcongr; linarith)
  have hnf := h.norm_normal_form_le he hu2
  have hnf2 := h.norm_normal_form_sub_le he hu2
  have hrB : ‖r‖ ≤ 8 * K ^ 3 := h.norm_r_le.trans (by linarith)
  have hbB : ‖b‖ ≤ 8 * K ^ 3 := hbK.trans (by linarith)
  have hB1 : 1 ≤ 8 * K ^ 3 := by linarith
  have hx1 : ‖φ (f * u)‖ ≤ 1 := by
    refine (h.norm_le _).trans ((norm_mul_le_of_le h.norm_f_le hu).trans ?_)
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  generalize 8 * K ^ 3 = B at *
  have hB0 : 0 < B := by linarith
  have hjp {n : ℕ} (hn : 0 < n) : ‖(c - I • s) ^ n‖ ≤ 1 :=
    (norm_pow_le' _ hn).trans (pow_le_one₀ (norm_nonneg _) h.norm_phase_le)
  have hort : φ (f * (u - φ (f * u) • b - e)) = 0 := by
    rw [mul_sub, mul_sub, map_sub, map_sub, hfe, mul_smul_comm, map_smul, hb.map_mul_b,
      smul_eq_mul, mul_one, sub_self, sub_zero]
  have hbe : (c - I • s) ^ 2 * (φ (f * u) • b) - F (φ (f * u) • b) = (φ (f * u) * μ) • f := by
    rw [map_smul, mul_smul_comm, mul_smul, ← hb.b_eq, smul_sub]
  have hte : (c - I • s) ^ 2 * (φ (f * u) ^ 2 • t) - F (φ (f * u) ^ 2 • t) =
      (c - I • s) ^ 3 * (φ (f * u) • b) ^ 2 - (φ (f * u) ^ 2 * a) • f := by
    rw [map_smul, mul_smul_comm, mul_smul, smul_pow, mul_smul_comm, ← smul_sub, hb.t_eq, smul_sub]
  have hu0 := norm_nonneg u
  have hd0 := norm_nonneg d
  have hx0 := norm_nonneg (φ (f * u))
  have hΘb : ‖φ (f * u) • b‖ ≤ ‖φ (f * u)‖ * B := (norm_smul_le _ _).trans (by gcongr)
  have hu3 := cube_le hu0 hx0 hd0 hd h1
  generalize φ (f * u) = Θ at *
  refine ⟨(hinv hfe hee).trans ((mul_le_mul_of_nonneg_left (norm_mul_le_of_le hrB le_rfl)
    hB0.le).trans_eq (by ring)), ?_, ?_⟩
  · refine (hinv (a := Θ * μ - a') hort (y := (c - I • s) ^ 2 * u - F u - r * d) ?_).trans ?_
    · rw [map_sub, map_sub, sub_smul]
      linear_combination (exp := 1) -hbe - hee
    · nlinarith [mul_le_mul_of_nonneg_left (hnf2.trans (mul_le_mul_of_nonneg_left h3 two_pos.le))
        hB0.le]
  · have h5 := hinv (a := Θ * μ - a' - Θ ^ 2 * a) (t := u - Θ • b - e - Θ ^ 2 • t)
      (y := (c - I • s) ^ 2 * u - F u - (r * d + (c - I • s) ^ 3 * u ^ 2 - (c - I • s) ^ 4 * u ^ 3)
        + ((c - I • s) ^ 3 * ((u - Θ • b) * (u - Θ • b + (Θ • b + Θ • b))) -
          (c - I • s) ^ 4 * u ^ 3))
      (by rw [mul_sub, map_sub, hort, mul_smul_comm, map_smul, hb.map_mul_t, smul_zero, sub_zero])
      (by
        rw [map_sub, map_sub, map_sub, sub_smul, sub_smul]
        linear_combination (exp := 1) -hbe - hee - hte)
    refine h5.trans ?_
    have h6 := norm_add_le_of_le hnf (norm_sub_le_of_le (norm_mul_le_of_le (hjp three_pos)
      (norm_mul_le_of_le h2 (norm_add_le_of_le h2 (norm_add_le_of_le hΘb hΘb))))
      (norm_mul_le_of_le (hjp four_pos) (norm_pow_le' u three_pos)))
    refine (mul_le_mul_of_nonneg_left h6 hB0.le).trans ?_
    exact remainder_le hB1 hx0 hx1 hd0 hu0 hu2 hu3

/-- The numerical estimate for the error in the cubic equation. -/
@[blueprint "lem:cubic-equation-remainder"
  (title := /-- Size of the error in the cubic equation -/)
  (statement := /-- Let $B\ge1$, $0\le x,\delta\le1$, $v\in\mathbb R$, $v^2\le8B^4(x^2+\delta^2)$, $0\le\beta\le B$ and $T=17B^5(x^2+\delta)$. Then $B\cdot2v^4+2x\beta^2\,676B^{11}(x^3+x\delta+\delta^2)+BT^2+BT(v^2+vxB+x^2B^2)\le4300B^{13}(x^4+\delta^2)$. -/)
  (proof := /-- All products of $x$ and $\delta$ that occur are bounded by $x^4+\delta^2$. -/)
  (latexEnv := "lemma")]
private theorem cubic_remainder_le {B x δ v β : ℝ} (hB : 1 ≤ B) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hv2 : v ^ 2 ≤ 8 * B ^ 4 * (x ^ 2 + δ ^ 2))
    (hβ : 0 ≤ β) (hβB : β ≤ B) :
    B * (2 * v ^ 4) + 2 * x * (1 * β ^ 2 * (676 * B ^ 11 * (x ^ 3 + x * δ + δ ^ 2))) +
      1 * B * (17 * B ^ 5 * (x ^ 2 + δ) * (17 * B ^ 5 * (x ^ 2 + δ))) +
      1 * B * (17 * B ^ 5 * (x ^ 2 + δ) * (v ^ 2 + v * (x * B) + (x * B) ^ 2)) ≤
        4300 * B ^ 13 * (x ^ 4 + δ ^ 2) := by
  have hB0 : 0 ≤ B := by linarith
  have a1 : x ^ 2 * δ ≤ (x ^ 4 + δ ^ 2) / 2 := by nlinarith [sq_nonneg (x ^ 2 - δ)]
  have a2 : x * δ ^ 2 ≤ δ ^ 2 := mul_le_of_le_one_left (sq_nonneg δ) hx1
  have a3 : x ^ 2 * δ ^ 2 ≤ δ ^ 2 := mul_le_of_le_one_left (sq_nonneg δ) (pow_le_one₀ hx hx1)
  have a4 : δ ^ 3 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ hδ1 (by norm_num)
  have a5 : δ ^ 4 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ hδ1 (by norm_num)
  have a6 : 0 ≤ x ^ 4 := by positivity
  have a7 : 0 ≤ δ ^ 2 := by positivity
  have hBp {n : ℕ} (hn : n ≤ 13) : B ^ n * (x ^ 4 + δ ^ 2) ≤ B ^ 13 * (x ^ 4 + δ ^ 2) := by gcongr
  have b1 : B * (2 * v ^ 4) ≤ 256 * (B ^ 9 * (x ^ 4 + δ ^ 2)) := by
    calc B * (2 * v ^ 4) = 2 * B * (v ^ 2) ^ 2 := by ring
      _ ≤ 2 * B * (8 * B ^ 4 * (x ^ 2 + δ ^ 2)) ^ 2 := by gcongr
      _ = 128 * B ^ 9 * (x ^ 2 + δ ^ 2) ^ 2 := by ring
      _ ≤ 128 * B ^ 9 * (2 * (x ^ 4 + δ ^ 2)) := by gcongr; nlinarith [sq_nonneg (x ^ 2 - δ ^ 2)]
      _ = _ := by ring
  have b2 : 2 * x * (1 * β ^ 2 * (676 * B ^ 11 * (x ^ 3 + x * δ + δ ^ 2))) ≤
      2704 * (B ^ 13 * (x ^ 4 + δ ^ 2)) := by
    calc _ ≤ 2 * x * (1 * B ^ 2 * (676 * B ^ 11 * (x ^ 3 + x * δ + δ ^ 2))) := by gcongr
      _ = 1352 * B ^ 13 * (x ^ 4 + x ^ 2 * δ + x * δ ^ 2) := by ring
      _ ≤ 1352 * B ^ 13 * (2 * (x ^ 4 + δ ^ 2)) := by gcongr; linarith
      _ = _ := by ring
  have b3 : 1 * B * (17 * B ^ 5 * (x ^ 2 + δ) * (17 * B ^ 5 * (x ^ 2 + δ))) ≤
      578 * (B ^ 11 * (x ^ 4 + δ ^ 2)) := by
    calc _ = 289 * B ^ 11 * (x ^ 4 + 2 * (x ^ 2 * δ) + δ ^ 2) := by ring
      _ ≤ 289 * B ^ 11 * (2 * (x ^ 4 + δ ^ 2)) := by gcongr; linarith
      _ = _ := by ring
  have b4 : 1 * B * (17 * B ^ 5 * (x ^ 2 + δ) * (v ^ 2 + v * (x * B) + (x * B) ^ 2)) ≤
      714 * (B ^ 10 * (x ^ 4 + δ ^ 2)) := by
    have c1 : v ^ 2 + v * (x * B) + (x * B) ^ 2 ≤ 14 * B ^ 4 * (x ^ 2 + δ ^ 2) := by
      have c2 : (x * B) ^ 2 ≤ B ^ 4 * (x ^ 2 + δ ^ 2) := by
        calc (x * B) ^ 2 = B ^ 2 * x ^ 2 := by ring
          _ ≤ B ^ 4 * (x ^ 2 + δ ^ 2) := by gcongr <;> linarith
      nlinarith [sq_nonneg (v - x * B)]
    calc _ ≤ 1 * B * (17 * B ^ 5 * (x ^ 2 + δ) * (14 * B ^ 4 * (x ^ 2 + δ ^ 2))) := by gcongr
      _ = 238 * B ^ 10 * (x ^ 4 + x ^ 2 * δ ^ 2 + x ^ 2 * δ + δ ^ 3) := by ring
      _ ≤ 238 * B ^ 10 * (3 * (x ^ 4 + δ ^ 2)) := by gcongr; linarith
      _ = _ := by ring
  linarith [hBp (n := 9) (by norm_num), hBp (n := 10) (by norm_num), hBp (n := 11) (by norm_num),
    show 0 ≤ B ^ 13 * (x ^ 4 + δ ^ 2) by positivity]

/-- The part of the difference that is linear in `d`, paired with `j³ b²`. -/
@[blueprint "lem:cubic-linear-pairing"
  (title := /-- Pairing with the linear part -/)
  (statement := /-- For cubic data, \cref{def:cubic-data}, $j=c-is$, and a bad direction, \cref{def:cubic-bad-direction}, let $\varphi(fe)=0$ and $j^2e-Fe=y-a'f$. Then $\varphi(j^3b^2e)=\varphi(ty)$. -/)
  (proof := /-- Both sides equal $\varphi(t(j^2e-Fe))$ by \cref{lem:cubic-pairing}. -/)
  (latexEnv := "lemma")]
theorem map_mul_eq (hb : IsBadDirection φ F f c s b t μ a)
    (h : CubicData φ F f r c s k lam α η σ ψ K) {e y : A} {a' : ℂ} (hfe : φ (f * e) = 0)
    (hee : (c - I • s) ^ 2 * e - F e = y - a' • f) :
    φ ((c - I • s) ^ 3 * b ^ 2 * e) = φ (t * y) := by
  have h1 := h.map_mul_sub t e
  rw [hee, hb.t_eq, mul_sub, sub_mul, map_sub, map_sub, mul_smul_comm, smul_mul_assoc, map_smul,
    map_smul, hfe, mul_comm t f, hb.map_mul_t, smul_zero, smul_zero, sub_zero, sub_zero] at h1
  exact h1.symm

/-- **The cubic equation.** The error is quadratic in `d` apart from two averages of `d`. -/
@[blueprint "thm:cubic-equation"
  (title := /-- The cubic equation -/)
  (statement := /-- For cubic data, \cref{def:cubic-data}, with $16K^6\alpha\le1$ and a bad direction, \cref{def:cubic-bad-direction}, let $j=c-is$ and let $j^2u=(1+ju)(Fu+rd)$ with $\|u\|\le(32K^3)^{-1}$ and $\|d\|\le1$. Then $\Theta=\varphi(fu)$ satisfies \[\bigl|\mu\Theta-\varphi(j^3b^3)\Theta^2-(2\varphi(j^3b^2t)-\varphi(j^4b^4))\Theta^3-\varphi(brd)-2\Theta\varphi(trd)\bigr|\le4300(8K^3)^{13}(|\Theta|^4+\|d\|^2).\] -/)
  (proof := /-- Pair the equation of \cref{lem:cubic-normal-form} with $b$. By \cref{lem:cubic-pairing} the left side is $\mu\Theta$. On the right side insert $u=\Theta b+e+\Theta^2t+O(|\Theta|^3+|\Theta|\|d\|+\|d\|^2)$, \cref{prop:cubic-decomposition-second,prop:cubic-decomposition}, where $\varphi(j^3b^2e)=\varphi(trd)$ by \cref{lem:cubic-linear-pairing}. The norms of $b$ and $t$ are bounded by \cref{prop:cubic-bad-direction-bounds}, and the remainder is estimated in \cref{lem:cubic-equation-remainder}. -/)
  (latexEnv := "theorem")]
theorem norm_cubic_le (hb : IsBadDirection φ F f c s b t μ a)
    (h : CubicData φ F f r c s k lam α η σ ψ K) (hα : 16 * K ^ 6 * α ≤ 1)
    (he : (c - I • s) ^ 2 * u = (1 + (c - I • s) * u) * (F u + r * d))
    (hu : ‖u‖ ≤ (32 * K ^ 3)⁻¹) (hd : ‖d‖ ≤ 1) :
    ‖μ * φ (f * u) - φ ((c - I • s) ^ 3 * b ^ 3) * φ (f * u) ^ 2 -
        (2 * φ ((c - I • s) ^ 3 * b ^ 2 * t) - φ ((c - I • s) ^ 4 * b ^ 4)) * φ (f * u) ^ 3 -
        φ (b * r * d) - 2 * φ (f * u) * φ (t * r * d)‖ ≤
      4300 * (8 * K ^ 3) ^ 13 * (‖φ (f * u)‖ ^ 4 + ‖d‖ ^ 2) := by
  obtain ⟨e, a', hfe, hee⟩ := h.exists_inverse hα (r * d)
  have hK := h.one_le
  have hK3 : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
  have h2 := (hb.norm_sub_smul_le h hα he hu hd).2
  have h3 := hb.norm_sq_le h hα he hu hd
  have h4 := (hb.norm_sub_sub_le h hα he hu hd hfe hee).2.2
  have hu2 : ‖u‖ ≤ 1 / 2 := hu.trans (by
    rw [one_div]; gcongr; linarith)
  have hN := h.norm_normal_form_le he hu2
  have hbB : ‖b‖ ≤ 8 * K ^ 3 := (hb.bounds h hα).1.trans (by linarith)
  have hB1 : 1 ≤ 8 * K ^ 3 := by linarith
  have hx1 : ‖φ (f * u)‖ ≤ 1 := by
    refine (h.norm_le _).trans ((norm_mul_le_of_le h.norm_f_le hu).trans ?_)
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have hμ : μ * φ (f * u) = φ (b * ((c - I • s) ^ 2 * u - F u)) := by
    rw [h.map_mul_sub, hb.b_eq, smul_mul_assoc, map_smul, smul_eq_mul]
  have hte := hb.map_mul_eq h hfe hee
  have hjp {n : ℕ} (hn : 0 < n) : ‖(c - I • s) ^ n‖ ≤ 1 :=
    (norm_pow_le' _ hn).trans (pow_le_one₀ (norm_nonneg _) h.norm_phase_le)
  have hj3 := hjp three_pos
  have hj4 := hjp four_pos
  generalize 8 * K ^ 3 = B at *
  generalize c - I • s = j at *
  generalize φ (f * u) = Θ at *
  have hΘb : ‖Θ • b‖ ≤ ‖Θ‖ * B := (norm_smul_le _ _).trans (by gcongr)
  set N := j ^ 2 * u - F u - (r * d + j ^ 3 * u ^ 2 - j ^ 4 * u ^ 3) with hNdef
  set q := u - Θ • b - e - Θ ^ 2 • t with hq
  set v := u - Θ • b with hv
  have key : μ * Θ - φ (j ^ 3 * b ^ 3) * Θ ^ 2 - (2 * φ (j ^ 3 * b ^ 2 * t) - φ (j ^ 4 * b ^ 4)) *
      Θ ^ 3 - φ (b * r * d) - 2 * Θ * φ (t * r * d) =
      φ (b * N) + 2 * Θ * φ (j ^ 3 * b ^ 2 * q) + φ (j ^ 3 * b * (v * v)) -
        φ (j ^ 4 * b * (v * (u ^ 2 + u * (Θ • b) + (Θ • b) ^ 2))) := by
    have e1 : b * N + (2 * Θ) • (j ^ 3 * b ^ 2 * q) + j ^ 3 * b * (v * v) -
        j ^ 4 * b * (v * (u ^ 2 + u * (Θ • b) + (Θ • b) ^ 2)) =
        b * (j ^ 2 * u - F u) - Θ ^ 2 • (j ^ 3 * b ^ 3) - (2 * Θ ^ 3) • (j ^ 3 * b ^ 2 * t) +
          Θ ^ 3 • (j ^ 4 * b ^ 4) - b * r * d - (2 * Θ) • (j ^ 3 * b ^ 2 * e) := by
      rw [hNdef, hq, hv]
      simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat]
      ring
    have e2 := congrArg φ e1
    simp only [map_sub, map_add, map_smul, smul_eq_mul, hte] at e2
    rw [e2, hμ, mul_assoc t]
    ring
  rw [key]
  refine (norm_sub_le_of_le (norm_add_le_of_le (norm_add_le_of_le
    ((h.norm_le _).trans (norm_mul_le_of_le hbB hN))
    (norm_mul_le_of_le (norm_mul_le_of_le (norm_ofNat 2).le le_rfl) ((h.norm_le _).trans
      (norm_mul_le_of_le (norm_mul_le_of_le hj3 (norm_pow_le' b two_pos)) h4))))
    ((h.norm_le _).trans (norm_mul_le_of_le (norm_mul_le_of_le hj3 hbB)
      (norm_mul_le_of_le h2 h2))))
    ((h.norm_le _).trans (norm_mul_le_of_le (norm_mul_le_of_le hj4 hbB)
      (norm_mul_le_of_le h2 (norm_add_le_of_le (norm_add_le_of_le (norm_pow_le' u two_pos)
        (norm_mul_le_of_le le_rfl hΘb)) ((norm_pow_le' _ two_pos).trans
          (pow_le_pow_left₀ (norm_nonneg _) hΘb 2))))))).trans ?_
  exact cubic_remainder_le hB1 (norm_nonneg _) hx1 (norm_nonneg _) hd h3
    (norm_nonneg _) hbB

/-- **Averages of the difference.** For every `w` there is `w'` such that the average of `w u` is
`Θ φ (w b) + φ (w' d)` up to an error that is quadratic in `Θ` and `d`. -/
@[blueprint "prop:cubic-average"
  (title := /-- Averages of the difference for cubic data -/)
  (statement := /-- For cubic data, \cref{def:cubic-data}, with $16K^6\alpha\le1$ and a bad direction, \cref{def:cubic-bad-direction}, let $B=8K^3$. For every $w\in A$ there is $w'\in A$ with $\|w'\|\le B^2\|w\|$ such that for all $u,d$ as in \cref{thm:cubic-equation} and $\Theta=\varphi(fu)$ one has $|\varphi(wu)-\Theta\varphi(wb)-\varphi(w'd)|\le16B^5\|w\|(|\Theta|^2+\|d\|^2)$. -/)
  (proof := /-- Let $\varphi(fx)=0$ and $j^2x-Fx=w$ up to a multiple of $f$, and $w'=xr$. By \cref{lem:cubic-pairing} the element $e$ of \cref{prop:cubic-decomposition-second} satisfies $\varphi(we)=\varphi(xrd)$. -/)
  (latexEnv := "proposition")]
theorem exists_norm_average_sub_le (hb : IsBadDirection φ F f c s b t μ a)
    (h : CubicData φ F f r c s k lam α η σ ψ K) (hα : 16 * K ^ 6 * α ≤ 1) (w : A) :
    ∃ w' : A, ‖w'‖ ≤ (8 * K ^ 3) ^ 2 * ‖w‖ ∧ ∀ u d : A,
      (c - I • s) ^ 2 * u = (1 + (c - I • s) * u) * (F u + r * d) →
      ‖u‖ ≤ (32 * K ^ 3)⁻¹ → ‖d‖ ≤ 1 →
      ‖φ (w * u) - φ (f * u) * φ (w * b) - φ (w' * d)‖ ≤
        16 * (8 * K ^ 3) ^ 5 * ‖w‖ * (‖φ (f * u)‖ ^ 2 + ‖d‖ ^ 2) := by
  have hK := h.one_le
  have hK3 : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
  obtain ⟨x, a₁, hx, hxe⟩ := h.exists_inverse hα w
  refine ⟨x * r, ?_, fun u d he hu hd ↦ ?_⟩
  · calc ‖x * r‖ ≤ 2 * K * ‖w‖ * K := norm_mul_le_of_le (h.norm_le_of_eq hα hx hxe) h.norm_r_le
      _ ≤ 8 * K ^ 3 * ‖w‖ * (8 * K ^ 3) := by gcongr <;> linarith
      _ = _ := by ring
  obtain ⟨e, a', hfe, hee⟩ := h.exists_inverse hα (r * d)
  have h1 := (hb.norm_sub_sub_le h hα he hu hd hfe hee).2.1
  have h2 : φ (w * e) = φ (x * r * d) := by
    have h3 := h.map_mul_sub x e
    rw [hee, hxe, mul_sub, sub_mul, map_sub, map_sub, mul_smul_comm, smul_mul_assoc, map_smul,
      map_smul, hfe, mul_comm x f, hx, smul_zero, smul_zero, sub_zero, sub_zero] at h3
    rw [← h3, mul_assoc]
  have h4 : φ (w * u) - φ (f * u) * φ (w * b) - φ (x * r * d) =
      φ (w * (u - φ (f * u) • b - e)) := by
    rw [mul_sub, mul_sub, map_sub, map_sub, h2, mul_smul_comm, map_smul, smul_eq_mul]
  rw [h4]
  exact ((h.norm_le _).trans (norm_mul_le_of_le le_rfl h1)).trans_eq (by ring)

end IsBadDirection

end QVE

end

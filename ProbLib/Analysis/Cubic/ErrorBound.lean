/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Architect

/-!
# Scalar inequalities for the bootstrap of a local law

In a local law the errors in the self-consistent equation are of size
`Ψ = √((v + T) / (N η)) + N ^ (-1 / 2) + (N η)⁻¹`, where `T` is the present bound for the distance
to the solution in the unstable direction. This file contains the inequalities on `Ψ` that the
continuity argument uses. There is no probability here.

## Main definitions

* `CubicEquation.errorBound`: the number `Ψ`.

## Main statements

* `CubicEquation.le_of_le_sqrt_mul_add`: an inequality that improves itself.
* `CubicEquation.law_le_of_errorBound`: the bounds at the end of the argument.

## Tags

local law, bootstrap, self-consistent equation
-/

@[expose] public section

noncomputable section

namespace CubicEquation

/-- An inequality `ℓ ≤ √((v + K (T + E ℓ)) / x) + q` improves itself. -/
@[blueprint "lem:self-improving-sqrt"
  (title := /-- A self-improving inequality -/)
  (statement := /-- Let $\ell,v,T,q\ge0$, $x>0$, $E,K\ge1$ and $\ell\le\sqrt{\frac{v+K(T+E\ell)}x}+q$. Then $\ell\le(2K+2)E\big(\sqrt{\frac{v+T}x}+q+\frac1x\big)$. -/)
  (proof := /-- The square root is at most $K\sqrt{\frac{v+T}x}+\frac\ell2+\frac{KE}x$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = scalar inequality for the continuity argument
theorem le_of_le_sqrt_mul_add {ℓ v T E K x q : ℝ} (hℓ : 0 ≤ ℓ) (hv : 0 ≤ v) (hT : 0 ≤ T)
    (hE : 1 ≤ E) (hK : 1 ≤ K) (hx : 0 < x) (hq : 0 ≤ q)
    (h : ℓ ≤ √((v + K * (T + E * ℓ)) / x) + q) :
    ℓ ≤ (2 * K + 2) * E * (√((v + T) / x) + q + x⁻¹) := by
  have hE0 : 0 < E := by linarith
  have hK0 : 0 < K := by linarith
  have h1 : √((v + K * (T + E * ℓ)) / x) ≤ K * √((v + T) / x) + (ℓ / 2 + K * E * x⁻¹) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e : √((v + T) / x) ^ 2 = (v + T) / x := Real.sq_sqrt (by positivity)
    have e1 : (v + K * (T + E * ℓ)) / x ≤ K ^ 2 * ((v + T) / x) + K * E * x⁻¹ * ℓ := by
      have hK2 : K ≤ K ^ 2 := by nlinarith
      have : v + K * T ≤ K ^ 2 * (v + T) := by
        rw [mul_add]
        exact add_le_add (le_mul_of_one_le_left hv (hK.trans hK2)) (by gcongr)
      calc _ = (v + K * T) / x + K * E * x⁻¹ * ℓ := by ring
        _ ≤ K ^ 2 * (v + T) / x + K * E * x⁻¹ * ℓ := by gcongr
        _ = _ := by ring
    have e2 : K * E * x⁻¹ * ℓ ≤ (ℓ / 2 + K * E * x⁻¹) ^ 2 := by
      nlinarith [sq_nonneg (ℓ / 2), sq_nonneg (K * E * x⁻¹), mul_nonneg hℓ
        (by positivity : 0 ≤ K * E * x⁻¹)]
    have e3 : 0 ≤ K * √((v + T) / x) * (ℓ / 2 + K * E * x⁻¹) := by positivity
    calc _ ≤ K ^ 2 * √((v + T) / x) ^ 2 + (ℓ / 2 + K * E * x⁻¹) ^ 2 := by rw [e]; linarith
      _ ≤ _ := by linarith
  have h2 : ℓ ≤ 2 * K * √((v + T) / x) + 2 * q + 2 * K * E * x⁻¹ := by linarith
  have a0 := Real.sqrt_nonneg ((v + T) / x)
  have a1 : 2 * K * √((v + T) / x) ≤ (2 * K + 2) * E * √((v + T) / x) :=
    mul_le_mul_of_nonneg_right (by nlinarith) a0
  have a2 : 2 * q ≤ (2 * K + 2) * E * q := mul_le_mul_of_nonneg_right (by nlinarith) hq
  have a3 : 2 * K * E * x⁻¹ ≤ (2 * K + 2) * E * x⁻¹ := by gcongr; linarith
  linarith

/-- The size of the errors in the equation at height `η` in dimension `N`, if `v` is the average of
`Im m` and `T` bounds the bad component. It is used for `N ≥ 1` and `η > 0`. -/
@[blueprint "def:cubic-error-bound"
  (title := /-- The size of the errors in the equation -/)
  (statement := /-- For $N\in\mathbb N$ and $v,T,\eta\in\mathbb R$ let $\Psi=\sqrt{\frac{v+T}{N\eta}}+\frac1{\sqrt N}+\frac1{N\eta}$. -/)]
def errorBound (N : ℕ) (v T η : ℝ) : ℝ :=
  √((v + T) / (N * η)) + (√N)⁻¹ + (N * η)⁻¹

/-- The error bound is nonnegative. -/
@[blueprint "lem:cubic-error-bound-nonneg"
  (title := /-- The error bound is nonnegative -/)
  (statement := /-- The number of \cref{def:cubic-error-bound} is nonnegative for $\eta>0$. -/)
  (proof := /-- All terms are nonnegative. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = scalar inequality for the continuity argument
theorem errorBound_nonneg (N : ℕ) (v T : ℝ) {η : ℝ} (hη : 0 < η) :
    0 ≤ errorBound N v T η := by
  unfold errorBound; positivity

/-- The square of the error bound. -/
@[blueprint "lem:cubic-error-bound-sq"
  (title := /-- The square of the error bound -/)
  (statement := /-- Let $N\ge1$, $v,T\ge0$, $K\ge1$ and $0<\eta\le Kv$. The square of the number of \cref{def:cubic-error-bound} is at most $6K\big(\frac{v+T}{N\eta}+\frac1{(N\eta)^2}\big)$. -/)
  (proof := /-- $\frac1N\le K\frac v{N\eta}$, since $\eta\le Kv$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = scalar inequality for the continuity argument
theorem errorBound_sq_le {N : ℕ} {v T η K : ℝ} (hN : 0 < N) (hv : 0 ≤ v) (hT : 0 ≤ T)
    (hη : 0 < η) (hK : 1 ≤ K) (hηv : η ≤ K * v) :
    errorBound N v T η ^ 2 ≤ 6 * K * ((v + T) / (N * η) + ((N * η) ^ 2)⁻¹) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : √((v + T) / (N * η)) ^ 2 = (v + T) / (N * η) := Real.sq_sqrt (by positivity)
  have e2 : (√(N : ℝ))⁻¹ ^ 2 = (N : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hN'.le]
  have e3 : (N : ℝ)⁻¹ ≤ K * ((v + T) / (N * η)) := by
    rw [mul_div_assoc', inv_eq_one_div, div_le_div_iff₀ hN' (by positivity)]
    have : 0 ≤ K * T := by positivity
    nlinarith
  have e4 : ((N * η : ℝ)⁻¹) ^ 2 = ((N * η) ^ 2)⁻¹ := by rw [inv_pow]
  have a1 : 0 ≤ (v + T) / (N * η) := by positivity
  have a2 : 0 ≤ ((N * η : ℝ) ^ 2)⁻¹ := by positivity
  have a3 := le_mul_of_one_le_left a1 hK
  have a4 := le_mul_of_one_le_left a2 hK
  have h (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  refine (h _ _ _).trans ?_
  rw [e1, e2, e4]
  linarith

/-- The error bound is small if `N η` is large. -/
@[blueprint "lem:cubic-error-bound-small"
  (title := /-- The error bound is small -/)
  (statement := /-- Let $N\ge1$, $v\le K$, $T\le1$, $K\ge1$, $0<\gamma\le1$ and $N\eta\ge N^\gamma$. The number of \cref{def:cubic-error-bound} is at most $(K+3)N^{-\gamma/2}$. -/)
  (proof := /-- Bound the three terms. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = scalar inequality for the continuity argument
theorem errorBound_le {N : ℕ} {v T η K γ : ℝ} (hN : 1 ≤ N) (hvK : v ≤ K) (hT1 : T ≤ 1)
    (hK : 1 ≤ K) (hγ0 : 0 < γ) (hγ : γ ≤ 1) (hx : (N : ℝ) ^ γ ≤ N * η) :
    errorBound N v T η ≤ (K + 3) * (N : ℝ) ^ (-(γ / 2)) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have h0 : (0 : ℝ) < (N : ℝ) ^ γ := by positivity
  have h1 : √((v + T) / (N * η)) ≤ (K + 1) * (N : ℝ) ^ (-(γ / 2)) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e : ((N : ℝ) ^ (-(γ / 2))) ^ 2 = ((N : ℝ) ^ γ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_neg hN0.le]
      congr 1; push_cast; ring
    rw [mul_pow, e, ← div_eq_mul_inv]
    calc _ ≤ (K + 1) / (N * η) := by
          have := h0.trans_le hx
          gcongr
      _ ≤ (K + 1) ^ 2 / (N : ℝ) ^ γ := by gcongr; nlinarith
  have h2 : (√(N : ℝ))⁻¹ ≤ (N : ℝ) ^ (-(γ / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN' (by linarith)
  have h3 : (N * η : ℝ)⁻¹ ≤ (N : ℝ) ^ (-(γ / 2)) := by
    refine (inv_anti₀ h0 hx).trans ?_
    rw [← Real.rpow_neg hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN' (by linarith)
  unfold errorBound
  linarith

/-- The error bound as a sum of the terms of the law. -/
@[blueprint "lem:cubic-error-bound-sum"
  (title := /-- The error bound as a sum -/)
  (statement := /-- Let $N\ge1$, $v,T\ge0$, $K\ge1$ and $0<\eta\le Kv$. The number of \cref{def:cubic-error-bound} is at most $(K+1)\sqrt{\frac v{N\eta}}+T+\frac2{N\eta}$. -/)
  (proof := /-- $\sqrt{\frac T{N\eta}}\le T+\frac1{N\eta}$ and $\frac1N\le K\frac v{N\eta}$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = scalar inequality for the continuity argument
theorem errorBound_le_add {N : ℕ} {v T η K : ℝ} (hN : 0 < N) (hv : 0 ≤ v) (hT : 0 ≤ T)
    (hη : 0 < η) (hK : 1 ≤ K) (hηv : η ≤ K * v) :
    errorBound N v T η ≤ (K + 1) * √(v / (N * η)) + T + 2 * (N * η)⁻¹ := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : √((v + T) / (N * η)) ≤ √(v / (N * η)) + (T + (N * η)⁻¹) := by
    rw [add_div]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e : √(v / (N * η)) ^ 2 = v / (N * η) := Real.sq_sqrt (by positivity)
    have i1 : 0 ≤ √(v / (N * η)) * (T + (N * η)⁻¹) := by positivity
    have i2 : 0 ≤ T * (N * η)⁻¹ := by positivity
    rw [add_sq, e, div_eq_mul_inv T]
    nlinarith [sq_nonneg T, sq_nonneg (N * η : ℝ)⁻¹]
  have h2 : (√(N : ℝ))⁻¹ ≤ K * √(v / (N * η)) := by
    rw [← Real.sqrt_inv]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc', inv_eq_one_div,
      div_le_div_iff₀ hN' (by positivity)]
    have : K * v ≤ K ^ 2 * v := by gcongr; nlinarith
    nlinarith
  unfold errorBound
  linarith

/-- Collection of the powers of `a = N ^ ε₀` at the end of the argument. -/
@[blueprint "lem:cubic-error-bound-final"
  (title := /-- Collection of the powers -/)
  (statement := /-- Let $a,K,B\ge1$, $e,v\ge0$, $x>0$, $E\le(K+1)\sqrt{\frac vx}+a^{17}e+\frac2x$, $E^2\le6K\big(\frac{v+a^{17}e}x+\frac1{x^2}\big)$ and $\frac{v+e}x+\frac1{x^2}\le Be$. Let $M\ge(K(K+5)+K(1+6KB)+6KB)a^{19}$. Then $K(a^{17}e+aE)\le M\big(\sqrt{\frac vx}+\frac1x+e\big)$ and $K(a^{17}e+a^2E^2)+aE^2\le Me$. -/)
  (proof := /-- $E^2\le6KBa^{17}e$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = scalar inequality for the continuity argument
theorem law_le_of_errorBound {a K B e x v E M : ℝ} (ha : 1 ≤ a) (hK : 1 ≤ K) (hB : 1 ≤ B)
    (he : 0 ≤ e) (hx : 0 < x) (hv : 0 ≤ v)
    (h1 : E ≤ (K + 1) * √(v / x) + a ^ 17 * e + 2 * x⁻¹)
    (h2 : E ^ 2 ≤ 6 * K * ((v + a ^ 17 * e) / x + (x ^ 2)⁻¹))
    (h3 : (v + e) / x + (x ^ 2)⁻¹ ≤ B * e)
    (hM : (K * (K + 5) + (K * (1 + 6 * K * B) + 6 * K * B)) * a ^ 19 ≤ M) :
    K * (a ^ 17 * e + a * E) ≤ M * (√(v / x) + x⁻¹ + e) ∧
      K * (a ^ 17 * e + (a * E) ^ 2) + a * E ^ 2 ≤ M * e := by
  have ha0 : 0 < a := by linarith
  have hK0 : 0 < K := by linarith
  have hB0 : 0 < B := by linarith
  have h17 : 1 ≤ a ^ 17 := one_le_pow₀ ha
  have h18 : a ^ 17 ≤ a ^ 18 := pow_le_pow_right₀ ha (by norm_num)
  have h19 : a ^ 18 ≤ a ^ 19 := pow_le_pow_right₀ ha (by norm_num)
  have q0 := Real.sqrt_nonneg (v / x)
  have q1 : 0 ≤ x⁻¹ := by positivity
  have q2 : 0 ≤ √(v / x) + x⁻¹ + e := by positivity
  constructor
  · have c1 : E ≤ (K + 3) * a ^ 17 * (√(v / x) + x⁻¹ + e) := by
      refine h1.trans ?_
      have i1 : (K + 1) * √(v / x) ≤ (K + 3) * a ^ 17 * √(v / x) := by gcongr; nlinarith
      have i2 : a ^ 17 * e ≤ (K + 3) * a ^ 17 * e := by gcongr; nlinarith
      have i3 : 2 * x⁻¹ ≤ (K + 3) * a ^ 17 * x⁻¹ := by gcongr; nlinarith
      linarith
    have c2 : a * E ≤ (K + 3) * a ^ 18 * (√(v / x) + x⁻¹ + e) := by
      calc a * E ≤ a * ((K + 3) * a ^ 17 * (√(v / x) + x⁻¹ + e)) := by gcongr
        _ = _ := by ring
    have c3 : a ^ 17 * e ≤ a ^ 18 * (√(v / x) + x⁻¹ + e) := by gcongr; linarith
    calc _ ≤ K * (a ^ 18 * (√(v / x) + x⁻¹ + e) + (K + 3) * a ^ 18 * (√(v / x) + x⁻¹ + e)) := by
          gcongr
      _ = K * (K + 4) * a ^ 18 * (√(v / x) + x⁻¹ + e) := by ring
      _ ≤ (K * (K + 5) + (K * (1 + 6 * K * B) + 6 * K * B)) * a ^ 19 * (√(v / x) + x⁻¹ + e) := by
        gcongr
        have : 0 ≤ K * (1 + 6 * K * B) + 6 * K * B := by positivity
        nlinarith
      _ ≤ _ := by gcongr
  · have c1 : E ^ 2 ≤ 6 * K * B * a ^ 17 * e := by
      have : (v + a ^ 17 * e) / x + (x ^ 2)⁻¹ ≤ a ^ 17 * ((v + e) / x + (x ^ 2)⁻¹) := by
        have i1 : v / x ≤ a ^ 17 * (v / x) := le_mul_of_one_le_left (by positivity) h17
        have i2 : (x ^ 2)⁻¹ ≤ a ^ 17 * (x ^ 2)⁻¹ := le_mul_of_one_le_left (by positivity) h17
        rw [add_div, add_div, mul_add, mul_add, mul_div_assoc]
        linarith
      calc E ^ 2 ≤ 6 * K * (a ^ 17 * (B * e)) := h2.trans (by gcongr; exact this.trans (by gcongr))
        _ = _ := by ring
    have c2 : (a * E) ^ 2 ≤ 6 * K * B * a ^ 19 * e := by
      calc (a * E) ^ 2 = a ^ 2 * E ^ 2 := by ring
        _ ≤ a ^ 2 * (6 * K * B * a ^ 17 * e) := by gcongr
        _ = _ := by ring
    have c3 : a * E ^ 2 ≤ 6 * K * B * a ^ 19 * e := by
      calc a * E ^ 2 ≤ a * (6 * K * B * a ^ 17 * e) := by gcongr
        _ = 6 * K * B * a ^ 18 * e := by ring
        _ ≤ _ := by gcongr
    have c4 : a ^ 17 * e ≤ a ^ 19 * e := mul_le_mul_of_nonneg_right (h18.trans h19) he
    have c5 : 0 ≤ K * (K + 5) * a ^ 19 * e := by positivity
    calc _ ≤ K * (a ^ 19 * e + 6 * K * B * a ^ 19 * e) + 6 * K * B * a ^ 19 * e := by gcongr
      _ ≤ (K * (K + 5) + (K * (1 + 6 * K * B) + 6 * K * B)) * a ^ 19 * e := by linarith
      _ ≤ _ := by gcongr

end CubicEquation

end

end

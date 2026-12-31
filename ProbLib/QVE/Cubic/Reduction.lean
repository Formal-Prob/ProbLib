/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic

import Architect

/-!
# Reduction of the quadratic vector equation to the bad direction

Let `m` be a solution of the quadratic vector equation with small imaginary part. The linearised
equation is `(j² - F) u = …`, where `j = ‖m‖ / m`, `F` is the saturated operator and `u` is the
difference of two solutions divided by `‖m‖`. The operator `j² - F` is almost singular in the direction
of the Perron function `f` of `F`, and has a bounded inverse on the complement of `f`.

This file contains the linear algebra of the reduction to the direction of `f`. It takes place in a
commutative normed algebra `A` over `ℂ` with a symmetric linear operator `F` and a linear functional
`φ`. In the application `A` is the algebra of bounded measurable functions with the supremum norm, `φ`
is the integral, and the hypotheses of `QVE.CubicData` come from the spectral gap of `F`.

Ajanki, Erdős and Krüger use the eigenvector of `j² - F` for the eigenvalue of smallest modulus and the
spectral projection. We replace the eigenvector by the element `b` with `φ (f b) = 1` for which
`(j² - F) b` is a multiple `μ f` of `f`. It is obtained from the inverse on the complement of `f` and
does not need perturbation theory for operators that are not self-adjoint. The coefficient of the bad
direction is `φ (f u)`, and the identity `μ φ (f u) = φ (b (j² - F) u)` is exact.

## Main definitions

* `QVE.CubicData`: the hypotheses, with one constant `K` for all bounds.

## Main statements

* `QVE.CubicData.norm_le_of_eq`: the inverse of `j² - F` on the complement of `f` is bounded.
* `QVE.CubicData.exists_bad_direction`: existence and size of `b`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Lemma 8.1.
-/

@[expose] public section

open Complex

namespace QVE

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]

/-- The data of the reduction to the bad direction. The elements `c`, `s`, `r`, `f` stand for the
functions `Re m / ‖m‖`, `Im m / ‖m‖`, `‖m‖` and the Perron function of the saturated operator `F`; `lam`
is the norm of `F`, `α` is `φ (f s)`, and `η` is the imaginary part of the spectral parameter. The
element `k` solves `(1 - F) k = c f² - σ f` with `φ (f k) = 0`, and `σ`, `ψ` are the two real numbers that
determine the cubic equation. All bounds are in terms of one constant `K ≥ 1`. -/
@[blueprint "def:cubic-data"
  (title := /-- Data of the reduction -/)
  (statement := /-- Let $A$ be a commutative normed algebra over $\mathbb C$, $\varphi\colon A\to\mathbb C$ and $F\colon A\to A$ linear, $f,r,c,s,k\in A$ and $\lambda,\alpha,\eta,\sigma,\psi\in\mathbb R$, $K\ge1$. These are \emph{cubic data} with constant $K$ if $|\varphi(a)|\le\|a\|$, $\varphi(a\,Fb)=\varphi(Fa\,b)$, $\|f\|,\|r\|,\|k\|\le K$, $\|c\|,\|s\|,\|c-is\|\le1$, $c^2+s^2=1$, $\varphi(f^2)=1$, $Ff=\lambda f$ with $0\le\lambda\le1$, $s-Fs=\eta r$, $\varphi(fs)=\alpha\ge0$, $0\le\eta\le K\alpha(1-\lambda)$, $\varphi(fk)=0$, $k-Fk=cf^2-\sigma f$, $\varphi(cf^3)=\sigma$ and $2\varphi(cf^2k)=\psi+\varphi(c^2f^4)-\sigma^2$, and if with $j=c-is$ the following holds. If $\varphi(ft)=0$ and $a\in\mathbb C$, then $\|t\|\le K\|t-Ft-af\|$. For every $y$ there is $t$ with $\|t\|\le K\|y\|$ and $j^2t-Ft+\lambda\varphi(ft)f=y$. -/)]
structure CubicData (φ : A →ₗ[ℂ] ℂ) (F : A →ₗ[ℂ] A) (f r c s k : A) (lam α η σ ψ K : ℝ) : Prop where
  one_le : 1 ≤ K
  norm_le : ∀ a, ‖φ a‖ ≤ ‖a‖
  symm : ∀ a b, φ (a * F b) = φ (F a * b)
  norm_f_le : ‖f‖ ≤ K
  norm_r_le : ‖r‖ ≤ K
  norm_k_le : ‖k‖ ≤ K
  norm_c_le : ‖c‖ ≤ 1
  norm_s_le : ‖s‖ ≤ 1
  norm_phase_le : ‖c - I • s‖ ≤ 1
  sq_add_sq : c ^ 2 + s ^ 2 = 1
  map_sq : φ (f ^ 2) = 1
  eigen : F f = (lam : ℂ) • f
  lam_nonneg : 0 ≤ lam
  lam_le_one : lam ≤ 1
  im_eq : s - F s = (η : ℂ) • r
  map_mul_s : φ (f * s) = α
  alpha_nonneg : 0 ≤ α
  eta_nonneg : 0 ≤ η
  eta_le : η ≤ K * (α * (1 - lam))
  map_mul_k : φ (f * k) = 0
  k_eq : k - F k = c * f ^ 2 - (σ : ℂ) • f
  sigma_eq : φ (c * f ^ 3) = σ
  psi_eq : 2 * φ (c * f ^ 2 * k) = ψ + φ (c ^ 2 * f ^ 4) - σ ^ 2
  gap : ∀ (t : A) (a : ℂ), φ (f * t) = 0 → ‖t‖ ≤ K * ‖t - F t - a • f‖
  exists_solution : ∀ y : A, ∃ t : A, ‖t‖ ≤ K * ‖y‖ ∧
    (c - I • s) ^ 2 * t - F t + (lam * φ (f * t)) • f = y

namespace CubicData

variable {φ : A →ₗ[ℂ] ℂ} {F : A →ₗ[ℂ] A} {f r c s k : A} {lam α η σ ψ K : ℝ}

/-- The imaginary part is close to a multiple of the Perron function, and it is small. -/
@[blueprint "lem:cubic-im"
  (title := /-- Size and direction of the imaginary part -/)
  (statement := /-- For cubic data, \cref{def:cubic-data}, one has $\eta\le K\alpha$, $\|s-\alpha f\|\le K^2\eta$ and $\|s\|\le2K^3\alpha$. -/)
  (proof := /-- The element $t=s-\alpha f$ satisfies $\varphi(ft)=0$ and $t-Ft=\eta r-\alpha(1-\lambda)f$, so that $\|t\|\le K\eta\|r\|$. -/)
  (latexEnv := "lemma")]
theorem norm_s_sub_le (h : CubicData φ F f r c s k lam α η σ ψ K) :
    η ≤ K * α ∧ ‖s - (α : ℂ) • f‖ ≤ K ^ 2 * η ∧ ‖s‖ ≤ 2 * K ^ 3 * α := by
  have hK := h.one_le
  have hα := h.alpha_nonneg
  have hη0 := h.eta_nonneg
  have hη : η ≤ K * α := h.eta_le.trans (by
    gcongr
    exact mul_le_of_le_one_right hα (by linarith [h.lam_nonneg]))
  have h1 := h.gap (s - (α : ℂ) • f) (-(α * (1 - lam) : ℂ)) (by
    rw [mul_sub, map_sub, h.map_mul_s, mul_smul_comm, map_smul, ← sq, h.map_sq, smul_eq_mul,
      mul_one, sub_self])
  have h2 : s - (α : ℂ) • f - F (s - (α : ℂ) • f) - -(α * (1 - lam) : ℂ) • f = (η : ℂ) • r := by
    rw [map_sub, map_smul, h.eigen, ← h.im_eq]
    module
  rw [h2, norm_smul, norm_real, Real.norm_of_nonneg hη0] at h1
  have h3 : ‖s - (α : ℂ) • f‖ ≤ K ^ 2 * η := h1.trans (by
    calc K * (η * ‖r‖) ≤ K * (η * K) := by gcongr; exact h.norm_r_le
      _ = _ := by ring)
  refine ⟨hη, h3, ?_⟩
  have h4 : ‖(α : ℂ) • f‖ ≤ α * K := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg hα]
    gcongr; exact h.norm_f_le
  have h5 := norm_le_norm_sub_add s ((α : ℂ) • f)
  have h6 : K ^ 2 * η ≤ K ^ 3 * α := by
    calc K ^ 2 * η ≤ K ^ 2 * (K * α) := by gcongr
      _ = _ := by ring
  have h7 : α * K ≤ K ^ 3 * α := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by norm_num)) hα
  linarith

/-- Expansion of `1 - j²`. -/
@[blueprint "lem:cubic-phase"
  (title := /-- Expansion of the phase -/)
  (statement := /-- For cubic data, \cref{def:cubic-data}, and $j=c-is$ one has $\|1-j^2\|\le8K^3\alpha$ and $\|1-j^2-2i\alpha cf\|\le8K^6(\alpha^2+\eta)$. -/)
  (proof := /-- One has $1-j^2=2s^2+2isc$. Use \cref{lem:cubic-im}. -/)
  (latexEnv := "lemma")]
theorem norm_one_sub_sq_le (h : CubicData φ F f r c s k lam α η σ ψ K) :
    ‖1 - (c - I • s) ^ 2‖ ≤ 8 * K ^ 3 * α ∧
      ‖1 - (c - I • s) ^ 2 - (2 * I * α) • (c * f)‖ ≤ 8 * K ^ 6 * (α ^ 2 + η) := by
  obtain ⟨-, h1, h2⟩ := h.norm_s_sub_le
  have hK := h.one_le
  have hα := h.alpha_nonneg
  have hη := h.eta_nonneg
  have e : 1 - (c - I • s) ^ 2 = (2 : ℂ) • s ^ 2 + (2 * I) • (s * c) := by
    have e1 : (I • s) ^ 2 = -s ^ 2 := by rw [smul_pow, I_sq, neg_one_smul]
    have e2 : (c - I • s) ^ 2 = c ^ 2 - (2 : ℂ) • (I • (s * c)) + (I • s) ^ 2 := by
      rw [two_smul, ← smul_mul_assoc]; ring
    rw [e2, e1, ← h.sq_add_sq, smul_smul, two_smul]
    ring
  have h3 : ‖s ^ 2‖ ≤ ‖s‖ ^ 2 := (sq s ▸ norm_mul_le s s).trans_eq (sq _).symm
  constructor
  · rw [e]
    have h4 : ‖s * c‖ ≤ ‖s‖ := (norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) h.norm_c_le)
    have h5 : ‖s‖ ^ 2 ≤ ‖s‖ := by nlinarith [norm_nonneg s, h.norm_s_le]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_mul, norm_I, mul_one, norm_ofNat]
    linarith
  · have e2 : 1 - (c - I • s) ^ 2 - (2 * I * α) • (c * f) =
        (2 : ℂ) • s ^ 2 + (2 * I) • ((s - (α : ℂ) • f) * c) := by
      rw [e, sub_mul, smul_mul_assoc, smul_sub, smul_smul, mul_comm f c]; abel
    rw [e2]
    have h4 : ‖(s - (α : ℂ) • f) * c‖ ≤ K ^ 2 * η := (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) h.norm_c_le).trans h1)
    have h5 : ‖s‖ ^ 2 ≤ (2 * K ^ 3 * α) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_mul, norm_I, mul_one, norm_ofNat]
    have h6 : K ^ 2 * η ≤ K ^ 6 * η := by gcongr; norm_num
    nlinarith [show 0 ≤ K ^ 6 * η by positivity]

/-- **Bounded inverse on the complement of the bad direction.** -/
@[blueprint "lem:cubic-inverse"
  (title := /-- Bounded inverse on the complement -/)
  (statement := /-- For cubic data, \cref{def:cubic-data}, let $16K^6\alpha\le1$ and $j=c-is$. If $\varphi(ft)=0$ and $j^2t-Ft=y-af$ with $a\in\mathbb C$, then $\|t\|\le2K\|y\|$. -/)
  (proof := /-- One has $t-Ft+af=y+(1-j^2)t$, so $\|t\|\le K\|y\|+8K^4\alpha\|t\|$ by \cref{lem:cubic-phase}. -/)
  (latexEnv := "lemma")]
theorem norm_le_of_eq (h : CubicData φ F f r c s k lam α η σ ψ K) (hα : 16 * K ^ 6 * α ≤ 1)
    {t y : A} {a : ℂ} (ht : φ (f * t) = 0) (he : (c - I • s) ^ 2 * t - F t = y - a • f) :
    ‖t‖ ≤ 2 * K * ‖y‖ := by
  have hK := h.one_le
  have hα0 := h.alpha_nonneg
  have hα : 16 * K ^ 4 * α ≤ 1 := by
    refine le_trans ?_ hα
    gcongr; norm_num
  have h1 := h.gap t (-a) ht
  have e : t - F t - (-a) • f = y + (1 - (c - I • s) ^ 2) * t := by
    rw [neg_smul, sub_neg_eq_add, sub_mul, one_mul]
    linear_combination (exp := 1) he
  rw [e] at h1
  have h2 : ‖(1 - (c - I • s) ^ 2) * t‖ ≤ 8 * K ^ 3 * α * ‖t‖ :=
    (norm_mul_le _ _).trans (by gcongr; exact h.norm_one_sub_sq_le.1)
  have h3 : ‖t‖ ≤ K * (‖y‖ + 8 * K ^ 3 * α * ‖t‖) :=
    h1.trans (by gcongr; exact (norm_add_le _ _).trans (by gcongr))
  have h4 : K * (8 * K ^ 3 * α * ‖t‖) ≤ ‖t‖ / 2 := by
    calc K * (8 * K ^ 3 * α * ‖t‖) = 16 * K ^ 4 * α * ‖t‖ / 2 := by ring
      _ ≤ 1 * ‖t‖ / 2 := by gcongr
      _ = _ := by ring
  linarith

/-- **Existence of the inverse on the complement of the bad direction.** -/
@[blueprint "lem:cubic-inverse-exists"
  (title := /-- Existence of the inverse on the complement -/)
  (statement := /-- For cubic data, \cref{def:cubic-data}, let $16K^6\alpha\le1$ and $j=c-is$. For every $y\in A$ there are $t\in A$ and $a\in\mathbb C$ with $\varphi(ft)=0$ and $j^2t-Ft=y-af$. -/)
  (proof := /-- Let $Gt=j^2t-Ft+\lambda\varphi(ft)f$. Let $Gx=(1-j^2)f$ and $e=f+x$, so that $Ge=f$. By \cref{lem:cubic-phase}, $|\varphi(fx)|\le8K^6\alpha\le\frac12$, hence $\varphi(fe)\ne0$. If $Gt'=y$, take $t=t'-\varphi(ft')\varphi(fe)^{-1}e$. -/)
  (latexEnv := "lemma")]
theorem exists_inverse (h : CubicData φ F f r c s k lam α η σ ψ K) (hα : 16 * K ^ 6 * α ≤ 1)
    (y : A) : ∃ (t : A) (a : ℂ), φ (f * t) = 0 ∧ (c - I • s) ^ 2 * t - F t = y - a • f := by
  have hK := h.one_le
  have hα0 := h.alpha_nonneg
  obtain ⟨x, hx, hxe⟩ := h.exists_solution ((1 - (c - I • s) ^ 2) * f)
  obtain ⟨t, -, hte⟩ := h.exists_solution y
  have h1 : ‖φ (f * x)‖ ≤ 1 / 2 := by
    have h2 : ‖(1 - (c - I • s) ^ 2) * f‖ ≤ 8 * K ^ 3 * α * K :=
      norm_mul_le_of_le h.norm_one_sub_sq_le.1 h.norm_f_le
    refine (h.norm_le _).trans ((norm_mul_le_of_le h.norm_f_le (hx.trans
      (mul_le_mul_of_nonneg_left h2 (by linarith)))).trans ?_)
    linarith
  have h3 : φ (f * (f + x)) = 1 + φ (f * x) := by rw [mul_add, map_add, ← sq, h.map_sq]
  have h4 : 1 + φ (f * x) ≠ 0 := fun h0 ↦ by
    rw [add_eq_zero_iff_eq_neg] at h0
    have := congrArg norm h0
    rw [norm_one, norm_neg] at this
    linarith
  refine ⟨t - (φ (f * t) / (1 + φ (f * x))) • (f + x), φ (f * t) / (1 + φ (f * x)), ?_, ?_⟩
  · rw [mul_sub, map_sub, mul_smul_comm, map_smul, h3, smul_eq_mul, div_mul_cancel₀ _ h4, sub_self]
  · obtain ⟨q, hq⟩ : ∃ q, φ (f * t) = q * (1 + φ (f * x)) := ⟨_, (div_mul_cancel₀ _ h4).symm⟩
    rw [hq, mul_div_cancel_right₀ _ h4]
    rw [hq] at hte
    have e1 : F t = (c - I • s) ^ 2 * t + (lam * (q * (1 + φ (f * x)))) • f - y := by
      rw [← hte]; abel
    have e2 : F x = (c - I • s) ^ 2 * x + (lam * φ (f * x)) • f - (1 - (c - I • s) ^ 2) * f := by
      rw [← hxe]; abel
    rw [map_sub, map_smul, map_add, h.eigen, e1, e2, mul_sub, mul_smul_comm, mul_add, sub_mul,
      one_mul]
    module

/-- Exchanging `j² - F` in the pairing. -/
@[blueprint "lem:cubic-pairing"
  (title := /-- Symmetry of the linearised operator -/)
  (statement := /-- For cubic data, \cref{def:cubic-data}, and $j=c-is$ one has $\varphi(x\,(j^2y-Fy))=\varphi((j^2x-Fx)\,y)$. -/)
  (proof := /-- The operator $F$ is symmetric and $A$ is commutative. -/)
  (latexEnv := "lemma")]
theorem map_mul_sub (h : CubicData φ F f r c s k lam α η σ ψ K) (x y : A) :
    φ (x * ((c - I • s) ^ 2 * y - F y)) = φ (((c - I • s) ^ 2 * x - F x) * y) := by
  rw [mul_sub, sub_mul, map_sub, map_sub, h.symm]
  congr 2
  ring

/-- **The bad direction.** There is an element `b` close to the Perron function `f` for which
`(j² - F) b` is a multiple of `f`. It replaces the eigenvector of `j² - F` in the work of Ajanki, Erdős
and Krüger. -/
@[blueprint "prop:cubic-bad-direction"
  (title := /-- The bad direction -/)
  (statement := /-- For cubic data, \cref{def:cubic-data}, let $16K^6\alpha\le1$ and $j=c-is$. There are $b\in A$ and $\mu\in\mathbb C$ with $\varphi(fb)=1$, $j^2b-Fb=\mu f$, $\|b\|\le2K$, $\|b-f\|\le16K^5\alpha$ and $\|b-f-2i\alpha k\|\le136K^9(\alpha^2+\eta)$. -/)
  (proof := /-- Let $b=f+a$ with $\varphi(fa)=0$ and $j^2a-Fa=(1-j^2)f$ up to a multiple of $f$. This is possible by \cref{lem:cubic-inverse-exists}. The bound for $a$ is \cref{lem:cubic-inverse}, and $t=a-2i\alpha k$ satisfies $t-Ft=(1-j^2-2i\alpha cf)f+(1-j^2)a$ up to a multiple of $f$. Use \cref{lem:cubic-phase}. -/)
  (latexEnv := "proposition")]
theorem exists_bad_direction (h : CubicData φ F f r c s k lam α η σ ψ K)
    (hα : 16 * K ^ 6 * α ≤ 1) :
    ∃ (b : A) (μ : ℂ), φ (f * b) = 1 ∧ (c - I • s) ^ 2 * b - F b = μ • f ∧ ‖b‖ ≤ 2 * K ∧
      ‖b - f‖ ≤ 16 * K ^ 5 * α ∧
      ‖b - f - (2 * I * α) • k‖ ≤ 136 * K ^ 9 * (α ^ 2 + η) := by
  have hK := h.one_le
  have hK0 : 0 < K := by linarith
  have hα0 := h.alpha_nonneg
  have hη0 := h.eta_nonneg
  obtain ⟨hD, hD'⟩ := h.norm_one_sub_sq_le
  obtain ⟨a, a₀, ha, he⟩ := h.exists_inverse hα ((1 - (c - I • s) ^ 2) * f)
  have h1 : ‖a‖ ≤ 16 * K ^ 5 * α := by
    refine (h.norm_le_of_eq hα ha he).trans ?_
    calc 2 * K * ‖(1 - (c - I • s) ^ 2) * f‖ ≤ 2 * K * (8 * K ^ 3 * α * K) := by
          gcongr; exact (norm_mul_le _ _).trans (by gcongr; exact h.norm_f_le)
      _ = _ := by ring
  obtain ⟨D, hj⟩ : ∃ D, (c - I • s) ^ 2 = 1 - D := ⟨1 - (c - I • s) ^ 2, by ring⟩
  rw [hj, sub_sub_cancel] at hD hD' he
  rw [hj]
  refine ⟨f + a, 1 - lam - a₀, ?_, ?_, ?_, by rwa [add_sub_cancel_left], ?_⟩
  · rw [mul_add, map_add, ha, add_zero, ← sq, h.map_sq]
  · have e : (1 - D) * (f + a) - F (f + a) = f - D * f - F f + ((1 - D) * a - F a) := by
      rw [map_add]; ring
    rw [e, he, h.eigen]
    module
  · refine (norm_add_le _ _).trans ?_
    have : 16 * K ^ 5 * α ≤ K := by
      calc 16 * K ^ 5 * α = 16 * K ^ 4 * α * K := by ring
        _ ≤ 16 * K ^ 6 * α * K := by gcongr; norm_num
        _ ≤ 1 * K := by gcongr
        _ = K := one_mul K
    linarith [h.norm_f_le]
  rw [add_sub_cancel_left]
  have h3 := h.gap (a - (2 * I * α) • k) (2 * I * α * σ - a₀) (by
    rw [mul_sub, map_sub, ha, mul_smul_comm, map_smul, h.map_mul_k, smul_zero, sub_zero])
  have e : a - (2 * I * α) • k - F (a - (2 * I * α) • k) - (2 * I * α * σ - a₀) • f =
      (D - (2 * I * α) • (c * f)) * f + D * a := by
    have e1 : F a = a - D * a - D * f + a₀ • f := by linear_combination (exp := 1) -he
    have e2 : F k = k - c * f ^ 2 + (σ : ℂ) • f := by linear_combination (exp := 1) -h.k_eq
    rw [map_sub, map_smul, e1, e2, sub_mul, smul_mul_assoc, show c * f * f = c * f ^ 2 by ring]
    module
  rw [e] at h3
  refine h3.trans ?_
  have hα1 : α ^ 2 ≤ α ^ 2 + η := by linarith
  calc K * ‖(D - (2 * I * α) • (c * f)) * f + D * a‖
      ≤ K * (8 * K ^ 6 * (α ^ 2 + η) * K + 8 * K ^ 3 * α * (16 * K ^ 5 * α)) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_mul_le _ _).trans (by gcongr; exact h.norm_f_le))
          ((norm_mul_le _ _).trans (by gcongr)))
    _ = 8 * K ^ 8 * (α ^ 2 + η) + 128 * K ^ 9 * α ^ 2 := by ring
    _ ≤ 8 * K ^ 9 * (α ^ 2 + η) + 128 * K ^ 9 * (α ^ 2 + η) := by gcongr; norm_num
    _ = _ := by ring

end CubicData

end QVE

end

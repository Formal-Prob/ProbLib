/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Cubic.Reduction

import Architect

/-!
# Coefficients of the cubic equation

The projection of the difference of two solutions of the quadratic vector equation to the bad direction
satisfies a cubic equation. This file expands its coefficients in the size `α` of the imaginary part.
With `τ = ψ - σ²` they are

* `1 - lam - 2 i α σ + 2 α² τ` for the linear term,
* `σ + 3 i α τ` for the quadratic term,
* `τ` for the cubic term,

up to errors of size `α³ + η`, `α² + η` and `α`.

## Main statements

* `QVE.exists_forall_norm_linear_coeff_sub_le`
* `QVE.exists_forall_norm_quadratic_coeff_sub_le`
* `QVE.exists_forall_norm_cubic_coeff_sub_le`

## Implementation notes

Ajanki, Erdős and Krüger normalise the bad direction differently. Their coefficients are
`σ + i α (3 ψ - σ²)` for the quadratic and `ψ` for the cubic term. The two cubic equations differ by the
factor `1 + σ Θ` and a term of order four.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Proposition 8.2.
-/

public section

open Complex

namespace QVE

universe u

section Auxiliary

variable {A : Type*} [NormedCommRing A]

/-- A product with a small second factor. -/
@[blueprint "lem:norm-mul-small"
  (title := /-- Product with a small factor -/)
  (statement := /-- In a normed ring $\|x\|\le B$ and $\|y\|\le C\varepsilon$ imply $\|xy\|\le BC\varepsilon$. -/)
  (proof := /-- The norm is submultiplicative. -/)
  (latexEnv := "lemma")]
private theorem norm_mul_small {x y : A} {B C ε : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ C * ε) :
    ‖x * y‖ ≤ B * C * ε :=
  (norm_mul_le_of_le hx hy).trans_eq (by ring)

/-- The difference of two products of nearby factors. -/
@[blueprint "lem:norm-mul-sub-mul"
  (title := /-- Difference of products -/)
  (statement := /-- In a commutative normed ring let $\|x-x_0\|\le C\varepsilon$, $\|y-y_0\|\le C'\varepsilon$, $\|x_0\|\le B$ and $\|y\|\le B'$. Then $\|xy-x_0y_0\|\le(B'C+BC')\varepsilon$. -/)
  (proof := /-- One has $xy-x_0y_0=y(x-x_0)+x_0(y-y_0)$. -/)
  (latexEnv := "lemma")]
private theorem norm_mul_sub_mul_small {x x₀ y y₀ : A} {B B' C C' ε : ℝ} (hx : ‖x - x₀‖ ≤ C * ε)
    (hy : ‖y - y₀‖ ≤ C' * ε) (hx₀ : ‖x₀‖ ≤ B) (hy' : ‖y‖ ≤ B') :
    ‖x * y - x₀ * y₀‖ ≤ (B' * C + B * C') * ε := by
  rw [show x * y - x₀ * y₀ = y * (x - x₀) + x₀ * (y - y₀) by ring]
  exact (norm_add_le_of_le (norm_mul_small hy' hx) (norm_mul_small hx₀ hy)).trans_eq (by ring)

end Auxiliary

namespace CubicData

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
  {φ : A →ₗ[ℂ] ℂ} {F : A →ₗ[ℂ] A} {f r c s k : A} {lam α η σ ψ K : ℝ}

/-- Second order expansion of `1 - j²` and first order expansion of `j³`. -/
@[blueprint "lem:cubic-phase-second"
  (title := /-- Finer expansions of the phase -/)
  (statement := /-- For cubic data, \cref{def:cubic-data}, with $\alpha\le1$ and $j=c-is$ one has $\|1-j^2-2i\alpha cf-2\alpha^2f^2\|\le8K^5\eta$, $\|s^2\|\le4K^6\alpha^2$ and $\|j^3-c+3i\alpha f\|\le35K^6(\alpha^2+\eta)$. -/)
  (proof := /-- One has $1-j^2=2s^2+2isc$ and $j^3=c-4cs^2-3is+4is^3$ by $c^2+s^2=1$. Use \cref{lem:cubic-im}. -/)
  (latexEnv := "lemma")]
theorem norm_phase_sub_le (h : CubicData φ F f r c s k lam α η σ ψ K) (hα1 : α ≤ 1) :
    ‖1 - (c - I • s) ^ 2 - (2 * I * α) • (c * f) - (2 * α ^ 2 : ℂ) • f ^ 2‖ ≤ 8 * K ^ 5 * η ∧
      ‖s ^ 2‖ ≤ 4 * K ^ 6 * α ^ 2 ∧
      ‖(c - I • s) ^ 3 - (c - (3 * I * α) • f)‖ ≤ 35 * K ^ 6 * (α ^ 2 + η) := by
  obtain ⟨-, h1, h2⟩ := h.norm_s_sub_le
  have hK := h.one_le
  have hα := h.alpha_nonneg
  have hη := h.eta_nonneg
  have hc : c ^ 2 = 1 - s ^ 2 := by rw [← h.sq_add_sq]; ring
  obtain ⟨i, hi, his⟩ : ∃ i : A, i ^ 2 = -1 ∧ ∀ x : A, i * x = I • x := by
    refine ⟨algebraMap ℂ A I, ?_, fun x ↦ (Algebra.smul_def I x).symm⟩
    rw [← map_pow, I_sq, map_neg, map_one]
  obtain ⟨β, hβ⟩ : ∃ β : A, ∀ x : A, β * x = (α : ℂ) • x :=
    ⟨algebraMap ℂ A α, fun x ↦ (Algebra.smul_def _ x).symm⟩
  have hs2 : ‖s ^ 2‖ ≤ 4 * K ^ 6 * α ^ 2 := by
    rw [sq]
    exact (norm_mul_le_of_le h2 h2).trans_eq (by ring)
  have hαf : ‖(α : ℂ) • f‖ ≤ K := by
    rw [norm_smul, norm_real, Real.norm_of_nonneg hα]
    exact (mul_le_of_le_one_left (norm_nonneg _) hα1).trans h.norm_f_le
  have hK2 : K ^ 2 * η ≤ K ^ 6 * η := by gcongr; norm_num
  refine ⟨?_, hs2, ?_⟩
  · have e : 1 - (c - I • s) ^ 2 - (2 * I * α) • (c * f) - (2 * α ^ 2 : ℂ) • f ^ 2 =
        (2 : ℂ) • ((s + (α : ℂ) • f + I • c) * (s - (α : ℂ) • f)) := by
      rw [mul_assoc 2 I, mul_smul 2, mul_smul I, mul_smul 2, sq (α : ℂ), mul_smul (α : ℂ),
        ← his s, ← his c, ← his, ← hβ f, ← hβ, ← hβ, ← hβ]
      simp only [two_smul]
      linear_combination -hc - s ^ 2 * hi
    rw [e, norm_smul, norm_ofNat]
    have h3 : ‖s + (α : ℂ) • f + I • c‖ ≤ 1 + K + 1 := norm_add_le_of_le
      (norm_add_le_of_le h.norm_s_le hαf) (by rw [norm_smul, norm_I, one_mul]; exact h.norm_c_le)
    calc 2 * ‖(s + (α : ℂ) • f + I • c) * (s - (α : ℂ) • f)‖
        ≤ 2 * ((1 + K + 1) * (K ^ 2 * η)) := by gcongr; exact norm_mul_le_of_le h3 h1
      _ ≤ 2 * ((K + K + K) * (K ^ 2 * η)) := by gcongr
      _ = 6 * K ^ 3 * η := by ring
      _ ≤ 8 * K ^ 5 * η := by gcongr <;> norm_num
  · have e : (c - I • s) ^ 3 - (c - (3 * I * α) • f) =
        (4 : ℂ) • ((I • s - c) * s ^ 2) - (3 * I) • (s - (α : ℂ) • f) := by
      rw [mul_smul (3 * I), mul_smul 3 I, mul_smul 3 I, ← his s, ← hβ f, ← his, ← his]
      simp only [ofNat_smul_eq_nsmul, nsmul_eq_mul]
      push_cast
      linear_combination (c - 3 * i * s) * hc + (3 * c * s ^ 2 - i * s ^ 3) * hi
    rw [e]
    have h3 : ‖I • s - c‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_I, one_mul]
      linarith [h.norm_s_le, h.norm_c_le]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_mul (3 : ℂ), norm_I, mul_one, norm_ofNat, norm_ofNat]
    calc 4 * ‖(I • s - c) * s ^ 2‖ + 3 * ‖s - (α : ℂ) • f‖
        ≤ 4 * (2 * (4 * K ^ 6 * α ^ 2)) + 3 * (K ^ 6 * η) := by
          gcongr; exacts [norm_mul_le_of_le h3 hs2, h1.trans hK2]
      _ ≤ _ := by nlinarith [show 0 ≤ K ^ 6 * η by positivity, show 0 ≤ K ^ 6 * α ^ 2 by positivity]

/-- The size parameter is at most one. -/
@[blueprint "lem:cubic-alpha-le-one"
  (title := /-- Smallness of the size parameter -/)
  (statement := /-- For cubic data, \cref{def:cubic-data}, with $16K^6\alpha\le1$ one has $\alpha\le1$. -/)
  (proof := /-- Since $K\ge1$, $\alpha\le16K^6\alpha$. -/)
  (latexEnv := "lemma")]
theorem alpha_le_one (h : CubicData φ F f r c s k lam α η σ ψ K) (hα : 16 * K ^ 6 * α ≤ 1) :
    α ≤ 1 :=
  (le_mul_of_one_le_left h.alpha_nonneg (by linarith [one_le_pow₀ h.one_le (n := 6)])).trans hα

/-- The functional applied to `c² f⁴`. -/
@[blueprint "lem:cubic-fourth-moment"
  (title := /-- The fourth moment -/)
  (statement := /-- For cubic data, \cref{def:cubic-data}, one has $2\varphi(cf^2k)=\psi-\sigma^2+\varphi(f^4)-\varphi(s^2f^4)$. -/)
  (proof := /-- Insert $c^2=1-s^2$. -/)
  (latexEnv := "lemma")]
theorem two_mul_map_eq (h : CubicData φ F f r c s k lam α η σ ψ K) :
    2 * φ (c * f ^ 2 * k) = ψ - σ ^ 2 + φ (f ^ 4) - φ (s ^ 2 * f ^ 4) := by
  have hc : c ^ 2 = 1 - s ^ 2 := by rw [← h.sq_add_sq]; ring
  rw [h.psi_eq, hc, sub_mul, one_mul, map_sub]
  ring

end CubicData

/-- **Coefficient of the linear term.** -/
@[blueprint "prop:cubic-linear-coefficient"
  (title := /-- Expansion of the linear coefficient -/)
  (statement := /-- For every $K$ there is $C$ such that for cubic data with constant $K$, \cref{def:cubic-data}, with $16K^6\alpha\le1$ and for $b,\mu$ as in \cref{prop:cubic-bad-direction} one has $|\mu-(1-\lambda-2i\alpha\sigma+2\alpha^2(\psi-\sigma^2))|\le C(\alpha^3+\eta)$. -/)
  (proof := /-- Pairing $j^2b-Fb=\mu f$ with $f$ gives $\mu=1-\lambda-\varphi((1-j^2)fb)$. Insert the expansions of \cref{lem:cubic-phase-second} and $b=f+2i\alpha k+O(\alpha^2+\eta)$, and use \cref{lem:cubic-fourth-moment}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_norm_linear_coeff_sub_le (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Type u} [NormedCommRing A] [NormedAlgebra ℂ A] {φ : A →ₗ[ℂ] ℂ}
      {F : A →ₗ[ℂ] A}
      {f r c s k b : A} {lam α η σ ψ : ℝ} {μ : ℂ}, CubicData φ F f r c s k lam α η σ ψ K →
      16 * K ^ 6 * α ≤ 1 → φ (f * b) = 1 → (c - I • s) ^ 2 * b - F b = μ • f → ‖b‖ ≤ 2 * K →
      ‖b - f‖ ≤ 16 * K ^ 5 * α → ‖b - f - (2 * I * α) • k‖ ≤ 136 * K ^ 9 * (α ^ 2 + η) →
      ‖μ - (1 - lam - 2 * I * α * σ + 2 * α ^ 2 * (ψ - σ ^ 2))‖ ≤ C * (α ^ 3 + η) := by
  refine ⟨|8 * K ^ 5 * (K * (2 * K))| + |2 * (K ^ 2 * (136 * K ^ 9))| + |2 * (K ^ 3 * (16 * K ^ 5))|
    + |2 * (4 * K ^ 6 * K ^ 4)|, by positivity, ?_⟩
  intro A _ _ φ F f r c s k b lam α η σ ψ μ h hα hb he hbK h1 h2
  have hα0 := h.alpha_nonneg
  have hα1 := h.alpha_le_one hα
  have hη := h.eta_nonneg
  have hK : 0 ≤ K := by linarith [h.one_le]
  have hf := h.norm_f_le
  have hfp {n : ℕ} (hn : 0 < n) : ‖f ^ n‖ ≤ K ^ n :=
    (norm_pow_le' f hn).trans (pow_le_pow_left₀ (norm_nonneg _) hf n)
  obtain ⟨hD, hs, -⟩ := h.norm_phase_sub_le hα1
  obtain ⟨D, hj⟩ : ∃ D, (c - I • s) ^ 2 = 1 - D := ⟨1 - (c - I • s) ^ 2, by ring⟩
  rw [hj, sub_sub_cancel] at hD
  rw [hj] at he
  have hμ : μ = 1 - lam - φ (D * (f * b)) := by
    have e1 := congrArg (fun x ↦ φ (f * x)) he
    simp only [mul_sub, map_sub, h.symm, h.eigen, smul_mul_assoc, mul_smul_comm, map_smul, hb,
      smul_eq_mul, ← sq, h.map_sq, mul_one] at e1
    rw [← e1, show f * ((1 - D) * b) = f * b - D * (f * b) by ring, map_sub, hb]
    ring
  set E := D - (2 * I * α) • (c * f) - (2 * α ^ 2 : ℂ) • f ^ 2 with hE
  set e₂ := b - f - (2 * I * α) • k with he₂
  have key : D * (f * b) = (2 * I * α) • (c * f ^ 3) + (2 * α ^ 2 : ℂ) • f ^ 4 -
      (4 * α ^ 2 : ℂ) • (c * f ^ 2 * k) + (E * (f * b) + (2 * I * α) • (c * f ^ 2 * e₂) +
        (2 * α ^ 2 : ℂ) • (f ^ 3 * (b - f))) := by
    have hi : algebraMap ℂ A I ^ 2 = -1 := by rw [← map_pow, I_sq, map_neg, map_one]
    rw [hE, he₂]
    simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat]
    linear_combination 4 * (algebraMap ℂ A α) ^ 2 * c * f ^ 2 * k * hi
  have e3 : μ - (1 - lam - 2 * I * α * σ + 2 * α ^ 2 * (ψ - σ ^ 2)) =
      -(φ (E * (f * b)) + 2 * I * α * φ (c * f ^ 2 * e₂) + 2 * α ^ 2 * φ (f ^ 3 * (b - f)) +
        2 * α ^ 2 * φ (s ^ 2 * f ^ 4)) := by
    rw [hμ, key]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, h.sigma_eq]
    linear_combination 2 * (α : ℂ) ^ 2 * h.two_mul_map_eq
  have b1 : ‖φ (E * (f * b))‖ ≤ 8 * K ^ 5 * (K * (2 * K)) * η :=
    ((h.norm_le _).trans (norm_mul_le_of_le hD (norm_mul_le_of_le hf hbK))).trans_eq (by ring)
  have b2 : ‖φ (c * f ^ 2 * e₂)‖ ≤ K ^ 2 * (136 * K ^ 9) * (α ^ 2 + η) :=
    ((h.norm_le _).trans (norm_mul_le_of_le (norm_mul_le_of_le h.norm_c_le (hfp two_pos))
      h2)).trans_eq (by ring)
  have b3 : ‖φ (f ^ 3 * (b - f))‖ ≤ K ^ 3 * (16 * K ^ 5) * α :=
    ((h.norm_le _).trans (norm_mul_le_of_le (hfp three_pos) h1)).trans_eq (by ring)
  have b4 : ‖φ (s ^ 2 * f ^ 4)‖ ≤ 4 * K ^ 6 * K ^ 4 * α ^ 2 :=
    ((h.norm_le _).trans (norm_mul_le_of_le hs (hfp four_pos))).trans_eq (by ring)
  have n1 : ‖(2 * I * α : ℂ)‖ = 2 * α := by simp [abs_of_nonneg hα0]
  have n2 : ‖(2 * α ^ 2 : ℂ)‖ = 2 * α ^ 2 := by simp
  have p1 : α * (α ^ 2 + η) ≤ α ^ 3 + η := by nlinarith
  have p2 : α ^ 2 * α ^ 2 ≤ α ^ 3 := by nlinarith [pow_nonneg hα0 3]
  rw [e3, norm_neg]
  refine (norm_add_le_of_le (norm_add₃_le.trans (add_le_add_three b1 (norm_mul_le_of_le n1.le b2)
    (norm_mul_le_of_le n2.le b3))) (norm_mul_le_of_le n2.le b4)).trans ?_
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have q1 := mul_le_mul_of_nonneg_left p1 (show 0 ≤ 2 * (K ^ 2 * (136 * K ^ 9)) by positivity)
  have q2 := mul_le_mul_of_nonneg_left p2 (show 0 ≤ 2 * (4 * K ^ 6 * K ^ 4) by positivity)
  have q3 : 0 ≤ 8 * K ^ 5 * (K * (2 * K)) * α ^ 3 := by positivity
  have q4 : 0 ≤ 2 * (K ^ 3 * (16 * K ^ 5)) * η := by positivity
  have q5 : 0 ≤ 2 * (4 * K ^ 6 * K ^ 4) * η := by positivity
  linear_combination q1 + q2 + q3 + q4 + q5

/-- The cube of the bad direction to first order. -/
@[blueprint "lem:cubic-cube-expansion"
  (title := /-- The cube of the bad direction -/)
  (statement := /-- In a commutative normed algebra let $\|f\|\le K$, $\|b\|\le2K$, $\|b-f\|\le16K^5\alpha$ and $\|b-f-2i\alpha k\|\le136K^9(\alpha^2+\eta)$ with $\alpha\in\mathbb R$ and $\eta\ge0$. Then $\|b^3-f^3-6i\alpha f^2k\|\le(408K^{11}+1024K^{11})(\alpha^2+\eta)$. -/)
  (proof := /-- With $e=b-f-2i\alpha k$ the difference is $3f^2e+(b-f)^2(2f+b)$. -/)
  (latexEnv := "lemma")]
private theorem norm_cube_sub_le {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] {f k b : A}
    {K α η : ℝ} (hf : ‖f‖ ≤ K) (hbK : ‖b‖ ≤ 2 * K) (hη : 0 ≤ η)
    (h1 : ‖b - f‖ ≤ 16 * K ^ 5 * α)
    (h2 : ‖b - f - (2 * I * α) • k‖ ≤ 136 * K ^ 9 * (α ^ 2 + η)) :
    ‖b ^ 3 - (f ^ 3 + (6 * I * α) • (f ^ 2 * k))‖ ≤
      (3 * (K ^ 2 * (136 * K ^ 9)) + (16 * K ^ 5) ^ 2 * (2 * K + 2 * K)) * (α ^ 2 + η) := by
  have hK : 0 ≤ K := (norm_nonneg f).trans hf
  have eq1 : b ^ 3 - (f ^ 3 + (6 * I * α) • (f ^ 2 * k)) =
      (3 : ℂ) • (f ^ 2 * (b - f - (2 * I * α) • k)) + (b - f) ^ 2 * ((2 : ℂ) • f + b) := by
    simp only [Algebra.smul_def, map_mul, map_ofNat]
    ring
  rw [eq1]
  have h3 : ‖(b - f) ^ 2‖ ≤ (16 * K ^ 5 * α) ^ 2 :=
    (norm_pow_le' _ two_pos).trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)
  have h4 : ‖(2 : ℂ) • f + b‖ ≤ 2 * K + 2 * K := norm_add_le_of_le
    (by rw [norm_smul, norm_ofNat]; gcongr) hbK
  have h5 : ‖(3 : ℂ) • (f ^ 2 * (b - f - (2 * I * α) • k))‖ ≤
      3 * (K ^ 2 * (136 * K ^ 9 * (α ^ 2 + η))) := by
    rw [norm_smul, norm_ofNat]
    gcongr
    exact norm_mul_le_of_le ((norm_pow_le' f two_pos).trans
      (pow_le_pow_left₀ (norm_nonneg _) hf 2)) h2
  refine (norm_add_le_of_le h5 (norm_mul_le_of_le h3 h4)).trans ?_
  have h6 : 0 ≤ (16 * K ^ 5) ^ 2 * (2 * K + 2 * K) * η := by positivity
  linear_combination h6

/-- **Coefficient of the quadratic term.** -/
@[blueprint "prop:cubic-quadratic-coefficient"
  (title := /-- Expansion of the quadratic coefficient -/)
  (statement := /-- For every $K$ there is $C$ such that for cubic data with constant $K$, \cref{def:cubic-data}, with $16K^6\alpha\le1$, $j=c-is$ and $b$ as in \cref{prop:cubic-bad-direction} one has $|\varphi(j^3b^3)-(\sigma+3i\alpha(\psi-\sigma^2))|\le C(\alpha^2+\eta)$. -/)
  (proof := /-- Insert $j^3=c-3i\alpha f+O(\alpha^2+\eta)$, \cref{lem:cubic-phase-second}, and $b=f+2i\alpha k+O(\alpha^2+\eta)$, and use \cref{lem:cubic-cube-expansion,lem:cubic-fourth-moment}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_norm_quadratic_coeff_sub_le (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Type u} [NormedCommRing A] [NormedAlgebra ℂ A] {φ : A →ₗ[ℂ] ℂ}
      {F : A →ₗ[ℂ] A}
      {f r c s k b : A} {lam α η σ ψ : ℝ}, CubicData φ F f r c s k lam α η σ ψ K →
      16 * K ^ 6 * α ≤ 1 → ‖b‖ ≤ 2 * K →
      ‖b - f‖ ≤ 16 * K ^ 5 * α → ‖b - f - (2 * I * α) • k‖ ≤ 136 * K ^ 9 * (α ^ 2 + η) →
      ‖φ ((c - I • s) ^ 3 * b ^ 3) - (σ + 3 * I * α * (ψ - σ ^ 2))‖ ≤ C * (α ^ 2 + η) := by
  refine ⟨|(2 * K) ^ 3 * (35 * K ^ 6) + (1 + 3 * K) * (3 * (K ^ 2 * (136 * K ^ 9)) +
    (16 * K ^ 5) ^ 2 * (2 * K + 2 * K))| + |3 * (4 * K ^ 6 * K ^ 4)| + |18 * (K ^ 3 * K)|,
    by positivity, ?_⟩
  intro A _ _ φ F f r c s k b lam α η σ ψ h hα hbK h1 h2
  have hα0 := h.alpha_nonneg
  have hα1 := h.alpha_le_one hα
  have hη := h.eta_nonneg
  have hK : 0 ≤ K := by linarith [h.one_le]
  have hf := h.norm_f_le
  have hfp {n : ℕ} (hn : 0 < n) : ‖f ^ n‖ ≤ K ^ n :=
    (norm_pow_le' f hn).trans (pow_le_pow_left₀ (norm_nonneg _) hf n)
  obtain ⟨-, hs, hp⟩ := h.norm_phase_sub_le hα1
  have n1 : ‖(3 * I * α : ℂ)‖ = 3 * α := by simp [abs_of_nonneg hα0]
  have n2 : ‖(18 * α ^ 2 : ℂ)‖ = 18 * α ^ 2 := by simp
  set q₀ := f ^ 3 + (6 * I * α) • (f ^ 2 * k) with hq₀
  set p₀ := c - (3 * I * α) • f with hp₀
  have hi : algebraMap ℂ A I ^ 2 = -1 := by rw [← map_pow, I_sq, map_neg, map_one]
  have b1 := norm_cube_sub_le hf hbK hη h1 h2
  have b2 : ‖p₀‖ ≤ 1 + 3 * K := by
    refine (norm_sub_le _ _).trans (add_le_add h.norm_c_le ?_)
    rw [norm_smul, n1]
    calc 3 * α * ‖f‖ ≤ 3 * 1 * K := by gcongr
      _ = _ := by ring
  have b3 := (h.norm_le _).trans (norm_mul_sub_mul_small hp b1 b2
    ((norm_pow_le' b three_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hbK 3)))
  have b4 : ‖φ (s ^ 2 * f ^ 4)‖ ≤ 4 * K ^ 6 * K ^ 4 * α ^ 2 :=
    ((h.norm_le _).trans (norm_mul_le_of_le hs (hfp four_pos))).trans_eq (by ring)
  have b5 : ‖φ (f ^ 3 * k)‖ ≤ K ^ 3 * K :=
    (h.norm_le _).trans (norm_mul_le_of_le (hfp three_pos) h.norm_k_le)
  have key : p₀ * q₀ = c * f ^ 3 + (6 * I * α) • (c * f ^ 2 * k) - (3 * I * α) • f ^ 4 +
      (18 * α ^ 2 : ℂ) • (f ^ 3 * k) := by
    rw [hp₀, hq₀]
    simp only [Algebra.smul_def, map_mul, map_pow, map_ofNat]
    linear_combination -18 * (algebraMap ℂ A α) ^ 2 * f ^ 3 * k * hi
  have e3 : φ ((c - I • s) ^ 3 * b ^ 3) - (σ + 3 * I * α * (ψ - σ ^ 2)) =
      φ ((c - I • s) ^ 3 * b ^ 3 - p₀ * q₀) - 3 * I * α * φ (s ^ 2 * f ^ 4) +
        18 * α ^ 2 * φ (f ^ 3 * k) := by
    rw [map_sub, key]
    simp only [map_add, map_sub, map_smul, smul_eq_mul, h.sigma_eq]
    linear_combination 3 * I * (α : ℂ) * h.two_mul_map_eq
  rw [e3]
  refine (norm_add_le_of_le ((norm_sub_le _ _).trans (add_le_add b3 (norm_mul_le_of_le n1.le b4)))
    (norm_mul_le_of_le n2.le b5)).trans ?_
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have p2 : α * α ^ 2 ≤ α ^ 2 := mul_le_of_le_one_left (by positivity) hα1
  have q2 := mul_le_mul_of_nonneg_left p2 (show 0 ≤ 3 * (4 * K ^ 6 * K ^ 4) by positivity)
  have q3 : 0 ≤ 3 * (4 * K ^ 6 * K ^ 4) * η := by positivity
  have q4 : 0 ≤ 18 * (K ^ 3 * K) * η := by positivity
  linear_combination q2 + q3 + q4

/-- The correction to the bad direction of second order is close to `k`. -/
@[blueprint "lem:cubic-correction"
  (title := /-- The second order correction -/)
  (statement := /-- For cubic data, \cref{def:cubic-data}, let $16K^6\alpha\le1$, $j=c-is$, $\|b\|\le2K$ and $\|b-f\|\le16K^5\alpha$. If $\varphi(ft)=0$ and $j^2t-Ft=j^3b^2-af$ with $a\in\mathbb C$, then $\|t\|\le8K^3$, $\|t-k\|\le404K^{10}\alpha$ and $\|j^3b^2-cf^2\|\le340K^9\alpha$. -/)
  (proof := /-- The bound for $t$ is \cref{lem:cubic-inverse}. The difference $t-k$ satisfies $(t-k)-F(t-k)=(1-j^2)t+j^3b^2-cf^2$ up to a multiple of $f$; use \cref{lem:cubic-phase,lem:cubic-phase-second,lem:cubic-im}. -/)
  (latexEnv := "lemma")]
theorem CubicData.norm_correction_sub_le {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    {φ : A →ₗ[ℂ] ℂ} {F : A →ₗ[ℂ] A} {f r c s k b t : A} {a : ℂ} {lam α η σ ψ K : ℝ}
    (h : CubicData φ F f r c s k lam α η σ ψ K) (hα : 16 * K ^ 6 * α ≤ 1) (hbK : ‖b‖ ≤ 2 * K)
    (h1 : ‖b - f‖ ≤ 16 * K ^ 5 * α) (ht : φ (f * t) = 0)
    (he : (c - I • s) ^ 2 * t - F t = (c - I • s) ^ 3 * b ^ 2 - a • f) :
    ‖t‖ ≤ 8 * K ^ 3 ∧ ‖t - k‖ ≤ 404 * K ^ 10 * α ∧
      ‖(c - I • s) ^ 3 * b ^ 2 - c * f ^ 2‖ ≤ 340 * K ^ 9 * α := by
  have hα0 := h.alpha_nonneg
  have hα1 := h.alpha_le_one hα
  have hη := h.eta_nonneg
  have hK1 := h.one_le
  have hK : 0 ≤ K := by linarith
  have hKp {n m : ℕ} (hnm : n ≤ m) : K ^ n * α ≤ K ^ m * α :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK1 hnm) hα0
  have hj3 : ‖(c - I • s) ^ 3‖ ≤ 1 :=
    (norm_pow_le' _ three_pos).trans (pow_le_one₀ (norm_nonneg _) h.norm_phase_le)
  have hb2 : ‖b ^ 2‖ ≤ (2 * K) ^ 2 :=
    (norm_pow_le' b two_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hbK 2)
  have b1 : ‖t‖ ≤ 8 * K ^ 3 := by
    refine (h.norm_le_of_eq hα ht he).trans ?_
    calc _ ≤ 2 * K * (1 * (2 * K) ^ 2) := by gcongr; exact norm_mul_le_of_le hj3 hb2
      _ = _ := by ring
  have b2 : ‖(c - I • s) ^ 3 - c‖ ≤ 73 * K ^ 7 * α := by
    have h3 := norm_add_le_of_le (h.norm_phase_sub_le hα1).2.2 (norm_neg ((3 * I * α) • f)).le
    rw [sub_add, sub_neg_eq_add, sub_add_cancel, norm_smul] at h3
    have n1 : ‖(3 * I * α : ℂ)‖ = 3 * α := by simp [abs_of_nonneg hα0]
    have h4 : 3 * α * ‖f‖ ≤ 3 * α * K := by gcongr; exact h.norm_f_le
    have h5 : α ^ 2 + η ≤ 2 * (K * α) := by nlinarith [h.norm_s_sub_le.1]
    have h6 : 35 * K ^ 6 * (α ^ 2 + η) ≤ 35 * K ^ 6 * (2 * (K * α)) := by gcongr
    rw [n1] at h3
    linarith [hKp (n := 1) (m := 7) (by norm_num)]
  have b3 : ‖(c - I • s) ^ 3 * b ^ 2 - c * f ^ 2‖ ≤ 340 * K ^ 9 * α := by
    have h3 : ‖b ^ 2 - f ^ 2‖ ≤ 48 * K ^ 6 * α := by
      rw [show b ^ 2 - f ^ 2 = (b - f) * (b + f) by ring]
      exact (norm_mul_le_of_le h1 (norm_add_le_of_le hbK h.norm_f_le)).trans_eq (by ring)
    refine (norm_mul_sub_mul_small b2 h3 h.norm_c_le hb2).trans ?_
    linarith [hKp (n := 6) (m := 9) (by norm_num)]
  refine ⟨b1, ?_, b3⟩
  have h2 := h.gap (t - k) (σ - a) (by rw [mul_sub, map_sub, ht, h.map_mul_k, sub_zero])
  have e : t - k - F (t - k) - (σ - a) • f = (1 - (c - I • s) ^ 2) * t +
      ((c - I • s) ^ 3 * b ^ 2 - c * f ^ 2) := by
    rw [map_sub, sub_smul]
    linear_combination (exp := 1) he - h.k_eq
  rw [e] at h2
  refine h2.trans ?_
  calc _ ≤ K * (8 * K ^ 3 * α * (8 * K ^ 3) + 340 * K ^ 9 * α) := by
        gcongr; exact norm_add_le_of_le (norm_mul_le_of_le h.norm_one_sub_sq_le.1 b1) b3
    _ ≤ _ := by linarith [hKp (n := 7) (m := 10) (by norm_num)]

/-- **Coefficient of the cubic term.** -/
@[blueprint "prop:cubic-cubic-coefficient"
  (title := /-- Expansion of the cubic coefficient -/)
  (statement := /-- For every $K$ there is $C$ such that for cubic data with constant $K$, \cref{def:cubic-data}, with $16K^6\alpha\le1$, $j=c-is$ and $b$, $t$ as in \cref{lem:cubic-correction} one has $|2\varphi(j^3b^2t)-\varphi(j^4b^4)-(\psi-\sigma^2)|\le C\alpha$. -/)
  (proof := /-- Replace $j$, $b$, $t$ by $c$, $f$, $k$ in the first term and by $1$, $f$ in the second term, using \cref{lem:cubic-correction,lem:cubic-phase,lem:cubic-phase-second}, and apply \cref{lem:cubic-fourth-moment}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_norm_cubic_coeff_sub_le (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Type u} [NormedCommRing A] [NormedAlgebra ℂ A] {φ : A →ₗ[ℂ] ℂ}
      {F : A →ₗ[ℂ] A}
      {f r c s k b t : A} {a : ℂ} {lam α η σ ψ : ℝ}, CubicData φ F f r c s k lam α η σ ψ K →
      16 * K ^ 6 * α ≤ 1 → ‖b‖ ≤ 2 * K → ‖b - f‖ ≤ 16 * K ^ 5 * α → φ (f * t) = 0 →
      (c - I • s) ^ 2 * t - F t = (c - I • s) ^ 3 * b ^ 2 - a • f →
      ‖2 * φ ((c - I • s) ^ 3 * b ^ 2 * t) - φ ((c - I • s) ^ 4 * b ^ 4) - (ψ - σ ^ 2)‖ ≤
        C * α := by
  refine ⟨|2 * (8 * K ^ 3 * (340 * K ^ 9) + 1 * K ^ 2 * (404 * K ^ 10))| +
    |8 * K ^ 3 * (2 * (2 * K) ^ 4)| + |16 * K ^ 5 * (15 * K ^ 3)| + |4 * K ^ 6 * K ^ 4|,
    by positivity, ?_⟩
  intro A _ _ φ F f r c s k b t a lam α η σ ψ h hα hbK h1 ht he
  have hα0 := h.alpha_nonneg
  have hα1 := h.alpha_le_one hα
  have hK : 0 ≤ K := by linarith [h.one_le]
  have hf := h.norm_f_le
  have hfp {n : ℕ} (hn : 0 < n) : ‖f ^ n‖ ≤ K ^ n :=
    (norm_pow_le' f hn).trans (pow_le_pow_left₀ (norm_nonneg _) hf n)
  have hbp {n : ℕ} (hn : 0 < n) : ‖b ^ n‖ ≤ (2 * K) ^ n :=
    (norm_pow_le' b hn).trans (pow_le_pow_left₀ (norm_nonneg _) hbK n)
  obtain ⟨ht1, ht2, ht3⟩ := h.norm_correction_sub_le hα hbK h1 ht he
  have b1 := (h.norm_le _).trans (norm_mul_sub_mul_small ht3 ht2
    (norm_mul_le_of_le h.norm_c_le (hfp two_pos)) ht1)
  have hj2 : ‖(c - I • s) ^ 2‖ ≤ 1 :=
    (norm_pow_le' _ two_pos).trans (pow_le_one₀ (norm_nonneg _) h.norm_phase_le)
  have b2 := (h.norm_le _).trans (norm_mul_le_of_le h.norm_one_sub_sq_le.1
    (norm_add_le_of_le (hbp four_pos) (norm_mul_le_of_le hj2 (hbp four_pos))))
  have b3 := (h.norm_le _).trans (norm_mul_le_of_le h1 (norm_add_le_of_le (norm_add_le_of_le
    (norm_add_le_of_le (hbp three_pos) (norm_mul_le_of_le (hbp two_pos) hf))
      (norm_mul_le_of_le hbK (hfp two_pos))) (hfp three_pos)))
  have b4 := (h.norm_le _).trans (norm_mul_le_of_le (h.norm_phase_sub_le hα1).2.1 (hfp four_pos))
  have e4 : (c - I • s) ^ 4 * b ^ 4 = f ^ 4 - (1 - (c - I • s) ^ 2) *
      (b ^ 4 + (c - I • s) ^ 2 * b ^ 4) + (b - f) * (b ^ 3 + b ^ 2 * f + b * f ^ 2 + f ^ 3) := by
    ring
  have e3 : 2 * φ ((c - I • s) ^ 3 * b ^ 2 * t) - φ ((c - I • s) ^ 4 * b ^ 4) - (ψ - σ ^ 2) =
      2 * φ ((c - I • s) ^ 3 * b ^ 2 * t - c * f ^ 2 * k) +
        φ ((1 - (c - I • s) ^ 2) * (b ^ 4 + (c - I • s) ^ 2 * b ^ 4)) -
        φ ((b - f) * (b ^ 3 + b ^ 2 * f + b * f ^ 2 + f ^ 3)) - φ (s ^ 2 * f ^ 4) := by
    rw [e4, map_add, map_sub, map_sub φ (_ * t)]
    linear_combination h.two_mul_map_eq
  rw [e3]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
    (norm_add_le_of_le (norm_mul_le_of_le (norm_ofNat 2).le b1) b2) b3)) b4).trans ?_)
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have p2 : α ^ 2 ≤ α := by nlinarith
  have q2 := mul_le_mul_of_nonneg_left p2 (show 0 ≤ 4 * K ^ 6 * K ^ 4 by positivity)
  linear_combination q2

end QVE

end

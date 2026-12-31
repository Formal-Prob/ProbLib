/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module


public import Mathlib.Analysis.Complex.Order

import Architect
import ProbLib.Analysis.Cubic.Stability

/-!
# Normal form and size of the coefficients of a cubic equation

Let `μ₁ Θ - μ₂ Θ² - μ₃ Θ³ = r + O(‖Θ‖⁴ + E)`, where the coefficients are given to leading order by
three nonnegative numbers `α, β, ψ` and a real number `σ`:
`μ₁ ≈ β - 2 i α σ + 2 α² (ψ - σ²)`, `μ₂ ≈ σ + 3 i α (ψ - σ²)`, `μ₃ ≈ ψ - σ²`.
If `ψ + σ²` is bounded below and `α` and `Θ` are small, the equation can be written as
`Θ³ + π₂ Θ² + π₁ Θ = O(‖r‖ + E)`, where `‖π₁‖` is comparable to `β + α |σ| + α²` and `‖π₂‖` to
`α + |σ|`.

The leading coefficient can vanish when `σ` is of order one. Then `(μ₃ - 1) Θ³` is moved into the
quadratic term. The quadratic coefficient can be much smaller than `α + |σ|` when `β` is of order
one. Then a part of the quadratic term is moved into the linear term, which dominates. For this
reason `π₁` and `π₂` depend on `Θ`.

The second part of the file states the regimes of `ProbLib.Analysis.Cubic.Stability` for
coefficients of which only the size is known.

## Main statements

* `CubicEquation.le_norm_linear_coeff`, `CubicEquation.norm_linear_coeff_le`: size of `μ₁`.
* `CubicEquation.exists_forall_exists_normalForm`: the normal form.
* `CubicEquation.sum_le_of_regime`: bounds of a solution when one term dominates.
* `CubicEquation.sum_le_of_mem_Icc`: the criterion for a forbidden band of values of the solution.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Proposition 10.1 and the proof of Theorem 2.12

## Tags

cubic equation, normal form, stability
-/

public section

open Complex

namespace CubicEquation

/-! ### Size of the coefficients -/

section Coefficients

variable {C β α η σ ψ : ℝ} {μ : ℂ}

/-- The bound `|ψ - σ²| ≤ 2 C²`. -/
@[blueprint "lem:cubic-tau-bound"
  (title := /-- Upper bound of the leading coefficient -/)
  (statement := /-- If $C\ge1$, $0\le\psi\le C$ and $|\sigma|\le C$, then $|\psi-\sigma^2|\le2C^2$. -/)
  (proof := /-- Both $\psi$ and $\sigma^2$ are in $[0,C^2]$. -/)
  (latexEnv := "lemma")]
private theorem abs_sub_sq_le (hC : 1 ≤ C) (hψ0 : 0 ≤ ψ) (hψ : ψ ≤ C) (hσ : |σ| ≤ C) :
    |ψ - σ ^ 2| ≤ 2 * C ^ 2 := by
  have : σ ^ 2 ≤ C ^ 2 := by rw [← sq_abs]; gcongr
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg σ]

/-- If `σ` is small, then `ψ - σ²` is bounded below. -/
@[blueprint "lem:cubic-tau-lower"
  (title := /-- Lower bound of the leading coefficient -/)
  (statement := /-- If $C\ge1$, $\psi+\sigma^2\ge C^{-1}$ and $4C\sigma^2\le1$, then $\psi-\sigma^2\ge\frac1{2C}$. -/)
  (proof := /-- $\psi-\sigma^2\ge C^{-1}-2\sigma^2$. -/)
  (latexEnv := "lemma")]
private theorem le_sub_sq (hC : 1 ≤ C) (hl : C⁻¹ ≤ ψ + σ ^ 2) (h : 4 * C * σ ^ 2 ≤ 1) :
    1 / (2 * C) ≤ ψ - σ ^ 2 := by
  have h1 : σ ^ 2 ≤ 1 / (4 * C) := by rw [le_div_iff₀ (by positivity)]; linarith
  have e : C⁻¹ = 1 / (2 * C) + 2 * (1 / (4 * C)) := by field_simp; norm_num
  linarith

/-- If `σ` is not small, then `|σ|` is bounded below. -/
@[blueprint "lem:cubic-sigma-lower"
  (title := /-- Lower bound of $\sigma$ -/)
  (statement := /-- If $C\ge1$ and $4C\sigma^2>1$, then $2C|\sigma|\ge1$. -/)
  (proof := /-- Otherwise $4C\sigma^2\le(2C|\sigma|)^2<1$. -/)
  (latexEnv := "lemma")]
private theorem one_le_abs (hC : 1 ≤ C) (h : 1 < 4 * C * σ ^ 2) : 1 ≤ 2 * C * |σ| := by
  by_contra! h5
  have h6 : 0 ≤ 2 * C * |σ| := by positivity
  have : (2 * C * |σ|) ^ 2 < 1 := by nlinarith
  rw [mul_pow, sq_abs] at this
  nlinarith [sq_nonneg σ]

/-- The error of the linear coefficient is small compared with its size. -/
@[blueprint "lem:cubic-linear-error"
  (title := /-- Error of the linear coefficient -/)
  (statement := /-- Let $C\ge1$, $\alpha,\beta\ge0$, $\eta\le C\beta\alpha$ and $64C^4\alpha\le1$. Then $C(\alpha^3+\eta)\le\frac1{64}(\alpha^2/C+\beta)$. -/)
  (proof := /-- Insert the bounds of $\eta$ and $\alpha$. -/)
  (latexEnv := "lemma")]
private theorem linear_error_le (hC : 1 ≤ C) (hβ : 0 ≤ β) (hα : 0 ≤ α) (hη : η ≤ C * (β * α))
    (hs : 64 * C ^ 4 * α ≤ 1) : C * (α ^ 3 + η) ≤ α ^ 2 / C / 64 + β / 64 := by
  have hC0 : 0 < C := by linarith
  have c2 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hC (by norm_num)
  have a2 : 64 * C ^ 2 * α ≤ 1 := le_trans (by gcongr) hs
  have e1 : C * α ^ 3 ≤ α ^ 2 / C / 64 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    calc C * α ^ 3 * (C * 64) = 64 * C ^ 2 * α * α ^ 2 := by ring
      _ ≤ 1 * α ^ 2 := by gcongr
      _ = _ := one_mul _
  have e2 : C * η ≤ β / 64 := by
    calc C * η ≤ C * (C * (β * α)) := by gcongr
      _ = 64 * C ^ 2 * α * (β / 64) := by ring
      _ ≤ 1 * (β / 64) := by gcongr
      _ = _ := one_mul _
  linarith

/-- Real and imaginary part of the leading order of the linear coefficient. -/
@[blueprint "lem:cubic-linear-parts"
  (title := /-- Real and imaginary part of the linear coefficient -/)
  (statement := /-- For real $\alpha,\beta,\sigma,\tau$ the number $w=\beta-2i\alpha\sigma+2\alpha^2\tau$ satisfies $|\beta+2\alpha^2\tau|\le|w|$ and $2|\alpha\sigma|\le|w|$. -/)
  (proof := /-- These are the real and the imaginary part of $w$. -/)
  (latexEnv := "lemma")]
private theorem linear_parts (β α σ ψ : ℝ) :
    |β + 2 * α ^ 2 * (ψ - σ ^ 2)| ≤ ‖(β - 2 * I * α * σ + 2 * α ^ 2 * (ψ - σ ^ 2) : ℂ)‖ ∧
      2 * |α * σ| ≤ ‖(β - 2 * I * α * σ + 2 * α ^ 2 * (ψ - σ ^ 2) : ℂ)‖ := by
  set w : ℂ := β - 2 * I * α * σ + 2 * α ^ 2 * (ψ - σ ^ 2) with hw
  have hre : w.re = β + 2 * α ^ 2 * (ψ - σ ^ 2) := by rw [hw]; simp [← ofReal_pow]
  have him : w.im = -(2 * (α * σ)) := by rw [hw]; simp [← ofReal_pow, mul_assoc]
  refine ⟨hre ▸ abs_re_le_norm w, ?_⟩
  have h2 := abs_im_le_norm w
  rwa [him, abs_neg, abs_mul, abs_two] at h2

/-- Lower bound of the leading order when `σ` is not small. -/
@[blueprint "lem:cubic-linear-lower-large"
  (title := /-- Linear coefficient for large sigma -/)
  (statement := /-- Let $C\ge1$, $\alpha\ge0$, $|\tau|\le2C^2$, $2C|\sigma|\ge1$ and $64C^4\alpha\le1$. Then $2\alpha^2|\tau|\le\frac18\alpha|\sigma|$ and $\alpha^2/C\le\frac18\alpha|\sigma|$. -/)
  (proof := /-- $\alpha^2\le2C\alpha\cdot\alpha|\sigma|$ and $\alpha$ is small. -/)
  (latexEnv := "lemma")]
private theorem sq_le_of_one_le (hC : 1 ≤ C) (hα : 0 ≤ α) {τ : ℝ} (hτ : |τ| ≤ 2 * C ^ 2)
    (hσ : 1 ≤ 2 * C * |σ|) (hs : 64 * C ^ 4 * α ≤ 1) :
    2 * α ^ 2 * |τ| ≤ α * |σ| / 8 ∧ α ^ 2 / C ≤ α * |σ| / 8 := by
  have hC0 : 0 < C := by linarith
  have a3 : 64 * C ^ 3 * α ≤ 1 :=
    le_trans (by gcongr; norm_num) hs
  constructor
  · calc _ ≤ 2 * α ^ 2 * (2 * C ^ 2) := by gcongr
      _ = α * (4 * C ^ 2 * α) * 1 := by ring
      _ ≤ α * (4 * C ^ 2 * α) * (2 * C * |σ|) := by gcongr
      _ = α * |σ| * (64 * C ^ 3 * α) / 8 := by ring
      _ ≤ α * |σ| * 1 / 8 := by gcongr
      _ = _ := by ring
  · rw [div_le_iff₀ hC0]
    calc α ^ 2 = α * α * 1 := by ring
      _ ≤ α * α * (2 * C * |σ|) := by gcongr
      _ = α * |σ| * C * (2 * α) := by ring
      _ ≤ α * |σ| * C * (1 / 8) := by
        gcongr
        nlinarith [one_le_pow₀ hC (n := 4)]
      _ = _ := by ring

/-- **Lower bound of the linear coefficient.** The three contributions `β`, `α |σ|` and `α²` do not
cancel. -/
@[blueprint "prop:cubic-linear-lower"
  (title := /-- Lower bound of the linear coefficient -/)
  (statement := /-- Let $C\ge1$, $\alpha,\beta\ge0$, $\eta\le C\beta\alpha$, $0\le\psi\le C$, $|\sigma|\le C$, $\psi+\sigma^2\ge C^{-1}$, and let $|\mu-(\beta-2i\alpha\sigma+2\alpha^2(\psi-\sigma^2))|\le C(\alpha^3+\eta)$. If $64C^4\alpha\le1$, then $\beta+\alpha|\sigma|+\alpha^2/C\le8|\mu|$. -/)
  (proof := /-- The error is at most $\frac1{64}(\alpha^2/C+\beta)$ by \cref{lem:cubic-linear-error}. If $4C\sigma^2\le1$, then $\psi-\sigma^2\ge\frac1{2C}$ by \cref{lem:cubic-tau-lower}, and the real part in \cref{lem:cubic-linear-parts} is at least $\beta+\alpha^2/C$. Otherwise $\alpha|\sigma|$ dominates $\alpha^2$ by \cref{lem:cubic-sigma-lower,lem:cubic-tau-bound,lem:cubic-linear-lower-large}. The imaginary part controls $\alpha|\sigma|$ in both cases. -/)
  (latexEnv := "proposition")]
theorem le_norm_linear_coeff (hC : 1 ≤ C) (hβ : 0 ≤ β) (hα : 0 ≤ α) (hη : η ≤ C * (β * α))
    (hψ0 : 0 ≤ ψ) (hψ : ψ ≤ C) (hσ : |σ| ≤ C) (hl : C⁻¹ ≤ ψ + σ ^ 2)
    (hμ : ‖μ - (β - 2 * I * α * σ + 2 * α ^ 2 * (ψ - σ ^ 2))‖ ≤ C * (α ^ 3 + η))
    (hs : 64 * C ^ 4 * α ≤ 1) : β + α * |σ| + α ^ 2 / C ≤ 8 * ‖μ‖ := by
  obtain ⟨h1, h2⟩ := linear_parts β α σ ψ
  have h3 := norm_sub_norm_le (β - 2 * I * α * σ + 2 * α ^ 2 * (ψ - σ ^ 2) : ℂ) μ
  rw [norm_sub_rev] at h3
  rw [abs_mul, abs_of_nonneg hα] at h2
  have err := linear_error_le hC hβ hα hη hs
  have p1 : 0 ≤ α * |σ| := by positivity
  have p2 : 0 ≤ α ^ 2 / C := by positivity
  have h4 := (le_abs_self _).trans h1
  rcases le_or_gt (4 * C * σ ^ 2) 1 with h | h
  · have h5 : 2 * α ^ 2 * (1 / (2 * C)) ≤ 2 * α ^ 2 * (ψ - σ ^ 2) := by
      gcongr; exact le_sub_sq hC hl h
    have e : 2 * α ^ 2 * (1 / (2 * C)) = α ^ 2 / C := by field_simp
    linarith
  · obtain ⟨q1, q2⟩ :=
      sq_le_of_one_le hC hα (abs_sub_sq_le hC hψ0 hψ hσ) (one_le_abs hC h) hs
    have h7 : -(2 * α ^ 2 * |ψ - σ ^ 2|) ≤ 2 * α ^ 2 * (ψ - σ ^ 2) := by
      rw [← mul_neg]; gcongr; exact neg_abs_le _
    linarith

/-- **Upper bound of the linear coefficient.** -/
@[blueprint "prop:cubic-linear-upper"
  (title := /-- Upper bound of the linear coefficient -/)
  (statement := /-- Let $C\ge1$, $\beta\ge0$, $0\le\alpha\le1$, $\eta\le C\beta\alpha$, $0\le\psi\le C$, $|\sigma|\le C$ and $|\mu-(\beta-2i\alpha\sigma+2\alpha^2(\psi-\sigma^2))|\le C(\alpha^3+\eta)$. Then $|\mu|\le5C^2(\beta+\alpha|\sigma|+\alpha^2)$. -/)
  (proof := /-- Use the triangle inequality, $|\psi-\sigma^2|\le2C^2$ from \cref{lem:cubic-tau-bound}, and $C\eta\le C^2\beta$. -/)
  (latexEnv := "proposition")]
theorem norm_linear_coeff_le (hC : 1 ≤ C) (hβ : 0 ≤ β) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hη : η ≤ C * (β * α)) (hψ0 : 0 ≤ ψ) (hψ : ψ ≤ C) (hσ : |σ| ≤ C)
    (hμ : ‖μ - (β - 2 * I * α * σ + 2 * α ^ 2 * (ψ - σ ^ 2))‖ ≤ C * (α ^ 3 + η)) :
    ‖μ‖ ≤ 5 * C ^ 2 * (β + α * |σ| + α ^ 2) := by
  have h1 := norm_sub_norm_le μ (β - 2 * I * α * σ + 2 * α ^ 2 * (ψ - σ ^ 2))
  have h2 : ‖(β - 2 * I * α * σ + 2 * α ^ 2 * (ψ - σ ^ 2) : ℂ)‖ ≤
      β + 2 * α * |σ| + 2 * α ^ 2 * |ψ - σ ^ 2| := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (le_of_eq ?_))
      (le_of_eq ?_))
    · simp [abs_of_nonneg hβ, abs_of_nonneg hα]
    · rw [← ofReal_pow, ← ofReal_pow, ← ofReal_sub, norm_mul, norm_mul, norm_real, norm_real]
      simp
  have h3 : 2 * α ^ 2 * |ψ - σ ^ 2| ≤ 2 * α ^ 2 * (2 * C ^ 2) := by
    gcongr; exact abs_sub_sq_le hC hψ0 hψ hσ
  have h4 : C * η ≤ C ^ 2 * β := by
    calc C * η ≤ C * (C * (β * 1)) := by gcongr; exact hη.trans (by gcongr)
      _ = _ := by ring
  have h5 : C * α ^ 3 ≤ C ^ 2 * α ^ 2 :=
    mul_le_mul (by nlinarith) (pow_le_pow_of_le_one hα hα1 (by norm_num)) (by positivity)
      (by positivity)
  have h6 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have p1 : 0 ≤ α * |σ| := by positivity
  nlinarith

/-- The quadratic coefficient is close to `σ + 3 i α (ψ - σ²)`; this gives its size from above. -/
@[blueprint "lem:cubic-quadratic-upper"
  (title := /-- Upper bound of the quadratic coefficient -/)
  (statement := /-- Let $C\ge1$, $0\le\beta\le1$, $0\le\alpha\le1$, $\eta\le C\beta\alpha$, $0\le\psi\le C$, $|\sigma|\le C$ and $|\mu-(\sigma+3i\alpha(\psi-\sigma^2))|\le C(\alpha^2+\eta)$. Then $|\mu-\sigma|\le8C^2\alpha$. -/)
  (proof := /-- Use the triangle inequality, \cref{lem:cubic-tau-bound}, and $C\eta\le C^2\alpha$. -/)
  (latexEnv := "lemma")]
private theorem norm_quadratic_sub_le (hC : 1 ≤ C) (hβ1 : β ≤ 1) (hα : 0 ≤ α)
    (hα1 : α ≤ 1) (hη : η ≤ C * (β * α)) (hψ0 : 0 ≤ ψ) (hψ : ψ ≤ C) (hσ : |σ| ≤ C)
    (hμ : ‖μ - (σ + 3 * I * α * (ψ - σ ^ 2))‖ ≤ C * (α ^ 2 + η)) :
    ‖μ - σ‖ ≤ 8 * C ^ 2 * α := by
  have h2 : ‖(3 * I * α * (ψ - σ ^ 2) : ℂ)‖ = 3 * α * |ψ - σ ^ 2| := by
    rw [← ofReal_pow, ← ofReal_sub, norm_mul, norm_real]
    simp [abs_of_nonneg hα]
  have h1 := norm_add_le (μ - (σ + 3 * I * α * (ψ - σ ^ 2))) (3 * I * α * (ψ - σ ^ 2))
  rw [show μ - (σ + 3 * I * α * (ψ - σ ^ 2)) + 3 * I * α * (ψ - σ ^ 2) = μ - σ by ring, h2] at h1
  have h3 : 3 * α * |ψ - σ ^ 2| ≤ 3 * α * (2 * C ^ 2) := by
    gcongr; exact abs_sub_sq_le hC hψ0 hψ hσ
  have h4 : C * η ≤ C ^ 2 * α := by
    calc C * η ≤ C * (C * (1 * α)) := by gcongr; exact hη.trans (by gcongr)
      _ = _ := by ring
  have h5 : C * α ^ 2 ≤ C ^ 2 * α := by
    calc C * α ^ 2 = C * 1 * (α * α) := by ring
      _ ≤ C * C * (1 * α) := by gcongr
      _ = _ := by ring
  linarith

/-- Lower bound of the quadratic coefficient when `σ` and `β` are small. -/
@[blueprint "lem:cubic-quadratic-lower"
  (title := /-- Lower bound of the quadratic coefficient of the cubic -/)
  (statement := /-- Let $C\ge1$, $\alpha\ge0$, $4C^2\alpha\le1$, $4C^3\beta\le1$, $\eta\le C\beta\alpha$, $\psi+\sigma^2\ge C^{-1}$, $4C\sigma^2\le1$ and $|\mu-(\sigma+3i\alpha(\psi-\sigma^2))|\le C(\alpha^2+\eta)$. Then $\alpha+|\sigma|\le4C|\mu|$. -/)
  (proof := /-- The real part $\sigma$ and the imaginary part, which is at least $\frac{3\alpha}{2C}$ by \cref{lem:cubic-tau-lower}, do not cancel, and the error is at most $\frac{\alpha}{2C}$. -/)
  (latexEnv := "lemma")]
private theorem le_norm_quadratic (hC : 1 ≤ C) (hα : 0 ≤ α) (hs : 4 * C ^ 2 * α ≤ 1)
    (hb : 4 * C ^ 3 * β ≤ 1) (hη : η ≤ C * (β * α)) (hl : C⁻¹ ≤ ψ + σ ^ 2)
    (h : 4 * C * σ ^ 2 ≤ 1)
    (hμ : ‖μ - (σ + 3 * I * α * (ψ - σ ^ 2))‖ ≤ C * (α ^ 2 + η)) :
    α + |σ| ≤ 4 * C * ‖μ‖ := by
  set w : ℂ := σ + 3 * I * α * (ψ - σ ^ 2) with hw
  have hre : w.re = σ := by rw [hw]; simp [← ofReal_pow]
  have him : w.im = 3 * α * (ψ - σ ^ 2) := by rw [hw]; simp [← ofReal_pow]
  have h1 := abs_re_le_norm w
  have h2 := (le_abs_self _).trans (abs_im_le_norm w)
  rw [hre] at h1
  rw [him] at h2
  have h3 := norm_sub_norm_le w μ
  rw [norm_sub_rev] at h3
  have hC0 : 0 < C := by linarith
  have h4 : 3 * α * 1 ≤ 2 * C * ‖w‖ := by
    calc 3 * α * 1 = 2 * C * (3 * α * (1 / (2 * C))) := by field_simp
      _ ≤ 2 * C * ‖w‖ := by
        gcongr; exact le_trans (by gcongr; exact le_sub_sq hC hl h) h2
  have h5 : 4 * C * (C * (α ^ 2 + η)) ≤ 2 * α := by
    calc 4 * C * (C * (α ^ 2 + η)) ≤ 4 * C * (C * (α ^ 2 + C * (β * α))) := by gcongr
      _ = 4 * C ^ 2 * α * α + 4 * C ^ 3 * β * α := by ring
      _ ≤ 1 * α + 1 * α := by gcongr
      _ = _ := by ring
  have h6 : |σ| ≤ C * ‖w‖ := h1.trans (le_mul_of_one_le_left (norm_nonneg _) hC)
  nlinarith

end Coefficients

/-! ### The normal form -/

/-- A vector whose length is at most `a + b` is a sum of vectors of length at most `a` and `b`. -/
@[blueprint "lem:cubic-split-error"
  (title := /-- Splitting an error -/)
  (statement := /-- If $e\in\mathbb C$, $a,b\ge0$ and $|e|\le a+b$, then $e=e_1+e_2$ with $|e_1|\le a$ and $|e_2|\le b$. -/)
  (proof := /-- Take $e_1=\frac a{a+b}e$ and $e_2=\frac b{a+b}e$. -/)
  (latexEnv := "lemma")]
private theorem exists_add_eq {e : ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ‖e‖ ≤ a + b) :
    ∃ e₁ e₂ : ℂ, e₁ + e₂ = e ∧ ‖e₁‖ ≤ a ∧ ‖e₂‖ ≤ b := by
  rcases (add_nonneg ha hb).eq_or_lt with h0 | h0
  · refine ⟨0, 0, ?_, by simpa, by simpa⟩
    rw [← h0, norm_le_zero_iff] at h
    simp [h]
  have key {c : ℝ} (hc : 0 ≤ c) : ‖((c / (a + b) : ℝ) : ℂ) * e‖ ≤ c := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ h0]
    gcongr
  refine ⟨_, _, ?_, key ha, key hb⟩
  rw [← add_mul, ← ofReal_add, ← add_div, div_self h0.ne', ofReal_one, one_mul]

/-- The error of fourth order is absorbed by the cubic term. -/
@[blueprint "lem:cubic-absorb-quartic"
  (title := /-- Absorbing the error of fourth order -/)
  (statement := /-- Let $|\mu_1\Theta-\mu_2\Theta^2-\mu_3\Theta^3-r|\le C(|\Theta|^4+E)$ with $C,E\ge0$. There is $q$ with $|q-\mu_3|\le C|\Theta|$ and $|q\Theta^3+\mu_2\Theta^2-\mu_1\Theta|\le|r|+CE$. -/)
  (proof := /-- Split the error by \cref{lem:cubic-split-error} into $e_1+e_2$ with $|e_1|\le C|\Theta|^4$ and $|e_2|\le CE$, and take $q=\mu_3+e_1\Theta^{-3}$. -/)
  (latexEnv := "lemma")]
private theorem exists_absorb {C E : ℝ} {μ₁ μ₂ μ₃ θ r : ℂ} (hC : 0 ≤ C) (hE : 0 ≤ E)
    (h : ‖μ₁ * θ - μ₂ * θ ^ 2 - μ₃ * θ ^ 3 - r‖ ≤ C * (‖θ‖ ^ 4 + E)) :
    ∃ q : ℂ, ‖q - μ₃‖ ≤ C * ‖θ‖ ∧ ‖q * θ ^ 3 + μ₂ * θ ^ 2 - μ₁ * θ‖ ≤ ‖r‖ + C * E := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · exact ⟨μ₃, by simp, by simpa using (by positivity : 0 ≤ ‖r‖ + C * E)⟩
  rw [mul_add] at h
  obtain ⟨e₁, e₂, he, h1, h2⟩ := exists_add_eq (by positivity) (by positivity) h
  refine ⟨μ₃ + e₁ / θ ^ 3, ?_, ?_⟩
  · have h3 : 0 < ‖θ‖ := norm_pos_iff.2 hθ
    rw [add_sub_cancel_left, norm_div, norm_pow, div_le_iff₀ (by positivity)]
    exact h1.trans_eq (by ring)
  · have e : (μ₃ + e₁ / θ ^ 3) * θ ^ 3 + μ₂ * θ ^ 2 - μ₁ * θ = -(r + e₂) := by
      field_simp
      linear_combination he
    rw [e, norm_neg]
    exact (norm_add_le _ _).trans (by gcongr)

/-- The part of the quadratic term that is moved into the linear term is small. -/
@[blueprint "lem:cubic-shift-small"
  (title := /-- Size of the shifted term -/)
  (statement := /-- Let $C\ge1$, $4C^3A\ge1$, $0\le B\le2C$, $|p|\le32C^3B$ and $10^4C^9|\Theta|\le1$. Then $32C^2|(B-p)\Theta|\le A$. -/)
  (proof := /-- $|B-p|\le33C^3B\le66C^4$, so the left side is at most $2112\,C^6|\Theta|\cdot4C^3A\le A$. -/)
  (latexEnv := "lemma")]
private theorem norm_shift_le {C A B : ℝ} {p θ : ℂ} (hC : 1 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hA3 : 1 ≤ 4 * C ^ 3 * A) (hB3 : B ≤ 2 * C) (hp : ‖p‖ ≤ 32 * C ^ 3 * B)
    (hθ : 10 ^ 4 * C ^ 9 * ‖θ‖ ≤ 1) : 32 * C ^ 2 * ‖(B - p) * θ‖ ≤ A := by
  have h1 : ‖(B : ℂ) - p‖ ≤ 66 * C ^ 4 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_real, Real.norm_of_nonneg hB]
    calc B + ‖p‖ ≤ C ^ 3 * B + 32 * C ^ 3 * B :=
          add_le_add (le_mul_of_one_le_left hB (one_le_pow₀ hC)) hp
      _ = 33 * C ^ 3 * B := by ring
      _ ≤ 33 * C ^ 3 * (2 * C) := by gcongr
      _ = _ := by ring
  rw [norm_mul]
  calc 32 * C ^ 2 * (‖(B : ℂ) - p‖ * ‖θ‖) ≤ 32 * C ^ 2 * (66 * C ^ 4 * ‖θ‖) := by gcongr
    _ ≤ 32 * C ^ 2 * (66 * C ^ 4 * ‖θ‖) * (4 * C ^ 3 * A) :=
      le_mul_of_one_le_right (by positivity) hA3
    _ = 0.8448 * (10 ^ 4 * C ^ 9 * ‖θ‖) * A := by ring
    _ ≤ 1 * 1 * A := by gcongr; norm_num
    _ = A := by ring

/-- The normal form when the leading coefficient is bounded below. -/
@[blueprint "lem:cubic-normal-form-divide"
  (title := /-- Normal form by division -/)
  (statement := /-- Let $C\ge1$, $\frac1{4C}\le|q|\le2C$ and $|q\Theta^3+\mu_2\Theta^2-\mu_1\Theta|\le C\delta$. Let $A,B\ge0$ satisfy $A\le8C|\mu_1|$, $|\mu_1|\le5C^2A$ and $|\mu_2|\le8C^2B$, and suppose that $B\le4C|\mu_2|$, or that $4C^3A\ge1$ and $B\le2C$. If $10^4C^9|\Theta|\le1$, there are $\pi_1,\pi_2$ such that, with $K=32C^3$, $A\le K|\pi_1|\le K^2A$, $B\le K|\pi_2|\le K^2B$ and $|\Theta^3+\pi_2\Theta^2+\pi_1\Theta|\le K\delta$. -/)
  (proof := /-- In the first case divide by $q$. In the second case take $\pi_2=B$ and $\pi_1=-\mu_1/q-(B-\mu_2/q)\Theta$. The new term in $\pi_1$ is small by \cref{lem:cubic-shift-small}. -/)
  (latexEnv := "lemma")]
private theorem exists_normalForm_of_le_norm {C A B δ : ℝ} {q μ₁ μ₂ θ : ℂ} (hC : 1 ≤ C)
    (hq1 : 1 ≤ 4 * C * ‖q‖) (hq2 : ‖q‖ ≤ 2 * C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (h : ‖q * θ ^ 3 + μ₂ * θ ^ 2 - μ₁ * θ‖ ≤ C * δ) (hA1 : A ≤ 8 * C * ‖μ₁‖)
    (hA2 : ‖μ₁‖ ≤ 5 * C ^ 2 * A) (hB2 : ‖μ₂‖ ≤ 8 * C ^ 2 * B)
    (hB1 : B ≤ 4 * C * ‖μ₂‖ ∨ 1 ≤ 4 * C ^ 3 * A ∧ B ≤ 2 * C) (hθ : 10 ^ 4 * C ^ 9 * ‖θ‖ ≤ 1) :
    ∃ p₁ p₂ : ℂ, (A ≤ 32 * C ^ 3 * ‖p₁‖ ∧ ‖p₁‖ ≤ 32 * C ^ 3 * A) ∧
      (B ≤ 32 * C ^ 3 * ‖p₂‖ ∧ ‖p₂‖ ≤ 32 * C ^ 3 * B) ∧
      ‖θ ^ 3 + p₂ * θ ^ 2 + p₁ * θ‖ ≤ 32 * C ^ 3 * δ := by
  have hC0 : 0 < C := by linarith
  have hq0 : q ≠ 0 := by rintro rfl; norm_num at hq1
  have c2 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
  have div1 (w : ℂ) : ‖w / q‖ ≤ 4 * C * ‖w‖ := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hq0)]
    nlinarith [mul_le_mul_of_nonneg_left hq1 (norm_nonneg w)]
  have div2 (w : ℂ) : ‖w‖ ≤ 2 * C * ‖w / q‖ := by
    calc ‖w‖ = ‖q‖ * ‖w / q‖ := by rw [← norm_mul, mul_div_cancel₀ _ hq0]
      _ ≤ _ := by gcongr
  have a1 : ‖μ₁ / q‖ ≤ 20 * C ^ 3 * A := (div1 _).trans <| by
    calc 4 * C * ‖μ₁‖ ≤ 4 * C * (5 * C ^ 2 * A) := by gcongr
      _ = _ := by ring
  have a2 : A ≤ 16 * C ^ 2 * ‖μ₁ / q‖ := hA1.trans <| by
    calc 8 * C * ‖μ₁‖ ≤ 8 * C * (2 * C * ‖μ₁ / q‖) := by gcongr; exact div2 _
      _ = _ := by ring
  have b1 : ‖μ₂ / q‖ ≤ 32 * C ^ 3 * B := (div1 _).trans <| by
    calc 4 * C * ‖μ₂‖ ≤ 4 * C * (8 * C ^ 2 * B) := by gcongr
      _ = _ := by ring
  have hr : ‖(q * θ ^ 3 + μ₂ * θ ^ 2 - μ₁ * θ) / q‖ ≤ 32 * C ^ 3 * δ := (div1 _).trans <| by
    calc 4 * C * ‖q * θ ^ 3 + μ₂ * θ ^ 2 - μ₁ * θ‖ ≤ 4 * C * (C * δ) := by gcongr
      _ = 4 * C ^ 2 * δ := by ring
      _ ≤ _ := by gcongr; norm_num
  rcases hB1 with hB1 | ⟨hA3, hB3⟩
  · refine ⟨-(μ₁ / q), μ₂ / q, ⟨?_, ?_⟩, ⟨?_, b1⟩, ?_⟩
    · rw [norm_neg]; exact a2.trans (by gcongr; norm_num)
    · rw [norm_neg]; exact a1.trans (by gcongr; norm_num)
    · calc B ≤ 4 * C * (2 * C * ‖μ₂ / q‖) := hB1.trans (by gcongr; exact div2 _)
        _ = 8 * C ^ 2 * ‖μ₂ / q‖ := by ring
        _ ≤ _ := by gcongr; norm_num
    · refine le_of_eq_of_le ?_ hr
      congr 1; field_simp; ring
  · have hs := norm_shift_le hC hA hB hA3 hB3 b1 hθ
    have hK : 1 ≤ 32 * C ^ 3 := by nlinarith [one_le_pow₀ hC (n := 3)]
    refine ⟨-(μ₁ / q) - (B - μ₂ / q) * θ, B, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · have h1 := norm_sub_norm_le (-(μ₁ / q)) ((B - μ₂ / q) * θ)
      rw [norm_neg] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 32 * C ^ 2)
      refine le_trans (by linarith) (mul_le_mul_of_nonneg_right
        (by gcongr : 32 * C ^ 2 ≤ 32 * C ^ 3) (norm_nonneg _))
    · have h1 := norm_sub_le (-(μ₁ / q)) ((B - μ₂ / q) * θ)
      rw [norm_neg] at h1
      have h2 : ‖(B - μ₂ / q) * θ‖ ≤ A := le_trans
        (le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [one_le_pow₀ hC (n := 2)])) hs
      have h3 : A ≤ C ^ 3 * A := le_mul_of_one_le_left hA (one_le_pow₀ hC)
      linarith
    · rw [norm_real, Real.norm_of_nonneg hB]; exact le_mul_of_one_le_left hB hK
    · rw [norm_real, Real.norm_of_nonneg hB]; exact le_mul_of_one_le_left hB hK
    · refine le_of_eq_of_le ?_ hr
      congr 1; field_simp; ring

/-- The normal form when the quadratic coefficient is bounded below. -/
@[blueprint "lem:cubic-normal-form-shift"
  (title := /-- Normal form by a shift -/)
  (statement := /-- Let $C\ge1$, $|q|\le2C^2+1$ and $|q\Theta^3+\mu_2\Theta^2-\mu_1\Theta|\le C\delta$. Let $0\le A\le8C|\mu_1|$, $|\mu_1|\le5C^2A$, $\alpha\ge0$, $2C|\sigma|\ge1$ and $|\mu_2-\sigma|\le8C^2\alpha$. If $10^4C^9\alpha\le1$ and $10^4C^9|\Theta|\le1$, there are $\pi_1,\pi_2$ such that, with $K=32C^3$ and $B=\alpha+|\sigma|$, $A\le K|\pi_1|\le K^2A$, $B\le K|\pi_2|\le K^2B$ and $|\Theta^3+\pi_2\Theta^2+\pi_1\Theta|\le K\delta$. -/)
  (proof := /-- Take $\pi_2=\mu_2+(q-1)\Theta$ and $\pi_1=-\mu_1$. Then $|\pi_2-\sigma|\le8C^2(\alpha+|\Theta|)\le\frac1{4C}\le\frac12|\sigma|$. -/)
  (latexEnv := "lemma")]
private theorem exists_normalForm_of_one_le {C A α σ δ : ℝ} {q μ₁ μ₂ θ : ℂ} (hC : 1 ≤ C)
    (hq2 : ‖q‖ ≤ 2 * C ^ 2 + 1) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (h : ‖q * θ ^ 3 + μ₂ * θ ^ 2 - μ₁ * θ‖ ≤ C * δ) (hA1 : A ≤ 8 * C * ‖μ₁‖)
    (hA2 : ‖μ₁‖ ≤ 5 * C ^ 2 * A) (hσ : 1 ≤ 2 * C * |σ|) (hμ : ‖μ₂ - σ‖ ≤ 8 * C ^ 2 * α)
    (hs : 10 ^ 4 * C ^ 9 * α ≤ 1) (hθ : 10 ^ 4 * C ^ 9 * ‖θ‖ ≤ 1) :
    ∃ p₁ p₂ : ℂ, (A ≤ 32 * C ^ 3 * ‖p₁‖ ∧ ‖p₁‖ ≤ 32 * C ^ 3 * A) ∧
      (α + |σ| ≤ 32 * C ^ 3 * ‖p₂‖ ∧ ‖p₂‖ ≤ 32 * C ^ 3 * (α + |σ|)) ∧
      ‖θ ^ 3 + p₂ * θ ^ 2 + p₁ * θ‖ ≤ 32 * C ^ 3 * δ := by
  have hC0 : 0 < C := by linarith
  have c0 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have c1 : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
  have c2 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
  have c3 : C ^ 3 ≤ C ^ 9 := pow_le_pow_right₀ hC (by norm_num)
  have small {y : ℝ} (hy : 0 ≤ y) (h1 : 10 ^ 4 * C ^ 9 * y ≤ 1) : 8 * C ^ 2 * y ≤ |σ| / 4 := by
    have h2 : 2 * C * (8 * C ^ 2 * y) ≤ 1 / 4 := by
      calc 2 * C * (8 * C ^ 2 * y) = 16 * C ^ 3 * y := by ring
        _ ≤ 16 * C ^ 9 * y := by gcongr
        _ = 16 / 10 ^ 4 * (10 ^ 4 * C ^ 9 * y) := by ring
        _ ≤ 16 / 10 ^ 4 * 1 := by gcongr
        _ ≤ _ := by norm_num
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * C)
    linarith
  have h1 : ‖(q - 1) * θ‖ ≤ 8 * C ^ 2 * ‖θ‖ := by
    rw [norm_mul]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]; linarith
  have h2 : ‖μ₂ + (q - 1) * θ - σ‖ ≤ |σ| / 2 := by
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    linarith [small hα hs, small (norm_nonneg θ) hθ]
  have h3 := norm_sub_norm_le (σ : ℂ) (μ₂ + (q - 1) * θ)
  have h4 := norm_sub_norm_le (μ₂ + (q - 1) * θ) (σ : ℂ)
  rw [norm_sub_rev] at h3
  rw [norm_real, Real.norm_eq_abs] at h3 h4
  have h5 : α ≤ |σ| := by
    refine le_trans ?_ ((small hα hs).trans (by linarith [abs_nonneg σ]))
    exact le_mul_of_one_le_left hα (by linarith)
  have hK : 4 ≤ 32 * C ^ 3 := by linarith
  refine ⟨-μ₁, μ₂ + (q - 1) * θ, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [norm_neg]; exact hA1.trans (by gcongr; norm_num)
  · rw [norm_neg]; exact hA2.trans (by gcongr; norm_num)
  · refine le_trans (b := 4 * ‖μ₂ + (q - 1) * θ‖) (by linarith) (by gcongr)
  · refine le_trans (b := 4 * (α + |σ|)) (by linarith [abs_nonneg σ]) (by gcongr)
  · rw [show θ ^ 3 + (μ₂ + (q - 1) * θ) * θ ^ 2 + -μ₁ * θ = q * θ ^ 3 + μ₂ * θ ^ 2 - μ₁ * θ by ring]
    exact h.trans (by gcongr; linarith)

/-- **Normal form of the cubic equation.** The constants `ε` and `K` depend only on `C`. The
coefficients `p₁` and `p₂` may depend on the solution `θ`, but their sizes are those of
`β + α |σ| + α²` and `α + |σ|`. Without the freedom to move a part of the quadratic term into the
linear term the lower bound of `p₂` can fail when `β` is of order one. -/
@[blueprint "thm:cubic-normal-form"
  (title := /-- Normal form of the cubic equation -/)
  (statement := /-- For every $C\ge1$ there are $\varepsilon>0$ and $K\ge1$ with the following property. Let $0\le\beta\le1$, $0\le\alpha\le\varepsilon$, $\eta\le C\beta\alpha$, $0\le\psi\le C$, $|\sigma|\le C$, $\psi+\sigma^2\ge C^{-1}$, put $\tau=\psi-\sigma^2$ and let \[|\mu_1-(\beta-2i\alpha\sigma+2\alpha^2\tau)|\le C(\alpha^3+\eta),\quad|\mu_2-(\sigma+3i\alpha\tau)|\le C(\alpha^2+\eta),\quad|\mu_3-\tau|\le C\alpha.\] If $|\Theta|\le\varepsilon$, $E\ge0$ and $|\mu_1\Theta-\mu_2\Theta^2-\mu_3\Theta^3-r|\le C(|\Theta|^4+E)$, there are $\pi_1,\pi_2\in\mathbb C$ with $|\Theta^3+\pi_2\Theta^2+\pi_1\Theta|\le K(|r|+E)$ and \[K^{-1}(\beta+\alpha|\sigma|+\alpha^2)\le|\pi_1|\le K(\beta+\alpha|\sigma|+\alpha^2),\qquad K^{-1}(\alpha+|\sigma|)\le|\pi_2|\le K(\alpha+|\sigma|).\] -/)
  (proof := /-- Take $\varepsilon^{-1}=10^4C^9$ and $K=32C^3$. Absorb the error of fourth order by \cref{lem:cubic-absorb-quartic}; the new leading coefficient $q$ satisfies $|q-\tau|\le2C\varepsilon$. The size of $\mu_1$ is given by \cref{prop:cubic-linear-lower,prop:cubic-linear-upper}, that of $\mu_2$ by \cref{lem:cubic-quadratic-upper}. If $4C\sigma^2>1$, use \cref{lem:cubic-sigma-lower,lem:cubic-tau-bound,lem:cubic-normal-form-shift}. Otherwise $\tau\ge\frac1{2C}$ by \cref{lem:cubic-tau-lower}, so $|q|\ge\frac1{4C}$, and \cref{lem:cubic-normal-form-divide} applies: its first case if $4C^3\beta\le1$, by \cref{lem:cubic-quadratic-lower}, and its second case otherwise. -/)
  (latexEnv := "theorem")]
theorem exists_forall_exists_normalForm {C : ℝ} (hC : 1 ≤ C) :
    ∃ ε K : ℝ, 0 < ε ∧ 1 ≤ K ∧ ∀ {β α η σ ψ E : ℝ} {μ₁ μ₂ μ₃ θ r : ℂ},
      0 ≤ β → β ≤ 1 → 0 ≤ α → α ≤ ε → η ≤ C * (β * α) → 0 ≤ ψ → ψ ≤ C → |σ| ≤ C →
      C⁻¹ ≤ ψ + σ ^ 2 →
      ‖μ₁ - (β - 2 * I * α * σ + 2 * α ^ 2 * (ψ - σ ^ 2))‖ ≤ C * (α ^ 3 + η) →
      ‖μ₂ - (σ + 3 * I * α * (ψ - σ ^ 2))‖ ≤ C * (α ^ 2 + η) →
      ‖μ₃ - (ψ - σ ^ 2)‖ ≤ C * α → ‖θ‖ ≤ ε → 0 ≤ E →
      ‖μ₁ * θ - μ₂ * θ ^ 2 - μ₃ * θ ^ 3 - r‖ ≤ C * (‖θ‖ ^ 4 + E) →
      ∃ p₁ p₂ : ℂ,
        (β + α * |σ| + α ^ 2 ≤ K * ‖p₁‖ ∧ ‖p₁‖ ≤ K * (β + α * |σ| + α ^ 2)) ∧
        (α + |σ| ≤ K * ‖p₂‖ ∧ ‖p₂‖ ≤ K * (α + |σ|)) ∧
        ‖θ ^ 3 + p₂ * θ ^ 2 + p₁ * θ‖ ≤ K * (‖r‖ + E) := by
  have hC0 : 0 < C := by linarith
  have c1 {n : ℕ} : 1 ≤ C ^ n := one_le_pow₀ hC
  refine ⟨(10 ^ 4 * C ^ 9)⁻¹, 32 * C ^ 3, by positivity, by linarith [c1 (n := 3)], ?_⟩
  intro β α η σ ψ E μ₁ μ₂ μ₃ θ r hβ hβ1 hα hαε hη hψ0 hψ hσ hl h1 h2 h3 hθ hE h
  have toS {y : ℝ} (hy : y ≤ (10 ^ 4 * C ^ 9)⁻¹) : 10 ^ 4 * C ^ 9 * y ≤ 1 := by
    rwa [← le_inv_mul_iff₀ (by positivity), mul_one]
  have weak {y c : ℝ} {n : ℕ} (hn : n ≤ 9) (hy : 0 ≤ y) (hc : c ≤ 10 ^ 4)
      (h : 10 ^ 4 * C ^ 9 * y ≤ 1) : c * C ^ n * y ≤ 1 := le_trans (by gcongr) h
  have hs := toS hαε
  have hs' := toS hθ
  have hα1 : α ≤ 1 := by simpa using weak (n := 0) (c := 1) (by norm_num) hα (by norm_num) hs
  have s4 : 64 * C ^ 4 * α ≤ 1 := weak (by norm_num) hα (by norm_num) hs
  have hA1 : β + α * |σ| + α ^ 2 ≤ 8 * C * ‖μ₁‖ := by
    have := le_norm_linear_coeff hC hβ hα hη hψ0 hψ hσ hl h1 s4
    have e : C * (α ^ 2 / C) = α ^ 2 := by field_simp
    have p1 : 0 ≤ α * |σ| := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hC0.le]
  have hA2 := norm_linear_coeff_le hC hβ hα hα1 hη hψ0 hψ hσ h1
  have hB2 := norm_quadratic_sub_le hC hβ1 hα hα1 hη hψ0 hψ hσ h2
  have hA : 0 ≤ β + α * |σ| + α ^ 2 := by positivity
  obtain ⟨q, hq, hq'⟩ := exists_absorb hC0.le hE h
  replace hq' : ‖q * θ ^ 3 + μ₂ * θ ^ 2 - μ₁ * θ‖ ≤ C * (‖r‖ + E) := hq'.trans <| by
    nlinarith [norm_nonneg r]
  have hqτ : ‖q - (ψ - σ ^ 2 : ℝ)‖ ≤ 1 / (4 * C) := by
    have e := norm_sub_le_norm_sub_add_norm_sub q μ₃ ((ψ - σ ^ 2 : ℝ) : ℂ)
    push_cast at e ⊢
    rw [le_div_iff₀ (by positivity)]
    have w1 : 8 * C ^ 2 * α ≤ 1 := weak (by norm_num) hα (by norm_num) hs
    have w2 : 8 * C ^ 2 * ‖θ‖ ≤ 1 := weak (by norm_num) (norm_nonneg _) (by norm_num) hs'
    nlinarith [mul_le_mul_of_nonneg_right (e.trans (add_le_add hq h3))
      (by positivity : 0 ≤ 4 * C)]
  have hq4 : 1 / (4 * C) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have t1 := norm_sub_norm_le q ((ψ - σ ^ 2 : ℝ) : ℂ)
  have t2 := norm_sub_norm_le ((ψ - σ ^ 2 : ℝ) : ℂ) q
  rw [norm_sub_rev] at t2
  rw [norm_real, Real.norm_eq_abs] at t1 t2
  have hδ : 0 ≤ ‖r‖ + E := by positivity
  rcases le_or_gt (4 * C * σ ^ 2) 1 with hc | hc
  · have hτ := le_sub_sq hC hl hc
    have hτ' : |ψ - σ ^ 2| ≤ C := by
      rw [abs_of_nonneg (le_trans (by positivity) hτ)]; linarith [sq_nonneg σ]
    have e : 1 / (2 * C) = 2 * (1 / (4 * C)) := by field_simp; norm_num
    refine exists_normalForm_of_le_norm hC ?_ (by linarith) hA (by positivity) hδ hq' hA1 hA2
      ?_ ?_ hs'
    · have : 1 / (4 * C) ≤ ‖q‖ := by linarith [le_abs_self (ψ - σ ^ 2)]
      rwa [div_le_iff₀' (by positivity)] at this
    · have := norm_sub_norm_le μ₂ (σ : ℂ)
      rw [norm_real, Real.norm_eq_abs] at this
      nlinarith [abs_nonneg σ, c1 (n := 2)]
    · rcases le_or_gt (4 * C ^ 3 * β) 1 with hb | hb
      · exact .inl (le_norm_quadratic hC hα (weak (by norm_num) hα (by norm_num) hs) hb hη hl hc h2)
      · refine .inr ⟨hb.le.trans ?_, by linarith⟩
        gcongr
        have : 0 ≤ α * |σ| := by positivity
        linarith [sq_nonneg α]
  · exact exists_normalForm_of_one_le hC (by linarith [abs_sub_sq_le hC hψ0 hψ hσ]) hA hδ hα hq'
      hA1 hA2 (one_le_abs hC hc) hB2 hs hs'

/-! ### Regimes in terms of the size of the coefficients -/

/-- **Bounds in the three regimes, with coefficients of known size.** Let `‖p₁‖` and `‖p₂‖` be
comparable to `A` and `B` with constant `K`. If one of the terms `‖θ‖³`, `B ‖θ‖²`, `A ‖θ‖` dominates
the other two by a factor that depends only on `K`, then all three are bounded by the error. -/
@[blueprint "prop:cubic-regime-size"
  (title := /-- Regimes for coefficients of known size -/)
  (statement := /-- Let $K\ge1$, $A,B\ge0$, $A\le K|\pi_1|\le K^2A$, $B\le K|\pi_2|\le K^2B$ and $|\Theta^3+\pi_2\Theta^2+\pi_1\Theta|\le K\delta$. Suppose that $3K^2B|\Theta|\le A$ and $3K|\Theta|^2\le A$, or $3K^2A\le B|\Theta|$ and $3K|\Theta|\le B$, or $3KA\le|\Theta|^2$ and $3KB\le|\Theta|$. Then $|\Theta|^3+B|\Theta|^2+A|\Theta|\le5K^2\delta$. -/)
  (proof := /-- These are the regimes of \cref{prop:cubic-linear-regime,prop:cubic-quadratic-regime,prop:cubic-cubic-regime}, so $|\Theta|^3+|\pi_2||\Theta|^2+|\pi_1||\Theta|\le5K\delta$. -/)
  (latexEnv := "proposition")]
theorem sum_le_of_regime {K A B δ : ℝ} {p₁ p₂ θ : ℂ} (hK : 1 ≤ K)
    (h₁ : A ≤ K * ‖p₁‖ ∧ ‖p₁‖ ≤ K * A) (h₂ : B ≤ K * ‖p₂‖ ∧ ‖p₂‖ ≤ K * B)
    (h : ‖θ ^ 3 + p₂ * θ ^ 2 + p₁ * θ‖ ≤ K * δ)
    (hr : (3 * K ^ 2 * B * ‖θ‖ ≤ A ∧ 3 * K * ‖θ‖ ^ 2 ≤ A) ∨
      (3 * K ^ 2 * A ≤ B * ‖θ‖ ∧ 3 * K * ‖θ‖ ≤ B) ∨
      (3 * K * A ≤ ‖θ‖ ^ 2 ∧ 3 * K * B ≤ ‖θ‖)) :
    ‖θ‖ ^ 3 + B * ‖θ‖ ^ 2 + A * ‖θ‖ ≤ 5 * K ^ 2 * δ := by
  have hK0 : 0 < K := by linarith
  have h0 := norm_nonneg θ
  replace h : ‖(1 : ℂ) * θ ^ 3 + p₂ * θ ^ 2 + p₁ * θ‖ ≤ K * δ := by rwa [one_mul]
  have cancel {x y : ℝ} (hxy : K * x ≤ K * y) : x ≤ y := le_of_mul_le_mul_left hxy hK0
  have hsum : ‖θ‖ ^ 3 + ‖p₂‖ * ‖θ‖ ^ 2 + ‖p₁‖ * ‖θ‖ ≤ 5 * (K * δ) := by
    rw [← one_mul (‖θ‖ ^ 3), ← norm_one (α := ℂ)]
    rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
    · refine sum_norm_le_of_linear_dominates h (cancel ?_) (cancel ?_)
      · calc K * (3 * (‖p₂‖ * ‖θ‖)) ≤ K * (3 * (K * B * ‖θ‖)) := by gcongr; exact h₂.2
          _ = 3 * K ^ 2 * B * ‖θ‖ := by ring
          _ ≤ _ := r1.trans h₁.1
      · rw [norm_one]; linarith [h₁.1]
    · refine sum_norm_le_of_quadratic_dominates h (cancel ?_) (cancel ?_)
      · calc K * (3 * ‖p₁‖) ≤ K * (3 * (K * A)) := by gcongr; exact h₁.2
          _ = 3 * K ^ 2 * A := by ring
          _ ≤ B * ‖θ‖ := r1
          _ ≤ K * ‖p₂‖ * ‖θ‖ := by gcongr; exact h₂.1
          _ = _ := by ring
      · rw [norm_one]; linarith [h₂.1]
    · refine sum_norm_le_of_cubic_dominates h ?_ ?_ <;> rw [norm_one] <;> linarith [h₁.2, h₂.2]
  have e1 := mul_le_mul_of_nonneg_right h₁.1 h0
  have e2 := mul_le_mul_of_nonneg_right h₂.1 (sq_nonneg ‖θ‖)
  have e3 := mul_le_mul_of_nonneg_right hK (pow_nonneg h0 3)
  linarith [mul_le_mul_of_nonneg_left hsum hK0.le]

/-- **A forbidden band for coefficients of known size.** If one of the three terms dominates for all
`‖θ‖` in `[l, u]`, and `‖θ‖` lies in this interval, then the three terms at `l` are bounded by the
error. -/
@[blueprint "prop:cubic-band-size"
  (title := /-- Forbidden band for coefficients of known size -/)
  (statement := /-- Let $K\ge1$, $A,B\ge0$, $A\le K|\pi_1|\le K^2A$, $B\le K|\pi_2|\le K^2B$, $|\Theta^3+\pi_2\Theta^2+\pi_1\Theta|\le K\delta$ and $0\le l\le|\Theta|\le u$. With $K'=5K^2$ suppose that $K'Bu\le A$ and $K'u^2\le A$, or $K'A\le Bl$ and $K'u\le B$, or $K'A\le l^2$ and $K'B\le l$. Then $l^3+Bl^2+Al\le K'\delta$. -/)
  (proof := /-- The regimes hold at $|\Theta|$ by monotonicity, so \cref{prop:cubic-regime-size} applies, and the sum of the three terms is increasing. -/)
  (latexEnv := "proposition")]
theorem sum_le_of_mem_Icc {K A B δ l u : ℝ} {p₁ p₂ θ : ℂ} (hK : 1 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hl : 0 ≤ l) (h₁ : A ≤ K * ‖p₁‖ ∧ ‖p₁‖ ≤ K * A) (h₂ : B ≤ K * ‖p₂‖ ∧ ‖p₂‖ ≤ K * B)
    (h : ‖θ ^ 3 + p₂ * θ ^ 2 + p₁ * θ‖ ≤ K * δ) (hθ : ‖θ‖ ∈ Set.Icc l u)
    (hr : (5 * K ^ 2 * (B * u) ≤ A ∧ 5 * K ^ 2 * u ^ 2 ≤ A) ∨
      (5 * K ^ 2 * A ≤ B * l ∧ 5 * K ^ 2 * u ≤ B) ∨ (5 * K ^ 2 * A ≤ l ^ 2 ∧ 5 * K ^ 2 * B ≤ l)) :
    l ^ 3 + B * l ^ 2 + A * l ≤ 5 * K ^ 2 * δ := by
  obtain ⟨hθl, hθu⟩ := hθ
  have hK0 : 0 < K := by linarith
  have k1 : 3 * K ^ 2 ≤ 5 * K ^ 2 := by gcongr; norm_num
  have k2 : 3 * K ≤ 5 * K ^ 2 := by nlinarith
  refine le_trans (by gcongr) (sum_le_of_regime hK h₁ h₂ h ?_)
  rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
  · exact .inl ⟨le_trans (by rw [mul_assoc]; gcongr) r1, le_trans (by gcongr) r2⟩
  · exact .inr (.inl ⟨le_trans (by gcongr) (r1.trans (by gcongr)), le_trans (by gcongr) r2⟩)
  · exact .inr (.inr ⟨le_trans (by gcongr) (r1.trans (by gcongr)),
      le_trans (by gcongr) (r2.trans hθl)⟩)

end CubicEquation

end

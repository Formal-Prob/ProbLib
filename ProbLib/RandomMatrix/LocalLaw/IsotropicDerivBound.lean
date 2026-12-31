/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module


public import Mathlib.Analysis.Complex.Order

import Architect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The size of the second derivatives in the isotropic local law

The isotropic local law is proved by an integration by parts in the entries of the random matrix.
Its error contains the second derivatives of a test function in one entry pair `(a, c)`. This file
defines their size `isotropicDerivBound` in terms of the numbers `φ a`, `φ c`, where `φ i` is the
size of the Green function between the index `i` and the two directions, and sums it over all pairs.
The terms with `φ a ^ 3` and `φ a ^ 5` have small factors `θ` and `θ ^ 3`. Without them the sum
would be too large.

## Main statements

* `RandomMatrix.isotropicDerivBound_perturbed_le`: the size after a small change of the entry.
* `RandomMatrix.sum_sum_norm_mul_isotropicDerivBound_le`: the sum over all entry pairs.
-/

@[expose] public section

namespace RandomMatrix

/-! ### Two inequalities for a change of size `θ` -/

/-- The mixed terms that appear in the second derivative when `f` and `g` are changed by small
multiples of each other. There is no term `f ^ 5`, `θ * f ^ 5` or `θ ^ 2 * f ^ 5`. -/
@[blueprint "lem:iso-mixed-terms"
  (title := /-- Mixed terms in the third bracket -/)
  (statement := /-- If $f,g\ge0$ and $0\le\theta\le1$, then $(f+\theta g)^2(g+\theta f)^3\le32(f^2g^3+\theta^2g^5+\theta^3f^5)$. -/)
  (proof := /-- If $\theta f\le g$, the left-hand side is at most $(2g)^3\cdot2(f^2+\theta^2g^2)$. If $g\le\theta f$, then $\theta g\le f$, and it is at most $(2f)^2(2\theta f)^3$. -/)
  (latexEnv := "lemma")]
private theorem sq_mul_cube_le {f g θ : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (f + θ * g) ^ 2 * (g + θ * f) ^ 3 ≤
      32 * (f ^ 2 * g ^ 3 + θ ^ 2 * g ^ 5 + θ ^ 3 * f ^ 5) := by
  have p1 : 0 ≤ f ^ 2 * g ^ 3 := by positivity
  have p2 : 0 ≤ θ ^ 2 * g ^ 5 := by positivity
  have p3 : 0 ≤ θ ^ 3 * f ^ 5 := by positivity
  rcases le_total (θ * f) g with h | h
  · calc _ ≤ (2 * (f ^ 2 + (θ * g) ^ 2)) * (2 * g) ^ 3 := by
          refine mul_le_mul (by nlinarith [sq_nonneg (f - θ * g)])
            (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by positivity) (by positivity)
      _ = 16 * (f ^ 2 * g ^ 3 + θ ^ 2 * g ^ 5) := by ring
      _ ≤ _ := by linarith
  · have h1 : θ * g ≤ f := (mul_le_of_le_one_left hg hθ1).trans
      (h.trans (mul_le_of_le_one_left hf hθ1))
    calc _ ≤ (2 * f) ^ 2 * (2 * (θ * f)) ^ 3 := by gcongr <;> linarith
      _ = 32 * (θ ^ 3 * f ^ 5) := by ring
      _ ≤ _ := by linarith

@[blueprint "lem:iso-mixed-terms-square"
  (title := /-- Mixed terms in the second bracket -/)
  (statement := /-- If $f,g\ge0$ and $0\le\theta\le1$, then $(g+\theta f)(f+g)^2\le3(f^2g+fg^2+g^3+\theta f^3)$. -/)
  (proof := /-- Expand the product and use $\theta\le1$ for the terms that contain $g$. -/)
  (latexEnv := "lemma")]
private theorem mul_sq_le {f g θ : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (g + θ * f) * (f + g) ^ 2 ≤ 3 * (f ^ 2 * g + f * g ^ 2 + g ^ 3 + θ * f ^ 3) := by
  have p1 : 0 ≤ f ^ 2 * g := by positivity
  have p2 : 0 ≤ f * g ^ 2 := by positivity
  have p3 : 0 ≤ g ^ 3 := by positivity
  have p4 : 0 ≤ θ * f ^ 3 := by positivity
  have q1 := mul_le_mul_of_nonneg_right hθ1 p1
  have q2 := mul_le_mul_of_nonneg_right hθ1 p2
  nlinarith

/-- The bound for the second derivative in one entry pair `(a, c)`, for `f` and `g` the sizes of
the Green function between the two directions and the indices `a` and `c`. -/
@[blueprint "def:iso-deriv-bound"
  (title := /-- Size of the second derivative in one entry pair -/)
  (statement := /-- For $k\in\mathbb N$ and $X,\theta,R,f,g\in\mathbb R$ let $\beta_k(X,\theta,R;f,g)=(2k+1)^2R^{2k+1}\Big(X^2(f+g)+\frac XR(f^2g+fg^2+g^3+\theta f^3)+\frac1{R^2}(f^2g^3+\theta^2g^5+\theta^3f^5)\Big)$. -/)]
noncomputable def isotropicDerivBound (k : ℕ) (X θ R f g : ℝ) : ℝ :=
  (2 * k + 1) ^ 2 * R ^ (2 * k + 1) *
    (X ^ 2 * (f + g) + X * (f ^ 2 * g + f * g ^ 2 + g ^ 3 + θ * f ^ 3) / R +
      (f ^ 2 * g ^ 3 + θ ^ 2 * g ^ 5 + θ ^ 3 * f ^ 5) / R ^ 2)

/-- The bound for the second derivative is a continuous function of bounded quantities. -/
-- leanbrowse: supporting = boundedness of the size of the second derivative
@[blueprint "lem:iso-deriv-bound-mono"
  (title := /-- Boundedness of the size of the second derivative -/)
  (statement := /-- Let $X,\theta\ge0$, $0<\chi\le R\le R^\prime$ and $0\le f,g\le F$. Then $\beta_k(X,\theta,R;f,g)\le(1+R^\prime/\chi)^2\beta_k(X,\theta,R^\prime;F,F)$ for the function $\beta$ of \cref{def:iso-deriv-bound}. -/)
  (proof := /-- Every term of \cref{def:iso-deriv-bound} is increasing in $f$ and $g$. The factors $1/R$ and $1/R^2$ are at most $\frac{R^\prime}{\chi}\frac1{R^\prime}$ and $\frac{R^{\prime2}}{\chi^2}\frac1{R^{\prime2}}$. -/)
  (latexEnv := "lemma")]
theorem isotropicDerivBound_le {k : ℕ} {X θ R R' χ f g F : ℝ} (hX : 0 ≤ X) (hθ : 0 ≤ θ)
    (hχ : 0 < χ) (hR : χ ≤ R) (hR' : R ≤ R') (hf : 0 ≤ f) (hg : 0 ≤ g) (hfF : f ≤ F)
    (hgF : g ≤ F) : isotropicDerivBound k X θ R f g ≤ isotropicDerivBound k X θ R' F F *
      (1 + R' / χ) ^ 2 := by
  have hR0 : 0 < R := hχ.trans_le hR
  have hR0' : 0 < R' := hR0.trans_le hR'
  have hF : 0 ≤ F := hf.trans hfF
  have hρ : 0 ≤ R' / χ := by positivity
  have hinv : 1 / R ≤ R' / χ / R' := by
    rw [div_div, mul_comm χ, ← div_div, div_self hR0'.ne']
    exact one_div_le_one_div_of_le hχ hR
  have h2 : X * (f ^ 2 * g + f * g ^ 2 + g ^ 3 + θ * f ^ 3) / R ≤
      X * (F ^ 2 * F + F * F ^ 2 + F ^ 3 + θ * F ^ 3) / R' * (R' / χ) := by
    calc _ = X * (f ^ 2 * g + f * g ^ 2 + g ^ 3 + θ * f ^ 3) * (1 / R) := by ring
      _ ≤ X * (F ^ 2 * F + F * F ^ 2 + F ^ 3 + θ * F ^ 3) * (R' / χ / R') := by gcongr
      _ = _ := by ring
  have h3 : (f ^ 2 * g ^ 3 + θ ^ 2 * g ^ 5 + θ ^ 3 * f ^ 5) / R ^ 2 ≤
      (F ^ 2 * F ^ 3 + θ ^ 2 * F ^ 5 + θ ^ 3 * F ^ 5) / R' ^ 2 * (R' / χ) ^ 2 := by
    calc _ = (f ^ 2 * g ^ 3 + θ ^ 2 * g ^ 5 + θ ^ 3 * f ^ 5) * (1 / R) ^ 2 := by
          rw [one_div, inv_pow, div_eq_mul_inv]
      _ ≤ (F ^ 2 * F ^ 3 + θ ^ 2 * F ^ 5 + θ ^ 3 * F ^ 5) * (R' / χ / R') ^ 2 := by gcongr
      _ = _ := by ring
  have h1 : X ^ 2 * (f + g) ≤ X ^ 2 * (F + F) := by gcongr
  have k1 : 0 ≤ X ^ 2 * (F + F) := by positivity
  have k2 : 0 ≤ X * (F ^ 2 * F + F * F ^ 2 + F ^ 3 + θ * F ^ 3) / R' := by positivity
  have k3 : 0 ≤ (F ^ 2 * F ^ 3 + θ ^ 2 * F ^ 5 + θ ^ 3 * F ^ 5) / R' ^ 2 := by positivity
  rw [isotropicDerivBound, isotropicDerivBound, mul_assoc _ _ ((1 + R' / χ) ^ 2)]
  refine mul_le_mul (by gcongr) ((add_le_add (add_le_add h1 h2) h3).trans ?_) (by positivity)
    (by positivity)
  generalize R' / χ = ρ at *
  nlinarith [mul_nonneg k1 hρ, mul_nonneg k2 hρ, mul_nonneg k3 hρ, mul_nonneg k1 (sq_nonneg ρ),
    mul_nonneg k2 (sq_nonneg ρ)]

/-- Replacing `f`, `g` and `X` by the bounds for a change of size `θ`. -/
-- leanbrowse: supporting = the size of the second derivative after a small change
@[blueprint "lem:iso-deriv-bound-perturbed"
  (title := /-- The size of the second derivative after a small change -/)
  (statement := /-- Let $X\ge0$, $R>0$, $f,g,f^\prime,g^\prime\ge0$, $0\le\theta\le1$, $f^\prime\le2(f+\theta g)$ and $g^\prime\le2(g+\theta f)$. Then $8(2k+1)^2R^{2k+1}\big((2X)^2(f^\prime+g^\prime)+\frac{2X}Rg^\prime(f^\prime+g^\prime)^2+\frac1{R^2}f^{\prime2}g^{\prime3}\big)\le8192\,\beta_k(X,\theta,R;f,g)$ with \cref{def:iso-deriv-bound}. -/)
  (proof := /-- Insert the bounds for $f^\prime$ and $g^\prime$, and apply \cref{lem:iso-mixed-terms,lem:iso-mixed-terms-square}. -/)
  (latexEnv := "lemma")]
theorem isotropicDerivBound_perturbed_le {k : ℕ} {X θ R f g f' g' : ℝ} (hX : 0 ≤ X) (hR : 0 < R)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hf0 : 0 ≤ f') (hg0 : 0 ≤ g')
    (hf' : f' ≤ 2 * (f + θ * g)) (hg' : g' ≤ 2 * (g + θ * f)) :
    8 * (2 * k + 1) ^ 2 * R ^ (2 * k + 1) *
        ((2 * X) ^ 2 * (f' + g') + 2 * X * (g' * (f' + g') ^ 2) / R + f' ^ 2 * g' ^ 3 / R ^ 2) ≤
      8192 * isotropicDerivBound k X θ R f g := by
  have h1 : f' + g' ≤ 4 * (f + g) := by nlinarith
  have h2 : g' * (f' + g') ^ 2 ≤ 96 * (f ^ 2 * g + f * g ^ 2 + g ^ 3 + θ * f ^ 3) := by
    calc _ ≤ 2 * (g + θ * f) * (4 * (f + g)) ^ 2 := by gcongr
      _ = 32 * ((g + θ * f) * (f + g) ^ 2) := by ring
      _ ≤ _ := by linarith [mul_sq_le hf hg hθ hθ1]
  have h3 : f' ^ 2 * g' ^ 3 ≤ 1024 * (f ^ 2 * g ^ 3 + θ ^ 2 * g ^ 5 + θ ^ 3 * f ^ 5) := by
    calc _ ≤ (2 * (f + θ * g)) ^ 2 * (2 * (g + θ * f)) ^ 3 := by gcongr
      _ = 32 * ((f + θ * g) ^ 2 * (g + θ * f) ^ 3) := by ring
      _ ≤ _ := by linarith [sq_mul_cube_le hf hg hθ hθ1]
  have k1 : (2 * X) ^ 2 * (f' + g') ≤ 1024 * (X ^ 2 * (f + g)) := by
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg X)
    have : 0 ≤ X ^ 2 * (f + g) := by positivity
    linarith
  have k2 : 2 * X * (g' * (f' + g') ^ 2) / R ≤
      1024 * (X * (f ^ 2 * g + f * g ^ 2 + g ^ 3 + θ * f ^ 3) / R) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hR.le
    have := mul_le_mul_of_nonneg_left h2 hX
    have : 0 ≤ X * (f ^ 2 * g + f * g ^ 2 + g ^ 3 + θ * f ^ 3) := by positivity
    linarith
  have k3 := div_le_div_of_nonneg_right h3 (sq_nonneg R)
  rw [mul_div_assoc (1024 : ℝ)] at k3
  calc _ ≤ 8 * (2 * k + 1) ^ 2 * R ^ (2 * k + 1) * (1024 * (X ^ 2 * (f + g)) +
        1024 * (X * (f ^ 2 * g + f * g ^ 2 + g ^ 3 + θ * f ^ 3) / R) +
        1024 * ((f ^ 2 * g ^ 3 + θ ^ 2 * g ^ 5 + θ ^ 3 * f ^ 5) / R ^ 2)) := by gcongr
    _ = _ := by rw [isotropicDerivBound]; ring

/-! ### Summation over all entries -/

section Sum

variable {n : Type*} [Fintype n] {w : n → ℂ} {φ : n → ℝ} {X ψ : ℝ}

/-- Cauchy–Schwarz bounds for the sums over one index. -/
@[blueprint "lem:iso-one-index-sums"
  (title := /-- Sums over one index -/)
  (statement := /-- Let $\sum_a|w_a|^2\le1$, $0\le\varphi_a\le2X$, $\psi\ge0$ and $\sum_a\varphi_a^2\le N\psi^2$. Then $\sum_a|w_a|\le\sqrt N$, $\sum_a|w_a|\varphi_a^{i+1}\le(2X)^i\sqrt N\psi$, $\sum_c\varphi_c\le N\psi$ and $\sum_c\varphi_c^{i+2}\le(2X)^iN\psi^2$ for $i\ge0$. -/)
  (proof := /-- Cauchy--Schwarz for the powers $0$ and $1$, and $\varphi_a\le2X$ for the others. -/)
  (latexEnv := "lemma")]
private theorem sum_mul_pow_le (hX : 0 ≤ X) (hw : ∑ a, ‖w a‖ ^ 2 ≤ 1) (hφ0 : ∀ a, 0 ≤ φ a)
    (hφX : ∀ a, φ a ≤ 2 * X) (hψ : 0 ≤ ψ) (hφ : ∑ a, φ a ^ 2 ≤ Fintype.card n * ψ ^ 2) :
    (∑ a, ‖w a‖ * φ a ^ 0 ≤ √(Fintype.card n)) ∧
      (∀ i, ∑ a, ‖w a‖ * φ a ^ (i + 1) ≤ (2 * X) ^ i * (√(Fintype.card n) * ψ)) ∧
      (∑ c, φ c ^ 1 ≤ Fintype.card n * ψ) ∧
      ∀ i, ∑ c, φ c ^ (i + 2) ≤ (2 * X) ^ i * (Fintype.card n * ψ ^ 2) := by
  have hr := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card n))
  have hsφ : √(∑ a, φ a ^ 2) ≤ √(Fintype.card n) * ψ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rwa [mul_pow, hr]
  have hsw : √(∑ a, ‖w a‖ ^ 2) ≤ 1 := Real.sqrt_le_one.2 hw
  have h1 : ∑ a, ‖w a‖ * φ a ≤ √(Fintype.card n) * ψ :=
    (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
      ((mul_le_mul hsw hsφ (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _))
  refine ⟨?_, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    simpa using mul_le_mul_of_nonneg_right hsw (Real.sqrt_nonneg (Fintype.card n))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (pow_nonneg ?_ i))
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hφ0 a) (hφX a) i)
        (mul_nonneg (norm_nonneg (w a)) (hφ0 a))
      linarith
    · exact mul_nonneg zero_le_two hX
  · have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : n ↦ (1 : ℝ)) φ
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    simp only [pow_one]
    refine h.trans ((mul_le_mul_of_nonneg_left hsφ (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hφ (pow_nonneg ?_ i))
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [pow_add]
      gcongr
      exacts [hφ0 a, hφX a]
    · exact mul_nonneg zero_le_two hX

/-- The arithmetic of the summation for the last bracket. -/
@[blueprint "lem:iso-sum-third"
  (title := /-- The third bracket of the summation -/)
  (statement := /-- Let $X,r\ge0$, $0\le\theta\le\min\{1,\psi\}$, $(1+X)^2\psi\le\chi$, and let $W_i\ge0$ and $\Phi_i$ be numbers with $W_0\le r$, $W_2\le2Xr\psi$, $W_5\le(2X)^4r\psi$, $\Phi_0\le r^2$, $\Phi_3\le2Xr^2\psi^2$ and $\Phi_5\le(2X)^3r^2\psi^2$. Then $W_2\Phi_3+\theta^2W_0\Phi_5+\theta^3W_5\Phi_0\le28\chi^3r^3$. -/)
  (proof := /-- Insert the bounds and use $\theta^2\le\psi$, $\theta^3\le\psi^2$. The left-hand side is at most $(4X^2+8X^3+16X^4)\psi^3r^3\le28(1+X)^6\psi^3r^3$. -/)
  (latexEnv := "lemma")]
private theorem isotropic_sum_arith_third {W Φ : ℕ → ℝ} {θ χ r : ℝ} (hX : 0 ≤ X) (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hθψ : θ ≤ ψ) (hχ : (1 + X) ^ 2 * ψ ≤ χ) (hr : 0 ≤ r) (hW : ∀ i, 0 ≤ W i)
    (hW0 : W 0 ≤ r) (hW2 : W 2 ≤ 2 * X * (r * ψ)) (hW5 : W 5 ≤ (2 * X) ^ 4 * (r * ψ))
    (hΦ0 : Φ 0 ≤ r * r) (hΦ3 : Φ 3 ≤ 2 * X * (r * r * ψ ^ 2))
    (hΦ5 : Φ 5 ≤ (2 * X) ^ 3 * (r * r * ψ ^ 2)) :
    W 2 * Φ 3 + θ ^ 2 * (W 0 * Φ 5) + θ ^ 3 * (W 5 * Φ 0) ≤ 28 * χ ^ 3 * (r * r * r) := by
  have hψ : 0 ≤ ψ := hθ.trans hθψ
  have mm {i : ℕ} {x y z : ℝ} (h1 : W i ≤ x) (h2 : z ≤ y) (hy : 0 ≤ y) : W i * z ≤ x * y :=
    (mul_le_mul_of_nonneg_left h2 (hW i)).trans (mul_le_mul_of_nonneg_right h1 hy)
  have t2 : θ ^ 2 ≤ ψ := by nlinarith
  have t3 : θ ^ 3 ≤ ψ ^ 2 := by
    calc θ ^ 3 = θ * θ ^ 2 := by ring
      _ ≤ 1 * θ ^ 2 := by gcongr
      _ ≤ ψ ^ 2 := by rw [one_mul]; gcongr
  calc _ ≤ 2 * X * (r * ψ) * (2 * X * (r * r * ψ ^ 2)) +
        ψ * (r * ((2 * X) ^ 3 * (r * r * ψ ^ 2))) +
        ψ ^ 2 * ((2 * X) ^ 4 * (r * ψ) * (r * r)) :=
        add_le_add (add_le_add (mm hW2 hΦ3 (by positivity))
          ((mul_le_mul_of_nonneg_left (mm hW0 hΦ5 (by positivity)) (sq_nonneg θ)).trans
            (mul_le_mul_of_nonneg_right t2 (by positivity))))
          ((mul_le_mul_of_nonneg_left (mm hW5 hΦ0 (by positivity)) (pow_nonneg hθ 3)).trans
            (mul_le_mul_of_nonneg_right t3 (by positivity)))
    _ = (4 * X ^ 2 + 8 * X ^ 3 + 16 * X ^ 4) * (ψ ^ 3 * (r * r * r)) := by ring
    _ ≤ (28 * (1 + X) ^ 6) * (ψ ^ 3 * (r * r * r)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 : (1 : ℝ) ≤ 1 + X := by linarith
        have h2 := pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 6)
        have h3 := pow_le_pow_right₀ h1 (by norm_num : 3 ≤ 6)
        have h4 := pow_le_pow_right₀ h1 (by norm_num : 4 ≤ 6)
        have k2 := pow_le_pow_left₀ hX (by linarith : X ≤ 1 + X) 2
        have k3 := pow_le_pow_left₀ hX (by linarith : X ≤ 1 + X) 3
        have k4 := pow_le_pow_left₀ hX (by linarith : X ≤ 1 + X) 4
        linarith
    _ = 28 * ((1 + X) ^ 2 * ψ) ^ 3 * (r * r * r) := by ring
    _ ≤ _ := by gcongr

/-- The arithmetic of the summation: `r` is the square root of the dimension. -/
@[blueprint "lem:iso-sum-arithmetic"
  (title := /-- Arithmetic of the summation -/)
  (statement := /-- Let $X,r\ge0$, $0\le\theta\le\min\{1,\psi\}$, $(1+X)^2\psi\le\chi\le R$ and $R>0$, and let $W_i\ge0$ and $\Phi_i$ satisfy $W_0\le r$, $W_{i+1}\le(2X)^ir\psi$, $\Phi_0\le r^2$, $\Phi_1\le r^2\psi$ and $\Phi_{i+2}\le(2X)^ir^2\psi^2$ for $i\ge0$. Then $X^2(W_1\Phi_0+W_0\Phi_1)+\frac XR(W_2\Phi_1+W_1\Phi_2+W_0\Phi_3+\theta W_3\Phi_0)+\frac1{R^2}(W_2\Phi_3+\theta^2W_0\Phi_5+\theta^3W_5\Phi_0)\le40\chi r^3$. -/)
  (proof := /-- The three brackets are at most $2\chi r^3$, $10\chi^2r^3$ and $28\chi^3r^3$, the last one by \cref{lem:iso-sum-third}. Use $\chi\le R$. -/)
  (latexEnv := "lemma")]
private theorem isotropic_sum_arith {W Φ : ℕ → ℝ} {θ χ R r : ℝ} (hX : 0 ≤ X) (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hθψ : θ ≤ ψ) (hχ : (1 + X) ^ 2 * ψ ≤ χ) (hχR : χ ≤ R) (hR : 0 < R)
    (hr : 0 ≤ r) (hW : ∀ i, 0 ≤ W i) (hW0 : W 0 ≤ r) (hW1 : W 1 ≤ r * ψ)
    (hW1' : W 1 ≤ 2 * X * r) (hW2 : W 2 ≤ 2 * X * (r * ψ)) (hW3 : W 3 ≤ (2 * X) ^ 2 * (r * ψ))
    (hW5 : W 5 ≤ (2 * X) ^ 4 * (r * ψ)) (hΦ0 : Φ 0 ≤ r * r) (hΦ1 : Φ 1 ≤ r * r * ψ)
    (hΦ2 : Φ 2 ≤ r * r * ψ ^ 2) (hΦ3 : Φ 3 ≤ 2 * X * (r * r * ψ ^ 2))
    (hΦ5 : Φ 5 ≤ (2 * X) ^ 3 * (r * r * ψ ^ 2)) (hΦ0' : 0 ≤ Φ 0) :
    X ^ 2 * (W 1 * Φ 0 + W 0 * Φ 1) +
        X * (W 2 * Φ 1 + W 1 * Φ 2 + W 0 * Φ 3 + θ * (W 3 * Φ 0)) / R +
        (W 2 * Φ 3 + θ ^ 2 * (W 0 * Φ 5) + θ ^ 3 * (W 5 * Φ 0)) / R ^ 2 ≤
      40 * χ * (r * r * r) := by
  have hψ : 0 ≤ ψ := hθ.trans hθψ
  have hχ0 : 0 ≤ χ := le_trans (by positivity) hχ
  have mm {i : ℕ} {x y z : ℝ} (h1 : W i ≤ x) (h2 : z ≤ y) (hy : 0 ≤ y) : W i * z ≤ x * y :=
    (mul_le_mul_of_nonneg_left h2 (hW i)).trans (mul_le_mul_of_nonneg_right h1 hy)
  have a1 : X ^ 2 * (W 1 * Φ 0 + W 0 * Φ 1) ≤ 2 * χ * (r * r * r) := by
    calc _ ≤ X ^ 2 * (r * ψ * (r * r) + r * (r * r * ψ)) := mul_le_mul_of_nonneg_left
          (add_le_add (mm hW1 hΦ0 (by positivity)) (mm hW0 hΦ1 (by positivity))) (by positivity)
      _ = 2 * (X ^ 2 * ψ) * (r * r * r) := by ring
      _ ≤ 2 * ((1 + X) ^ 2 * ψ) * (r * r * r) := by gcongr; linarith
      _ ≤ _ := by gcongr
  have a2 : X * (W 2 * Φ 1 + W 1 * Φ 2 + W 0 * Φ 3 + θ * (W 3 * Φ 0)) ≤
      10 * χ ^ 2 * (r * r * r) := by
    calc _ ≤ X * (2 * X * (r * ψ) * (r * r * ψ) + 2 * X * r * (r * r * ψ ^ 2) +
          r * (2 * X * (r * r * ψ ^ 2)) + ψ * ((2 * X) ^ 2 * (r * ψ) * (r * r))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add
            (mm hW2 hΦ1 (by positivity)) (mm hW1' hΦ2 (by positivity)))
            (mm hW0 hΦ3 (by positivity))) ?_) hX
          exact mul_le_mul hθψ (mm hW3 hΦ0 (by positivity)) (mul_nonneg (hW 3) hΦ0') hψ
      _ = (6 * X ^ 2 + 4 * X ^ 3) * (ψ ^ 2 * (r * r * r)) := by ring
      _ ≤ (10 * (1 + X) ^ 4) * (ψ ^ 2 * (r * r * r)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : (1 : ℝ) ≤ 1 + X := by linarith
          have h2 := pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 4)
          have h3 := pow_le_pow_right₀ h1 (by norm_num : 3 ≤ 4)
          have k2 := pow_le_pow_left₀ hX (by linarith : X ≤ 1 + X) 2
          have k3 := pow_le_pow_left₀ hX (by linarith : X ≤ 1 + X) 3
          linarith
      _ = 10 * ((1 + X) ^ 2 * ψ) ^ 2 * (r * r * r) := by ring
      _ ≤ _ := by gcongr
  have a3 := isotropic_sum_arith_third hX hθ hθ1 hθψ hχ hr hW hW0 hW2 hW5 hΦ0 hΦ3 hΦ5
  have b2 : 10 * χ ^ 2 * (r * r * r) / R ≤ 10 * χ * (r * r * r) := by
    rw [div_le_iff₀ hR]
    have := mul_le_mul_of_nonneg_left hχR (by positivity : 0 ≤ 10 * χ * (r * r * r))
    linarith
  have b3 : 28 * χ ^ 3 * (r * r * r) / R ^ 2 ≤ 28 * χ * (r * r * r) := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hχ0 hχR 2)
      (by positivity : 0 ≤ 28 * χ * (r * r * r))
    linarith
  linarith [(div_le_div_of_nonneg_right a2 hR.le).trans b2,
    (div_le_div_of_nonneg_right a3 (sq_nonneg R)).trans b3]

/-- The bound for the second derivatives, summed over all entries with the weights `|w a|`. All
terms are at most a multiple of `N ^ (3 / 2) * χ * R ^ (2 * k + 1)`. -/
@[blueprint "prop:iso-deriv-sum"
  (title := /-- Summation of the second derivatives -/)
  (statement := /-- Let $\sum_a|w_a|^2\le1$, $0\le\varphi_a\le2X$ and $\sum_a\varphi_a^2\le N\psi^2$. Let $0\le\theta\le\min\{1,\psi\}$, $(1+X)^2\psi\le\chi\le R$ and $R>0$. Then $\sum_{a,c}|w_a|\,\beta_k(X,\theta,R;\varphi_a,\varphi_c)\le40(2k+1)^2N^{3/2}\chi R^{2k+1}$ for the function $\beta$ of \cref{def:iso-deriv-bound}. -/)
  (proof := /-- Expand $\beta$. The double sum is a combination of products of sums over one index, which are bounded by \cref{lem:iso-one-index-sums}. Conclude with \cref{lem:iso-sum-arithmetic}. -/)
  (latexEnv := "proposition")]
theorem sum_sum_norm_mul_isotropicDerivBound_le (hX : 0 ≤ X) (hw : ∑ a, ‖w a‖ ^ 2 ≤ 1)
    (hφ0 : ∀ a, 0 ≤ φ a) (hφX : ∀ a, φ a ≤ 2 * X)
    (hφ : ∑ a, φ a ^ 2 ≤ Fintype.card n * ψ ^ 2) {θ χ R : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθψ : θ ≤ ψ) (hχ : (1 + X) ^ 2 * ψ ≤ χ) (hχR : χ ≤ R) (hR : 0 < R) (k : ℕ) :
    ∑ a, ∑ c, ‖w a‖ * isotropicDerivBound k X θ R (φ a) (φ c) ≤
      40 * (2 * k + 1) ^ 2 * (R ^ (2 * k + 1) * χ) * (Fintype.card n * √(Fintype.card n)) := by
  have hψ : 0 ≤ ψ := hθ.trans hθψ
  obtain ⟨hW0, hW, hΦ1, hΦ⟩ := sum_mul_pow_le hX hw hφ0 hφX hψ hφ
  set W : ℕ → ℝ := fun i ↦ ∑ a, ‖w a‖ * φ a ^ i with hWdef
  set Φ : ℕ → ℝ := fun i ↦ ∑ c, φ c ^ i with hΦdef
  have hexp : ∑ a, ∑ c, ‖w a‖ * isotropicDerivBound k X θ R (φ a) (φ c) =
      (2 * k + 1) ^ 2 * R ^ (2 * k + 1) * (X ^ 2 * (W 1 * Φ 0 + W 0 * Φ 1) +
        X * (W 2 * Φ 1 + W 1 * Φ 2 + W 0 * Φ 3 + θ * (W 3 * Φ 0)) / R +
        (W 2 * Φ 3 + θ ^ 2 * (W 0 * Φ 5) + θ ^ 3 * (W 5 * Φ 0)) / R ^ 2) := by
    have hWΦ (i j : ℕ) : W i * Φ j = ∑ a, ∑ c, ‖w a‖ * φ a ^ i * φ c ^ j :=
      Finset.sum_mul_sum _ _ _ _
    simp only [hWΦ, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [isotropicDerivBound]
    ring
  have hWn (i : ℕ) : 0 ≤ W i := Finset.sum_nonneg fun a _ ↦
    mul_nonneg (norm_nonneg _) (pow_nonneg (hφ0 a) i)
  have hΦ0 : Φ 0 = Fintype.card n := by simp [hΦdef]
  have hrr : √(Fintype.card n : ℝ) * √(Fintype.card n) = Fintype.card n :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hW1' : W 1 ≤ 2 * X * √(Fintype.card n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hW0 (by positivity : 0 ≤ 2 * X))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [pow_one, pow_zero, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hφX a) (norm_nonneg _)
  rw [hexp]
  have h := isotropic_sum_arith hX hθ hθ1 hθψ hχ hχR hR (Real.sqrt_nonneg (Fintype.card n)) hWn
    hW0 ((hW 0).trans_eq (by rw [pow_zero, one_mul]))
    hW1' ((hW 1).trans_eq (by rw [pow_one])) (hW 2) (hW 4) (hΦ0.trans hrr.symm).le
    (by rw [hrr]; exact hΦ1) ((hΦ 0).trans_eq (by rw [pow_zero, one_mul, hrr]))
    ((hΦ 1).trans_eq (by rw [pow_one, hrr])) ((hΦ 3).trans_eq (by rw [hrr]))
    (hΦ0.symm ▸ Nat.cast_nonneg _)
  rw [hrr] at h
  calc _ ≤ (2 * k + 1) ^ 2 * R ^ (2 * k + 1) * (40 * χ * (Fintype.card n * √(Fintype.card n))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end Sum

end RandomMatrix

end

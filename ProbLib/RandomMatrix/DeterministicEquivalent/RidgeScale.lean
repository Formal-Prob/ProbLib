/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import ProbLib.LinearAlgebra.PosDefInverse
public import ProbLib.RandomMatrix.DeterministicEquivalent.SampleCovariance

import Architect
import ProbLib.LinearAlgebra.TraceNorm

/-!
# The scalar equation for resolvents with a general regularization matrix

Let `A` be positive definite and `Σ` positive semidefinite. The deterministic equivalent of the
matrix `(N⁻¹ X* X + A)⁻¹`, where the rows of `X` have the second moment matrix `Σ`, is
`(A + a Σ)⁻¹`. The number `a ∈ (0, 1]` is the positive solution of
`a (1 + N⁻¹ tr Σ (A + a Σ)⁻¹) = 1`. In ridge regression `A = λ`, and `λ / a` is the effective
regularization. This file contains the deterministic part of the argument: existence and uniqueness
of `a`, and the derivative of `(A + a Σ)⁻¹` when `A` moves in a direction `M`, where `a` moves too.

## Main definitions

* `RandomMatrix.IsRidgeScale`: the scalar equation.
* `RandomMatrix.ridgeVariance`: the derivative of `a` in the direction of `M`.

## Main statements

* `RandomMatrix.exists_isRidgeScale`, `RandomMatrix.IsRidgeScale.unique`: there is one solution.
* `RandomMatrix.norm_inv_smul_inv_sub_inv_sub_le`: the derivative, with a uniform rate.

## Tags

ridge regression, effective regularization, deterministic equivalent
-/

@[expose] public section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] {A A' B S Sig M T : Matrix n n ℂ} {N : ℕ}
  {a a' κ t : ℝ}

/-- The positive number `a` solves `a (1 + N⁻¹ tr Σ (A + a Σ)⁻¹) = 1`. If `A` is positive definite and
`Σ` positive semidefinite, there is exactly one solution, and `a ≤ 1`. If `N = 0` or the dimension is
zero, the solution is `a = 1`. -/
@[blueprint "def:ridge-scale"
  (title := /-- The scalar equation -/)
  (statement := /-- Let $A$ and $\Sigma$ be complex $p\times p$ matrices and $N\in\mathbb N$. The number $a>0$ solves the scalar equation for $(A,\Sigma,N)$ if $a\,(1+N^{-1}\operatorname{tr}\Sigma(A+a\Sigma)^{-1})=1$. -/)]
structure IsRidgeScale (A Sig : Matrix n n ℂ) (N : ℕ) (a : ℝ) : Prop where
  pos : 0 < a
  mul_eq_one : (a : ℂ) * (1 + (N : ℂ)⁻¹ * (Sig * (A + (a : ℂ) • Sig)⁻¹).trace) = 1

/-! ### The equation -/

/-- `Σ - a Σ (A + a Σ)⁻¹ Σ` is positive semidefinite. -/
private theorem posSemidef_sub (hA : A.PosDef) (hS : Sig.PosSemidef) (ha : 0 ≤ a) :
    (Sig - (a : ℂ) • (Sig * (A + (a : ℂ) • Sig)⁻¹ * Sig)).PosSemidef := by
  have ha' : (0 : ℂ) ≤ a := by exact_mod_cast ha
  have hD : (A + (a : ℂ) • Sig).PosDef := hA.add_posSemidef (hS.smul ha')
  set B := (A + (a : ℂ) • Sig)⁻¹ with hB
  have hBh : Bᴴ = B := hD.inv.isHermitian.eq
  have hSh : Sigᴴ = Sig := hS.isHermitian.eq
  have h1 : B * (A + (a : ℂ) • Sig) * B = B := by
    rw [hB, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hD.isUnit), Matrix.one_mul]
  have h2 := hS.mul_mul_conjTranspose_same (1 - (a : ℂ) • (Sig * B))
  have h3 := (hA.posSemidef.mul_mul_conjTranspose_same (Sig * B)).smul ha'
  convert h2.add h3 using 1
  have h4 : B * A * B = B - (a : ℂ) • (B * Sig * B) := by
    rw [eq_sub_iff_add_eq]
    nth_rw 5 [← h1]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have h5 : Sig * B * A * (B * Sig) = Sig * (B * A * B) * Sig := by simp only [Matrix.mul_assoc]
  simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, hBh, hSh,
    RCLike.star_def, Complex.conj_ofReal]
  rw [h5, h4]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_one, smul_sub, Matrix.mul_assoc]
  abel

/-- The stability factor of the scalar equation is bounded from below by the solution. -/
@[blueprint "lem:ridge-scale-stability"
  (title := /-- Stability of the scalar equation -/)
  (statement := /-- Let $A,A'$ be positive definite, $\Sigma$ positive semidefinite, and let $a,a'$ solve the equations of \cref{def:ridge-scale} for $(A,\Sigma,N)$ and $(A',\Sigma,N)$. Then $1-aa'N^{-1}\operatorname{tr}\Sigma(A+a\Sigma)^{-1}\Sigma(A'+a'\Sigma)^{-1}\ge a$. -/)
  (proof := /-- The matrix $\Sigma-a'\Sigma(A'+a'\Sigma)^{-1}\Sigma$ is positive semidefinite. Its trace against $(A+a\Sigma)^{-1}$ is therefore nonnegative, \cref{lem:trace-psd-mul}, and $aN^{-1}\operatorname{tr}\Sigma(A+a\Sigma)^{-1}=1-a$. -/)
  (latexEnv := "lemma")]
theorem IsRidgeScale.le_one_sub (h : IsRidgeScale A Sig N a) (h' : IsRidgeScale A' Sig N a')
    (hA : A.PosDef) (hA' : A'.PosDef) (hS : Sig.PosSemidef) :
    (a : ℂ) ≤ 1 - a * a' * ((N : ℂ)⁻¹ * (Sig * (A + (a : ℂ) • Sig)⁻¹ * Sig *
      (A' + (a' : ℂ) • Sig)⁻¹).trace) := by
  have ha : (0 : ℂ) ≤ a := by exact_mod_cast h.pos.le
  have hD : (A + (a : ℂ) • Sig).PosDef := hA.add_posSemidef (hS.smul ha)
  have h1 := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg (α := ℂ) N))
    (hD.inv.posSemidef.trace_mul_nonneg (posSemidef_sub hA' hS h'.pos.le))
  have h2 := mul_nonneg ha h1
  have h3 : (Sig * (A + (a : ℂ) • Sig)⁻¹ * Sig * (A' + (a' : ℂ) • Sig)⁻¹).trace =
      ((A + (a : ℂ) • Sig)⁻¹ * (Sig * (A' + (a' : ℂ) • Sig)⁻¹ * Sig)).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_sub, trace_sub, trace_mul_comm _ Sig, Matrix.mul_smul, trace_smul, smul_eq_mul,
    ← h3] at h2
  rw [← sub_nonneg]
  refine h2.trans_eq ?_
  linear_combination h.mul_eq_one

/-- The solution of the scalar equation is at most `1`. -/
@[blueprint "lem:ridge-scale-le-one"
  (title := /-- Upper bound -/)
  (statement := /-- Let $A$ be positive definite and $\Sigma$ positive semidefinite. A solution $a$ of the equation of \cref{def:ridge-scale} satisfies $a\le1$. -/)
  (proof := /-- The trace in the equation is nonnegative, \cref{lem:trace-psd-mul}. -/)
  (latexEnv := "lemma")]
theorem IsRidgeScale.le_one (h : IsRidgeScale A Sig N a) (hA : A.PosDef) (hS : Sig.PosSemidef) :
    a ≤ 1 := by
  have ha : (0 : ℂ) ≤ a := by exact_mod_cast h.pos.le
  have h1 := mul_nonneg ha (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg (α := ℂ) N))
    (hS.trace_mul_nonneg (hA.add_posSemidef (hS.smul ha)).inv.posSemidef))
  have h2 : (a : ℂ) * ((N : ℂ)⁻¹ * (Sig * (A + (a : ℂ) • Sig)⁻¹).trace) = ((1 - a : ℝ) : ℂ) := by
    push_cast
    linear_combination h.mul_eq_one
  rw [h2] at h1
  exact sub_nonneg.1 (by exact_mod_cast h1)

private theorem trace_conj_mul (hA : A.PosDef) (hT : IsUnit T) (hTA : T * T = A⁻¹) (a : ℂ) :
    (T * Sig * T * (1 + a • (T * Sig * T))⁻¹).trace = (Sig * (A + a • Sig)⁻¹).trace := by
  rw [← hA.mul_inv_one_add_mul_mul hT hTA (a • Sig), Matrix.mul_assoc, Matrix.mul_assoc,
    trace_mul_comm]
  simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]

/-- The solution of the scalar equation is the companion transform at `-1` of the population covariance
matrix of the transformed data. -/
@[blueprint "lem:ridge-scale-companion"
  (title := /-- The solution as a companion transform -/)
  (statement := /-- Let $A$ be positive definite, $\Sigma$ positive semidefinite, and $T$ Hermitian and invertible with $T^2=A^{-1}$. A solution $a$ of the equation of \cref{def:ridge-scale} is the companion transform of $T\Sigma T$ at $-1$, \cref{def:companion-transform}. -/)
  (proof := /-- By \cref{lem:conjugated-inverse} the equation of $a$ is the equation in \cref{prop:companion-transform-unique-negative} for $T\Sigma T$ and $\lambda=1$. -/)
  (latexEnv := "lemma")]
theorem IsRidgeScale.eq_companionTransform (h : IsRidgeScale A Sig N a) (hA : A.PosDef)
    (hS : Sig.PosSemidef) (hTh : T.IsHermitian) (hT : IsUnit T) (hTA : T * T = A⁻¹) :
    (a : ℂ) = companionTransform (hTh.posSemidef_mul_mul hS).isHermitian N (-1) := by
  have h1 := eq_companionTransform_neg (hTh.posSemidef_mul_mul hS) N one_pos h.pos
    (by rw [trace_conj_mul hA hT hTA, Complex.ofReal_one]; exact h.mul_eq_one)
  simpa using h1

/-- The scalar equation has a positive solution. -/
@[blueprint "thm:ridge-scale-exists"
  (title := /-- Existence of the scale in ridge regression -/)
  (statement := /-- If $A$ is positive definite and $\Sigma$ positive semidefinite, then the equation of \cref{def:ridge-scale} has a solution. -/)
  (proof := /-- Take the companion transform of $T\Sigma T$ at $-1$ with $T$ from \cref{lem:posdef-inverse-root}. It is positive, \cref{lem:companion-transform-negative}, and solves the equation by \cref{thm:companion-transform-equation,lem:conjugated-inverse}. -/)
  (latexEnv := "theorem")]
theorem exists_isRidgeScale (hA : A.PosDef) (hS : Sig.PosSemidef) (N : ℕ) :
    ∃ a : ℝ, IsRidgeScale A Sig N a := by
  obtain ⟨T, hTh, hT, hTA, -⟩ := hA.exists_mul_self_eq_inv
  have hS' := hTh.posSemidef_mul_mul hS
  obtain ⟨x, hx, hxe⟩ := exists_pos_companionTransform_neg hS' N one_pos
  have h1 := companionTransform_mul_eq_one hS' N (z := -((1 : ℝ) : ℂ)) (by simp)
  rw [hxe, trace_conj_mul hA hT hTA, neg_neg, Complex.ofReal_one] at h1
  exact ⟨x, hx, h1⟩

/-- The scalar equation has only one positive solution. -/
@[blueprint "thm:ridge-scale-unique"
  (title := /-- Uniqueness of the scale in ridge regression -/)
  (statement := /-- If $A$ is positive definite and $\Sigma$ positive semidefinite, then the equation of \cref{def:ridge-scale} has at most one solution. -/)
  (proof := /-- \Cref{lem:ridge-scale-companion,lem:posdef-inverse-root}. -/)
  (latexEnv := "theorem")]
theorem IsRidgeScale.unique (h : IsRidgeScale A Sig N a) (h' : IsRidgeScale A Sig N a')
    (hA : A.PosDef) (hS : Sig.PosSemidef) : a = a' := by
  obtain ⟨T, hTh, hT, hTA, -⟩ := hA.exists_mul_self_eq_inv
  exact_mod_cast (h.eq_companionTransform hA hS hTh hT hTA).trans
    (h'.eq_companionTransform hA hS hTh hT hTA).symm

/-! ### Bounds and the derivative -/

private theorem norm_inv_mul_trace_le (hκ : 0 ≤ κ) (hN : (Fintype.card n : ℝ) ≤ κ * N)
    (Q : Matrix n n ℂ) : ‖(N : ℂ)⁻¹ * Q.trace‖ ≤ κ * ‖Q‖ := by
  rcases N.eq_zero_or_pos with rfl | hN0
  · simpa using mul_nonneg hκ (norm_nonneg Q)
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have h1 : ‖Q.trace‖ ≤ Fintype.card n * ‖Q‖ := by
    rcases isEmpty_or_nonempty n with h | h
    · simp [Matrix.trace]
    · simpa [CStarRing.norm_one] using traceNormLE_card_mul Q 1
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hN']
  exact h1.trans ((mul_le_mul_of_nonneg_right hN (norm_nonneg _)).trans_eq (by ring))

private theorem norm_mul_mul_mul_le (A B C D : Matrix n n ℂ) :
    ‖A * B * C * D‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ‖D‖ :=
  (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ((l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))) (norm_nonneg _))

/-- The number `a² N⁻¹ tr(Σ Ḡ M Ḡ) / (1 - a² N⁻¹ tr(Σ Ḡ Σ Ḡ))` with `Ḡ = (A + a Σ)⁻¹`. If `a` solves the
scalar equation of `RandomMatrix.IsRidgeScale`, it is the derivative at `t = 0` of the solution for
`A + t M`. It is also the limit of the variance of the ridge estimator, measured in the quadratic
form of `M`, for noise of variance one, see `RandomMatrix.vanishInProb_ridgeRisk_sub`. For a solution
`a` and positive semidefinite `Σ` the denominator is at least `a > 0`. If `N = 0`, the value is
`0`. -/
@[blueprint "def:ridge-variance"
  (title := /-- The variance factor -/)
  (statement := /-- For complex $p\times p$ matrices $A,\Sigma,M$, $N\in\mathbb N$, $a\in\mathbb R$ and $\bar G=(A+a\Sigma)^{-1}$ let \[v_M=\frac{a^2N^{-1}\operatorname{tr}\Sigma\bar GM\bar G}{1-a^2N^{-1}\operatorname{tr}\Sigma\bar G\Sigma\bar G}.\] -/)]
noncomputable def ridgeVariance (A Sig M : Matrix n n ℂ) (N : ℕ) (a : ℝ) : ℂ :=
  (a : ℂ) ^ 2 * ((N : ℂ)⁻¹ * (Sig * (A + (a : ℂ) • Sig)⁻¹ * M * (A + (a : ℂ) • Sig)⁻¹).trace) /
    (1 - (a : ℂ) ^ 2 * ((N : ℂ)⁻¹ *
      (Sig * (A + (a : ℂ) • Sig)⁻¹ * Sig * (A + (a : ℂ) • Sig)⁻¹).trace))

/-- The constant `κ` controls all parameters. -/
private structure Bounds (κ : ℝ) (A Sig M : Matrix n n ℂ) (N : ℕ) : Prop where
  one_le : 1 ≤ κ
  posDef : A.PosDef
  posSemidef : Sig.PosSemidef
  posSemidef' : M.PosSemidef
  norm_inv_le : ‖A⁻¹‖ ≤ κ
  norm_le : ‖Sig‖ ≤ κ
  norm_le' : ‖M‖ ≤ κ
  card_le : (Fintype.card n : ℝ) ≤ κ * N

private theorem Bounds.add_smul (h : Bounds κ A Sig M N) (ht : 0 ≤ t) :
    Bounds κ (A + (t : ℂ) • M) Sig M N where
  __ := h
  posDef := h.posDef.add_posSemidef (h.posSemidef'.smul (by exact_mod_cast ht))
  norm_inv_le := (h.posDef.norm_inv_add_le
    (h.posSemidef'.smul (by exact_mod_cast ht))).trans h.norm_inv_le

private theorem Bounds.norm_inv_add_smul_le (h : Bounds κ A Sig M N) (ha : 0 ≤ a) :
    ‖(A + (a : ℂ) • Sig)⁻¹‖ ≤ κ :=
  (h.posDef.norm_inv_add_le (h.posSemidef.smul (by exact_mod_cast ha))).trans h.norm_inv_le

private theorem Bounds.norm_trace_le (h : Bounds κ A Sig M N) {G B G' : Matrix n n ℂ}
    (hG : ‖G‖ ≤ κ) (hB : ‖B‖ ≤ κ) (e : ℝ) (hG' : ‖G'‖ ≤ e) :
    ‖(N : ℂ)⁻¹ * (Sig * G * B * G').trace‖ ≤ κ ^ 4 * e := by
  have hκ := zero_le_one.trans h.one_le
  refine (norm_inv_mul_trace_le hκ h.card_le _).trans ?_
  calc _ ≤ κ * (κ * κ * κ * e) := by
        refine mul_le_mul_of_nonneg_left ((norm_mul_mul_mul_le _ _ _ _).trans ?_) hκ
        gcongr
        exact h.norm_le
    _ = _ := by ring

/-- The scale is bounded from below. -/
private theorem Bounds.inv_le (h : Bounds κ A Sig M N) (ha : IsRidgeScale A Sig N a) :
    a⁻¹ ≤ 2 * κ ^ 3 := by
  have hκ := zero_le_one.trans h.one_le
  have h1 : ((a⁻¹ : ℝ) : ℂ) = 1 + (N : ℂ)⁻¹ * (Sig * (A + (a : ℂ) • Sig)⁻¹).trace := by
    rw [Complex.ofReal_inv]
    exact inv_eq_of_mul_eq_one_right ha.mul_eq_one
  have h2 : ‖((a⁻¹ : ℝ) : ℂ)‖ ≤ 1 + κ * (κ * κ) := by
    rw [h1]
    refine norm_add_le_of_le norm_one.le ((norm_inv_mul_trace_le hκ h.card_le _).trans ?_)
    exact mul_le_mul_of_nonneg_left ((l2_opNorm_mul _ _).trans (mul_le_mul h.norm_le
      (h.norm_inv_add_smul_le ha.pos.le) (norm_nonneg _) hκ)) hκ
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 ha.pos.le)] at h2
  nlinarith [one_le_pow₀ h.one_le (n := 3)]

/-- Quotients. -/
private theorem norm_div_sub_div_le {x x₀ y y₀ : ℂ} {α c e : ℝ} (hα : 0 < α) (hy : α ≤ ‖1 - y‖)
    (hy₀ : α ≤ ‖1 - y₀‖) (hx : ‖x - x₀‖ ≤ e) (hyy : ‖y - y₀‖ ≤ e) (hc : ‖x₀‖ ≤ c) :
    ‖x / (1 - y) - x₀ / (1 - y₀)‖ ≤ e * α⁻¹ + c * e * α⁻¹ ^ 2 := by
  have h1 : 1 - y ≠ 0 := norm_pos_iff.1 (hα.trans_le hy)
  have h2 : 1 - y₀ ≠ 0 := norm_pos_iff.1 (hα.trans_le hy₀)
  have h3 : x / (1 - y) - x₀ / (1 - y₀) =
      (x - x₀) * (1 - y)⁻¹ + x₀ * (y - y₀) * ((1 - y)⁻¹ * (1 - y₀)⁻¹) := by
    field_simp
    ring
  have he : 0 ≤ e := (norm_nonneg _).trans hx
  have hc0 : 0 ≤ c := (norm_nonneg _).trans hc
  have h4 : ‖(1 - y)⁻¹‖ ≤ α⁻¹ := by rw [norm_inv]; exact inv_anti₀ hα hy
  have h5 : ‖(1 - y₀)⁻¹‖ ≤ α⁻¹ := by rw [norm_inv]; exact inv_anti₀ hα hy₀
  rw [h3]
  refine norm_add_le_of_le ?_ ?_
  · rw [norm_mul]
    gcongr
  · rw [norm_mul, norm_mul, norm_mul, pow_two]
    gcongr

/-- The equations for the difference of two scales. -/
private theorem Bounds.sub_eq (h : Bounds κ A Sig M N) (ht : 0 < t) (ha : IsRidgeScale A Sig N a)
    (ha' : IsRidgeScale (A + (t : ℂ) • M) Sig N a') {G G' : Matrix n n ℂ}
    (hG : G = (A + (a : ℂ) • Sig)⁻¹) (hG' : G' = (A + (t : ℂ) • M + (a' : ℂ) • Sig)⁻¹) :
    ∃ s : ℂ, (a' : ℂ) - a = t * s ∧ G - G' = (t : ℂ) • (G * (M + s • Sig) * G') ∧
      s = a * a' * ((N : ℂ)⁻¹ * (Sig * G * M * G').trace) /
        (1 - a * a' * ((N : ℂ)⁻¹ * (Sig * G * Sig * G').trace)) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have h' := h.add_smul ht.le
  have h1 := ha.le_one_sub ha' h.posDef h'.posDef h.posSemidef
  rw [← hG, ← hG'] at h1
  have hne : 1 - a * a' * ((N : ℂ)⁻¹ * (Sig * G * Sig * G').trace) ≠ 0 := fun h0 ↦ by
    rw [h0] at h1
    exact (Complex.zero_lt_real.2 ha.pos).not_ge h1
  have hD : IsUnit (A + (a : ℂ) • Sig) :=
    (h.posDef.add_posSemidef (h.posSemidef.smul (by exact_mod_cast ha.pos.le))).isUnit
  have hD' : IsUnit (A + (t : ℂ) • M + (a' : ℂ) • Sig) :=
    (h'.posDef.add_posSemidef (h.posSemidef.smul (by exact_mod_cast ha'.pos.le))).isUnit
  have h2 : G - G' = G * ((t : ℂ) • M + ((a' : ℂ) - a) • Sig) * G' := by
    rw [hG, hG', Matrix.inv_sub_inv (iff_of_true hD hD'), sub_smul]
    congr 2
    abel
  have h3 : (Sig * G).trace - (Sig * G').trace =
      t * (Sig * G * M * G').trace + ((a' : ℂ) - a) * (Sig * G * Sig * G').trace := by
    rw [← trace_sub, ← Matrix.mul_sub, h2]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, trace_add,
      trace_smul, smul_eq_mul, Matrix.mul_assoc]
  have h4 := ha.mul_eq_one
  have h5 := ha'.mul_eq_one
  rw [← hG] at h4
  rw [← hG'] at h5
  have h6 : ((a' : ℂ) - a) * (1 - a * a' * ((N : ℂ)⁻¹ * (Sig * G * Sig * G').trace)) =
      t * (a * a' * ((N : ℂ)⁻¹ * (Sig * G * M * G').trace)) := by
    linear_combination (a : ℂ) * h5 - (a' : ℂ) * h4 + a * a' * (N : ℂ)⁻¹ * h3
  have h7 : (a' : ℂ) - a = t * (a * a' * ((N : ℂ)⁻¹ * (Sig * G * M * G').trace) /
      (1 - a * a' * ((N : ℂ)⁻¹ * (Sig * G * Sig * G').trace))) := by
    rw [← mul_div_assoc, eq_div_iff hne, h6]
  refine ⟨_, h7, ?_, rfl⟩
  rw [h2, h7, mul_smul, ← smul_add, Matrix.mul_smul, Matrix.smul_mul]

private theorem le_norm_of_ofReal_le {z : ℂ} (h : (a : ℂ) ≤ z) : a ≤ ‖z‖ :=
  (Complex.le_def.1 h).1.trans (Complex.re_le_norm z)

/-- The difference quotients of the scale are bounded, and the matrices are close. -/
private theorem Bounds.norm_le_of_eq (h : Bounds κ A Sig M N) (ha : IsRidgeScale A Sig N a)
    (ha' : IsRidgeScale A' Sig N a') (hA' : A'.PosDef) {G G' : Matrix n n ℂ} (ht : 0 < t)
    (hG : G = (A + (a : ℂ) • Sig)⁻¹) (hG' : G' = (A' + (a' : ℂ) • Sig)⁻¹) (hGn' : ‖G'‖ ≤ κ) {s : ℂ}
    (hGG : G - G' = (t : ℂ) • (G * (M + s • Sig) * G'))
    (hs : s = a * a' * ((N : ℂ)⁻¹ * (Sig * G * M * G').trace) /
      (1 - a * a' * ((N : ℂ)⁻¹ * (Sig * G * Sig * G').trace))) :
    ‖s‖ ≤ 2 * κ ^ 8 ∧ ‖M + s • Sig‖ ≤ 3 * κ ^ 9 ∧ ‖G - G'‖ ≤ 3 * κ ^ 11 * t := by
  have hκ := h.one_le
  have hκ0 := zero_le_one.trans hκ
  have hGn : ‖G‖ ≤ κ := hG ▸ h.norm_inv_add_smul_le ha.pos.le
  have h1 := le_norm_of_ofReal_le (ha.le_one_sub ha' h.posDef hA' h.posSemidef)
  rw [← hG, ← hG'] at h1
  have hs1 : ‖s‖ ≤ 2 * κ ^ 8 := by
    have h2 := h.norm_trace_le hGn h.norm_le' κ hGn'
    have h3 : ‖(a : ℂ) * a'‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha.pos.le,
        Real.norm_of_nonneg ha'.pos.le]
      exact (mul_le_mul (ha.le_one h.posDef h.posSemidef) (ha'.le_one hA' h.posSemidef) ha'.pos.le
        zero_le_one).trans_eq (one_mul 1)
    rw [hs, norm_div, norm_mul, div_eq_mul_inv]
    calc _ ≤ 1 * (κ ^ 4 * κ) * (2 * κ ^ 3) := by
          gcongr
          exact (inv_anti₀ ha.pos h1).trans (h.inv_le ha)
      _ = _ := by ring
  have hs2 : ‖M + s • Sig‖ ≤ 3 * κ ^ 9 := by
    refine (norm_add_le_of_le h.norm_le' (norm_smul_le s Sig)).trans ?_
    have h4 : κ ≤ κ ^ 9 := le_self_pow₀ hκ (by norm_num)
    have h5 : ‖s‖ * ‖Sig‖ ≤ 2 * κ ^ 8 * κ :=
      mul_le_mul hs1 h.norm_le (norm_nonneg _) (by positivity)
    nlinarith
  refine ⟨hs1, hs2, ?_⟩
  rw [hGG, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ ht.le
  calc _ ≤ κ * (3 * κ ^ 9) * κ := (l2_opNorm_mul _ _).trans (mul_le_mul ((l2_opNorm_mul _ _).trans
        (mul_le_mul hGn hs2 (norm_nonneg _) hκ0)) hGn' (norm_nonneg _) (by positivity))
    _ = _ := by ring

private theorem norm_mul_sub_mul_le {κ t : ℝ} (hκ : 1 ≤ κ) (ht : 0 ≤ t) {a a' : ℝ} {s u u₀ : ℂ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hs : ‖s‖ ≤ 2 * κ ^ 8) (has : (a' : ℂ) - a = t * s)
    (hu : ‖u‖ ≤ κ ^ 5) (huu : ‖u - u₀‖ ≤ 3 * κ ^ 15 * t) :
    ‖a * a' * u - (a : ℂ) ^ 2 * u₀‖ ≤ 5 * κ ^ 15 * t := by
  have hκ0 := zero_le_one.trans hκ
  have h1 : a * a' * u - (a : ℂ) ^ 2 * u₀ = a * (t * s * u + a * (u - u₀)) := by
    rw [← has]
    ring
  have h2 : ‖(a : ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg ha0]
  have h3 : ‖(t : ℂ) * s * u‖ ≤ 2 * κ ^ 15 * t := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
    calc _ ≤ t * (2 * κ ^ 8) * κ ^ 5 := by gcongr
      _ = 2 * κ ^ 13 * t := by ring
      _ ≤ _ := by gcongr; norm_num
  rw [h1, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) h2).trans
    ((norm_add_le_of_le h3 ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) h2).trans huu))).trans_eq (by ring))

private theorem Bounds.norm_sub_ridgeVariance_le (h : Bounds κ A Sig M N)
    (ha : IsRidgeScale A Sig N a) (ha' : IsRidgeScale A' Sig N a') (hA' : A'.PosDef)
    {G G' : Matrix n n ℂ} (ht : 0 < t) (hG : G = (A + (a : ℂ) • Sig)⁻¹)
    (hG' : G' = (A' + (a' : ℂ) • Sig)⁻¹) (hGn' : ‖G'‖ ≤ κ) {s : ℂ}
    (has : (a' : ℂ) - a = t * s) (hsn : ‖s‖ ≤ 2 * κ ^ 8) (hGG : ‖G - G'‖ ≤ 3 * κ ^ 11 * t)
    (hs : s = a * a' * ((N : ℂ)⁻¹ * (Sig * G * M * G').trace) /
      (1 - a * a' * ((N : ℂ)⁻¹ * (Sig * G * Sig * G').trace))) :
    ‖s - ridgeVariance A Sig M N a‖ ≤ 30 * κ ^ 26 * t := by
  have hκ := h.one_le
  have hκ0 := zero_le_one.trans hκ
  have hGn : ‖G‖ ≤ κ := hG ▸ h.norm_inv_add_smul_le ha.pos.le
  have h1 := le_norm_of_ofReal_le (ha.le_one_sub ha' h.posDef hA' h.posSemidef)
  have h2 := le_norm_of_ofReal_le (ha.le_one_sub ha h.posDef h.posDef h.posSemidef)
  rw [← hG, ← hG'] at h1
  rw [← hG, ← pow_two] at h2
  have ha1 := ha.le_one h.posDef h.posSemidef
  have key {B : Matrix n n ℂ} (hB : ‖B‖ ≤ κ) :
      ‖a * a' * ((N : ℂ)⁻¹ * (Sig * G * B * G').trace) -
        (a : ℂ) ^ 2 * ((N : ℂ)⁻¹ * (Sig * G * B * G).trace)‖ ≤ 5 * κ ^ 15 * t := by
    refine norm_mul_sub_mul_le hκ ht.le ha.pos.le ha1 hsn has
      ((h.norm_trace_le hGn hB κ hGn').trans_eq (by ring)) ?_
    rw [← mul_sub, ← trace_sub, ← Matrix.mul_sub]
    exact (h.norm_trace_le hGn hB _ ((norm_sub_rev _ _).trans_le hGG)).trans_eq (by ring)
  have h3 : ‖(a : ℂ) ^ 2 * ((N : ℂ)⁻¹ * (Sig * G * M * G).trace)‖ ≤ κ ^ 5 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.pos.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ha.pos.le ha1)).trans
      ((h.norm_trace_le hGn h.norm_le' κ hGn).trans_eq (by ring))
  rw [hs, ridgeVariance, ← hG]
  refine (norm_div_sub_div_le ha.pos h1 h2 (key h.norm_le') (key h.norm_le) h3).trans ?_
  have h4 := h.inv_le ha
  have h5 : (0 : ℝ) ≤ a⁻¹ := inv_nonneg.2 ha.pos.le
  calc _ ≤ 5 * κ ^ 15 * t * (2 * κ ^ 3) + κ ^ 5 * (5 * κ ^ 15 * t) * (2 * κ ^ 3) ^ 2 := by gcongr
    _ = 10 * κ ^ 18 * t + 20 * κ ^ 26 * t := by ring
    _ ≤ 10 * κ ^ 26 * t + 20 * κ ^ 26 * t := by gcongr; norm_num
    _ = _ := by ring

/-- **The derivative of the deterministic equivalent** in the direction of `M`, with a rate that depends
only on the bound `κ` for the parameters. -/
@[blueprint "thm:ridge-equivalent-derivative"
  (title := /-- Derivative of the equivalent -/)
  (statement := /-- Let $\kappa\ge1$ and let $A$ be positive definite, $\Sigma,M$ positive semidefinite $p\times p$ matrices with $\|A^{-1}\|,\|\Sigma\|,\|M\|\le\kappa$ and $p\le\kappa N$. For $t>0$ let $a,a_t$ solve the equations of \cref{def:ridge-scale} for $(A,\Sigma,N)$ and $(A+tM,\Sigma,N)$, let $\bar G=(A+a\Sigma)^{-1}$ and $\bar G_t=(A+tM+a_t\Sigma)^{-1}$. Then \[\bigl\|t^{-1}(\bar G-\bar G_t)-\bar GM\bar G-v_M\bar G\Sigma\bar G\bigr\|\le39\kappa^{29}t\] with the number $v_M$ of \cref{def:ridge-variance}. -/)
  (proof := /-- By the resolvent identity $\bar G-\bar G_t=\bar G(tM+(a_t-a)\Sigma)\bar G_t$. The scalar equations give $(a_t-a)/t=x_t/(1-y_t)$ with $x_t=aa_tN^{-1}\operatorname{tr}\Sigma\bar GM\bar G_t$ and $y_t=aa_tN^{-1}\operatorname{tr}\Sigma\bar G\Sigma\bar G_t$, where $1-y_t\ge a$ by \cref{lem:ridge-scale-stability} and $a^{-1}\le2\kappa^3$. So the quotient is bounded, $\bar G_t$ is close to $\bar G$, and the quotient is close to its value at $t=0$. The norms are bounded by \cref{lem:posdef-inverse-add}, the traces by \cref{lem:trace-norm-dimension}, and $a,a_t\le1$ by \cref{lem:ridge-scale-le-one}. -/)
  (latexEnv := "theorem")]
theorem norm_inv_smul_inv_sub_inv_sub_le (hκ : 1 ≤ κ) (hA : A.PosDef) (hS : Sig.PosSemidef)
    (hM : M.PosSemidef) (hAκ : ‖A⁻¹‖ ≤ κ) (hSκ : ‖Sig‖ ≤ κ) (hMκ : ‖M‖ ≤ κ)
    (hN : (Fintype.card n : ℝ) ≤ κ * N) (ht : 0 < t) (ha : IsRidgeScale A Sig N a)
    (ha' : IsRidgeScale (A + (t : ℂ) • M) Sig N a') {G G' : Matrix n n ℂ}
    (hG : G = (A + (a : ℂ) • Sig)⁻¹) (hG' : G' = (A + (t : ℂ) • M + (a' : ℂ) • Sig)⁻¹) :
    ‖(t : ℂ)⁻¹ • (G - G') - (G * M * G + ridgeVariance A Sig M N a • (G * Sig * G))‖ ≤
      39 * κ ^ 29 * t := by
  have h : Bounds κ A Sig M N := ⟨hκ, hA, hS, hM, hAκ, hSκ, hMκ, hN⟩
  have h' := h.add_smul ht.le
  have hκ0 := zero_le_one.trans hκ
  obtain ⟨s, has, hGG, hs⟩ := h.sub_eq ht ha ha' hG hG'
  have hGn : ‖G‖ ≤ κ := hG ▸ h.norm_inv_add_smul_le ha.pos.le
  have hGn' : ‖G'‖ ≤ κ := hG' ▸ h'.norm_inv_add_smul_le ha'.pos.le
  obtain ⟨h1, h2, h3⟩ := h.norm_le_of_eq ha ha' h'.posDef ht hG hG' hGn' hGG hs
  have h4 := h.norm_sub_ridgeVariance_le ha ha' h'.posDef ht hG hG' hGn' has h1 h3 hs
  have h5 : (t : ℂ)⁻¹ • (G - G') - (G * M * G + ridgeVariance A Sig M N a • (G * Sig * G)) =
      (s - ridgeVariance A Sig M N a) • (G * Sig * G) - G * (M + s • Sig) * (G - G') := by
    rw [hGG, inv_smul_smul₀ (by exact_mod_cast ht.ne'), ← hGG]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, sub_smul, Matrix.mul_smul,
      Matrix.smul_mul]
    abel
  rw [h5]
  have h6 : ‖G * Sig * G‖ ≤ κ * κ * κ := (l2_opNorm_mul _ _).trans (mul_le_mul
    ((l2_opNorm_mul _ _).trans (mul_le_mul hGn hSκ (norm_nonneg _) hκ0)) hGn (norm_nonneg _)
    (by positivity))
  have h7 : ‖G * (M + s • Sig) * (G - G')‖ ≤ κ * (3 * κ ^ 9) * (3 * κ ^ 11 * t) :=
    (l2_opNorm_mul _ _).trans (mul_le_mul ((l2_opNorm_mul _ _).trans
      (mul_le_mul hGn h2 (norm_nonneg _) hκ0)) h3 (norm_nonneg _) (by positivity))
  refine (norm_sub_le_of_le ((norm_smul_le _ _).trans
    (mul_le_mul h4 h6 (norm_nonneg _) (by positivity))) h7).trans ?_
  calc _ = 30 * κ ^ 29 * t + 9 * κ ^ 21 * t := by ring
    _ ≤ 30 * κ ^ 29 * t + 9 * κ ^ 29 * t := by gcongr; norm_num
    _ = _ := by ring

end RandomMatrix

end

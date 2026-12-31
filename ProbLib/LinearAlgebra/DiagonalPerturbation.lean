/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import ProbLib.LinearAlgebra.Weyl

import Architect
import ProbLib.LinearAlgebra.CourantFischer

/-!
# Perturbation of a diagonal matrix near one energy

Let `H = diagonal V + Y`, let `E₀` be an energy, and let `s` contain all indices with
`|V a - E₀| < r`. If `Y` is small compared with `r` and its block on `s` is still smaller, then the
eigenvalues of `H` near `E₀` are close to those of `diagonal V`, and the eigenvectors `v` satisfy
`(V - E₀) v = -Y v` up to a small error. The second fact gives sums `∑ a, w a * ‖v a‖ ^ 2` with
`|w a| ≤ B * (V a - E₀) ^ 2`. All bounds are deterministic and use only the norms of `Y`, of one
block and of one quadratic form.

## Main statements

* `Matrix.isHermitian_diagonal_ofReal`: a real diagonal matrix is Hermitian.
* `Matrix.IsHermitian.abs_sortedEigenvalues_diagonal_add_sub_le`: location of an eigenvalue.
* `Matrix.abs_sum_mul_norm_sq_eigenvector_sub_le`: weights that vanish quadratically at `E₀`.

## Tags

matrix, eigenvalue, eigenvector, perturbation, Courant–Fischer
-/

public section

open Finset WithLp
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {V w β : n → ℝ} {Y : Matrix n n ℂ} {s : Finset n}
  {E₀ μ r ν σ Λ q y B : ℝ} {v u : n → ℂ}

omit [Fintype n] in
/-- A diagonal matrix with real entries is Hermitian. -/
-- leanbrowse: supporting = real diagonal matrices
@[blueprint "lem:real-diagonal-adjoint"
  (title := /-- Real diagonal matrices -/)
  (statement := /-- If $V_a\in\mathbb R$ for all $a$, then $\operatorname{diag}(V)$ is Hermitian. -/)
  (proof := /-- Conjugate the entries. -/)
  (latexEnv := "lemma")]
theorem isHermitian_diagonal_ofReal (V : n → ℝ) :
    (diagonal fun a ↦ (V a : ℂ)).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (by ext; simp)

/-! ### Restriction of vectors -/

omit [DecidableEq n] in
/-- The square norm of the restriction of a vector to `s`. -/
@[blueprint "lem:indicator-norm-sq"
  (title := /-- Norm of a restricted vector -/)
  (statement := /-- For $S\subseteq\{1,\dots,n\}$ and $u\in\mathbb C^n$, $\|u1_S\|^2=\sum_{a\in S}|u_a|^2$. -/)
  (proof := /-- The other terms vanish. -/)
  (latexEnv := "lemma")]
private theorem norm_sq_indicator (s : Finset n) (u : n → ℂ) :
    ‖toLp 2 ((s : Set n).indicator u)‖ ^ 2 = ∑ a ∈ s, ‖u a‖ ^ 2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_indicator_subset _ (Finset.subset_univ s)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : a ∈ s <;> simp [h]

omit [DecidableEq n] in
/-- Restriction does not increase the norm. -/
@[blueprint "lem:indicator-norm-le"
  (title := /-- Restriction decreases the norm -/)
  (statement := /-- $\|u1_S\|\le\|u\|$. -/)
  (proof := /-- \cref{lem:indicator-norm-sq}. -/)
  (latexEnv := "lemma")]
private theorem norm_indicator_le (s : Finset n) (u : n → ℂ) :
    ‖toLp 2 ((s : Set n).indicator u)‖ ≤ ‖toLp 2 u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_indicator, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

/-- A matrix of norm at most `ν` applied to a vector. -/
@[blueprint "lem:norm-mulvec-le"
  (title := /-- A bounded matrix applied to a vector -/)
  (statement := /-- If $\|Y\|\le\nu$, then $\|Yu\|\le\nu\|u\|$. -/)
  (proof := /-- The definition of the operator norm. -/)
  (latexEnv := "lemma")]
private theorem norm_mulVec_le (hν : ‖Y‖ ≤ ν) (u : n → ℂ) :
    ‖toLp 2 (Y *ᵥ u)‖ ≤ ν * ‖toLp 2 u‖ :=
  (l2_opNorm_mulVec Y (toLp 2 u)).trans (by gcongr)

omit [DecidableEq n] in
/-- The action of a block on a vector supported in `s`. -/
@[blueprint "lem:block-mulvec"
  (title := /-- A block applied to a vector -/)
  (statement := /-- For $a\in T$, $(Y_{TS}u_S)_a=(Y(u1_S))_a$. -/)
  (proof := /-- The terms outside $S$ vanish. -/)
  (latexEnv := "lemma")]
private theorem submatrix_mulVec_eq {t : Finset n} (u : n → ℂ) (a : t) :
    (Y.submatrix ((↑) : t → n) ((↑) : s → n) *ᵥ fun b ↦ u b) a =
      (Y *ᵥ (s : Set n).indicator u) a := by
  classical
  simp only [mulVec, dotProduct, submatrix_apply]
  rw [Finset.sum_coe_sort s fun b ↦ Y a b * u b,
    ← Finset.sum_indicator_subset _ (Finset.subset_univ s)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h : b ∈ s <;> simp [h]

/-- The block of `Y` on `s` applied to a vector supported in `s`. -/
@[blueprint "lem:block-mulvec-norm"
  (title := /-- Norm of a block applied to a vector -/)
  (statement := /-- If $\|Y_{SS}\|\le\sigma$, then $\|1_SY(u1_S)\|\le\sigma\|u1_S\|$. -/)
  (proof := /-- \cref{lem:block-mulvec,lem:indicator-norm-sq}. -/)
  (latexEnv := "lemma")]
private theorem norm_block_mulVec_le
    (hσ : ‖Y.submatrix ((↑) : s → n) ((↑) : s → n)‖ ≤ σ) (u : n → ℂ) :
    ‖toLp 2 ((s : Set n).indicator (Y *ᵥ (s : Set n).indicator u))‖ ≤
      σ * ‖toLp 2 ((s : Set n).indicator u)‖ := by
  have h := (l2_opNorm_mulVec (Y.submatrix ((↑) : s → n) ((↑) : s → n))
    (toLp 2 fun b : s ↦ u b)).trans (mul_le_mul_of_nonneg_right hσ (norm_nonneg _))
  have e₁ : ‖toLp 2 fun b : s ↦ u b‖ = ‖toLp 2 ((s : Set n).indicator u)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_indicator, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_coe_sort s fun b ↦ ‖u b‖ ^ 2
  rw [e₁] at h
  refine le_of_eq_of_le ?_ h
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_indicator, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_coe_sort s]
  exact Finset.sum_congr rfl fun a _ ↦ congrArg (‖·‖ ^ 2) (submatrix_mulVec_eq u a).symm

/-- The quadratic form of a block at a vector supported in `s`. -/
@[blueprint "lem:block-quadratic-form"
  (title := /-- Quadratic form of a block -/)
  (statement := /-- Let $F=S^c$, $\beta\in\mathbb R^n$ and $\|Y_{FS}^*\operatorname{diag}(\beta_F)Y_{FS}-y\|\le q$. Then $\big|\sum_{a\in F}\beta_a|(Y(u1_S))_a|^2-y\|u1_S\|^2\big|\le q\|u1_S\|^2$. -/)
  (proof := /-- The left side is the modulus of the form of the matrix in the hypothesis at $u_S$, by \cref{lem:block-mulvec,lem:indicator-norm-sq}. Use the Cauchy–Schwarz inequality. -/)
  (latexEnv := "lemma")]
private theorem abs_sum_block_sub_le
    (hq : ‖(Y.submatrix ((↑) : (sᶜ : Finset n) → n) ((↑) : s → n))ᴴ *
      diagonal (fun a : (sᶜ : Finset n) ↦ (β a : ℂ)) *
        Y.submatrix ((↑) : (sᶜ : Finset n) → n) ((↑) : s → n) - (y : ℂ) • 1‖ ≤ q) (u : n → ℂ) :
    |∑ a ∈ sᶜ, β a * ‖(Y *ᵥ (s : Set n).indicator u) a‖ ^ 2 -
      y * ‖toLp 2 ((s : Set n).indicator u)‖ ^ 2| ≤
        q * ‖toLp 2 ((s : Set n).indicator u)‖ ^ 2 := by
  set X := Y.submatrix ((↑) : (sᶜ : Finset n) → n) ((↑) : s → n)
  set z : s → ℂ := fun b ↦ u b
  have e₁ : ‖toLp 2 z‖ ^ 2 = ‖toLp 2 ((s : Set n).indicator u)‖ ^ 2 := by
    rw [norm_sq_indicator, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_coe_sort s fun b ↦ ‖u b‖ ^ 2
  have e₂ : star z ⬝ᵥ ((Xᴴ * diagonal (fun a : (sᶜ : Finset n) ↦ (β a : ℂ)) * X -
      (y : ℂ) • 1) *ᵥ z) = ((∑ a ∈ sᶜ, β a * ‖(Y *ᵥ (s : Set n).indicator u) a‖ ^ 2 -
        y * ‖toLp 2 z‖ ^ 2 : ℝ) : ℂ) := by
    have h₁ : star z ⬝ᵥ (Xᴴ *ᵥ (diagonal (fun a : (sᶜ : Finset n) ↦ (β a : ℂ)) *ᵥ (X *ᵥ z))) =
        ((∑ a ∈ sᶜ, β a * ‖(Y *ᵥ (s : Set n).indicator u) a‖ ^ 2 : ℝ) : ℂ) := by
      rw [dotProduct_mulVec, ← star_mulVec, ← Finset.sum_coe_sort sᶜ, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mulVec_diagonal, Pi.star_apply, submatrix_mulVec_eq, RCLike.star_def]
      push_cast
      rw [← Complex.conj_mul']
      ring
    have h₂ : star z ⬝ᵥ z = ((‖toLp 2 z‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul']; push_cast; rfl
    rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, h₁, smul_mulVec, one_mulVec,
      dotProduct_smul, h₂, smul_eq_mul]
    push_cast; rfl
  rw [← e₁, ← Real.norm_eq_abs, ← Complex.norm_real, ← e₂]
  have h := norm_inner_le_norm (𝕜 := ℂ) (toLp 2 z) (toLp 2 ((Xᴴ *
    diagonal (fun a : (sᶜ : Finset n) ↦ (β a : ℂ)) * X - (y : ℂ) • 1) *ᵥ z))
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  refine h.trans ?_
  calc _ ≤ ‖toLp 2 z‖ * (q * ‖toLp 2 z‖) := by
        gcongr; exact (l2_opNorm_mulVec _ (toLp 2 z)).trans (by gcongr)
    _ = _ := by ring

/-! ### Eigenvectors -/

/-- The equation for an eigenvector `v`, solved for `(V - E₀) v`. -/
@[blueprint "lem:diagonal-eigenvector-equation"
  (title := /-- Equation of an eigenvector -/)
  (statement := /-- If $(\operatorname{diag}(V)+Y)v=\mu v$, then $(V_a-E_0)v_a=-(Yv)_a+(\mu-E_0)v_a$. -/)
  (proof := /-- Rearrange the equation for the entry $a$. -/)
  (latexEnv := "lemma")]
private theorem sub_mul_eigenvector_eq
    (hv : (diagonal (fun a ↦ (V a : ℂ)) + Y) *ᵥ v = (μ : ℂ) • v) (a : n) :
    ((V a - E₀ : ℝ) : ℂ) * v a = -(Y *ᵥ v) a + ((μ - E₀ : ℝ) : ℂ) * v a := by
  have h := congrFun hv a
  rw [add_mulVec, Pi.add_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h
  push_cast
  linear_combination h

omit [DecidableEq n] in
/-- The norm of a real multiple of a complex vector. -/
@[blueprint "lem:norm-real-multiple"
  (title := /-- Norm of a real multiple -/)
  (statement := /-- $\|cu\|=|c|\|u\|$ for $c\in\mathbb R$ and $u\in\mathbb C^n$. -/)
  (proof := /-- Homogeneity of the norm. -/)
  (latexEnv := "lemma")]
private theorem norm_toLp_smul (c : ℝ) (u : n → ℂ) :
    ‖toLp 2 fun a ↦ (c : ℂ) * u a‖ = |c| * ‖toLp 2 u‖ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← norm_smul]; rfl

/-- An eigenvector is small where `V` is far from the eigenvalue. -/
@[blueprint "lem:eigenvector-far-mass"
  (title := /-- Far mass of an eigenvector -/)
  (statement := /-- Let $H=\operatorname{diag}(V)+Y$ with $V\in\mathbb R^n$ and $Y\in\mathbb C^{n\times n}$, let $E_0\in\mathbb R$, $r>0$, and let $S$ be a set of indices with $|V_a-E_0|\ge r$ for $a\notin S$. Let $\|Y\|\le\nu$, $\|v\|=1$, $Hv=\mu v$ and $|\mu-E_0|\le\Lambda$. Then $r\|v1_{S^c}\|\le\nu+\Lambda$. -/)
  (proof := /-- By \cref{lem:diagonal-eigenvector-equation,lem:norm-mulvec-le,lem:norm-real-multiple} the vector $((V_a-E_0)v_a)_a$ has norm at most $\nu+\Lambda$. Restrict it to $S^c$, \cref{lem:indicator-norm-le,lem:indicator-norm-sq}. -/)
  (latexEnv := "lemma")]
private theorem mul_norm_indicator_compl_le
    (hv : (diagonal (fun a ↦ (V a : ℂ)) + Y) *ᵥ v = (μ : ℂ) • v) (hv1 : ‖toLp 2 v‖ = 1)
    (hs : ∀ a ∉ s, r ≤ |V a - E₀|) (hr : 0 ≤ r) (hν : ‖Y‖ ≤ ν) (hμ : |μ - E₀| ≤ Λ) :
    r * ‖toLp 2 (((sᶜ : Finset n) : Set n).indicator v)‖ ≤ ν + Λ := by
  set g : n → ℂ := fun a ↦ ((V a - E₀ : ℝ) : ℂ) * v a
  have h₁ : ‖toLp 2 g‖ ≤ ν + Λ := by
    have e : toLp 2 g = -toLp 2 (Y *ᵥ v) + toLp 2 fun a ↦ ((μ - E₀ : ℝ) : ℂ) * v a := by
      ext a; exact sub_mul_eigenvector_eq hv a
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg]; simpa [hv1] using norm_mulVec_le hν v
    · rwa [norm_toLp_smul, hv1, mul_one]
  refine le_trans ?_ ((norm_indicator_le sᶜ g).trans h₁)
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
  rw [mul_pow, norm_sq_indicator, norm_sq_indicator, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  exact hs a (Finset.mem_compl.1 ha)

/-- On `s` the vector `(V - E₀) v` is small. -/
@[blueprint "lem:eigenvector-near-part"
  (title := /-- Near part of an eigenvector -/)
  (statement := /-- Let $\|Y\|\le\nu$, $\|Y_{SS}\|\le\sigma$, $\|v\|=1$, $(\operatorname{diag}(V)+Y)v=\mu v$ and $|\mu-E_0|\le\Lambda$. Then $\big(\sum_{a\in S}(V_a-E_0)^2|v_a|^2\big)^{1/2}\le\sigma+\nu\|v1_{S^c}\|+\Lambda$. -/)
  (proof := /-- Split $v$ into its parts on $S$ and $S^c$ in \cref{lem:diagonal-eigenvector-equation} and use \cref{lem:block-mulvec-norm,lem:norm-mulvec-le,lem:indicator-norm-le,lem:norm-real-multiple}. -/)
  (latexEnv := "lemma")]
private theorem norm_indicator_sub_mul_le
    (hv : (diagonal (fun a ↦ (V a : ℂ)) + Y) *ᵥ v = (μ : ℂ) • v) (hv1 : ‖toLp 2 v‖ = 1)
    (hν : ‖Y‖ ≤ ν) (hσ : ‖Y.submatrix ((↑) : s → n) ((↑) : s → n)‖ ≤ σ) (hμ : |μ - E₀| ≤ Λ) :
    ‖toLp 2 ((s : Set n).indicator fun a ↦ ((V a - E₀ : ℝ) : ℂ) * v a)‖ ≤
      σ + ν * ‖toLp 2 (((sᶜ : Finset n) : Set n).indicator v)‖ + Λ := by
  have hσ0 : 0 ≤ σ := (norm_nonneg _).trans hσ
  set v₁ := (s : Set n).indicator v
  set v₂ := ((sᶜ : Finset n) : Set n).indicator v
  have e₁ : v = v₁ + v₂ := by
    simp only [v₁, v₂, Finset.coe_compl]; exact (Set.indicator_self_add_compl _ _).symm
  have e : toLp 2 ((s : Set n).indicator fun a ↦ ((V a - E₀ : ℝ) : ℂ) * v a) =
      -toLp 2 ((s : Set n).indicator (Y *ᵥ v₁)) - toLp 2 ((s : Set n).indicator (Y *ᵥ v₂)) +
        toLp 2 ((s : Set n).indicator fun a ↦ ((μ - E₀ : ℝ) : ℂ) * v a) := by
    ext a
    by_cases h : a ∈ s
    · have h' := sub_mul_eigenvector_eq (E₀ := E₀) hv a
      nth_rw 2 [e₁] at h'
      rw [mulVec_add, Pi.add_apply] at h'
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, Set.indicator_of_mem
        (Finset.mem_coe.2 h), h']
      ring
    · simp [h]
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_neg]
    exact (norm_block_mulVec_le hσ v).trans
      (mul_le_of_le_one_right hσ0 ((norm_indicator_le _ _).trans_eq hv1))
  · exact (norm_indicator_le _ _).trans (norm_mulVec_le hν _)
  · refine (norm_indicator_le _ _).trans ?_
    rwa [norm_toLp_smul, hv1, mul_one]

omit [DecidableEq n] in
/-- A weighted square sum under a perturbation. -/
@[blueprint "lem:weighted-square-perturbation"
  (title := /-- Perturbation of a weighted sum of squares -/)
  (statement := /-- If $|\beta_a|\le B$ on $T$, $\|h1_T\|\le x$ and $\|e1_T\|\le z$, then $\big|\sum_{a\in T}\beta_a|h_a+e_a|^2-\sum_{a\in T}\beta_a|h_a|^2\big|\le B(2xz+z^2)$. -/)
  (proof := /-- $\big||h_a+e_a|^2-|h_a|^2\big|\le2|h_a||e_a|+|e_a|^2$, the Cauchy–Schwarz inequality and \cref{lem:indicator-norm-sq}. -/)
  (latexEnv := "lemma")]
private theorem abs_sum_mul_norm_sq_add_sub_le {t : Finset n} (hβ : ∀ a ∈ t, |β a| ≤ B)
    (hB : 0 ≤ B) (h e : n → ℂ) {x z : ℝ} (hh : ‖toLp 2 ((t : Set n).indicator h)‖ ≤ x)
    (he : ‖toLp 2 ((t : Set n).indicator e)‖ ≤ z) :
    |∑ a ∈ t, β a * ‖h a + e a‖ ^ 2 - ∑ a ∈ t, β a * ‖h a‖ ^ 2| ≤ B * (2 * x * z + z ^ 2) := by
  have hx : 0 ≤ x := (norm_nonneg _).trans hh
  have h₁ : ∑ a ∈ t, ‖h a‖ * ‖e a‖ ≤ x * z := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt t _ _).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) hx)
    · rwa [← norm_sq_indicator, Real.sqrt_sq (norm_nonneg _)]
    · rwa [← norm_sq_indicator, Real.sqrt_sq (norm_nonneg _)]
  have h₂ : ∑ a ∈ t, ‖e a‖ ^ 2 ≤ z ^ 2 := by rw [← norm_sq_indicator]; gcongr
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ a ∈ t, B * (2 * (‖h a‖ * ‖e a‖) + ‖e a‖ ^ 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
        rw [← mul_sub, abs_mul]
        refine mul_le_mul (hβ a ha) (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) hB
        · have h₃ := norm_sub_norm_le (h a) (-e a)
          rw [norm_neg, sub_neg_eq_add] at h₃
          rcases le_total ‖e a‖ ‖h a‖ with h₄ | h₄
          · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 h₄) h₃ 2, sq_nonneg ‖e a‖]
          · nlinarith [norm_nonneg (h a), norm_nonneg (e a), sq_nonneg ‖h a + e a‖]
        · nlinarith [norm_add_le (h a) (e a), norm_nonneg (h a), norm_nonneg (e a),
            norm_nonneg (h a + e a)]
    _ = B * (2 * ∑ a ∈ t, ‖h a‖ * ‖e a‖ + ∑ a ∈ t, ‖e a‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ B * (2 * (x * z) + z ^ 2) := by gcongr
    _ = _ := by ring

/-- The part of the sum over the far indices. -/
@[blueprint "lem:eigenvector-far-part"
  (title := /-- Far part of a quadratic form -/)
  (statement := /-- Let $H=\operatorname{diag}(V)+Y$ with $V\in\mathbb R^n$ and $Y\in\mathbb C^{n\times n}$, let $E_0\in\mathbb R$, $r>0$, and let $S$ be a set of indices with $|V_a-E_0|\ge r$ for $a\notin S$. Let $\|Y\|\le\nu$, $\|v\|=1$, $Hv=\mu v$, $|\mu-E_0|\le\Lambda$, and let $|w_a|\le B(V_a-E_0)^2$ and $\beta_a=w_a/(V_a-E_0)^2$ for $a\in F=S^c$. Let $\|Y_{FS}^*\operatorname{diag}(\beta_F)Y_{FS}-y\|\le q$ and $\|v1_F\|\le\varphi$. Then, with $\varepsilon=(\nu+\Lambda)\varphi$, $\big|\sum_{a\in F}w_a|v_a|^2-y\big|\le q+|y|\varphi^2+B(2\nu\varepsilon+\varepsilon^2)$. -/)
  (proof := /-- On $F$ we have $w_a|v_a|^2=\beta_a|(V_a-E_0)v_a|^2$, and by \cref{lem:diagonal-eigenvector-equation} $(V_a-E_0)v_a$ is $-(Y(v1_S))_a$ up to an error of norm at most $\varepsilon$, \cref{lem:norm-mulvec-le,lem:norm-real-multiple,lem:indicator-norm-le}. Apply \cref{lem:weighted-square-perturbation,lem:block-quadratic-form} and $\|v1_S\|^2=1-\|v1_F\|^2$, \cref{lem:indicator-norm-sq}. -/)
  (latexEnv := "lemma")]
private theorem abs_sum_compl_sub_le (hv : (diagonal (fun a ↦ (V a : ℂ)) + Y) *ᵥ v = (μ : ℂ) • v)
    (hv1 : ‖toLp 2 v‖ = 1) (hs : ∀ a ∉ s, r ≤ |V a - E₀|) (hr : 0 < r) (hν : ‖Y‖ ≤ ν)
    (hq : ‖(Y.submatrix ((↑) : (sᶜ : Finset n) → n) ((↑) : s → n))ᴴ *
      diagonal (fun a : (sᶜ : Finset n) ↦ ((w a / (V a - E₀) ^ 2 : ℝ) : ℂ)) *
        Y.submatrix ((↑) : (sᶜ : Finset n) → n) ((↑) : s → n) - (y : ℂ) • 1‖ ≤ q)
    (hμ : |μ - E₀| ≤ Λ) (hB : 0 ≤ B) (hw : ∀ a ∉ s, |w a| ≤ B * (V a - E₀) ^ 2) {φ : ℝ}
    (hφ : ‖toLp 2 (((sᶜ : Finset n) : Set n).indicator v)‖ ≤ φ) :
    |∑ a ∈ sᶜ, w a * ‖v a‖ ^ 2 - y| ≤
      q + |y| * φ ^ 2 + B * (2 * ν * ((ν + Λ) * φ) + ((ν + Λ) * φ) ^ 2) := by
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans hν
  have hφ0 : 0 ≤ φ := (norm_nonneg _).trans hφ
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans hμ
  have hx {a : n} (ha : a ∈ sᶜ) : 0 < (V a - E₀) ^ 2 :=
    sq_pos_of_ne_zero (abs_pos.1 (hr.trans_le (hs a (Finset.mem_compl.1 ha))))
  set v₁ := (s : Set n).indicator v
  set v₂ := ((sᶜ : Finset n) : Set n).indicator v
  have e₁ : v = v₁ + v₂ := by
    simp only [v₁, v₂, Finset.coe_compl]; exact (Set.indicator_self_add_compl _ _).symm
  have hv₁ : ‖toLp 2 v₁‖ ≤ 1 := (norm_indicator_le _ _).trans_eq hv1
  let β : n → ℝ := fun a ↦ w a / (V a - E₀) ^ 2
  let e : n → ℂ := fun a ↦ (Y *ᵥ v₂) a - ((μ - E₀ : ℝ) : ℂ) * v₂ a
  have h₁ : ∑ a ∈ sᶜ, w a * ‖v a‖ ^ 2 = ∑ a ∈ sᶜ, β a * ‖(Y *ᵥ v₁) a + e a‖ ^ 2 := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have h' := sub_mul_eigenvector_eq (E₀ := E₀) hv a
    nth_rw 2 [e₁] at h'
    have h₂ : v₂ a = v a := Set.indicator_of_mem (Finset.mem_coe.2 ha) _
    have h₃ : (Y *ᵥ v₁) a + e a = -(((V a - E₀ : ℝ) : ℂ) * v a) := by
      rw [h', mulVec_add, Pi.add_apply]; simp only [e, h₂]; ring
    rw [h₃, norm_neg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mul_assoc,
      div_mul_cancel₀ _ (hx ha).ne']
  have h₂ := abs_sum_mul_norm_sq_add_sub_le (β := β) (t := sᶜ) (B := B) (fun a ha ↦ by
    rw [abs_div, abs_of_pos (hx ha), div_le_iff₀ (hx ha)]
    exact hw a (Finset.mem_compl.1 ha)) hB (Y *ᵥ v₁) e (x := ν) (z := (ν + Λ) * φ)
    ((norm_indicator_le _ _).trans ((norm_mulVec_le hν _).trans (mul_le_of_le_one_right hν0 hv₁)))
    ((norm_indicator_le _ _).trans (by
      have e₂ : toLp 2 e = toLp 2 (Y *ᵥ v₂) - toLp 2 fun a ↦ ((μ - E₀ : ℝ) : ℂ) * v₂ a := rfl
      rw [e₂, add_mul]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_mulVec_le hν _).trans (by gcongr)) ?_)
      rw [norm_toLp_smul]; gcongr))
  have h₃ := abs_sum_block_sub_le (β := β) hq v
  have h₄ : ‖toLp 2 v₁‖ ^ 2 = 1 - ‖toLp 2 v₂‖ ^ 2 := by
    rw [norm_sq_indicator, norm_sq_indicator, eq_sub_iff_add_eq, Finset.sum_add_sum_compl,
      ← EuclideanSpace.norm_sq_eq (toLp 2 v), hv1, one_pow]
  have h₅ : |y * ‖toLp 2 v₁‖ ^ 2 - y| ≤ |y| * φ ^ 2 := by
    rw [h₄, show y * (1 - ‖toLp 2 v₂‖ ^ 2) - y = -(y * ‖toLp 2 v₂‖ ^ 2) by ring, abs_neg, abs_mul,
      abs_of_nonneg (sq_nonneg ‖_‖)]
    gcongr
  have hq0 : 0 ≤ q := (norm_nonneg _).trans hq
  have h₆ : q * ‖toLp 2 v₁‖ ^ 2 ≤ q := mul_le_of_le_one_right hq0 (pow_le_one₀ (norm_nonneg _) hv₁)
  rw [h₁]
  refine (abs_sub_le _ _ _).trans ((add_le_add h₂ ((abs_sub_le _ _ _).trans
    (add_le_add (h₃.trans h₆) h₅))).trans_eq ?_)
  ring

/-- Let `v` be a unit eigenvector of `diagonal V + Y` whose eigenvalue is within `Λ` of `E₀`, and
let the weights `w` vanish quadratically at `E₀`. Then `∑ a, w a * ‖v a‖ ^ 2` is close to the number
`y`, if the block `Y.submatrix sᶜ s`, weighted by `w / (V - E₀) ^ 2`, has a quadratic form close to
`y`. Here `s` contains all indices with `|V a - E₀| < r`. The bound holds for every eigenvector,
simple or not. -/
@[blueprint "lem:eigenvector-quadratic-weight"
  (title := /-- Weights that vanish quadratically -/)
  (statement := /-- Let $H=\operatorname{diag}(V)+Y$ with $V\in\mathbb R^n$ and $Y\in\mathbb C^{n\times n}$, let $E_0\in\mathbb R$, $r>0$, and let $S$ be a set of indices with $|V_a-E_0|\ge r$ for $a\notin S$. Let $F=S^c$, $\|Y\|\le\nu$, $\|Y_{SS}\|\le\sigma$, $|w_a|\le B(V_a-E_0)^2$ for all $a$, $\beta_a=w_a/(V_a-E_0)^2$ on $F$ and $\|Y_{FS}^*\operatorname{diag}(\beta_F)Y_{FS}-y\|\le q$. Let $\|v\|=1$, $Hv=\mu v$, $|\mu-E_0|\le\Lambda$, $\varphi\ge(\nu+\Lambda)/r$ and $\varepsilon=(\nu+\Lambda)\varphi$. Then $$\Big|\sum_aw_a|v_a|^2-y\Big|\le B(\sigma+\nu\varphi+\Lambda)^2+q+|y|\varphi^2+B(2\nu\varepsilon+\varepsilon^2).$$ -/)
  (proof := /-- By \cref{lem:eigenvector-far-mass} $\|v1_F\|\le\varphi$. The sum over $S$ is at most $B\sum_{a\in S}(V_a-E_0)^2|v_a|^2$, which \cref{lem:eigenvector-near-part,lem:indicator-norm-sq} bounds. The sum over $F$ is \cref{lem:eigenvector-far-part}. -/)
  (latexEnv := "lemma")]
theorem abs_sum_mul_norm_sq_eigenvector_sub_le
    (hv : (diagonal (fun a ↦ (V a : ℂ)) + Y) *ᵥ v = (μ : ℂ) • v)
    (hv1 : ∑ a, ‖v a‖ ^ 2 = 1) (hs : ∀ a ∉ s, r ≤ |V a - E₀|) (hr : 0 < r) (hν : ‖Y‖ ≤ ν)
    (hσ : ‖Y.submatrix ((↑) : s → n) ((↑) : s → n)‖ ≤ σ)
    (hq : ‖(Y.submatrix ((↑) : (sᶜ : Finset n) → n) ((↑) : s → n))ᴴ *
      diagonal (fun a : (sᶜ : Finset n) ↦ ((w a / (V a - E₀) ^ 2 : ℝ) : ℂ)) *
        Y.submatrix ((↑) : (sᶜ : Finset n) → n) ((↑) : s → n) - (y : ℂ) • 1‖ ≤ q)
    (hμ : |μ - E₀| ≤ Λ) (hB : 0 ≤ B) (hw : ∀ a, |w a| ≤ B * (V a - E₀) ^ 2) {φ : ℝ}
    (hφ : (ν + Λ) / r ≤ φ) :
    |∑ a, w a * ‖v a‖ ^ 2 - y| ≤ B * (σ + ν * φ + Λ) ^ 2 + (q + |y| * φ ^ 2 +
      B * (2 * ν * ((ν + Λ) * φ) + ((ν + Λ) * φ) ^ 2)) := by
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans hν
  have hv1' : ‖toLp 2 v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, one_pow]; exact hv1
  have hφ' : ‖toLp 2 (((sᶜ : Finset n) : Set n).indicator v)‖ ≤ φ := by
    refine le_trans ?_ hφ
    rw [le_div_iff₀' hr]
    exact mul_norm_indicator_compl_le hv hv1' hs hr.le hν hμ
  have h₁ := abs_sum_compl_sub_le hv hv1' hs hr hν hq hμ hB (fun a _ ↦ hw a) hφ'
  have h₂ : |∑ a ∈ s, w a * ‖v a‖ ^ 2| ≤ B * (σ + ν * φ + Λ) ^ 2 := by
    have h₃ := norm_indicator_sub_mul_le hv hv1' hν hσ hμ
    calc _ ≤ B * ‖toLp 2 ((s : Set n).indicator fun a ↦ ((V a - E₀ : ℝ) : ℂ) * v a)‖ ^ 2 := by
          rw [norm_sq_indicator, Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v a‖), norm_mul, mul_pow, Complex.norm_real,
            Real.norm_eq_abs, sq_abs, ← mul_assoc]
          gcongr
          exact hw a
      _ ≤ _ := by gcongr; exact h₃.trans (by gcongr)
  rw [← Finset.sum_add_sum_compl s, add_sub_assoc]
  exact (abs_add_le _ _).trans (add_le_add h₂ h₁)

/-! ### Location of an eigenvalue -/

/-- The quadratic form of `Y` in terms of the two parts of a vector. -/
@[blueprint "lem:block-form-bound"
  (title := /-- Form of a matrix with a small block -/)
  (statement := /-- Let $\|Y\|\le\nu$, $\|Y_{SS}\|\le\sigma$, $x=\|u1_S\|$ and $z=\|u1_{S^c}\|$. Then $|\operatorname{Re}\langle Yu,u\rangle|\le\sigma x^2+2\nu xz+\nu z^2$. -/)
  (proof := /-- Expand in the two parts of $u$ and use \cref{lem:block-mulvec-norm,lem:norm-mulvec-le}. -/)
  (latexEnv := "lemma")]
private theorem abs_re_inner_mulVec_le (hν : ‖Y‖ ≤ ν)
    (hσ : ‖Y.submatrix ((↑) : s → n) ((↑) : s → n)‖ ≤ σ) (u : n → ℂ) :
    |(inner ℂ (toLp 2 (Y *ᵥ u)) (toLp 2 u)).re| ≤
      σ * ‖toLp 2 ((s : Set n).indicator u)‖ ^ 2 +
        2 * ν * ‖toLp 2 ((s : Set n).indicator u)‖ *
          ‖toLp 2 (((sᶜ : Finset n) : Set n).indicator u)‖ +
        ν * ‖toLp 2 (((sᶜ : Finset n) : Set n).indicator u)‖ ^ 2 := by
  set u₁ := (s : Set n).indicator u
  set u₂ := ((sᶜ : Finset n) : Set n).indicator u
  have e₁ : u = u₁ + u₂ := by
    simp only [u₁, u₂, Finset.coe_compl]; exact (Set.indicator_self_add_compl _ _).symm
  have e₂ : inner ℂ (toLp 2 (Y *ᵥ u)) (toLp 2 u) =
      inner ℂ (toLp 2 ((s : Set n).indicator (Y *ᵥ u₁))) (toLp 2 u₁) +
        inner ℂ (toLp 2 (Y *ᵥ u₁)) (toLp 2 u₂) + inner ℂ (toLp 2 (Y *ᵥ u₂)) (toLp 2 u₁) +
          inner ℂ (toLp 2 (Y *ᵥ u₂)) (toLp 2 u₂) := by
    have e₃ : inner ℂ (toLp 2 ((s : Set n).indicator (Y *ᵥ u₁))) (toLp 2 u₁) =
        inner ℂ (toLp 2 (Y *ᵥ u₁)) (toLp 2 u₁) := by
      simp only [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h : a ∈ s <;> simp [u₁, h]
    rw [e₃]
    nth_rw 1 [e₁]
    nth_rw 1 [e₁]
    rw [mulVec_add, toLp_add, toLp_add, inner_add_left, inner_add_right, inner_add_right]
    ring
  have hi (x y : EuclideanSpace ℂ n) {c : ℝ} (h : ‖x‖ ≤ c) : ‖inner ℂ x y‖ ≤ c * ‖y‖ :=
    (norm_inner_le_norm x y).trans (by gcongr)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [e₂]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (hi _ _ (norm_block_mulVec_le hσ u))
      (hi _ _ (norm_mulVec_le hν _)))) (hi _ _ (norm_mulVec_le hν _))))
        (hi _ _ (norm_mulVec_le hν _))).trans_eq ?_)
  ring

omit [Fintype n] [DecidableEq n] in
/-- The vectors supported in a set of indices form a subspace of at least the expected dimension. -/
@[blueprint "lem:supported-vectors-dimension"
  (title := /-- Vectors with given support -/)
  (statement := /-- The vectors in $\mathbb C^n$ supported in $T$ contain a subspace of dimension at least $|T|$ that consists of such vectors. -/)
  (proof := /-- They are the kernel of the restriction to $T^c$. Use the rank–nullity formula. -/)
  (latexEnv := "lemma")]
private theorem exists_submodule_supported [Finite n] (t : Finset n) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ n), #t ≤ Module.finrank ℂ W ∧
      ∀ x ∈ W, ∀ a ∉ t, x a = 0 := by
  classical
  let _ := Fintype.ofFinite n
  let T : EuclideanSpace ℂ n →ₗ[ℂ] ((tᶜ : Finset n) → ℂ) :=
    { toFun := fun x a ↦ x a, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine ⟨T.ker, ?_, fun x hx a ha ↦ congrFun (LinearMap.mem_ker.1 hx) ⟨a, Finset.mem_compl.2 ha⟩⟩
  have h₁ := T.finrank_range_add_finrank_ker
  have h₂ := T.range.finrank_le
  rw [finrank_euclideanSpace] at h₁
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_compl] at h₂
  have := Finset.card_le_univ t
  omega

/-- The form of `diagonal V + Y` for vectors supported where `V ≤ E₀`, or where `E₀ ≤ V`. The sign
`ε` selects the case. -/
@[blueprint "lem:one-sided-form-bound"
  (title := /-- One-sided form bound -/)
  (statement := /-- Let $H=\operatorname{diag}(V)+Y$ with $V\in\mathbb R^n$ and $Y\in\mathbb C^{n\times n}$, let $E_0\in\mathbb R$, $r>0$, and let $S$ be a set of indices with $|V_a-E_0|\ge r$ for $a\notin S$. Let $\|Y\|\le\nu\le r/2$, $\|Y_{SS}\|\le\sigma$ and $|\epsilon|=1$, and let $u$ be supported where $\epsilon(V_a-E_0)\le0$. Then $\epsilon\operatorname{Re}\langle(H-E_0)u,u\rangle\le(\sigma+2\nu^2/r)\|u\|^2$. -/)
  (proof := /-- The diagonal part is at most $-rz^2$ with $z=\|u1_{S^c}\|$. Add \cref{lem:block-form-bound} and $2\nu xz\le2\nu^2x^2/r+rz^2/2$, \cref{lem:indicator-norm-sq}. -/)
  (latexEnv := "lemma")]
private theorem mul_re_inner_le {ε : ℝ} (hε : |ε| = 1) (hs : ∀ a ∉ s, r ≤ |V a - E₀|) (hr : 0 < r)
    (hν : ‖Y‖ ≤ ν) (hσ : ‖Y.submatrix ((↑) : s → n) ((↑) : s → n)‖ ≤ σ) (hνr : 2 * ν ≤ r)
    {u : n → ℂ} (hu : ∀ a, u a ≠ 0 → ε * (V a - E₀) ≤ 0) :
    ε * ((inner ℂ (toLp 2 ((diagonal (fun a ↦ (V a : ℂ)) + Y) *ᵥ u)) (toLp 2 u)).re -
      E₀ * ‖toLp 2 u‖ ^ 2) ≤ (σ + 2 * ν ^ 2 / r) * ‖toLp 2 u‖ ^ 2 := by
  have hν0 : 0 ≤ ν := (norm_nonneg _).trans hν
  have h₁ := abs_re_inner_mulVec_le hν hσ u
  set x := ‖toLp 2 ((s : Set n).indicator u)‖
  set z := ‖toLp 2 (((sᶜ : Finset n) : Set n).indicator u)‖ with hz
  have hu2 : ‖toLp 2 u‖ ^ 2 = x ^ 2 + z ^ 2 := by
    rw [norm_sq_indicator, norm_sq_indicator, Finset.sum_add_sum_compl, EuclideanSpace.norm_sq_eq]
  have h₂ : (inner ℂ (toLp 2 ((diagonal (fun a ↦ (V a : ℂ)) + Y) *ᵥ u)) (toLp 2 u)).re -
      E₀ * ‖toLp 2 u‖ ^ 2 = ∑ a, (V a - E₀) * ‖u a‖ ^ 2 +
        (inner ℂ (toLp 2 (Y *ᵥ u)) (toLp 2 u)).re := by
    have h₃ : inner ℂ (toLp 2 (diagonal (fun a ↦ (V a : ℂ)) *ᵥ u)) (toLp 2 u) =
        ((∑ a, V a * ‖u a‖ ^ 2 : ℝ) : ℂ) := by
      rw [PiLp.inner_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change inner ℂ ((diagonal (fun a ↦ (V a : ℂ)) *ᵥ u) a) (u a) = _
      rw [mulVec_diagonal, RCLike.inner_apply, map_mul, Complex.conj_ofReal, mul_left_comm,
        Complex.mul_conj']
      push_cast; rfl
    rw [add_mulVec, toLp_add, inner_add_left, h₃, Complex.add_re, Complex.ofReal_re,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have h₄ : ε * ∑ a, (V a - E₀) * ‖u a‖ ^ 2 ≤ -(r * z ^ 2) := by
    rw [hz, norm_sq_indicator, ← Finset.sum_add_sum_compl s, mul_add, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← zero_add (∑ a ∈ sᶜ, -_)]
    refine add_le_add (Finset.sum_nonpos fun a _ ↦ ?_) (Finset.sum_le_sum fun a ha ↦ ?_)
    · rcases eq_or_ne (u a) 0 with h | h
      · simp [h]
      · rw [← mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg (hu a h) (sq_nonneg _)
    · rcases eq_or_ne (u a) 0 with h | h
      · simp [h]
      · have h₅ : |V a - E₀| = -(ε * (V a - E₀)) := by
          rw [← abs_of_nonpos (hu a h), abs_mul, hε, one_mul]
        have h₆ := hs a (Finset.mem_compl.1 ha)
        rw [← mul_assoc, ← neg_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h₇ : ε * (inner ℂ (toLp 2 (Y *ᵥ u)) (toLp 2 u)).re ≤
      σ * x ^ 2 + 2 * ν * x * z + ν * z ^ 2 :=
    (le_abs_self _).trans (by rw [abs_mul, hε, one_mul]; exact h₁)
  have h₈ : 2 * ν * x * z ≤ 2 * ν ^ 2 / r * x ^ 2 + r / 2 * z ^ 2 := by
    have : 2 * ν ^ 2 / r * x ^ 2 + r / 2 * z ^ 2 - 2 * ν * x * z =
        (2 * ν * x - r * z) ^ 2 / (2 * r) := by
      field_simp; ring
    linarith [show 0 ≤ (2 * ν * x - r * z) ^ 2 / (2 * r) by positivity]
  have hσ0 : 0 ≤ σ := (norm_nonneg _).trans hσ
  rw [h₂, mul_add, hu2]
  have h₉ : 0 ≤ (σ + 2 * ν ^ 2 / r) * z ^ 2 := by positivity
  nlinarith [sq_nonneg z]

/-- If `E₀` is the ordered eigenvalue of `diagonal V` with label `k`, which is what `hk` and `hk'`
say, then the ordered eigenvalue of `diagonal V + Y` with label `k` is within `σ + 2 * ν ^ 2 / r` of
`E₀`. Only the block of `Y` on the indices near `E₀` enters to first order. -/
@[blueprint "lem:diagonal-perturbation-location"
  (title := /-- Location of an eigenvalue near a diagonal matrix -/)
  (statement := /-- Let $H=\operatorname{diag}(V)+Y$ with $V\in\mathbb R^n$ and $Y\in\mathbb C^{n\times n}$, let $E_0\in\mathbb R$, $r>0$, and let $S$ be a set of indices with $|V_a-E_0|\ge r$ for $a\notin S$. Let $Y$ be Hermitian, $\|Y\|\le\nu\le r/2$ and $\|Y_{SS}\|\le\sigma$. Let the index $k$ satisfy $n\le k+\#\{a:V_a\le E_0\}$ and $k<\#\{a:E_0\le V_a\}$. Then $|\lambda_k(H)-E_0|\le\sigma+2\nu^2/r$, with $\lambda_k$ from \cref{def:sorted-eigenvalues}. -/)
  (proof := /-- The matrix $H$ is Hermitian by \cref{lem:real-diagonal-adjoint}. Apply the subspace bounds \cref{lem:eigenvalue-lower-subspace,lem:eigenvalue-upper-subspace} to the vectors supported in $\{V\le E_0\}$ and in $\{V\ge E_0\}$, \cref{lem:supported-vectors-dimension}, with the form bound \cref{lem:one-sided-form-bound}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.abs_sortedEigenvalues_diagonal_add_sub_le (hY : Y.IsHermitian)
    (hs : ∀ a ∉ s, r ≤ |V a - E₀|) (hr : 0 < r)
    (hν : ‖Y‖ ≤ ν) (hσ : ‖Y.submatrix ((↑) : s → n) ((↑) : s → n)‖ ≤ σ) (hνr : 2 * ν ≤ r)
    {k : Fin (Fintype.card n)} (hk : Fintype.card n ≤ k + #{a | V a ≤ E₀})
    (hk' : (k : ℕ) < #{a | E₀ ≤ V a}) :
    |(diagonal (fun a ↦ (V a : ℂ)) + Y).sortedEigenvalues k - E₀| ≤ σ + 2 * ν ^ 2 / r := by
  have hH : (diagonal (fun a ↦ (V a : ℂ)) + Y).IsHermitian :=
    (isHermitian_diagonal_ofReal V).add hY
  rw [hH.sortedEigenvalues_eq, abs_sub_le_iff, sub_le_iff_le_add, sub_le_comm]
  constructor
  · obtain ⟨W, hW, hW'⟩ := exists_submodule_supported (univ.filter fun a ↦ V a ≤ E₀)
    refine LinearMap.IsSymmetric.eigenvalues_le_of_le_finrank _ _ (W := W) (by omega) fun x hx ↦ ?_
    have h := mul_re_inner_le (ε := 1) (by simp) hs hr hν hσ hνr (u := x) fun a ha ↦ by
      have : V a ≤ E₀ := by_contra fun h ↦ ha (hW' x hx a (by simpa using h))
      linarith
    change (inner ℂ (toLp 2 ((diagonal (fun a ↦ (V a : ℂ)) + Y) *ᵥ x)) (toLp 2 x)).re ≤ _
    change _ ≤ _ * ‖toLp 2 x.ofLp‖ ^ 2
    linarith
  · obtain ⟨W, hW, hW'⟩ := exists_submodule_supported (univ.filter fun a ↦ E₀ ≤ V a)
    refine LinearMap.IsSymmetric.le_eigenvalues_of_lt_finrank _ _ (W := W) (by omega) fun x hx ↦ ?_
    have h := mul_re_inner_le (ε := -1) (by simp) hs hr hν hσ hνr (u := x) fun a ha ↦ by
      have : E₀ ≤ V a := by_contra fun h ↦ ha (hW' x hx a (by simpa using h))
      linarith
    change _ ≤ (inner ℂ (toLp 2 ((diagonal (fun a ↦ (V a : ℂ)) + Y) *ᵥ x)) (toLp 2 x)).re
    change _ * ‖toLp 2 x.ofLp‖ ^ 2 ≤ _
    linarith

end Matrix

end

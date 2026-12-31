/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Sign.Defs

import Architect
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import ProbLib.LinearAlgebra.CourantFischer

/-!
# Inertia of Hermitian matrices

The inertia of a Hermitian matrix consists of the numbers of its negative, zero and positive
eigenvalues, counted with multiplicity. We write these three numbers as one function of a sign `s`,
namely `#{i | SignType.sign (hA.eigenvalues i) = s}`.

The file proves that the inertia is invariant under congruence (Sylvester), that it is additive for
a block matrix and the Schur complement of a block (Haynsworth), and deduces a formula for the
number of eigenvalues of a block matrix below a threshold.

Mathlib's `QuadraticForm.sigNeg`, characterised by `sigNeg_isGreatest`, is the index of inertia of a
quadratic form over a linearly ordered ring. This does not cover Hermitian forms over `ℂ`: they are
not quadratic forms over `ℂ`, which has no compatible linear order, and as real quadratic forms on
the underlying real space they have twice the index. So we count eigenvalues over `RCLike` fields.

## Main statements

* `Matrix.IsHermitian.card_sign_eigenvalues_congr`: **Sylvester's law of inertia**.
* `Matrix.IsHermitian.card_sign_eigenvalues_fromBlocks`: **Haynsworth's inertia additivity
  formula**.
* `Matrix.IsHermitian.card_sign_eigenvalues_fromBlocks_sub`: inertia after a scalar shift.

## References

* [R. A. Horn, C. R. Johnson, *Matrix Analysis*, Section 4.5][horn_johnson2013]

## Tags

inertia, Sylvester, Haynsworth, Schur complement, eigenvalue counting
-/

public section

open Module (finrank)
open Finset RCLike
open scoped InnerProductSpace

namespace Matrix.IsHermitian

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {A B : Matrix n n 𝕜}

/-! ### Counting eigenvalues by the characteristic polynomial -/

/-- The number of eigenvalues with a given property, in terms of the roots of the characteristic
polynomial. -/
@[blueprint "lem:count-charpoly"
  (title := /-- Counting by the characteristic polynomial -/)
  (statement := /-- For Hermitian $A$ and a property $p$ of real numbers, the number of eigenvalues of $A$ with property $p$ is the number of roots of the characteristic polynomial, with multiplicity, whose real part has property $p$. -/)
  (proof := /-- The roots of the characteristic polynomial are the eigenvalues. -/)
  (latexEnv := "lemma")]
private theorem card_filter_eigenvalues_eq_countP (hA : A.IsHermitian) (p : ℝ → Prop)
    [DecidablePred p] :
    #{i | p (hA.eigenvalues i)} = (A.charpoly.roots.map re).countP p := by
  rw [hA.roots_charpoly_eq_eigenvalues, Multiset.map_map, Multiset.countP_map]
  simp [Finset.card_def]

/-- The eigenvalues of `a A + b` are `a λ + b`. -/
@[blueprint "lem:count-affine"
  (title := /-- Eigenvalues of an affine function of a matrix -/)
  (statement := /-- Let $A$ be Hermitian with eigenvalues $\lambda_i$, let $a,b\in\mathbb R$ and $B=aA+b$. For every property $p$, the number of eigenvalues of $B$ with property $p$ is $\#\{i:p(a\lambda_i+b)\}$. -/)
  (proof := /-- Diagonalise $A$. Then $B$ is unitarily equivalent to the diagonal matrix with entries $a\lambda_i+b$, which gives its characteristic polynomial. Conclude with \cref{lem:count-charpoly}. -/)
  (latexEnv := "lemma")]
theorem card_filter_eigenvalues_smul_add (hA : A.IsHermitian) (hB : B.IsHermitian) {a b : ℝ}
    (h : B = (a : 𝕜) • A + (b : 𝕜) • 1) (p : ℝ → Prop) [DecidablePred p] :
    #{i | p (hB.eigenvalues i)} = #{i | p (a * hA.eigenvalues i + b)} := by
  have hd : diagonal (fun i ↦ ((a * hA.eigenvalues i + b : ℝ) : 𝕜)) =
      (a : 𝕜) • diagonal (RCLike.ofReal ∘ hA.eigenvalues) + (b : 𝕜) • (1 : Matrix n n 𝕜) := by
    rw [smul_one_eq_diagonal, ← diagonal_smul, diagonal_add]
    simp
  have hB' : B = Unitary.conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary
      (diagonal fun i ↦ ((a * hA.eigenvalues i + b : ℝ) : 𝕜)) := by
    rw [hd, map_add, map_smul, map_smul, map_one, ← hA.spectral_theorem, h]
  have hroots : B.charpoly.roots =
      Multiset.map (fun i ↦ ((a * hA.eigenvalues i + b : ℝ) : 𝕜)) univ.val := by
    rw [hB', Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc,
      Unitary.coe_star_mul_self, one_mul, charpoly_diagonal,
      Polynomial.roots_prod _ _ (prod_ne_zero_iff.2 fun i _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rw [hB.card_filter_eigenvalues_eq_countP, hroots, Multiset.map_map, Multiset.countP_map]
  simp [Finset.card_def]

/-- The eigenvalues of a block diagonal matrix are those of the blocks. -/
@[blueprint "lem:count-block-diagonal"
  (title := /-- Eigenvalues of a block diagonal matrix -/)
  (statement := /-- For Hermitian $A$ and $D$ and every property $p$, the number of eigenvalues of $\operatorname{diag}(A,D)$ with property $p$ is the sum of the corresponding numbers for $A$ and $D$. -/)
  (proof := /-- The characteristic polynomial is the product of those of $A$ and $D$. Use \cref{lem:count-charpoly}. -/)
  (latexEnv := "lemma")]
theorem card_filter_eigenvalues_fromBlocks_zero {D : Matrix m m 𝕜} (hA : A.IsHermitian)
    (hD : D.IsHermitian) (h : (Matrix.fromBlocks A 0 0 D).IsHermitian) (p : ℝ → Prop)
    [DecidablePred p] :
    #{i | p (h.eigenvalues i)} = #{i | p (hA.eigenvalues i)} + #{i | p (hD.eigenvalues i)} := by
  rw [h.card_filter_eigenvalues_eq_countP, hA.card_filter_eigenvalues_eq_countP,
    hD.card_filter_eigenvalues_eq_countP, charpoly_fromBlocks_zero₁₂, Polynomial.roots_mul
      (mul_ne_zero A.charpoly_monic.ne_zero D.charpoly_monic.ne_zero), Multiset.map_add,
    Multiset.countP_add]

/-! ### Sylvester's law of inertia -/

/-- A form pulled back along an injective map has at most as many negative eigenvalues. -/
@[blueprint "lem:negative-count-pullback"
  (title := /-- Negative eigenvalues of a pulled back form -/)
  (statement := /-- Let $A\in\mathbb K^{n\times n}$ be Hermitian, let $V\in\mathbb K^{n\times m}$ have trivial kernel, and let $B=V^*AV$. Then $B$ has at most as many negative eigenvalues as $A$. -/)
  (proof := /-- By \cref{thm:count-below-greatest} there is a subspace whose dimension is the number of negative eigenvalues of $B$, on which the form of $B$ is negative definite. By \cref{lem:form-congruence} the form of $A$ is negative definite on its image under $V$, which has the same dimension. Use \cref{thm:count-below-greatest} for $A$, and \cref{lem:card-eigenvalues-reindex}. -/)
  (latexEnv := "lemma")]
theorem card_eigenvalues_neg_le (hA : A.IsHermitian) {B : Matrix m m 𝕜} (hB : B.IsHermitian)
    {V : Matrix n m 𝕜} (hV : Function.Injective V.mulVec) (h : Vᴴ * A * V = B) :
    #{i | hB.eigenvalues i < 0} ≤ #{i | hA.eigenvalues i < 0} := by
  subst h
  have hV' : Function.Injective (toEuclideanLin V) := fun x y hxy ↦ by
    simp only [toLpLin_apply] at hxy
    exact WithLp.ofLp_injective 2 (hV (WithLp.toLp_injective 2 hxy))
  rw [← card_filter_eigenvalues₀ hB (· < 0), ← card_filter_eigenvalues₀ hA (· < 0)]
  obtain ⟨W, hW, hneg⟩ := ((isSymmetric_toEuclideanLin_iff.2 hB).isGreatest_card_eigenvalues_lt
    finrank_euclideanSpace 0).1
  refine ((isSymmetric_toEuclideanLin_iff.2 hA).isGreatest_card_eigenvalues_lt
    finrank_euclideanSpace 0).2 ⟨W.map (toEuclideanLin V), ?_, ?_⟩
  · rw [← (W.equivMapOfInjective _ hV').finrank_eq, hW]
    rfl
  · rintro _ ⟨x, hx, rfl⟩ hx0
    have := hneg x hx fun h ↦ hx0 (by rw [h, map_zero])
    rw [inner_toEuclideanLin_conjTranspose_mul_mul, zero_mul] at this
    rwa [zero_mul]

/-- **Sylvester's law of inertia** for Hermitian matrices: congruent matrices have the same number
of negative, of zero and of positive eigenvalues. -/
@[blueprint "thm:sylvester"
  (title := /-- Sylvester's law of inertia -/)
  (statement := /-- Let $A$ be a Hermitian matrix over $\mathbb R$ or $\mathbb C$, let $P$ be invertible and $B=P^*AP$. Then $A$ and $B$ have the same number of negative eigenvalues, of zero eigenvalues and of positive eigenvalues, counted with multiplicity. -/)
  (proof := /-- For negative eigenvalues apply \cref{lem:negative-count-pullback} to $P$ and to $P^{-1}$. For positive ones apply this to $-A$ and $-B$ with \cref{lem:count-affine}. The three numbers add up to the dimension. -/)
  (latexEnv := "theorem")]
theorem card_sign_eigenvalues_congr (hA : A.IsHermitian) (hB : B.IsHermitian) {P : Matrix n n 𝕜}
    (hP : IsUnit P) (h : Pᴴ * A * P = B) (s : SignType) :
    #{i | SignType.sign (hB.eigenvalues i) = s} = #{i | SignType.sign (hA.eigenvalues i) = s} := by
  have hPd := (isUnit_iff_isUnit_det P).1 hP
  have hneg {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : Pᴴ * A * P = B) :
      #{i | hB.eigenvalues i < 0} = #{i | hA.eigenvalues i < 0} := by
    refine (hA.card_eigenvalues_neg_le hB (mulVec_injective_of_isUnit hP) h).antisymm
      (hB.card_eigenvalues_neg_le hA (V := P⁻¹)
        (mulVec_injective_of_isUnit ((isUnit_nonsing_inv_iff).2 hP)) ?_)
    rw [← h, conjTranspose_nonsing_inv]
    have hPd' : IsUnit Pᴴ.det := by rw [det_conjTranspose]; exact hPd.star
    rw [Matrix.mul_assoc Pᴴ, nonsing_inv_mul_cancel_left _ _ hPd',
      mul_nonsing_inv_cancel_right _ _ hPd]
  have hpos : #{i | 0 < hB.eigenvalues i} = #{i | 0 < hA.eigenvalues i} := by
    have h' := hneg hA.neg hB.neg (by rw [Matrix.mul_neg, Matrix.neg_mul, h])
    rw [hA.card_filter_eigenvalues_smul_add hA.neg (a := -1) (b := 0) (by simp) (· < 0),
      hB.card_filter_eigenvalues_smul_add hB.neg (a := -1) (b := 0) (by simp) (· < 0)] at h'
    simpa using h'
  have hsum {A : Matrix n n 𝕜} (hA : A.IsHermitian) : #{i | hA.eigenvalues i = 0} =
      Fintype.card n - #{i | hA.eigenvalues i < 0} - #{i | 0 < hA.eigenvalues i} := by
    have h₁ := card_filter_add_card_filter_not (s := univ) (hA.eigenvalues · < 0)
    have h₂ := card_filter_add_card_filter_not (s := {i | ¬hA.eigenvalues i < 0})
      (0 < hA.eigenvalues ·)
    simp only [filter_filter, not_lt] at h₁ h₂
    have h₃ : #{i | 0 ≤ hA.eigenvalues i ∧ 0 < hA.eigenvalues i} = #{i | 0 < hA.eigenvalues i} :=
      congrArg card (filter_congr fun i _ ↦ and_iff_right_of_imp le_of_lt)
    have h₄ : #{i | 0 ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 0} = #{i | hA.eigenvalues i = 0} :=
      congrArg card (filter_congr fun i _ ↦ by rw [and_comm, le_antisymm_iff])
    rw [card_univ] at h₁
    omega
  match s with
  | .neg => simpa only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff] using hneg hA hB h
  | .zero =>
    simp only [SignType.zero_eq_zero, sign_eq_zero_iff]
    rw [hsum hA, hsum hB, hneg hA hB h, hpos]
  | .pos => simpa only [SignType.pos_eq_one, sign_eq_one_iff] using hpos

/-! ### Schur complements -/

/-- **Haynsworth's inertia additivity formula**: the inertia of a Hermitian block matrix with an
invertible diagonal block `D` is the sum of the inertias of `D` and of its Schur complement. The
hypothesis `hS` follows from `hM` and `hD` by `Matrix.IsHermitian.fromBlocks₂₂`. -/
@[blueprint "thm:haynsworth"
  (title := /-- Haynsworth's inertia additivity -/)
  (statement := /-- Let $M=\begin{pmatrix}A&K\\K^*&D\end{pmatrix}$ be Hermitian with $D$ invertible, and let $S=A-KD^{-1}K^*$. Then the number of negative eigenvalues of $M$ is the sum of those of $S$ and $D$. The same holds for zero and for positive eigenvalues. -/)
  (proof := /-- With $P=\begin{pmatrix}1&0\\D^{-1}K^*&1\end{pmatrix}$ one has $M=P^*\operatorname{diag}(S,D)P$. Apply \cref{thm:sylvester} and \cref{lem:count-block-diagonal}. -/)
  (latexEnv := "theorem")]
theorem card_sign_eigenvalues_fromBlocks {K : Matrix n m 𝕜} {D : Matrix m m 𝕜}
    (hM : (Matrix.fromBlocks A K Kᴴ D).IsHermitian) (hD : D.IsHermitian) (hu : IsUnit D)
    (hS : (A - K * D⁻¹ * Kᴴ).IsHermitian) (s : SignType) :
    #{i | SignType.sign (hM.eigenvalues i) = s} =
      #{i | SignType.sign (hS.eigenvalues i) = s} +
        #{j | SignType.sign (hD.eigenvalues j) = s} := by
  have hSD : (Matrix.fromBlocks (A - K * D⁻¹ * Kᴴ) 0 0 D).IsHermitian :=
    hS.fromBlocks conjTranspose_zero hD
  rw [← card_filter_eigenvalues_fromBlocks_zero hS hD hSD (SignType.sign · = s)]
  have : Invertible D := hu.invertible
  refine hSD.card_sign_eigenvalues_congr hM (P := Matrix.fromBlocks 1 0 (D⁻¹ * Kᴴ) 1)
    (isUnit_fromBlocks_zero₁₂.2 ⟨isUnit_one, isUnit_one⟩) ?_ s
  rw [fromBlocks_eq_of_invertible₂₂ A K Kᴴ D, fromBlocks_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose, hD.inv.eq, invOf_eq_nonsing_inv]
  simp

/-- **Eigenvalue counting by the Schur complement.** For `x` not an eigenvalue of `D`, the numbers
of eigenvalues of the block matrix below, at and above `x` are the sums of the same numbers for `D`
and of the numbers of negative, zero and positive eigenvalues of the Schur complement at `x`.
The hypothesis `hS` follows from the others by `Matrix.IsHermitian.fromBlocks₂₂`, applied to the
block matrix minus `x`. -/
@[blueprint "thm:schur-counting"
  (title := /-- Counting eigenvalues by the Schur complement -/)
  (statement := /-- Let $M=\begin{pmatrix}A&K\\K^*&D\end{pmatrix}$ be Hermitian, let $x\in\mathbb R$ not be an eigenvalue of $D$, and let $S_x=A-x-K(D-x)^{-1}K^*$. For each sign $s$, $\#\{i:\operatorname{sign}(\lambda_i(M)-x)=s\}=\#\{i:\operatorname{sign}\lambda_i(S_x)=s\}+\#\{j:\operatorname{sign}(\lambda_j(D)-x)=s\}$. -/)
  (proof := /-- Apply \cref{thm:haynsworth} to $M-x$, whose eigenvalues are $\lambda_i(M)-x$ by \cref{lem:count-affine}. The block $D-x$ is invertible. -/)
  (latexEnv := "theorem")]
theorem card_sign_eigenvalues_fromBlocks_sub {K : Matrix n m 𝕜} {D : Matrix m m 𝕜}
    (hM : (Matrix.fromBlocks A K Kᴴ D).IsHermitian) (hD : D.IsHermitian) {x : ℝ}
    (hx : x ∉ spectrum ℝ D)
    (hS : (A - (x : 𝕜) • 1 - K * (D - (x : 𝕜) • 1)⁻¹ * Kᴴ).IsHermitian) (s : SignType) :
    #{i | SignType.sign (hM.eigenvalues i - x) = s} =
      #{i | SignType.sign (hS.eigenvalues i) = s} +
        #{j | SignType.sign (hD.eigenvalues j - x) = s} := by
  have hblock : Matrix.fromBlocks A K Kᴴ D - (x : 𝕜) • 1 =
      Matrix.fromBlocks (A - (x : 𝕜) • 1) K Kᴴ (D - (x : 𝕜) • 1) := by
    rw [← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [sub_eq_add_neg]
  have hx1 : ((x : 𝕜) • (1 : Matrix m m 𝕜)).IsHermitian := isHermitian_one.smul (conj_ofReal x)
  have hM' : (Matrix.fromBlocks (A - (x : 𝕜) • 1) K Kᴴ (D - (x : 𝕜) • 1)).IsHermitian :=
    hblock ▸ hM.sub (isHermitian_one.smul (conj_ofReal x))
  have hu : IsUnit (D - (x : 𝕜) • (1 : Matrix m m 𝕜)) := by
    rw [spectrum.notMem_iff, ← IsUnit.neg_iff, neg_sub, Algebra.algebraMap_eq_smul_one,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)] at hx
    exact hx
  have key := card_sign_eigenvalues_fromBlocks hM' (hD.sub hx1) hu hS s
  rw [hM.card_filter_eigenvalues_smul_add hM' (a := 1) (b := -x)
      (by rw [← hblock]; simp [sub_eq_add_neg]) (SignType.sign · = s),
    hD.card_filter_eigenvalues_smul_add (hD.sub hx1) (a := 1) (b := -x)
      (by simp [sub_eq_add_neg]) (SignType.sign · = s)] at key
  simpa only [one_mul, ← sub_eq_add_neg] using key

end Matrix.IsHermitian

end

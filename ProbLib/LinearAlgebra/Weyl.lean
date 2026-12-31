/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import ProbLib.LinearAlgebra.CourantFischer

import Architect
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Convex.Birkhoff

/-!
# Perturbation of ordered eigenvalues

This file bounds the change of the ordered eigenvalues `λ₀ ≥ λ₁ ≥ ⋯` of a Hermitian matrix
(`Matrix.IsHermitian.eigenvalues₀`) under additive perturbations, under perturbations of small rank
and under passing to a principal submatrix. All bounds follow from the Courant–Fischer theorem,
except the Hoffman–Wielandt inequality, which follows from Birkhoff's theorem.

`Matrix.IsHermitian.eigenvalues₀` takes a proof that the matrix is Hermitian. For probability it is
convenient to have a function of the matrix alone. `Matrix.sortedEigenvalues A` is the decreasing
list of eigenvalues of the Hermitian part `(A + Aᴴ) / 2` of an arbitrary square matrix `A`. It is
`1`-Lipschitz on all matrices, and equals `eigenvalues₀` on Hermitian ones.

## Main definitions

* `Matrix.sortedEigenvalues`: the ordered eigenvalues of the Hermitian part.

## Main statements

* `Matrix.IsHermitian.eigenvalues₀_add_le`, `Matrix.IsHermitian.le_eigenvalues₀_add`: **Weyl's
  inequalities**.
* `Matrix.IsHermitian.abs_eigenvalues₀_sub_le`: `|λᵢ(A) - λᵢ(B)| ≤ ‖A - B‖`.
* `Matrix.lipschitzWith_sortedEigenvalues`, `Matrix.continuous_sortedEigenvalues`,
  `Matrix.measurable_sortedEigenvalues`.
* `Matrix.abs_sortedEigenvalues_le_norm`: `|λᵢ(A)| ≤ ‖A‖`.
* `Matrix.sortedEigenvalues_conj`: invariance under unitary conjugation.
* `Matrix.IsHermitian.eigenvalues₀_submatrix_le`, `Matrix.IsHermitian.eigenvalues₀_le_submatrix`:
  **Cauchy interlacing**.
* `Matrix.IsHermitian.abs_card_eigenvalues_sub_le_rank`: a perturbation of rank `r` changes the
  number of eigenvalues in a lower set by at most `r`.
* `Matrix.IsHermitian.sum_sq_eigenvalues₀_sub_le`: the **Hoffman–Wielandt inequality**, and its
  consequence `Matrix.IsHermitian.sq_eigenvalues₀_sub_le` for one eigenvalue.

## References

* [R. A. Horn, C. R. Johnson, *Matrix Analysis*, Sections 4.3 and 6.3][horn_johnson2013]

## Tags

eigenvalue, Weyl inequality, interlacing, Hoffman–Wielandt inequality, low rank perturbation
-/

@[expose] public section

open Module (finrank)
open Finset RCLike
open scoped InnerProductSpace

/-! ### Symmetric operators -/

namespace LinearMap.IsSymmetric

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {R S T : E →ₗ[𝕜] E} {m n : ℕ}

/-- **Weyl's inequality** for symmetric operators: if the form of `R` is at most the sum of the
forms of `S` and `T`, for instance if `R = S + T`, then `λ_k(R) ≤ λ_i(S) + λ_j(T)` for
`i + j ≤ k`. -/
@[blueprint "lem:weyl-operator-upper"
  (title := /-- Weyl's inequality for operators, upper bound -/)
  (statement := /-- Let $R,S,T$ be symmetric operators with $\operatorname{Re}\langle Rx,x\rangle\le\operatorname{Re}\langle Sx,x\rangle+\operatorname{Re}\langle Tx,x\rangle$ for all $x$. If $i+j\le k$, then $\lambda_k(R)\le\lambda_i(S)+\lambda_j(T)$. -/)
  (proof := /-- By \cref{thm:eigenvalues-le-iff} there are subspaces of codimension $i$ and $j$ on which the forms of $S$ and $T$ are at most $\lambda_i(S)\|x\|^2$ and $\lambda_j(T)\|x\|^2$. Their intersection has codimension at most $i+j\le k$ by \cref{lem:finrank-inf}, so \cref{lem:eigenvalue-upper-subspace} applies to $R$. -/)
  (latexEnv := "lemma")]
theorem eigenvalues_le_add (hR : R.IsSymmetric) (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hn : finrank 𝕜 E = n) (h : ∀ x, re ⟪R x, x⟫_𝕜 ≤ re ⟪S x, x⟫_𝕜 + re ⟪T x, x⟫_𝕜)
    {i j k : Fin n} (hijk : (i + j : ℕ) ≤ k) :
    hR.eigenvalues hn k ≤ hS.eigenvalues hn i + hT.eigenvalues hn j := by
  obtain ⟨U, hU, hUS⟩ := (hS.eigenvalues_le_iff hn).1 (le_refl (hS.eigenvalues hn i))
  obtain ⟨W, hW, hWT⟩ := (hT.eigenvalues_le_iff hn).1 (le_refl (hT.eigenvalues hn j))
  have hd := Submodule.finrank_add_finrank_le_finrank_inf_add_finrank U W
  refine hR.eigenvalues_le_of_le_finrank hn (W := U ⊓ W) (by omega) fun x hx ↦ ?_
  rw [add_mul]
  exact (h x).trans (add_le_add (hUS x hx.1) (hWT x hx.2))

/-- **Weyl's inequality** for symmetric operators, lower bound: if the form of `R` is at least the
sum of the forms of `S` and `T`, then `λ_i(S) + λ_j(T) ≤ λ_k(R)` for `n + k ≤ i + j + 1`. -/
@[blueprint "lem:weyl-operator-lower"
  (title := /-- Weyl's inequality for operators, lower bound -/)
  (statement := /-- Let $R,S,T$ be symmetric operators on an $n$-dimensional space with $\operatorname{Re}\langle Rx,x\rangle\ge\operatorname{Re}\langle Sx,x\rangle+\operatorname{Re}\langle Tx,x\rangle$ for all $x$. If $n+k\le i+j+1$, then $\lambda_i(S)+\lambda_j(T)\le\lambda_k(R)$. -/)
  (proof := /-- By \cref{thm:le-eigenvalues-iff} there are subspaces of dimension $i+1$ and $j+1$ on which the forms are at least $\lambda_i(S)\|x\|^2$ and $\lambda_j(T)\|x\|^2$. Their intersection has dimension at least $i+j+2-n>k$ by \cref{lem:finrank-inf}, so \cref{lem:eigenvalue-lower-subspace} applies to $R$. -/)
  (latexEnv := "lemma")]
theorem add_le_eigenvalues (hR : R.IsSymmetric) (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hn : finrank 𝕜 E = n) (h : ∀ x, re ⟪S x, x⟫_𝕜 + re ⟪T x, x⟫_𝕜 ≤ re ⟪R x, x⟫_𝕜)
    {i j k : Fin n} (hijk : (n + k : ℕ) ≤ i + j + 1) :
    hS.eigenvalues hn i + hT.eigenvalues hn j ≤ hR.eigenvalues hn k := by
  obtain ⟨U, hU, hUS⟩ := (hS.le_eigenvalues_iff hn).1 (le_refl (hS.eigenvalues hn i))
  obtain ⟨W, hW, hWT⟩ := (hT.le_eigenvalues_iff hn).1 (le_refl (hT.eigenvalues hn j))
  have hd := Submodule.finrank_add_finrank_le_finrank_inf_add_finrank U W
  refine hR.le_eigenvalues_of_lt_finrank hn (W := U ⊓ W) (by omega) fun x hx ↦ ?_
  rw [add_mul]
  exact (add_le_add (hUS x hx.1) (hWT x hx.2)).trans (h x)

/-- The ordered eigenvalues of symmetric operators are `1`-Lipschitz in the operator norm. -/
@[blueprint "lem:weyl-operator-norm"
  (title := /-- Eigenvalues are Lipschitz, for operators -/)
  (statement := /-- For symmetric operators $S,T$ and every $i$, $|\lambda_i(S)-\lambda_i(T)|\le\|S-T\|$. -/)
  (proof := /-- The forms differ by at most $\|S-T\|\|x\|^2$. Use this on the subspace that \cref{thm:le-eigenvalues-iff} gives for $\lambda_i(S)$, and exchange $S$ and $T$. -/)
  (latexEnv := "lemma")]
theorem abs_eigenvalues_sub_le (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hn : finrank 𝕜 E = n) (i : Fin n) :
    |hS.eigenvalues hn i - hT.eigenvalues hn i| ≤ ‖(S - T).toContinuousLinearMap‖ := by
  have key {S T : E →ₗ[𝕜] E} (hS : S.IsSymmetric) (hT : T.IsSymmetric) :
      hS.eigenvalues hn i - ‖(S - T).toContinuousLinearMap‖ ≤ hT.eigenvalues hn i := by
    obtain ⟨W, hW, h⟩ := (hS.le_eigenvalues_iff hn).1 (le_refl (hS.eigenvalues hn i))
    refine (hT.le_eigenvalues_iff hn).2 ⟨W, hW, fun x hx ↦ ?_⟩
    have h₁ : re ⟪(S - T) x, x⟫_𝕜 ≤ ‖(S - T).toContinuousLinearMap‖ * ‖x‖ ^ 2 := by
      refine (re_inner_le_norm _ _).trans ?_
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((S - T).toContinuousLinearMap.le_opNorm x) (norm_nonneg x)
    rw [LinearMap.sub_apply, inner_sub_left, map_sub] at h₁
    linarith [h x hx]
  have h₂ := key hT hS
  rw [← neg_sub S T, map_neg, norm_neg] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith [key hS hT], by linarith⟩

/-- **Interlacing**, upper bound: the eigenvalues of a compression are at most those of the
operator. -/
@[blueprint "lem:interlacing-operator-upper"
  (title := /-- Interlacing for compressions of operators, upper bound -/)
  (statement := /-- Let $\iota\colon F\to E$ be a linear isometry, and let $S$ on $F$ and $T$ on $E$ be symmetric with $\operatorname{Re}\langle Sx,x\rangle\le\operatorname{Re}\langle T\iota x,\iota x\rangle$. If $j\le i$, then $\lambda_i(S)\le\lambda_j(T)$. -/)
  (proof := /-- Transport the subspace that \cref{thm:le-eigenvalues-iff} gives for $\lambda_i(S)$ by $\iota$, and apply \cref{lem:eigenvalue-lower-subspace} to $T$. -/)
  (latexEnv := "lemma")]
theorem eigenvalues_le_of_isometry {S : F →ₗ[𝕜] F} (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hm : finrank 𝕜 F = m) (hn : finrank 𝕜 E = n) (ι : F →ₗᵢ[𝕜] E)
    (h : ∀ x, re ⟪S x, x⟫_𝕜 ≤ re ⟪T (ι x), ι x⟫_𝕜) {i : Fin m} {j : Fin n} (hij : (j : ℕ) ≤ i) :
    hS.eigenvalues hm i ≤ hT.eigenvalues hn j := by
  obtain ⟨W, hW, hWS⟩ := (hS.le_eigenvalues_iff hm).1 (le_refl (hS.eigenvalues hm i))
  refine hT.le_eigenvalues_of_lt_finrank hn (W := W.map ι.toLinearMap) ?_ ?_
  · rw [← (W.equivMapOfInjective ι.toLinearMap ι.injective).finrank_eq]
    omega
  · rintro _ ⟨x, hx, rfl⟩
    exact (ι.norm_map x).symm ▸ (hWS x hx).trans (h x)

/-- **Interlacing**, lower bound: `λ_j(T) ≤ λ_i(S)` for a compression `S` of `T` if
`j ≥ i + (n - m)`. -/
@[blueprint "lem:interlacing-operator-lower"
  (title := /-- Interlacing for compressions of operators, lower bound -/)
  (statement := /-- Let $\iota\colon F\to E$ be a linear isometry, $m=\dim F$, $n=\dim E$, and let $S$ on $F$ and $T$ on $E$ be symmetric with $\operatorname{Re}\langle T\iota x,\iota x\rangle\le\operatorname{Re}\langle Sx,x\rangle$. If $n+i\le j+m$, then $\lambda_j(T)\le\lambda_i(S)$. -/)
  (proof := /-- Transport the subspace that \cref{thm:eigenvalues-le-iff} gives for $\lambda_i(S)$ by $\iota$, and apply \cref{lem:eigenvalue-upper-subspace} to $T$. -/)
  (latexEnv := "lemma")]
theorem le_eigenvalues_of_isometry {S : F →ₗ[𝕜] F} (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hm : finrank 𝕜 F = m) (hn : finrank 𝕜 E = n) (ι : F →ₗᵢ[𝕜] E)
    (h : ∀ x, re ⟪T (ι x), ι x⟫_𝕜 ≤ re ⟪S x, x⟫_𝕜) {i : Fin m} {j : Fin n}
    (hij : (n + i : ℕ) ≤ j + m) : hT.eigenvalues hn j ≤ hS.eigenvalues hm i := by
  obtain ⟨W, hW, hWS⟩ := (hS.eigenvalues_le_iff hm).1 (le_refl (hS.eigenvalues hm i))
  refine hT.eigenvalues_le_of_le_finrank hn (W := W.map ι.toLinearMap) ?_ ?_
  · rw [← (W.equivMapOfInjective ι.toLinearMap ι.injective).finrank_eq]
    omega
  · rintro _ ⟨x, hx, rfl⟩
    exact (ι.norm_map x).symm ▸ (h x).trans (hWS x hx)

/-- A perturbation of rank `r` shifts the ordered eigenvalues by at most `r` places. -/
@[blueprint "lem:rank-perturbation-operator"
  (title := /-- Low rank perturbation, for operators -/)
  (statement := /-- Let $S,T$ be symmetric and let $r$ be the rank of $S-T$. If $i+r\le j$, then $\lambda_j(S)\le\lambda_i(T)$. -/)
  (proof := /-- Intersect the subspace that \cref{thm:eigenvalues-le-iff} gives for $\lambda_i(T)$ with the kernel of $S-T$. By \cref{lem:finrank-inf} the codimension is at most $i+r$, and $S=T$ there. Apply \cref{lem:eigenvalue-upper-subspace}. -/)
  (latexEnv := "lemma")]
theorem eigenvalues_le_of_finrank_range_sub (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hn : finrank 𝕜 E = n) {i j : Fin n} (hij : i + finrank 𝕜 (S - T).range ≤ j) :
    hS.eigenvalues hn j ≤ hT.eigenvalues hn i := by
  obtain ⟨W, hW, hWT⟩ := (hT.eigenvalues_le_iff hn).1 (le_refl (hT.eigenvalues hn i))
  have hd := Submodule.finrank_add_finrank_le_finrank_inf_add_finrank W (S - T).ker
  have hr := (S - T).finrank_range_add_finrank_ker
  refine hS.eigenvalues_le_of_le_finrank hn (W := W ⊓ (S - T).ker) (by omega) fun x hx ↦ ?_
  rw [show S x = T x from sub_eq_zero.1 (LinearMap.mem_ker.1 hx.2)]
  exact hWT x hx.1

end LinearMap.IsSymmetric

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {A B : Matrix n n 𝕜}

/-! ### Additive perturbations -/

namespace IsHermitian

/-- **Weyl's inequality**: `λ_k(A + B) ≤ λ_i(A) + λ_j(B)` for `i + j ≤ k`, where the eigenvalues
are in decreasing order and the indices start at `0`. -/
@[blueprint "thm:weyl-upper"
  (title := /-- Weyl's inequality -/)
  (statement := /-- Let $A,B$ be Hermitian $n\times n$ matrices with eigenvalues in decreasing order, indexed from $0$. If $i+j\le k<n$, then $\lambda_k(A+B)\le\lambda_i(A)+\lambda_j(B)$. -/)
  (proof := /-- Apply \cref{lem:weyl-operator-upper} to the operators of $A+B$, $A$ and $B$. -/)
  (latexEnv := "theorem")]
theorem eigenvalues₀_add_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j k : Fin (Fintype.card n)} (h : (i + j : ℕ) ≤ k) :
    (hA.add hB).eigenvalues₀ k ≤ hA.eigenvalues₀ i + hB.eigenvalues₀ j :=
  LinearMap.IsSymmetric.eigenvalues_le_add _ _ _ _
    (fun x ↦ by rw [map_add, LinearMap.add_apply, inner_add_left, map_add]) h

/-- **Weyl's inequality**, lower bound: `λ_i(A) + λ_j(B) ≤ λ_k(A + B)` for `n + k ≤ i + j + 1`. -/
@[blueprint "thm:weyl-lower"
  (title := /-- Weyl's inequality, lower bound -/)
  (statement := /-- Let $A,B$ be Hermitian $n\times n$ matrices with eigenvalues in decreasing order, indexed from $0$. If $n+k\le i+j+1$, then $\lambda_i(A)+\lambda_j(B)\le\lambda_k(A+B)$. -/)
  (proof := /-- Apply \cref{lem:weyl-operator-lower} to the operators of $A+B$, $A$ and $B$. -/)
  (latexEnv := "theorem")]
theorem le_eigenvalues₀_add (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j k : Fin (Fintype.card n)} (h : (Fintype.card n + k : ℕ) ≤ i + j + 1) :
    hA.eigenvalues₀ i + hB.eigenvalues₀ j ≤ (hA.add hB).eigenvalues₀ k :=
  LinearMap.IsSymmetric.add_le_eigenvalues _ _ _ _
    (fun x ↦ by rw [map_add, LinearMap.add_apply, inner_add_left, map_add]) h

open scoped Matrix.Norms.L2Operator in
/-- **Weyl's perturbation theorem**: the ordered eigenvalues of Hermitian matrices are
`1`-Lipschitz in the operator norm. -/
@[blueprint "thm:weyl-perturbation"
  (title := /-- Weyl's perturbation theorem -/)
  (statement := /-- For Hermitian $n\times n$ matrices $A,B$ and every $i$, $|\lambda_i(A)-\lambda_i(B)|\le\|A-B\|$, where $\|\cdot\|$ is the operator norm on Euclidean space. -/)
  (proof := /-- Apply \cref{lem:weyl-operator-norm} to the operators of $A$ and $B$. -/)
  (latexEnv := "theorem")]
theorem abs_eigenvalues₀_sub_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i : Fin (Fintype.card n)) : |hA.eigenvalues₀ i - hB.eigenvalues₀ i| ≤ ‖A - B‖ := by
  rw [l2_opNorm_def, LinearEquiv.trans_apply, map_sub]
  exact LinearMap.IsSymmetric.abs_eigenvalues_sub_le _ _ _ i

end IsHermitian

/-! ### Ordered eigenvalues as a function of the matrix -/

/-- The eigenvalues of the Hermitian part `(A + Aᴴ) / 2` of a square matrix `A`, in decreasing
order and with multiplicity. If `A` is Hermitian, these are the eigenvalues of `A`, see
`Matrix.IsHermitian.sortedEigenvalues_eq`. If `A` is not Hermitian, they are in general not related
to the eigenvalues of `A`. -/
@[blueprint "def:sorted-eigenvalues"
  (title := /-- Ordered eigenvalues of an arbitrary matrix -/)
  (statement := /-- For $A\in\mathbb K^{n\times n}$, let $\lambda_0(A)\ge\dots\ge\lambda_{n-1}(A)$ be the eigenvalues of the Hermitian part $\frac12(A+A^*)$. -/)]
noncomputable def sortedEigenvalues (A : Matrix n n 𝕜) : Fin (Fintype.card n) → ℝ :=
  ((isHermitian_add_transpose_self A).smul (IsSelfAdjoint.ofNat (R := 𝕜) 2).inv₀).eigenvalues₀

/-- For Hermitian matrices, `Matrix.sortedEigenvalues` is `Matrix.IsHermitian.eigenvalues₀`. -/
@[blueprint "lem:sorted-eigenvalues-hermitian"
  (title := /-- Ordered eigenvalues of a Hermitian matrix -/)
  (statement := /-- If $A$ is Hermitian, the numbers $\lambda_i(A)$ of \cref{def:sorted-eigenvalues} are the eigenvalues of $A$ in decreasing order. -/)
  (proof := /-- In this case $\frac12(A+A^*)=A$. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.sortedEigenvalues_eq (hA : A.IsHermitian) :
    A.sortedEigenvalues = hA.eigenvalues₀ := by
  have h : (2⁻¹ : 𝕜) • (A + Aᴴ) = A := by
    rw [hA.eq, ← two_smul 𝕜 A, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  unfold sortedEigenvalues
  congr 1

/-- The entries of `Matrix.sortedEigenvalues` are in decreasing order. -/
@[blueprint "lem:sorted-eigenvalues-antitone"
  (title := /-- The ordered eigenvalues decrease -/)
  (statement := /-- The numbers $\lambda_i(A)$ of \cref{def:sorted-eigenvalues} decrease in $i$. -/)
  (proof := /-- This holds for the eigenvalues of the Hermitian part. -/)
  (latexEnv := "lemma")]
theorem sortedEigenvalues_antitone (A : Matrix n n 𝕜) : Antitone A.sortedEigenvalues :=
  IsHermitian.eigenvalues₀_antitone _

open scoped Matrix.Norms.L2Operator in
/-- The ordered eigenvalues are `1`-Lipschitz from all square matrices, with the operator norm, to
`ℝⁿ` with the maximum norm. -/
@[blueprint "cor:sorted-eigenvalues-lipschitz"
  (title := /-- Ordered eigenvalues are Lipschitz -/)
  (statement := /-- For all $A,B\in\mathbb K^{n\times n}$, the numbers of \cref{def:sorted-eigenvalues} satisfy $\max_i|\lambda_i(A)-\lambda_i(B)|\le\|A-B\|$. -/)
  (proof := /-- Apply \cref{thm:weyl-perturbation} to the Hermitian parts. The Hermitian part of $A-B$ has norm at most $\|A-B\|$. -/)
  (latexEnv := "corollary")]
theorem lipschitzWith_sortedEigenvalues :
    LipschitzWith 1 (sortedEigenvalues : Matrix n n 𝕜 → Fin (Fintype.card n) → ℝ) := by
  refine LipschitzWith.mk_one fun A B ↦ (dist_pi_le_iff dist_nonneg).2 fun i ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  refine (IsHermitian.abs_eigenvalues₀_sub_le _ _ i).trans ?_
  have h : (2⁻¹ : 𝕜) • (A + Aᴴ) - (2⁻¹ : 𝕜) • (B + Bᴴ) =
      (2⁻¹ : 𝕜) • ((A - B) + (A - B)ᴴ) := by
    rw [conjTranspose_sub, ← smul_sub, add_sub_add_comm]
  have h₂ : ‖(A - B) + (A - B)ᴴ‖ ≤ 2 * ‖A - B‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [l2_opNorm_conjTranspose, two_mul]
  rw [h, norm_smul, norm_inv, RCLike.norm_two]
  linarith

open scoped Matrix.Norms.L2Operator in
/-- The ordered eigenvalues are bounded by the operator norm. -/
@[blueprint "cor:sorted-eigenvalues-norm"
  (title := /-- Ordered eigenvalues are bounded by the norm -/)
  (statement := /-- For $A\in\mathbb K^{n\times n}$, the numbers of \cref{def:sorted-eigenvalues} satisfy $|\lambda_i(A)|\le\|A\|$. -/)
  (proof := /-- Apply \cref{cor:sorted-eigenvalues-lipschitz} with $B=0$, whose eigenvalues vanish. See also \cref{lem:sorted-eigenvalues-hermitian}. -/)
  (latexEnv := "corollary")]
theorem abs_sortedEigenvalues_le_norm (A : Matrix n n 𝕜) (i : Fin (Fintype.card n)) :
    |A.sortedEigenvalues i| ≤ ‖A‖ := by
  have h₀ : (0 : Matrix n n 𝕜).sortedEigenvalues i = 0 := by
    have h : (isHermitian_zero (n := n) (α := 𝕜)).eigenvalues = 0 :=
      (IsHermitian.eigenvalues_eq_zero_iff _).2 rfl
    rw [isHermitian_zero.sortedEigenvalues_eq]
    simpa [IsHermitian.eigenvalues] using
      congrFun h (Fintype.equivOfCardEq (Fintype.card_fin _) i)
  have h := (dist_le_pi_dist _ _ i).trans (lipschitzWith_sortedEigenvalues.dist_le_mul A 0)
  rwa [Real.dist_eq, h₀, sub_zero, NNReal.coe_one, one_mul, dist_zero_right] at h

/-- The ordered eigenvalues are continuous in the matrix. -/
@[blueprint "cor:sorted-eigenvalues-continuous"
  (title := /-- Ordered eigenvalues are continuous -/)
  (statement := /-- The map $A\mapsto(\lambda_i(A))_i$ of \cref{def:sorted-eigenvalues} is continuous on $\mathbb K^{n\times n}$. -/)
  (proof := /-- It is Lipschitz by \cref{cor:sorted-eigenvalues-lipschitz}, and the operator norm induces the product topology. -/)
  (latexEnv := "corollary")]
theorem continuous_sortedEigenvalues :
    Continuous (sortedEigenvalues : Matrix n n 𝕜 → Fin (Fintype.card n) → ℝ) :=
  open scoped Matrix.Norms.L2Operator in lipschitzWith_sortedEigenvalues.continuous

/-- Unitary conjugation does not change the ordered eigenvalues. -/
@[blueprint "lem:sorted-eigenvalues-conjugation"
  (title := /-- Ordered eigenvalues and conjugation -/)
  (statement := /-- For Hermitian $M$ and unitary $V$, the matrices $VMV^*$ and $M$ have the same ordered eigenvalues, \cref{def:sorted-eigenvalues}. -/)
  (proof := /-- They have the same characteristic polynomial, whose sorted roots are the ordered eigenvalues, see \cref{lem:sorted-eigenvalues-hermitian}. -/)
  (latexEnv := "lemma")]
theorem sortedEigenvalues_conj {V M : Matrix n n 𝕜} (hV : Vᴴ * V = 1) (hM : M.IsHermitian) :
    (V * M * Vᴴ).sortedEigenvalues = M.sortedEigenvalues := by
  have hM' := isHermitian_mul_mul_conjTranspose V hM
  rw [hM.sortedEigenvalues_eq, hM'.sortedEigenvalues_eq]
  have hc : (V * M * Vᴴ).charpoly = M.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  refine List.ofFn_injective ?_
  rw [← hM.sort_roots_charpoly_eq_eigenvalues₀, ← hM'.sort_roots_charpoly_eq_eigenvalues₀, hc]

/-- The ordered eigenvalues are measurable functions of the matrix. -/
@[blueprint "cor:sorted-eigenvalues-measurable"
  (title := /-- Ordered eigenvalues are measurable -/)
  (statement := /-- The map $A\mapsto(\lambda_i(A))_i$ of \cref{def:sorted-eigenvalues} is Borel measurable on $\mathbb K^{n\times n}$. -/)
  (proof := /-- It is continuous by \cref{cor:sorted-eigenvalues-continuous}. -/)
  (latexEnv := "corollary")]
theorem measurable_sortedEigenvalues :
    Measurable (sortedEigenvalues : Matrix n n 𝕜 → Fin (Fintype.card n) → ℝ) :=
  continuous_sortedEigenvalues.measurable

/-! ### Interlacing and low rank perturbations -/

/-- Two finite sequences that dominate each other up to a shift of `r` places have almost as many
terms in a lower set. -/
@[blueprint "lem:count-shift"
  (title := /-- Counting along a shift -/)
  (statement := /-- Let $b_0,\dots,b_{m-1}$ and $a_0,\dots,a_{n-1}$ be real with $a_j\le b_i$ whenever $i+r\le j$, and let $m+r\le n+k$. Then every lower set $L\subset\mathbb R$ satisfies $\#\{i:b_i\in L\}\le\#\{j:a_j\in L\}+k$. -/)
  (proof := /-- The map $i\mapsto i+r$ sends $\{i:b_i\in L\}$ into the union of $\{j:a_j\in L\}$ and $\{n,\dots,n+k-1\}$. -/)
  (latexEnv := "lemma")]
private theorem card_filter_mem_le_add {m n r k : ℕ} {a : Fin n → ℝ} {b : Fin m → ℝ}
    (h : ∀ (i : Fin m) (j : Fin n), (i + r : ℕ) ≤ j → a j ≤ b i)
    (hk : m + r ≤ n + k) {L : Set ℝ} (hL : IsLowerSet L) [DecidablePred (· ∈ L)] :
    #{i | b i ∈ L} ≤ #{j | a j ∈ L} + k := by
  have hinj : Function.Injective fun i : Fin m ↦ (i + r : ℕ) := fun i j hij ↦ by
    simpa [Fin.ext_iff] using hij
  rw [← card_image_of_injective _ hinj, ← card_map Fin.valEmbedding (s := {j | a j ∈ L})]
  refine (card_le_card (t := Finset.map Fin.valEmbedding {j | a j ∈ L} ∪ Ico n (n + k)) ?_).trans
    ((card_union_le _ _).trans_eq (by simp))
  intro l hl
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
  rw [mem_union]
  by_cases hin : (i + r : ℕ) < n
  · exact .inl (mem_map.2 ⟨⟨i + r, hin⟩, mem_filter.2
      ⟨mem_univ _, hL (h i ⟨i + r, hin⟩ le_rfl) (mem_filter.1 hi).2⟩, rfl⟩)
  · exact .inr (mem_Ico.2 ⟨by omega, by omega⟩)

namespace IsHermitian

omit [DecidableEq n] in
/-- The linear isometry of Euclidean spaces given by a matrix with orthonormal columns. -/
@[blueprint "lem:isometry-of-columns"
  (title := /-- Matrices with orthonormal columns -/)
  (statement := /-- If $V^*V=1$, then $x\mapsto Vx$ is a linear isometry of Euclidean spaces. -/)
  (proof := /-- $\|Vx\|^2=\langle V^*Vx,x\rangle=\|x\|^2$ by \cref{lem:form-congruence}. -/)
  (latexEnv := "lemma")]
private theorem exists_linearIsometry {V : Matrix n m 𝕜} (hV : Vᴴ * V = 1) :
    ∃ ι : EuclideanSpace 𝕜 m →ₗᵢ[𝕜] EuclideanSpace 𝕜 n, ∀ x, ι x = toEuclideanLin V x := by
  classical
  refine ⟨⟨toEuclideanLin V, fun x ↦ ?_⟩, fun x ↦ rfl⟩
  have h := inner_toEuclideanLin_conjTranspose_mul_mul 1 V x
  rw [Matrix.mul_one, hV] at h
  simp only [toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h.symm)

/-- **Cauchy interlacing**, upper bound, for a compression `B = Vᴴ * A * V` by a matrix with
orthonormal columns: `λ_i(B) ≤ λ_j(A)` for `j ≤ i`. -/
@[blueprint "thm:interlacing-compression-upper"
  (title := /-- Interlacing for compressions of matrices, upper bound -/)
  (statement := /-- Let $A\in\mathbb K^{n\times n}$ be Hermitian, let $V\in\mathbb K^{n\times m}$ satisfy $V^*V=1$, and let $B=V^*AV$. If $j\le i<m$, then $\lambda_i(B)\le\lambda_j(A)$. -/)
  (proof := /-- Apply \cref{lem:interlacing-operator-upper} to the isometry of \cref{lem:isometry-of-columns}. The forms agree by \cref{lem:form-congruence}. -/)
  (latexEnv := "theorem")]
theorem eigenvalues₀_compression_le (hA : A.IsHermitian) {B : Matrix m m 𝕜} (hB : B.IsHermitian)
    {V : Matrix n m 𝕜} (hV : Vᴴ * V = 1) (h : Vᴴ * A * V = B) {i : Fin (Fintype.card m)}
    {j : Fin (Fintype.card n)} (hij : (j : ℕ) ≤ i) : hB.eigenvalues₀ i ≤ hA.eigenvalues₀ j := by
  subst h
  obtain ⟨ι, hι⟩ := exists_linearIsometry hV
  refine LinearMap.IsSymmetric.eigenvalues_le_of_isometry _ _ _ _ ι (fun x ↦ ?_) hij
  rw [hι, inner_toEuclideanLin_conjTranspose_mul_mul]

/-- **Cauchy interlacing**, lower bound, for a compression `B = Vᴴ * A * V` by a matrix with
orthonormal columns: `λ_j(A) ≤ λ_i(B)` for `j ≥ i + (n - m)`. -/
@[blueprint "thm:interlacing-compression-lower"
  (title := /-- Interlacing for compressions of matrices, lower bound -/)
  (statement := /-- Let $A\in\mathbb K^{n\times n}$ be Hermitian, let $V\in\mathbb K^{n\times m}$ satisfy $V^*V=1$, and let $B=V^*AV$. If $n+i\le j+m$, then $\lambda_j(A)\le\lambda_i(B)$. -/)
  (proof := /-- Apply \cref{lem:interlacing-operator-lower} to the isometry of \cref{lem:isometry-of-columns}. The forms agree by \cref{lem:form-congruence}. -/)
  (latexEnv := "theorem")]
theorem eigenvalues₀_le_compression (hA : A.IsHermitian) {B : Matrix m m 𝕜} (hB : B.IsHermitian)
    {V : Matrix n m 𝕜} (hV : Vᴴ * V = 1) (h : Vᴴ * A * V = B) {i : Fin (Fintype.card m)}
    {j : Fin (Fintype.card n)} (hij : (Fintype.card n + i : ℕ) ≤ j + Fintype.card m) :
    hA.eigenvalues₀ j ≤ hB.eigenvalues₀ i := by
  subst h
  obtain ⟨ι, hι⟩ := exists_linearIsometry hV
  refine LinearMap.IsSymmetric.le_eigenvalues_of_isometry _ _ _ _ ι (fun x ↦ ?_) hij
  rw [hι, inner_toEuclideanLin_conjTranspose_mul_mul]

omit [Fintype m] in
/-- A principal submatrix is the compression by the corresponding columns of the identity. -/
@[blueprint "lem:submatrix-compression"
  (title := /-- Principal submatrices are compressions -/)
  (statement := /-- For an injective map $f$ of index sets, the matrix $V$ with columns $e_{f(i)}$ satisfies $V^*V=1$ and $V^*AV=(A_{f(i)f(j)})_{ij}$. -/)
  (proof := /-- Direct computation of the entries. -/)
  (latexEnv := "lemma")]
private theorem submatrix_eq_compression (A : Matrix n n 𝕜) {f : m → n}
    (hf : Function.Injective f) :
    ((1 : Matrix n n 𝕜).submatrix id f)ᴴ * (1 : Matrix n n 𝕜).submatrix id f = 1 ∧
      ((1 : Matrix n n 𝕜).submatrix id f)ᴴ * A * (1 : Matrix n n 𝕜).submatrix id f =
        A.submatrix f f := by
  constructor
  · rw [conjTranspose_submatrix, conjTranspose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      Matrix.one_mul, submatrix_one _ hf]
  · conv_rhs => rw [← Matrix.mul_one A, ← Matrix.one_mul A,
      submatrix_mul _ _ f id f Function.bijective_id,
      submatrix_mul _ _ f id id Function.bijective_id,
      submatrix_id_id]
    rw [conjTranspose_submatrix, conjTranspose_one]

/-- **Cauchy interlacing theorem**, upper bound: `λ_i(B) ≤ λ_j(A)` for `j ≤ i`, where `B` is the
principal submatrix of `A` selected by the injective map `f`. -/
@[blueprint "cor:cauchy-interlacing-upper"
  (title := /-- Cauchy interlacing, upper bound -/)
  (statement := /-- Let $B$ be an $m\times m$ principal submatrix of a Hermitian $n\times n$ matrix $A$. If $j\le i<m$, then $\lambda_i(B)\le\lambda_j(A)$. -/)
  (proof := /-- This is \cref{thm:interlacing-compression-upper} for the matrix of \cref{lem:submatrix-compression}. -/)
  (latexEnv := "corollary")]
theorem eigenvalues₀_submatrix_le (hA : A.IsHermitian) {f : m → n} (hf : Function.Injective f)
    {i : Fin (Fintype.card m)} {j : Fin (Fintype.card n)} (hij : (j : ℕ) ≤ i) :
    (hA.submatrix f).eigenvalues₀ i ≤ hA.eigenvalues₀ j :=
  hA.eigenvalues₀_compression_le _ (submatrix_eq_compression A hf).1
    (submatrix_eq_compression A hf).2 hij

/-- **Cauchy interlacing theorem**, lower bound: `λ_j(A) ≤ λ_i(B)` for `j ≥ i + (n - m)`, where `B`
is the `m × m` principal submatrix of `A` selected by the injective map `f`. -/
@[blueprint "cor:cauchy-interlacing-lower"
  (title := /-- Cauchy interlacing, lower bound -/)
  (statement := /-- Let $B$ be an $m\times m$ principal submatrix of a Hermitian $n\times n$ matrix $A$. If $n+i\le j+m$, then $\lambda_j(A)\le\lambda_i(B)$. -/)
  (proof := /-- This is \cref{thm:interlacing-compression-lower} for the matrix of \cref{lem:submatrix-compression}. -/)
  (latexEnv := "corollary")]
theorem eigenvalues₀_le_submatrix (hA : A.IsHermitian) {f : m → n} (hf : Function.Injective f)
    {i : Fin (Fintype.card m)} {j : Fin (Fintype.card n)}
    (hij : (Fintype.card n + i : ℕ) ≤ j + Fintype.card m) :
    hA.eigenvalues₀ j ≤ (hA.submatrix f).eigenvalues₀ i :=
  hA.eigenvalues₀_le_compression _ (submatrix_eq_compression A hf).1
    (submatrix_eq_compression A hf).2 hij

/-- Interlacing for counting functions: a principal submatrix has at most as many eigenvalues in a
lower set as the matrix, and at most `n - m` fewer. -/
@[blueprint "cor:interlacing-counting"
  (title := /-- Interlacing of counting functions -/)
  (statement := /-- Let $B$ be an $m\times m$ principal submatrix of a Hermitian $n\times n$ matrix $A$ and let $L\subset\mathbb R$ be a lower set, such as $(-\infty,x)$ or $(-\infty,x]$. Then $\#\{i:\lambda_i(B)\in L\}\le\#\{i:\lambda_i(A)\in L\}\le\#\{i:\lambda_i(B)\in L\}+n-m$. -/)
  (proof := /-- Apply \cref{lem:count-shift} to the inequalities of \cref{cor:cauchy-interlacing-lower,cor:cauchy-interlacing-upper}. The enumeration is irrelevant by \cref{lem:card-eigenvalues-reindex}. -/)
  (latexEnv := "corollary")]
theorem card_eigenvalues_submatrix_mem (hA : A.IsHermitian) {f : m → n}
    (hf : Function.Injective f) {L : Set ℝ} (hL : IsLowerSet L) [DecidablePred (· ∈ L)] :
    #{i | (hA.submatrix f).eigenvalues i ∈ L} ≤ #{i | hA.eigenvalues i ∈ L} ∧
      #{i | hA.eigenvalues i ∈ L} ≤
        #{i | (hA.submatrix f).eigenvalues i ∈ L} + (Fintype.card n - Fintype.card m) := by
  have hmn := Fintype.card_le_of_injective f hf
  simp only [← card_filter_eigenvalues₀ _ (· ∈ L)]
  constructor
  · exact card_filter_mem_le_add (r := Fintype.card n - Fintype.card m) (k := 0)
      (fun i j h ↦ hA.eigenvalues₀_le_submatrix hf (by omega)) (by omega) hL
  · exact card_filter_mem_le_add (r := 0) (fun i j h ↦ hA.eigenvalues₀_submatrix_le hf h)
      (by omega) hL

/-- **Low rank perturbation**: `λ_j(A) ≤ λ_i(B)` for `i + rank (A - B) ≤ j`. -/
@[blueprint "thm:rank-perturbation"
  (title := /-- Low rank perturbation of eigenvalues -/)
  (statement := /-- Let $A,B$ be Hermitian $n\times n$ matrices and $r=\operatorname{rank}(A-B)$. If $i+r\le j<n$, then $\lambda_j(A)\le\lambda_i(B)$. -/)
  (proof := /-- Apply \cref{lem:rank-perturbation-operator} to the operators of $A$ and $B$. -/)
  (latexEnv := "theorem")]
theorem eigenvalues₀_le_of_rank_sub (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j : Fin (Fintype.card n)} (hij : i + (A - B).rank ≤ j) :
    hA.eigenvalues₀ j ≤ hB.eigenvalues₀ i := by
  refine LinearMap.IsSymmetric.eigenvalues_le_of_finrank_range_sub _ _ _ ?_
  rwa [← map_sub, toEuclideanLin_eq_toLin_orthonormal, ← rank_eq_finrank_range_toLin]

/-- **Low rank perturbation of counting functions**: the numbers of eigenvalues of `A` and `B` in a
lower set, such as `Set.Iio x` or `Set.Iic x`, differ by at most `rank (A - B)`. -/
@[blueprint "cor:rank-counting"
  (title := /-- Low rank perturbation of the counting function -/)
  (statement := /-- Let $A,B$ be Hermitian $n\times n$ matrices and let $L\subset\mathbb R$ be a lower set, such as $(-\infty,x)$ or $(-\infty,x]$. Then $|\#\{i:\lambda_i(A)\in L\}-\#\{i:\lambda_i(B)\in L\}|\le\operatorname{rank}(A-B)$. -/)
  (proof := /-- Apply \cref{lem:count-shift} to \cref{thm:rank-perturbation}, for $(A,B)$ and for $(B,A)$. The enumeration is irrelevant by \cref{lem:card-eigenvalues-reindex}. -/)
  (latexEnv := "corollary")]
theorem abs_card_eigenvalues_sub_le_rank (hA : A.IsHermitian) (hB : B.IsHermitian) {L : Set ℝ}
    (hL : IsLowerSet L) [DecidablePred (· ∈ L)] :
    |(#{i | hA.eigenvalues i ∈ L} : ℝ) - #{i | hB.eigenvalues i ∈ L}| ≤ (A - B).rank := by
  have key {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
      #{i | hB.eigenvalues i ∈ L} ≤ #{i | hA.eigenvalues i ∈ L} + (A - B).rank := by
    simp only [← card_filter_eigenvalues₀ _ (· ∈ L)]
    exact card_filter_mem_le_add (fun i j h ↦ hA.eigenvalues₀_le_of_rank_sub hB h) le_rfl hL
  have h₁ : (#{i | hB.eigenvalues i ∈ L} : ℝ) ≤ #{i | hA.eigenvalues i ∈ L} + (A - B).rank :=
    mod_cast key hA hB
  have h₂ : (#{i | hA.eigenvalues i ∈ L} : ℝ) ≤ #{i | hB.eigenvalues i ∈ L} + (B - A).rank :=
    mod_cast key hB hA
  rw [← neg_sub A B, ← neg_one_smul 𝕜 (A - B),
    rank_smul_of_mem_nonZeroDivisors _ (by simp)] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

open scoped ComplexOrder in
/-- **Rank-one perturbation**: adding `v vᴴ` moves every eigenvalue up, but not beyond the next
larger eigenvalue of the original matrix. For the matrix `A - v vᴴ`, exchange the roles. -/
@[blueprint "cor:rank-one-interlacing"
  (title := /-- Rank-one perturbation -/)
  (statement := /-- Let $A$ be Hermitian, $v\in\mathbb K^n$ and $B=A+vv^*$. Then $\lambda_i(A)\le\lambda_i(B)$ for all $i$, and $\lambda_j(B)\le\lambda_i(A)$ for $i<j$. -/)
  (proof := /-- $vv^*$ is positive semidefinite of rank at most one. Use \cref{cor:eigenvalues-mono} and \cref{thm:rank-perturbation}. -/)
  (latexEnv := "corollary")]
theorem eigenvalues₀_add_vecMulVec (hA : A.IsHermitian) (v : n → 𝕜)
    (hB : (A + vecMulVec v (star v)).IsHermitian) :
    hA.eigenvalues₀ ≤ hB.eigenvalues₀ ∧
      ∀ i j, i < j → hB.eigenvalues₀ j ≤ hA.eigenvalues₀ i := by
  refine ⟨hA.eigenvalues₀_mono hB ?_, fun i j hij ↦ hB.eigenvalues₀_le_of_rank_sub hA ?_⟩
  · rw [Matrix.le_iff, add_sub_cancel_left]
    exact posSemidef_vecMulVec_self_star v
  · rw [add_sub_cancel_left]
    exact (Nat.add_le_add_left (rank_vecMulVec_le v (star v)) _).trans hij

/-! ### The Hoffman–Wielandt inequality -/

/-- The Frobenius norm of a Hermitian matrix in terms of two orthonormal bases. -/
@[blueprint "lem:frobenius-two-bases"
  (title := /-- Frobenius norm in two orthonormal bases -/)
  (statement := /-- Let $D$ be Hermitian and let $(u_i)$, $(v_j)$ be orthonormal bases of $\mathbb K^n$. Then $\sum_{ij}|D_{ij}|^2=\sum_{ij}|\langle Du_i,v_j\rangle|^2$. -/)
  (proof := /-- By Parseval's identity, applied three times, both sides equal $\sum_i\|Du_i\|^2$. -/)
  (latexEnv := "lemma")]
private theorem sum_norm_sq_eq_sum_inner {D : Matrix n n 𝕜} (hD : D.IsHermitian)
    (u v : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) :
    ∑ i, ∑ j, ‖D i j‖ ^ 2 = ∑ i, ∑ j, ‖⟪toEuclideanLin D (u i), v j⟫_𝕜‖ ^ 2 := by
  set e := EuclideanSpace.basisFun n 𝕜
  have hDe (i j : n) : D i j = ⟪e i, toEuclideanLin D (e j)⟫_𝕜 := by
    simp [e, EuclideanSpace.inner_single_left, toLpLin_apply]
  calc ∑ i, ∑ j, ‖D i j‖ ^ 2 = ∑ j, ∑ i, ‖⟪e i, toEuclideanLin D (e j)⟫_𝕜‖ ^ 2 := by
        rw [sum_comm]
        simp only [hDe]
    _ = ∑ j, ∑ i, ‖⟪u i, toEuclideanLin D (e j)⟫_𝕜‖ ^ 2 := by
        simp only [OrthonormalBasis.sum_sq_norm_inner_right]
    _ = ∑ i, ∑ j, ‖⟪toEuclideanLin D (u i), e j⟫_𝕜‖ ^ 2 := by
        rw [sum_comm]
        simp only [isSymmetric_toEuclideanLin_iff.2 hD _ _]
    _ = _ := by simp only [OrthonormalBasis.sum_sq_norm_inner_left]

/-- Among all couplings of two similarly ordered families, the diagonal one minimises the
quadratic cost. -/
@[blueprint "lem:doubly-stochastic-cost"
  (title := /-- Quadratic cost of a doubly stochastic matrix -/)
  (statement := /-- Let $a,b\in\mathbb R^n$ be similarly ordered and let $P$ be doubly stochastic. Then $\sum_i(a_i-b_i)^2\le\sum_{ij}(a_i-b_j)^2P_{ij}$. -/)
  (proof := /-- By Birkhoff's theorem $P$ is a convex combination of permutation matrices. For a permutation $\sigma$ the claim $\sum_i(a_i-b_i)^2\le\sum_i(a_i-b_{\sigma(i)})^2$ is the rearrangement inequality. -/)
  (latexEnv := "lemma")]
private theorem sum_sq_sub_le_of_mem_doublyStochastic {a b : n → ℝ} (hab : Monovary a b)
    {P : Matrix n n ℝ} (hP : P ∈ doublyStochastic ℝ n) :
    ∑ i, (a i - b i) ^ 2 ≤ ∑ i, ∑ j, (a i - b j) ^ 2 * P i j := by
  obtain ⟨w, hw₀, hw₁, rfl⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hP
  have hperm (σ : Equiv.Perm n) : ∑ i, (a i - b i) ^ 2 ≤ ∑ i, (a i - b (σ i)) ^ 2 := by
    have h₁ := hab.sum_mul_comp_perm_le_sum_mul (σ := σ)
    have h₂ := Equiv.sum_comp σ fun i ↦ b i ^ 2
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
    linarith
  have hσ (σ : Equiv.Perm n) (i : n) :
      ∑ j, (a i - b j) ^ 2 * σ.permMatrix ℝ i j = (a i - b (σ i)) ^ 2 := by
    simp [PEquiv.toMatrix_apply]
  calc ∑ i, (a i - b i) ^ 2 = ∑ σ, w σ * ∑ i, (a i - b i) ^ 2 := by rw [← sum_mul, hw₁, one_mul]
    _ ≤ ∑ σ, w σ * ∑ i, (a i - b (σ i)) ^ 2 :=
        sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left (hperm σ) (hw₀ σ)
    _ = ∑ σ, ∑ i, ∑ j, (a i - b j) ^ 2 * (w σ * σ.permMatrix ℝ i j) := by
        simp only [← hσ, mul_sum]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [sum_comm]
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]

/-- **Hoffman–Wielandt inequality**: the squared distance between the ordered eigenvalues of two
Hermitian matrices is at most the squared Frobenius norm of the difference. -/
@[blueprint "thm:hoffman-wielandt"
  (title := /-- Hoffman--Wielandt inequality -/)
  (statement := /-- For Hermitian $n\times n$ matrices $A,B$ with eigenvalues in decreasing order, $\sum_i(\lambda_i(A)-\lambda_i(B))^2\le\sum_{ij}|A_{ij}-B_{ij}|^2$. -/)
  (proof := /-- Let $u_i$ and $v_j$ be orthonormal eigenvectors of $A$ and $B$, see \cref{lem:eigenvector-equation}. By \cref{lem:frobenius-two-bases} the right side is $\sum_{ij}(\lambda_i(A)-\lambda_j(B))^2|\langle u_i,v_j\rangle|^2$. The matrix $|\langle u_i,v_j\rangle|^2$ is doubly stochastic, so \cref{lem:doubly-stochastic-cost} applies. -/)
  (latexEnv := "theorem")]
theorem sum_sq_eigenvalues₀_sub_le (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ i, (hA.eigenvalues₀ i - hB.eigenvalues₀ i) ^ 2 ≤ ∑ i, ∑ j, ‖A i j - B i j‖ ^ 2 := by
  set u := hA.eigenvectorBasis
  set v := hB.eigenvectorBasis
  have hinner (i j : n) : ⟪toEuclideanLin (A - B) (u i), v j⟫_𝕜 =
      ((hA.eigenvalues i - hB.eigenvalues j : ℝ) : 𝕜) * ⟪u i, v j⟫_𝕜 := by
    rw [map_sub, LinearMap.sub_apply, inner_sub_left, isSymmetric_toEuclideanLin_iff.2 hB,
      hA.toEuclideanLin_eigenvectorBasis, hB.toEuclideanLin_eigenvectorBasis,
      inner_smul_left, inner_smul_right, conj_ofReal, ofReal_sub, sub_mul]
  have hP : Matrix.of (fun i j ↦ ‖⟪u i, v j⟫_𝕜‖ ^ 2) ∈ doublyStochastic ℝ n := by
    refine mem_doublyStochastic_iff_sum.2 ⟨fun i j ↦ sq_nonneg _, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [of_apply, v.sum_sq_norm_inner_left, u.norm_eq_one, one_pow]
    · simp only [of_apply, u.sum_sq_norm_inner_right, v.norm_eq_one, one_pow]
  have hmono : Monovary hA.eigenvalues hB.eigenvalues := fun i j hij ↦
    hA.eigenvalues₀_antitone (hB.eigenvalues₀_antitone.reflect_lt hij).le
  calc ∑ i, (hA.eigenvalues₀ i - hB.eigenvalues₀ i) ^ 2
      = ∑ i, (hA.eigenvalues i - hB.eigenvalues i) ^ 2 :=
        (Equiv.sum_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
          fun i ↦ (hA.eigenvalues₀ i - hB.eigenvalues₀ i) ^ 2).symm
    _ ≤ ∑ i, ∑ j, (hA.eigenvalues i - hB.eigenvalues j) ^ 2 * ‖⟪u i, v j⟫_𝕜‖ ^ 2 :=
        sum_sq_sub_le_of_mem_doublyStochastic hmono hP
    _ = ∑ i, ∑ j, ‖(A - B) i j‖ ^ 2 := by
        rw [sum_norm_sq_eq_sum_inner (hA.sub hB) u v]
        simp only [hinner, norm_mul, norm_ofReal, mul_pow, sq_abs]
    _ = _ := rfl

/-- Each ordered eigenvalue is `1`-Lipschitz in the Frobenius norm. -/
@[blueprint "cor:eigenvalue-frobenius"
  (title := /-- Frobenius bound for one eigenvalue -/)
  (statement := /-- For Hermitian $n\times n$ matrices $A,B$ and every $k$, $(\lambda_k(A)-\lambda_k(B))^2\le\sum_{ij}|A_{ij}-B_{ij}|^2$. -/)
  (proof := /-- Keep one term of the sum in \cref{thm:hoffman-wielandt}. -/)
  (latexEnv := "corollary")]
theorem sq_eigenvalues₀_sub_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card n)) :
    (hA.eigenvalues₀ k - hB.eigenvalues₀ k) ^ 2 ≤ ∑ i, ∑ j, ‖A i j - B i j‖ ^ 2 :=
  (single_le_sum (f := fun k ↦ (hA.eigenvalues₀ k - hB.eigenvalues₀ k) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ k)).trans (hA.sum_sq_eigenvalues₀_sub_le hB)

end IsHermitian

end Matrix

end

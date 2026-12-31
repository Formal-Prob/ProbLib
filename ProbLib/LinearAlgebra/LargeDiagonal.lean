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
import ProbLib.LinearAlgebra.OperatorNorm

/-!
# Large diagonal entries

Let `M = diagonal D + Y` be a Hermitian matrix, and suppose that outside a set `I` of indices every
entry of `D` is at least `L` or at most `-L`, where `L` is large compared with `Y` and with the
entries of `D` on `I`. Then the block of `M` on `I` has almost the same eigenvalues as `M`; only the
labels are shifted, by the number of large positive entries. So one can add rows and columns to a
matrix in order to give an eigenvalue a prescribed label.

## Main statements

* `Matrix.abs_sortedEigenvalues_sub_submatrix_le`: the error is at most `2 * y ^ 2 / L` if
  `‖Y‖ ≤ y`.

## Tags

matrix, eigenvalue, Schur complement, interlacing
-/

public section

open Finset WithLp
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {D : m → ℝ} {Y : Matrix m m 𝕜} {e : n → m} {y L R : ℝ}

omit [DecidableEq m] [DecidableEq n] in
/-- The vectors that vanish on `S` and whose restriction along `e` lies in a given subspace. -/
@[blueprint "lem:restricted-vectors-dimension"
  (title := /-- Vectors with a given restriction -/)
  (statement := /-- Let $e\colon n\to m$ be a map of finite sets, $W_0\subset\mathbb K^n$ a subspace and $S\subset m$. The vectors $x\in\mathbb K^m$ with $x|_S=0$ and $x\circ e\in W_0$ form a subspace of dimension at least $|m|-|S|-(|n|-\dim W_0)$. -/)
  (proof := /-- It is the kernel of a linear map to $\mathbb K^n/W_0\times\mathbb K^S$. Use the rank–nullity formula. -/)
  (latexEnv := "lemma")]
private theorem exists_submodule_comp (e : n → m) (W₀ : Submodule 𝕜 (EuclideanSpace 𝕜 n))
    (S : Finset m) : ∃ W : Submodule 𝕜 (EuclideanSpace 𝕜 m),
      Fintype.card m + Module.finrank 𝕜 W₀ ≤ Module.finrank 𝕜 W + #S + Fintype.card n ∧
        ∀ x ∈ W, (∀ a ∈ S, x a = 0) ∧ toLp 2 (fun i ↦ x (e i)) ∈ W₀ := by
  let T₁ : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 n :=
    { toFun := fun x ↦ toLp 2 fun i ↦ x (e i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let T₂ : EuclideanSpace 𝕜 m →ₗ[𝕜] (S → 𝕜) :=
    { toFun := fun x a ↦ x a, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let T := (W₀.mkQ ∘ₗ T₁).prod T₂
  refine ⟨T.ker, ?_, fun x hx ↦ ?_⟩
  · have h₁ := T.finrank_range_add_finrank_ker
    have h₂ := T.range.finrank_le
    have h₃ := W₀.finrank_quotient_add_finrank
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h₂
    rw [finrank_euclideanSpace] at h₁ h₃
    omega
  · have h : (W₀.mkQ (T₁ x), T₂ x) = 0 := LinearMap.mem_ker.1 hx
    exact ⟨fun a ha ↦ congrFun (congrArg Prod.snd h) ⟨a, ha⟩,
      (Submodule.Quotient.mk_eq_zero W₀).1 (congrArg Prod.fst h)⟩

/-- The form of `diagonal D + Y`. -/
@[blueprint "lem:diagonal-add-form"
  (title := /-- Form of a perturbed diagonal matrix -/)
  (statement := /-- For real $D$, $\operatorname{Re}\langle(\operatorname{diag}(D)+Y)x,x\rangle=\sum_aD_a|x_a|^2+\operatorname{Re}\langle Yx,x\rangle$. -/)
  (proof := /-- Expand the inner product in coordinates. -/)
  (latexEnv := "lemma")]
private theorem re_inner_diagonal_add (x : EuclideanSpace 𝕜 m) :
    RCLike.re (inner 𝕜 (toEuclideanLin (diagonal (fun a ↦ (D a : 𝕜)) + Y) x) x) =
      ∑ a, D a * ‖x a‖ ^ 2 + RCLike.re (inner 𝕜 (toEuclideanLin Y x) x) := by
  rw [map_add, LinearMap.add_apply, inner_add_left, map_add]
  congr 1
  rw [PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change RCLike.re (inner 𝕜 ((diagonal (fun a ↦ (D a : 𝕜)) *ᵥ x.ofLp) a) (x a)) = _
  simp only [mulVec_diagonal, RCLike.inner_apply, map_mul, RCLike.conj_ofReal]
  rw [mul_left_comm, RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- The form of a small matrix on a sum of two vectors. -/
@[blueprint "lem:small-form-sum"
  (title := /-- Form of a small matrix on a sum -/)
  (statement := /-- Let $\|Y\|\le y$, $L>0$ and $|\sigma|=1$. Then $\sigma\operatorname{Re}\langle Y(u+v),u+v\rangle\le\sigma\operatorname{Re}\langle Yu,u\rangle+\frac{2y^2}L\|u\|^2+\big(\frac L2+y\big)\|v\|^2$. -/)
  (proof := /-- The cross terms are at most $2y\|u\|\|v\|\le\frac{2y^2}L\|u\|^2+\frac L2\|v\|^2$. -/)
  (latexEnv := "lemma")]
private theorem mul_re_inner_add_le (hY : ‖Y‖ ≤ y) (hL : 0 < L) {σ : ℝ} (hσ : |σ| = 1)
    (u v : EuclideanSpace 𝕜 m) :
    σ * RCLike.re (inner 𝕜 (toEuclideanLin Y (u + v)) (u + v)) ≤
      σ * RCLike.re (inner 𝕜 (toEuclideanLin Y u) u) + 2 * y ^ 2 / L * ‖u‖ ^ 2 +
        (L / 2 + y) * ‖v‖ ^ 2 := by
  have hYb (p q : EuclideanSpace 𝕜 m) :
      σ * RCLike.re (inner 𝕜 (toEuclideanLin Y p) q) ≤ y * ‖p‖ * ‖q‖ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hσ, one_mul]
    refine (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    gcongr
    exact (l2_opNorm_mulVec Y p).trans (by gcongr)
  have h₁ := hYb u v
  have h₂ := hYb v u
  have h₃ := hYb v v
  have h₄ : 2 * (y * ‖u‖ * ‖v‖) ≤ 2 * y ^ 2 / L * ‖u‖ ^ 2 + L / 2 * ‖v‖ ^ 2 := by
    have : 2 * y ^ 2 / L * ‖u‖ ^ 2 + L / 2 * ‖v‖ ^ 2 - 2 * (y * ‖u‖ * ‖v‖) =
        (2 * y * ‖u‖ - L * ‖v‖) ^ 2 / (2 * L) := by field_simp; ring
    have : 0 ≤ (2 * y * ‖u‖ - L * ‖v‖) ^ 2 / (2 * L) := by positivity
    linarith
  rw [map_add, inner_add_left, inner_add_right, inner_add_right]
  simp only [map_add]
  linarith

/-- The form of `diagonal D + Y` for vectors supported on the range of `e` and on indices where
`σ * D ≤ -L`. The sign `σ` selects the case. -/
@[blueprint "lem:large-diagonal-form"
  (title := /-- One-sided form bound with large diagonal entries -/)
  (statement := /-- Let $M=\operatorname{diag}(D)+Y$ with $D$ real, $\|Y\|\le y$, $|\sigma|=1$, $L>0$, and let $e$ be an injection. Let $x$ be a vector such that $\sigma D_a\le-L$ whenever $x_a\ne0$ and $a$ is not in the range of $e$. If $z=x\circ e$ satisfies $\sigma\operatorname{Re}\langle M_{ee}z,z\rangle\le c\|z\|^2$ and $-\frac L2+y\le c$, then $\sigma\operatorname{Re}\langle Mx,x\rangle\le(c+\frac{2y^2}L)\|x\|^2$. -/)
  (proof := /-- Write $x=u+v$ with $u$ supported on the range of $e$, and use \cref{lem:diagonal-add-form,lem:small-form-sum}. The diagonal part of the form of $v$ is at most $-L\|v\|^2$. -/)
  (latexEnv := "lemma")]
private theorem mul_re_inner_le_of_large (he : e.Injective) (hY : ‖Y‖ ≤ y) (hL : 0 < L) {σ c : ℝ}
    (hσ : |σ| = 1) (hc : -(L / 2) + y ≤ c) {x : EuclideanSpace 𝕜 m}
    (hx : ∀ a, a ∉ Set.range e → x a ≠ 0 → σ * D a ≤ -L)
    (h : σ * RCLike.re (inner 𝕜 (toEuclideanLin
      ((diagonal (fun a ↦ (D a : 𝕜)) + Y).submatrix e e) (toLp 2 fun i ↦ x (e i)))
        (toLp 2 fun i ↦ x (e i))) ≤ c * ‖toLp 2 fun i ↦ x (e i)‖ ^ 2) :
    σ * RCLike.re (inner 𝕜 (toEuclideanLin (diagonal (fun a ↦ (D a : 𝕜)) + Y) x) x) ≤
      (c + 2 * y ^ 2 / L) * ‖x‖ ^ 2 := by
  classical
  have hy : 0 ≤ y := (norm_nonneg _).trans hY
  set M := diagonal (fun a ↦ (D a : 𝕜)) + Y with hM
  set z : EuclideanSpace 𝕜 n := toLp 2 fun i ↦ x (e i) with hz
  set u : EuclideanSpace 𝕜 m := toLp 2 ((Set.range e).indicator x) with hu
  set v : EuclideanSpace 𝕜 m := toLp 2 ((Set.range e)ᶜ.indicator x) with hv
  have hxuv : x = u + v := by
    ext a; exact (congrFun (Set.indicator_self_add_compl (Set.range e) x) a).symm
  have hue (i : n) : u (e i) = z i := by simp [hu, hz]
  have hu0 (a : m) (ha : a ∉ Set.range e) : u a = 0 := by
    simp [hu, Set.indicator_of_notMem ha]
  have hform : inner 𝕜 (toEuclideanLin M u) u = inner 𝕜 (toEuclideanLin (M.submatrix e e) z) z := by
    change ∑ a, inner 𝕜 (∑ b, M a b * u b) (u a) =
      ∑ i, inner 𝕜 (∑ k, M (e i) (e k) * z k) (z i)
    refine (Fintype.sum_of_injective e he _ _ (fun a ha ↦ by rw [hu0 a ha, inner_zero_right])
      fun i ↦ ?_).symm
    rw [← Fintype.sum_of_injective e he (fun k ↦ M (e i) (e k) * z k) (fun b ↦ M (e i) b * u b)
      (fun a ha ↦ by rw [hu0 a ha, mul_zero]) fun k ↦ by rw [hue], hue]
  have huz : ‖u‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact (Fintype.sum_of_injective e he _ _
      (fun a ha ↦ by rw [hu0 a ha, norm_zero, zero_pow two_ne_zero]) fun i ↦ by rw [hue]).symm
  have hpt (a : m) : ‖x a‖ ^ 2 = ‖u a‖ ^ 2 + ‖v a‖ ^ 2 := by
    by_cases ha : a ∈ Set.range e <;> simp [hu, hv, ha]
  have hnorm : ‖x‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib, hpt]
  have hv' : σ * ∑ a, D a * ‖v a‖ ^ 2 ≤ -L * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    by_cases ha : a ∈ Set.range e
    · simp [hv, ha]
    by_cases hxa : x a = 0
    · simp [hv, ha, hxa]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hx a ha hxa) (sq_nonneg _)
  rw [← hform, ← huz, re_inner_diagonal_add] at h
  rw [re_inner_diagonal_add]
  have h₁ : ∑ a, D a * ‖x a‖ ^ 2 = ∑ a, D a * ‖u a‖ ^ 2 + ∑ a, D a * ‖v a‖ ^ 2 := by
    simp only [← Finset.sum_add_distrib, hpt, mul_add]
  have h₂ := mul_re_inner_add_le hY hL hσ u v
  rw [← hxuv] at h₂
  have h₇ : (-(L / 2) + y) * ‖v‖ ^ 2 ≤ (c + 2 * y ^ 2 / L) * ‖v‖ ^ 2 := by
    have : 0 ≤ 2 * y ^ 2 / L := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [h₁, hnorm]
  linarith

/-- A subspace on which the form of the block is bounded gives a subspace on which the form of the
matrix is bounded. -/
@[blueprint "lem:large-diagonal-subspace"
  (title := /-- Extension of a subspace -/)
  (statement := /-- Let $M$, $e$, $\sigma$, $c$, $y$ and $L$ be as in \cref{lem:large-diagonal-form}, and let $S$ be a set of indices such that $\sigma D_a\le-L$ for $a\notin S$ outside the range of $e$. If $\sigma\operatorname{Re}\langle M_{ee}z,z\rangle\le c\|z\|^2$ on a subspace $W_0\subset\mathbb K^n$, then $\sigma\operatorname{Re}\langle Mx,x\rangle\le(c+\frac{2y^2}L)\|x\|^2$ on a subspace of dimension at least $|m|-|S|-(|n|-\dim W_0)$. -/)
  (proof := /-- Take the subspace of \cref{lem:restricted-vectors-dimension} and apply \cref{lem:large-diagonal-form}. -/)
  (latexEnv := "lemma")]
private theorem exists_submodule_form_le (he : e.Injective) (hY : ‖Y‖ ≤ y) (hL : 0 < L) {σ c : ℝ}
    (hσ : |σ| = 1) (hc : -(L / 2) + y ≤ c) {S : Finset m}
    (hS : ∀ a ∉ S, a ∉ Set.range e → σ * D a ≤ -L) (W₀ : Submodule 𝕜 (EuclideanSpace 𝕜 n))
    (h : ∀ z ∈ W₀, σ * RCLike.re (inner 𝕜 (toEuclideanLin
      ((diagonal (fun a ↦ (D a : 𝕜)) + Y).submatrix e e) z) z) ≤ c * ‖z‖ ^ 2) :
    ∃ W : Submodule 𝕜 (EuclideanSpace 𝕜 m),
      Fintype.card m + Module.finrank 𝕜 W₀ ≤ Module.finrank 𝕜 W + #S + Fintype.card n ∧
        ∀ x ∈ W, σ * RCLike.re (inner 𝕜 (toEuclideanLin (diagonal (fun a ↦ (D a : 𝕜)) + Y) x) x) ≤
          (c + 2 * y ^ 2 / L) * ‖x‖ ^ 2 := by
  obtain ⟨W, hW, hWx⟩ := exists_submodule_comp e W₀ S
  exact ⟨W, hW, fun x hx ↦ mul_re_inner_le_of_large he hY hL hσ hc
    (fun a ha hxa ↦ hS a (fun h ↦ hxa ((hWx x hx).1 a h)) ha) (h _ (hWx x hx).2)⟩

/-- The eigenvalues of the block. -/
@[blueprint "lem:large-diagonal-block"
  (title := /-- Eigenvalues of the block -/)
  (statement := /-- Let $D$ be real, $|D_{e(i)}|\le R$ for an injection $e$, and $\|Y\|\le y$. Then the eigenvalues of the block of $\operatorname{diag}(D)+Y$ on the range of $e$ are at most $R+y$ in absolute value. -/)
  (proof := /-- The norm of the block is at most $R+y$ by \cref{lem:opnorm-submatrix}. It bounds the eigenvalues by \cref{cor:sorted-eigenvalues-norm,lem:sorted-eigenvalues-hermitian}. -/)
  (latexEnv := "lemma")]
private theorem abs_eigenvalues₀_block_le (he : e.Injective) (hY : ‖Y‖ ≤ y)
    (hR : ∀ i, |D (e i)| ≤ R)
    (hB : ((diagonal (fun a ↦ (D a : 𝕜)) + Y).submatrix e e).IsHermitian)
    (j : Fin (Fintype.card n)) : |hB.eigenvalues₀ j| ≤ R + y := by
  have : Nonempty n := Fintype.card_pos_iff.1 j.pos
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR (Classical.arbitrary n))
  have hnorm : ‖(diagonal (fun a ↦ (D a : 𝕜)) + Y).submatrix e e‖ ≤ R + y := by
    have e₁ : (diagonal (fun a ↦ (D a : 𝕜)) + Y).submatrix e e =
        diagonal (fun i ↦ (D (e i) : 𝕜)) + Y.submatrix e e := by
      ext i k; simp [diagonal_apply, he.eq_iff]
    rw [e₁]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((l2_opNorm_submatrix_le Y he he).trans hY))
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hR0).2 fun i ↦ by simpa using hR i
  rw [← hB.sortedEigenvalues_eq]
  exact (abs_sortedEigenvalues_le_norm _ j).trans hnorm

omit [DecidableEq m] [DecidableEq n] in
/-- The number of the remaining indices. -/
@[blueprint "lem:large-diagonal-count"
  (title := /-- Number of the remaining indices -/)
  (statement := /-- If $e\colon n\to m$ is injective and $P\subset m$ does not meet its range, then $\#\{a:a\notin e(n),a\notin P\}+|P|+|n|=|m|$. -/)
  (proof := /-- Count the three disjoint parts of $m$. -/)
  (latexEnv := "lemma")]
private theorem card_filter_add_card_add_card (he : e.Injective) {P : Finset m}
    [DecidablePred fun a ↦ a ∉ Set.range e ∧ a ∉ P] (hP : ∀ a ∈ P, a ∉ Set.range e) :
    #{a | a ∉ Set.range e ∧ a ∉ P} + #P + Fintype.card n = Fintype.card m := by
  classical
  have h₁ : #(Finset.univ.map ⟨e, he⟩) = Fintype.card n := by simp
  have h₂ : ({a | a ∉ Set.range e ∧ a ∉ P} : Finset m) = (Finset.univ.map ⟨e, he⟩ ∪ P)ᶜ := by
    ext a; simp
  have h₃ : Disjoint (Finset.univ.map ⟨e, he⟩) P := by
    rw [Finset.disjoint_right]
    intro a ha h
    exact hP a ha (by simpa using h)
  have h₄ := Finset.card_compl (Finset.univ.map ⟨e, he⟩ ∪ P)
  have h₅ := Finset.card_le_univ (Finset.univ.map ⟨e, he⟩ ∪ P)
  rw [Finset.card_union_of_disjoint h₃, h₁] at h₄ h₅
  rw [h₂]
  omega

/-- **Large diagonal entries.** Let `M = diagonal D + Y` with `Y` Hermitian and `‖Y‖ ≤ y`, and let
`e` be an injection with `|D| ≤ R` on its range. Suppose that the other entries of `D` are at least
`L` on `P` and at most `-L` outside `P`, with `2 * R + 4 * y ≤ L`. Then the ordered eigenvalue of
`M` with label `#P + j` differs from the ordered eigenvalue with label `j` of the block of `M` on
the range of `e` by at most `2 * y ^ 2 / L`. -/
@[blueprint "thm:large-diagonal-entries"
  (title := /-- Large diagonal entries -/)
  (statement := /-- Let $M=\operatorname{diag}(D)+Y$ be a Hermitian $m\times m$ matrix over $\mathbb R$ or $\mathbb C$ with $D$ real and $\|Y\|\le y$. Let $e\colon\{1,\dots,n\}\to\{1,\dots,m\}$ be an injection with $|D_{e(i)}|\le R$, and let every other index $a$ satisfy $D_a\ge L$ if $a\in P$ and $D_a\le-L$ if $a\notin P$, where $P$ does not meet the range of $e$. If $L>0$ and $2R+4y\le L$, then the ordered eigenvalues, \cref{def:sorted-eigenvalues}, satisfy $|\lambda_{|P|+j}(M)-\lambda_j(M_{ee})|\le\frac{2y^2}L$ for all labels $j$ of $M_{ee}$. -/)
  (proof := /-- Let $\lambda=\lambda_j(M_{ee})$. Then $|\lambda|\le R+y$, by \cref{lem:large-diagonal-block}. By \cref{thm:eigenvalues-le-iff} there is a subspace $W_0$ of dimension $n-j$ on which $M_{ee}\le\lambda$. By \cref{lem:large-diagonal-subspace} with $S=P$ there is a subspace of dimension at least $m-|P|-j$ on which $M\le\lambda+\frac{2y^2}L$. So \cref{lem:eigenvalue-upper-subspace} gives the upper bound. For the lower bound exchange the signs and use \cref{thm:le-eigenvalues-iff,lem:eigenvalue-lower-subspace,lem:large-diagonal-count}. See also \cref{lem:sorted-eigenvalues-hermitian}. -/)
  (latexEnv := "theorem")]
theorem abs_sortedEigenvalues_sub_submatrix_le (he : e.Injective) (hYh : Y.IsHermitian)
    (hY : ‖Y‖ ≤ y) (hL : 0 < L) (hR : ∀ i, |D (e i)| ≤ R) (hRL : 2 * R + 4 * y ≤ L) {P : Finset m}
    (hP : ∀ a ∈ P, a ∉ Set.range e ∧ L ≤ D a)
    (hQ : ∀ a ∉ P, a ∉ Set.range e → D a ≤ -L) {j : Fin (Fintype.card n)}
    {k : Fin (Fintype.card m)} (hk : (k : ℕ) = #P + j) :
    |(diagonal (fun a ↦ (D a : 𝕜)) + Y).sortedEigenvalues k -
      ((diagonal (fun a ↦ (D a : 𝕜)) + Y).submatrix e e).sortedEigenvalues j| ≤ 2 * y ^ 2 / L := by
  classical
  have hM : (diagonal (fun a ↦ (D a : 𝕜)) + Y).IsHermitian :=
    (isHermitian_diagonal_of_self_adjoint _ (by ext a; simp)).add hYh
  have hB := hM.submatrix e
  have hl := abs_le.1 (abs_eigenvalues₀_block_le he hY hR hB j)
  have hc := card_filter_add_card_add_card he fun a ha ↦ (hP a ha).1
  have hS := isSymmetric_toEuclideanLin_iff.2 hM
  have hS' := isSymmetric_toEuclideanLin_iff.2 hB
  have hy : 0 ≤ y := (norm_nonneg _).trans hY
  rw [hM.sortedEigenvalues_eq, hB.sortedEigenvalues_eq]
  refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 ?_, sub_le_comm.1 ?_⟩
  · obtain ⟨W₀, hW₀, hf⟩ := (hS'.eigenvalues_le_iff finrank_euclideanSpace (i := j)
      (c := hB.eigenvalues₀ j)).1 le_rfl
    obtain ⟨W, hW, h⟩ := exists_submodule_form_le (D := D) (c := hB.eigenvalues₀ j) he hY
      hL abs_one (by linarith) (S := P) (fun a ha ha' ↦ by rw [one_mul]; exact hQ a ha ha') W₀
      fun z hz ↦ by rw [one_mul]; exact hf z hz
    refine hS.eigenvalues_le_of_le_finrank finrank_euclideanSpace (W := W) (by omega)
      fun x hx ↦ ?_
    have := h x hx
    rwa [one_mul] at this
  · have hP' (a : m) (ha : a ∉ ({a | a ∉ Set.range e ∧ a ∉ P} : Finset m))
        (ha' : a ∉ Set.range e) : -1 * D a ≤ -L := by
      have : a ∈ P := by
        by_contra h
        exact ha (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha', h⟩)
      linarith [(hP a this).2]
    obtain ⟨W₀, hW₀, hf⟩ := (hS'.le_eigenvalues_iff finrank_euclideanSpace (i := j)
      (c := hB.eigenvalues₀ j)).1 le_rfl
    obtain ⟨W, hW, h⟩ := exists_submodule_form_le (D := D) (c := -hB.eigenvalues₀ j) he hY hL
      (by rw [abs_neg, abs_one]) (by linarith) hP' W₀
      fun z hz ↦ by rw [neg_one_mul, neg_mul]; exact neg_le_neg (hf z hz)
    refine hS.le_eigenvalues_of_lt_finrank finrank_euclideanSpace (W := W) (by omega)
      fun x hx ↦ ?_
    have := h x hx
    rw [neg_one_mul] at this
    linarith

end Matrix

end

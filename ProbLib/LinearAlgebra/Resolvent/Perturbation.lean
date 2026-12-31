/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import ProbLib.LinearAlgebra.Resolvent.Minor

import Architect
import ProbLib.LinearAlgebra.OperatorNorm

/-!
# Perturbation of the Green function

This file compares the Green functions of two matrices: for a small perturbation, by an expansion
to any finite order; for a perturbation of finite rank and for the removal of rows and columns, by
bounds on traces that do not depend on the size of the perturbation; and for general Hermitian
matrices, by Lipschitz bounds.

## Main statements

* `Matrix.greenFunction_add_eq_sum_add`: the expansion of the Green function of `H + V` in powers
  of `V`, with remainder.
* `Matrix.norm_greenFunction_add_apply_le`: bounds on the entries of the Green function of `H + V`.
  They need only the maximum
  `M` of the entries of the Green function of `H` and the sum `s` of the entries of `V`, with
  `M * s < 1`. For a change of one entry pair, `s` is at most twice the size of the change, see
  `Matrix.sum_norm_single_add_single_le`.
* `Matrix.greenFunction_add_vecMulVec`: the Sherman–Morrison formula.
* `Matrix.IsHermitian.norm_trace_greenFunction_add_sub_le_rank`: a Hermitian perturbation of rank
  `r` changes the trace by at most `r / |Im z|`.
* `Matrix.IsHermitian.norm_trace_greenFunction_sub_trace_greenMinor_le`: removing the indices in `S`
  changes the trace by at most `#S / |Im z|`.
* `Matrix.IsHermitian.norm_greenFunction_sub_le`,
  `Matrix.IsHermitian.norm_trace_greenFunction_sub_le`: Lipschitz bounds in `H`.

## Tags

resolvent, Green function, perturbation, Sherman–Morrison formula
-/

public section

open ComplexConjugate Finset

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {H H' V : Matrix n n ℂ} {z w : ℂ}

/-! ### Expansion in powers of the perturbation -/

/-- **Resolvent expansion** to order `m`, with the remainder expressed by the Green function of the
perturbed matrix. -/
@[blueprint "thm:green-expansion"
  (title := /-- Resolvent expansion -/)
  (statement := /-- Let $H-z$ and $H+V-z$ be invertible with inverses $G$ and $G'$, the matrices of \cref{def:green-function}. Then $G'=\sum_{k<m}(-GV)^kG+(-GV)^mG'$ for every $m\in\mathbb N$. -/)
  (proof := /-- Induction on $m$. In each step replace the last $G'$ by $G-GVG'$, which is \cref{lem:green-resolvent-identity-matrix}. -/)
  (latexEnv := "theorem")]
theorem greenFunction_add_eq_sum_add (hz : IsUnit (H - z • (1 : Matrix n n ℂ)))
    (hz' : IsUnit (H + V - z • (1 : Matrix n n ℂ))) (m : ℕ) :
    greenFunction (H + V) z =
      ∑ k ∈ range m, (-(greenFunction H z * V)) ^ k * greenFunction H z +
        (-(greenFunction H z * V)) ^ m * greenFunction (H + V) z := by
  have h : greenFunction (H + V) z =
      greenFunction H z + -(greenFunction H z * V) * greenFunction (H + V) z := by
    have h := greenFunction_sub_greenFunction_eq_mul_sub_mul hz hz'
    rw [add_sub_cancel_left] at h
    rw [neg_mul, ← h]
    abel
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ, add_assoc, mul_assoc, ← mul_add, ← h]
    exact ih

/-- Entries of a product `(A V)^m B` in terms of the largest entries of `A` and `B` and of the sum
of the entries of `V`. -/
@[blueprint "lem:entry-power-bound"
  (title := /-- Entries of the terms of the expansion -/)
  (statement := /-- Let $A,B,V$ be square matrices with $|a_{ij}|\le M$ and $|b_{ij}|\le M'$ for all $i,j$, and $\sum_{i,j}|v_{ij}|\le s$. Then every entry of $(-AV)^mB$ is at most $(Ms)^mM'$ in absolute value. -/)
  (proof := /-- Induction on $m$: an entry of $AVC$ is at most $\sum_{a,b}|a_{ia}||v_{ab}||c_{bj}|$. -/)
  (latexEnv := "lemma")]
theorem norm_neg_mul_pow_mul_apply_le {A B : Matrix n n ℂ} {M M' s : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ M)
    (hB : ∀ i j, ‖B i j‖ ≤ M') (hV : ∑ i, ∑ j, ‖V i j‖ ≤ s) (m : ℕ) (i j : n) :
    ‖((-(A * V)) ^ m * B) i j‖ ≤ (M * s) ^ m * M' := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hA i j)
  induction m generalizing i j with
  | zero => simpa using hB i j
  | succ m ih =>
    set C := (-(A * V)) ^ m * B
    have hC : 0 ≤ (M * s) ^ m * M' := (norm_nonneg _).trans (ih i j)
    rw [pow_succ', mul_assoc, neg_mul, Matrix.neg_apply, norm_neg, mul_assoc, Matrix.mul_apply]
    calc ‖∑ a, A i a * (V * C) a j‖
        ≤ ∑ a, M * ∑ b, ‖V a b‖ * ((M * s) ^ m * M') := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun a _ ↦ ?_)
          rw [norm_mul, Matrix.mul_apply]
          refine mul_le_mul (hA i a) ((norm_sum_le _ _).trans (sum_le_sum fun b _ ↦ ?_))
            (norm_nonneg _) hM
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (ih b j) (norm_nonneg _)
      _ = M * (∑ a, ∑ b, ‖V a b‖) * ((M * s) ^ m * M') := by
          simp only [← sum_mul, ← mul_sum, mul_assoc]
      _ ≤ M * s * ((M * s) ^ m * M') := by gcongr
      _ = _ := by ring

/-- A bound for the entries of the Green function survives a perturbation that is small compared
with its inverse. -/
@[blueprint "prop:green-perturbed-bound"
  (title := /-- Entry bound after a small perturbation -/)
  (statement := /-- Let $H-z$ and $H+V-z$ be invertible with inverses $G$ and $G'$, the matrices of \cref{def:green-function}. If $|G_{ij}|\le M$ for all $i,j$ and $\sum_{i,j}|v_{ij}|\le s$ with $Ms<1$, then $|G'_{ij}|\le M/(1-Ms)$ for all $i,j$. -/)
  (proof := /-- Let $B$ be the largest $|G'_{ij}|$. By \cref{thm:green-expansion} for $m=1$ and \cref{lem:entry-power-bound}, $B\le M+MsB$. -/)
  (latexEnv := "proposition")]
theorem norm_greenFunction_add_apply_le (hz : IsUnit (H - z • (1 : Matrix n n ℂ)))
    (hz' : IsUnit (H + V - z • (1 : Matrix n n ℂ))) {M s : ℝ}
    (hM : ∀ i j, ‖greenFunction H z i j‖ ≤ M) (hV : ∑ i, ∑ j, ‖V i j‖ ≤ s) (hs : M * s < 1)
    (i j : n) : ‖greenFunction (H + V) z i j‖ ≤ M / (1 - M * s) := by
  obtain ⟨p, -, hp⟩ := exists_max_image (univ : Finset (n × n))
    (fun p ↦ ‖greenFunction (H + V) z p.1 p.2‖) ⟨(i, j), mem_univ _⟩
  refine (hp (i, j) (mem_univ _)).trans ?_
  rw [le_div_iff₀ (by linarith)]
  have h := norm_neg_mul_pow_mul_apply_le hM (fun a b ↦ hp (a, b) (mem_univ _)) hV 1 p.1 p.2
  have h1 := congrFun₂ (greenFunction_add_eq_sum_add hz hz' 1) p.1 p.2
  rw [sum_range_one, pow_zero, one_mul, Matrix.add_apply] at h1
  have h2 : ‖greenFunction (H + V) z p.1 p.2‖ ≤
      M + (M * s) ^ 1 * ‖greenFunction (H + V) z p.1 p.2‖ := by
    conv_lhs => rw [h1]
    exact (norm_add_le _ _).trans (add_le_add (hM _ _) h)
  linarith

/-- The size of a change of one entry pair. For `y = conj x` the change is Hermitian. -/
@[blueprint "lem:entry-pair-size"
  (title := /-- Size of a change of one entry pair -/)
  (statement := /-- If $V$ has the entry $x$ at $(a,b)$, the entry $y$ at $(b,a)$ (their sum if $a=b$), and zeros elsewhere, then $\sum_{i,j}|v_{ij}|\le|x|+|y|$. -/)
  (proof := /-- Triangle inequality. -/)
  (latexEnv := "lemma")]
theorem sum_norm_single_add_single_le (a b : n) (x y : ℂ) :
    ∑ i, ∑ j, ‖(single a b x + single b a y) i j‖ ≤ ‖x‖ + ‖y‖ := by
  have h (a b : n) (x : ℂ) : ∑ i, ∑ j, ‖single a b x i j‖ = ‖x‖ := by
    rw [sum_eq_single_of_mem a (mem_univ a) fun i _ hi ↦ by simp [hi.symm],
      sum_eq_single_of_mem b (mem_univ b) fun j _ hj ↦ by simp [hj.symm]]
    simp
  rw [← h a b x, ← h b a y]
  simp only [← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ norm_add_le _ _

/-! ### Perturbations of finite rank -/

omit [DecidableEq n] in
/-- A rank-one matrix absorbs what stands between two copies of it. -/
@[blueprint "lem:rank-one-absorb"
  (title := /-- Products of rank-one matrices -/)
  (statement := /-- For a square matrix $A$ and vectors $u,v$, $uv^{\mathsf T}A\,uv^{\mathsf T}=(v^{\mathsf T}Au)\,uv^{\mathsf T}$. -/)
  (proof := /-- The middle factor $v^{\mathsf T}Au$ is a scalar. -/)
  (latexEnv := "lemma")]
private theorem vecMulVec_mul_mul_vecMulVec (A : Matrix n n ℂ) (u v : n → ℂ) :
    vecMulVec u v * A * vecMulVec u v = (v ⬝ᵥ A *ᵥ u) • vecMulVec u v := by
  rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, ← dotProduct_mulVec]
  ext i j
  simp [vecMulVec_apply]
  ring

/-- For a rank-one perturbation, the denominator in the Sherman–Morrison formula and its analogue
for the perturbed matrix are inverse to each other. -/
@[blueprint "lem:rank-one-denominator"
  (title := /-- Denominator for rank-one perturbations -/)
  (statement := /-- Let $H-z$ and $H+uv^{\mathsf T}-z$ be invertible with inverses $G$ and $G'$, the matrices of \cref{def:green-function}. Then $(1+v^{\mathsf T}Gu)(1-v^{\mathsf T}G'u)=1$. -/)
  (proof := /-- Take the form at $v,u$ in $G-G'=Guv^{\mathsf T}G'$, which is \cref{lem:green-resolvent-identity-matrix}. -/)
  (latexEnv := "lemma")]
theorem one_add_dotProduct_mul_one_sub_dotProduct {u v : n → ℂ}
    (hz : IsUnit (H - z • (1 : Matrix n n ℂ)))
    (hz' : IsUnit (H + vecMulVec u v - z • (1 : Matrix n n ℂ))) :
    (1 + v ⬝ᵥ greenFunction H z *ᵥ u) *
      (1 - v ⬝ᵥ greenFunction (H + vecMulVec u v) z *ᵥ u) = 1 := by
  have h := congrArg (fun A : Matrix n n ℂ ↦ v ⬝ᵥ A *ᵥ u)
    (greenFunction_sub_greenFunction_eq_mul_sub_mul hz hz')
  simp only [add_sub_cancel_left, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, vecMulVec_mulVec,
    mulVec_smul, dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h
  linear_combination h

/-- **Sherman–Morrison formula** for the Green function. It is the rank-one case of the Woodbury
identity, Mathlib's `Matrix.add_mul_mul_inv_eq_sub`. Here the denominator is not assumed to be
nonzero: this follows from the invertibility of both matrices, see
`Matrix.one_add_dotProduct_mul_one_sub_dotProduct`. -/
@[blueprint "thm:sherman-morrison"
  (title := /-- Sherman–Morrison formula -/)
  (statement := /-- Let $H-z$ and $H+uv^{\mathsf T}-z$ be invertible, and let $G$ be the inverse of $H-z$. Then $1+v^{\mathsf T}Gu\ne0$ and $(H+uv^{\mathsf T}-z)^{-1}=G-\frac{Guv^{\mathsf T}G}{1+v^{\mathsf T}Gu}$. The inverses are Green functions in the sense of \cref{def:green-function}. -/)
  (proof := /-- With $G'$ the left-hand side, \cref{lem:green-resolvent-identity-matrix} gives $G'=G-Guv^{\mathsf T}G'$ and, with \cref{lem:rank-one-absorb}, $uv^{\mathsf T}G'=(1-v^{\mathsf T}G'u)uv^{\mathsf T}G$. The scalar factor is $(1+v^{\mathsf T}Gu)^{-1}$ by \cref{lem:rank-one-denominator}. -/)
  (latexEnv := "theorem")]
theorem greenFunction_add_vecMulVec {u v : n → ℂ} (hz : IsUnit (H - z • (1 : Matrix n n ℂ)))
    (hz' : IsUnit (H + vecMulVec u v - z • (1 : Matrix n n ℂ))) :
    greenFunction (H + vecMulVec u v) z = greenFunction H z -
      (1 + v ⬝ᵥ greenFunction H z *ᵥ u)⁻¹ •
        (greenFunction H z * vecMulVec u v * greenFunction H z) := by
  rw [inv_eq_of_mul_eq_one_right (one_add_dotProduct_mul_one_sub_dotProduct hz hz')]
  have h1 := greenFunction_sub_greenFunction_eq_mul_sub_mul hz hz'
  have h2 := greenFunction_sub_greenFunction_eq_mul_sub_mul hz' hz
  rw [add_sub_cancel_left] at h1
  rw [sub_add_cancel_left] at h2
  set G := greenFunction H z
  set G' := greenFunction (H + vecMulVec u v) z
  have h3 : vecMulVec u v * G' = (1 - v ⬝ᵥ G' *ᵥ u) • (vecMulVec u v * G) := by
    have h4 : vecMulVec u v * G' - vecMulVec u v * G =
        -(vecMulVec u v * G' * vecMulVec u v * G) := by
      rw [← mul_sub, h2]
      simp only [mul_neg, neg_mul, mul_assoc]
    rw [sub_smul, one_smul, ← smul_mul_assoc, ← vecMulVec_mul_mul_vecMulVec, sub_eq_add_neg, ← h4]
    abel
  rw [mul_assoc, ← mul_smul_comm, ← h3, ← mul_assoc, ← h1]
  abel

/-- The Ward identity bounds the quadratic form of `G²` by that of `Im G`. -/
@[blueprint "lem:green-square-form"
  (title := /-- Quadratic form of $G^2$ -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z\ne0$, then $|\langle x,G(z)^2x\rangle|\le\operatorname{Im}\langle x,G(z)x\rangle/\operatorname{Im}z$ for every vector $x$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- \cref{lem:ward-form-product} with $w=z$ and $y=x$. The two square roots are equal, and the quotient under them is $\|G(z)x\|^2\ge0$ by \cref{prop:ward-form}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.norm_dotProduct_greenFunction_mul_self_mulVec_le (hH : H.IsHermitian)
    (hz : z.im ≠ 0) (x : n → ℂ) :
    ‖star x ⬝ᵥ (greenFunction H z * greenFunction H z) *ᵥ x‖ ≤
      (star x ⬝ᵥ greenFunction H z *ᵥ x).im / z.im := by
  refine (hH.norm_dotProduct_greenFunction_mul_greenFunction_mulVec_le hz hz x x).trans_eq
    (Real.mul_self_sqrt ?_)
  rw [hH.im_dotProduct_greenFunction_mulVec (hH.isUnit_sub_smul_one hz), mul_div_cancel_left₀ _ hz]
  positivity

omit [Fintype n] [DecidableEq n] in
/-- A real multiple of `x xᴴ` is Hermitian. -/
@[blueprint "lem:rank-one-hermitian"
  (title := /-- Hermitian rank-one matrices -/)
  (statement := /-- For $c\in\mathbb R$ and a vector $x$, the matrix $cxx^*$ is Hermitian. -/)
  (proof := /-- Its entries are $cx_i\overline{x_j}$. -/)
  (latexEnv := "lemma")]
private theorem isHermitian_smul_vecMulVec_star (c : ℝ) (x : n → ℂ) :
    ((c : ℂ) • vecMulVec x (star x)).IsHermitian := by
  ext i j
  simp [vecMulVec_apply, mul_comm]

/-- A Hermitian rank-one perturbation of any size changes the trace of the Green function by at most
`1 / |Im z|`. -/
@[blueprint "prop:trace-rank-one"
  (title := /-- Trace under a rank-one perturbation -/)
  (statement := /-- If $H$ is Hermitian, $\operatorname{Im}z\ne0$, $c\in\mathbb R$ and $x$ is a vector, then $\bigl|\operatorname{tr}(H+cxx^*-z)^{-1}-\operatorname{tr}(H-z)^{-1}\bigr|\le1/|\operatorname{Im}z|$. The inverses are Green functions in the sense of \cref{def:green-function}. -/)
  (proof := /-- The perturbed matrix is Hermitian by \cref{lem:rank-one-hermitian}. By \cref{thm:sherman-morrison} the difference is $-c\langle x,G^2x\rangle/(1+c\langle x,Gx\rangle)$. The numerator is at most $|c||\operatorname{Im}\langle x,Gx\rangle|/|\operatorname{Im}z|$ by \cref{lem:green-square-form}, and the denominator is at least $|c||\operatorname{Im}\langle x,Gx\rangle|$. It is not zero by \cref{lem:rank-one-denominator}. -/)
  (latexEnv := "proposition")]
theorem IsHermitian.norm_trace_greenFunction_add_smul_vecMulVec_sub_le (hH : H.IsHermitian)
    (hz : z.im ≠ 0) (c : ℝ) (x : n → ℂ) :
    ‖(greenFunction (H + (c : ℂ) • vecMulVec x (star x)) z).trace - (greenFunction H z).trace‖ ≤
      |z.im|⁻¹ := by
  have hu := (hH.add (isHermitian_smul_vecMulVec_star c x)).isUnit_sub_smul_one hz
  have hsq := hH.norm_dotProduct_greenFunction_mul_self_mulVec_le hz x
  have hV : (c : ℂ) • vecMulVec x (star x) = vecMulVec ((c : ℂ) • x) (star x) :=
    (smul_vecMulVec _ _ _).symm
  rw [hV] at hu ⊢
  rw [greenFunction_add_vecMulVec (hH.isUnit_sub_smul_one hz) hu, trace_sub, sub_sub_cancel_left,
    norm_neg, trace_smul, trace_mul_cycle, trace_mul_comm, vecMulVec_mul, trace_vecMulVec,
    dotProduct_comm _ (star x ᵥ* _), ← dotProduct_mulVec, mulVec_smul, mulVec_smul, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  set a := star x ⬝ᵥ greenFunction H z *ᵥ x
  set b := star x ⬝ᵥ (greenFunction H z * greenFunction H z) *ᵥ x
  have hden : |c * a.im| ≤ ‖1 + c * a‖ := by simpa using Complex.abs_im_le_norm (1 + c * a)
  have hb : ‖b‖ ≤ |a.im| * |z.im|⁻¹ :=
    (hsq.trans (le_abs_self _)).trans_eq (by rw [abs_div, div_eq_mul_inv])
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_mul_le_iff₀']
  · calc |c| * ‖b‖ ≤ |c| * (|a.im| * |z.im|⁻¹) := by gcongr
      _ = |c * a.im| * |z.im|⁻¹ := by rw [abs_mul, mul_assoc]
      _ ≤ ‖1 + c * a‖ * |z.im|⁻¹ := by gcongr
      _ = _ := by ring
  · refine norm_pos_iff.2 (left_ne_zero_of_mul_eq_one (b := 1 - star x ⬝ᵥ greenFunction
      (H + vecMulVec ((c : ℂ) • x) (star x)) z *ᵥ ((c : ℂ) • x)) ?_)
    have h := one_add_dotProduct_mul_one_sub_dotProduct (hH.isUnit_sub_smul_one hz) hu
    rwa [mulVec_smul (greenFunction H z), dotProduct_smul, smul_eq_mul] at h

/-- A Hermitian perturbation of rank `r` changes the trace of the Green function by at most
`r / |Im z|`. -/
@[blueprint "thm:trace-finite-rank"
  (title := /-- Trace under a perturbation of finite rank -/)
  (statement := /-- If $H$ and $V$ are Hermitian and $\operatorname{Im}z\ne0$, then $\bigl|\operatorname{tr}(H+V-z)^{-1}-\operatorname{tr}(H-z)^{-1}\bigr|\le\operatorname{rank}(V)/|\operatorname{Im}z|$. The inverses are Green functions in the sense of \cref{def:green-function}. -/)
  (proof := /-- Write $V=\sum_k\mu_kv_kv_k^*$ with the eigenvalues and eigenvectors of $V$. Add the terms with $\mu_k\ne0$, whose number is the rank, one after the other and use \cref{prop:trace-rank-one}. All partial sums are Hermitian by \cref{lem:rank-one-hermitian}. -/)
  (latexEnv := "theorem")]
theorem IsHermitian.norm_trace_greenFunction_add_sub_le_rank (hH : H.IsHermitian)
    (hV : V.IsHermitian) (hz : z.im ≠ 0) :
    ‖(greenFunction (H + V) z).trace - (greenFunction H z).trace‖ ≤ V.rank * |z.im|⁻¹ := by
  set P : n → Matrix n n ℂ := fun k ↦
    (hV.eigenvalues k : ℂ) • vecMulVec ⇑(hV.eigenvectorBasis k) (star ⇑(hV.eigenvectorBasis k))
  have key (s : Finset n) : (H + ∑ k ∈ s, P k).IsHermitian ∧
      ‖(greenFunction (H + ∑ k ∈ s, P k) z).trace - (greenFunction H z).trace‖ ≤
        #s * |z.im|⁻¹ := by
    induction s using Finset.induction_on with
    | empty => simp [hH]
    | insert k s hk ih =>
      rw [sum_insert hk, add_comm (P k), ← add_assoc]
      refine ⟨ih.1.add (isHermitian_smul_vecMulVec_star _ _), ?_⟩
      have h := ih.1.norm_trace_greenFunction_add_smul_vecMulVec_sub_le hz (hV.eigenvalues k)
        ⇑(hV.eigenvectorBasis k)
      rw [card_insert_of_notMem hk, Nat.cast_succ, add_one_mul, add_comm (_ * _)]
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h ih.2)
  have hsum : V = ∑ k ∈ univ.filter (hV.eigenvalues · ≠ 0), P k := by
    have h0 (k : n) (_ : k ∈ univ) (hk : P k ≠ 0) : hV.eigenvalues k ≠ 0 :=
      fun h0 ↦ hk (by simp [P, h0])
    rw [sum_filter_of_ne h0]
    conv_lhs => rw [hV.spectral_theorem, Unitary.conjStarAlgAut_apply]
    ext i j
    rw [Matrix.mul_apply, Matrix.sum_apply]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_diagonal, star_apply, eigenvectorUnitary_apply, eigenvectorUnitary_apply]
    simp [P, vecMulVec_apply]
    ring
  have h := (key (univ.filter (hV.eigenvalues · ≠ 0))).2
  rwa [← hsum, ← Fintype.card_subtype, ← hV.rank_eq_card_non_zero_eigs] at h

/-! ### Removal of rows and columns -/

/-- Weighted sums of the diagonal entries change little when indices are removed. -/
@[blueprint "thm:trace-minor-weighted"
  (title := /-- Weighted diagonal sums and minors -/)
  (statement := /-- Let $H$ be Hermitian, $\operatorname{Im}z\ne0$, and $|a_j|\le b$ for all $j$. Then $\bigl|\sum_ja_jG^{(T)}_{jj}-\sum_ja_jG^{(S\cup T)}_{jj}\bigr|\le|S|\,b/|\operatorname{Im}z|$ for all finite sets $S,T$ of indices, with the matrices of \cref{def:green-minor}. -/)
  (proof := /-- By induction it is enough to remove one index $k$. By \cref{thm:green-minor-update} the difference is then $\sum_ja_jG^{(T)}_{jk}G^{(T)}_{kj}/G^{(T)}_{kk}$. By Cauchy–Schwarz, \cref{prop:ward-minor} and \cref{lem:ward-minor-column} it is at most $b\,\operatorname{Im}G^{(T)}_{kk}/(\operatorname{Im}z\,|G^{(T)}_{kk}|)$ in absolute value. -/)
  (latexEnv := "theorem")]
theorem IsHermitian.norm_sum_mul_greenMinor_sub_le (hH : H.IsHermitian) (hz : z.im ≠ 0)
    {a : n → ℂ} {b : ℝ} (ha : ∀ j, ‖a j‖ ≤ b) (T S : Finset n) :
    ‖∑ j, a j * greenMinor H T z j j - ∑ j, a j * greenMinor H (S ∪ T) z j j‖ ≤
      #S * (b * |z.im|⁻¹) := by
  have one (T : Finset n) (k : n) :
      ‖∑ j, a j * greenMinor H T z j j - ∑ j, a j * greenMinor H (insert k T) z j j‖ ≤
        b * |z.im|⁻¹ := by
    have hb : 0 ≤ b := (norm_nonneg _).trans (ha k)
    set g := greenMinor H T z
    have hcs : ∑ j, ‖g j k‖ * ‖g k j‖ ≤ ‖g k k‖ * |z.im|⁻¹ := by
      refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
      have h0 : 0 ≤ (g k k).im / z.im :=
        (sum_nonneg fun _ _ ↦ sq_nonneg _).trans_eq (hH.sum_norm_sq_greenMinor hz T k)
      rw [hH.sum_norm_sq_greenMinor hz, hH.sum_norm_sq_greenMinor_col hz, Real.mul_self_sqrt h0,
        ← abs_of_nonneg h0, abs_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (by positivity)
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ j, b * (‖g j k‖ * ‖g k j‖ / ‖g k k‖) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
          rw [← mul_sub, sub_eq_of_eq_add' (greenMinor_eq_greenMinor_insert_add
            (hH.isUnit_submatrixCompl_sub_smul_one hz)
            (hH.isUnit_submatrixCompl_sub_smul_one hz) j j), norm_mul, norm_div, norm_mul]
          exact mul_le_mul_of_nonneg_right (ha j) (by positivity)
      _ ≤ b * |z.im|⁻¹ := by
          rw [← mul_sum, ← sum_div]
          exact mul_le_mul_of_nonneg_left
            (div_le_of_le_mul₀ (norm_nonneg _) (by positivity) (by rwa [mul_comm])) hb
  induction S using Finset.induction_on with
  | empty => simp
  | insert k S hk ih =>
    rw [card_insert_of_notMem hk, Nat.cast_succ, add_one_mul, insert_union]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ih (one _ _))

/-- Removing the indices in `S` changes the trace of the Green function by at most
`#S / |Im z|`. -/
@[blueprint "cor:trace-minor"
  (title := /-- Trace and minors -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z\ne0$, then $\bigl|\operatorname{tr}(H-z)^{-1}-\operatorname{tr}(H^{(S)}-z)^{-1}\bigr|\le|S|/|\operatorname{Im}z|$ for every finite set $S$ of indices, with $H^{(S)}$ from \cref{def:minor}. The inverses are Green functions in the sense of \cref{def:green-function}. -/)
  (proof := /-- \cref{thm:trace-minor-weighted} with $T=\emptyset$ and $a_j=1$, by \cref{lem:green-minor-empty} and \cref{lem:green-minor-trace}. -/)
  (latexEnv := "corollary")]
theorem IsHermitian.norm_trace_greenFunction_sub_trace_greenMinor_le (hH : H.IsHermitian)
    (hz : z.im ≠ 0) (S : Finset n) :
    ‖(greenFunction H z).trace - (greenFunction (H.submatrixCompl S) z).trace‖ ≤ #S * |z.im|⁻¹ := by
  rw [← trace_greenMinor]
  simpa [trace] using hH.norm_sum_mul_greenMinor_sub_le hz (a := fun _ ↦ 1) (b := 1) (by simp) ∅ S

/-! ### Lipschitz bounds -/

section Lipschitz

open scoped Matrix.Norms.L2Operator

/-- The Green function is Lipschitz in the matrix, in operator norm. -/
@[blueprint "prop:green-lipschitz"
  (title := /-- Lipschitz bound in the matrix -/)
  (statement := /-- If $H$ and $H'$ are Hermitian and $\operatorname{Im}z\ne0$, then $\|(H-z)^{-1}-(H'-z)^{-1}\|\le\|H-H'\|/|\operatorname{Im}z|^2$. The inverses are Green functions in the sense of \cref{def:green-function}. -/)
  (proof := /-- \cref{lem:green-resolvent-identity-matrix} and \cref{prop:green-norm}. -/)
  (latexEnv := "proposition")]
theorem IsHermitian.norm_greenFunction_sub_le (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (hz : z.im ≠ 0) :
    ‖greenFunction H z - greenFunction H' z‖ ≤ ‖H - H'‖ / |z.im| ^ 2 := by
  rw [greenFunction_sub_greenFunction_eq_mul_sub_mul (hH.isUnit_sub_smul_one hz)
    (hH'.isUnit_sub_smul_one hz), norm_sub_rev H]
  calc _ ≤ ‖greenFunction H z‖ * ‖H' - H‖ * ‖greenFunction H' z‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ |z.im|⁻¹ * ‖H' - H‖ * |z.im|⁻¹ := by
        gcongr
        exacts [hH.norm_greenFunction_le hz, hH'.norm_greenFunction_le hz]
    _ = _ := by ring

/-- The Green function is Lipschitz in the spectral parameter. The two parameters may be in
different half-planes. -/
@[blueprint "lem:green-lipschitz-z"
  (title := /-- Lipschitz bound in the spectral parameter -/)
  (statement := /-- If $H$ is Hermitian and $\operatorname{Im}z,\operatorname{Im}w\ne0$, then $\|G(z)-G(w)\|\le\frac{|z-w|}{|\operatorname{Im}z||\operatorname{Im}w|}$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- \cref{lem:green-resolvent-identity} and \cref{prop:green-norm}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.norm_greenFunction_sub_greenFunction_le (hH : H.IsHermitian) (hz : z.im ≠ 0)
    (hw : w.im ≠ 0) :
    ‖greenFunction H z - greenFunction H w‖ ≤ ‖z - w‖ / (|z.im| * |w.im|) := by
  rw [greenFunction_sub_greenFunction (hH.isUnit_sub_smul_one hz) (hH.isUnit_sub_smul_one hw),
    norm_smul, div_eq_mul_inv, mul_inv]
  gcongr
  exact (norm_mul_le _ _).trans (mul_le_mul (hH.norm_greenFunction_le hz)
    (hH.norm_greenFunction_le hw) (norm_nonneg _) (by positivity))

end Lipschitz

/-- The trace of the Green function is Lipschitz in the matrix, in the Hilbert–Schmidt norm. This
is the form used for concentration inequalities. -/
@[blueprint "prop:trace-lipschitz"
  (title := /-- Lipschitz bound for the trace -/)
  (statement := /-- If $H$ and $H'$ are Hermitian $N\times N$ matrices and $\operatorname{Im}z\ne0$, then $\bigl|\operatorname{tr}(H-z)^{-1}-\operatorname{tr}(H'-z)^{-1}\bigr|\le\frac{\sqrt N}{|\operatorname{Im}z|^2}\Bigl(\sum_{i,j}|h_{ij}-h'_{ij}|^2\Bigr)^{1/2}$. The inverses are Green functions in the sense of \cref{def:green-function}. -/)
  (proof := /-- By \cref{lem:green-resolvent-identity-matrix} the difference is $\operatorname{tr}\bigl((H'-H)A\bigr)$ with $A=(H'-z)^{-1}(H-z)^{-1}$. Use Cauchy–Schwarz. Every column of $A$ has norm at most $\|A\|$ by \cref{lem:column-le-opnorm}, and $\|A\|\le|\operatorname{Im}z|^{-2}$ by \cref{prop:green-norm}. -/)
  (latexEnv := "proposition")]
theorem IsHermitian.norm_trace_greenFunction_sub_le (hH : H.IsHermitian) (hH' : H'.IsHermitian)
    (hz : z.im ≠ 0) :
    ‖(greenFunction H z).trace - (greenFunction H' z).trace‖ ≤
      √(Fintype.card n) / |z.im| ^ 2 * √(∑ i, ∑ j, ‖H i j - H' i j‖ ^ 2) := by
  open scoped Matrix.Norms.L2Operator in
  set A := greenFunction H' z * greenFunction H z with hAdef
  have hA : ‖A‖ ≤ (|z.im| ^ 2)⁻¹ := (norm_mul_le _ _).trans
    ((mul_le_mul (hH'.norm_greenFunction_le hz) (hH.norm_greenFunction_le hz) (norm_nonneg _)
      (by positivity)).trans_eq (by rw [sq, mul_inv]))
  have hAF : ∑ p : n × n, ‖A p.2 p.1‖ ^ 2 ≤ Fintype.card n * ((|z.im| ^ 2)⁻¹) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine (sum_le_sum fun i _ ↦ (sum_norm_sq_col_le_l2_opNorm_sq A i).trans
      (pow_le_pow_left₀ (norm_nonneg _) hA 2)).trans_eq (by simp)
  have ht : (greenFunction H z).trace - (greenFunction H' z).trace =
      ∑ p : n × n, (H' - H) p.1 p.2 * A p.2 p.1 := by
    rw [← trace_sub, greenFunction_sub_greenFunction_eq_mul_sub_mul (hH.isUnit_sub_smul_one hz)
      (hH'.isUnit_sub_smul_one hz), trace_mul_cycle, trace_mul_comm, ← hAdef,
      Fintype.sum_prod_type]
    rfl
  rw [ht]
  calc _ ≤ ∑ p : n × n, ‖(H' - H) p.1 p.2‖ * ‖A p.2 p.1‖ :=
        (norm_sum_le _ _).trans_eq (sum_congr rfl fun p _ ↦ norm_mul _ _)
    _ ≤ √(∑ p : n × n, ‖(H' - H) p.1 p.2‖ ^ 2) * √(∑ p : n × n, ‖A p.2 p.1‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(∑ i, ∑ j, ‖H i j - H' i j‖ ^ 2) * √(Fintype.card n * ((|z.im| ^ 2)⁻¹) ^ 2) := by
        rw [Fintype.sum_prod_type]
        simp only [Matrix.sub_apply, norm_sub_rev (H' _ _)]
        gcongr
    _ = _ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
        ring

end Matrix

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace

import Architect
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import ProbLib.LinearAlgebra.HilbertSchmidt
import ProbLib.LinearAlgebra.OperatorNorm

/-!
# Matrices of bounded trace norm

The trace norm (nuclear norm) of a matrix `C` is the smallest `c` with `|tr (C M)| ≤ c ‖M‖` for all
matrices `M`, where `‖M‖` is the operator norm. We use this inequality as the definition of the
predicate `Matrix.TraceNormLE C c`. Two examples are the rank one matrix `v uᴴ`, whose trace norm is
`‖u‖ ‖v‖` and which gives `tr (v uᴴ M) = uᴴ M v`, and `N⁻¹ B`, which gives normalized traces. By
the singular value decomposition every matrix of trace norm at most `c` is a combination of rank one
matrices of unit vectors with non-negative coefficients of sum at most `c`. A bound for all bilinear
forms of a matrix therefore bounds all traces against it.

## Main definitions

* `Matrix.TraceNormLE`: the trace norm is at most `c`.

## Main statements

* `Matrix.traceNormLE_vecMulVec`, `Matrix.traceNormLE_card_mul`: the two examples.
* `Matrix.TraceNormLE.mul_left`, `Matrix.TraceNormLE.mul_right`: products with bounded matrices.
* `Matrix.TraceNormLE.exists_eq_sum`: the decomposition into rank one matrices.

## Tags

matrix, trace norm, nuclear norm, singular value decomposition
-/

@[expose] public section

open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

variable {l m n 𝕜 : Type*} [Fintype l] [Fintype m] [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The trace norm of `C` is at most `c`, expressed by duality: `|tr (C M)| ≤ c ‖M‖` for every
matrix `M`, with the operator norm of `M` between Euclidean spaces. If one of the index types is
empty, this holds for every `c`. -/
@[blueprint "def:trace-norm-le"
  (title := /-- Bounded trace norm -/)
  (statement := /-- An $n\times m$ matrix $C$ has trace norm at most $c$ if $|\operatorname{tr}(CM)|\le c\,\|M\|$ for every $m\times n$ matrix $M$, with the operator norm on the right. -/)]
def TraceNormLE (C : Matrix n m 𝕜) (c : ℝ) : Prop :=
  ∀ M : Matrix m n 𝕜, ‖(C * M).trace‖ ≤ c * ‖M‖

variable {C D : Matrix n m 𝕜} {c d : ℝ}

omit [DecidableEq n] in
/-- The trace against a rank one matrix is a bilinear form. -/
@[blueprint "lem:trace-rank-one"
  (title := /-- Trace against a rank one matrix -/)
  (statement := /-- $\operatorname{tr}(vu^*M)=u^*Mv$. -/)
  (proof := /-- Both sides are $\sum_{i,j}\bar u_im_{ij}v_j$. -/)
  (latexEnv := "lemma")]
theorem trace_vecMulVec_star_mul (u : m → 𝕜) (v : n → 𝕜) (M : Matrix m n 𝕜) :
    (vecMulVec v (star u) * M).trace = star u ⬝ᵥ M *ᵥ v := by
  rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, dotProduct_mulVec]

/-- A bilinear form is bounded by the operator norm. -/
@[blueprint "lem:bilinear-le-opnorm"
  (title := /-- Bilinear forms and operator norm -/)
  (statement := /-- $|u^*Mv|\le\|M\|\,\|u\|\,\|v\|$. -/)
  (proof := /-- The Cauchy–Schwarz inequality and $\|Mv\|\le\|M\|\|v\|$. -/)
  (latexEnv := "lemma")]
theorem norm_star_dotProduct_mulVec_le (M : Matrix m n 𝕜) (u : EuclideanSpace 𝕜 m)
    (v : EuclideanSpace 𝕜 n) : ‖star ⇑u ⬝ᵥ M *ᵥ ⇑v‖ ≤ ‖M‖ * (‖u‖ * ‖v‖) := by
  have h : star ⇑u ⬝ᵥ M *ᵥ ⇑v = inner 𝕜 u (WithLp.toLp 2 (M *ᵥ ⇑v)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [h]
  refine (norm_inner_le_norm _ _).trans ?_
  calc ‖u‖ * ‖WithLp.toLp 2 (M *ᵥ ⇑v)‖ ≤ ‖u‖ * (‖M‖ * ‖v‖) := by
        gcongr; exact l2_opNorm_mulVec M v
    _ = _ := by ring

/-- The rank one matrix of two vectors of norm at most one has trace norm at most one. -/
@[blueprint "lem:trace-norm-rank-one"
  (title := /-- Trace norm of a rank one matrix -/)
  (statement := /-- If $\|u\|\le1$ and $\|v\|\le1$, then $vu^*$ has trace norm at most $1$, \cref{def:trace-norm-le}. -/)
  (proof := /-- \cref{lem:trace-rank-one,lem:bilinear-le-opnorm}. -/)
  (latexEnv := "lemma")]
theorem traceNormLE_vecMulVec {u : EuclideanSpace 𝕜 m} {v : EuclideanSpace 𝕜 n} (hu : ‖u‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) : TraceNormLE (vecMulVec ⇑v (star ⇑u)) 1 := fun M ↦ by
  rw [trace_vecMulVec_star_mul, one_mul]
  exact (norm_star_dotProduct_mulVec_le M u v).trans
    (mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) hu).trans hv))

/-- The zero matrix. -/
-- leanbrowse: supporting = trace norm of zero
@[blueprint "lem:trace-norm-zero"
  (title := /-- Trace norm of zero -/)
  (statement := /-- The zero matrix satisfies \cref{def:trace-norm-le} for every $c\ge0$. -/)
  (proof := /-- The trace pairing vanishes. -/)
  (latexEnv := "lemma")]
theorem traceNormLE_zero (hc : 0 ≤ c) : TraceNormLE (0 : Matrix n m 𝕜) c := fun M ↦ by
  simpa using mul_nonneg hc (norm_nonneg M)

/-- A larger constant is also a bound. -/
-- leanbrowse: supporting = increasing a trace norm bound
@[blueprint "lem:trace-norm-mono"
  (title := /-- Increasing a trace norm bound -/)
  (statement := /-- A bound $c$ in \cref{def:trace-norm-le} implies any bound $d\ge c$. -/)
  (proof := /-- Multiply $c\le d$ by the norm of the test matrix. -/)
  (latexEnv := "lemma")]
theorem TraceNormLE.mono (h : TraceNormLE C c) (hcd : c ≤ d) : TraceNormLE C d :=
  fun M ↦ (h M).trans (by gcongr)

/-- Sums. -/
-- leanbrowse: supporting = trace norm of a sum
@[blueprint "lem:trace-norm-add"
  (title := /-- Trace norm of a sum -/)
  (statement := /-- If $C,D$ satisfy \cref{def:trace-norm-le} with bounds $c,d$, then $C+D$ has bound $c+d$. -/)
  (proof := /-- Use linearity of the trace and the triangle inequality. -/)
  (latexEnv := "lemma")]
theorem TraceNormLE.add (h : TraceNormLE C c) (h' : TraceNormLE D d) :
    TraceNormLE (C + D) (c + d) := fun M ↦ by
  rw [Matrix.add_mul, trace_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h M) (h' M))

/-- Multiples. -/
-- leanbrowse: supporting = trace norm of a scalar multiple
@[blueprint "lem:trace-norm-smul"
  (title := /-- Trace norm of a scalar multiple -/)
  (statement := /-- If $C$ satisfies \cref{def:trace-norm-le} with bound $c$, then $aC$ has bound $|a|c$. -/)
  (proof := /-- Pull the scalar out of the trace. -/)
  (latexEnv := "lemma")]
theorem TraceNormLE.smul (h : TraceNormLE C c) (a : 𝕜) : TraceNormLE (a • C) (‖a‖ * c) :=
  fun M ↦ by
    rw [Matrix.smul_mul, trace_smul, norm_smul, mul_assoc]
    gcongr
    exact h M

/-- Multiplication by a matrix from the right. -/
@[blueprint "lem:trace-norm-mul"
  (title := /-- Trace norm of a product -/)
  (statement := /-- If $C$ has trace norm at most $c\ge0$, \cref{def:trace-norm-le}, then $CX$ and $YC$ have trace norm at most $c\|X\|$ and $c\|Y\|$. -/)
  (proof := /-- $\operatorname{tr}(CXM)\le c\|XM\|\le c\|X\|\|M\|$. The trace is cyclic. -/)
  (latexEnv := "lemma")]
theorem TraceNormLE.mul_right [DecidableEq l] (h : TraceNormLE C c) (hc : 0 ≤ c)
    (X : Matrix m l 𝕜) : TraceNormLE (C * X) (c * ‖X‖) := fun M ↦ by
  rw [Matrix.mul_assoc, mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (l2_opNorm_mul X M) hc)

/-- Multiplication by a matrix from the left. -/
-- leanbrowse: supporting = left multiplication in trace norm
@[blueprint "lem:trace-norm-mul-left"
  (title := /-- Left multiplication in trace norm -/)
  (statement := /-- If $C$ satisfies \cref{def:trace-norm-le} with $c\ge0$, then $YC$ has bound $c\|Y\|$. -/)
  (proof := /-- Cyclicity gives $\operatorname{tr}(YCM)=\operatorname{tr}(CMY)$. Use $\|MY\|\le\|M\|\|Y\|$. -/)
  (latexEnv := "lemma")]
theorem TraceNormLE.mul_left [DecidableEq l] (h : TraceNormLE C c) (hc : 0 ≤ c)
    (Y : Matrix l n 𝕜) : TraceNormLE (Y * C) (c * ‖Y‖) := fun M ↦ by
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  refine (h _).trans ?_
  rw [mul_assoc, mul_comm ‖Y‖]
  exact mul_le_mul_of_nonneg_left (l2_opNorm_mul M Y) hc

/-- The operator norm is the supremum of the bilinear forms of vectors of norm at most one. -/
@[blueprint "lem:opnorm-le-bilinear"
  (title := /-- Operator norm from bilinear forms -/)
  (statement := /-- If $b\ge0$ and $|u^*Mv|\le b$ for all vectors with $\|u\|\le1$ and $\|v\|\le1$, then $\|M\|\le b$. -/)
  (proof := /-- For unit vectors $v$ with $Mv\ne0$ take $u=Mv/\|Mv\|$, which gives $\|Mv\|\le b$. -/)
  (latexEnv := "lemma")]
theorem l2_opNorm_le_of_bilinear {M : Matrix m n 𝕜} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (u : EuclideanSpace 𝕜 m) (v : EuclideanSpace 𝕜 n), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      ‖star ⇑u ⬝ᵥ M *ᵥ ⇑v‖ ≤ b) : ‖M‖ ≤ b := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (𝕜 := 𝕜) hb fun v hv ↦ ?_
  set w : EuclideanSpace 𝕜 m := WithLp.toLp 2 (M *ᵥ ⇑v)
  change ‖w‖ ≤ b
  rcases eq_or_ne ‖w‖ 0 with hw | hw
  · rwa [hw]
  have h1 := h ((‖w‖⁻¹ : 𝕜) • w) v (by simp [norm_smul, hw]) hv.le
  have h2 : star ⇑((‖w‖⁻¹ : 𝕜) • w) ⬝ᵥ M *ᵥ ⇑v = inner 𝕜 ((‖w‖⁻¹ : 𝕜) • w) w := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [h2, inner_smul_left, inner_self_eq_norm_sq_to_K, map_inv₀, RCLike.conj_ofReal, norm_mul,
    norm_inv, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two, inv_mul_cancel_left₀ hw] at h1
  exact h1

/-- Every matrix has a test matrix of trace norm at most one that detects half of its operator
norm. -/
@[blueprint "lem:trace-norm-dual"
  (title := /-- Test matrices detect the operator norm -/)
  (statement := /-- For every $m\times n$ matrix $M$ there is an $n\times m$ matrix $C$ of trace norm at most one, \cref{def:trace-norm-le}, with $\|M\|\le2|\operatorname{tr}(CM)|$. -/)
  (proof := /-- Otherwise $|u^*Mv|\le\|M\|/2$ for all vectors of norm at most one by \cref{lem:trace-norm-rank-one,lem:trace-rank-one}, so $\|M\|\le\|M\|/2$ by \cref{lem:opnorm-le-bilinear} and $M=0$. -/)
  (latexEnv := "lemma")]
theorem exists_traceNormLE_norm_le (M : Matrix m n 𝕜) :
    ∃ C : Matrix n m 𝕜, C.TraceNormLE 1 ∧ ‖M‖ ≤ 2 * ‖(C * M).trace‖ := by
  by_contra! h
  have h1 : ‖M‖ ≤ ‖M‖ / 2 := l2_opNorm_le_of_bilinear (by positivity) fun u v hu hv ↦ by
    have := h _ (traceNormLE_vecMulVec hu hv)
    rw [trace_vecMulVec_star_mul] at this
    linarith
  have h2 : M = 0 := norm_le_zero_iff.1 (by linarith)
  simpa [h2] using h 0 (traceNormLE_zero zero_le_one)

/-- The trace norm of a square matrix is at most its operator norm times the dimension. -/
@[blueprint "lem:trace-norm-dimension"
  (title := /-- Trace norm and dimension -/)
  (statement := /-- An $N\times N$ matrix $B$ has trace norm at most $N\|B\|$, \cref{def:trace-norm-le}. -/)
  (proof := /-- Every diagonal entry of $BM$ is at most $\|B\|\|M\|$. -/)
  (latexEnv := "lemma")]
theorem traceNormLE_card_mul (B : Matrix n n 𝕜) :
    TraceNormLE B (Fintype.card n * ‖B‖) := fun M ↦ by
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (‖B‖ * ‖M‖) fun i _ ↦ ?_).trans_eq ?_)
  · exact (norm_apply_le_l2_opNorm (B * M) i i).trans (l2_opNorm_mul B M)
  · simp [mul_assoc]

/-- The operator norm is at most the Hilbert–Schmidt norm. -/
@[blueprint "lem:opnorm-le-hs"
  (title := /-- Operator norm and Hilbert--Schmidt norm -/)
  (statement := /-- $\|M\|\le\bigl(\sum_{i,j}|M_{ij}|^2\bigr)^{1/2}$. -/)
  (proof := /-- $|u^*Mv|=|\operatorname{tr}(vu^*M)|$ is at most the product of the Hilbert--Schmidt norms by \cref{lem:hs-trace}, and that of $vu^*$ is $\|u\|\,\|v\|$. Use \cref{lem:opnorm-le-bilinear}. -/)
  (latexEnv := "lemma")]
theorem l2_opNorm_le_sqrt_sum_norm_sq (M : Matrix m n 𝕜) : ‖M‖ ≤ √(∑ i, ∑ j, ‖M i j‖ ^ 2) := by
  refine l2_opNorm_le_of_bilinear (Real.sqrt_nonneg _) fun u v hu hv ↦ ?_
  rw [← trace_vecMulVec_star_mul]
  refine (norm_trace_mul_le _ _).trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) ?_)
  have h : ∑ i, ∑ j, ‖vecMulVec ⇑v (star ⇑u) i j‖ ^ 2 = (‖v‖ * ‖u‖) ^ 2 := by
    simp_rw [mul_pow, EuclideanSpace.norm_sq_eq, vecMulVec_apply, norm_mul, mul_pow,
      Finset.sum_mul_sum]
    simp
  rw [h, Real.sqrt_sq (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans hu

/-- The Hilbert–Schmidt norm is at most the trace norm. -/
@[blueprint "lem:trace-norm-hs"
  (title := /-- Hilbert--Schmidt norm and trace norm -/)
  (statement := /-- If the $n\times m$ matrix $C$ has trace norm at most $c\ge0$, \cref{def:trace-norm-le}, then $\bigl(\sum_{i,j}|C_{ij}|^2\bigr)^{1/2}\le c$. -/)
  (proof := /-- Let $s$ be the left side. Then $s^2=\operatorname{tr}(CC^*)\le c\|C\|\le cs$. -/)
  (latexEnv := "lemma")]
theorem TraceNormLE.sqrt_sum_norm_sq_le (h : TraceNormLE C c) (hc : 0 ≤ c) :
    √(∑ i, ∑ j, ‖C i j‖ ^ 2) ≤ c := by
  classical
  set s := √(∑ i, ∑ j, ‖C i j‖ ^ 2) with hs
  have h1 : (C * Cᴴ).trace = ((s ^ 2 : ℝ) : 𝕜) := by
    rw [hs, Real.sq_sqrt (by positivity)]
    simp [Matrix.trace, Matrix.mul_apply, RCLike.mul_conj]
  have h2 := h Cᴴ
  rw [h1, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg s), l2_opNorm_conjTranspose] at h2
  have h3 : ‖C‖ ≤ s := l2_opNorm_le_sqrt_sum_norm_sq C
  rcases (Real.sqrt_nonneg _ : 0 ≤ s).eq_or_lt with h0 | h0
  · exact h0.symm.trans_le hc
  · have := h2.trans (mul_le_mul_of_nonneg_left h3 hc)
    nlinarith

/-- The columns of a contraction have norm at most one. -/
private theorem norm_col_le_one {M : Matrix l n 𝕜} (hM : ‖M‖ ≤ 1) (k : n) :
    ‖(WithLp.toLp 2 fun i ↦ M i k : EuclideanSpace 𝕜 l)‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  exact (sum_norm_sq_col_le_l2_opNorm_sq M k).trans (pow_le_one₀ (norm_nonneg _) hM)

/-- Division of the columns of a matrix by their norms can be undone. -/
private theorem mul_diagonal_inv_mul_diagonal {T : Matrix m n 𝕜} {s : n → ℝ}
    (hTT : Tᴴ * T = diagonal fun k ↦ (s k : 𝕜) * s k) :
    T * diagonal (fun k ↦ (s k : 𝕜)⁻¹) * diagonal (fun k ↦ (s k : 𝕜)) = T := by
  ext i k
  rw [Matrix.mul_assoc, diagonal_mul_diagonal, mul_diagonal]
  by_cases hk : s k = 0
  · have h1 : ∑ j, ‖T j k‖ ^ 2 = 0 := by
      have h2 := congrFun (congrFun hTT k) k
      simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply_eq, hk, RCLike.star_def,
        RCLike.conj_mul, RCLike.ofReal_zero, mul_zero] at h2
      exact_mod_cast h2
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by positivity).1 h1 i
      (Finset.mem_univ i)
    simp [hk, norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)]
  · have : (s k : 𝕜) ≠ 0 := by exact_mod_cast hk
    rw [inv_mul_cancel₀ this, mul_one]

/-- A form of the singular value decomposition. The matrix `Y` is a partial isometry. -/
@[blueprint "lem:partial-svd"
  (title := /-- Singular value decomposition -/)
  (statement := /-- Every $n\times m$ matrix can be written as $C=U\operatorname{diag}(s)Y^*$ with $s_k\ge0$, $\|U\|\le1$, $\|Y\|\le1$ and $\operatorname{tr}(CYU^*)=\sum_ks_k$. -/)
  (proof := /-- Let $U$ be a unitary matrix with $U^*CC^*U=\operatorname{diag}(s_k^2)$ and let $Y$ be $C^*U$ with the $k$th column divided by $s_k$ if $s_k\ne0$, and set to zero otherwise. Then $Y^*Y$ is diagonal with entries $0$ and $1$. -/)
  (latexEnv := "lemma")]
private theorem exists_eq_mul_diagonal_mul (C : Matrix n m 𝕜) :
    ∃ (s : n → ℝ) (U : Matrix n n 𝕜) (Y : Matrix m n 𝕜), (∀ k, 0 ≤ s k) ∧ ‖U‖ ≤ 1 ∧ ‖Y‖ ≤ 1 ∧
      C = U * diagonal (fun k ↦ (s k : 𝕜)) * Yᴴ ∧
        (C * (Y * Uᴴ)).trace = ((∑ k, s k : ℝ) : 𝕜) := by
  have hpos := posSemidef_self_mul_conjTranspose C
  set U : Matrix n n 𝕜 := (hpos.1.eigenvectorUnitary).val with hU
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hpos.1.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hpos.1.eigenvectorUnitary
  set s : n → ℝ := fun k ↦ √(hpos.1.eigenvalues k) with hs
  set T : Matrix m n 𝕜 := Cᴴ * U with hT
  have hTT : Tᴴ * T = diagonal fun k ↦ (s k : 𝕜) * s k := by
    have h1 := hpos.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h1
    have h2 : Tᴴ * T = Uᴴ * (C * Cᴴ) * U := by simp [hT, Matrix.mul_assoc]
    rw [h2, h1]
    change Uᴴ * (U * _ * Uᴴ) * U = _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one, ← Matrix.mul_assoc, hUU,
      Matrix.one_mul]
    congr 1
    ext k
    simp only [Function.comp_apply, hs]
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hpos.eigenvalues_nonneg k)]
  set Y : Matrix m n 𝕜 := T * diagonal fun k ↦ (s k : 𝕜)⁻¹ with hY
  have hYY : Yᴴ * Y = diagonal fun k ↦ (s k : 𝕜)⁻¹ * (s k * s k) * (s k : 𝕜)⁻¹ := by
    rw [hY, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, hTT]
    simp [mul_assoc]
  have hTY : Y * diagonal (fun k ↦ (s k : 𝕜)) = T := mul_diagonal_inv_mul_diagonal hTT
  have hCe : C = U * diagonal (fun k ↦ (s k : 𝕜)) * Yᴴ := by
    have h1 : C = U * Tᴴ := by simp [hT, ← Matrix.mul_assoc, hUU']
    rw [h1, ← hTY, conjTranspose_mul, diagonal_conjTranspose, ← Matrix.mul_assoc]
    congr 3
    ext k
    simp
  have hYn : ‖Y‖ ≤ 1 := by
    have h1 := l2_opNorm_conjTranspose_mul_self Y
    rw [hYY, l2_opNorm_diagonal] at h1
    have h2 : ‖fun k ↦ (s k : 𝕜)⁻¹ * (s k * s k) * (s k : 𝕜)⁻¹‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k ↦ by
        by_cases hk : (s k : 𝕜) = 0
        · simp [hk]
        · rw [show (s k : 𝕜)⁻¹ * (s k * s k) * (s k : 𝕜)⁻¹ = 1 by field_simp]; simp
    nlinarith [norm_nonneg Y]
  have hUn : ‖U‖ ≤ 1 := by
    have h1 := l2_opNorm_conjTranspose_mul_self U
    rw [hUU, ← diagonal_one, l2_opNorm_diagonal] at h1
    have h2 : ‖fun _ : n ↦ (1 : 𝕜)‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k ↦ by simp
    nlinarith [norm_nonneg U]
  refine ⟨s, U, Y, fun k ↦ Real.sqrt_nonneg _, hUn, hYn, hCe, ?_⟩
  rw [hCe, trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ,
    hUU, Matrix.one_mul, trace_mul_comm, Matrix.mul_assoc, hYY, diagonal_mul_diagonal,
    trace_diagonal]
  push_cast
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : (s k : 𝕜) = 0
  · simp [hk]
  · field_simp

/-- **Decomposition of a matrix of bounded trace norm** into rank one matrices of vectors of norm at
most one, by the singular value decomposition. -/
@[blueprint "prop:trace-norm-decomposition"
  (title := /-- Decomposition into rank one matrices -/)
  (statement := /-- Let the $n\times m$ matrix $C$ have trace norm at most $c\ge0$, \cref{def:trace-norm-le}. Then $C=\sum_{k=1}^ns_kv_ku_k^*$ with $s_k\ge0$, $\sum_ks_k\le c$ and vectors with $\|u_k\|\le1$, $\|v_k\|\le1$. -/)
  (proof := /-- Take the columns of the matrices $U$ and $Y$ in \cref{lem:partial-svd}. As $M=YU^*$ has norm at most $1$, $\sum_ks_k=\operatorname{tr}(CM)\le c$. -/)
  (latexEnv := "proposition")]
theorem TraceNormLE.exists_eq_sum (h : TraceNormLE C c) (hc : 0 ≤ c) :
    ∃ (s : n → ℝ) (u : n → EuclideanSpace 𝕜 m) (v : n → EuclideanSpace 𝕜 n),
      (∀ k, 0 ≤ s k) ∧ ∑ k, s k ≤ c ∧ (∀ k, ‖u k‖ ≤ 1) ∧ (∀ k, ‖v k‖ ≤ 1) ∧
        C = ∑ k, (s k : 𝕜) • vecMulVec ⇑(v k) (star ⇑(u k)) := by
  obtain ⟨s, U, Y, hs, hUn, hYn, hCe, h2⟩ := exists_eq_mul_diagonal_mul C
  refine ⟨s, fun k ↦ WithLp.toLp 2 fun i ↦ Y i k, fun k ↦ WithLp.toLp 2 fun i ↦ U i k,
    hs, ?_, norm_col_le_one hYn, norm_col_le_one hUn, ?_⟩
  · have h1 := h (Y * Uᴴ)
    rw [h2, RCLike.norm_ofReal] at h1
    have h3 : ‖Y * Uᴴ‖ ≤ 1 := (l2_opNorm_mul _ _).trans <| by
      rw [l2_opNorm_conjTranspose]
      exact (mul_le_of_le_one_left (norm_nonneg _) hYn).trans hUn
    exact (le_abs_self _).trans (h1.trans (mul_le_of_le_one_right hc h3))
  · ext i j
    conv_lhs => rw [hCe]
    rw [Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_diagonal, mul_right_comm, mul_comm (U i k * _)]
    rfl

end Matrix

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Moments.SubGaussian
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.Probability.Concentration.BoundedDifferences
import ProbLib.Probability.IndependentBlocks

/-!
# Concentration for functions of a Wigner-type matrix

A Hermitian matrix with independent entries is a function of `N` independent blocks, such that the
block `k` influences only the row and the column `k`. A function of the matrix that changes by at
most `c k` when the row and the column `k` are changed therefore concentrates around its
expectation, with fluctuations of order `(∑ k, c k ^ 2) ^ (1 / 2)`. No moment of the entries beyond
those in the definition of the model is used. Examples are normalized traces of functions of the
matrix, for which `c k` is of order `1 / N`.

## Main statements

* `RandomMatrix.IsWignerType.exists_iIndepFun_blocks`: the independent blocks.
* `RandomMatrix.IsWignerType.hasSubgaussianMGF_of_bounded_differences`: exponential moments.
* `RandomMatrix.IsWignerType.measureReal_norm_sub_integral_ge_le_of_bounded_differences`: tails of
  complex-valued functions.

## Tags

random matrix, concentration, McDiarmid inequality
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate NNReal

namespace RandomMatrix

variable {n Ω : Type*} [MeasurableSpace Ω] {H : Ω → Matrix n n ℂ} {P : Measure Ω}

/-- A Wigner-type matrix is `Y + Yᴴ` for a random matrix `Y` with independent rows. -/
@[blueprint "prop:wigner-independent-blocks"
  (title := /-- Independent rows -/)
  (statement := /-- If $H$ is of Wigner type, \cref{def:wigner-type}, then $H=Y+Y^*$ for a measurable random matrix $Y$ whose rows are independent. -/)
  (proof := /-- Choose one index $r(e)\in e$ for every unordered pair $e$. Let $y_{kj}$ be $h_{kj}$ if $j\ne k$ and $r(\{k,j\})=k$, let $y_{kk}=h_{kk}/2$, and let $y_{kj}=0$ otherwise. The rows of $Y$ depend on disjoint groups of the entries in \cref{lem:wigner-entries}, so they are independent by \cref{lem:independent-groups}. -/)
  (latexEnv := "proposition")]
theorem IsWignerType.exists_iIndepFun_blocks (h : IsWignerType H P) :
    ∃ Y : n → Ω → n → ℂ, (∀ k, Measurable (Y k)) ∧ iIndepFun Y P ∧
      ∀ ω, H ω = Matrix.of (Y · ω) + (Matrix.of (Y · ω)).conjTranspose := by
  classical
  let r : Sym2 n → n := fun e ↦ e.out.1
  have hr (i j : n) : r s(i, j) = i ∨ r s(i, j) = j := Sym2.mem_iff.1 (Sym2.out_fst_mem _)
  let κ : n → Type _ := fun k ↦ {j : n // r s(k, j) = k}
  have hi : iIndepFun (fun (p : (k : n) × κ k) ω ↦ H ω p.1 p.2.val) P := by
    refine h.iIndepFun_entries (fun p : (k : n) × κ k ↦ (p.1, p.2.val)) ?_
    rintro ⟨k, j, hj⟩ ⟨k', j', hj'⟩ he
    obtain rfl : k = k' := by rw [← hj, ← hj']; exact congrArg r he
    obtain rfl : j = j' := by
      rcases Sym2.eq_iff.1 he with ⟨-, h2⟩ | ⟨h1, h2⟩
      exacts [h2, h2.trans h1]
    rfl
  let φ : (k : n) → (κ k → ℂ) → n → ℂ := fun k x j ↦
    if hj : r s(k, j) = k then (if j = k then 1 / 2 else 1) * x ⟨j, hj⟩ else 0
  have hφ (k : n) : Measurable (φ k) := by
    refine measurable_pi_iff.2 fun j ↦ ?_
    by_cases hj : r s(k, j) = k
    · simp only [φ, hj, dite_true]
      fun_prop
    · simp [φ, hj]
  refine ⟨fun k ω ↦ φ k fun j ↦ H ω k j.val, fun k ↦ (hφ k).comp
    (measurable_pi_iff.2 fun j ↦ h.measurable _ _),
    (iIndepFun.curry (fun _ _ ↦ h.measurable _ _) hi).comp φ hφ, fun ω ↦ ?_⟩
  ext i j
  have hc : conj (H ω j i) = H ω i j := (h.isHermitian ω).apply i j
  rcases eq_or_ne i j with rfl | hij
  · have hs : r s(i, i) = i := (hr i i).elim id id
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.conjTranspose_apply, φ, hs, dite_true,
      ite_true, star_mul', RCLike.star_def, hc]
    simp only [one_div, map_inv₀, map_ofNat]
    ring
  · have hsw : r s(j, i) = r s(i, j) := by rw [Sym2.eq_swap]
    rcases hr i j with hs | hs
    · simp [φ, hsw, hs, hij, hij.symm]
    · simp [φ, hsw, hs, hij, hij.symm, hc]

/-- The matrix `x + xᴴ` depends measurably on `x`. -/
private theorem measurable_add_conjTranspose :
    Measurable fun x : n → n → ℂ ↦ Matrix.of x + (Matrix.of x).conjTranspose :=
  .of_eval_matrix _ fun i j ↦ by
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.conjTranspose_apply]
    fun_prop

/-- Changing the row `k` of `x` changes only the row and the column `k` of `x + xᴴ`. -/
private theorem add_conjTranspose_apply_eq {x y : n → n → ℂ} {k : n}
    (hxy : ∀ j, j ≠ k → x j = y j) (i j : n) (hi : i ≠ k) (hj : j ≠ k) :
    (Matrix.of x + (Matrix.of x).conjTranspose) i j =
      (Matrix.of y + (Matrix.of y).conjTranspose) i j := by
  simp [hxy i hi, hxy j hj]

variable [Fintype n] {c : n → ℝ≥0}

/-- **Concentration for functions of a Wigner-type matrix**, exponential moments. If `F` changes by
at most `c k` when the row and the column `k` of a Hermitian matrix are changed, then
`F(H) - E F(H)` is sub-Gaussian with parameter `∑ k, (c k / 2) ^ 2`. -/
@[blueprint "thm:wigner-bounded-differences"
  (title := /-- Concentration, exponential moments -/)
  (statement := /-- Let $H$ be an $N\times N$ matrix of Wigner type, \cref{def:wigner-type}, and let $F$ be a measurable real function on matrices such that $|F(A)-F(B)|\le c_k$ whenever $A$ and $B$ are Hermitian and agree outside the row and the column $k$. Then $\mathbb E\,e^{t(F(H)-\mathbb EF(H))}\le\exp\bigl(\tfrac{t^2}2\sum_k(c_k/2)^2\bigr)$ for every real $t$. -/)
  (proof := /-- By \cref{prop:wigner-independent-blocks} the matrix is $Y+Y^*$ with independent rows of $Y$, and changing the row $k$ of $Y$ changes only the row and the column $k$ of $H$. Apply \cref{thm:bounded-differences}. -/)
  (latexEnv := "theorem")]
theorem IsWignerType.hasSubgaussianMGF_of_bounded_differences (h : IsWignerType H P)
    {F : Matrix n n ℂ → ℝ} (hF : Measurable F)
    (hc : ∀ (k : n) (A B : Matrix n n ℂ), A.IsHermitian → B.IsHermitian →
      (∀ i j, i ≠ k → j ≠ k → A i j = B i j) → |F A - F B| ≤ c k) :
    HasSubgaussianMGF (fun ω ↦ F (H ω) - ∫ ω', F (H ω') ∂P) (∑ k, (c k / 2) ^ 2) P := by
  obtain ⟨Y, hm, hY, hH⟩ := h.exists_iIndepFun_blocks
  simp_rw [hH]
  exact hY.hasSubgaussianMGF_of_bounded_differences hm (hF.comp measurable_add_conjTranspose)
    fun k x y hxy ↦ hc k _ _ (Matrix.isHermitian_add_transpose_self _)
      (Matrix.isHermitian_add_transpose_self _) (add_conjTranspose_apply_eq hxy)

/-- **Concentration for functions of a Wigner-type matrix**, tails of complex-valued functions. If
`F` changes by at most `c k` when the row and the column `k` of a Hermitian matrix are changed, then
`F(H)` is within `ε` of its expectation, up to an event of probability at most
`4 exp (-ε ^ 2 / ∑ k, c k ^ 2)`. -/
@[blueprint "thm:wigner-mcdiarmid"
  (title := /-- Concentration, tails -/)
  (statement := /-- Let $H$ be an $N\times N$ matrix of Wigner type, \cref{def:wigner-type}, and let $F$ be a measurable complex function on matrices such that $|F(A)-F(B)|\le c_k$ whenever $A$ and $B$ are Hermitian and agree outside the row and the column $k$. Then $\mathbb P(|F(H)-\mathbb EF(H)|\ge\varepsilon)\le4\exp\bigl(-\varepsilon^2/\sum_kc_k^2\bigr)$ for every $\varepsilon\ge0$. -/)
  (proof := /-- By \cref{prop:wigner-independent-blocks} the matrix is $Y+Y^*$ with independent rows of $Y$, and changing the row $k$ of $Y$ changes only the row and the column $k$ of $H$. Apply \cref{cor:mcdiarmid-complex}. -/)
  (latexEnv := "theorem")]
theorem IsWignerType.measureReal_norm_sub_integral_ge_le_of_bounded_differences
    (h : IsWignerType H P) {F : Matrix n n ℂ → ℂ} (hF : Measurable F)
    (hc : ∀ (k : n) (A B : Matrix n n ℂ), A.IsHermitian → B.IsHermitian →
      (∀ i j, i ≠ k → j ≠ k → A i j = B i j) → ‖F A - F B‖ ≤ c k) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ ‖F (H ω) - ∫ ω', F (H ω') ∂P‖} ≤
      4 * Real.exp (-ε ^ 2 / ∑ k, (c k : ℝ) ^ 2) := by
  obtain ⟨Y, hm, hY, hH⟩ := h.exists_iIndepFun_blocks
  simp_rw [hH]
  exact hY.measureReal_norm_sub_integral_ge_le_of_bounded_differences hm
    (hF.comp measurable_add_conjTranspose) (fun k x y hxy ↦ hc k _ _
      (Matrix.isHermitian_add_transpose_self _) (Matrix.isHermitian_add_transpose_self _)
      (add_conjTranspose_apply_eq hxy)) hε

end RandomMatrix

end

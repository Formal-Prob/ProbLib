/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import ProbLib.LinearAlgebra.Resolvent.Minor
public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.QVE.Defs
public import ProbLib.QVE.DiagonalError
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.LinearAlgebra.Resolvent.Measurable
import ProbLib.LinearAlgebra.Resolvent.Perturbation
import ProbLib.Probability.Concentration.Freezing
import ProbLib.Probability.Concentration.TruncatedQuadratic
import ProbLib.RandomMatrix.Model.EraseIndex
import ProbLib.RandomMatrix.Model.Independence

/-!
# The diagonal of the Green function solves the quadratic vector equation approximately

Let `H` be a matrix of Wigner type with variance matrix `s`. By Schur's formula the diagonal entries
`G i i` of the Green function satisfy the quadratic vector equation for the kernel of `s` up to an
error `QVE.diagonalError s 0 H z i`. This error consists of the entry `H i i`, a centred
quadratic form in the row `i`, and the effect of removing one index. The bounds hold for every row,
every dimension and every spectral parameter in the upper half-plane.

The error and the equation are in `ProbLib.QVE.DiagonalError`.

## Main statements

* `RandomMatrix.IsWignerType.integral_norm_diagonalError_le`: bound for the first absolute moment
  with two moments, in terms of the quantities in Lindeberg's condition.

## Tags

random matrix, Green function, quadratic vector equation, Schur complement
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory
open QVE (diagonalError diagonalError_eq)
open scoped ENNReal

namespace RandomMatrix

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {s : Matrix n n ℝ} {z : ℂ} {C : ℝ}

/-- The effect of removing one index. -/
private theorem norm_sum_mul_greenMinor_sub_le {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (hz : z.im ≠ 0) {b : ℝ} {i : n} (hb : ∀ k, ‖(s i k : ℂ)‖ ≤ b) :
    ‖∑ k, s i k * greenMinor A {i} z k k - ∑ k, s i k * greenFunction A z k k‖ ≤
      b * |z.im|⁻¹ := by
  rw [norm_sub_rev]
  simpa using hA.norm_sum_mul_greenMinor_sub_le hz hb ∅ {i}

variable [MeasurableSpace Ω] {H : Ω → Matrix n n ℂ} {P : Measure Ω}

/-- The Green function of a Wigner-type matrix without the row and the column `i`. -/
private theorem measurable_greenMinor_singleton (z : ℂ) (i : n) :
    Measurable fun A : Matrix n n ℂ ↦ greenMinor A {i} z :=
  measurable_id.greenMinor measurable_const {i}

omit [DecidableEq n] in
/-- A weighted sum of the diagonal entries of a random matrix with measurable entries is
measurable. -/
private theorem measurable_sum_mul_diag {g : Ω → Matrix n n ℂ}
    (hg : ∀ k l, Measurable fun ω ↦ g ω k l) (c : n → ℂ) :
    Measurable fun ω ↦ ∑ k, c k * g ω k k := by
  fun_prop

/-- Bound for the right side of `ProbabilityTheory.iIndepFun.eLpNorm_one_quadratic_sub_le` for a
coefficient matrix whose rows have norm at most `r` and whose variances are at most `b`. -/
private theorem truncated_bound_le {A : Matrix n n ℂ} {r b a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hA : ∀ k, ∑ l, ‖A k l‖ ^ 2 ≤ r ^ 2) {v t : n → ℝ} (hv0 : ∀ k, 0 ≤ v k) (hv : ∀ k, v k ≤ b)
    (ht : ∀ k, 0 ≤ t k) :
    64 * √(∑ k, ∑ l ∈ {k}ᶜ, ‖A k l‖ ^ 2 * v k * v l) + 8 * a * √(∑ k, ‖A k k‖ ^ 2 * v k) +
      2 * ∑ k, ‖A k k‖ * t k ≤
      (64 * (√(Fintype.card n) * b) + 8 * a * √(Fintype.card n * b) + 2 * ∑ k, t k) * r := by
  have hd (k : n) : ‖A k k‖ ≤ r := by
    refine le_of_sq_le_sq ((single_le_sum (f := fun l ↦ ‖A k l‖ ^ 2) (fun l _ ↦ sq_nonneg _)
      (mem_univ k)).trans (hA k)) hr
  have h1 : √(∑ k, ∑ l ∈ {k}ᶜ, ‖A k l‖ ^ 2 * v k * v l) ≤ √(Fintype.card n) * b * r := by
    rcases isEmpty_or_nonempty n with hn | ⟨⟨k₀⟩⟩
    · simp
    have hb : 0 ≤ b := (hv0 k₀).trans (hv k₀)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h (k : n) : ∑ l ∈ {k}ᶜ, ‖A k l‖ ^ 2 * v k * v l ≤ r ^ 2 * (b * b) := by
      refine (sum_le_univ_sum_of_nonneg fun l ↦ ?_).trans ?_
      · have := hv0 k; have := hv0 l; positivity
      refine le_trans (sum_le_sum fun l _ ↦ ?_)
        ((sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hA k) (by positivity)))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hv k) (hv l) (hv0 l) hb) (sq_nonneg _)
    refine (sum_le_sum fun k _ ↦ h k).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have h2 : √(∑ k, ‖A k k‖ ^ 2 * v k) ≤ √(Fintype.card n * b) * r := by
    rw [← Real.sqrt_sq hr, ← Real.sqrt_mul' _ (sq_nonneg r)]
    refine Real.sqrt_le_sqrt ((sum_le_sum fun k _ ↦ ?_ : _ ≤ ∑ _k : n, r ^ 2 * b).trans_eq ?_)
    · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hd k) 2) (hv k) (hv0 k) (sq_nonneg r)
    · rw [sum_const, card_univ, nsmul_eq_mul]
      ring
  have h3 : ∑ k, ‖A k k‖ * t k ≤ (∑ k, t k) * r := by
    rw [sum_mul]
    exact sum_le_sum fun k _ ↦ (mul_le_mul_of_nonneg_right (hd k) (ht k)).trans_eq (mul_comm _ _)
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 8 * a)
  linarith

open Classical in
/-- The centred quadratic form in Schur's formula, for entries with two moments. -/
private theorem IsWignerType.eLpNorm_one_greenMinor_quadratic_le (h : IsWignerType H P)
    (hC : IsFlat (varianceMatrix H P) C) (hz : 0 < z.im) {a : ℝ} (ha : 0 ≤ a) (i : n) :
    eLpNorm (fun ω ↦ ∑ k, ∑ l, H ω i k * greenMinor (H ω) {i} z k l * H ω l i -
        ∑ k, varianceMatrix H P i k * greenMinor (H ω) {i} z k k) 1 P ≤
      ENNReal.ofReal ((64 * (√(Fintype.card n) * (C / Fintype.card n)) +
        8 * a * √(Fintype.card n * (C / Fintype.card n)) +
        2 * ∑ k, ∫ ω in {ω | a < ‖H ω i k‖}, ‖H ω i k‖ ^ 2 ∂P) * z.im⁻¹) := by
  have := h.isProbabilityMeasure
  set K := (64 * (√(Fintype.card n) * (C / Fintype.card n)) +
    8 * a * √(Fintype.card n * (C / Fintype.card n)) +
    2 * ∑ k, ∫ ω in {ω | a < ‖H ω i k‖}, ‖H ω i k‖ ^ 2 ∂P) * z.im⁻¹
  -- For matrices that are not Hermitian the coefficients are replaced by zero.
  let F : Matrix n n ℂ → Matrix n n ℂ := fun A ↦ if A.IsHermitian then greenMinor A {i} z else 0
  have hF : Measurable F :=
    (measurable_greenMinor_singleton z i).ite
      Matrix.isClosed_setOfPred_isHermitian.measurableSet measurable_const
  have hFe (c d : n) : Measurable fun M ↦ F M c d := hF.eval_matrix
  have hrow (A : Matrix n n ℂ) (k : n) : ∑ l, ‖F A k l‖ ^ 2 ≤ z.im⁻¹ ^ 2 := by
    by_cases hA : A.IsHermitian
    · simp only [F, hA, ite_true]
      rw [hA.sum_norm_sq_greenMinor hz.ne', sq, div_eq_mul_inv]
      have := (Complex.im_le_norm _).trans (hA.norm_greenMinor_apply_le hz.ne' {i} k k)
      rw [abs_of_pos hz] at this
      gcongr
    · simpa [F, hA] using sq_nonneg z.im
  have hm : Measurable fun ω ↦ (H ω).eraseIndex i := .of_eval_matrix _ (h.eraseIndex i).measurable
  have key := (h.indepFun_row_eraseIndex i).eLpNorm_comp_prodMk_le (p := 1)
    (measurable_pi_iff.2 fun c ↦ h.measurable i c).aemeasurable hm.aemeasurable
    (F := fun x M ↦ ∑ c, ∑ d, F M c d * x c * star (x d) -
      ∑ c, F M c c * (varianceMatrix H P i c : ℂ))
    (G := fun _ ↦ K) (by unfold Function.uncurry; fun_prop) (by fun_prop) one_ne_zero fun M ↦ by
      have h1 := (h.iIndepFun_row i).eLpNorm_one_quadratic_sub_le (h.measurable i)
        (h.integral_eq_zero i) (h.memLp_two i) (F M) ha
      rw [Nat.cast_one]
      refine h1.trans ((ENNReal.ofReal_le_ofReal (truncated_bound_le (inv_nonneg.2 hz.le) ha
        (hrow M) (varianceMatrix_nonneg H P i) (hC i)
        fun k ↦ integral_nonneg fun ω ↦ by positivity)).trans ?_)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (Real.le_norm_self K)
  have hFi (ω : Ω) : F ((H ω).eraseIndex i) = greenMinor (H ω) {i} z := by
    rw [← greenMinor_eraseIndex _ z (mem_singleton_self i)]
    exact ite_eq_left ((h.eraseIndex i).isHermitian ω)
  have hconj (ω : Ω) (l : n) : H ω l i = star (H ω i l) := ((h.isHermitian ω).apply l i).symm
  rw [Nat.cast_one, eLpNorm_const _ one_ne_zero (NeZero.ne P)] at key
  simp only [hFi, measure_univ, ENNReal.one_rpow, mul_one] at key
  have hK : 0 ≤ K := by
    have hC0 := hC.nonneg i
    have (k : n) : 0 ≤ ∫ ω in {ω | a < ‖H ω i k‖}, ‖H ω i k‖ ^ 2 ∂P :=
      integral_nonneg fun ω ↦ by positivity
    have := sum_nonneg fun k (_ : k ∈ univ) ↦ this k
    positivity
  rw [Real.eNorm_of_nonneg hK] at key
  refine le_of_eq_of_le (congrArg (eLpNorm · 1 P) (funext fun ω ↦ ?_)) key
  simp_rw [hconj, mul_comm (H ω i _), mul_comm (varianceMatrix H P i _ : ℂ)]

/-- The error in `L¹`, as an extended real number. -/
private theorem IsWignerType.eLpNorm_one_diagonalError_le (h : IsWignerType H P)
    (hC : IsFlat (varianceMatrix H P) C) (hz : 0 < z.im) {a : ℝ} (ha : 0 ≤ a) (i : n) :
    eLpNorm (fun ω ↦ diagonalError (varianceMatrix H P) 0 (H ω) z i) 1 P ≤
      ENNReal.ofReal (√(C / Fintype.card n) + (65 * C / √(Fintype.card n) + 8 * a * √C +
        2 * ∑ k, ∫ ω in {ω | a < ‖H ω i k‖}, ‖H ω i k‖ ^ 2 ∂P) / z.im) := by
  have := h.isProbabilityMeasure
  have hC0 := hC.nonneg i
  have hN0 : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hG (T : Finset n) := h.measurable_greenMinor (fun ω ↦ eq_sub_diagonal_zero (H ω)) T z
  have hs (k : n) : ‖(varianceMatrix H P i k : ℂ)‖ ≤ C / Fintype.card n := by
    rw [Complex.norm_real, Real.norm_of_nonneg (varianceMatrix_nonneg H P i k)]
    exact hC i k
  have h1 : eLpNorm (fun ω ↦ -H ω i i) 1 P ≤ ENNReal.ofReal √(C / Fintype.card n) := by
    change eLpNorm (-fun ω ↦ H ω i i) _ P ≤ _
    rw [eLpNorm_neg]
    refine (eLpNorm_le_eLpNorm_of_exponent_le (q := 2) one_le_two).trans ?_
    rw [(h.memLp_two i i).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (Real.sqrt_le_sqrt (hC i i)))
    simp [Real.sqrt_eq_rpow, varianceMatrix]
  have h2 := h.eLpNorm_one_greenMinor_quadratic_le hC hz ha i
  have h3 : eLpNorm (fun ω ↦ ∑ k, varianceMatrix H P i k * greenMinor (H ω) {i} z k k -
      ∑ k, varianceMatrix H P i k * greenFunction (H ω) z k k) 1 P ≤
      ENNReal.ofReal (C / Fintype.card n * |z.im|⁻¹) :=
    (eLpNorm_le_of_ae_bound ((measurable_sum_mul_diag (hG {i}) _).sub (by
      simpa using measurable_sum_mul_diag (hG ∅) _)).aestronglyMeasurable (.of_forall fun ω ↦
      norm_sum_mul_greenMinor_sub_le (h.isHermitian ω) hz.ne' hs)).trans_eq
        (by rw [measure_univ, ENNReal.one_rpow, one_mul])
  simp_rw [diagonalError_eq (h.isHermitian _) hz.ne' i, Pi.zero_apply, Complex.ofReal_zero,
    add_zero]
  refine ((eLpNorm_add_le le_rfl).trans (add_le_add ((eLpNorm_add_le le_rfl).trans
    (add_le_add h1 h2)) h3)).trans ?_
  have h4 : 0 ≤ ∑ k, ∫ ω in {ω | a < ‖H ω i k‖}, ‖H ω i k‖ ^ 2 ∂P :=
    sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ by positivity
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), abs_of_pos hz]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 : √(Fintype.card n : ℝ) * (C / Fintype.card n) = C / √(Fintype.card n) := by
    field_simp
    rw [Real.sq_sqrt hN0.le, mul_comm]
  have h6 : C / Fintype.card n ≤ C / √(Fintype.card n) := by
    have hN1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
    exact div_le_div_of_nonneg_left hC0 (Real.sqrt_pos.2 hN0)
      (Real.sqrt_le_iff.2 ⟨hN0.le, by nlinarith⟩)
  rw [h5, mul_div_cancel₀ _ hN0.ne', add_assoc, ← add_mul, div_eq_mul_inv _ z.im]
  gcongr _ + ?_ * _
  rw [mul_div_assoc]
  linarith

/-- The error in the equation is integrable. -/
@[blueprint "lem:diagonal-error-integrable"
  (title := /-- Integrability of the error -/)
  (statement := /-- If $H$ is of Wigner type with flat variance matrix, \cref{def:wigner-type} and \cref{def:flat}, and $\operatorname{Im}z>0$, then the errors $d_i$ of \cref{def:diagonal-error} are integrable. -/)
  (proof := /-- They are measurable by \cref{lem:diagonal-error-measurable}. By \cref{lem:diagonal-error-schur} the first absolute moment is finite, since \cref{thm:quadratic-truncated} bounds the one of the quadratic form. -/)
  (latexEnv := "lemma")]
theorem IsWignerType.integrable_diagonalError (h : IsWignerType H P)
    (hC : IsFlat (varianceMatrix H P) C) (hz : 0 < z.im) (i : n) :
    Integrable (fun ω ↦ diagonalError (varianceMatrix H P) 0 (H ω) z i) P :=
  memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 
    ((h.eLpNorm_one_diagonalError_le hC hz le_rfl i).trans_lt ENNReal.ofReal_lt_top))

/-- **The error in the equation for entries with two moments.** The first absolute moment is
bounded in terms of the flatness constant, a truncation level `a` and the part of the second moments
in the row `i` that comes from entries larger than `a`. -/
@[blueprint "thm:diagonal-error-lindeberg"
  (title := /-- Size of the error, entries with two moments -/)
  (statement := /-- Let $H$ be an $N\times N$ matrix of Wigner type whose variance matrix is flat with constant $C$, \cref{def:wigner-type} and \cref{def:flat}, let $\eta=\operatorname{Im}z>0$ and $a\ge0$. For every $i$ the error of \cref{def:diagonal-error} satisfies $\mathbb E|d_i|\le\sqrt{\frac CN}+\frac1\eta\Bigl(\frac{65C}{\sqrt N}+8a\sqrt C+2\sum_k\mathbb E|h_{ik}|^2\mathbf 1(|h_{ik}|>a)\Bigr)$. -/)
  (proof := /-- Use \cref{lem:diagonal-error-schur}. The first term is at most $\sqrt{C/N}$ in $L^2$. For the second term freeze the minor, which is independent of the row by \cref{cor:wigner-row-erase}, with \cref{lem:freeze-elpnorm}, and apply \cref{thm:quadratic-truncated}. The rows of $G^{(i)}$ have norm at most $1/\eta$ by the Ward identity. The third term is at most $C/(N\eta)$ by interlacing. -/)
  (latexEnv := "theorem")]
theorem IsWignerType.integral_norm_diagonalError_le (h : IsWignerType H P)
    (hC : IsFlat (varianceMatrix H P) C) (hz : 0 < z.im) {a : ℝ} (ha : 0 ≤ a) (i : n) :
    ∫ ω, ‖diagonalError (varianceMatrix H P) 0 (H ω) z i‖ ∂P ≤
      √(C / Fintype.card n) + (65 * C / √(Fintype.card n) + 8 * a * √C +
        2 * ∑ k, ∫ ω in {ω | a < ‖H ω i k‖}, ‖H ω i k‖ ^ 2 ∂P) / z.im := by
  have hC0 := hC.nonneg i
  have h4 : 0 ≤ ∑ k, ∫ ω in {ω | a < ‖H ω i k‖}, ‖H ω i k‖ ^ 2 ∂P :=
    sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ by positivity
  have h1 := h.eLpNorm_one_diagonalError_le hC hz ha i
  have h2 := h.integrable_diagonalError hC hz i
  rw [eLpNorm_one_eq_lintegral_eNorm h2.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm h2] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

end RandomMatrix

end

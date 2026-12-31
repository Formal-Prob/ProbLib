/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import ProbLib.LinearAlgebra.EigenvalueCount
public import ProbLib.LinearAlgebra.Resolvent.Basic

import Architect
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ProbLib.Analysis.QuadraticDerivative
import ProbLib.Analysis.ResolventFamily

/-!
# A smooth version of the eigenvalue counting function

The number of eigenvalues of a Hermitian matrix `A` below `E` is not a continuous function of `A`. We
use the regularized counting function

  `N / 2 - π⁻¹ ∫ y in η..Y, Re tr G(E + i y)`,

where `G` is the Green function of `A`. It equals `∑ k, (1/2 + π⁻¹ arctan ((E - λ_k) / η))` up to the
effect of the cut-off `Y`, which is of size `1 / Y`. Its derivatives in `A` are
expressions in the Green function at the points `E + i η` and `E + i Y` only. At the second point the
Green function is at most `1 / Y`. So no information on other energies is needed, and none on the
norm of `A`.

The idea to compare counting functions through a smooth version built from the Green function is that
of Erdős, Yau and Yin, who integrate `Im tr G` over energies at a fixed height. Here `Re tr G` is
integrated over the heights at a fixed energy.

## Main definitions

* `Matrix.regularizedCount`: the regularized counting function.

## Main statements

* `Matrix.IsHermitian.regularizedCount_eq_sum`: the formula in terms of the eigenvalues.
* `Matrix.IsHermitian.abs_regularizedCount_sub_eigenvalueCount_le`,
  `Matrix.IsHermitian.sum_inv_abs_eigenvalues_sub_le`: the distance from the counting function.
* `Matrix.contDiff_and_norm_iteratedFDeriv_regularizedCount_le`: derivatives along affine families of
  Hermitian matrices.

## References

* [L. Erdős, H.-T. Yau, J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*]
  [erdos_yau_yin2012]

## Tags

random matrix, eigenvalue counting function, Green function comparison
-/

@[expose] public section

open Complex MeasureTheory Set
open scoped ContDiff Nat Real

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The regularized counting function `N / 2 - π⁻¹ ∫ y in η..Y, Re tr G(E + i y)` of a matrix. For a
Hermitian matrix and `0 < η ≤ Y` it is a smooth approximation of the number of eigenvalues in
`(-∞, E]`. For other matrices or parameters it has no meaning. -/
@[blueprint "def:regularized-count"
  (title := /-- Regularized counting function -/)
  (statement := /-- For a complex $N\times N$ matrix $A$ and real $E,\eta,Y$ put $\mathcal N_{\eta,Y}(A,E)=\frac N2-\frac1\pi\int_\eta^Y\operatorname{Re}\operatorname{tr}G(E+\mathrm iy)\,dy$, with the Green function $G$ of $A$, \cref{def:green-function}. -/)]
noncomputable def regularizedCount (A : Matrix n n ℂ) (E η Y : ℝ) : ℝ :=
  Fintype.card n / 2 - π⁻¹ * ∫ y in η..Y, (greenFunction A (E + y * I)).trace.re

/-- The vertical integral of the real part of `1 / (l - (E + i y))`. -/
@[blueprint "lem:arctan-vertical-integral"
  (title := /-- A vertical integral -/)
  (statement := /-- For real $l,E$ and $0<\eta\le Y$, $\int_\eta^Y\operatorname{Re}\frac{dy}{l-E-\mathrm iy}=\arctan\frac{E-l}Y-\arctan\frac{E-l}\eta$, and the integrand is continuous on $[\eta,Y]$. -/)
  (proof := /-- $\frac d{dy}\arctan\frac xy=-\frac x{x^2+y^2}$ for $y>0$. -/)
  (latexEnv := "lemma")]
private theorem integral_re_inv (l E : ℝ) {η Y : ℝ} (hη : 0 < η) (hY : η ≤ Y) :
    IntervalIntegrable (fun y : ℝ ↦ (((l : ℂ) - (E + y * I))⁻¹).re) volume η Y ∧
      ∫ y in η..Y, (((l : ℂ) - (E + y * I))⁻¹).re =
        Real.arctan ((E - l) / Y) - Real.arctan ((E - l) / η) := by
  have e (y : ℝ) : (((l : ℂ) - (E + y * I))⁻¹).re = -(E - l) / ((E - l) ^ 2 + y ^ 2) := by
    rw [inv_re, normSq_apply]
    simp only [sub_re, ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, sub_im, add_im, mul_im, zero_add, zero_sub]
    congr 1 <;> ring
  have hpos {y : ℝ} (hy : y ∈ uIcc η Y) : 0 < y := by
    rw [uIcc_of_le hY] at hy; exact hη.trans_le hy.1
  have hne {y : ℝ} (hy : y ∈ uIcc η Y) : (E - l) ^ 2 + y ^ 2 ≠ 0 := by
    have := hpos hy; positivity
  simp only [e]
  have hi : IntervalIntegrable (fun y : ℝ ↦ -(E - l) / ((E - l) ^ 2 + y ^ 2)) volume η Y :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy ↦ hne hy).intervalIntegrable
  refine ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y ↦ Real.arctan ((E - l) / y)) (fun y hy ↦ ?_) hi⟩
  have h₀ := (hpos hy).ne'
  have h₁ : HasDerivAt (fun y : ℝ ↦ (E - l) / y) (-(E - l) / y ^ 2) y :=
    ((hasDerivAt_const y (E - l)).fun_div (hasDerivAt_id' y) h₀).congr_deriv (by ring)
  refine h₁.arctan.congr_deriv ?_
  have := hne hy
  field_simp
  ring

/-- **The regularized counting function in terms of the eigenvalues.** -/
@[blueprint "lem:regularized-count-eigenvalues"
  (title := /-- The regularized counting function and the eigenvalues -/)
  (statement := /-- Let $A$ be Hermitian with eigenvalues $\lambda_k$ and $0<\eta\le Y$. The function of \cref{def:regularized-count} is $\sum_k\Big(\frac12+\frac1\pi\big(\arctan\frac{E-\lambda_k}\eta-\arctan\frac{E-\lambda_k}Y\big)\Big)$. -/)
  (proof := /-- The trace of the Green function is $\sum_k(\lambda_k-z)^{-1}$ by \cref{lem:green-trace}. Apply \cref{lem:arctan-vertical-integral} to every term. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.regularizedCount_eq_sum {A : Matrix n n ℂ} (hA : A.IsHermitian) (E : ℝ)
    {η Y : ℝ} (hη : 0 < η) (hY : η ≤ Y) :
    regularizedCount A E η Y = ∑ k, (2⁻¹ + π⁻¹ * (Real.arctan ((E - hA.eigenvalues k) / η) -
      Real.arctan ((E - hA.eigenvalues k) / Y))) := by
  have h : ∫ y in η..Y, (greenFunction A (E + y * I)).trace.re =
      ∫ y in η..Y, ∑ k, (((hA.eigenvalues k : ℂ) - (E + y * I))⁻¹).re := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hY] at hy
    rw [hA.trace_greenFunction (hA.isUnit_sub_smul_one (by simpa using (hη.trans_le hy.1).ne')),
      re_sum]
  rw [regularizedCount, h, intervalIntegral.integral_finsetSum fun k _ ↦
    (integral_re_inv (hA.eigenvalues k) E hη hY).1]
  simp only [(integral_re_inv _ E hη hY).2, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The exact signed error of a smoothed step away from the jump. -/
@[blueprint "lem:arctan-step-signed"
  (title := /-- Signed step error -/)
  (statement := /-- For $x\ne0$, $\eta>0$, the error of $1/2+\arctan(x/\eta)/\pi$ from the unit step is $-\arctan(\eta/x)/\pi$. -/)
  (proof := /-- Use the reciprocal identity on each half-line. -/)
  (latexEnv := "lemma")]
private theorem arctan_step_eq {x η : ℝ} (hx : x ≠ 0) (hη : 0 < η) :
    2⁻¹ + π⁻¹ * Real.arctan (x / η) - (if 0 ≤ x then 1 else 0) =
      -(π⁻¹ * Real.arctan (η / x)) := by
    have e : η / x = (x / η)⁻¹ := (inv_div x η).symm
    have hπ0 := Real.pi_ne_zero
    rcases hx.lt_or_gt with h | h
    · rw [ite_eq_right (not_le.2 h), e, Real.arctan_inv_of_neg (div_neg_of_neg_of_pos h hη)]
      field_simp
      ring
    · rw [ite_eq_left h.le, e, Real.arctan_inv_of_pos (div_pos h hη)]
      field_simp
      ring

/-- One term of the difference between the counting functions. -/
@[blueprint "lem:arctan-step"
  (title := /-- The arctangent as a smooth step -/)
  (statement := /-- For $x\ne0$ and $\eta,Y>0$ one has $\big|\frac12+\frac1\pi(\arctan\frac x\eta-\arctan\frac xY)-\mathbf 1(x\ge0)\big|\le\frac\eta{|x|}+\frac{|x|}Y$. -/)
  (proof := /-- $\arctan t+\arctan\frac1t=\pm\frac\pi2$ for $\pm t>0$, and $|\arctan t|\le|t|$. -/)
  (latexEnv := "lemma")]
private theorem abs_arctan_step_le {x : ℝ} (hx : x ≠ 0) {η Y : ℝ} (hη : 0 < η) (hY : 0 < Y) :
    |2⁻¹ + π⁻¹ * (Real.arctan (x / η) - Real.arctan (x / Y)) - (if 0 ≤ x then 1 else 0)| ≤
      η / |x| + |x| / Y := by
  have ha (t : ℝ) : |Real.arctan t| ≤ |t| := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.2 h)]
      exact Real.arctan_le_self h
    · rw [abs_of_nonpos h, abs_of_nonpos (Real.arctan_le_zero.2 h), ← Real.arctan_neg]
      exact Real.arctan_le_self (neg_nonneg.2 h)
  have hπ : π⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have h₁ := arctan_step_eq hx hη
  calc _ = |-(π⁻¹ * Real.arctan (η / x)) - π⁻¹ * Real.arctan (x / Y)| := by
        rw [← h₁]; congr 1; ring
    _ ≤ π⁻¹ * |Real.arctan (η / x)| + π⁻¹ * |Real.arctan (x / Y)| := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (inv_pos.2 Real.pi_pos)]
    _ ≤ 1 * |η / x| + 1 * |x / Y| :=
        add_le_add (mul_le_mul hπ (ha _) (abs_nonneg _) zero_le_one)
          (mul_le_mul hπ (ha _) (abs_nonneg _) zero_le_one)
    _ = _ := by rw [one_mul, one_mul, abs_div, abs_div, abs_of_pos hη, abs_of_pos hY]

/-- **The regularized counting function is close to the counting function** at energies that are not
too close to an eigenvalue. -/
@[blueprint "lem:regularized-count-error"
  (title := /-- Error of the regularized counting function -/)
  (statement := /-- Let $A$ be Hermitian, $0<\eta\le Y$, and let $E$ not be an eigenvalue of $A$. The function of \cref{def:regularized-count} differs from the number of eigenvalues in $(-\infty,E]$, \cref{def:eigenvalue-count}, by at most $\sum_k\big(\frac\eta{|\lambda_k-E|}+\frac{|\lambda_k-E|}Y\big)$. -/)
  (proof := /-- \cref{lem:regularized-count-eigenvalues,lem:arctan-step}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.abs_regularizedCount_sub_eigenvalueCount_le {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {E η Y : ℝ} (hη : 0 < η) (hY : η ≤ Y) (hE : ∀ k, hA.eigenvalues k ≠ E) :
    |regularizedCount A E η Y - hA.eigenvalueCount (Iic E)| ≤
      ∑ k, (η / |hA.eigenvalues k - E| + |hA.eigenvalues k - E| / Y) := by
  classical
  have h : (hA.eigenvalueCount (Iic E) : ℝ) =
      ∑ k, if 0 ≤ E - hA.eigenvalues k then (1 : ℝ) else 0 := by
    rw [hA.eigenvalueCount_eq_card_filter, Finset.sum_boole]
    simp only [mem_Iic, sub_nonneg]
  rw [hA.regularizedCount_eq_sum E hη hY, h, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_sub_comm (hA.eigenvalues k)]
  exact abs_arctan_step_le (sub_ne_zero.2 (hE k).symm) hη (hη.trans_le hY)

/-- The arctangent is 1-Lipschitz. -/
@[blueprint "lem:arctan-distance"
  (title := /-- Distances under arctangent -/)
  (statement := /-- $|\arctan x-\arctan y|\le |x-y|$. -/)
  (proof := /-- The derivative lies in $[0,1]$. -/)
  (latexEnv := "lemma")]
private theorem abs_arctan_sub_le (x y : ℝ) : |Real.arctan x - Real.arctan y| ≤ |x - y| := by
  have h (t : ℝ) (_ : t ∈ Set.univ) : ‖deriv Real.arctan t‖ ≤ 1 := by
    rw [Real.deriv_arctan, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith [sq_nonneg t]
  simpa only [Real.norm_eq_abs, one_mul] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ Real.differentiableAt_arctan t) h (mem_univ y) (mem_univ x)

/-- Subtraction at another energy cancels the inverse-distance tail of a smoothed count. -/
-- leanbrowse: supporting = finite window
@[blueprint "lem:regularized-window-error"
  (title := /-- Error of a smoothed interval count -/)
  (statement := /-- Let $A$ be Hermitian and $E,R$ off its spectrum, $0<\eta\le Y$. The error in the difference of \cref{def:regularized-count} at $E,R$ is at most $\sum_i(\eta|R-E|/(|E-\lambda_i||R-\lambda_i|)+|R-E|/Y)$. -/)
  (proof := /-- Apply \cref{lem:regularized-count-eigenvalues,lem:arctan-step-signed,lem:arctan-distance} before summing. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.abs_regularizedCount_sub_sub_le {A : Matrix n n ℂ}
    (hA : A.IsHermitian) {E R η Y : ℝ} (hη : 0 < η) (hY : η ≤ Y)
    (hE : ∀ i, E ≠ hA.eigenvalues i) (hR : ∀ i, R ≠ hA.eigenvalues i) :
    |regularizedCount A E η Y - regularizedCount A R η Y -
      ((hA.eigenvalueCount (Iic E) : ℝ) - hA.eigenvalueCount (Iic R))| ≤
      ∑ i, (η * |R - E| / (|E - hA.eigenvalues i| * |R - hA.eigenvalues i|) +
        |R - E| / Y) := by
  classical
  have hc (t : ℝ) : (hA.eigenvalueCount (Iic t) : ℝ) =
      ∑ k, if 0 ≤ t - hA.eigenvalues k then (1 : ℝ) else 0 := by
    rw [hA.eigenvalueCount_eq_card_filter, Finset.sum_boole]
    simp only [mem_Iic, sub_nonneg]
  rw [hA.regularizedCount_eq_sum E hη hY, hA.regularizedCount_eq_sum R hη hY, hc, hc,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  set x := E - hA.eigenvalues i
  set y := R - hA.eigenvalues i
  have hx : x ≠ 0 := sub_ne_zero.2 (hE i)
  have hy : y ≠ 0 := sub_ne_zero.2 (hR i)
  have he : y - x = R - E := by unfold x y; ring
  have hp : π⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  calc _ = |π⁻¹ * ((Real.arctan (η / y) - Real.arctan (η / x)) +
          (Real.arctan (y / Y) - Real.arctan (x / Y)))| := by
        congr 1
        linarith only [arctan_step_eq hx hη, arctan_step_eq hy hη]
    _ ≤ 1 * (|η / x - η / y| + |y / Y - x / Y|) := by
        rw [abs_mul, abs_of_pos (inv_pos.2 Real.pi_pos), abs_sub_comm (η / x)]
        exact mul_le_mul hp ((abs_add_le _ _).trans
          (add_le_add (abs_arctan_sub_le _ _) (abs_arctan_sub_le _ _))) (abs_nonneg _) zero_le_one
    _ = _ := by
        rw [one_mul, show η / x - η / y = η * (y - x) / (x * y) by field_simp,
          ← sub_div, he, abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hη,
          abs_of_pos (hη.trans_le hY)]

/-- The sum of the inverse distances of the eigenvalues from `E`, in terms of the Green function at
dyadic heights. -/
@[blueprint "lem:inverse-distance-sum"
  (title := /-- Sum of the inverse distances -/)
  (statement := /-- Let $A$ be Hermitian with eigenvalues $\lambda_k$ and $\kappa\le|\lambda_k-E|<2^J\kappa$ for all $k$, where $\kappa>0$. Then $\sum_k\frac1{|\lambda_k-E|}\le5\sum_{j<J}\operatorname{Im}\operatorname{tr}G(E+\mathrm i2^j\kappa)$, with the Green function of \cref{def:green-function}. -/)
  (proof := /-- If $2^j\kappa\le|x|<2^{j+1}\kappa$ and $y=2^j\kappa$, then $\frac y{x^2+y^2}\ge\frac1{5y}\ge\frac1{5|x|}$. Use the formula $\operatorname{Im}\operatorname{tr}G(E+\mathrm iy)=\sum_k\frac y{(\lambda_k-E)^2+y^2}$, from \cref{lem:green-trace}. -/)
  (latexEnv := "lemma")]
theorem IsHermitian.sum_inv_abs_eigenvalues_sub_le {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {E κ : ℝ} (hκ : 0 < κ) {J : ℕ} (h : ∀ k, κ ≤ |hA.eigenvalues k - E|)
    (hJ : ∀ k, |hA.eigenvalues k - E| < 2 ^ J * κ) :
    ∑ k, |hA.eigenvalues k - E|⁻¹ ≤
      5 * ∑ j ∈ Finset.range J, (greenFunction A (E + (2 ^ j * κ : ℝ) * I)).trace.im := by
  have hy (j : ℕ) : 0 < 2 ^ j * κ := by positivity
  have htr (j : ℕ) : (greenFunction A (E + (2 ^ j * κ : ℝ) * I)).trace.im =
      ∑ k, 2 ^ j * κ / ((hA.eigenvalues k - E) ^ 2 + (2 ^ j * κ) ^ 2) := by
    have him : ((E : ℂ) + (2 ^ j * κ : ℝ) * I).im = 2 ^ j * κ := by
      rw [add_im, ofReal_im, zero_add, im_ofReal_mul, I_im, mul_one]
    rw [hA.trace_greenFunction (hA.isUnit_sub_smul_one (by rw [him]; exact (hy j).ne')), im_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inv_im, normSq_apply]
    simp only [sub_re, ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, sub_im, add_im, mul_im, zero_add, zero_sub]
    congr 1 <;> ring
  simp only [htr]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  set x := |hA.eigenvalues k - E| with hx
  have hx0 : 0 < x := hκ.trans_le (h k)
  -- the dyadic scale of the eigenvalue
  obtain ⟨j, hj₁, hj₂⟩ := exists_nat_pow_near (one_le_div hκ |>.2 (h k)) one_lt_two
  rw [le_div_iff₀ hκ] at hj₁
  rw [div_lt_iff₀ hκ] at hj₂
  have hjJ : j < J := by
    by_contra hc
    have := pow_le_pow_right₀ (one_le_two (α := ℝ)) (not_lt.1 hc)
    exact absurd (hJ k) (not_lt.2 ((mul_le_mul_of_nonneg_right this hκ.le).trans hj₁))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun j ↦ 2 ^ j * κ / ((hA.eigenvalues k - E) ^ 2 + (2 ^ j * κ) ^ 2))
    (fun i _ ↦ by have := hy i; positivity) (Finset.mem_range.2 hjJ)) (by norm_num))
  have hyj := hy j
  rw [pow_succ] at hj₂
  rw [← sq_abs (hA.eigenvalues k - E), ← hx]
  set y := 2 ^ j * κ
  have hxy : x < 2 * y := by linarith
  rw [inv_le_comm₀ hx0 (by positivity), mul_div_assoc', inv_div, div_le_iff₀ (by positivity)]
  nlinarith

section Derivatives

open scoped Matrix.Norms.L2Operator

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The trace as a continuous linear map in the operator norm. -/
@[blueprint "lem:regularized-trace-linear"
  (title := /-- Trace functional -/)
  (statement := /-- The complex trace is continuous and linear. -/)
  (proof := /-- Each diagonal entry is bounded by the operator norm. -/)
  (latexEnv := "lemma")]
private theorem exists_traceCLM (n : Type*) [Fintype n] :
    ∃ ρ : Matrix n n ℂ →L[ℂ] ℂ, ∀ M, ρ M = M.trace := by
  classical
  let ρ : Matrix n n ℂ →L[ℂ] ℂ := (traceLinearMap n ℂ ℂ).mkContinuous (Fintype.card n) fun M ↦ by
    rw [traceLinearMap_apply, trace]
    refine (norm_sum_le_of_le (f := fun i ↦ M.diag i) _ fun i _ ↦
      norm_apply_le_l2_opNorm M i i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hρ (M : Matrix n n ℂ) : ρ M = M.trace := rfl
  exact ⟨ρ, hρ⟩

/-- **Derivatives of the regularized counting function.** Consider the Hermitian matrices `A + T x`,
where `T` is linear, `p * T u * p = T u`, `‖T u‖ ≤ c ‖u‖` and `|tr (T u * M)| ≤ c ‖u‖ ‖M‖` in the operator
norm. The regularized counting function is smooth in `x`. For `i ≥ 1` its `i`-th derivative at `x` is
at most `i! (c Γ) ^ i`, if `Γ` bounds the norms of `p * G * p` for the Green functions `G` of `A + T x`
at `E + i η` and `E + i Y`. -/
@[blueprint "thm:regularized-count-derivatives"
  (title := /-- Derivatives of the regularized counting function -/)
  (statement := /-- Let $F$ be a real normed space, $T$ a real linear map from $F$ to the complex $N\times N$ matrices and $A$ a matrix such that $A+T(x)$ is Hermitian for all $x$. Let $p$ be a matrix with $p\,T(u)\,p=T(u)$, and let $\|T(u)\|\le c\|u\|$ and $|\operatorname{tr}(T(u)M)|\le c\|u\|\|M\|$ for all $u$ and $M$. For $0<\eta\le Y$ the function $f(x)=\mathcal N_{\eta,Y}(A+T(x),E)$ of \cref{def:regularized-count} is infinitely differentiable. If $G$ is the Green function of $A+T(x)$ and $\|p\,G(E+\mathrm i\eta)\,p\|\le\Gamma$, $\|p\,G(E+\mathrm iY)\,p\|\le\Gamma$, then $\|D^if(x)\|\le i!\,(c\Gamma)^i$ for all $i\ge1$. -/)
  (proof := /-- \cref{lem:integrated-trace-derivatives} in the algebra of matrices, with the trace as functional. The Green function at height $y$ has norm at most $1/y$ by \cref{prop:green-norm}. The factor $\frac2\pi$ is at most one. -/)
  (latexEnv := "theorem")]
theorem contDiff_and_norm_iteratedFDeriv_regularizedCount_le {A : Matrix n n ℂ}
    {T : F →ₗ[ℝ] Matrix n n ℂ} (hA : ∀ x, (A + T x).IsHermitian) {p : Matrix n n ℂ}
    (hp : ∀ u, p * T u * p = T u) {c : ℝ} (hc : 0 ≤ c) (hT : ∀ u, ‖T u‖ ≤ c * ‖u‖)
    (htr : ∀ u M, ‖(T u * M).trace‖ ≤ c * ‖u‖ * ‖M‖) (E : ℝ) {η Y : ℝ} (hη : 0 < η)
    (hY : η ≤ Y) :
    ContDiff ℝ ∞ (fun x ↦ regularizedCount (A + T x) E η Y) ∧
    ∀ {x : F} {Γ : ℝ}, ‖p * greenFunction (A + T x) (E + η * I) * p‖ ≤ Γ →
      ‖p * greenFunction (A + T x) (E + Y * I) * p‖ ≤ Γ → ∀ i ≠ 0,
      ‖iteratedFDeriv ℝ i (fun x ↦ regularizedCount (A + T x) E η Y) x‖ ≤ i ! * (c * Γ) ^ i := by
  obtain ⟨ρ, hρ⟩ := exists_traceCLM (n := n)
  let T' : F →L[ℝ] Matrix n n ℂ := T.mkContinuous c hT
  have hT' (u : F) : T' u = T u := rfl
  have hG (x : F) (z : ℂ) : Ring.inverse (A + T x - z • 1) = greenFunction (A + T x) z :=
    (nonsing_inv_eq_ringInverse _).symm
  have him (y : ℝ) : ((E : ℂ) + y * I).im = y := by simp
  obtain ⟨h₁, h₂⟩ := contDiff_and_norm_iteratedFDeriv_integral_trace_le (F := F)
    (𝔸 := Matrix n n ℂ) (a := fun x ↦ A + T x) (a' := T') (E := E) (ρ := ρ) (p := p) (c := c)
    (fun x ↦ T'.hasFDerivAt.const_add A)
    (fun x y hy ↦ (hA x).isUnit_sub_smul_one (by rw [him]; exact hy.ne'))
    (fun x y hy ↦ by
      rw [hG]
      refine ((hA x).norm_greenFunction_le (by rw [him]; exact hy.ne')).trans_eq ?_
      rw [him, abs_of_pos hy])
    (fun M M' ↦ by rw [hρ, hρ, trace_mul_comm]) hp hc hT
    (fun u M ↦ by rw [hρ]; exact htr u M) hη hY
  simp only [hG, hρ] at h₁ h₂
  have he : (fun x ↦ regularizedCount (A + T x) E η Y) = fun x ↦ (Fintype.card n : ℝ) / 2 +
      (-π⁻¹) • ∫ y in η..Y, (greenFunction (A + T x) (E + y * I)).trace.re := by
    funext x
    rw [regularizedCount, smul_eq_mul]
    ring
  rw [he]
  refine ⟨contDiff_const.add (h₁.const_smul _), fun {x Γ} hΓ₁ hΓ₂ i hi ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have hΓ : 0 ≤ Γ := (norm_nonneg _).trans hΓ₁
  have h₃ := h₂ hΓ₁ hΓ₂ i
  have h₁' : ContDiffAt ℝ (i + 1 : ℕ) (fun x ↦
      ∫ y in η..Y, (greenFunction (A + T x) (E + y * I)).trace.re) x :=
    (h₁.of_le (by exact_mod_cast le_top)).contDiffAt
  rw [Nat.succ_eq_add_one, fun_iteratedFDeriv_add_apply contDiffAt_const (h₁'.const_smul _),
    iteratedFDeriv_const_of_ne i.succ_ne_zero, Pi.zero_apply, zero_add,
    iteratedFDeriv_const_smul_apply' h₁', norm_smul, norm_neg, norm_inv,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hπ : 2 * π⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have h₄ : (i ! : ℝ) ≤ (i + 1)! := by exact_mod_cast Nat.factorial_le i.le_succ
  calc _ ≤ π⁻¹ * (2 * (i ! * (c * Γ) ^ (i + 1))) :=
        mul_le_mul_of_nonneg_left h₃ (inv_nonneg.2 Real.pi_pos.le)
    _ = (2 * π⁻¹) * (i ! * (c * Γ) ^ (i + 1)) := by ring
    _ ≤ 1 * ((i + 1)! * (c * Γ) ^ (i + 1)) := by gcongr
    _ = _ := one_mul _

/-- A difference of compressed resolvents and its derivatives at one height. -/
@[blueprint "lem:compression-energy-difference"
  (title := /-- Resolvent differences under perturbation -/)
  (statement := /-- In the setting of \cref{thm:regularized-count-derivatives} let $R_z=pG(z)p$ and $R_w=pG(w)p$ at nonreal parameters have norm at most $M$ at the point in question. The $i$th derivative of the difference has norm at most $i!(2cM)^i\|R_z-R_w\|$. -/)
  (proof := /-- Apply \cref{lem:quadratic-derivative-difference} to \cref{lem:compression-quadratic}. -/)
  (latexEnv := "lemma")]
private theorem compression_sub_le {A : Matrix n n ℂ} {T : F →ₗ[ℝ] Matrix n n ℂ}
    (hA : ∀ x, (A + T x).IsHermitian) {p : Matrix n n ℂ}
    (hp : ∀ u, p * T u * p = T u) {c : ℝ} (hc : 0 ≤ c) (hT : ∀ u, ‖T u‖ ≤ c * ‖u‖)
    {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) {x : F} {M : ℝ}
    (hr : ‖p * greenFunction (A + T x) z * p‖ ≤ M)
    (hs : ‖p * greenFunction (A + T x) w * p‖ ≤ M) :
    let d := fun y ↦ p * greenFunction (A + T y) z * p - p * greenFunction (A + T y) w * p
    ContDiff ℝ ∞ d ∧ ∀ i : ℕ, ‖iteratedFDeriv ℝ i d x‖ ≤ i ! * (2 * c * M) ^ i * ‖d x‖ := by
  let T' := T.mkContinuous c hT
  obtain ⟨B, hB, hd⟩ := exists_compression_quadratic (a' := T') (p := p) hp
  have h {v : ℂ} (hv : v.im ≠ 0) := hd (b := fun y ↦ A + T y - v • 1)
    (fun y ↦ (T'.hasFDerivAt.const_add A).sub_const _) fun y ↦ (hA y).isUnit_sub_smul_one hv
  simp only [← nonsing_inv_eq_ringInverse] at h
  have hM := (norm_nonneg _).trans hr
  have hBc := hB.trans (T'.opNorm_le_bound hc hT)
  exact ⟨(contDiff_and_norm_iteratedFDeriv_le_of_quadratic B (h hz)).1.sub
    (contDiff_and_norm_iteratedFDeriv_le_of_quadratic B (h hw)).1, fun i ↦
    (norm_iteratedFDeriv_sub_le_of_quadratic B (h hz) (h hw) hr hs i).trans (by
      dsimp [greenFunction]; gcongr)⟩

/-- Derivatives of a count difference gain the distance of the compressed resolvents. -/
-- leanbrowse: supporting = two energies
@[blueprint "lem:regularized-window-derivatives"
  (title := /-- Derivatives of a smoothed interval count -/)
  (statement := /-- Under \cref{thm:regularized-count-derivatives}, assume that at heights $\eta,Y$ the compressions at energies $E,R$ have norm at most $M$ and differ by at most $d$. The derivative of order $i+1$ of the count difference plus a constant has norm at most $2c\,i!(2cM)^i d$. -/)
  (proof := /-- Subtract the endpoint pairings in \cref{lem:integral-trace-pairing}, then apply \cref{lem:compression-energy-difference} at each height. -/)
  (latexEnv := "lemma")]
theorem norm_iteratedFDeriv_regularizedCount_sub_le {A : Matrix n n ℂ}
    {T : F →ₗ[ℝ] Matrix n n ℂ} (hA : ∀ x, (A + T x).IsHermitian) {p : Matrix n n ℂ}
    (hp : ∀ u, p * T u * p = T u) {c : ℝ} (hc : 0 ≤ c) (hT : ∀ u, ‖T u‖ ≤ c * ‖u‖)
    (htr : ∀ u M, ‖(T u * M).trace‖ ≤ c * ‖u‖ * ‖M‖) (b E R : ℝ) {η Y : ℝ}
    (hη : 0 < η) (hY : η ≤ Y) {x : F} {M d : ℝ}
    (hG : ∀ y : ℝ, y = η ∨ y = Y →
      let U := p * greenFunction (A + T x) (E + y * I) * p
      let V := p * greenFunction (A + T x) (R + y * I) * p
      ‖U‖ ≤ M ∧ ‖V‖ ≤ M ∧ ‖U - V‖ ≤ d) (i : ℕ) :
    ‖iteratedFDeriv ℝ (i + 1) (fun t ↦ b + (regularizedCount (A + T t) E η Y -
      regularizedCount (A + T t) R η Y)) x‖ ≤ 2 * c * (i ! * (2 * c * M) ^ i * d) := by
  obtain ⟨ρ, hρ⟩ := exists_traceCLM (n := n)
  let T' := T.mkContinuous c hT
  obtain ⟨L, hL, h⟩ := exists_hasFDerivAt_integral_trace (a := fun t ↦ A + T t)
    (a' := T') (ρ := ρ) (p := p) (fun t ↦ T'.hasFDerivAt.const_add A)
    (fun U V ↦ by rw [hρ, hρ, trace_mul_comm]) hp hc (fun u M ↦ by rw [hρ]; exact htr u M)
  let U (a y : ℝ) (t : F) := p * greenFunction (A + T t) (a + y * I) * p
  let D (y : ℝ) (t : F) := U E y t - U R y t
  have hd (a : ℝ) (t : F) : HasFDerivAt (fun t ↦ regularizedCount (A + T t) a η Y)
      ((-π⁻¹) • L (U a Y t - U a η t)) t := by
    have hv := h a (fun t y hy ↦ (hA t).isUnit_sub_smul_one (by simpa using hy.ne'))
      (fun t y hy ↦ by
        rw [← nonsing_inv_eq_ringInverse]
        simpa [abs_of_pos hy, greenFunction] using (hA t).norm_greenFunction_le (z := a + y * I)
          (by simpa using hy.ne')) hη hY t
    simp only [hρ, ← nonsing_inv_eq_ringInverse] at hv
    simpa only [regularizedCount, neg_smul, Pi.smul_apply, smul_eq_mul, U, greenFunction] using!
      (hv.const_smul (π⁻¹)).const_sub ((Fintype.card n : ℝ) / 2)
  have hf : fderiv ℝ (fun t ↦ b + (regularizedCount (A + T t) E η Y -
      regularizedCount (A + T t) R η Y)) =
      ((-π⁻¹) • L) ∘ (fun t ↦ D Y t - D η t) := by
    funext t
    rw [(((hd E t).fun_sub (hd R t)).const_add b).fderiv, ← smul_sub, ← map_sub]
    simp only [Function.comp_apply, smul_apply, D]
    congr 2
    abel
  have hM := (norm_nonneg _).trans (hG η (.inl rfl)).1
  have hd' (y : ℝ) (hy : y = η ∨ y = Y) (hy0 : 0 < y) :
      ContDiff ℝ ∞ (D y) ∧ ‖iteratedFDeriv ℝ i (D y) x‖ ≤ i ! * (2 * c * M) ^ i * d := by
    obtain ⟨h₁, h₂, h₃⟩ := hG y hy
    obtain ⟨hs, hn⟩ := compression_sub_le hA hp hc hT (by simpa using hy0.ne')
      (by simpa using hy0.ne') h₁ h₂
    exact ⟨hs, (hn i).trans (mul_le_mul_of_nonneg_left h₃ (by positivity))⟩
  obtain ⟨sy, by'⟩ := hd' Y (.inr rfl) (hη.trans_le hY)
  obtain ⟨se, be⟩ := hd' η (.inl rfl) hη
  have hl : ‖(-π⁻¹) • L‖ ≤ c := by
    rw [norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg Real.pi_pos.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
      (by linarith [Real.pi_gt_three]))).trans hL
  rw [← norm_iteratedFDeriv_fderiv, hf]
  refine (((-π⁻¹) • L).norm_iteratedFDeriv_comp_left (sy.sub se).contDiffAt
    (by exact_mod_cast le_top)).trans ?_
  rw [fun_iteratedFDeriv_sub_apply (contDiff_infty.1 sy i).contDiffAt
    (contDiff_infty.1 se i).contDiffAt]
  exact (mul_le_mul hl ((norm_sub_le _ _).trans (add_le_add by' be)) (norm_nonneg _)
    hc).trans_eq (by ring)

end Derivatives

end Matrix

end

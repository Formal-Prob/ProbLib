/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Gaussian.EntryDeriv
public import ProbLib.RandomMatrix.Universality.DeformedEquation

import Architect
import ProbLib.LinearAlgebra.DiagonalPerturbation
import ProbLib.LinearAlgebra.Resolvent.Ward
import ProbLib.Probability.Gaussian.ResolventEntryDeriv
import ProbLib.Probability.MomentInequality

/-!
# High moments of the error in the self-consistent equation

Let `H = diagonal V + X` with a centred Gaussian Hermitian matrix `X`, whose parameters in
`ProbabilityTheory.IsGaussianHermitian` are `s a b = t / N` and `τ a b`. We bound all moments of the
error `P_B` of `RandomMatrix.deformedError` by lower moments, with explicit constants and without
any hypothesis on `V`. The proof is one integration by parts. The derivative of the Green function
cancels the leading term, and the Ward identity bounds all other terms. The GUE, the GOE and all
Gaussian matrices with `|τ a b| ≤ θ t / N` are treated together, because the transposed terms are
only estimated in Hilbert–Schmidt norm.

## Main statements

* `RandomMatrix.integral_norm_deformedError_pow_le`: the moment inequality.
* `RandomMatrix.integral_norm_deformedError_pow_le_of_le`: if `t ≤ 4 K N η ^ 2`, the error is of
  order `(1 + K) p / (N η)` in `L ^ (2 p)`, for every `V`.

## Tags

random matrix, Green function, deformed semicircle law, integration by parts
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] {V : n → ℝ} {t : ℝ} {z m : ℂ} {B : n → ℂ}
  {H A : Matrix n n ℂ}

/-! ### Entry derivatives -/

section EntryDeriv

variable {D : Matrix n n ℂ}

/-- The normalized trace as a linear form in the diagonal. -/
@[blueprint "lem:green-trace-sum"
  (title := /-- The normalized trace as a linear form -/)
  (statement := /-- $g=\sum_c\frac1NG_{cc}$, with $g$ from \cref{def:green-trace}. -/)
  (proof := /-- The definition of the trace. -/)
  (latexEnv := "lemma")]
private theorem greenTrace_eq_sum (H : Matrix n n ℂ) (z : ℂ) :
    greenTrace H z = ∑ c, (Fintype.card n : ℂ)⁻¹ * greenFunction H z c c := by
  rw [greenTrace, trace, Finset.mul_sum]
  rfl

/-- The normalized trace has bounded entry derivatives. -/
-- leanbrowse: supporting = the normalized trace has bounded entry derivatives
@[blueprint "lem:green-trace-bounded-derivatives"
  (title := /-- The normalized trace has bounded entry derivatives -/)
  (statement := /-- Let $D$ be Hermitian and $\operatorname{Im}z\ne0$. The normalized trace of \cref{def:green-trace} for $D+A$ has bounded entry derivatives in $A$, \cref{def:bounded-entry-derivatives}. -/)
  (proof := /-- \cref{lem:green-diagonal-bounded-derivatives,lem:green-trace-sum}. -/)
  (latexEnv := "lemma")]
theorem hasBoundedEntryDeriv_greenTrace (hD : D.IsHermitian) (hz : z.im ≠ 0) :
    HasBoundedEntryDeriv fun A ↦ greenTrace (D + A) z := by
  simp only [greenTrace_eq_sum]
  exact hD.hasBoundedEntryDeriv_sum_mul_greenFunction hz _

/-- The entry derivative of the normalized trace. -/
-- leanbrowse: supporting = entry derivative of the normalized trace
@[blueprint "lem:green-trace-entry-derivative"
  (title := /-- Entry derivative of the normalized trace -/)
  (statement := /-- For Hermitian $D,A$ and $\operatorname{Im}z\ne0$, $\partial_{kl}g=-\frac1N(G^2)_{lk}$, with $g$ from \cref{def:green-trace} for $D+A$. -/)
  (proof := /-- \cref{lem:green-diagonal-entry-derivative,lem:green-trace-sum}. -/)
  (latexEnv := "lemma")]
theorem entryDeriv_greenTrace (hD : D.IsHermitian) (hz : z.im ≠ 0) (hA : A.IsHermitian) (k l : n) :
    entryDeriv (fun A ↦ greenTrace (D + A) z) A k l = -((Fintype.card n : ℂ)⁻¹ *
      (greenFunction (D + A) z * greenFunction (D + A) z) l k) := by
  simp only [greenTrace_eq_sum]
  rw [hD.entryDeriv_sum_mul_greenFunction hz hA fun _ ↦ (Fintype.card n : ℂ)⁻¹]
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun a _ ↦ by rw [mul_diagonal]; ring)

variable (V) in
/-- The deterministic approximation at the random argument has bounded entry derivatives. -/
-- leanbrowse: supporting = bounded entry derivatives of the deterministic approximation
@[blueprint "lem:deformed-diagonal-bounded-derivatives"
  (title := /-- Bounded entry derivatives of the deterministic approximation -/)
  (statement := /-- Let $D$ be Hermitian, $\operatorname{Im}z>0$ and $t\ge0$. Then $A\mapsto M_a(g(A))$, with $M$ from \cref{def:deformed-diagonal} and $g(A)$ the normalized trace for $D+A$, has bounded entry derivatives, \cref{def:bounded-entry-derivatives}. -/)
  (proof := /-- \cref{lem:bounded-deriv-inv}: the imaginary part of the denominator is at most $-\operatorname{Im}z$ by \cref{lem:green-trace-im-pos}. Use \cref{lem:green-trace-bounded-derivatives,lem:bounded-deriv-sub,lem:bounded-deriv-const-mul,lem:bounded-deriv-const}. -/)
  (latexEnv := "lemma")]
theorem hasBoundedEntryDeriv_deformedDiag (hD : D.IsHermitian) (hz : 0 < z.im) (ht : 0 ≤ t)
    (a : n) : HasBoundedEntryDeriv fun A ↦ deformedDiag V t z (greenTrace (D + A) z) a := by
  have : Nonempty n := ⟨a⟩
  refine .inv ((HasBoundedEntryDeriv.const (V a - z)).sub
    ((hasBoundedEntryDeriv_greenTrace hD hz.ne').const_mul t)) hz fun A hA ↦ ?_
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  have := im_greenTrace_pos (hD.add hA) hz
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul]
  rw [le_abs]
  right
  linarith [mul_nonneg ht this.le]

variable (V) in
/-- The entry derivative of the deterministic approximation at the random argument. -/
-- leanbrowse: supporting = entry derivative of the deterministic approximation
@[blueprint "lem:deformed-diagonal-entry-derivative"
  (title := /-- Entry derivative of the deterministic approximation -/)
  (statement := /-- For Hermitian $D,A$, $\operatorname{Im}z>0$ and $t\ge0$, $\partial_{kl}M_a(g)=-\frac tNM_a(g)^2(G^2)_{lk}$, with the notation of \cref{def:deformed-diagonal,def:green-trace}. -/)
  (proof := /-- \cref{lem:entry-derivative-comp} and \cref{lem:green-trace-entry-derivative}, with \cref{lem:green-trace-bounded-derivatives,lem:green-trace-im-pos}. -/)
  (latexEnv := "lemma")]
theorem entryDeriv_deformedDiag (hD : D.IsHermitian) (hz : 0 < z.im) (ht : 0 ≤ t)
    (hA : A.IsHermitian) (a k l : n) :
    entryDeriv (fun A ↦ deformedDiag V t z (greenTrace (D + A) z) a) A k l =
      -(t * (Fintype.card n : ℂ)⁻¹ * deformedDiag V t z (greenTrace (D + A) z) a ^ 2 *
        (greenFunction (D + A) z * greenFunction (D + A) z) l k) := by
  have : Nonempty n := ⟨a⟩
  have hg := im_greenTrace_pos (hD.add hA) hz
  have h0 := sub_sub_mul_ne_zero (by positivity : 0 < z.im + t * (greenTrace (D + A) z).im) (V a)
  have hφ : HasDerivAt (fun w : ℂ ↦ ((V a : ℂ) - z - t * w)⁻¹)
      (-(-(t * 1)) / ((V a : ℂ) - z - t * greenTrace (D + A) z) ^ 2) (greenTrace (D + A) z) :=
    (((hasDerivAt_id _).const_mul (t : ℂ)).const_sub ((V a : ℂ) - z)).fun_inv h0
  have hd := (hasBoundedEntryDeriv_greenTrace hD hz.ne').differentiableAt A hA
  refine (entryDeriv_comp hφ hd k l).trans ?_
  rw [entryDeriv_greenTrace hD hz.ne' hA, deformedDiag]
  field_simp

variable (V B) in
/-- The error has bounded entry derivatives. -/
-- leanbrowse: supporting = bounded entry derivatives of the error
@[blueprint "lem:deformed-error-bounded-derivatives"
  (title := /-- Bounded entry derivatives of the error -/)
  (statement := /-- Let $D$ be Hermitian, $\operatorname{Im}z>0$ and $t\ge0$. The error $P_B$ of \cref{def:deformed-error} for $D+A$ has bounded entry derivatives in $A$, \cref{def:bounded-entry-derivatives}. -/)
  (proof := /-- \cref{lem:deformed-diagonal-bounded-derivatives,lem:green-bounded-derivatives} and the closure of the class, \cref{lem:bounded-deriv-sum,lem:bounded-deriv-sub,lem:bounded-deriv-const-mul}. -/)
  (latexEnv := "lemma")]
theorem hasBoundedEntryDeriv_deformedError (hD : D.IsHermitian) (hz : 0 < z.im) (ht : 0 ≤ t) :
    HasBoundedEntryDeriv fun A ↦ deformedError V t z B (D + A) :=
  (HasBoundedEntryDeriv.sum _ fun a _ ↦ ((hasBoundedEntryDeriv_deformedDiag V hD hz ht a).sub
    (hD.hasBoundedEntryDeriv_greenFunction hz.ne' a a)).const_mul (B a)).const_mul _

variable (V B) in
/-- The entry derivative of the error in the entry `(k, l)` is the entry `(l, k)` of
`N⁻¹ • G * diagonal c * G`, where `c = B - t ⟨B M²⟩`. -/
-- leanbrowse: supporting = entry derivative of the error
@[blueprint "lem:deformed-error-entry-derivative"
  (title := /-- Entry derivative of the error -/)
  (statement := /-- For Hermitian $D,A$, $\operatorname{Im}z>0$ and $t\ge0$, $\partial_{kl}P_B=\frac1N(G\operatorname{diag}(c)G)_{lk}$ with $c_a=B_a-\frac tN\sum_jB_jM_j(g)^2$, where $P_B$ is as in \cref{def:deformed-error}. -/)
  (proof := /-- Insert \cref{lem:deformed-diagonal-entry-derivative,lem:green-entry-derivative}, with \cref{lem:entry-derivative-sum,lem:entry-derivative-sub,lem:entry-derivative-const-mul}. -/)
  (latexEnv := "lemma")]
theorem entryDeriv_deformedError (hD : D.IsHermitian) (hz : 0 < z.im) (ht : 0 ≤ t)
    (hA : A.IsHermitian) (k l : n) :
    entryDeriv (fun A ↦ deformedError V t z B (D + A)) A k l =
      (Fintype.card n : ℂ)⁻¹ * (greenFunction (D + A) z * diagonal (fun a ↦ B a -
        t * ((Fintype.card n : ℂ)⁻¹ * ∑ j, B j * deformedDiag V t z (greenTrace (D + A) z) j ^ 2)) *
          greenFunction (D + A) z) l k := by
  have hM (a : n) := hasBoundedEntryDeriv_deformedDiag V hD hz ht a
  have hG (a : n) := hD.hasBoundedEntryDeriv_greenFunction hz.ne' a a
  have hs (a : n) := ((hM a).sub (hG a)).const_mul (B a)
  have hu := (hD.add hA).isUnit_sub_smul_one hz.ne'
  simp only [deformedError]
  rw [entryDeriv_const_mul ((HasBoundedEntryDeriv.sum _ fun a _ ↦ hs a).differentiableAt A hA),
    entryDeriv_sum _ fun a _ ↦ (hs a).differentiableAt A hA]
  have h (a : n) : entryDeriv (fun A ↦ B a * (deformedDiag V t z (greenTrace (D + A) z) a -
      greenFunction (D + A) z a a)) A k l = B a * (-(t * (Fintype.card n : ℂ)⁻¹ *
        deformedDiag V t z (greenTrace (D + A) z) a ^ 2 *
          (greenFunction (D + A) z * greenFunction (D + A) z) l k) +
        greenFunction (D + A) z a k * greenFunction (D + A) z l a) := by
    rw [entryDeriv_const_mul (((hM a).sub (hG a)).differentiableAt A hA),
      entryDeriv_sub ((hM a).differentiableAt A hA)
        ((hG a).differentiableAt A hA), entryDeriv_deformedDiag V hD hz ht hA,
      entryDeriv_greenFunction hu,
      sub_neg_eq_add]
  simp only [h]
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [mul_diagonal, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_add,
    Finset.sum_add_distrib]
  rw [add_comm, sub_eq_add_neg]
  congr 1
  · exact Finset.sum_congr rfl fun a _ ↦ by ring
  · simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

end EntryDeriv

/-! ### The moment inequality -/

section Moment

variable (V t z B) in
/-- The factor `B M conj(P) |P| ^ (2 q)` of the test function. -/
@[blueprint "def:deformed-test-function"
  (title := /-- Test function -/)
  (statement := /-- $u_a=B_aM_a(g)\,\overline{P_B}\,|P_B|^{2q}$, with the notation of \cref{def:deformed-diagonal,def:deformed-error}. -/)]
private noncomputable def testFun (q : ℕ) (a : n) (H : Matrix n n ℂ) : ℂ :=
  B a * deformedDiag V t z (greenTrace H z) a *
    (conj (deformedError V t z B H) *
      (deformedError V t z B H * conj (deformedError V t z B H)) ^ q)

variable {D : Matrix n n ℂ} (V B)

/-- The test function has bounded entry derivatives. -/
@[blueprint "lem:deformed-test-bounded-derivatives"
  (title := /-- Bounded derivatives of the test function for a deformed matrix -/)
  (statement := /-- Let $D$ be Hermitian, $\operatorname{Im}z>0$ and $t\ge0$. The function of \cref{def:deformed-test-function} for $D+A$ has bounded entry derivatives in $A$, \cref{def:bounded-entry-derivatives}. -/)
  (proof := /-- \cref{lem:deformed-error-bounded-derivatives,lem:deformed-diagonal-bounded-derivatives,lem:bounded-deriv-mul,lem:bounded-deriv-pow,lem:bounded-deriv-conj}. -/)
  (latexEnv := "lemma")]
private theorem hasBoundedEntryDeriv_testFun (hD : D.IsHermitian) (hz : 0 < z.im) (ht : 0 ≤ t)
    (q : ℕ) (a : n) : HasBoundedEntryDeriv fun A ↦ testFun V t z B q a (D + A) := by
  have hP := hasBoundedEntryDeriv_deformedError V B hD hz ht
  exact ((hasBoundedEntryDeriv_deformedDiag V hD hz ht a).const_mul (B a)).mul
    (hP.star.mul ((hP.mul hP.star).pow q))

/-- The size of the test function. -/
@[blueprint "lem:deformed-test-bound"
  (title := /-- Size of the test function -/)
  (statement := /-- If $|B_a|\le1$ and $b=\operatorname{Im}z+t\operatorname{Im}g$, then $|u_a|\le b^{-1}|P_B|^{2q+1}$, with $u$ from \cref{def:deformed-test-function}. -/)
  (proof := /-- \cref{lem:deformed-diagonal-norm}. -/)
  (latexEnv := "lemma")]
private theorem norm_testFun_le [Nonempty n] (hH : H.IsHermitian) (hz : 0 < z.im) (ht : 0 ≤ t)
    (hB : ∀ a, ‖B a‖ ≤ 1) (q : ℕ) (a : n) :
    ‖testFun V t z B q a H‖ ≤
      (z.im + t * (greenTrace H z).im)⁻¹ * ‖deformedError V t z B H‖ ^ (2 * q + 1) := by
  have hg := im_greenTrace_pos hH hz
  have hb : 0 < z.im + t * (greenTrace H z).im := by positivity
  rw [testFun, norm_mul, norm_mul]
  refine mul_le_mul ?_ (le_of_eq ?_) (norm_nonneg _) (inv_nonneg.2 hb.le)
  · exact (mul_le_of_le_one_left (norm_nonneg _) (hB a)).trans (norm_deformedDiag_le V a hb)
  · simp only [norm_mul, norm_pow, RCLike.norm_conj]; ring

/-- Pointwise bound for the entry derivative of the test function. -/
@[blueprint "lem:deformed-test-derivative"
  (title := /-- Derivative of the test function -/)
  (statement := /-- Let $|B_a|\le1$, $b=\operatorname{Im}z+t\operatorname{Im}g$ and $K=G\operatorname{diag}(c)G$ with $c$ from \cref{lem:deformed-error-entry-derivative}. Then $|\partial_{kl}u_a|\le\frac1N\big(tb^{-2}|P_B|^{2q+1}|(G^2)_{lk}|+b^{-1}|P_B|^{2q}((q+1)|K_{kl}|+q|K_{lk}|)\big)$, with $u$ from \cref{def:deformed-test-function}. -/)
  (proof := /-- \cref{lem:entry-derivative-mul}, \cref{lem:entry-derivative-moment-test}, \cref{lem:deformed-diagonal-entry-derivative,lem:deformed-error-entry-derivative,lem:deformed-diagonal-norm}. -/)
  (latexEnv := "lemma")]
private theorem norm_entryDeriv_testFun_le [Nonempty n] (hD : D.IsHermitian) (hz : 0 < z.im)
    (ht : 0 ≤ t) (hB : ∀ a, ‖B a‖ ≤ 1) (hA : A.IsHermitian) (q : ℕ) (a k l : n) :
    let G := greenFunction (D + A) z
    let b := z.im + t * (greenTrace (D + A) z).im
    let K := G * diagonal (fun a ↦ B a - t * ((Fintype.card n : ℂ)⁻¹ *
      ∑ j, B j * deformedDiag V t z (greenTrace (D + A) z) j ^ 2)) * G
    let P := ‖deformedError V t z B (D + A)‖
    ‖entryDeriv (fun A ↦ testFun V t z B q a (D + A)) A k l‖ ≤
      (Fintype.card n : ℝ)⁻¹ * (t * b⁻¹ ^ 2 * P ^ (2 * q + 1) * ‖(G * G) l k‖ +
        b⁻¹ * P ^ (2 * q) * ((q + 1) * ‖K k l‖ + q * ‖K l k‖)) := by
  intro G b K P
  have hg := im_greenTrace_pos (hD.add hA) hz
  have hb : 0 < b := by positivity
  have hP := hasBoundedEntryDeriv_deformedError V B hD hz ht
  have hM := hasBoundedEntryDeriv_deformedDiag V hD hz ht a
  have hd (k l : n) : ‖entryDeriv (fun A ↦ deformedError V t z B (D + A)) A k l‖ =
      (Fintype.card n : ℝ)⁻¹ * ‖K l k‖ := by
    rw [entryDeriv_deformedError V B hD hz ht hA, norm_mul, norm_inv, Complex.norm_natCast]
  have hMb : ‖deformedDiag V t z (greenTrace (D + A) z) a‖ ≤ b⁻¹ := norm_deformedDiag_le V a hb
  have h₁ := norm_entryDeriv_conj_mul_pow_le (hP.differentiableAt A hA) q k l
  rw [hd, hd] at h₁
  simp only [testFun]
  rw [entryDeriv_mul ((hM.const_mul (B a)).differentiableAt A hA)
    ((hP.star.mul ((hP.mul hP.star).pow q)).differentiableAt A hA),
    entryDeriv_const_mul (hM.differentiableAt A hA), entryDeriv_deformedDiag V hD hz ht hA]
  have h₂ : ‖conj (deformedError V t z B (D + A)) * (deformedError V t z B (D + A) *
      conj (deformedError V t z B (D + A))) ^ q‖ = P ^ (2 * q + 1) := by
    simp only [norm_mul, norm_pow, RCLike.norm_conj]; ring
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul _ (entryDeriv _ _ _ _), h₂, norm_mul (B a), norm_mul (B a), norm_neg]
  have h₃ : ‖(t : ℂ) * (Fintype.card n : ℂ)⁻¹ * deformedDiag V t z (greenTrace (D + A) z) a ^ 2 *
      (G * G) l k‖ ≤ t * (Fintype.card n : ℝ)⁻¹ * b⁻¹ ^ 2 * ‖(G * G) l k‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg ht]
    gcongr
  calc _ ≤ 1 * (t * (Fintype.card n : ℝ)⁻¹ * b⁻¹ ^ 2 * ‖(G * G) l k‖) * P ^ (2 * q + 1) +
        1 * b⁻¹ * (P ^ (2 * q) * ((q + 1) * ((Fintype.card n : ℝ)⁻¹ * ‖K k l‖) +
          q * ((Fintype.card n : ℝ)⁻¹ * ‖K l k‖))) := by
        gcongr
        exacts [hB a, hB a]
    _ = _ := by ring

/-- Bound for the terms of the integration by parts in which the test function is differentiated. -/
@[blueprint "lem:deformed-derivative-terms"
  (title := /-- Terms with a derivative of the test function -/)
  (statement := /-- Let $|B_a|\le1$, $\eta=\operatorname{Im}z$, $b=\eta+t\operatorname{Im}g$. Both $\sum_{ab}|G_{ba}||\partial_{ba}u_a|$ and $\sum_{ab}|G_{ba}||\partial_{ab}u_a|$ are at most $\frac{\operatorname{Im}g}{\eta^2}\Big(\frac{t|P_B|^{2q+1}}{b^2}+\frac{(2q+1)|P_B|^{2q}}b\big(1+\frac{t\operatorname{Im}g+t|P_1|}b\big)\Big)$, with $u$ from \cref{def:deformed-test-function}. -/)
  (proof := /-- Insert \cref{lem:deformed-test-derivative} and use \cref{lem:green-hs-pairing}. The vector $c$ is bounded by \cref{lem:deformed-average-sq,lem:deformed-error-one}. -/)
  (latexEnv := "lemma")]
private theorem sum_norm_mul_norm_entryDeriv_testFun_le [Nonempty n] (hD : D.IsHermitian)
    (hz : 0 < z.im) (ht : 0 ≤ t) (hB : ∀ a, ‖B a‖ ≤ 1) (hA : A.IsHermitian) (q : ℕ) :
    let G := greenFunction (D + A) z
    let g := (greenTrace (D + A) z).im
    let b := z.im + t * g
    let P := ‖deformedError V t z B (D + A)‖
    let T := g / z.im ^ 2 * (t * b⁻¹ ^ 2 * P ^ (2 * q + 1) + (2 * q + 1) * b⁻¹ * P ^ (2 * q) *
      (1 + (t * g / b + t * ‖deformedError V t z 1 (D + A)‖ / b)))
    (∑ a, ∑ b, ‖G b a‖ * ‖entryDeriv (fun A ↦ testFun V t z B q a (D + A)) A b a‖ ≤ T) ∧
      ∑ a, ∑ b, ‖G b a‖ * ‖entryDeriv (fun A ↦ testFun V t z B q a (D + A)) A a b‖ ≤ T := by
  intro G g b P T
  have hH := hD.add hA
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hg : 0 < g := im_greenTrace_pos hH hz
  have hb : 0 < b := by positivity
  set c : n → ℂ := fun a ↦ B a - t * ((Fintype.card n : ℂ)⁻¹ *
    ∑ j, B j * deformedDiag V t z (greenTrace (D + A) z) j ^ 2) with hc
  set γ := 1 + (t * g / b + t * ‖deformedError V t z 1 (D + A)‖ / b)
  have hcγ (a : n) : ‖c a‖ ≤ γ := by
    refine (norm_sub_le _ _).trans (add_le_add (hB a) (le_trans ?_
      ((mul_average_norm_sq_le (V := V) hz ht hg).trans_eq (by rw [deformedError_one]))))
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg ht]
    gcongr
    refine norm_sum_le_of_le _ fun j _ ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (hB j)
  obtain ⟨h₁, h₂⟩ :=
    hH.sum_norm_greenFunction_mul_norm_conj_diagonal_le hz (by positivity : 0 ≤ γ) hcγ
  obtain ⟨h₃, h₄⟩ := hH.sum_norm_greenFunction_mul_norm_conj_diagonal_le hz zero_le_one
    (c := fun _ : n ↦ (1 : ℂ)) (by simp)
  simp only [diagonal_one, mul_one] at h₃ h₄
  have hE := norm_entryDeriv_testFun_le V B hD hz ht hB hA q
  have key {x y w : n → n → ℝ} {S : ℝ} (hx : ∑ a, ∑ b, ‖G b a‖ * x a b ≤ 1 * S)
      (hy : ∑ a, ∑ b, ‖G b a‖ * y a b ≤ γ * S) (hw : ∑ a, ∑ b, ‖G b a‖ * w a b ≤ γ * S)
      (hS : S = (greenFunction (D + A) z).trace.im / z.im ^ 2) :
      ∑ a, ∑ b', ‖G b' a‖ * ((Fintype.card n : ℝ)⁻¹ * (t * b⁻¹ ^ 2 * P ^ (2 * q + 1) * x a b' +
        b⁻¹ * P ^ (2 * q) * ((q + 1) * y a b' + q * w a b'))) ≤ T := by
    calc _ = (Fintype.card n : ℝ)⁻¹ * (t * b⁻¹ ^ 2 * P ^ (2 * q + 1) *
          (∑ a, ∑ b, ‖G b a‖ * x a b) + b⁻¹ * P ^ (2 * q) * ((q + 1) *
            (∑ a, ∑ b, ‖G b a‖ * y a b) + q * ∑ a, ∑ b, ‖G b a‖ * w a b)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (Fintype.card n : ℝ)⁻¹ * (t * b⁻¹ ^ 2 * P ^ (2 * q + 1) * (1 * S) +
          b⁻¹ * P ^ (2 * q) * ((q + 1) * (γ * S) + q * (γ * S))) := by gcongr
      _ = (Fintype.card n : ℝ)⁻¹ * S * (t * b⁻¹ ^ 2 * P ^ (2 * q + 1) +
          (2 * q + 1) * b⁻¹ * P ^ (2 * q) * γ) := by ring
      _ = T := by rw [hS, im_trace_greenFunction, mul_div_assoc, inv_mul_cancel_left₀ hN.ne']
  constructor
  · refine le_trans ?_ (key h₃ h₂ h₁ rfl)
    gcongr with a _ b'
    exact hE a b' a
  · refine le_trans ?_ (key h₄ h₁ h₂ rfl)
    gcongr with a _ b'
    exact hE a a b'

/-- The self-consistent equation, before integration by parts. -/
@[blueprint "lem:deformed-equation"
  (title := /-- The self-consistent equation for a deformed matrix -/)
  (statement := /-- Let $H=\operatorname{diag}(V)+A$ with $A$ Hermitian, $\operatorname{Im}z>0$ and $t\ge0$. Then $|P_B|^{2q+2}=\frac1N\Big(\sum_{ab}A_{ab}G_{ba}u_a+tg\sum_aG_{aa}u_a\Big)$, with $u$ from \cref{def:deformed-test-function}. -/)
  (proof := /-- $(AG)_{aa}=1-(V_a-z)G_{aa}$ and $M_a(g)(V_a-z-tg)=1$. -/)
  (latexEnv := "lemma")]
private theorem deformedError_mul_eq [Nonempty n] (hA : A.IsHermitian) (hz : 0 < z.im) (ht : 0 ≤ t)
    (q : ℕ) :
    let H := diagonal (fun a ↦ (V a : ℂ)) + A
    ((‖deformedError V t z B H‖ ^ (2 * q + 2) : ℝ) : ℂ) = (Fintype.card n : ℂ)⁻¹ *
      (∑ a, ∑ b, A a b * (greenFunction H z b a * testFun V t z B q a H) +
        t * greenTrace H z * ∑ a, greenFunction H z a a * testFun V t z B q a H) := by
  intro H
  have hH : H.IsHermitian := (isHermitian_diagonal_ofReal V).add hA
  have hg := im_greenTrace_pos hH hz
  set Φ := conj (deformedError V t z B H) *
    (deformedError V t z B H * conj (deformedError V t z B H)) ^ q with hΦ
  have h₁ : ((‖deformedError V t z B H‖ ^ (2 * q + 2) : ℝ) : ℂ) = deformedError V t z B H * Φ := by
    rw [hΦ, ← mul_assoc, ← pow_succ', Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have h₂ (a : n) : ∑ b, A a b * greenFunction H z b a =
      1 - (V a - z) * greenFunction H z a a := by
    have h := congrFun (congrFun (sub_smul_one_mul_greenFunction
      (hH.isUnit_sub_smul_one hz.ne')) a) a
    have h' : (H - z • 1) * greenFunction H z = A * greenFunction H z +
        diagonal (fun a ↦ (V a : ℂ) - z) * greenFunction H z := by
      rw [← add_mul]
      congr 1
      ext i j
      simp only [H, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        diagonal_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [h', Matrix.add_apply, diagonal_mul, one_apply_eq, Matrix.mul_apply] at h
    exact eq_sub_of_add_eq h
  have h₃ (a : n) : (deformedDiag V t z (greenTrace H z) a) *
      (V a - z - t * greenTrace H z) = 1 := by
    refine inv_mul_cancel₀ fun h ↦ ?_
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.zero_im] at this
    linarith [mul_nonneg ht hg.le]
  rw [h₁, deformedError, mul_assoc, Finset.sum_mul, Finset.mul_sum (a := (t : ℂ) * greenTrace H z),
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, h₂, testFun, ← hΦ]
  linear_combination (B a * greenFunction H z a a * Φ) * h₃ a

/-- The terms of the integration by parts, after the cancellation. -/
@[blueprint "lem:deformed-divergence"
  (title := /-- Integration by parts after the cancellation -/)
  (statement := /-- In the situation of \cref{lem:deformed-derivative-terms} let $|\tau_{ab}|\le\theta t/N$ and let $T$ be the bound there. Then $\Big|\sum_{ab}\big(\frac tN\partial_{ba}+\tau_{ab}\partial_{ab}\big)(G_{ba}u_a)+tg\sum_aG_{aa}u_a\Big|\le\frac tN\Big((1+\theta)T+\theta\frac{N\operatorname{Im}g}{\eta b}|P_B|^{2q+1}\Big)$. -/)
  (proof := /-- By \cref{lem:green-entry-derivative}, $\partial_{ba}G_{ba}=-G_{bb}G_{aa}$, which cancels the last term. The transposed term $\partial_{ab}G_{ba}=-G_{ba}^2$ is bounded by \cref{lem:ward-sum,lem:deformed-test-bound}, the others by \cref{lem:deformed-derivative-terms}. -/)
  (latexEnv := "lemma")]
private theorem norm_divergence_le [Nonempty n] (hD : D.IsHermitian) (hz : 0 < z.im) (ht : 0 ≤ t)
    (hB : ∀ a, ‖B a‖ ≤ 1) (hA : A.IsHermitian) (q : ℕ) {τ : Matrix n n ℂ} {θ : ℝ}
    (hτ : ∀ a b, ‖τ a b‖ ≤ θ * (t / Fintype.card n)) :
    let G := greenFunction (D + A) z
    let g := (greenTrace (D + A) z).im
    let b := z.im + t * g
    let P := ‖deformedError V t z B (D + A)‖
    let T := g / z.im ^ 2 * (t * b⁻¹ ^ 2 * P ^ (2 * q + 1) + (2 * q + 1) * b⁻¹ * P ^ (2 * q) *
      (1 + (t * g / b + t * ‖deformedError V t z 1 (D + A)‖ / b)))
    let F := fun a b A ↦ greenFunction (D + A) z b a * testFun V t z B q a (D + A)
    ‖∑ a, ∑ b, (((t / Fintype.card n : ℝ) : ℂ) * entryDeriv (F a b) A b a +
        τ a b * entryDeriv (F a b) A a b) +
      t * greenTrace (D + A) z * ∑ a, G a a * testFun V t z B q a (D + A)‖ ≤
      t / Fintype.card n * ((1 + θ) * T +
        θ * (Fintype.card n * g / z.im * (b⁻¹ * P ^ (2 * q + 1)))) := by
  intro G g b P T F
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hH := hD.add hA
  have hg : 0 < g := im_greenTrace_pos hH hz
  have hu := hH.isUnit_sub_smul_one hz.ne'
  have hF (a b k l : n) : entryDeriv (F a b) A k l =
      -(G b k * G l a) * testFun V t z B q a (D + A) +
        G b a * entryDeriv (fun A ↦ testFun V t z B q a (D + A)) A k l := by
    rw [entryDeriv_mul ((hD.hasBoundedEntryDeriv_greenFunction hz.ne' b a).differentiableAt A hA)
      ((hasBoundedEntryDeriv_testFun V B hD hz ht q a).differentiableAt A hA),
      entryDeriv_greenFunction hu]
  have hc : ∑ a, ∑ b, ((t / Fintype.card n : ℝ) : ℂ) * (G b b * G a a *
      testFun V t z B q a (D + A)) =
      t * greenTrace (D + A) z * ∑ a, G a a * testFun V t z B q a (D + A) := by
    rw [greenTrace, trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    push_cast
    simp only [diag_apply, G]
    ring
  obtain ⟨h₁, h₂⟩ := sum_norm_mul_norm_entryDeriv_testFun_le V B hD hz ht hB hA q
  have h₃ : ∑ a, ∑ b, ‖G b a‖ ^ 2 * ‖testFun V t z B q a (D + A)‖ ≤
      Fintype.card n * g / z.im * (b⁻¹ * P ^ (2 * q + 1)) := by
    rw [← im_trace_greenFunction, ← hH.sum_sum_norm_sq_greenFunction hz.ne', Finset.sum_comm,
      Finset.sum_mul]
    simp only [Finset.sum_mul]
    gcongr
    exact norm_testFun_le V B hH hz ht hB q _
  have hθ : 0 ≤ θ * (t / Fintype.card n) :=
    (norm_nonneg _).trans (hτ (Classical.arbitrary n) (Classical.arbitrary n))
  rw [← hc]
  simp only [← Finset.sum_add_distrib, hF]
  calc _ ≤ ∑ a, ∑ b', (t / Fintype.card n * (‖G b' a‖ *
        ‖entryDeriv (fun A ↦ testFun V t z B q a (D + A)) A b' a‖) +
          θ * (t / Fintype.card n) * (‖G b' a‖ ^ 2 * ‖testFun V t z B q a (D + A)‖ + ‖G b' a‖ *
            ‖entryDeriv (fun A ↦ testFun V t z B q a (D + A)) A a b'‖)) := by
        refine norm_sum_le_of_le _ fun a _ ↦ norm_sum_le_of_le _ fun b' _ ↦ ?_
        rw [show ∀ x u v w y s : ℂ, x * (-(u * v) * w + y) + s + x * (u * v * w) = x * y + s by
          intros; ring]
        refine norm_add_le_of_le ?_ ?_
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        · rw [norm_mul]
          refine mul_le_mul (hτ a b') ((norm_add_le _ _).trans_eq ?_) (norm_nonneg _) hθ
          simp only [norm_mul, norm_neg, sq]
    _ ≤ t / Fintype.card n * T + θ * (t / Fintype.card n) *
        (Fintype.card n * g / z.im * (b⁻¹ * P ^ (2 * q + 1)) + T) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        gcongr
    _ = _ := by ring

/-- Collecting the constants. -/
@[blueprint "lem:deformed-collect"
  (title := /-- Collecting the constants -/)
  (statement := /-- With $b=\eta+tg$, $Q=1/(N\eta)$ and $\kappa=Q\min(\frac t{4\eta},\frac1g)$, the bound for the divergence, divided by $N$, is at most $(\theta+(1+\theta)\kappa)QU+(1+\theta)c(2Q^2+\kappa Qp_1)W$. Here $U,W,p_1,c$ stand for $|P_B|^{2q+1}$, $|P_B|^{2q}$, $|P_1|$, $2q+1$. -/)
  (proof := /-- $tg\le b$ and $t^2g/b^2\le\min(\frac t{4\eta},\frac1g)$. -/)
  (latexEnv := "lemma")]
private theorem collect_le {N η g t θ p₁ U W c : ℝ} (hN : 0 < N) (hη : 0 < η) (hg : 0 < g)
    (ht : 0 ≤ t) (hθ : 0 ≤ θ) (hp : 0 ≤ p₁) (hU : 0 ≤ U) (hW : 0 ≤ W) (hc : 0 ≤ c) :
    let b := η + t * g
    let Q := (N * η)⁻¹
    let κ := Q * min (t / (4 * η)) g⁻¹
    N⁻¹ * (t / N * ((1 + θ) * (g / η ^ 2 * (t * b⁻¹ ^ 2 * U + c * b⁻¹ * W *
      (1 + (t * g / b + t * p₁ / b)))) + θ * (N * g / η * (b⁻¹ * U)))) ≤
      (θ + (1 + θ) * κ) * Q * U + (1 + θ) * c * (2 * Q ^ 2 + κ * Q * p₁) * W := by
  intro b Q κ
  have hb : 0 < b := by positivity
  set μ := min (t / (4 * η)) g⁻¹
  have h₁ : t * g * b⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hb]; simp only [b]; linarith
  have h₂ : t ^ 2 * g * b⁻¹ ^ 2 ≤ μ := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    rw [← div_le_iff₀ (by positivity)]
    refine le_min ?_ ?_
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ t * (η - t * g) ^ 2 := by positivity
      simp only [b]; linarith
    · rw [← one_div, div_le_div_iff₀ (by positivity) hg]
      have : 0 ≤ η * (η + 2 * (t * g)) := by positivity
      simp only [b]; linarith
  have hQ : 0 < Q := by positivity
  calc _ = θ * Q * U * (t * g * b⁻¹) + (1 + θ) * Q ^ 2 * U * (t ^ 2 * g * b⁻¹ ^ 2) +
        (1 + θ) * c * Q ^ 2 * W * (t * g * b⁻¹ + (t * g * b⁻¹) * (t * g * b⁻¹) +
          (t ^ 2 * g * b⁻¹ ^ 2) * p₁) := by
        simp only [Q]; field_simp; ring
    _ ≤ θ * Q * U * 1 + (1 + θ) * Q ^ 2 * U * μ +
        (1 + θ) * c * Q ^ 2 * W * (1 + 1 * 1 + μ * p₁) := by gcongr
    _ = _ := by simp only [κ]; ring

/-- The rate `κ` is at most `K` if `t ≤ 4 K N η ^ 2`. -/
@[blueprint "lem:deformed-rate"
  (title := /-- Bound for the rate -/)
  (statement := /-- If $t\le4KN\eta^2$ with $\eta=\operatorname{Im}z$, then $0\le\frac1{N\eta}\min(\frac t{4\eta},\frac1{\operatorname{Im}g})\le K$, with $g$ from \cref{def:green-trace}. -/)
  (proof := /-- Use the first term of the minimum, and \cref{lem:green-trace-im-pos}. -/)
  (latexEnv := "lemma")]
private theorem momentRate_mem [Nonempty n] (hD : D.IsHermitian) (hA : A.IsHermitian)
    (hz : 0 < z.im) (ht : 0 ≤ t) {K : ℝ} (htK : t ≤ 4 * K * Fintype.card n * z.im ^ 2) :
    (Fintype.card n * z.im)⁻¹ * min (t / (4 * z.im)) (greenTrace (D + A) z).im⁻¹ ∈ Set.Icc 0 K := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hg := im_greenTrace_pos (hD.add hA) hz
  refine ⟨by positivity, (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans ?_⟩
  rw [inv_mul_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  linarith

/-- The bound in the moment inequality is a bounded function. -/
@[blueprint "lem:deformed-bound-integrable"
  (title := /-- Integrability of the bound -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, $H=\operatorname{diag}(V)+X$, $\theta,t\ge0$, $\eta=\operatorname{Im}z>0$, $Q=\frac1{N\eta}$ and $\kappa=Q\min(\frac t{4\eta},\frac1{\operatorname{Im}g})$, with $g$ from \cref{def:green-trace} and $P_B$ from \cref{def:deformed-error}. Then $(\theta+(1+\theta)\kappa)Q|P_B|^{2q+1}+(1+\theta)(2q+1)(2Q^2+\kappa Q|P_1|)|P_B|^{2q}$ is integrable. -/)
  (proof := /-- It is measurable and bounded, by \cref{lem:deformed-error-bounded-derivatives,lem:green-trace-bounded-derivatives,lem:bounded-deriv-integrable}. -/)
  (latexEnv := "lemma")]
private theorem integrable_momentBound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [Nonempty n] {X : Ω → Matrix n n ℂ} {τ : Matrix n n ℂ} {σ : Matrix n n ℝ} {θ : ℝ}
    (hX : IsGaussianHermitian X P σ τ) (hD : D.IsHermitian) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    (hz : 0 < z.im) (q : ℕ) :
    let Q := (Fintype.card n * z.im)⁻¹
    let κ := fun ω ↦ Q * min (t / (4 * z.im)) (greenTrace (D + X ω) z).im⁻¹
    Integrable (fun ω ↦ (θ + (1 + θ) * κ ω) * Q * ‖deformedError V t z B (D + X ω)‖ ^ (2 * q + 1) +
      (1 + θ) * (2 * q + 1) * (2 * Q ^ 2 + κ ω * Q * ‖deformedError V t z 1 (D + X ω)‖) *
        ‖deformedError V t z B (D + X ω)‖ ^ (2 * q)) P := by
  intro Q κ
  have := hX.isProbabilityMeasure
  have hP (B : n → ℂ) := hasBoundedEntryDeriv_deformedError V B hD hz ht
  have m₁ (B : n → ℂ) : AEMeasurable (fun ω ↦ deformedError V t z B (D + X ω)) P :=
    (hX.integrable_of_hasBoundedEntryDeriv (hP B)).1.aemeasurable
  have m₂ : AEMeasurable (fun ω ↦ greenTrace (D + X ω) z) P :=
    (hX.integrable_of_hasBoundedEntryDeriv
      (hasBoundedEntryDeriv_greenTrace hD hz.ne')).1.aemeasurable
  have m₃ : AEMeasurable κ P :=
    (aemeasurable_const.min (Complex.measurable_im.comp_aemeasurable m₂).inv).const_mul _
  obtain ⟨C, hC⟩ := (hP B).exists_norm_le
  obtain ⟨C₁, hC₁⟩ := (hP 1).exists_norm_le
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hQ : 0 < Q := by positivity
  have hκ (ω : Ω) : 0 ≤ κ ω := by
    have := im_greenTrace_pos (hD.add (hX.isHermitian ω)) hz
    positivity
  have hκ' (ω : Ω) : κ ω ≤ Q * (t / (4 * z.im)) := by
    simp only [κ]; gcongr; exact min_le_left _ _
  refine Integrable.of_bound (AEMeasurable.aestronglyMeasurable (by fun_prop))
    ((θ + (1 + θ) * (Q * (t / (4 * z.im)))) * Q * C ^ (2 * q + 1) + (1 + θ) * (2 * q + 1) *
      (2 * Q ^ 2 + (Q * (t / (4 * z.im))) * Q * C₁) * C ^ (2 * q)) (ae_of_all _ fun ω ↦ ?_)
  have h₁ := hC _ (hX.isHermitian ω)
  have h₂ := hC₁ _ (hX.isHermitian ω)
  have h₃ := hκ ω
  have h₄ : 0 ≤ C₁ := (norm_nonneg _).trans h₂
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  exacts [hκ' ω, hκ' ω]

/-- **High moments of the error in the self-consistent equation.** Let `G` be the Green function of
`diagonal V + X`, where `X` is a Gaussian Hermitian matrix with parameters `s a b = t / N` and
`|τ a b| ≤ θ t / N`. For the GUE `θ = 0`, for the GOE `θ = 1`. There is no hypothesis on
`V`, and all constants are explicit. -/
@[blueprint "thm:deformed-moment-inequality"
  (title := /-- Moment inequality for the deformed Gaussian law -/)
  (statement := /-- Let $X$ be a Gaussian Hermitian $N\times N$ matrix as in \cref{def:gaussian-hermitian} with $s_{ab}=t/N$ and $|t_{ab}|\le\theta t/N$. Let $V\in\mathbb R^N$, $|B_a|\le1$, $\eta=\operatorname{Im}z>0$, $Q=\frac1{N\eta}$ and $\kappa=Q\min(\frac t{4\eta},\frac1{\operatorname{Im}g})$. For $H=\operatorname{diag}(V)+X$ and every $q\in\mathbb N$, $$\mathbb E|P_B|^{2q+2}\le\mathbb E\big[(\theta+(1+\theta)\kappa)Q|P_B|^{2q+1}+(1+\theta)(2q+1)(2Q^2+\kappa Q|P_1|)|P_B|^{2q}\big],$$ with $P_B$ from \cref{def:deformed-error} and $g$ from \cref{def:green-trace}. The right side is integrable. -/)
  (proof := /-- Take expectations in \cref{lem:deformed-equation} and integrate by parts with \cref{thm:gaussian-ibp-matrix}; the functions are admissible by \cref{lem:deformed-test-bounded-derivatives,lem:green-bounded-derivatives}. Bound the result with \cref{lem:deformed-divergence,lem:deformed-collect,lem:deformed-bound-integrable}. -/)
  (latexEnv := "theorem")]
theorem integral_norm_deformedError_pow_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [Nonempty n] {X : Ω → Matrix n n ℂ} {τ : Matrix n n ℂ} {θ : ℝ}
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    (hτ : ∀ a b, ‖τ a b‖ ≤ θ * (t / Fintype.card n)) (hB : ∀ a, ‖B a‖ ≤ 1) (hz : 0 < z.im)
    (q : ℕ) :
    let H := fun ω ↦ diagonal (fun a ↦ (V a : ℂ)) + X ω
    let Q := (Fintype.card n * z.im)⁻¹
    let κ := fun ω ↦ Q * min (t / (4 * z.im)) (greenTrace (H ω) z).im⁻¹
    let R := fun ω ↦ (θ + (1 + θ) * κ ω) * Q * ‖deformedError V t z B (H ω)‖ ^ (2 * q + 1) +
      (1 + θ) * (2 * q + 1) * (2 * Q ^ 2 + κ ω * Q * ‖deformedError V t z 1 (H ω)‖) *
        ‖deformedError V t z B (H ω)‖ ^ (2 * q)
    Integrable R P ∧ ∫ ω, ‖deformedError V t z B (H ω)‖ ^ (2 * q + 2) ∂P ≤ ∫ ω, R ω ∂P := by
  intro H Q κ R
  have := hX.isProbabilityMeasure
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hD : (diagonal fun a ↦ (V a : ℂ)).IsHermitian := isHermitian_diagonal_ofReal V
  have hH (ω : Ω) : (H ω).IsHermitian := hD.add (hX.isHermitian ω)
  have hR : Integrable R P := integrable_momentBound V B hX hD ht hθ hz q
  refine ⟨hR, ?_⟩
  let F := fun a b A ↦ greenFunction (diagonal (fun a ↦ (V a : ℂ)) + A) z b a *
    testFun V t z B q a (diagonal (fun a ↦ (V a : ℂ)) + A)
  let E := fun A ↦ t * greenTrace (diagonal (fun a ↦ (V a : ℂ)) + A) z *
    ∑ a, F a a A
  have hF (a b : n) : HasBoundedEntryDeriv (F a b) :=
    (hD.hasBoundedEntryDeriv_greenFunction hz.ne' b a).mul
      (hasBoundedEntryDeriv_testFun V B hD hz ht q a)
  have hE : HasBoundedEntryDeriv E := ((hasBoundedEntryDeriv_greenTrace hD hz.ne').const_mul t).mul
    (.sum _ fun a _ ↦ hF a a)
  obtain ⟨i₁, i₂, h₁⟩ := hX.integral_sum_apply_mul hF
  have i₃ := (hX.integrable_of_hasBoundedEntryDeriv hE).1
  have h₂ : ((∫ ω, ‖deformedError V t z B (H ω)‖ ^ (2 * q + 2) ∂P : ℝ) : ℂ) =
      ∫ ω, (Fintype.card n : ℂ)⁻¹ * (∑ a, ∑ b, (((t / Fintype.card n : ℝ) : ℂ) *
        entryDeriv (F a b) (X ω) b a + τ a b * entryDeriv (F a b) (X ω) a b) + E (X ω)) ∂P := by
    rw [← integral_complex_ofReal, integral_const_mul, integral_add i₂ i₃, ← h₁,
      ← integral_add i₁ i₃, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω ↦
      deformedError_mul_eq V B (hX.isHermitian ω) hz ht q)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h₂]
  refine norm_integral_le_of_norm_le hR (ae_of_all _ fun ω ↦ ?_)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_divergence_le V B hD hz ht hB (hX.isHermitian ω) q hτ)
    (inv_nonneg.2 hN.le)).trans ?_
  exact collect_le hN hz (im_greenTrace_pos (hH ω) hz) ht hθ (norm_nonneg _) (by positivity)
    (by positivity) (by positivity)

/-- **Moments of the error above the scale `√(t / N)`.** If `t ≤ 4 K N η ^ 2`, then the moment of
order `2 p` of the error is at most `(6 (1 + K) p / (N η)) ^ (2 p)`. This holds for every `V`, and
for every Gaussian Hermitian matrix with parameters `s a b = t / N` and `|τ a b| ≤ t / N`, in
particular for the GUE and the GOE. -/
@[blueprint "thm:deformed-moments"
  (title := /-- Moments of the error above the scale $\sqrt{t/N}$ -/)
  (statement := /-- In the situation of \cref{thm:deformed-moment-inequality} let $\theta=1$ and $t\le4KN\eta^2$. Then $\mathbb E|P_B|^{2p}\le\big(\frac{6(1+K)p}{N\eta}\big)^{2p}$ for every $p\ge1$ and every $V$. -/)
  (proof := /-- By \cref{lem:deformed-rate}, $\kappa\le K$. Apply \cref{thm:self-improving-moment} with \cref{thm:deformed-moment-inequality}, first for $B=1$ and then for general $B$. -/)
  (latexEnv := "theorem")]
theorem integral_norm_deformedError_pow_le_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Nonempty n] {X : Ω → Matrix n n ℂ} {τ : Matrix n n ℂ} {K : ℝ}
    (hX : IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ) (ht : 0 ≤ t)
    (hτ : ∀ a b, ‖τ a b‖ ≤ t / Fintype.card n) (hB : ∀ a, ‖B a‖ ≤ 1) (hz : 0 < z.im)
    (hK : 0 ≤ K) (htK : t ≤ 4 * K * Fintype.card n * z.im ^ 2) {p : ℕ} (hp : p ≠ 0) :
    ∫ ω, ‖deformedError V t z B (diagonal (fun a ↦ (V a : ℂ)) + X ω)‖ ^ (2 * p) ∂P ≤
      (6 * (1 + K) * p * (Fintype.card n * z.im)⁻¹) ^ (2 * p) := by
  have := hX.isProbabilityMeasure
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hD : (diagonal fun a ↦ (V a : ℂ)).IsHermitian := isHermitian_diagonal_ofReal V
  set Q : ℝ := (Fintype.card n * z.im)⁻¹ with hQ
  have hQ0 : 0 < Q := by positivity
  set M : ℝ := 6 * (1 + K) * (q + 1) * Q with hM
  have hi (B : n → ℂ) :
      Integrable (fun ω ↦
        ‖deformedError V t z B (diagonal (fun a ↦ (V a : ℂ)) + X ω)‖ ^ (2 * q + 2)) P := by
    have := (hX.integrable_of_hasBoundedEntryDeriv
      ((hasBoundedEntryDeriv_deformedError V B hD hz ht).pow (2 * q + 2))).1.norm
    simpa only [norm_pow] using this
  have key (B : n → ℂ) (hB : ∀ a, ‖B a‖ ≤ 1)
      (h : ∫ ω, ‖deformedError V t z 1 (diagonal (fun a ↦ (V a : ℂ)) + X ω)‖ ^ (2 * q + 2) ∂P ≤
        max (∫ ω, ‖deformedError V t z B (diagonal (fun a ↦ (V a : ℂ)) + X ω)‖ ^ (2 * q + 2) ∂P)
          (M ^ (2 * q + 2))) :
      ∫ ω, ‖deformedError V t z B (diagonal (fun a ↦ (V a : ℂ)) + X ω)‖ ^ (2 * q + 2) ∂P ≤
        M ^ (2 * q + 2) := by
    have hκ (ω : Ω) := momentRate_mem hD (hX.isHermitian ω) hz ht htK
    refine integral_pow_le_of_integral_pow_le (a := (1 + 2 * K) * Q)
      (b := 4 * (2 * q + 1) * Q ^ 2) (d := 2 * (2 * q + 1) * K * Q) (e := 0) (fun ω ↦ norm_nonneg _)
      (fun ω ↦ norm_nonneg _) (by positivity) (by positivity) (by positivity) le_rfl (by positivity)
      (hi B) (hi 1) (fun ω ↦ ?_) (fun ω ↦ ?_)
      ((integral_norm_deformedError_pow_le V B hX ht zero_le_one (by simpa using hτ)
        hB hz q).2.trans_eq (by rw [zero_mul, add_zero])) h ?_
    · have := (hκ ω).1
      positivity
    · have h₁ := (hκ ω).1
      have h₂ := (hκ ω).2
      calc _ ≤ (1 + (1 + 1) * K) * Q *
            ‖deformedError V t z B (diagonal (fun a ↦ (V a : ℂ)) + X ω)‖ ^ (2 * q + 1) +
            (1 + 1) * (2 * q + 1) * (2 * Q ^ 2 + K * Q *
              ‖deformedError V t z 1 (diagonal (fun a ↦ (V a : ℂ)) + X ω)‖) *
              ‖deformedError V t z B (diagonal (fun a ↦ (V a : ℂ)) + X ω)‖ ^ (2 * q) := by gcongr
        _ = _ := by ring
    · set m : ℝ := 6 * (1 + K) * (q + 1) with hm
      have hq : (0 : ℝ) ≤ q := q.cast_nonneg
      have h₁ : 6 * (q + 1 : ℝ) ≤ m := by nlinarith [mul_nonneg hK hq]
      have h₂ : 1 + 2 * K + 2 * (2 * q + 1) * K ≤ 2 / 3 * m := by nlinarith
      have h₃ : (1 + 2 * K + 2 * (2 * q + 1) * K) * m + 4 * (2 * q + 1) ≤ m ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ m)]
      rw [add_zero]
      calc _ = ((1 + 2 * K + 2 * (2 * q + 1) * K) * m + 4 * (2 * q + 1)) * Q ^ 2 := by
            rw [hM]; ring
        _ ≤ m ^ 2 * Q ^ 2 := by gcongr
        _ = _ := by rw [hM]; ring
  have h₁ := key 1 (fun a ↦ by simp) (le_max_left _ _)
  have h₂ := key B hB (h₁.trans (le_max_right _ _))
  simpa only [Nat.succ_eq_add_one, Nat.mul_add, mul_one, hM, Nat.cast_add, Nat.cast_one] using h₂

end Moment

end RandomMatrix

end

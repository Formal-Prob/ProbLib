/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import ProbLib.LinearAlgebra.HermitianSingle
public import ProbLib.Probability.Gaussian.WignerMatrix
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import ProbLib.Probability.MatrixBorelSpace
import ProbLib.Probability.Gaussian.Generator
import ProbLib.RandomMatrix.Model.CumulantExpansion
import ProbLib.RandomMatrix.Model.GaussianInterpolation
import ProbLib.RandomMatrix.Model.GaussianSplitting
import ProbLib.RandomMatrix.Model.WignerSum

/-!
# Comparison along the Ornstein–Uhlenbeck interpolation

Let `H` be a matrix of Wigner type and let `Z` be an independent Gaussian Hermitian matrix with the
same variances and pseudo-variances. The matrices `H_r = e^{-r/2} H + √(1 - e^{-r}) Z` have the
covariance of `H` for all `r`. Therefore the terms of first and second order in the derivative of
`𝔼 f(H_r)` cancel, and the derivative is controlled by third derivatives of `f` in single entries and
by third moments of the entries.

The bound for the third derivatives may be any integrable random variable. So one can use a good
bound on an event of large probability and a crude one on its complement, and no supremum over a
continuum of matrices has to be measurable.

## Main statements

* `RandomMatrix.IsWignerType.exists_hasDerivAt_integral_interpolation`: the bound for the derivative.
* `RandomMatrix.IsWignerType.norm_integral_interpolation_sub_le`: comparison of `H_r` with `H`.

## Tags

Ornstein–Uhlenbeck, Green function comparison, four moment theorem, random matrix
-/

public section

open Complex Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexConjugate Matrix.Norms.Elementwise

namespace RandomMatrix

/-- The combination of two directional derivatives that occurs in an entry derivative. -/
private theorem exists_combination {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v w : E)
    {c : ℝ} (hv : ‖v‖ ≤ c) (hw : ‖w‖ ≤ c) :
    ∃ Λ : (E →L[ℝ] ℂ) →L[ℝ] ℂ, ‖Λ‖ ≤ c ∧ ∀ T, Λ T = 2⁻¹ * (T v - I * T w) := by
  have hc : 0 ≤ c := (norm_nonneg v).trans hv
  let Λ : (E →L[ℝ] ℂ) →L[ℝ] ℂ := (2⁻¹ : ℂ) • (ContinuousLinearMap.apply ℝ ℂ v -
    I • ContinuousLinearMap.apply ℝ ℂ w)
  have hΛ (T : E →L[ℝ] ℂ) : Λ T = 2⁻¹ * (T v - I * T w) := rfl
  refine ⟨Λ, Λ.opNorm_le_bound hc fun T ↦ ?_, hΛ⟩
  rw [hΛ, norm_mul, norm_inv, RCLike.norm_ofNat]
  have h₁ := (T.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg T))
  have h₂ := (T.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg T))
  have h₃ := norm_sub_le (T v) (I * T w)
  rw [norm_mul, norm_I, one_mul] at h₃
  linarith

/-- Regularity of a combination of two directional derivatives. -/
@[blueprint "lem:directional-combination"
  (title := /-- Combinations of directional derivatives -/)
  (statement := /-- Let $E$ be a real normed space, $f\colon E\to\mathbb C$ three times continuously differentiable at $A$, $\|v\|,\|w\|\le c$ and $g(M)=\frac12(Df(M)v-\mathrm iDf(M)w)$. Then $g$ is twice continuously differentiable at $A$, $|g(A)|\le c\|Df(A)\|$, $\|D^2g(A)\|\le c\|D^3f(A)\|$, and $|\frac12(Dg(A)v'-\mathrm iDg(A)w')|\le c^2\|D^2f(A)\|$ if $\|v'\|,\|w'\|\le c$. -/)
  (proof := /-- $g$ is a linear function of norm at most $c$ of $Df$. -/)
  (latexEnv := "lemma")]
private theorem combination_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} {A : E} (hf : ContDiffAt ℝ 3 f A) {v w : E} {c : ℝ} (hv : ‖v‖ ≤ c)
    (hw : ‖w‖ ≤ c) {g : E → ℂ} (hg : ∀ M, g M = 2⁻¹ * (fderiv ℝ f M v - I * fderiv ℝ f M w)) :
    ContDiffAt ℝ 2 g A ∧ ‖g A‖ ≤ c * ‖iteratedFDeriv ℝ 1 f A‖ ∧
      ‖iteratedFDeriv ℝ 2 g A‖ ≤ c * ‖iteratedFDeriv ℝ 3 f A‖ ∧
      ∀ v' w' : E, ‖v'‖ ≤ c → ‖w'‖ ≤ c →
        ‖2⁻¹ * (fderiv ℝ g A v' - I * fderiv ℝ g A w')‖ ≤ c * c * ‖iteratedFDeriv ℝ 2 f A‖ := by
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_combination v w hv hw
  have e : g = Λ ∘ fderiv ℝ f := funext fun M ↦ by rw [hg, Function.comp_apply, hΛ']
  have hd : ContDiffAt ℝ 2 (fderiv ℝ f) A := hf.fderiv_right (by norm_num)
  have hc : 0 ≤ c := (norm_nonneg v).trans hv
  refine ⟨?_, ?_, ?_, fun v' w' hv' hw' ↦ ?_⟩
  · rw [e]; exact Λ.contDiff.contDiffAt.comp A hd
  · rw [e, Function.comp_apply, norm_iteratedFDeriv_one]
    exact (Λ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hΛ (norm_nonneg _))
  · rw [e, ← norm_iteratedFDeriv_fderiv (n := 2)]
    exact (Λ.norm_iteratedFDeriv_comp_left (n := 2) hd le_rfl).trans
      (mul_le_mul_of_nonneg_right hΛ (norm_nonneg _))
  · obtain ⟨Λ', hΛ₁, hΛ₂⟩ := exists_combination v' w' hv' hw'
    rw [← hΛ₂, ← norm_iteratedFDeriv_fderiv (n := 1)]
    refine (Λ'.le_opNorm _).trans ?_
    rw [← norm_iteratedFDeriv_one, e, mul_assoc]
    exact mul_le_mul hΛ₁ ((Λ.norm_iteratedFDeriv_comp_left (n := 1) hd (by norm_num)).trans
      (mul_le_mul_of_nonneg_right hΛ (norm_nonneg _))) (norm_nonneg _) hc

variable {n Ω : Type*} [Fintype n] [DecidableEq n]

/-- Hermitian matrix units of numbers of modulus one have entries of modulus at most two. -/
private theorem norm_hermitianSingle_le (a b : n) {x : ℂ} (hx : ‖x‖ = 1) :
    ‖hermitianSingle a b x‖ ≤ 2 := by
  have h (i j c d : n) (y : ℂ) (hy : ‖y‖ = 1) : ‖single i j y c d‖ ≤ 1 := by
    rw [single_apply]; split_ifs <;> simp [hy]
  refine (Matrix.norm_le_iff (by norm_num)).2 fun i j ↦ ?_
  rw [hermitianSingle_apply, Matrix.add_apply]
  refine (norm_add_le _ _).trans ?_
  linarith [h a b i j x hx, h b a i j (conj x) (by rwa [RCLike.norm_conj])]

/-- Smoothness and bounds of an entry derivative. -/
@[blueprint "lem:entry-derivative-smooth"
  (title := /-- Regularity of entry derivatives -/)
  (statement := /-- Let $f$ be three times continuously differentiable over $\mathbb R$ at all Hermitian matrices, and $g=\partial_{ab}f$, \cref{def:entry-derivative}. Then $g$ is twice continuously differentiable there, $|g(A)|\le2\|Df(A)\|$, $|\partial_{ij}g(A)|\le4\|D^2f(A)\|$, and the second derivative of $u\mapsto g(A+\Delta_{ab}(u))$, \cref{def:hermitian-single}, is at most the third derivative of $u\mapsto f(A+\Delta_{ab}(u))$ in norm. -/)
  (proof := /-- By \cref{lem:entry-derivative-hermitian-single} $\partial_{ab}f(A)$ has the form of \cref{lem:directional-combination} with $c=2$, and $\partial_{ab}f(A+\Delta_{ab}(u))$ has this form with $c=1$ for the function $u\mapsto f(A+\Delta_{ab}(u))$ on $\mathbb C$. -/)
  (latexEnv := "lemma")]
private theorem entryDeriv_regular {f : Matrix n n ℂ → ℂ}
    (hf : ∀ A : Matrix n n ℂ, A.IsHermitian → ContDiffAt ℝ 3 f A) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (a b : n) :
    ContDiffAt ℝ 2 (fun M ↦ entryDeriv f M a b) A ∧
      ‖entryDeriv f A a b‖ ≤ 2 * ‖iteratedFDeriv ℝ 1 f A‖ ∧
      (∀ i j, ‖entryDeriv (fun M ↦ entryDeriv f M a b) A i j‖ ≤ 4 * ‖iteratedFDeriv ℝ 2 f A‖) ∧
      ∀ u : ℂ, ‖iteratedFDeriv ℝ 2 (fun u ↦ entryDeriv f (A + hermitianSingle a b u) a b) u‖ ≤
        ‖iteratedFDeriv ℝ 3 (fun u ↦ f (A + hermitianSingle a b u)) u‖ := by
  have h1 (i j : n) := norm_hermitianSingle_le i j norm_one
  have hI (i j : n) := norm_hermitianSingle_le i j norm_I
  obtain ⟨c₁, c₂, -, c₄⟩ := combination_regular (E := Matrix n n ℂ) (hf A hA) (h1 a b) (hI a b)
    (g := fun M ↦ entryDeriv f M a b) fun M ↦ (entryDeriv_eq_hermitianSingle f M a b).1
  refine ⟨c₁, c₂, fun i j ↦ ?_, fun u ↦ ?_⟩
  · rw [(entryDeriv_eq_hermitianSingle _ A i j).1]
    exact (c₄ _ _ (h1 i j) (hI i j)).trans_eq (by norm_num)
  · have hh (u : ℂ) : (A + hermitianSingle a b u).IsHermitian :=
      hA.add (isHermitian_hermitianSingle a b u)
    have hl (u : ℂ) : HasFDerivAt (fun u ↦ A + hermitianSingle a b u) (hermitianSingle a b) u :=
      (hermitianSingle a b).hasFDerivAt.const_add _
    have hF : ContDiff ℝ 3 fun u ↦ f (A + hermitianSingle a b u) :=
      contDiff_iff_contDiffAt.2 fun u ↦ (hf _ (hh u)).comp u
        (contDiffAt_const.add (hermitianSingle a b).contDiff.contDiffAt)
    refine (combination_regular (E := ℂ) hF.contDiffAt norm_one.le norm_I.le
      (g := fun u ↦ entryDeriv f (A + hermitianSingle a b u) a b)
      fun u ↦ ?_).2.2.1.trans_eq (one_mul _)
    have hd (v : ℂ) : fderiv ℝ (fun u ↦ f (A + hermitianSingle a b u)) u v =
        fderiv ℝ f (A + hermitianSingle a b u) (hermitianSingle a b v) :=
      congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T v)
        (((hf _ (hh u)).differentiableAt (by norm_num)).hasFDerivAt.comp u (hl u)).fderiv
    rw [hd, hd]
    exact (entryDeriv_eq_hermitianSingle f _ a b).1

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {H Z : Ω → Matrix n n ℂ} {s : Matrix n n ℝ}
  {t : Matrix n n ℂ}

omit [Fintype n] in
/-- The matrices of the interpolation are of Wigner type and have the covariance of `H`. -/
@[blueprint "lem:interpolation-covariance"
  (title := /-- Covariance along the interpolation -/)
  (statement := /-- Let $H$ be of Wigner type, \cref{def:wigner-type}, and $Z$ an independent centred Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with the variances of $H$ and the same $\mathbb Eh_{ij}^2$ for $i\ne j$. If $\alpha^2+\rho^2=1$, then $\alpha H+\rho Z$ is of Wigner type with the same variances and the same $\mathbb Eh_{ij}^2$ for $i\ne j$. -/)
  (proof := /-- Second moments of independent centred variables are additive. -/)
  (latexEnv := "lemma")]
private theorem interpolation_covariance [Finite n] (h : IsWignerType H P)
    (hZ : IsGaussianHermitian Z P s t) (hind : IndepFun H Z P)
    (hv : ∀ i j, varianceMatrix Z P i j = varianceMatrix H P i j)
    (hp : ∀ i j, i ≠ j → ∫ ω, Z ω i j * Z ω i j ∂P = ∫ ω, H ω i j * H ω i j ∂P) {α ρ : ℝ}
    (hαρ : α ^ 2 + ρ ^ 2 = 1) :
    IsWignerType (fun ω ↦ α • H ω + ρ • Z ω) P ∧
      (∀ i j, varianceMatrix (fun ω ↦ α • H ω + ρ • Z ω) P i j = varianceMatrix H P i j) ∧
      ∀ i j, i ≠ j → ∫ ω, (α • H ω + ρ • Z ω) i j * (α • H ω + ρ • Z ω) i j ∂P =
        ∫ ω, H ω i j * H ω i j ∂P := by
  have := Fintype.ofFinite n
  have hm (c : ℝ) : Measurable fun M : Matrix n n ℂ ↦ c • M := measurable_id.const_smul c
  have hind' : IndepFun (fun ω ↦ α • H ω) (fun ω ↦ ρ • Z ω) P := hind.comp (hm α) (hm ρ)
  have hadd := (h.smul α).varianceMatrix_add (hZ.isWignerType.smul ρ) hind'
  refine ⟨(h.smul α).add (hZ.isWignerType.smul ρ) hind', fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [(hadd i j).1, (varianceMatrix_smul H P α i j).1, (varianceMatrix_smul Z P ρ i j).1, hv,
      ← add_mul, hαρ, one_mul]
  · rw [(hadd i j).2, (varianceMatrix_smul H P α i j).2, (varianceMatrix_smul Z P ρ i j).2,
      hp i j hij, ← add_mul]
    have : (α : ℂ) ^ 2 + (ρ : ℂ) ^ 2 = 1 := by exact_mod_cast hαρ
    rw [this, one_mul]

/-- The interpolation has as many moments as `H`. -/
private theorem memLp_interpolation (hZ : IsGaussianHermitian Z P s t) {k : ℕ}
    (hHk : MemLp H (k + 1 : ℕ) P) (α ρ : ℝ) :
    MemLp (fun ω ↦ α • H ω + ρ • Z ω) (k + 1 : ℕ) P := by
  have hZg : HasGaussianLaw Z P := hZ.hasGaussianLaw
  exact (hHk.const_smul α).add ((hZg.memLp (by simp)).const_smul ρ)

/-- **The derivative along the interpolation.** Let `H` be of Wigner type and let `Z` be an independent
Gaussian Hermitian matrix with the same variances and pseudo-variances. Let `f` be three times
continuously differentiable at Hermitian matrices, and let `f` and its first two derivatives grow at
most like a power of the norm there. If `M a b` bounds the third derivative of `f` when the entry
`(a, b)` of `H_r` is changed by at most its modulus, then the derivative of `𝔼 f(H_r)` is at most
`½ ∑ a b, 𝔼 (|x| ^ 3 + 2 v |x|) M a b`, where `x` is the entry `(a, b)` of `H_r` and `v` its variance. -/
@[blueprint "thm:interpolation-derivative-bound"
  (title := /-- The derivative along the interpolation -/)
  (statement := /-- Let $H$ be of Wigner type, \cref{def:wigner-type}, with $\mathbb E\|H\|^{k+1}<\infty$. Let $Z$ be a centred Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, independent of $H$, with $\mathbb E|Z_{ij}|^2=\mathbb E|h_{ij}|^2$ for all $i,j$ and $\mathbb EZ_{ij}^2=\mathbb Eh_{ij}^2$ for $i\ne j$. Put $H_r=e^{-r/2}H+\sqrt{1-e^{-r}}\,Z$. Let $f$ be three times continuously differentiable over $\mathbb R$ at all Hermitian matrices with $\|D^if(A)\|\le K(1+\|A\|)^k$ for $i\le2$ there. Let $r>0$, and for all $a,b$ let $M_{ab}$ be a function on the probability space such that almost surely the third derivative of $u\mapsto f(H_r+\Delta_{ab}(u))$, \cref{def:hermitian-single}, has norm at most $M_{ab}$ for all $|u|\le|(H_r)_{ab}|$. Then $r\mapsto\mathbb Ef(H_r)$ is differentiable at $r$, and $\big|\frac d{dr}\mathbb Ef(H_r)\big|\le\frac12\sum_{a,b}\mathbb E\big[(|x_{ab}|^3+2v_{ab}|x_{ab}|)M_{ab}\big]$ with $x_{ab}=(H_r)_{ab}$ and $v_{ab}=\mathbb E|h_{ab}|^2$, if the terms on the right are integrable. -/)
  (proof := /-- By \cref{thm:matrix-ou-generator} the derivative is $-\frac12\sum_{a,b}\big(\mathbb Ex_{ab}g_{ab}(H_r)-s_{ab}\mathbb E\partial_{ba}g_{ab}(H_r)-t_{ab}\mathbb E\partial_{ab}g_{ab}(H_r)\big)$ with $g_{ab}=\partial_{ab}f$. The matrix $H_r$ is of Wigner type with the covariance $(s,t)$ of $Z$ by \cref{lem:interpolation-covariance}. So \cref{thm:cumulant-expansion} bounds every term. Its hypotheses hold by \cref{lem:entry-derivative-smooth}. -/)
  (latexEnv := "theorem")]
theorem IsWignerType.exists_hasDerivAt_integral_interpolation (h : IsWignerType H P)
    (hZ : IsGaussianHermitian Z P s t) (hind : IndepFun H Z P)
    (hv : ∀ i j, varianceMatrix Z P i j = varianceMatrix H P i j)
    (hp : ∀ i j, i ≠ j → ∫ ω, Z ω i j * Z ω i j ∂P = ∫ ω, H ω i j * H ω i j ∂P)
    {f : Matrix n n ℂ → ℂ} (hf : ∀ A : Matrix n n ℂ, A.IsHermitian → ContDiffAt ℝ 3 f A)
    {K : ℝ} {k : ℕ} (hK : ∀ i ≤ 2, ∀ A : Matrix n n ℂ, A.IsHermitian →
      ‖iteratedFDeriv ℝ i f A‖ ≤ K * (1 + ‖A‖) ^ k)
    (hHk : MemLp H (k + 1 : ℕ) P) {r : ℝ} (hr : 0 < r) {M : n → n → Ω → ℝ}
    (hM : ∀ a b, ∀ᵐ ω ∂P, ∀ u : ℂ,
      ‖u‖ ≤ ‖(Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) a b‖ →
        ‖iteratedFDeriv ℝ 3 (fun u ↦ f (Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω +
          hermitianSingle a b u)) u‖ ≤ M a b ω)
    (hMi : ∀ a b, Integrable (fun ω ↦
      (‖(Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) a b‖ ^ 3 +
        2 * varianceMatrix H P a b *
          ‖(Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) a b‖) * M a b ω) P) :
    ∃ D : ℂ, HasDerivAt
        (fun r : ℝ ↦ ∫ ω, f (Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) ∂P) D r ∧
      ‖D‖ ≤ 2⁻¹ * ∑ a, ∑ b, ∫ ω,
        (‖(Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) a b‖ ^ 3 +
          2 * varianceMatrix H P a b *
            ‖(Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) a b‖) * M a b ω ∂P := by
  have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 0 (by norm_num) 0 isHermitian_zero)
  have hKA (c : ℝ) (hc : c ≤ 4) (A : Matrix n n ℂ) : c * (K * (1 + ‖A‖) ^ k) ≤
      4 * K * (1 + ‖A‖) ^ k := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have reg {A : Matrix n n ℂ} (hA : A.IsHermitian) (a b : n) := entryDeriv_regular hf hA a b
  have b₀ (A : Matrix n n ℂ) (hA : A.IsHermitian) : ‖f A‖ ≤ 4 * K * (1 + ‖A‖) ^ k := by
    have := hK 0 (by norm_num) A hA
    rw [norm_iteratedFDeriv_zero] at this
    exact this.trans (by simpa using hKA 1 (by norm_num) A)
  have b₁ (A : Matrix n n ℂ) (hA : A.IsHermitian) (a b : n) :
      ‖entryDeriv f A a b‖ ≤ 4 * K * (1 + ‖A‖) ^ k :=
    (reg hA a b).2.1.trans ((mul_le_mul_of_nonneg_left (hK 1 (by norm_num) A hA)
      (by norm_num)).trans (hKA 2 (by norm_num) A))
  have b₂ (A : Matrix n n ℂ) (hA : A.IsHermitian) (a b c d : n) :
      ‖entryDeriv (fun M ↦ entryDeriv f M a b) A c d‖ ≤ 4 * K * (1 + ‖A‖) ^ k :=
    ((reg hA a b).2.2.1 c d).trans ((mul_le_mul_of_nonneg_left (hK 2 le_rfl A hA)
      (by norm_num)).trans (hKA 4 le_rfl A))
  have hder := hZ.hasDerivAt_integral_interpolation h.isHermitian
    (.of_eval_matrix _ h.measurable) hind (fun A hA ↦ (hf A hA).differentiableAt (by norm_num))
    (fun a b A hA ↦ (reg hA a b).1.differentiableAt (by norm_num)) b₀ b₁ b₂ hHk hr
  obtain ⟨c₁, c₂, -⟩ := interpolation_coefficients hr.le
  obtain ⟨hW, hWv, hWp⟩ := interpolation_covariance h hZ hind hv hp
    (show Real.exp (-r / 2) ^ 2 + √(1 - Real.exp (-r)) ^ 2 = 1 by rw [c₁, c₂]; ring)
  have hX := memLp_interpolation hZ hHk (Real.exp (-r / 2)) √(1 - Real.exp (-r))
  refine ⟨_, hder, ?_⟩
  clear hder
  generalize Real.exp (-r / 2) = α at *
  generalize √(1 - Real.exp (-r)) = ρ at *
  obtain ⟨hs, hd⟩ := hZ.param_eq
  have hab (a b : n) := hW.norm_integral_apply_mul_sub_le (a := a) (b := b) (σ := s a b)
    (τ := t a b) (fun hab ↦ ⟨by rw [(hs a b hab).1, hv, hWv], by rw [(hs a b hab).2, hp a b hab,
      hWp a b hab]⟩) (fun hab ↦ by subst hab; rw [hd, hv, hWv])
    (g := fun M ↦ entryDeriv f M a b) (fun A hA ↦ (reg hA a b).1) (fun A hA ↦ b₁ A hA a b)
    (fun A hA ↦ b₂ A hA a b) hX (M := M a b) (by
      filter_upwards [hM a b] with ω hω u hu
      exact ((reg (hW.isHermitian ω) a b).2.2.2 u).trans (hω u hu))
    (by simpa only [hWv] using hMi a b)
  simp only [hWv] at hab
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, RCLike.norm_ofNat]
  refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun a _ ↦ ?_) (by norm_num)
  rw [← Finset.sum_sub_distrib]
  refine norm_sum_le_of_le _ fun b _ ↦ ?_
  refine le_trans (le_of_eq ?_) (hab a b)
  rw [← norm_neg]
  congr 1
  ring

/-- The expectation is continuous along the interpolation. -/
@[blueprint "lem:interpolation-continuous"
  (title := /-- Continuity along the interpolation -/)
  (statement := /-- Let $H$ be Hermitian, $Z$ centred Gaussian Hermitian, \cref{def:gaussian-hermitian}, $\mathbb E\|H\|^{k+1}<\infty$, and let $f$ be continuous at Hermitian matrices with $|f(A)|\le K(1+\|A\|)^k$ there. Then $r\mapsto\mathbb Ef(e^{-r/2}H+\sqrt{1-e^{-r}}\,Z)$ is continuous on $[0,\infty)$. -/)
  (proof := /-- Dominated convergence. -/)
  (latexEnv := "lemma")]
private theorem continuousOn_integral_interpolation (h : IsWignerType H P)
    (hZ : IsGaussianHermitian Z P s t) {f : Matrix n n ℂ → ℂ}
    (hf : ∀ A : Matrix n n ℂ, A.IsHermitian → DifferentiableAt ℝ f A) {K : ℝ} {k : ℕ}
    (hK : ∀ A : Matrix n n ℂ, A.IsHermitian → ‖f A‖ ≤ K * (1 + ‖A‖) ^ k)
    (hHk : MemLp H (k + 1 : ℕ) P) :
    ContinuousOn (fun r : ℝ ↦ ∫ ω, f (Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) ∂P)
      (Ici 0) := by
  have := h.isProbabilityMeasure
  have hZg : HasGaussianLaw Z P := hZ.hasGaussianLaw
  have hZk : MemLp Z (k + 1 : ℕ) P := hZg.memLp (by simp)
  have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 0 isHermitian_zero)
  obtain ⟨g, hg, hgf⟩ := exists_differentiable_eqOn_isHermitian hf
  have hHm : Measurable H := .of_eval_matrix _ h.measurable
  have hZm : Measurable Z := .of_eval_matrix _ hZ.measurable
  have hherm (x y : ℝ) (ω : Ω) : (x • H ω + y • Z ω).IsHermitian :=
    ((h.isHermitian ω).smul (.all _)).add ((hZ.isHermitian ω).smul (.all _))
  have hfg (x y : ℝ) (ω : Ω) : f (x • H ω + y • Z ω) = g (x • H ω + y • Z ω) :=
    (hgf _ (hherm x y ω)).1.symm
  have hXm (x y : ℝ) : Measurable fun ω ↦ x • H ω + y • Z ω :=
    (hHm.const_smul x).add (hZm.const_smul y)
  simp only [hfg]
  have hq : MemLp (fun ω ↦ 1 + ‖H ω‖ + ‖Z ω‖) (k + 1 : ℕ) P :=
    ((memLp_const (1 : ℝ)).add hHk.norm).add hZk.norm
  have hbi : Integrable (fun ω ↦ K * (1 + ‖H ω‖ + ‖Z ω‖) ^ (k + 1)) P := by
    refine ((hq.integrable_norm_pow k.succ_ne_zero).const_mul K).congr (.of_forall fun ω ↦ ?_)
    simp only
    rw [Real.norm_of_nonneg (by positivity)]
  refine continuousOn_of_dominated (bound := fun ω ↦ K * (1 + ‖H ω‖ + ‖Z ω‖) ^ (k + 1))
    (fun r _ ↦ (hg.continuous.measurable.comp (hXm _ _)).aestronglyMeasurable)
    (fun r hr ↦ .of_forall fun ω ↦ ?_) hbi (.of_forall fun ω ↦ ?_)
  · have hr0 : (0 : ℝ) ≤ r := hr
    have c₁ : ‖Real.exp (-r / 2)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (by linarith)
    have c₂ : ‖√(1 - Real.exp (-r))‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.2 (by linarith [Real.exp_pos (-r)])
    have hn : ‖Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω‖ ≤ ‖H ω‖ + ‖Z ω‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
      exacts [mul_le_of_le_one_left (norm_nonneg _) c₁, mul_le_of_le_one_left (norm_nonneg _) c₂]
    rw [← hfg]
    refine (hK _ (hherm _ _ ω)).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    refine (pow_le_pow_left₀ (by positivity) (by linarith) k).trans
      (pow_le_pow_right₀ ?_ k.le_succ)
    linarith [norm_nonneg (H ω), norm_nonneg (Z ω)]
  · exact (hg.continuous.comp (by fun_prop)).continuousOn

/-- **Comparison of a matrix of Wigner type with its Ornstein–Uhlenbeck interpolation.** If the bound
of `IsWignerType.exists_hasDerivAt_integral_interpolation` for the derivative is at most `κ` at all
times in `(0, r)`, then `𝔼 f(H_r)` differs from `𝔼 f(H)` by at most `κ * r`. -/
@[blueprint "thm:interpolation-comparison"
  (title := /-- Comparison along the interpolation -/)
  (statement := /-- In the situation of \cref{thm:interpolation-derivative-bound} let $r\ge0$, and suppose that for every $u\in(0,r)$ there are bounds $M_{ab}$ as there, with integrable terms and $\frac12\sum_{a,b}\mathbb E\big[(|x_{ab}|^3+2v_{ab}|x_{ab}|)M_{ab}\big]\le\kappa$, where $x_{ab}=(H_u)_{ab}$. Then $|\mathbb Ef(H_r)-\mathbb Ef(H)|\le\kappa r$. -/)
  (proof := /-- Use \cref{thm:interpolation-derivative-bound} and the mean value inequality on $[\varepsilon,r]$, and let $\varepsilon\to0$ with \cref{lem:interpolation-continuous}. -/)
  (latexEnv := "theorem")]
theorem IsWignerType.norm_integral_interpolation_sub_le (h : IsWignerType H P)
    (hZ : IsGaussianHermitian Z P s t) (hind : IndepFun H Z P)
    (hv : ∀ i j, varianceMatrix Z P i j = varianceMatrix H P i j)
    (hp : ∀ i j, i ≠ j → ∫ ω, Z ω i j * Z ω i j ∂P = ∫ ω, H ω i j * H ω i j ∂P)
    {f : Matrix n n ℂ → ℂ} (hf : ∀ A : Matrix n n ℂ, A.IsHermitian → ContDiffAt ℝ 3 f A)
    {K : ℝ} {k : ℕ} (hK : ∀ i ≤ 2, ∀ A : Matrix n n ℂ, A.IsHermitian →
      ‖iteratedFDeriv ℝ i f A‖ ≤ K * (1 + ‖A‖) ^ k)
    (hHk : MemLp H (k + 1 : ℕ) P) {r₀ κ : ℝ} (hr₀ : 0 ≤ r₀)
    (hM : ∀ r ∈ Ioo 0 r₀, ∃ M : n → n → Ω → ℝ,
      (∀ a b, ∀ᵐ ω ∂P, ∀ u : ℂ,
        ‖u‖ ≤ ‖(Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) a b‖ →
          ‖iteratedFDeriv ℝ 3 (fun u ↦ f (Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω +
            hermitianSingle a b u)) u‖ ≤ M a b ω) ∧
      (∀ a b, Integrable (fun ω ↦
        (‖(Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) a b‖ ^ 3 +
          2 * varianceMatrix H P a b *
            ‖(Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) a b‖) * M a b ω) P) ∧
      2⁻¹ * ∑ a, ∑ b, ∫ ω,
        (‖(Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) a b‖ ^ 3 +
          2 * varianceMatrix H P a b *
            ‖(Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) a b‖) * M a b ω ∂P
        ≤ κ) :
    ‖∫ ω, f (Real.exp (-r₀ / 2) • H ω + √(1 - Real.exp (-r₀)) • Z ω) ∂P - ∫ ω, f (H ω) ∂P‖ ≤
      κ * r₀ := by
  rcases hr₀.eq_or_lt with rfl | hr₀'
  · simp
  set Φ : ℝ → ℂ := fun r ↦ ∫ ω, f (Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) ∂P
  have hΦ0 : Φ 0 = ∫ ω, f (H ω) ∂P := by simp [Φ]
  have hc : ContinuousOn Φ (Ici 0) := continuousOn_integral_interpolation h hZ
    (fun A hA ↦ (hf A hA).differentiableAt (by norm_num))
    (fun A hA ↦ by simpa using hK 0 (by norm_num) A hA) hHk
  have hD (r : ℝ) (hr : r ∈ Ioo 0 r₀) : ∃ D : ℂ, HasDerivAt Φ D r ∧ ‖D‖ ≤ κ := by
    obtain ⟨M, h₁, h₂, h₃⟩ := hM r hr
    obtain ⟨D, hD, hD'⟩ := h.exists_hasDerivAt_integral_interpolation hZ hind hv hp hf hK hHk
      hr.1 h₁ h₂
    exact ⟨D, hD, hD'.trans h₃⟩
  choose! D hD hDκ using hD
  have hκ : 0 ≤ κ := (norm_nonneg _).trans (hDκ (r₀ / 2) ⟨by linarith, by linarith⟩)
  have hle {x y : ℝ} (hx : x ∈ Ioo 0 r₀) (hy : y ∈ Ioo 0 r₀) : ‖Φ y - Φ x‖ ≤ κ * r₀ := by
    refine ((convex_Ioo 0 r₀).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (hD z hz).hasDerivWithinAt) hDκ hx hy).trans
        (mul_le_mul_of_nonneg_left ?_ hκ)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hcl : ContinuousOn Φ (closure (Ioo 0 r₀)) := by
    rw [closure_Ioo hr₀'.ne]; exact hc.mono Icc_subset_Ici_self
  rw [← hΦ0]
  change ‖Φ r₀ - Φ 0‖ ≤ _
  have m0 : (0 : ℝ) ∈ closure (Ioo 0 r₀) := by rw [closure_Ioo hr₀'.ne]; exact ⟨le_rfl, hr₀⟩
  have m1 : r₀ ∈ closure (Ioo 0 r₀) := by rw [closure_Ioo hr₀'.ne]; exact ⟨hr₀, le_rfl⟩
  have step {y : ℝ} (hy : y ∈ Ioo 0 r₀) : ‖Φ y - Φ 0‖ ≤ κ * r₀ :=
    closure_minimal (s := Φ '' Ioo 0 r₀) (t := {w | ‖Φ y - w‖ ≤ κ * r₀})
      (by rintro _ ⟨x, hx, rfl⟩; exact hle hx hy)
      (isClosed_le (by fun_prop) continuous_const) (hcl.image_closure ⟨0, m0, rfl⟩)
  exact closure_minimal (s := Φ '' Ioo 0 r₀) (t := {w | ‖w - Φ 0‖ ≤ κ * r₀})
    (by rintro _ ⟨x, hx, rfl⟩; exact step hx)
    (isClosed_le (by fun_prop) continuous_const) (hcl.image_closure ⟨r₀, m1, rfl⟩)

end RandomMatrix

end

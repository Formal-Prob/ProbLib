/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import ProbLib.Probability.Gaussian.WignerMatrix

import Architect
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Basic
import ProbLib.Probability.MatrixBorelSpace

/-!
# The generator of the matrix-valued Ornstein–Uhlenbeck process

Let `H` be a random Hermitian matrix and `Z` an independent centred Gaussian Hermitian matrix with
`𝔼 |Z i j| ^ 2 = s i j` and `𝔼 (Z i j) ^ 2 = t i j` for `i ≠ j` and `𝔼 (Z i i) ^ 2 = s i i + t i i`.
For the interpolation
`H_r = e^{-r/2} H + √(1 - e^{-r}) Z` we prove `d/dr 𝔼 f(H_r) = 𝔼 (L f)(H_r)` with

  `L f(A) = ½ ∑ a b, (s_ab ∂_ba ∂_ab f(A) + t_ab ∂_ab ∂_ab f(A)) - ½ ∑ a b, A_ab ∂_ab f(A)`,

where `∂_ab` is the derivative in an entry, `Matrix.entryDeriv`. The function `f` only has to be
smooth on Hermitian matrices, and `f` and its derivatives may grow like a power of the norm. So `f`
can be a polynomial in the entries, or a smooth function of entries of the resolvent.

No relation between the covariances of `H` and `Z` is assumed. If they are equal, the covariance of
`H_r` does not depend on `r`, and the first and second order terms of `𝔼 L f(H_r)` cancel up to
cumulants of order at least three.

## Main statements

* `ProbabilityTheory.IsGaussianHermitian.hasDerivAt_integral_interpolation`.

## Tags

Ornstein–Uhlenbeck, generator, Gaussian interpolation, random matrix
-/

public section

open Complex Matrix MeasureTheory Set Topology
open scoped ComplexConjugate Matrix.Norms.Elementwise

namespace ProbabilityTheory.IsGaussianHermitian

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {H Z : Ω → Matrix n n ℂ} {s : Matrix n n ℝ} {t : Matrix n n ℂ}

omit [DecidableEq n] in
/-- Powers of the norms of two random matrices are integrable. -/
@[blueprint "lem:growth-power-integrable"
  (title := /-- Powers of the norms -/)
  (statement := /-- If $\mathbb E\|X\|^{k+1}<\infty$ and $\mathbb E\|Y\|^{k+1}<\infty$, then $\mathbb E(1+\|X\|+\|Y\|)^{k+1}<\infty$. -/)
  (proof := /-- Minkowski's inequality. -/)
  (latexEnv := "lemma")]
private theorem integrable_growth_pow [IsProbabilityMeasure P] {X Y : Ω → Matrix n n ℂ} {k : ℕ}
    (hX : MemLp X (k + 1 : ℕ) P) (hY : MemLp Y (k + 1 : ℕ) P) (D : ℝ) :
    Integrable (fun ω ↦ D * (1 + ‖X ω‖ + ‖Y ω‖) ^ (k + 1)) P := by
  have hq : MemLp (fun ω ↦ 1 + ‖X ω‖ + ‖Y ω‖) (k + 1 : ℕ) P :=
    ((memLp_const (1 : ℝ)).add hX.norm).add hY.norm
  refine ((hq.integrable_norm_pow k.succ_ne_zero).const_mul D).congr (ae_of_all _ fun ω ↦ ?_)
  simp only
  rw [Real.norm_of_nonneg (by positivity)]

omit [DecidableEq n] in
/-- Functions of polynomial growth are integrable. -/
@[blueprint "lem:growth-integrable"
  (title := /-- Polynomial growth -/)
  (statement := /-- Let $\mathbb E\|X\|^{k+1}<\infty$, $\mathbb E\|Y\|^{k+1}<\infty$ and $|g|\le D(1+\|X\|+\|Y\|)^{k+1}$. Then $g$ is integrable. -/)
  (proof := /-- \cref{lem:growth-power-integrable}. -/)
  (latexEnv := "lemma")]
private theorem integrable_of_growth [IsProbabilityMeasure P] {X Y : Ω → Matrix n n ℂ} {k : ℕ}
    (hX : MemLp X (k + 1 : ℕ) P) (hY : MemLp Y (k + 1 : ℕ) P) {g : Ω → ℂ}
    (hg : AEStronglyMeasurable g P) {D : ℝ}
    (h : ∀ ω, ‖g ω‖ ≤ D * (1 + ‖X ω‖ + ‖Y ω‖) ^ (k + 1)) : Integrable g P :=
  (integrable_growth_pow hX hY D).mono' hg (ae_of_all _ h)

omit [DecidableEq n] in
/-- The norm of a linear combination of two matrices. -/
@[blueprint "lem:norm-combination"
  (title := /-- The norm of a linear combination -/)
  (statement := /-- If $|x|,|y|\le D$, then $\|xA+yB\|\le D(\|A\|+\|B\|)$. -/)
  (proof := /-- Triangle inequality. -/)
  (latexEnv := "lemma")]
private theorem norm_smul_add_smul_le {x y D : ℝ} (hx : |x| ≤ D) (hy : |y| ≤ D)
    (A B : Matrix n n ℂ) : ‖x • A + y • B‖ ≤ D * (‖A‖ + ‖B‖) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_add]
  gcongr

omit [DecidableEq n] in
/-- The norm and the growth function at a linear combination of two Hermitian matrices. -/
@[blueprint "lem:growth-combination"
  (title := /-- Growth along linear combinations -/)
  (statement := /-- Let $|\alpha|,|\rho|\le1$, let $A,B$ be Hermitian and $X=\alpha A+\rho B$. Then $X$ is Hermitian, and $K(1+\|X\|)^k\le K(1+\|A\|+\|B\|)^k$ for $K\ge0$. -/)
  (proof := /-- $\|X\|\le\|A\|+\|B\|$ by \cref{lem:norm-combination}. -/)
  (latexEnv := "lemma")]
private theorem isHermitian_combination_and_growth {α ρ K : ℝ} (hα : |α| ≤ 1) (hρ : |ρ| ≤ 1)
    (hK : 0 ≤ K) (k : ℕ) {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (α • A + ρ • B).IsHermitian ∧ K * (1 + ‖α • A + ρ • B‖) ^ k ≤ K * (1 + ‖A‖ + ‖B‖) ^ k := by
  refine ⟨(hA.smul (.all α)).add (hB.smul (.all ρ)), mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ?_ k) hK⟩
  linarith [norm_smul_add_smul_le hα hρ A B]

omit [DecidableEq n] in
/-- An entry times a function of polynomial growth, at a linear combination of Hermitian matrices.
-/
@[blueprint "lem:growth-entry-times"
  (title := /-- Growth of an entry times a function -/)
  (statement := /-- Let $|\alpha|,|\rho|\le1$, let $A,B$ be Hermitian, let $|g(M)|\le K(1+\|M\|)^k$ for Hermitian $M$, and $\|V\|\le D(\|A\|+\|B\|)$. Then $|V_{ab}\,g(\alpha A+\rho B)|\le DK(1+\|A\|+\|B\|)^{k+1}$. -/)
  (proof := /-- $|V_{ab}|\le\|V\|$ and \cref{lem:growth-combination}. -/)
  (latexEnv := "lemma")]
private theorem norm_apply_mul_comp_le {α ρ D K : ℝ} (hα : |α| ≤ 1) (hρ : |ρ| ≤ 1) (hD : 0 ≤ D)
    (hK : 0 ≤ K) {k : ℕ} {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {g : Matrix n n ℂ → ℂ} (hg : ∀ M : Matrix n n ℂ, M.IsHermitian → ‖g M‖ ≤ K * (1 + ‖M‖) ^ k)
    {V : Matrix n n ℂ} (hV : ‖V‖ ≤ D * (‖A‖ + ‖B‖)) (a b : n) :
    ‖V a b * g (α • A + ρ • B)‖ ≤ D * K * (1 + ‖A‖ + ‖B‖) ^ (k + 1) := by
  obtain ⟨h, hX⟩ := isHermitian_combination_and_growth hα hρ hK k hA hB
  have hVab : ‖V a b‖ ≤ D * (1 + ‖A‖ + ‖B‖) := (Matrix.norm_apply_le_norm V).trans
    (hV.trans (mul_le_mul_of_nonneg_left (by linarith) hD))
  rw [norm_mul]
  exact (mul_le_mul hVab ((hg _ h).trans hX) (norm_nonneg _) (by positivity)).trans_eq (by ring)

omit [DecidableEq n] in
/-- Integrability of an entry times a function of polynomial growth. -/
@[blueprint "lem:growth-entry-times-integrable"
  (title := /-- Integrability of an entry times a function -/)
  (statement := /-- Let $H,Z$ be random Hermitian matrices with $\mathbb E\|H\|^{k+1}+\mathbb E\|Z\|^{k+1}<\infty$, let $|\alpha|,|\rho|\le1$, let $g$ be measurable with $|g(M)|\le K(1+\|M\|)^k$ for Hermitian $M$, and let $V$ be a random matrix with $\|V\|\le\|H\|+\|Z\|$. Then $V_{ab}\,g(\alpha H+\rho Z)$ is integrable. -/)
  (proof := /-- \cref{lem:growth-entry-times,lem:growth-integrable}. -/)
  (latexEnv := "lemma")]
private theorem integrable_apply_mul_comp [IsProbabilityMeasure P] (hH : ∀ ω, (H ω).IsHermitian)
    (hZ : ∀ ω, (Z ω).IsHermitian) (hHm : Measurable H) (hZm : Measurable Z) {k : ℕ}
    (hHk : MemLp H (k + 1 : ℕ) P) (hZk : MemLp Z (k + 1 : ℕ) P) {α ρ K : ℝ} (hα : |α| ≤ 1)
    (hρ : |ρ| ≤ 1) {g : Matrix n n ℂ → ℂ} (hgm : Measurable g)
    (hg : ∀ M : Matrix n n ℂ, M.IsHermitian → ‖g M‖ ≤ K * (1 + ‖M‖) ^ k)
    {V : Ω → Matrix n n ℂ} (hVm : Measurable V) (hV : ∀ ω, ‖V ω‖ ≤ ‖H ω‖ + ‖Z ω‖) (a b : n) :
    Integrable (fun ω ↦ V ω a b * g (α • H ω + ρ • Z ω)) P := by
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (hg 0 isHermitian_zero)
  exact integrable_of_growth hHk hZk ((Matrix.measurable_apply.comp hVm).mul
    (hgm.comp ((hHm.const_smul α).add (hZm.const_smul ρ)))).aestronglyMeasurable fun ω ↦
      norm_apply_mul_comp_le hα hρ zero_le_one hK (hH ω) (hZ ω) hg
        ((hV ω).trans_eq (one_mul _).symm) a b

omit [Fintype n] [DecidableEq n] in
/-- Fubini's theorem for two independent random matrices. -/
@[blueprint "lem:independent-fubini"
  (title := /-- Fubini for independent matrices -/)
  (statement := /-- Let $H,Z$ be independent random matrices, and let $\Psi(H,Z)$ be integrable. Then $\psi(A)=\mathbb E\Psi(A,Z)$ defines an integrable variable $\psi(H)$, and $\mathbb E\Psi(H,Z)=\mathbb E\psi(H)$. -/)
  (proof := /-- The law of $(H,Z)$ is a product measure. -/)
  (latexEnv := "lemma")]
private theorem integral_comp_eq_integral_integral [IsProbabilityMeasure P] (hHm : Measurable H)
    (hZm : Measurable Z) (hind : IndepFun H Z P) {Ψ : Matrix n n ℂ × Matrix n n ℂ → ℂ}
    (hΨ : Measurable Ψ) (hi : Integrable (fun ω ↦ Ψ (H ω, Z ω)) P) :
    Integrable (fun ω ↦ ∫ ω', Ψ (H ω, Z ω') ∂P) P ∧
      ∫ ω, Ψ (H ω, Z ω) ∂P = ∫ ω, ∫ ω', Ψ (H ω, Z ω') ∂P ∂P := by
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hHm.aemeasurable hZm.aemeasurable).1 hind
  have hi' : Integrable Ψ ((P.map H).prod (P.map Z)) := by
    rw [← hprod]
    exact (integrable_map_measure hΨ.aestronglyMeasurable (hHm.prodMk hZm).aemeasurable).2 hi
  have e (ω : Ω) : ∫ M, Ψ (H ω, M) ∂(P.map Z) = ∫ ω', Ψ (H ω, Z ω') ∂P :=
    integral_map hZm.aemeasurable (hΨ.comp measurable_prodMk_left).aestronglyMeasurable
  refine ⟨((integrable_map_measure hi'.integral_prod_left.aestronglyMeasurable
    hHm.aemeasurable).1 hi'.integral_prod_left).congr (ae_of_all _ e), ?_⟩
  calc _ = ∫ p, Ψ p ∂((P.map H).prod (P.map Z)) := by
        rw [← hprod]
        exact (integral_map (hHm.prodMk hZm).aemeasurable hΨ.aestronglyMeasurable).symm
    _ = ∫ A, ∫ M, Ψ (A, M) ∂(P.map Z) ∂(P.map H) := integral_prod _ hi'
    _ = ∫ ω, ∫ M, Ψ (H ω, M) ∂(P.map Z) ∂P :=
        integral_map hHm.aemeasurable hi'.integral_prod_left.aestronglyMeasurable
    _ = _ := integral_congr_ae (ae_of_all _ e)

omit [Fintype n] in
/-- Entry derivatives of a function composed with an affine map. -/
@[blueprint "lem:entry-derivative-affine"
  (title := /-- Entry derivatives and affine maps -/)
  (statement := /-- If $\varphi$ is differentiable, then $\partial_{cd}(M\mapsto\varphi(A+\rho M))=\rho\,(\partial_{cd}\varphi)(A+\rho M)$, \cref{def:entry-derivative}. -/)
  (proof := /-- Chain rule. -/)
  (latexEnv := "lemma")]
private theorem entryDeriv_comp_add_smul [Finite n] {φ : Matrix n n ℂ → ℂ} (hφ : Differentiable ℝ φ)
    (A : Matrix n n ℂ) (ρ : ℝ) (M : Matrix n n ℂ) (c d : n) :
    entryDeriv (fun M ↦ φ (A + ρ • M)) M c d = ρ * entryDeriv φ (A + ρ • M) c d := by
  have := Fintype.ofFinite n
  have hl : HasFDerivAt (fun M : Matrix n n ℂ ↦ A + ρ • M)
      (ρ • ContinuousLinearMap.id ℝ (Matrix n n ℂ)) M :=
    ((hasFDerivAt_id M).const_smul ρ).const_add _
  have h (B : Matrix n n ℂ) : fderiv ℝ (fun M ↦ φ (A + ρ • M)) M B =
      ρ • fderiv ℝ φ (A + ρ • M) B :=
    (congrArg (fun T : Matrix n n ℂ →L[ℝ] ℂ ↦ T B)
      ((hφ (A + ρ • M)).hasFDerivAt.comp M hl).fderiv).trans
        ((fderiv ℝ φ (A + ρ • M)).map_smul ρ B)
  simp only [entryDeriv, h, real_smul, smul_eq_mul]
  ring

omit [Fintype n] in
/-- The entry derivatives of a function are measurable. -/
@[blueprint "lem:entry-derivative-measurable"
  (title := /-- Measurability of entry derivatives -/)
  (statement := /-- The entry derivatives, \cref{def:entry-derivative}, of a function on matrices are measurable. -/)
  (proof := /-- The Fréchet derivative in a fixed direction is measurable. -/)
  (latexEnv := "lemma")]
private theorem measurable_entryDeriv [Finite n] (φ : Matrix n n ℂ → ℂ) (c d : n) :
    Measurable fun A ↦ entryDeriv φ A c d := by
  have := Fintype.ofFinite n
  simp only [entryDeriv]
  exact (measurable_fderiv_apply_const ℝ φ _).add
    ((measurable_fderiv_apply_const ℝ φ _).const_smul I)

/-- Integration by parts for a fixed value of the first matrix. -/
@[blueprint "lem:interpolation-ibp-fixed"
  (title := /-- Integration by parts for a fixed matrix -/)
  (statement := /-- Let $Z$ be a centred Gaussian Hermitian matrix with parameters $(s,t)$, \cref{def:gaussian-hermitian}. Let $\varphi$ be differentiable, and let $\varphi$ and its entry derivatives, \cref{def:entry-derivative}, be bounded by $K(1+\|A\|)^k$ on Hermitian matrices. For a fixed Hermitian matrix $A$, $|\alpha|,|\rho|\le1$ and $X=\alpha A+\rho Z$ one has $\mathbb EZ_{ab}\varphi(X)=\rho\big(s_{ab}\mathbb E\partial_{ba}\varphi(X)+t_{ab}\mathbb E\partial_{ab}\varphi(X)\big)$. -/)
  (proof := /-- Use \cref{thm:gaussian-hermitian-ibp} for $M\mapsto\varphi(\alpha A+\rho M)$ and \cref{lem:entry-derivative-affine}. All terms are integrable by \cref{lem:growth-integrable,lem:growth-combination}. -/)
  (latexEnv := "lemma")]
private theorem integral_apply_mul_comp_const (hZ : IsGaussianHermitian Z P s t)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {φ : Matrix n n ℂ → ℂ} (hφ : Differentiable ℝ φ)
    {K : ℝ} {k : ℕ} (h₀ : ∀ A : Matrix n n ℂ, A.IsHermitian → ‖φ A‖ ≤ K * (1 + ‖A‖) ^ k)
    (h₁ : ∀ A : Matrix n n ℂ, A.IsHermitian → ∀ a b, ‖entryDeriv φ A a b‖ ≤ K * (1 + ‖A‖) ^ k)
    {α ρ : ℝ} (hα : |α| ≤ 1) (hρ : |ρ| ≤ 1) (a b : n) :
    ∫ ω, Z ω a b * φ (α • A + ρ • Z ω) ∂P =
      ρ * (s a b * ∫ ω, entryDeriv φ (α • A + ρ • Z ω) b a ∂P +
        t a b * ∫ ω, entryDeriv φ (α • A + ρ • Z ω) a b ∂P) := by
  have := hZ.isProbabilityMeasure
  have hZm : Measurable Z := Measurable.of_eval_matrix _ hZ.measurable
  have hZg : HasGaussianLaw Z P := hZ.hasGaussianLaw
  have hZk : MemLp Z (k + 1 : ℕ) P := hZg.memLp (by simp)
  have hAk : MemLp (fun _ : Ω ↦ A) (k + 1 : ℕ) P := memLp_const A
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (h₀ 0 isHermitian_zero)
  have hX (ω : Ω) := isHermitian_combination_and_growth hα hρ hK k hA (hZ.isHermitian ω)
  have hle (ω : Ω) : K * (1 + ‖A‖ + ‖Z ω‖) ^ k ≤ K * (1 + ‖A‖ + ‖Z ω‖) ^ (k + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by linarith [norm_nonneg A, norm_nonneg (Z ω)]) k.le_succ) hK
  have hAm : Measurable fun ω ↦ α • A + ρ • Z ω := by fun_prop
  have hibp := hZ.integral_apply_smul (f := fun M ↦ φ (α • A + ρ • M)) a b
    (fun M _ ↦ (hφ _).comp M (((differentiableAt_id).const_smul ρ).const_add _))
    (integrable_of_growth (D := K) hAk hZk
      (hφ.continuous.measurable.comp hAm).aestronglyMeasurable fun ω ↦
        ((h₀ _ (hX ω).1).trans (hX ω).2).trans (hle ω))
    fun c d ↦ by
      simp only [entryDeriv_comp_add_smul hφ]
      exact (integrable_of_growth (D := K) hAk hZk
        ((measurable_entryDeriv φ c d).comp hAm).aestronglyMeasurable fun ω ↦
          ((h₁ _ (hX ω).1 c d).trans (hX ω).2).trans (hle ω)).const_mul _
  simp only [smul_eq_mul, entryDeriv_comp_add_smul hφ, integral_const_mul] at hibp
  rw [hibp]
  ring

/-- Integration by parts for a function of two independent matrices. -/
@[blueprint "lem:interpolation-ibp"
  (title := /-- Integration by parts along the interpolation -/)
  (statement := /-- Let $Z$ be a centred Gaussian Hermitian matrix with parameters $(s,t)$, \cref{def:gaussian-hermitian}, independent of the Hermitian matrix $H$ with $\mathbb E\|H\|^{k+1}<\infty$. Let $\varphi$ be differentiable, and let $\varphi$ and its entry derivatives, \cref{def:entry-derivative}, be bounded by $K(1+\|A\|)^k$ on Hermitian matrices. For $|\alpha|,|\rho|\le1$ and $X=\alpha H+\rho Z$ one has $\mathbb EZ_{ab}\varphi(X)=\rho\big(s_{ab}\mathbb E\partial_{ba}\varphi(X)+t_{ab}\mathbb E\partial_{ab}\varphi(X)\big)$. -/)
  (proof := /-- Condition on $H$ by \cref{lem:independent-fubini} and use \cref{lem:interpolation-ibp-fixed}. All terms are integrable by \cref{lem:growth-entry-times-integrable,lem:growth-integrable,lem:growth-combination,lem:entry-derivative-measurable}. -/)
  (latexEnv := "lemma")]
private theorem integral_apply_mul_comp (hZ : IsGaussianHermitian Z P s t)
    (hH : ∀ ω, (H ω).IsHermitian) (hHm : Measurable H) (hind : IndepFun H Z P)
    {φ : Matrix n n ℂ → ℂ} (hφ : Differentiable ℝ φ) {K : ℝ} {k : ℕ}
    (h₀ : ∀ A : Matrix n n ℂ, A.IsHermitian → ‖φ A‖ ≤ K * (1 + ‖A‖) ^ k)
    (h₁ : ∀ A : Matrix n n ℂ, A.IsHermitian → ∀ a b, ‖entryDeriv φ A a b‖ ≤ K * (1 + ‖A‖) ^ k)
    (hHk : MemLp H (k + 1 : ℕ) P) {α ρ : ℝ} (hα : |α| ≤ 1) (hρ : |ρ| ≤ 1) (a b : n) :
    ∫ ω, Z ω a b * φ (α • H ω + ρ • Z ω) ∂P =
      ρ * (s a b * ∫ ω, entryDeriv φ (α • H ω + ρ • Z ω) b a ∂P +
        t a b * ∫ ω, entryDeriv φ (α • H ω + ρ • Z ω) a b ∂P) := by
  have := hZ.isProbabilityMeasure
  have hZm : Measurable Z := Measurable.of_eval_matrix _ hZ.measurable
  have hZg : HasGaussianLaw Z P := hZ.hasGaussianLaw
  have hZk : MemLp Z (k + 1 : ℕ) P := hZg.memLp (by simp)
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (h₀ 0 isHermitian_zero)
  have hX (ω : Ω) := isHermitian_combination_and_growth hα hρ hK k (hH ω) (hZ.isHermitian ω)
  have hm : Measurable fun p : Matrix n n ℂ × Matrix n n ℂ ↦ α • p.1 + ρ • p.2 := by fun_prop
  have hZab : Measurable fun M : Matrix n n ℂ ↦ M a b := Matrix.measurable_apply
  have i₁ : Integrable (fun ω ↦ Z ω a b * φ (α • H ω + ρ • Z ω)) P :=
    integrable_apply_mul_comp hH hZ.isHermitian hHm hZm hHk hZk hα hρ hφ.continuous.measurable h₀
      hZm (fun ω ↦ le_add_of_nonneg_left (norm_nonneg _)) a b
  have i₂ (c d : n) : Integrable (fun ω ↦ entryDeriv φ (α • H ω + ρ • Z ω) c d) P :=
    integrable_of_growth (D := K) hHk hZk
      ((measurable_entryDeriv φ c d).comp (hm.comp (hHm.prodMk hZm))).aestronglyMeasurable fun ω ↦
        ((h₁ _ (hX ω).1 c d).trans (hX ω).2).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
          (by linarith [norm_nonneg (H ω), norm_nonneg (Z ω)]) k.le_succ) hK)
  have f₁ := (integral_comp_eq_integral_integral hHm hZm hind
    (Ψ := fun p ↦ p.2 a b * φ (α • p.1 + ρ • p.2))
    ((hZab.comp measurable_snd).mul (hφ.continuous.measurable.comp hm)) i₁).2
  have f₂ (c d : n) := integral_comp_eq_integral_integral hHm hZm hind
    (Ψ := fun p ↦ entryDeriv φ (α • p.1 + ρ • p.2) c d)
    ((measurable_entryDeriv φ c d).comp hm) (i₂ c d)
  simp only at f₁ f₂
  rw [f₁, (f₂ b a).2, (f₂ a b).2, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((f₂ b a).1.const_mul _) ((f₂ a b).1.const_mul _), ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω ↦
    hZ.integral_apply_mul_comp_const (hH ω) hφ h₀ h₁ hα hρ a b)

/-- The derivative of a function along a curve of matrices, in terms of the entry derivatives. -/
@[blueprint "lem:entry-derivative-curve"
  (title := /-- Derivative along a curve -/)
  (statement := /-- Let $A(u)$ be a curve of matrices that is differentiable at $r$ with Hermitian derivative $V$, and let $f$ be differentiable at $A(r)$. Then the derivative of $u\mapsto f(A(u))$ at $r$ is $\sum_{a,b}V_{ab}\,\partial_{ab}f(A(r))$, \cref{def:entry-derivative}. -/)
  (proof := /-- Chain rule and \cref{lem:hermitian-expansion}. -/)
  (latexEnv := "lemma")]
private theorem hasDerivAt_comp_curve {A : ℝ → Matrix n n ℂ} {V : Matrix n n ℂ} {r : ℝ}
    (hA : HasDerivAt A V r) (hV : V.IsHermitian) {f : Matrix n n ℂ → ℂ}
    (hf : DifferentiableAt ℝ f (A r)) :
    HasDerivAt (fun u ↦ f (A u)) (∑ a, ∑ b, V a b * entryDeriv f (A r) a b) r := by
  refine (hf.hasFDerivAt.comp_hasDerivAt r hA).congr_deriv ?_
  refine (hV.map_eq_sum_smul (fderiv ℝ f (A r)).toLinearMap).trans ?_
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ rfl

/-- The coefficients of the Ornstein–Uhlenbeck interpolation and their derivatives. -/
@[blueprint "lem:ou-coefficients"
  (title := /-- The coefficients of the interpolation -/)
  (statement := /-- For $r>0$ let $\alpha=e^{-r/2}$ and $\rho=\sqrt{1-e^{-r}}$. Then $|\alpha|\le1$, $0<\rho\le1$, $\alpha'=-\frac\alpha2$ and $\rho'=\frac1{2\rho}-\frac\rho2$. -/)
  (proof := /-- $\rho'=\frac{e^{-r}}{2\rho}$ and $e^{-r}=1-\rho^2$. -/)
  (latexEnv := "lemma")]
private theorem coefficients {r : ℝ} (hr : 0 < r) :
    |Real.exp (-r / 2)| ≤ 1 ∧ 0 < √(1 - Real.exp (-r)) ∧ |√(1 - Real.exp (-r))| ≤ 1 ∧
      HasDerivAt (fun r : ℝ ↦ Real.exp (-r / 2)) (-(Real.exp (-r / 2) / 2)) r ∧
      HasDerivAt (fun r : ℝ ↦ √(1 - Real.exp (-r)))
        ((2 * √(1 - Real.exp (-r)))⁻¹ - √(1 - Real.exp (-r)) / 2) r := by
  have h : 0 < 1 - Real.exp (-r) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hρ : 0 < √(1 - Real.exp (-r)) := Real.sqrt_pos.2 h
  refine ⟨?_, hρ, ?_, ?_, ?_⟩
  · rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.2 (by linarith)
  · rw [abs_of_pos hρ]; exact Real.sqrt_le_one.2 (by linarith [Real.exp_pos (-r)])
  · refine (((hasDerivAt_id r).neg.div_const 2).exp).congr_deriv ?_
    simp only [id, Pi.neg_apply]; ring
  · refine ((((hasDerivAt_id r).neg.exp).const_sub 1).sqrt h.ne').congr_deriv ?_
    have e : √(1 - Real.exp (-r)) ^ 2 = 1 - Real.exp (-r) := Real.sq_sqrt h.le
    simp only [id, Pi.neg_apply]
    field_simp
    linarith

/-- Bounds for the coefficients that hold uniformly near a positive time. -/
@[blueprint "lem:ou-coefficients-near"
  (title := /-- The coefficients near a positive time -/)
  (statement := /-- Let $r>0$, $D=\big(2\sqrt{1-e^{-r/2}}\big)^{-1}+1$, and let $\alpha,\rho$ be as in \cref{lem:ou-coefficients}. For $u>\frac r2$, $|\alpha(u)|,|\rho(u)|\le1$, $|\alpha'(u)|,|\rho'(u)|\le D$. -/)
  (proof := /-- \cref{lem:ou-coefficients}, and $\rho$ is increasing. -/)
  (latexEnv := "lemma")]
private theorem coefficients_near {r u : ℝ} (hr : 0 < r) (hu : u ∈ Ioi (r / 2)) :
    (|Real.exp (-u / 2)| ≤ 1 ∧
      |(-(Real.exp (-u / 2) / 2))| ≤ (2 * √(1 - Real.exp (-(r / 2))))⁻¹ + 1 ∧
      HasDerivAt (fun r : ℝ ↦ Real.exp (-r / 2)) (-(Real.exp (-u / 2) / 2)) u) ∧
    |√(1 - Real.exp (-u))| ≤ 1 ∧
      |(2 * √(1 - Real.exp (-u)))⁻¹ - √(1 - Real.exp (-u)) / 2| ≤
        (2 * √(1 - Real.exp (-(r / 2))))⁻¹ + 1 ∧
      HasDerivAt (fun r : ℝ ↦ √(1 - Real.exp (-r)))
        ((2 * √(1 - Real.exp (-u)))⁻¹ - √(1 - Real.exp (-u)) / 2) u := by
  have hr2 : 0 < r / 2 := by linarith
  have hρ2 := (coefficients hr2).2.1
  have hD : 0 ≤ (2 * √(1 - Real.exp (-(r / 2))))⁻¹ := by positivity
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := coefficients (hr2.trans hu)
  refine ⟨⟨c₁, ?_, c₄⟩, c₃, ?_, c₅⟩
  · rw [abs_neg, abs_div, abs_two]
    linarith
  · have h₃ : √(1 - Real.exp (-(r / 2))) ≤ √(1 - Real.exp (-u)) := Real.sqrt_le_sqrt
      (sub_le_sub_left (Real.exp_le_exp.2 (by linarith [show r / 2 < u from hu])) _)
    have h₄ : (2 * √(1 - Real.exp (-u)))⁻¹ ≤ (2 * √(1 - Real.exp (-(r / 2))))⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    have h₅ : 0 ≤ (2 * √(1 - Real.exp (-u)))⁻¹ := by positivity
    rw [abs_of_pos c₂] at c₃
    rw [abs_le]
    constructor <;> linarith

/-- Differentiation under the integral along a linear combination of two random matrices. -/
@[blueprint "lem:ou-derivative"
  (title := /-- Differentiation under the integral -/)
  (statement := /-- Let $H,Z$ be random Hermitian matrices with $\mathbb E\|H\|^{k+1}+\mathbb E\|Z\|^{k+1}<\infty$. Let $\alpha,\rho$ be differentiable near $r$ with $|\alpha|,|\rho|\le1$ and $|\alpha'|,|\rho'|\le D$ there, and $X_u=\alpha(u)H+\rho(u)Z$. Let $f$ be differentiable, let $g_{ab}$ be differentiable and equal to $\partial_{ab}f$, \cref{def:entry-derivative}, on Hermitian matrices, and let $f$ and $g_{ab}$ be bounded by $K(1+\|A\|)^k$ there. Then the derivative of $u\mapsto\mathbb Ef(X_u)$ at $r$ is $\mathbb E\sum_{a,b}(\alpha'(r)H+\rho'(r)Z)_{ab}\,g_{ab}(X_r)$. -/)
  (proof := /-- \cref{lem:entry-derivative-curve,lem:growth-integrable,lem:growth-power-integrable} and dominated convergence. The derivative is dominated by \cref{lem:growth-entry-times,lem:norm-combination}, and $f(X_u)$ by \cref{lem:growth-combination}. -/)
  (latexEnv := "lemma")]
private theorem hasDerivAt_integral_comp [IsProbabilityMeasure P] (hH : ∀ ω, (H ω).IsHermitian)
    (hZ : ∀ ω, (Z ω).IsHermitian) (hHm : Measurable H) (hZm : Measurable Z) {k : ℕ}
    (hHk : MemLp H (k + 1 : ℕ) P) (hZk : MemLp Z (k + 1 : ℕ) P) {f : Matrix n n ℂ → ℂ}
    (hf : Differentiable ℝ f) {g : n → n → Matrix n n ℂ → ℂ} (hg : ∀ a b, Differentiable ℝ (g a b))
    (hfg : ∀ a b, ∀ A : Matrix n n ℂ, A.IsHermitian → g a b A = entryDeriv f A a b) {K : ℝ}
    (h₀ : ∀ A : Matrix n n ℂ, A.IsHermitian → ‖f A‖ ≤ K * (1 + ‖A‖) ^ k)
    (h₁ : ∀ A : Matrix n n ℂ, A.IsHermitian → ∀ a b, ‖g a b A‖ ≤ K * (1 + ‖A‖) ^ k)
    {α ρ α' ρ' : ℝ → ℝ} {r D : ℝ} {S : Set ℝ} (hS : S ∈ 𝓝 r)
    (hα : ∀ u ∈ S, |α u| ≤ 1 ∧ |α' u| ≤ D ∧ HasDerivAt α (α' u) u)
    (hρ : ∀ u ∈ S, |ρ u| ≤ 1 ∧ |ρ' u| ≤ D ∧ HasDerivAt ρ (ρ' u) u) :
    HasDerivAt (fun u ↦ ∫ ω, f (α u • H ω + ρ u • Z ω) ∂P)
      (∫ ω, ∑ a, ∑ b, (α' r • H ω + ρ' r • Z ω) a b * g a b (α r • H ω + ρ r • Z ω) ∂P) r := by
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (h₀ 0 isHermitian_zero)
  have hrS := mem_of_mem_nhds hS
  have hD : 0 ≤ D := (abs_nonneg _).trans (hα r hrS).2.1
  have hX {u : ℝ} (hu : u ∈ S) (ω : Ω) :=
    isHermitian_combination_and_growth (hα u hu).1 (hρ u hu).1 hK k (hH ω) (hZ ω)
  have hXm (x y : ℝ) : Measurable fun ω ↦ x • H ω + y • Z ω :=
    (hHm.const_smul x).add (hZm.const_smul y)
  have hfm (u : ℝ) : AEStronglyMeasurable (fun ω ↦ f (α u • H ω + ρ u • Z ω)) P :=
    (hf.continuous.measurable.comp (hXm _ _)).aestronglyMeasurable
  have hF'm : Measurable fun ω ↦
      ∑ a, ∑ b, (α' r • H ω + ρ' r • Z ω) a b * g a b (α r • H ω + ρ r • Z ω) :=
    Finset.measurable_fun_sum _ fun a _ ↦ Finset.measurable_fun_sum _ fun b _ ↦
      (Matrix.measurable_apply.comp (hXm _ _)).mul ((hg a b).continuous.measurable.comp (hXm _ _))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (F := fun u ω ↦ f (α u • H ω + ρ u • Z ω))
    (F' := fun u ω ↦ ∑ a, ∑ b, (α' u • H ω + ρ' u • Z ω) a b * g a b (α u • H ω + ρ u • Z ω))
    hS (.of_forall hfm) (integrable_of_growth (D := K) hHk hZk (hfm r) fun ω ↦
      ((h₀ _ (hX hrS ω).1).trans (hX hrS ω).2).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith [norm_nonneg (H ω), norm_nonneg (Z ω)]) k.le_succ) hK))
    hF'm.aestronglyMeasurable (ae_of_all _ fun ω u hu ↦ ?_)
    (integrable_growth_pow hHk hZk (∑ _a : n, ∑ _b : n, D * K)) (ae_of_all _ fun ω u hu ↦ ?_)).2
  · rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun a _ ↦ ?_
    rw [Finset.sum_mul]
    exact norm_sum_le_of_le _ fun b _ ↦ norm_apply_mul_comp_le (hα u hu).1 (hρ u hu).1 hD hK (hH ω)
      (hZ ω) (fun M hM ↦ h₁ M hM a b) (norm_smul_add_smul_le (hα u hu).2.1 (hρ u hu).2.1 _ _) a b
  · simp only [hfg _ _ _ (hX hu ω).1]
    exact hasDerivAt_comp_curve (((hα u hu).2.2.smul_const (H ω)).add
      ((hρ u hu).2.2.smul_const (Z ω))) (((hH ω).smul (.all _)).add ((hZ ω).smul (.all _))) (hf _)

/-- The derivative of the interpolation after integration by parts. The coefficient of `Z`
is the derivative of `√(1 - exp (-r))` in terms of its value `ρ`. -/
@[blueprint "lem:ou-derivative-ibp"
  (title := /-- Integration by parts in the derivative of the interpolation -/)
  (statement := /-- Let $Z$ be a centred Gaussian Hermitian matrix with parameters $(s,t)$, \cref{def:gaussian-hermitian}, independent of the Hermitian matrix $H$ with $\mathbb E\|H\|^{k+1}<\infty$. Let $g_{ab}$ be differentiable, and let $g_{ab}$ and its entry derivatives, \cref{def:entry-derivative}, be bounded by $K(1+\|A\|)^k$ on Hermitian matrices. For $|\alpha|\le1$, $0<\rho\le1$ and $X=\alpha H+\rho Z$, $\mathbb E\sum_{a,b}\big(-\tfrac\alpha2H+(\tfrac1{2\rho}-\tfrac\rho2)Z\big)_{ab}g_{ab}(X)=\frac12\sum_{a,b}\big(s_{ab}\mathbb E\partial_{ba}g_{ab}(X)+t_{ab}\mathbb E\partial_{ab}g_{ab}(X)\big)-\frac12\sum_{a,b}\mathbb EX_{ab}g_{ab}(X)$. -/)
  (proof := /-- The matrix on the left is $\frac1{2\rho}Z-\frac12X$. Use \cref{lem:interpolation-ibp} with $\varphi=g_{ab}$ for the first term. The terms are integrable by \cref{lem:growth-entry-times-integrable,lem:norm-combination}. -/)
  (latexEnv := "lemma")]
private theorem integral_sum_apply_mul_comp (hZ : IsGaussianHermitian Z P s t)
    (hH : ∀ ω, (H ω).IsHermitian) (hHm : Measurable H) (hind : IndepFun H Z P)
    {g : n → n → Matrix n n ℂ → ℂ} (hg : ∀ a b, Differentiable ℝ (g a b)) {K : ℝ} {k : ℕ}
    (h₀ : ∀ a b, ∀ A : Matrix n n ℂ, A.IsHermitian → ‖g a b A‖ ≤ K * (1 + ‖A‖) ^ k)
    (h₁ : ∀ a b, ∀ A : Matrix n n ℂ, A.IsHermitian → ∀ c d,
      ‖entryDeriv (g a b) A c d‖ ≤ K * (1 + ‖A‖) ^ k)
    (hHk : MemLp H (k + 1 : ℕ) P) {α ρ : ℝ} (hα : |α| ≤ 1) (hρ0 : 0 < ρ) (hρ : |ρ| ≤ 1) :
    ∫ ω, ∑ a, ∑ b, (-(α / 2) • H ω + ((2 * ρ)⁻¹ - ρ / 2) • Z ω) a b *
        g a b (α • H ω + ρ • Z ω) ∂P =
      2⁻¹ * ∑ a, ∑ b, (s a b * ∫ ω, entryDeriv (g a b) (α • H ω + ρ • Z ω) b a ∂P +
        t a b * ∫ ω, entryDeriv (g a b) (α • H ω + ρ • Z ω) a b ∂P) -
      2⁻¹ * ∑ a, ∑ b, ∫ ω, (α • H ω + ρ • Z ω) a b * g a b (α • H ω + ρ • Z ω) ∂P := by
  have := hZ.isProbabilityMeasure
  have hZm : Measurable Z := Measurable.of_eval_matrix _ hZ.measurable
  have hZg : HasGaussianLaw Z P := hZ.hasGaussianLaw
  have hi (a b : n) {V : Ω → Matrix n n ℂ} (hVm : Measurable V)
      (hV : ∀ ω, ‖V ω‖ ≤ ‖H ω‖ + ‖Z ω‖) :=
    integrable_apply_mul_comp hH hZ.isHermitian hHm hZm hHk (hZg.memLp (by simp)) hα hρ
      (hg a b).continuous.measurable (h₀ a b) hVm hV a b
  have i₁ (a b : n) := (hi a b hZm fun ω ↦ le_add_of_nonneg_left (norm_nonneg _)).const_mul
    ((2 * ρ : ℝ) : ℂ)⁻¹
  have i₂ (a b : n) := (hi a b (V := fun ω ↦ α • H ω + ρ • Z ω) (by fun_prop) fun ω ↦
    (norm_smul_add_smul_le hα hρ _ _).trans_eq (one_mul _)).const_mul 2⁻¹
  have i₃ (a b : n) : Integrable (fun ω ↦
      ((2 * ρ : ℝ) : ℂ)⁻¹ * (Z ω a b * g a b (α • H ω + ρ • Z ω)) -
        2⁻¹ * ((α • H ω + ρ • Z ω) a b * g a b (α • H ω + ρ • Z ω))) P := (i₁ a b).sub (i₂ a b)
  have hsplit (a b : n) (ω : Ω) :
      ((-(α / 2)) • H ω + ((2 * ρ)⁻¹ - ρ / 2) • Z ω) a b * g a b (α • H ω + ρ • Z ω) =
        ((2 * ρ : ℝ) : ℂ)⁻¹ * (Z ω a b * g a b (α • H ω + ρ • Z ω)) -
          2⁻¹ * ((α • H ω + ρ • Z ω) a b * g a b (α • H ω + ρ • Z ω)) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, real_smul]
    push_cast
    ring
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  simp only [hsplit]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ i₃ a b, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ i₃ a b, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_sub (i₁ a b) (i₂ a b), integral_const_mul, integral_const_mul,
    hZ.integral_apply_mul_comp hH hHm hind (hg a b) (h₀ a b) (h₁ a b) hHk hα hρ a b]
  congr 1
  push_cast
  field_simp

/-- **The generator of the matrix-valued Ornstein–Uhlenbeck process.** Let `Z` be a centred Gaussian
Hermitian matrix with parameters `s`, `t` that is independent of the Hermitian matrix `H`. Let `f`
be twice differentiable at Hermitian matrices, and let `f` and its first two entry derivatives grow
at most like the `k`-th power of the norm there, where `H` has `k + 1` moments. -/
@[blueprint "thm:matrix-ou-generator"
  (title := /-- The generator of the matrix-valued Ornstein–Uhlenbeck process -/)
  (statement := /-- Let $Z$ be a centred Gaussian Hermitian matrix with parameters $(s,t)$, \cref{def:gaussian-hermitian}, independent of the Hermitian matrix $H$, and $\mathbb E\|H\|^{k+1}<\infty$. Let $f$ be twice differentiable on Hermitian matrices, and let $f$, $\partial_{ab}f$ and $\partial_{cd}\partial_{ab}f$, \cref{def:entry-derivative}, be bounded by $K(1+\|A\|)^k$ there. Put $H_r=e^{-r/2}H+\sqrt{1-e^{-r}}\,Z$. For $r>0$, $\frac d{dr}\mathbb Ef(H_r)=\frac12\sum_{a,b}\big(s_{ab}\mathbb E\,\partial_{ba}\partial_{ab}f(H_r)+t_{ab}\mathbb E\,\partial_{ab}\partial_{ab}f(H_r)\big)-\frac12\sum_{a,b}\mathbb E(H_r)_{ab}\partial_{ab}f(H_r)$. -/)
  (proof := /-- By \cref{lem:entry-derivative-hermitian-part} the functions may be taken differentiable everywhere. Differentiate with \cref{lem:ou-derivative}. The derivative of $H_r$ is $-\frac12H_r+\frac1{2\sqrt{1-e^{-r}}}Z$ by \cref{lem:ou-coefficients}, and the coefficients are controlled near $r$ by \cref{lem:ou-coefficients-near}. Integrate by parts with \cref{lem:ou-derivative-ibp} for $g_{ab}=\partial_{ab}f$ and $\rho=\sqrt{1-e^{-r}}$. -/)
  (latexEnv := "theorem")]
theorem hasDerivAt_integral_interpolation (hZ : IsGaussianHermitian Z P s t)
    (hH : ∀ ω, (H ω).IsHermitian) (hHm : Measurable H) (hind : IndepFun H Z P)
    {f : Matrix n n ℂ → ℂ}
    (hf : ∀ A : Matrix n n ℂ, A.IsHermitian → DifferentiableAt ℝ f A)
    (hf' : ∀ a b, ∀ A : Matrix n n ℂ, A.IsHermitian →
      DifferentiableAt ℝ (fun M ↦ entryDeriv f M a b) A) {K : ℝ} {k : ℕ}
    (h₀ : ∀ A : Matrix n n ℂ, A.IsHermitian → ‖f A‖ ≤ K * (1 + ‖A‖) ^ k)
    (h₁ : ∀ A : Matrix n n ℂ, A.IsHermitian → ∀ a b, ‖entryDeriv f A a b‖ ≤ K * (1 + ‖A‖) ^ k)
    (h₂ : ∀ A : Matrix n n ℂ, A.IsHermitian → ∀ a b c d,
      ‖entryDeriv (fun M ↦ entryDeriv f M a b) A c d‖ ≤ K * (1 + ‖A‖) ^ k)
    (hHk : MemLp H (k + 1 : ℕ) P) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ ↦ ∫ ω, f (Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) ∂P)
      (2⁻¹ * ∑ a, ∑ b, (s a b * ∫ ω, entryDeriv (fun M ↦ entryDeriv f M a b)
          (Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) b a ∂P +
        t a b * ∫ ω, entryDeriv (fun M ↦ entryDeriv f M a b)
          (Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) a b ∂P) -
        2⁻¹ * ∑ a, ∑ b, ∫ ω, (Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) a b *
          entryDeriv f (Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) a b ∂P) r := by
  have := hZ.isProbabilityMeasure
  have hZm : Measurable Z := Measurable.of_eval_matrix _ hZ.measurable
  have hZg : HasGaussianLaw Z P := hZ.hasGaussianLaw
  have hZk : MemLp Z (k + 1 : ℕ) P := hZg.memLp (by simp)
  -- everywhere differentiable versions
  obtain ⟨f₀, hd₀, hff⟩ := exists_differentiable_eqOn_isHermitian hf
  choose g hg hgf using fun a b ↦ exists_differentiable_eqOn_isHermitian (hf' a b)
  have hherm (x y : ℝ) (ω : Ω) : (x • H ω + y • Z ω).IsHermitian :=
    ((hH ω).smul (.all _)).add ((hZ.isHermitian ω).smul (.all _))
  have hgK (a b : n) (A : Matrix n n ℂ) (hA : A.IsHermitian) : ‖g a b A‖ ≤ K * (1 + ‖A‖) ^ k := by
    rw [(hgf a b A hA).1]; exact h₁ A hA a b
  have hS : Ioi (r / 2) ∈ 𝓝 r := Ioi_mem_nhds (by linarith)
  have hder := hasDerivAt_integral_comp hH hZ.isHermitian hHm hZm hHk hZk hd₀ hg
    (fun a b A hA ↦ (hgf a b A hA).1.trans ((hff A hA).2 a b).symm)
    (fun A hA ↦ by rw [(hff A hA).1]; exact h₀ A hA) (fun A hA a b ↦ hgK a b A hA)
    (α := fun u ↦ Real.exp (-u / 2)) (α' := fun u ↦ -(Real.exp (-u / 2) / 2))
    (ρ := fun u ↦ √(1 - Real.exp (-u)))
    (ρ' := fun u ↦ (2 * √(1 - Real.exp (-u)))⁻¹ - √(1 - Real.exp (-u)) / 2) hS
    (fun _ hu ↦ (coefficients_near hr hu).1) fun _ hu ↦ (coefficients_near hr hu).2
  obtain ⟨hα, hρ0, hρ, -, -⟩ := coefficients hr
  simp only [fun u v : ℝ ↦ integral_congr_ae (ae_of_all P fun ω ↦ (hff _ (hherm u v ω)).1)] at hder
  refine hder.congr_deriv ((hZ.integral_sum_apply_mul_comp hH hHm hind hg hgK (fun a b A hA c d ↦ by
    rw [(hgf a b A hA).2]; exact h₂ A hA a b c d) hHk hα hρ0 hρ).trans ?_)
  simp only [(hgf _ _ _ (hherm _ _ _)).1, (hgf _ _ _ (hherm _ _ _)).2]

end ProbabilityTheory.IsGaussianHermitian

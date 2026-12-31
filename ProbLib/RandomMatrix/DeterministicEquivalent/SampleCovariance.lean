/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Silverstein
public import ProbLib.RandomMatrix.DeterministicEquivalent.Basic
public import ProbLib.RandomMatrix.Model.Covariance
public import ProbLib.RandomMatrix.Spectral.EmpiricalMeasure

import Architect
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import ProbLib.Analysis.LpNormBound
import ProbLib.Analysis.Stieltjes.Basic
import ProbLib.Analysis.Stieltjes.Square
import ProbLib.LinearAlgebra.Resolvent.PosSemidef
import ProbLib.RandomMatrix.DeterministicEquivalent.LeaveOneOut

/-!
# Deterministic equivalents for sample covariance matrices

Let `X` be a data matrix with `N` independent rows, second moment matrix `Σ`, and concentrating
quadratic forms, see `RandomMatrix.IsSampleMatrix`. For a complex number `z` outside `[0, ∞)`, in
particular for `z = -λ < 0`, the resolvent `(N⁻¹ X* X - z)⁻¹` has the deterministic equivalent
`(-z)⁻¹ (1 + m Σ)⁻¹`. The number `m = m(z)` solves the scalar equation of Marchenko, Pastur and
Silverstein, `m (-z + N⁻¹ tr Σ (1 + m Σ)⁻¹) = 1`. The error of the trace against a matrix of trace
norm `d` is at most `C d / √N` in `L²`, and `C` depends only on bounds for the parameters. The rate
`1 / √N` is optimal for matrices of rank one, that is, for bilinear forms. Normalized traces have a
smaller error, of order `1 / N`. This is not proved here.

## Main definitions

* `RandomMatrix.companionTransform`: the solution `m(z)` of the scalar equation.
* `RandomMatrix.sampleCovarianceResolventEquivalent`: the deterministic equivalent.

## Main statements

* `RandomMatrix.companionTransform_mul_eq_one`, `RandomMatrix.eq_companionTransform`,
  `RandomMatrix.eq_companionTransform_neg`: `m(z)` solves the equation and is the only solution in
  the upper half-plane, or on the positive half-line if `z < 0`.
* `RandomMatrix.exists_forall_eLpNorm_trace_mul_sub_sampleCovarianceResolventEquivalent_le`: the
  error bound, uniform in the dimensions, the law of the data, and `z` in a compact set.
* `RandomMatrix.asymptoticallyEquivalentInProb_greenFunction_sampleCovariance`: the asymptotic form.

## References

* [Z. Bai, J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*]
  [bai_silverstein2010], chapters 3 and 4
* [R. Couillet, Z. Liao, *Random Matrix Methods for Machine Learning*][couillet_liao2022],
  section 2.2

## Tags

sample covariance matrix, deterministic equivalent, Marchenko–Pastur law, Silverstein equation
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory QVE Set Topology
open scoped ComplexOrder NNReal Matrix.Norms.L2Operator

universe u v w

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] {Sig : Matrix n n ℂ} {N : ℕ} {z a : ℂ}

/-- The scalar `m(z)` in the deterministic equivalent of a sample covariance matrix with `N`
observations: the Stieltjes transform of the companion law of `Sig`. For positive semidefinite `Sig`
and `z ∉ [0, ∞)` it solves `m (-z + N⁻¹ tr Σ (1 + m Σ)⁻¹) = 1`, see
`RandomMatrix.companionTransform_mul_eq_one`. If `N = 0` or the dimension is zero, the ratio of the
dimensions is `0` by convention and `m(z) = (-z)⁻¹`. -/
@[blueprint "def:companion-transform"
  (title := /-- The scalar solution -/)
  (statement := /-- Let $\Sigma$ be a Hermitian $p\times p$ matrix and $N\in\mathbb N$. The companion transform $m(z)$ is the Stieltjes transform at $z$ of the companion law of \cref{def:companion-law} with ratio $p/N$ and with the empirical spectral measure of $\Sigma$. For positive semidefinite $\Sigma$ and $z\notin[0,\infty)$ it is the solution of $m\,(-z+N^{-1}\operatorname{tr}\Sigma(1+m\Sigma)^{-1})=1$. -/)]
noncomputable def companionTransform (hS : Sig.IsHermitian) (N : ℕ) (z : ℂ) : ℂ :=
  resolventTransform (companionLaw (Fintype.card n / N) hS.empiricalSpectralMeasure) z

/-- The deterministic equivalent `(-z)⁻¹ (1 + m(z) Σ)⁻¹` of the resolvent at `z` of a sample
covariance matrix with `N` observations and population covariance matrix `Sig`. It is meant for
positive semidefinite `Sig` and `z ∉ [0, ∞)`. At `z = 0` it is `0`, and if `1 + m(z) Σ` is not
invertible, it is `0` too. If `N = 0`, it is `(Sig - z)⁻¹`. -/
@[blueprint "def:sample-covariance-resolvent-equivalent"
  (title := /-- The deterministic equivalent of the resolvent -/)
  (statement := /-- For Hermitian $\Sigma$ and $N\in\mathbb N$ let $\bar G(z)=(-z)^{-1}(1+m(z)\Sigma)^{-1}$ with the companion transform $m(z)$ of \cref{def:companion-transform}. -/)]
noncomputable def sampleCovarianceResolventEquivalent (hS : Sig.IsHermitian) (N : ℕ) (z : ℂ) :
    Matrix n n ℂ :=
  (-z)⁻¹ • (1 + companionTransform hS N z • Sig)⁻¹

/-- The spectrum of a positive semidefinite matrix of norm at most `M` lies in `[0, M]`. -/
-- leanbrowse: supporting = the location of the population spectrum
@[blueprint "lem:population-support"
  (title := /-- Support of the population spectrum -/)
  (statement := /-- If $\Sigma$ is positive semidefinite and $\|\Sigma\|\le M$, then the empirical spectral measure of $\Sigma$ is supported in $[0,M]$. -/)
  (proof := /-- The eigenvalues are nonnegative and at most $\|\Sigma\|$. Use \cref{lem:empirical-ae}. -/)
  (latexEnv := "lemma")]
theorem empiricalSpectralMeasure_compl_Icc (hS : Sig.PosSemidef) {M : ℝ} (hM : ‖Sig‖ ≤ M) :
    hS.isHermitian.empiricalSpectralMeasure (Icc 0 M)ᶜ = 0 := by
  refine (hS.isHermitian.ae_empiricalSpectralMeasure_iff (p := (· ∈ Icc 0 M))).2 fun i ↦
    ⟨hS.eigenvalues_nonneg i, le_trans ?_ hM⟩
  have : Nonempty n := ⟨i⟩
  have := CStarRing.norm_one (E := Matrix n n ℂ)
  have : NormOneClass (Matrix n n ℂ) := ⟨this⟩
  exact (le_abs_self _).trans
    (spectrum.norm_le_norm_of_mem (hS.isHermitian.eigenvalues_mem_spectrum_real i))

/-- The trace in the scalar equation is an integral against the spectral measure of `Sig`. -/
-- leanbrowse: supporting = the trace in the scalar equation as an integral
@[blueprint "lem:population-trace"
  (title := /-- The trace as an integral -/)
  (statement := /-- Let $\Sigma$ be Hermitian $p\times p$ with empirical spectral measure $H$ and let $1+a\lambda\ne0$ for all eigenvalues $\lambda$. Then $N^{-1}\operatorname{tr}\Sigma(1+a\Sigma)^{-1}=\frac pN\int\frac{t}{1+ta}\,H(dt)$. -/)
  (proof := /-- \Cref{lem:trace-mul-inv-one-add,prop:empirical-integral}. -/)
  (latexEnv := "lemma")]
theorem inv_mul_trace_eq_integral (hS : Sig.IsHermitian) (N : ℕ)
    (ha : ∀ k, 1 + hS.eigenvalues k * a ≠ 0) :
    (N : ℂ)⁻¹ * (Sig * (1 + a • Sig)⁻¹).trace = ((Fintype.card n / N : ℝ≥0) : ℂ) *
      ∫ t, (t : ℂ) / (1 + t * a) ∂hS.empiricalSpectralMeasure := by
  rw [hS.trace_mul_inv_one_add_smul ha,
    hS.integral_empiricalSpectralMeasure fun t : ℝ ↦ (t : ℂ) / (1 + t * a)]
  rcases isEmpty_or_nonempty n with h | h
  · simp
  · have : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Complex.real_smul]
    push_cast
    rw [← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ this, one_div]

/-- In terms of a square root `w` of `z` in the upper half-plane, `w m(w²)` has a positive
imaginary part. -/
-- leanbrowse: supporting = the sign of the scalar solution
@[blueprint "lem:companion-transform-im"
  (title := /-- The companion transform and the upper half-plane -/)
  (statement := /-- Let $\operatorname{Im}w>0$. Then $\operatorname{Im}(w\,m(w^2))>0$ for the companion transform of \cref{def:companion-transform}. -/)
  (proof := /-- \Cref{lem:companion-half-plane}. -/)
  (latexEnv := "lemma")]
theorem im_mul_companionTransform_pos (hS : Sig.IsHermitian) (N : ℕ) {w : ℂ} (hw : 0 < w.im) :
    0 < (w * companionTransform hS N (w ^ 2)).im :=
  im_mul_resolventTransform_companionLaw_pos hw

/-- **The self-consistent equation** `m (-z + N⁻¹ tr Σ (1 + m Σ)⁻¹) = 1`, for every `z` outside
`[0, ∞)`. -/
@[blueprint "thm:companion-transform-equation"
  (title := /-- The equation for the companion transform -/)
  (statement := /-- Let $\Sigma$ be positive semidefinite and $z\notin[0,\infty)$. The companion transform of \cref{def:companion-transform} satisfies $m\,(-z+N^{-1}\operatorname{tr}\Sigma(1+m\Sigma)^{-1})=1$. -/)
  (proof := /-- This is \cref{thm:silverstein-equation}, where the integral is a trace by \cref{lem:population-trace}. The denominators do not vanish by \cref{lem:companion-transform-im}. -/)
  (latexEnv := "theorem")]
theorem companionTransform_mul_eq_one (hS : Sig.PosSemidef) (N : ℕ) (hz : -z ∈ Complex.slitPlane) :
    companionTransform hS.isHermitian N z * (-z + (N : ℂ)⁻¹ *
      (Sig * (1 + companionTransform hS.isHermitian N z • Sig)⁻¹).trace) = 1 := by
  obtain ⟨w, hw, rfl, -⟩ := Complex.exists_sq_eq_of_neg_mem_slitPlane hz
  rw [inv_mul_trace_eq_integral _ _ (hS.one_add_eigenvalues_mul_ne_zero hw
    (im_mul_companionTransform_pos hS.isHermitian N hw).le)]
  exact companionLaw_equation (empiricalSpectralMeasure_compl_Icc hS le_rfl) hz

private theorem one_add_eigenvalues_mul_ne_zero_of_im_pos (hS : Sig.PosSemidef) (ha : 0 < a.im)
    (k : n) : 1 + hS.isHermitian.eigenvalues k * a ≠ 0 := fun h ↦ by
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  rcases (hS.eigenvalues_nonneg k).eq_or_lt with h0 | h0
  · simp [← h0] at h2
  · simp [h0.ne', ha.ne'] at h1

/-- In the upper half-plane `m(z)` is the only solution of the self-consistent equation. -/
@[blueprint "prop:companion-transform-unique"
  (title := /-- Uniqueness of the companion transform in the upper half-plane -/)
  (statement := /-- Let $\Sigma$ be positive semidefinite, $\operatorname{Im}z>0$ and $\operatorname{Im}a>0$. If $a\,(-z+N^{-1}\operatorname{tr}\Sigma(1+a\Sigma)^{-1})=1$, then $a=m(z)$ for the companion transform of \cref{def:companion-transform}. -/)
  (proof := /-- Write the trace as an integral, \cref{lem:population-trace}, and use \cref{thm:silverstein-unique}. -/)
  (latexEnv := "proposition")]
theorem eq_companionTransform (hS : Sig.PosSemidef) (N : ℕ) (hz : 0 < z.im) (ha : 0 < a.im)
    (h : a * (-z + (N : ℂ)⁻¹ * (Sig * (1 + a • Sig)⁻¹).trace) = 1) :
    a = companionTransform hS.isHermitian N z := by
  rw [inv_mul_trace_eq_integral _ _ (one_add_eigenvalues_mul_ne_zero_of_im_pos hS ha)] at h
  exact eq_resolventTransform_companionLaw (empiricalSpectralMeasure_compl_Icc hS le_rfl) hz ha h

/-- At a negative spectral parameter the scalar solution is a positive real number. -/
@[blueprint "lem:companion-transform-negative"
  (title := /-- Negative spectral parameters -/)
  (statement := /-- Let $\Sigma$ be positive semidefinite and $\lambda>0$. Then $m(-\lambda)$, \cref{def:companion-transform}, is a positive real number. -/)
  (proof := /-- It is the integral of $(t+\lambda)^{-1}$ against a probability measure on $[0,\infty)$, \cref{prop:companion-support}. -/)
  (latexEnv := "lemma")]
theorem exists_pos_companionTransform_neg (hS : Sig.PosSemidef) (N : ℕ) {lam : ℝ}
    (hlam : 0 < lam) :
    ∃ x : ℝ, 0 < x ∧ companionTransform hS.isHermitian N (-lam : ℂ) = x := by
  set μ := companionLaw (Fintype.card n / N) hS.isHermitian.empiricalSpectralMeasure
  have hμ := companionLaw_compl_Icc (φ := Fintype.card n / N) (norm_nonneg Sig)
    (empiricalSpectralMeasure_compl_Icc hS le_rfl)
  have h0 : ∀ᵐ t ∂μ, 0 ≤ t := (ae_iff.2 hμ).mono fun t ht ↦ ht.1
  have hi : Integrable (fun t : ℝ ↦ (t + lam)⁻¹) μ := by
    refine .of_bound (by fun_prop) lam⁻¹ (h0.mono fun t ht ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ hlam (by linarith)
  refine ⟨∫ t, (t + lam)⁻¹ ∂μ, ?_, ?_⟩
  · refine (integral_pos_iff_support_of_nonneg_ae (h0.mono fun t ht ↦ ?_) hi).2 ?_
    · simp only [Pi.zero_apply]
      positivity
    · refine (zero_lt_one.trans_eq (measure_univ (μ := μ)).symm).trans_le (measure_mono_ae ?_)
      filter_upwards [h0] with t ht _
      exact (inv_pos.2 (by linarith : 0 < t + lam)).ne'
  · rw [companionTransform, resolventTransform_eq_integral_inv, ← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun t ↦ by simp)

/-- At a negative spectral parameter `m` is the only positive solution of the equation. -/
@[blueprint "prop:companion-transform-unique-negative"
  (title := /-- Uniqueness at negative parameters -/)
  (statement := /-- Let $\Sigma$ be positive semidefinite, $\lambda>0$ and $x>0$. If $x\,(\lambda+N^{-1}\operatorname{tr}\Sigma(1+x\Sigma)^{-1})=1$, then $x=m(-\lambda)$ for the companion transform of \cref{def:companion-transform}. -/)
  (proof := /-- Write the trace as an integral, \cref{lem:population-trace}, and use \cref{thm:silverstein-unique-neg}. -/)
  (latexEnv := "proposition")]
theorem eq_companionTransform_neg (hS : Sig.PosSemidef) (N : ℕ) {lam x : ℝ} (hlam : 0 < lam)
    (hx : 0 < x) (h : (x : ℂ) * (lam + (N : ℂ)⁻¹ * (Sig * (1 + (x : ℂ) • Sig)⁻¹).trace) = 1) :
    (x : ℂ) = companionTransform hS.isHermitian N (-lam : ℂ) := by
  have hne (k : n) : 1 + hS.isHermitian.eigenvalues k * (x : ℂ) ≠ 0 := by
    have := hS.eigenvalues_nonneg k
    norm_cast
    positivity
  rw [inv_mul_trace_eq_integral _ _ hne] at h
  refine eq_resolventTransform_companionLaw_of_neg
    (empiricalSpectralMeasure_compl_Icc hS le_rfl) hlam hx ?_
  have h1 : ∫ t, (t : ℂ) / (1 + t * x) ∂hS.isHermitian.empiricalSpectralMeasure =
      ((∫ t, t / (1 + t * x) ∂hS.isHermitian.empiricalSpectralMeasure : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun t ↦ by simp)
  rw [h1] at h
  exact_mod_cast h

/-- The deterministic equivalent satisfies the same norm bound as the resolvent. -/
@[blueprint "lem:sample-covariance-resolvent-equivalent-norm"
  (title := /-- Bound for the equivalent -/)
  (statement := /-- Let $\Sigma$ be positive semidefinite and $\operatorname{Im}w>0$. The matrix of \cref{def:sample-covariance-resolvent-equivalent} satisfies $\|\bar G(w^2)\|\le(\operatorname{Im}w)^{-2}$. -/)
  (proof := /-- \Cref{prop:psd-inv-one-add-norm,lem:companion-transform-im}. -/)
  (latexEnv := "lemma")]
theorem norm_sampleCovarianceResolventEquivalent_le (hS : Sig.PosSemidef) (N : ℕ) {w : ℂ}
    (hw : 0 < w.im) :
    ‖sampleCovarianceResolventEquivalent hS.isHermitian N (w ^ 2)‖ ≤ (w.im ^ 2)⁻¹ :=
  hS.norm_inv_one_add_smul_le hw (im_mul_companionTransform_pos hS.isHermitian N hw).le

/-- Lipschitz dependence of the approximation on the scalar. -/
private theorem norm_inv_one_add_smul_sub_le (hS : Sig.PosSemidef) {w a b : ℂ} (hw : 0 < w.im)
    (ha : 0 ≤ (w * a).im) (hb : 0 ≤ (w * b).im) :
    ‖(-w ^ 2)⁻¹ • (1 + a • Sig)⁻¹ - (-w ^ 2)⁻¹ • (1 + b • Sig)⁻¹‖ ≤
      (w.im ^ 2)⁻¹ * (‖w‖ ^ 2 * ‖a - b‖ * ‖Sig‖) * (w.im ^ 2)⁻¹ := by
  have hw0 : -w ^ 2 ≠ 0 := neg_ne_zero.2 (pow_ne_zero 2 fun h ↦ by simp [h] at hw)
  have hua := hS.isHermitian.isUnit_one_add_smul (hS.one_add_eigenvalues_mul_ne_zero hw ha)
  have hub := hS.isHermitian.isUnit_one_add_smul (hS.one_add_eigenvalues_mul_ne_zero hw hb)
  have h1 : (-w ^ 2)⁻¹ • (1 + a • Sig)⁻¹ - (-w ^ 2)⁻¹ • (1 + b • Sig)⁻¹ =
      (-w ^ 2)⁻¹ • (1 + a • Sig)⁻¹ * ((w ^ 2 * (a - b)) • Sig) *
        (-w ^ 2)⁻¹ • (1 + b • Sig)⁻¹ := by
    have h2 : (w ^ 2 * (a - b)) • Sig = (-w ^ 2) • ((1 + b • Sig) - (1 + a • Sig)) := by
      rw [add_sub_add_left_eq_sub, ← sub_smul, smul_smul]
      ring_nf
    rw [h2]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_sub, Matrix.sub_mul]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hub),
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hua), Matrix.mul_one,
      Matrix.one_mul, smul_sub, inv_mul_cancel₀ hw0, one_smul, one_smul]
  rw [h1]
  refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
    (hS.norm_inv_one_add_smul_le hw ha) ?_ (norm_nonneg _) (by positivity)))
    (hS.norm_inv_one_add_smul_le hw hb) (norm_nonneg _) (by positivity))
  rw [norm_smul, norm_mul, norm_pow]

/-- **Deterministic equivalent for sample covariance matrices, with a rate.** The constant `C`
depends only on the concentration constant `K`, the bound `M` for the population covariance matrix,
the bound `φ₀` for the ratio of the dimensions, and the compact set `Z ⊆ ℂ ∖ [0, ∞)`. It does not
depend on the dimensions, the law of the data or the test matrix. The rate is optimal for test
matrices of rank one. For normalized traces the error is known to be of order `1 / N`; this is not
proved here. -/
@[blueprint "thm:sample-covariance-resolvent-equivalent-rate"
  (title := /-- Deterministic equivalent with a rate -/)
  (statement := /-- For all $K,M,\varphi_0\in\mathbb R$ and every compact set $Z\subset\mathbb C\setminus[0,\infty)$ there is $C>0$ with the following property. Let $X$ be a data matrix with $N$ rows of length $p\le\varphi_0N$, second moment matrix $\Sigma\ge0$, $\|\Sigma\|\le M$, and constant $K$, \cref{def:sample-matrix}, and let $S=N^{-1}X^*X$. Then \[\bigl\|\operatorname{tr}D\bigl((S-z)^{-1}-\bar G(z)\bigr)\bigr\|_{L^2}\le\frac{C\,d}{\sqrt N}\] for all $z\in Z$ and all deterministic $D$ of trace norm at most $d$, with the matrix $\bar G(z)$ of \cref{def:sample-covariance-resolvent-equivalent}. -/)
  (proof := /-- Write $z=w^2$ with $\operatorname{Im}w$ bounded from below, \cref{lem:square-root-compact}. \Cref{thm:sample-leave-one-out} compares the resolvent with $(-z)^{-1}(1+a\Sigma)^{-1}$, where $a$ solves the equation up to an error of order $N^{-1/2}$. By \cref{thm:silverstein-stability} the difference $|a-m(z)|$ is of the same order. The matrix depends on $a$ in a Lipschitz way. -/)
  (latexEnv := "theorem")]
theorem exists_forall_eLpNorm_trace_mul_sub_sampleCovarianceResolventEquivalent_le (K M φ₀ : ℝ)
    {Z : Set ℂ} (hZ : IsCompact Z) (hZ' : ∀ z ∈ Z, -z ∈ Complex.slitPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) (m : Type v) (n : Type w) [MeasurableSpace Ω] [Fintype m]
      [Fintype n] [DecidableEq n] (P : Measure Ω) (X : Ω → Matrix m n ℂ) (Sig : Matrix n n ℂ)
      (hS : Sig.PosSemidef), IsSampleMatrix X Sig K P → ‖Sig‖ ≤ M →
      (Fintype.card n : ℝ) ≤ φ₀ * Fintype.card m → ∀ z ∈ Z, ∀ (D : Matrix n n ℂ) (d : ℝ), 0 ≤ d →
        D.TraceNormLE d → eLpNorm (fun ω ↦ (D * (greenFunction (sampleCovariance (X ω)) z -
          sampleCovarianceResolventEquivalent hS.isHermitian (Fintype.card m) z)).trace) 2 P ≤
          ENNReal.ofReal (C * d / √(Fintype.card m)) := by
  obtain ⟨η, hη, R, hR⟩ := Complex.exists_forall_exists_sq_eq hZ hZ'
  obtain ⟨K₁, hK₁, hstab⟩ := exists_forall_norm_sub_resolventTransform_companionLaw_le
    (le_max_right M 0) (max φ₀ 0) R hη
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, 1 ≤ κ ∧ K ≤ κ ∧ M ≤ κ ∧ φ₀ ≤ κ ∧ η⁻¹ ≤ κ ∧ R ≤ κ :=
    ⟨max 1 (max K (max M (max φ₀ (max η⁻¹ R)))), by simp⟩
  obtain ⟨h1κ, hKκ, hMκ, hφκ, hηκ, hRκ⟩ := hκ
  have hκ0 : 0 < κ := one_pos.trans_le h1κ
  refine ⟨14 * κ ^ 18 + κ ^ 7 * (K₁ * (12 * κ ^ 22)), by positivity, ?_⟩
  intro Ω m n _ _ _ _ P X Sig hS hX hSM hcard z hz D d hd hD
  obtain ⟨w, hwη, hwR, rfl⟩ := hR z hz
  have hw : 0 < w.im := hη.trans_le hwη
  have hwκ : w.im⁻¹ ≤ κ := (inv_anti₀ hη hwη).trans hηκ
  rcases isEmpty_or_nonempty m with hm | hm
  · have : IsEmpty n := by
      rw [← Fintype.card_eq_zero_iff]
      simpa using hcard
    simp [Matrix.trace]
  have hN : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  have := hX.iIndepFun.isProbabilityMeasure
  obtain ⟨a, ha, ha', hae, haD⟩ := (hX.mono hKκ).exists_eLpNorm_trace_mul_greenFunction_sub_le
    h1κ hS (hSM.trans hMκ) (hcard.trans (by gcongr)) hw hwκ (hwR.trans hRκ)
  set b := companionTransform hS.isHermitian (Fintype.card m) (w ^ 2)
  have hb : 0 < (w * b).im := im_mul_companionTransform_pos hS.isHermitian _ hw
  have hH := empiricalSpectralMeasure_compl_Icc hS (hSM.trans (le_max_left M 0))
  have hmass : ((Fintype.card n / Fintype.card m : ℝ≥0) : ℝ) *
      hS.isHermitian.empiricalSpectralMeasure.real univ ≤ max φ₀ 0 := by
    rcases isEmpty_or_nonempty n with hn | hn
    · simp
    · rw [probReal_univ, mul_one]
      push_cast
      exact ((div_le_iff₀ hN).2 hcard).trans (le_max_left _ _)
  have hab : ‖a - b‖ ≤ K₁ * (12 * κ ^ 22 / √(Fintype.card m)) := by
    refine (hstab _ _ w a hH hmass hwη hwR ha ha').trans (mul_le_mul_of_nonneg_left ?_ hK₁.le)
    rw [← inv_mul_trace_eq_integral _ _ (hS.one_add_eigenvalues_mul_ne_zero hw ha.le)]
    exact hae
  have hdet : ‖(D * ((-w ^ 2)⁻¹ • (1 + a • Sig)⁻¹ - (-w ^ 2)⁻¹ • (1 + b • Sig)⁻¹)).trace‖ ≤
      d * (κ ^ 7 * (K₁ * (12 * κ ^ 22 / √(Fintype.card m)))) := by
    refine (hD _).trans (mul_le_mul_of_nonneg_left
      ((norm_inv_one_add_smul_sub_le hS hw ha.le hb.le).trans ?_) hd)
    rw [← inv_pow]
    calc _ ≤ κ ^ 2 * (κ ^ 2 * (K₁ * (12 * κ ^ 22 / √(Fintype.card m))) * κ) * κ ^ 2 := by
          gcongr
          exacts [hwR.trans hRκ, hSM.trans hMκ]
      _ = _ := by ring
  have h1 := eLpNorm_add_le_ofReal one_le_two (by positivity) (by positivity) (haD D d hd hD)
    (eLpNorm_const_le_ofReal (P := P) two_ne_zero hdet)
  refine (eLpNorm_congr_ae (.of_forall fun ω ↦ ?_)).trans_le
    (h1.trans_eq (congrArg ENNReal.ofReal (by ring)))
  simp only [sampleCovarianceResolventEquivalent, Matrix.mul_sub, trace_sub, b]
  ring

section Families

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type u} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} {m : ι → Type v} {n : ι → Type w} [∀ i, Fintype (m i)]
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {X : ∀ i, Ω i → Matrix (m i) (n i) ℂ}
  {Sig : ∀ i, Matrix (n i) (n i) ℂ} {K M φ₀ : ℝ}

/-- **Deterministic equivalent for sample covariance matrices.** The spectral parameters `z i` may
vary in a compact subset of `ℂ ∖ [0, ∞)`. The choice `z i = -λ` with `λ > 0` is the case of ridge
regression. -/
@[blueprint "thm:sample-covariance-resolvent-equivalent"
  (title := /-- Deterministic equivalent for sample covariance matrices -/)
  (statement := /-- Let $X_i$ be data matrices with $N_i$ rows of length $p_i$, second moment matrices $\Sigma_i\ge0$, $\|\Sigma_i\|\le M$, and a common constant, \cref{def:sample-matrix}. Let $N_i\to\infty$, let $p_i/N_i$ be bounded eventually, and let $z_i$ lie in a compact subset of $\mathbb C\setminus[0,\infty)$. Then $(N_i^{-1}X_i^*X_i-z_i)^{-1}\asymp\bar G_i(z_i)$ in the sense of \cref{def:asymptotic-equivalent}, with the matrices of \cref{def:sample-covariance-resolvent-equivalent}. -/)
  (proof := /-- \Cref{thm:sample-covariance-resolvent-equivalent-rate}, and convergence in $L^2$ implies convergence in probability, \cref{lem:vanish-lp}. -/)
  (latexEnv := "theorem")]
theorem asymptoticallyEquivalentInProb_greenFunction_sampleCovariance (hS : ∀ i, (Sig i).PosSemidef)
    (hX : ∀ i, IsSampleMatrix (X i) (Sig i) K (P i)) (hM : ∀ i, ‖Sig i‖ ≤ M)
    (hφ : ∀ᶠ i in l, (Fintype.card (n i) : ℝ) ≤ φ₀ * Fintype.card (m i))
    (hm : Tendsto (fun i ↦ Fintype.card (m i)) l atTop) {Z : Set ℂ} (hZ : IsCompact Z)
    (hZ' : ∀ z ∈ Z, -z ∈ Complex.slitPlane) {z : ι → ℂ} (hz : ∀ i, z i ∈ Z) :
    AsymptoticallyEquivalentInProb P l (fun i ω ↦ greenFunction (sampleCovariance (X i ω)) (z i))
      fun i _ ↦
        sampleCovarianceResolventEquivalent (hS i).isHermitian (Fintype.card (m i)) (z i) := by
  obtain ⟨C, -, hC⟩ :=
    exists_forall_eLpNorm_trace_mul_sub_sampleCovarianceResolventEquivalent_le.{u, v, w} K M φ₀
      hZ hZ'
  intro D hD
  refine .of_eLpNorm two_ne_zero ENNReal.ofNat_ne_top ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (.of_forall fun _ ↦ zero_le) (hφ.mono fun i hi ↦
      hC _ _ _ _ _ _ (hS i) (hX i) (hM i) hi _ (hz i) _ 1 zero_le_one (hD i))
  rw [← ENNReal.ofReal_zero]
  refine ENNReal.tendsto_ofReal (Tendsto.div_atTop tendsto_const_nhds ?_)
  exact Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)

end Families

end RandomMatrix

end

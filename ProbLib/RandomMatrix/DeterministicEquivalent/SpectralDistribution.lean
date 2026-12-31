/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ProbLib.Probability.WeaklyAsymptotic.Basic
public import ProbLib.QVE.MarchenkoPastur
public import ProbLib.RandomMatrix.DeterministicEquivalent.SampleCovariance

import Architect
import Mathlib.MeasureTheory.Measure.Portmanteau
import ProbLib.Analysis.Stieltjes.Convergence
import ProbLib.Analysis.Stieltjes.Square
import ProbLib.LinearAlgebra.Resolvent.PosSemidef
import ProbLib.Probability.WeaklyAsymptotic.Stieltjes
import ProbLib.QVE.MarchenkoPasturDensity

/-!
# The spectral distribution of sample covariance matrices

The normalized trace of the deterministic equivalent of a sample covariance matrix is the Stieltjes
transform of the generalized Marchenko–Pastur law with the ratio `p / N` of the dimensions and the
spectral distribution of the population covariance matrix. This gives the global law. The first
version compares the spectral distribution of the sample with a law that changes with the dimensions
and needs no convergence of the parameters. If the ratio and the population spectrum converge, the
spectral distribution converges in probability.

## Main statements

* `RandomMatrix.trace_sampleCovarianceResolventEquivalent`: the trace of the deterministic
  equivalent.
* `RandomMatrix.weaklyAsymptoticInProb_sampleCovariance`: the global law without limits.
* `RandomMatrix.weaklyAsymptoticInProb_sampleCovariance_marchenkoPasturLaw`: the limit of the
  spectral distribution.
* `RandomMatrix.weaklyAsymptoticInProb_marchenkoPastur`: the **Marchenko–Pastur law** for
  independent entries, with its density and its atom at zero.

## References

* [Z. Bai, J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*]
  [bai_silverstein2010], chapters 3 and 4

## Tags

sample covariance matrix, Marchenko–Pastur law, empirical spectral distribution, global law
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory QVE Set Topology
open scoped ComplexOrder NNReal Matrix.Norms.L2Operator

universe u v w

namespace RandomMatrix

/-- The normalized trace of the deterministic equivalent is the Stieltjes transform of the
generalized Marchenko–Pastur law. -/
@[blueprint "lem:sample-covariance-resolvent-equivalent-trace"
  (title := /-- Trace of the equivalent -/)
  (statement := /-- Let $\Sigma$ be a positive semidefinite $p\times p$ matrix with empirical spectral measure $H$, and $z\notin[0,\infty)$. Then $p^{-1}\operatorname{tr}\bar G(z)$, \cref{def:sample-covariance-resolvent-equivalent}, is the Stieltjes transform at $z$ of the law of \cref{def:marchenko-pastur} with ratio $p/N$ and population measure $H$. -/)
  (proof := /-- \Cref{lem:trace-inv-one-add,thm:mp-transform,prop:empirical-integral}. -/)
  (latexEnv := "lemma")]
theorem trace_sampleCovarianceResolventEquivalent {n : Type*} [Fintype n] [DecidableEq n]
    {Sig : Matrix n n ℂ} (hS : Sig.PosSemidef) (N : ℕ) {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    (Fintype.card n : ℂ)⁻¹ * (sampleCovarianceResolventEquivalent hS.isHermitian N z).trace =
      resolventTransform (marchenkoPasturLaw (Fintype.card n / N)
        hS.isHermitian.empiricalSpectralMeasure) z := by
  rw [resolventTransform_marchenkoPasturLaw (empiricalSpectralMeasure_compl_Icc hS le_rfl) hz]
  obtain ⟨w, hw, rfl, -⟩ := Complex.exists_sq_eq_of_neg_mem_slitPlane hz
  have h := hS.isHermitian.trace_inv_one_add_smul (hS.one_add_eigenvalues_mul_ne_zero hw
    (im_mul_companionTransform_pos hS.isHermitian N hw).le)
  rw [sampleCovarianceResolventEquivalent, trace_smul, h,
    hS.isHermitian.integral_empiricalSpectralMeasure fun t : ℝ ↦
      (-w ^ 2 * (1 + t * resolventTransform (companionLaw (Fintype.card n / N)
        hS.isHermitian.empiricalSpectralMeasure) (w ^ 2)))⁻¹]
  simp only [Complex.real_smul, smul_eq_mul, mul_inv, Finset.mul_sum, companionTransform]
  push_cast
  rfl

private theorem isTightMeasureSet_range_of_compl_Icc {ι : Type*} {ν : ι → Measure ℝ} {b : ℝ}
    (h : ∀ i, ν i (Icc 0 b)ᶜ = 0) : IsTightMeasureSet (range ν) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  exact fun ε _ ↦ ⟨Icc 0 b, isCompact_Icc, by rintro _ ⟨i, rfl⟩; simp [h i]⟩

private theorem compl_Icc_eq_zero_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {Hs : ι → ProbabilityMeasure ℝ} {H : ProbabilityMeasure ℝ} (h : Tendsto Hs l (𝓝 H)) {M : ℝ}
    (hHs : ∀ i, (Hs i : Measure ℝ) (Icc 0 M)ᶜ = 0) : (H : Measure ℝ) (Icc 0 M)ᶜ = 0 := by
  have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h
    (G := (Icc 0 M)ᶜ) isClosed_Icc.isOpen_compl
  simpa [hHs] using h1

section Families

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type u} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} {m : ι → Type v} {n : ι → Type w} [∀ i, Fintype (m i)]
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
  {X : ∀ i, Ω i → Matrix (m i) (n i) ℂ} {Sig : ∀ i, Matrix (n i) (n i) ℂ} {K M φ₀ : ℝ}

/-- Pointwise convergence of the transforms. -/
private theorem vanishInProb_resolventTransform_sub (hS : ∀ i, (Sig i).PosSemidef)
    (hX : ∀ i, IsSampleMatrix (X i) (Sig i) K (P i)) (hM : ∀ i, ‖Sig i‖ ≤ M)
    (hφ : ∀ᶠ i in l, (Fintype.card (n i) : ℝ) ≤ φ₀ * Fintype.card (m i))
    (hm : Tendsto (fun i ↦ Fintype.card (m i)) l atTop) {z : ℂ} (hz : 0 < z.im) :
    VanishInProb P l fun i ω ↦
      resolventTransform
        (posSemidef_sampleCovariance (X i ω)).isHermitian.empiricalSpectralMeasure z -
      resolventTransform (marchenkoPasturLaw (Fintype.card (n i) / Fintype.card (m i))
        (hS i).isHermitian.empiricalSpectralMeasure) z := by
  have hz' : -z ∈ Complex.slitPlane := .inr (by simpa using hz.ne')
  have h := (asymptoticallyEquivalentInProb_greenFunction_sampleCovariance hS hX hM hφ hm
    isCompact_singleton (Z := {z}) (by simpa using hz') (z := fun _ ↦ z)
    fun _ ↦ rfl).normalizedTrace (M := fun _ ↦ 1) (K := 1) fun _ ↦ (CStarRing.norm_one).le
  refine h.mono (.of_forall fun i ↦ .of_forall fun ω ↦ le_of_eq ?_)
  rw [← trace_sampleCovarianceResolventEquivalent (hS i) _ hz',
    ← greenTrace_eq_resolventTransform _ hz.ne', greenTrace, Matrix.one_mul, trace_sub, mul_sub]

/-- **Global law for sample covariance matrices.** The spectral distribution of the sample is close
to the generalized Marchenko–Pastur law with the parameters of the given dimension. Neither the
ratio of the dimensions nor the population spectrum has to converge. -/
@[blueprint "thm:covariance-global-law"
  (title := /-- Global law without limits -/)
  (statement := /-- Let $X_i$ be data matrices with $N_i$ rows of length $p_i\ge1$, second moment matrices $\Sigma_i\ge0$, $\|\Sigma_i\|\le M$, and a common constant, \cref{def:sample-matrix}. Let $N_i\to\infty$ and $p_i\le\varphi_0N_i$. Then the empirical spectral measure of $N_i^{-1}X_i^*X_i$ and the law of \cref{def:marchenko-pastur} with ratio $p_i/N_i$ and the empirical spectral measure of $\Sigma_i$ are weakly asymptotic in probability, \cref{def:weakly-asymptotic}. -/)
  (proof := /-- By \cref{thm:sample-covariance-resolvent-equivalent,thm:asymptotic-equivalent-trace,lem:sample-covariance-resolvent-equivalent-trace} the difference of the Stieltjes transforms tends to zero in probability at every $z$ with $\operatorname{Im}z>0$. The deterministic laws have a common compact support, \cref{prop:mp-support}, so that \cref{thm:random-measure-probability} applies. -/)
  (latexEnv := "theorem")]
theorem weaklyAsymptoticInProb_sampleCovariance (hS : ∀ i, (Sig i).PosSemidef)
    (hX : ∀ i, IsSampleMatrix (X i) (Sig i) K (P i)) (hM : ∀ i, ‖Sig i‖ ≤ M)
    (hφ : ∀ i, (Fintype.card (n i) : ℝ) ≤ φ₀ * Fintype.card (m i))
    (hm : Tendsto (fun i ↦ Fintype.card (m i)) l atTop) :
    WeaklyAsymptoticInProb P l
      (fun i ω ↦ (posSemidef_sampleCovariance (X i ω)).isHermitian.empiricalSpectralMeasure)
      fun i _ ↦ marchenkoPasturLaw (Fintype.card (n i) / Fintype.card (m i))
        (hS i).isHermitian.empiricalSpectralMeasure := by
  refine weaklyAsymptoticInProb_of_resolventTransform ?_ (z₀ := Complex.I)
    (D := {z | 0 < z.im}) (by simp) ?_ fun z hz ↦
      vanishInProb_resolventTransform_sub hS hX hM (.of_forall hφ) hm hz
  · have hM0 (i : ι) : 0 ≤ M := (norm_nonneg _).trans (hM i)
    refine isTightMeasureSet_range_of_compl_Icc (b := 4 * (M * max 1 φ₀)) fun i ↦ ?_
    refine measure_mono_null (compl_subset_compl.2 (Icc_subset_Icc_right ?_))
      (marchenkoPasturLaw_compl_Icc (hM0 i) (empiricalSpectralMeasure_compl_Icc (hS i) (hM i)))
    rw [probReal_univ, mul_one]
    have := hM0 i
    have hn : (0 : ℝ) < Fintype.card (n i) := by exact_mod_cast Fintype.card_pos
    have hmi : (0 : ℝ) < Fintype.card (m i) := by
      refine (Nat.cast_nonneg _).lt_of_ne fun h0 ↦ ?_
      have := hφ i
      rw [← h0, mul_zero] at this
      exact this.not_gt hn
    have h1 : ((Fintype.card (n i) / Fintype.card (m i) : ℝ≥0) : ℝ) ≤ φ₀ := by
      push_cast
      exact (div_le_iff₀ hmi).2 (hφ i)
    gcongr
  · exact Complex.accPt_I_setOf_im_pos

/-- **Limit of the spectral distribution of sample covariance matrices.** If `p / N → φ` and the
spectral distribution of the population covariance matrix converges weakly to `H`, then the spectral
distribution of the sample converges weakly in probability to the generalized Marchenko–Pastur
law. -/
@[blueprint "thm:covariance-limit-law"
  (title := /-- Limit of the spectral distribution -/)
  (statement := /-- Let $X_i$ be data matrices with $N_i\to\infty$ rows of length $p_i\ge1$, second moment matrices $\Sigma_i\ge0$, $\|\Sigma_i\|\le M$, and a common constant, \cref{def:sample-matrix}. If $p_i/N_i\to\varphi$ and the empirical spectral measures of $\Sigma_i$ converge weakly to a probability measure $H$, then the empirical spectral measures of $N_i^{-1}X_i^*X_i$ converge weakly in probability to the law of \cref{def:marchenko-pastur} with ratio $\varphi$ and population measure $H$. -/)
  (proof := /-- The transforms converge in probability to those of the laws with parameters $(p_i/N_i,\Sigma_i)$, \cref{thm:sample-covariance-resolvent-equivalent,lem:sample-covariance-resolvent-equivalent-trace}, and these converge by \cref{thm:mp-continuous}. Apply \cref{thm:random-measure-probability}. -/)
  (latexEnv := "theorem")]
theorem weaklyAsymptoticInProb_sampleCovariance_marchenkoPasturLaw
    (hS : ∀ i, (Sig i).PosSemidef)
    (hX : ∀ i, IsSampleMatrix (X i) (Sig i) K (P i)) (hM : ∀ i, ‖Sig i‖ ≤ M)
    (hm : Tendsto (fun i ↦ Fintype.card (m i)) l atTop) {φ : ℝ≥0}
    (hφ : Tendsto (fun i ↦ (Fintype.card (n i) / Fintype.card (m i) : ℝ≥0)) l (𝓝 φ))
    {H : ProbabilityMeasure ℝ}
    (hH : Tendsto (β := ProbabilityMeasure ℝ)
      (fun i ↦ ⟨(hS i).isHermitian.empiricalSpectralMeasure, inferInstance⟩) l (𝓝 H)) :
    WeaklyAsymptoticInProb P l
      (fun i ω ↦ (posSemidef_sampleCovariance (X i ω)).isHermitian.empiricalSpectralMeasure)
      fun _ _ ↦ marchenkoPasturLaw φ H := by
  rcases l.eq_or_neBot with rfl | hl
  · exact fun f ε hε ↦ tendsto_bot
  have (i : ι) : IsProbabilityMeasure (P i) := (hX i).iIndepFun.isProbabilityMeasure
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM i₀)
  have hHs (i : ι) := empiricalSpectralMeasure_compl_Icc (hS i) (hM i)
  refine weaklyAsymptoticInProb_of_resolventTransform (ν := fun _ ↦ marchenkoPasturLaw φ H)
    (isTightMeasureSet_range_of_compl_Icc fun _ ↦
      marchenkoPasturLaw_compl_Icc hM0 (compl_Icc_eq_zero_of_tendsto hH hHs)) (z₀ := Complex.I)
    (D := {z | 0 < z.im}) (by simp) Complex.accPt_I_setOf_im_pos fun z hz ↦ ?_
  have hφ' : ∀ᶠ i in l, (Fintype.card (n i) : ℝ) ≤ (φ + 1) * Fintype.card (m i) := by
    filter_upwards [hφ.eventually_le_const (lt_add_one φ), hm.eventually_gt_atTop 0] with i hi hi'
    have h1 : (0 : ℝ≥0) < Fintype.card (m i) := by exact_mod_cast hi'
    exact_mod_cast (div_le_iff₀ h1).1 hi
  have h1 := tendsto_resolventTransform_marchenkoPasturLaw hφ hH hM0 hHs
    (compl_Icc_eq_zero_of_tendsto hH hHs) (z := z) (.inr (by simpa using ne_of_gt hz))
  have h2 := (vanishInProb_const_iff (P := P)).2
    (tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_sub_nhds_zero_iff.2 h1))
  simpa using (vanishInProb_resolventTransform_sub hS hX hM hφ' hm hz).add h2

end Families

section Identity

private theorem empiricalSpectralMeasure_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (h : (1 : Matrix n n ℂ).IsHermitian) : h.empiricalSpectralMeasure = Measure.dirac 1 := by
  have h1 : ∀ᵐ x ∂h.empiricalSpectralMeasure, x ∈ ({1} : Set ℝ) := by
    refine h.ae_empiricalSpectralMeasure_iff.2 fun i ↦ ?_
    simpa using h.eigenvalues_mem_spectrum_real i
  rw [← Measure.restrict_eq_self_of_ae_mem h1, Measure.restrict_singleton,
    (prob_compl_eq_zero_iff (measurableSet_singleton 1)).1 h1, one_smul]

/-- **The Marchenko–Pastur law.** The entries of `Z i` are independent with mean zero, variance one
and bounded fourth moments. They need not be identically distributed. The square root in the density
is `0` outside the interval between `(1 - √φ)²` and `(1 + √φ)²`, by the convention for square roots
of negative numbers, and the atom at `0` is present only if `φ > 1`. -/
@[blueprint "thm:marchenko-pastur"
  (title := /-- The Marchenko--Pastur law -/)
  (statement := /-- Let $Z_i$ be random $N_i\times p_i$ matrices with independent entries of mean zero and variance one that are bounded in $L^4$ uniformly in $i$. Let $N_i\to\infty$ and $p_i/N_i\to\varphi>0$, and let $a=(1-\sqrt\varphi)^2$, $b=(1+\sqrt\varphi)^2$. Then the empirical spectral measures of $N_i^{-1}Z_i^*Z_i$ converge weakly in probability to \[\max(0,1-1/\varphi)\,\delta_0(dx)+\frac{\sqrt{(b-x)(x-a)}}{2\pi\varphi x}\,\mathbf 1_{[a,b]}(x)\,dx.\] -/)
  (proof := /-- The matrix $Z_i$ is a data matrix with second moment matrix $1$, \cref{thm:sample-matrix-linear}. Apply \cref{thm:covariance-limit-law} with $H=\delta_1$, and \cref{thm:mp-density}. -/)
  (latexEnv := "theorem")]
theorem weaklyAsymptoticInProb_marchenkoPastur {ι : Type*} {l : Filter ι} {Ω : ι → Type u}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} {m : ι → Type v} {n : ι → Type w}
    [∀ i, Fintype (m i)] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Nonempty (n i)]
    {Z : ∀ i, Ω i → Matrix (m i) (n i) ℂ} {K : ℝ}
    (hZm : ∀ i j k, Measurable fun ω ↦ Z i ω j k)
    (hZ : ∀ i, iIndepFun (fun (p : m i × n i) ω ↦ Z i ω p.1 p.2) (P i))
    (h0 : ∀ i j k, ∫ ω, Z i ω j k ∂P i = 0) (h1 : ∀ i j k, ∫ ω, ‖Z i ω j k‖ ^ 2 ∂P i = 1)
    (h4 : ∀ i j k, eLpNorm (fun ω ↦ Z i ω j k) 4 (P i) ≤ ENNReal.ofReal K)
    (hm : Tendsto (fun i ↦ Fintype.card (m i)) l atTop) {φ : ℝ≥0} (hφ0 : φ ≠ 0)
    (hφ : Tendsto (fun i ↦ (Fintype.card (n i) / Fintype.card (m i) : ℝ≥0)) l (𝓝 φ)) :
    WeaklyAsymptoticInProb P l
      (fun i ω ↦ (posSemidef_sampleCovariance (Z i ω)).isHermitian.empiricalSpectralMeasure)
      fun _ _ ↦ ENNReal.ofReal (1 - (φ : ℝ)⁻¹) • Measure.dirac 0 +
        volume.withDensity fun x ↦ ENNReal.ofReal
          (√(((1 + √φ) ^ 2 - x) * (x - (1 - √φ) ^ 2)) / (2 * Real.pi * φ * x)) := by
  have hX (i) : IsSampleMatrix (Z i) 1 (96 * K ^ 2) (P i) := by
    have h := isSampleMatrix_mul (hZm i) (hZ i) (h0 i) (h1 i) (h4 i)
      (1 : Matrix (n i) (n i) ℂ)
    simpa [CStarRing.norm_one] using h
  have h := weaklyAsymptoticInProb_sampleCovariance_marchenkoPasturLaw (M := 1)
    (fun _ ↦ PosSemidef.one) hX (fun _ ↦ CStarRing.norm_one.le) hm hφ
    (H := ⟨Measure.dirac 1, inferInstance⟩)
    (by simp_rw [empiricalSpectralMeasure_one]; exact tendsto_const_nhds)
  simpa only [ProbabilityMeasure.coe_mk, marchenkoPasturLaw_dirac_one hφ0] using h

end Identity

end RandomMatrix

end

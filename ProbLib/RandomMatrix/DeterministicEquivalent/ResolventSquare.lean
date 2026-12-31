/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.DeterministicEquivalent.SampleCovariance

import Architect
import ProbLib.Analysis.Stieltjes.Square
import ProbLib.LinearAlgebra.Resolvent.Basic
import ProbLib.LinearAlgebra.Resolvent.PosSemidef
import ProbLib.RandomMatrix.DeterministicEquivalent.Calculus

/-!
# The square of the resolvent of a sample covariance matrix

Let `G(z) = (S - z)⁻¹` be the resolvent of a sample covariance matrix. Then `G(z)²` is the
derivative of `G` in `z`. Equivalences of holomorphic families can be differentiated,
`RandomMatrix.AsymptoticallyEquivalentInProb.deriv`, so that the deterministic equivalent of `G(z)²`
is the derivative of the deterministic equivalent of `G(z)`, for every `z` outside `[0, ∞)`. It is
not the square of the equivalent of `G(z)`. For `z = -λ` and with a matrix `M` between the factors
see `RandomMatrix.asymptoticallyEquivalentInProb_inv_mul_mul_inv`, which has an explicit formula.

## Main statements

* `RandomMatrix.differentiableAt_sampleCovarianceResolventEquivalent`: the equivalent is
  holomorphic.
* `RandomMatrix.asymptoticallyEquivalentInProb_greenFunction_mul_self_sampleCovariance`: the
  equivalent of `G(z)²`.

## Tags

deterministic equivalent, resolvent, sample covariance matrix, derivative
-/

public section

open Filter Matrix MeasureTheory QVE Topology
open scoped ComplexOrder NNReal Matrix.Norms.L2Operator

universe u v w

namespace RandomMatrix

section Differentiability

variable {n : Type*} [Fintype n] [DecidableEq n] {Sig : Matrix n n ℂ}

/-- The companion transform is holomorphic off the nonnegative real axis. -/
@[blueprint "lem:companion-transform-holomorphic"
  (title := /-- Holomorphy of the companion transform -/)
  (statement := /-- For positive semidefinite $\Sigma$, the transform of \cref{def:companion-transform} is complex differentiable outside $[0,\infty)$. -/)
  (proof := /-- By \cref{prop:companion-support} the companion measure is supported on the nonnegative axis. Differentiate its Stieltjes transform off the support. -/)
  (latexEnv := "lemma")]
private theorem differentiableAt_companionTransform (hS : Sig.PosSemidef) (N : ℕ) {z : ℂ}
    (hz : -z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (companionTransform hS.isHermitian N) z := by
  obtain ⟨w, hw, rfl, -⟩ := Complex.exists_sq_eq_of_neg_mem_slitPlane hz
  refine (hasDerivAt_resolventTransform _ ?_).differentiableAt
  rintro ⟨x, hx, hxz⟩
  have h1 := companionLaw_compl_Icc (φ := Fintype.card n / N) (norm_nonneg Sig)
    (empiricalSpectralMeasure_compl_Icc hS le_rfl)
  have hx0 : 0 ≤ x := by
    by_contra hc
    exact ((Measure.mem_support_iff_forall x).1 hx _
      (isClosed_Icc.isOpen_compl.mem_nhds fun h ↦ hc h.1)).ne' h1
  have h2 := Complex.sq_im_le_norm_ofReal_sub_sq w hx0
  rw [show ((x : ℝ) : ℂ) = w ^ 2 from hxz, sub_self, norm_zero] at h2
  nlinarith

/-- The deterministic equivalent of the resolvent is holomorphic outside `[0, ∞)`. -/
@[blueprint "lem:sample-covariance-resolvent-equivalent-holomorphic"
  (title := /-- The equivalent is holomorphic -/)
  (statement := /-- For positive semidefinite $\Sigma$ the matrix $\bar G(z)$ of \cref{def:sample-covariance-resolvent-equivalent} is a holomorphic function of $z\in\mathbb C\setminus[0,\infty)$. -/)
  (proof := /-- The companion transform is holomorphic by \cref{lem:companion-transform-holomorphic}, and $1+m(z)\Sigma$ is invertible by \cref{lem:one-add-unit,lem:psd-one-add-ne-zero,lem:companion-transform-im}. -/)
  (latexEnv := "lemma")]
theorem differentiableAt_sampleCovarianceResolventEquivalent (hS : Sig.PosSemidef) (N : ℕ) {z : ℂ}
    (hz : -z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (sampleCovarianceResolventEquivalent hS.isHermitian N) z := by
  have hz0 : -z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hm := differentiableAt_companionTransform hS N hz
  have hu : IsUnit (1 + companionTransform hS.isHermitian N z • Sig) := by
    obtain ⟨w, hw, rfl, -⟩ := Complex.exists_sq_eq_of_neg_mem_slitPlane hz
    exact hS.isHermitian.isUnit_one_add_smul (hS.one_add_eigenvalues_mul_ne_zero hw
      (im_mul_companionTransform_pos hS.isHermitian N hw).le)
  have h3 : DifferentiableAt ℂ
      (fun y ↦ (1 + companionTransform hS.isHermitian N y • Sig)⁻¹) z := by
    simp_rw [nonsing_inv_eq_ringInverse]
    have h4 : DifferentiableAt ℂ Ring.inverse
        (1 + companionTransform hS.isHermitian N z • Sig) := by
      obtain ⟨U, hU⟩ := hu
      rw [← hU]
      exact differentiableAt_inverse U.isUnit
    exact h4.comp z ((hm.smul_const Sig).const_add 1)
  exact (differentiableAt_id.neg.inv hz0).smul h3

end Differentiability

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type u} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} {m : ι → Type v} {n : ι → Type w} [∀ i, Fintype (m i)]
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {X : ∀ i, Ω i → Matrix (m i) (n i) ℂ}
  {Sig : ∀ i, Matrix (n i) (n i) ℂ} {K M φ₀ : ℝ}

/-- **Deterministic equivalent of the square of the resolvent.** -/
@[blueprint "thm:resolvent-square-equivalent"
  (title := /-- The square of the resolvent -/)
  (statement := /-- Let $X_i$ be data matrices with $N_i\to\infty$ rows of length $p_i\le\varphi_0N_i$, second moment matrices $\Sigma_i\ge0$ with $\|\Sigma_i\|\le M$ and a common constant, \cref{def:sample-matrix}. Let $S_i=N_i^{-1}X_i^*X_i$ and $z\in\mathbb C\setminus[0,\infty)$. Then $(S-z)^{-2}\asymp\bar G'(z)$ in the sense of \cref{def:asymptotic-equivalent}, with the derivative of the matrix $\bar G(z)$ of \cref{def:sample-covariance-resolvent-equivalent}. -/)
  (proof := /-- By \cref{lem:green-deriv-matrix-valued} $(S-z)^{-2}$ is the derivative of $(S-z)^{-1}$. Apply \cref{thm:asymptotic-equivalent-derivative} on a disc around $z$, with \cref{thm:sample-covariance-resolvent-equivalent}. The functions are holomorphic by \cref{lem:sample-covariance-resolvent-equivalent-holomorphic} and bounded by \cref{prop:psd-green-norm,lem:sample-covariance-resolvent-equivalent-norm}. -/)
  (latexEnv := "theorem")]
theorem asymptoticallyEquivalentInProb_greenFunction_mul_self_sampleCovariance
    (hS : ∀ i, (Sig i).PosSemidef) (hX : ∀ i, IsSampleMatrix (X i) (Sig i) K (P i))
    (hM : ∀ i, ‖Sig i‖ ≤ M) (hφ : ∀ᶠ i in l, (Fintype.card (n i) : ℝ) ≤ φ₀ * Fintype.card (m i))
    (hm : Tendsto (fun i ↦ Fintype.card (m i)) l atTop) {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    AsymptoticallyEquivalentInProb P l (fun i ω ↦ greenFunction (sampleCovariance (X i ω)) z *
        greenFunction (sampleCovariance (X i ω)) z)
      fun i _ ↦
        deriv (sampleCovarianceResolventEquivalent (hS i).isHermitian (Fintype.card (m i))) z := by
  have hopen : IsOpen {y : ℂ | -y ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage continuous_neg
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hz)
  obtain ⟨η, hη, R, hR⟩ := Complex.exists_forall_exists_sq_eq (isCompact_closedBall z r) hrs
  have hun (i ω) (y : ℂ) (hy : -y ∈ Complex.slitPlane) :
      IsUnit (sampleCovariance (X i ω) - y • (1 : Matrix (n i) (n i) ℂ)) := by
    obtain ⟨w, hw, rfl, -⟩ := Complex.exists_sq_eq_of_neg_mem_slitPlane hy
    exact (posSemidef_sampleCovariance _).isUnit_sub_sq_smul_one hw
  have h := AsymptoticallyEquivalentInProb.deriv (P := P) (l := l)
    (A := fun i ω ↦ greenFunction (sampleCovariance (X i ω)))
    (B := fun i _ ↦ sampleCovarianceResolventEquivalent (hS i).isHermitian (Fintype.card (m i)))
    (K := (η ^ 2)⁻¹) hr
    (fun y hy ↦ asymptoticallyEquivalentInProb_greenFunction_sampleCovariance hS hX hM hφ hm
      (isCompact_closedBall z r) hrs fun _ ↦ Metric.ball_subset_closedBall hy)
    (fun i ω y hy ↦ (hasDerivAt_greenFunction
      (hun i ω y (hrs (Metric.ball_subset_closedBall hy)))).differentiableAt.differentiableWithinAt)
    (fun i ω y hy ↦ (differentiableAt_sampleCovarianceResolventEquivalent (hS i) _
      (hrs (Metric.ball_subset_closedBall hy))).differentiableWithinAt)
    (fun i ω y hy ↦ by
      obtain ⟨w, hw, -, rfl⟩ := hR y (Metric.ball_subset_closedBall hy)
      exact ((posSemidef_sampleCovariance _).norm_greenFunction_sq_le (hη.trans_le hw)).trans
        (by gcongr))
    (fun i ω y hy ↦ by
      obtain ⟨w, hw, -, rfl⟩ := hR y (Metric.ball_subset_closedBall hy)
      exact (norm_sampleCovarianceResolventEquivalent_le (hS i) _ (hη.trans_le hw)).trans
        (by gcongr))
  simpa only [(hasDerivAt_greenFunction (hun _ _ z hz)).deriv] using h

end RandomMatrix

end

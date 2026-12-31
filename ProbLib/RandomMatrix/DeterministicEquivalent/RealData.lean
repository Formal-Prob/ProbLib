/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.ToComplex
public import ProbLib.RandomMatrix.DeterministicEquivalent.Basic
public import ProbLib.RandomMatrix.Model.Covariance

import Architect
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import ProbLib.RandomMatrix.Model.CovarianceRow

/-!
# Deterministic equivalents for real data

The proofs of deterministic equivalents for sample covariance matrices use complex spectral
parameters. A real data matrix is also a complex data matrix, and an equivalence of the complex
matrices is an equivalence of the real ones. In this way the theorems for complex data give theorems
for real data. As in `RCLike.toComplex`, both cases are treated at once.

## Main statements

* `RandomMatrix.IsSampleMatrix.map_toComplex`: real data matrices as complex data matrices.
* `RandomMatrix.AsymptoticallyEquivalentInProb.of_map_toComplex`: transfer of an equivalence.

## Tags

deterministic equivalent, real data, sample covariance matrix
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace RandomMatrix

section Model

variable {Ω m n 𝕜 : Type*} [MeasurableSpace Ω] [Fintype n] [RCLike 𝕜] {P : Measure Ω}
  {X : Ω → Matrix m n 𝕜} {Sig : Matrix n n 𝕜} {K : ℝ}

omit [Fintype n] in
/-- The sample covariance matrix of the complex data matrix. -/
@[blueprint "lem:sample-covariance-complex"
  (title := /-- Sample covariance matrix of the complex data -/)
  (statement := /-- Let $\iota$ be the embedding of $\mathbb K\in\{\mathbb R,\mathbb C\}$ into $\mathbb C$, \cref{def:to-complex}. For a data matrix $X$ the sample covariance matrix, \cref{def:sample-covariance}, of $\iota(X)$ is $\iota$ applied to that of $X$. -/)
  (proof := /-- The embedding is a ring homomorphism that commutes with conjugation. Compare the entries. -/)
  (latexEnv := "lemma")]
theorem sampleCovariance_map_toComplex [Fintype m] (X : Matrix m n 𝕜) :
    sampleCovariance (X.map (RCLike.toComplex 𝕜)) =
      (sampleCovariance X).map (RCLike.toComplex 𝕜) := by
  ext i j
  simp [sampleCovariance, Matrix.mul_apply]

/-- A quadratic form with a complex matrix splits into two forms with matrices over `𝕜`. -/
private theorem quadForm_map_toComplex (A : Matrix n n ℂ) (Sig : Matrix n n 𝕜) (x : n → 𝕜) :
    (RCLike.toComplex 𝕜 ∘ x) ⬝ᵥ A *ᵥ star (RCLike.toComplex 𝕜 ∘ x) -
        (A * Sig.map (RCLike.toComplex 𝕜)).trace =
      RCLike.toComplex 𝕜 (x ⬝ᵥ A.map (fun z ↦ (z.re : 𝕜)) *ᵥ star x -
          (A.map (fun z ↦ (z.re : 𝕜)) * Sig).trace) +
        Complex.I * RCLike.toComplex 𝕜 (x ⬝ᵥ A.map (fun z ↦ (z.im : 𝕜)) *ᵥ star x -
          (A.map (fun z ↦ (z.im : 𝕜)) * Sig).trace) := by
  have h (a : ℂ) (c : ℂ) : a * c = a.re * c + Complex.I * (a.im * c) := by
    nth_rw 1 [← Complex.re_add_im a]
    ring
  have h1 (y : n → ℂ) : A *ᵥ y = (fun j ↦ ∑ k, (A j k).re * y k) +
      Complex.I • fun j ↦ ∑ k, (A j k).im * y k := by
    ext j
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ h _ _
  have h2 : (A * Sig.map (RCLike.toComplex 𝕜)).trace =
      ∑ j, ∑ k, ((A j k).re : ℂ) * RCLike.toComplex 𝕜 (Sig k j) +
        Complex.I * ∑ j, ∑ k, ((A j k).im : ℂ) * RCLike.toComplex 𝕜 (Sig k j) := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ h _ _
  rw [h1, h2, dotProduct_add, dotProduct_smul, smul_eq_mul, map_sub, map_sub]
  simp only [dotProduct, mulVec, Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.map_apply,
    map_sum, map_mul, RCLike.toComplex_ofReal, Function.comp_apply, Pi.star_apply, RCLike.star_def,
    RCLike.toComplex_conj]
  ring

private theorem eLpNorm_toComplex_le {f : Ω → 𝕜} (hf : Measurable f) :
    eLpNorm (fun ω ↦ RCLike.toComplex 𝕜 (f ω)) 2 P ≤ eLpNorm f 2 P :=
  eLpNorm_mono_ae (RCLike.continuous_toComplex.measurable.comp hf).aestronglyMeasurable
    (.of_forall fun ω ↦ (RCLike.norm_toComplex (f ω)).le)

/-- **Real data as complex data.** The constant grows by a factor `2`, because a complex quadratic
form consists of two real ones. -/
@[blueprint "prop:sample-matrix-to-complex"
  (title := /-- Real data as complex data -/)
  (statement := /-- Let $X$ be a data matrix over $\mathbb K\in\{\mathbb R,\mathbb C\}$ with second moment matrix $\Sigma$ and constant $K\ge0$, \cref{def:sample-matrix}. With $\iota$ from \cref{def:to-complex}, $\iota(X)$ is a complex data matrix with second moment matrix $\iota(\Sigma)$ and constant $2K$. -/)
  (proof := /-- Split the matrix of a quadratic form into its real and its imaginary part. -/)
  (latexEnv := "proposition")]
theorem IsSampleMatrix.map_toComplex (h : IsSampleMatrix X Sig K P) (hK : 0 ≤ K) :
    IsSampleMatrix (fun ω ↦ (X ω).map (RCLike.toComplex 𝕜)) (Sig.map (RCLike.toComplex 𝕜)) (2 * K)
      P := by
  have hφ : Measurable (RCLike.toComplex 𝕜) := RCLike.continuous_toComplex.measurable
  refine ⟨fun i j ↦ hφ.comp (h.measurable i j), ?_, fun i j k ↦ ?_, fun i A ↦ ?_⟩
  · exact h.iIndepFun.comp (fun _ x ↦ RCLike.toComplex 𝕜 ∘ x) fun _ ↦
      measurable_pi_iff.2 fun j ↦ hφ.comp (measurable_pi_apply j)
  · simp only [Matrix.map_apply, ← RCLike.toComplex_conj, ← map_mul]
    rw [← h.integral_mul i j k]
    exact ((RCLike.toComplex 𝕜).toAddMonoidHom.toRealLinearMap
      RCLike.continuous_toComplex).integral_comp_comm (h.integrable_conj_mul i k j)
  · have hle (B : Matrix n n 𝕜) (hB : ∀ j k, ‖B j k‖ ≤ ‖A j k‖) :
        eLpNorm (fun ω ↦ RCLike.toComplex 𝕜 (X ω i ⬝ᵥ B *ᵥ star (X ω i) - (B * Sig).trace)) 2 P ≤
          ENNReal.ofReal (K * √(∑ j, ∑ k, ‖A j k‖ ^ 2)) := by
      have h0 := (measurable_quadForm (A := fun _ ↦ B) measurable_const
        (measurable_pi_iff.2 (h.measurable i))).sub_const (B * Sig).trace
      refine (eLpNorm_toComplex_le h0).trans ((h.eLpNorm_quadratic_le i B).trans ?_)
      gcongr with j _ k _
      exact hB j k
    have h1 (ω : Ω) := quadForm_map_toComplex A Sig (X ω i)
    refine (eLpNorm_congr_ae (.of_forall h1)).trans_le ((eLpNorm_add_le one_le_two).trans ?_)
    have h3 := eLpNorm_const_smul_le (c := Complex.I) (p := 2) (μ := P)
      (f := fun ω ↦ RCLike.toComplex 𝕜 (X ω i ⬝ᵥ A.map (fun z ↦ (z.im : 𝕜)) *ᵥ star (X ω i) -
        (A.map (fun z ↦ (z.im : 𝕜)) * Sig).trace))
    rw [show ‖Complex.I‖ₑ = 1 by rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one],
      one_mul] at h3
    refine (add_le_add (hle _ fun j k ↦ ?_) (h3.trans (hle _ fun j k ↦ ?_))).trans ?_
    · simpa using Complex.abs_re_le_norm (A j k)
    · simpa using Complex.abs_im_le_norm (A j k)
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

end Model

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {l : Filter ι} {m n : ι → Type*} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (n i)] {𝕜 : Type*} [RCLike 𝕜] {A B : ∀ i, Ω i → Matrix (m i) (n i) 𝕜}

/-- **Transfer of an equivalence.** Matrices over `𝕜` are equivalent if they are equivalent as
complex matrices. -/
@[blueprint "prop:asymptotic-equivalent-of-complex"
  (title := /-- Transfer from complex matrices -/)
  (statement := /-- Let $A_i,B_i$ be random matrices over $\mathbb K\in\{\mathbb R,\mathbb C\}$ and $\iota$ as in \cref{def:to-complex}. If $\iota(A)\asymp\iota(B)$, \cref{def:asymptotic-equivalent}, then $A\asymp B$. -/)
  (proof := /-- $\iota(\operatorname{tr}C(A-B))=\operatorname{tr}\iota(C)(\iota(A)-\iota(B))$, and $\iota(C)$ has trace norm at most one by \cref{lem:to-complex-trace-norm}. -/)
  (latexEnv := "proposition")]
theorem AsymptoticallyEquivalentInProb.of_map_toComplex
    (h : AsymptoticallyEquivalentInProb P l (fun i ω ↦ (A i ω).map (RCLike.toComplex 𝕜))
      fun i ω ↦ (B i ω).map (RCLike.toComplex 𝕜)) :
    AsymptoticallyEquivalentInProb P l A B := fun C hC ↦ by
  refine (h _ fun i ↦ (hC i).map_toComplex zero_le_one).mono
    (.of_forall fun i ↦ .of_forall fun ω ↦ le_of_eq ?_)
  rw [← Matrix.map_sub _ (map_sub _), ← Matrix.map_mul, trace_map_toComplex, RCLike.norm_toComplex]

end RandomMatrix

end

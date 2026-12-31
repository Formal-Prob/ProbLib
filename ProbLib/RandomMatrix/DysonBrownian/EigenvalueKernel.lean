/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.SpectrumDiagonal
public import ProbLib.Probability.Gaussian.HermitianOrnsteinUhlenbeck
public import ProbLib.RandomMatrix.Model.GaussianEnsemble

import Architect

/-!
# The eigenvalues of the matrix-valued Brownian motion

The matrix-valued Brownian motion and the matrix-valued Ornstein–Uhlenbeck process have the
semigroups `A ↦ law (A + √t U)` and `A ↦ law (e^{-t/2} A + √(1 - e^{-t}) U)` for a Gaussian
Hermitian matrix `U`. If `U` is a GUE matrix, or a GOE matrix and `A` is real,
then the law of the ordered eigenvalues of `a A + b U` depends on `A` only through the ordered
eigenvalues of `A`. Hence the eigenvalues of these processes are Markov processes themselves. Their
transition kernels are `eigenvalueKernel U P a b`. At time zero the kernel sorts its input in
decreasing order. It acts as the identity on ordered vectors.

## Main definitions

* `RandomMatrix.eigenvalueKernel`: the law of the eigenvalues of `a diag(v) + b U`.

## Main statements

* `RandomMatrix.IsGaussianEnsemble.map_sortedEigenvalues_eq`: the law of the eigenvalues depends only
  on the eigenvalues.
* `RandomMatrix.IsGaussianEnsemble.eigenvalueKernel_comp`: the Chapman–Kolmogorov equation.

## Tags

Dyson Brownian motion, Ornstein–Uhlenbeck, eigenvalues, Markov kernel
-/

@[expose] public section

open Complex Finset Matrix MeasureTheory ProbabilityTheory
open scoped ComplexConjugate NNReal ProbabilityTheory

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace RandomMatrix

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {U : Ω → Matrix n n ℂ} {β : ℝ}

omit [Fintype n] in
/-- The diagonal matrix depends measurably on its entries. -/
@[blueprint "lem:diagonal-measurable"
  (title := /-- Measurability of the diagonal matrix -/)
  (statement := /-- The matrix $\operatorname{diag}(y)$ depends measurably on $y\in\mathbb R^N$. -/)
  (proof := /-- Every entry does. -/)
  (latexEnv := "lemma")]
theorem measurable_diagonal_ofReal :
    Measurable fun y : n → ℝ ↦ (diagonal fun i ↦ (y i : ℂ) : Matrix n n ℂ) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [diagonal_apply]
  split_ifs
  · exact measurable_ofReal.comp (measurable_pi_apply _)
  · exact measurable_const

/-- The matrix `spectrumDiagonal n v` depends measurably on `v`. -/
@[blueprint "lem:diagonal-spectrum-measurable"
  (title := /-- Measurability of the diagonal matrix of a spectrum -/)
  (statement := /-- The matrix of \cref{def:diagonal-spectrum} depends measurably on $v$. -/)
  (proof := /-- \cref{lem:diagonal-measurable}. -/)
  (latexEnv := "lemma")]
theorem measurable_spectrumDiagonal : Measurable (spectrumDiagonal n) :=
  measurable_diagonal_ofReal.comp (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)

/-- **The transition kernel of the eigenvalues**: the law of the ordered eigenvalues of
`a diag(v) + b U`. For `a = 1`, `b = √t` it belongs to the matrix-valued Brownian motion, for
`a = e^{-t/2}`, `b = √(1 - e^{-t})` to the matrix-valued Ornstein–Uhlenbeck process. It is `0` if
the law of `U` is not s-finite. -/
@[blueprint "def:eigenvalue-kernel"
  (title := /-- The transition kernel of the eigenvalues -/)
  (statement := /-- For a random Hermitian matrix $U$ and $a,b\in\mathbb R$ let $\kappa_{a,b}(v,\cdot)$ be the law of the ordered eigenvalues, \cref{def:sorted-eigenvalues}, of $a\operatorname{diag}(v)+bU$, \cref{def:diagonal-spectrum,def:additive-noise-kernel}. -/)]
noncomputable def eigenvalueKernel (U : Ω → Matrix n n ℂ) (P : Measure Ω) (a b : ℝ) :
    Kernel (Fin (Fintype.card n) → ℝ) (Fin (Fintype.card n) → ℝ) :=
  ((additiveNoiseKernel (P.map U) a b).comap _ (measurable_spectrumDiagonal (n := n))).map
    sortedEigenvalues

/-- The kernel at a point. -/
@[blueprint "lem:eigenvalue-kernel-apply"
  (title := /-- The kernel of the eigenvalues at a point -/)
  (statement := /-- If $U$ is measurable, $\kappa_{a,b}(v,\cdot)$ of \cref{def:eigenvalue-kernel} is the law of the ordered eigenvalues of $a\operatorname{diag}(v)+bU$. -/)
  (proof := /-- \cref{lem:additive-noise-kernel-apply}. -/)
  (latexEnv := "lemma")]
theorem eigenvalueKernel_apply (hU : Measurable U) (a b : ℝ) (v : Fin (Fintype.card n) → ℝ) :
    eigenvalueKernel U P a b v =
      P.map fun ω ↦ (a • spectrumDiagonal n v + b • U ω).sortedEigenvalues := by
  rw [eigenvalueKernel, Kernel.map_apply _ measurable_sortedEigenvalues, Kernel.comap_apply,
    additiveNoiseKernel_apply, Measure.map_map (by fun_prop) hU,
    Measure.map_map measurable_sortedEigenvalues (by fun_prop)]
  rfl

/-- The kernel of the eigenvalues is a Markov kernel. -/
@[blueprint "lem:eigenvalue-kernel-markov"
  (title := /-- The kernel is Markov -/)
  (statement := /-- If $U$ is measurable, the kernel of \cref{def:eigenvalue-kernel} is a Markov kernel. -/)
  (proof := /-- \cref{lem:eigenvalue-kernel-apply}. -/)
  (latexEnv := "lemma")]
theorem isMarkovKernel_eigenvalueKernel (hU : Measurable U) (a b : ℝ) :
    IsMarkovKernel (eigenvalueKernel U P a b) := by
  refine ⟨fun v ↦ ?_⟩
  rw [eigenvalueKernel_apply hU]
  infer_instance

namespace IsGaussianEnsemble

omit [IsProbabilityMeasure P] in
/-- Conjugation invariance of the Gaussian ensembles. -/
@[blueprint "lem:gaussian-ensemble-invariance"
  (title := /-- Conjugation invariance -/)
  (statement := /-- Let $U$ be as in \cref{def:gaussian-ensemble-beta} and $V$ unitary, and real if $\beta=1$. Then $VUV^*$ has the same law as $U$. -/)
  (proof := /-- \cref{thm:gue-invariance,thm:goe-invariance}, and the parameters determine the law, \cref{thm:gaussian-hermitian-map-eq}. -/)
  (latexEnv := "lemma")]
theorem map_conj (h : IsGaussianEnsemble U P β) {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ)
    (hVr : β = 1 → ∀ i j, (V i j).im = 0) : P.map (fun ω ↦ V * U ω * Vᴴ) = P.map U := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · set O : Matrix n n ℝ := V.map re
    have hO : O.map ofReal = V := by
      ext i j
      exact Complex.ext rfl (by rw [map_apply, ofReal_im, hVr rfl])
    have hO' : O ∈ orthogonalGroup n ℝ := by
      rw [mem_orthogonalGroup_iff]
      ext i j
      have h₁ := congrArg re (congrFun (congrFun (mem_unitaryGroup_iff.1 hV) i) j)
      rw [star_eq_conjTranspose, ← hO, Matrix.mul_apply, re_sum] at h₁
      rw [Matrix.mul_apply]
      refine Eq.trans (sum_congr rfl fun k _ ↦ ?_) (h₁.trans ?_)
      · simp
      · simp [Matrix.one_apply, apply_ite re]
    have := (h.conj hO').toIsGaussianHermitian.map_eq h.toIsGaussianHermitian
    rwa [hO] at this
  · exact (h.conj hV).toIsGaussianHermitian.map_eq h.toIsGaussianHermitian

/-- **The law of the eigenvalues depends only on the eigenvalues.** Let `A` be Hermitian, and real if
`β = 1`. The law of the ordered eigenvalues of `a A + b U` is the kernel at the ordered eigenvalues of
`A`. -/
@[blueprint "thm:eigenvalue-kernel-intertwining"
  (title := /-- The law of the eigenvalues depends only on the eigenvalues -/)
  (statement := /-- Let $U$ be a GOE matrix ($\beta=1$) or a GUE matrix ($\beta=2$), \cref{def:gaussian-ensemble-beta}, and $A$ Hermitian, and real if $\beta=1$. The law of the ordered eigenvalues of $aA+bU$ is $\kappa_{a,b}(\lambda(A),\cdot)$, \cref{def:eigenvalue-kernel}. The ordered eigenvalues are those of \cref{def:sorted-eigenvalues}. -/)
  (proof := /-- Write $A=V\operatorname{diag}(\lambda(A))V^*$, \cref{lem:diagonalize-real-or-complex}. Then $aA+bU=V(a\operatorname{diag}(\lambda(A))+bV^*UV)V^*$, and $V^*UV$ has the law of $U$ by \cref{lem:gaussian-ensemble-invariance}. Use \cref{lem:eigenvalue-kernel-apply,lem:sorted-eigenvalues-conjugation}. -/)
  (latexEnv := "theorem")]
theorem map_sortedEigenvalues_eq (h : IsGaussianEnsemble U P β) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (hAr : β = 1 → ∀ i j, (A i j).im = 0) (a b : ℝ) :
    P.map (fun ω ↦ (a • A + b • U ω).sortedEigenvalues) =
      eigenvalueKernel U P a b A.sortedEigenvalues := by
  have hG := h.isGaussianHermitian
  have hU := hG.measurable_matrix
  obtain ⟨V, hV, hVr, hAV⟩ := hA.exists_eq_conj_spectrumDiagonal
  set D := spectrumDiagonal n A.sortedEigenvalues
  have hV₁ : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hV
  have hV₂ : V * Vᴴ = 1 := mem_unitaryGroup_iff.1 hV
  have hV' : Vᴴ ∈ unitaryGroup n ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose, hV₁]
  have hconj := h.map_conj hV' fun hβ i j ↦ by
    rw [conjTranspose_apply, RCLike.star_def, conj_im, hVr (hAr hβ), neg_zero]
  rw [conjTranspose_conjTranspose] at hconj
  have e (ω : Ω) : (a • A + b • U ω).sortedEigenvalues =
      (a • D + b • (Vᴴ * U ω * V)).sortedEigenvalues := by
    have hM : (a • D + b • (Vᴴ * U ω * V)).IsHermitian := by
      have hD : D.IsHermitian := isHermitian_diagonal_iff.2 fun i ↦ conj_ofReal _
      refine (hD.smul (.all a)).add (IsHermitian.smul ?_ (.all b))
      have := isHermitian_mul_mul_conjTranspose Vᴴ (hG.isHermitian ω)
      rwa [conjTranspose_conjTranspose] at this
    rw [← sortedEigenvalues_conj hV₁ hM]
    congr 1
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, ← hAV, Matrix.mul_smul,
      Matrix.smul_mul]
    congr 2
    calc U ω = (V * Vᴴ) * U ω * (V * Vᴴ) := by rw [hV₂, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hf : Measurable fun M : Matrix n n ℂ ↦ (a • D + b • M).sortedEigenvalues :=
    measurable_sortedEigenvalues.comp (by fun_prop)
  have hm : Measurable fun ω ↦ Vᴴ * U ω * V := by fun_prop
  rw [eigenvalueKernel_apply hU]
  simp only [e]
  calc P.map (fun ω ↦ (a • D + b • (Vᴴ * U ω * V)).sortedEigenvalues)
      = (P.map fun ω ↦ Vᴴ * U ω * V).map fun M ↦ (a • D + b • M).sortedEigenvalues :=
        (Measure.map_map hf hm).symm
    _ = _ := by rw [hconj, Measure.map_map hf hU]; rfl

/-- **The Chapman–Kolmogorov equation for the eigenvalues.** -/
@[blueprint "thm:eigenvalue-kernel-comp"
  (title := /-- The Chapman–Kolmogorov equation for the eigenvalues -/)
  (statement := /-- For the Gaussian ensembles, \cref{def:gaussian-ensemble-beta}, the kernels of \cref{def:eigenvalue-kernel} satisfy: first $\kappa_{a,b}$, then $\kappa_{a',b'}$, is $\kappa_{a'a,c}$ with $c=\sqrt{(a'b)^2+b'^2}$. In particular $(\kappa_{1,\sqrt t})_{t\ge0}$ and $(\kappa_{e^{-t/2},\sqrt{1-e^{-t}}})_{t\ge0}$ satisfy the composition law for addition of times. At time zero both kernels sort their input in decreasing order. -/)
  (proof := /-- \cref{lem:matrix-noise-comp,thm:eigenvalue-kernel-intertwining}. The kernels are computed in \cref{lem:eigenvalue-kernel-apply}. -/)
  (latexEnv := "theorem")]
theorem eigenvalueKernel_comp (h : IsGaussianEnsemble U P β) (a b a' b' : ℝ) :
    eigenvalueKernel U P a' b' ∘ₖ eigenvalueKernel U P a b =
      eigenvalueKernel U P (a' * a) √((a' * b) ^ 2 + b' ^ 2) := by
  have hG := h.isGaussianHermitian
  have hU := hG.measurable_matrix
  have hl : Measurable (sortedEigenvalues : Matrix n n ℂ → _) := measurable_sortedEigenvalues
  ext v B hB
  set D := spectrumDiagonal n v
  have h₁ (ω : Ω) : eigenvalueKernel U P a' b' (a • D + b • U ω).sortedEigenvalues B =
      additiveNoiseKernel (P.map U) a' b' (a • D + b • U ω) (sortedEigenvalues ⁻¹' B) := by
    have hm : Measurable fun ω' ↦ (a' • (a • D + b • U ω) + b' • U ω').sortedEigenvalues :=
      hl.comp ((hU.const_smul b').const_add _)
    rw [← h.map_sortedEigenvalues_eq, additiveNoiseKernel_apply, Measure.map_map (by fun_prop) hU,
      Measure.map_apply hm hB, Measure.map_apply (by fun_prop) (hl hB)]
    · rfl
    · have hD : D.IsHermitian := isHermitian_diagonal_iff.2 fun i ↦ conj_ofReal _
      exact (hD.smul (.all a)).add ((hG.isHermitian ω).smul (.all b))
    · rintro hβ i j
      rcases h with ⟨-, h⟩ | ⟨rfl, -⟩
      · simp only [D, spectrumDiagonal, Matrix.add_apply, Matrix.smul_apply, add_im, smul_im,
          h.im_eq_zero, diagonal_apply]
        split_ifs <;> simp
      · norm_num at hβ
  have h₂ : eigenvalueKernel U P (a' * a) √((a' * b) ^ 2 + b' ^ 2) v B =
      additiveNoiseKernel (P.map U) (a' * a) √((a' * b) ^ 2 + b' ^ 2) D
        (sortedEigenvalues ⁻¹' B) := by
    rw [eigenvalueKernel, Kernel.map_apply _ hl, Kernel.comap_apply, Measure.map_apply hl hB]
  have hm : Measurable fun ω ↦ (a • spectrumDiagonal n v + b • U ω).sortedEigenvalues :=
    hl.comp ((hU.const_smul b).const_add _)
  rw [h₂, ← hG.additiveNoiseKernel_comp, Kernel.comp_apply' _ _ _ hB,
    Kernel.comp_apply' _ _ _ (hl hB), eigenvalueKernel_apply hU, additiveNoiseKernel_apply,
    Measure.map_map (by fun_prop) hU, lintegral_map (Kernel.measurable_coe _ hB) hm,
    lintegral_map (Kernel.measurable_coe _ (hl hB)) (by fun_prop)]
  exact lintegral_congr h₁

end IsGaussianEnsemble

end RandomMatrix

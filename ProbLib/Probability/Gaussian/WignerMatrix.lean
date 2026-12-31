/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Moments.SubGaussian
public import ProbLib.Probability.Gaussian.HermitianMatrix

import Architect
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import ProbLib.Probability.Concentration.MatrixNet
import ProbLib.Probability.Gaussian.Poincare

/-!
# Gaussian Hermitian matrices with uncorrelated entries

We study centred Gaussian Hermitian matrices `H` whose entries are uncorrelated up to the Hermitian
symmetry. The law is determined by two matrices, `s i j = 𝔼 |H i j| ^ 2` and `t i j = 𝔼 (H i j) ^ 2`
for `i ≠ j`. On the diagonal only `s i i + t i i = 𝔼 (H i i) ^ 2` matters. The case `s = N⁻¹`,
`t = 0` is the GUE and the case `s = t = N⁻¹` is the GOE.

## Main definitions

* `ProbabilityTheory.IsGaussianHermitian`: centred Gaussian Hermitian matrices with uncorrelated
  entries and given second moments.

## Main statements

* `ProbabilityTheory.IsGaussianHermitian.map_eq`: the second moments determine the law.
* `ProbabilityTheory.IsGaussianHermitian.add`, `ProbabilityTheory.IsGaussianHermitian.smul`: sums of
  independent matrices and real multiples.
* `ProbabilityTheory.IsGaussianHermitian.submatrix`: principal submatrices.
* `ProbabilityTheory.IsGaussianHermitian.map_smul_add_smul`: independent sums.
* `ProbabilityTheory.IsGaussianHermitian.integral_apply_smul`: integration by parts.
* `ProbabilityTheory.IsGaussianHermitian.variance_le_and_hasSubgaussianMGF_of_lipschitz`: variance
  and concentration of Lipschitz functions of the matrix.
* `ProbabilityTheory.IsGaussianHermitian.measureReal_lt_norm_submatrix_le`: operator norm of blocks.

## Tags

Gaussian measure, Hermitian matrix, integration by parts, random matrix
-/

@[expose] public section

open MeasureTheory Complex Matrix
open scoped ComplexConjugate NNReal

namespace ProbabilityTheory

variable {n Ω Ω' : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}

/-- `IsGaussianHermitian H P s t` means that the random matrix `H` is Hermitian, centred and
Gaussian, that entries in different positions up to transposition are uncorrelated, and that
`𝔼 |H i j| ^ 2 = s i j` and `𝔼 (H i j) ^ 2 = t i j` for `i ≠ j`. The diagonal entries are real with
`𝔼 (H i i) ^ 2 = s i i + t i i`; only this sum has a meaning. No such matrix exists unless `s` and
`t` satisfy the obvious constraints. -/
@[blueprint "def:gaussian-hermitian"
  (title := /-- Gaussian Hermitian matrix with uncorrelated entries -/)
  (statement := /-- Let $s$ be a real and $t$ a complex $n\times n$ matrix. A random Hermitian matrix $H$ is a centred Gaussian Hermitian matrix with parameters $(s,t)$ if its law on the real vector space of complex matrices is Gaussian, $\mathbb EH_{ij}=0$ and $\mathbb E[H_{ij}H_{kl}]=s_{ij}\delta_{il}\delta_{jk}+t_{ij}\delta_{ik}\delta_{jl}$. Thus $\mathbb E|H_{ij}|^2=s_{ij}$ and $\mathbb EH_{ij}^2=t_{ij}$ for $i\ne j$, and $\mathbb EH_{ii}^2=s_{ii}+t_{ii}$. -/)]
structure IsGaussianHermitian (H : Ω → Matrix n n ℂ) (P : Measure Ω) (s : Matrix n n ℝ)
    (t : Matrix n n ℂ) : Prop where
  /-- The matrix is Hermitian at every sample point. -/
  isHermitian : ∀ ω, (H ω).IsHermitian
  /-- Every entry is measurable. -/
  measurable : ∀ i j, Measurable fun ω ↦ H ω i j
  /-- The matrix is Gaussian as an element of a real vector space. -/
  hasGaussianLaw : HasGaussianLaw H P
  /-- Every entry is centred. -/
  integral_eq_zero : ∀ i j, ∫ ω, H ω i j ∂P = 0
  /-- The second moments. -/
  integral_mul : ∀ i j k l, ∫ ω, H ω i j * H ω k l ∂P =
    (if i = l ∧ j = k then (s i j : ℂ) else 0) + if i = k ∧ j = l then t i j else 0

namespace IsGaussianHermitian

variable {H : Ω → Matrix n n ℂ} {H' : Ω' → Matrix n n ℂ} {s s' : Matrix n n ℝ}
  {t t' : Matrix n n ℂ}

omit [Fintype n] in
/-- The underlying measure is a probability measure. -/
@[blueprint "lem:gaussian-hermitian-probability"
  (title := /-- Probability measure -/)
  (statement := /-- A probability space carrying a matrix as in \cref{def:gaussian-hermitian} has total mass one. -/)
  (proof := /-- Gaussian measures are probability measures. -/)
  (latexEnv := "lemma")]
theorem isProbabilityMeasure (h : IsGaussianHermitian H P s t) : IsProbabilityMeasure P :=
  HasGaussianLaw.isProbabilityMeasure (E := n → n → ℂ) (X := fun ω i j ↦ H ω i j) h.hasGaussianLaw

omit [Fintype n] in
/-- **The parameters determine the law.** -/
@[blueprint "thm:gaussian-hermitian-map-eq"
  (title := /-- The parameters determine the law -/)
  (statement := /-- Two centred Gaussian Hermitian matrices with the same parameters $(s,t)$, \cref{def:gaussian-hermitian}, have the same law. -/)
  (proof := /-- By \cref{thm:gaussian-hermitian-law}. -/)
  (latexEnv := "theorem")]
theorem map_eq [Finite n] (h : IsGaussianHermitian H P s t) (h' : IsGaussianHermitian H' P' s t) :
    P.map H = P'.map H' :=
  h.hasGaussianLaw.map_eq_of_integral_mul_eq h'.hasGaussianLaw h.isHermitian h'.isHermitian
    h.integral_eq_zero h'.integral_eq_zero fun i j k l ↦ by rw [h.integral_mul, h'.integral_mul]

/-- Second moments of linear combinations of the entries. -/
@[blueprint "lem:gaussian-hermitian-forms"
  (title := /-- Second moments of linear forms -/)
  (statement := /-- In the situation of \cref{def:gaussian-hermitian}, $\mathbb E\big[\sum_{ij}a_{ij}H_{ij}\sum_{kl}b_{kl}H_{kl}\big]=\sum_{ij}a_{ij}(s_{ij}b_{ji}+t_{ij}b_{ij})$ for complex matrices $a,b$. -/)
  (proof := /-- Expand the product. -/)
  (latexEnv := "lemma")]
theorem integral_sum_mul_sum (h : IsGaussianHermitian H P s t) (a b : Matrix n n ℂ) :
    ∫ ω, (∑ i, ∑ j, a i j * H ω i j) * (∑ k, ∑ l, b k l * H ω k l) ∂P =
      ∑ i, ∑ j, a i j * (s i j * b j i + t i j * b i j) := by
  have hi (i j k l : n) : Integrable (fun ω ↦ a i j * H ω i j * (b k l * H ω k l)) P :=
    ((h.hasGaussianLaw.memLp_two_apply i j).const_mul _).integrable_mul
      ((h.hasGaussianLaw.memLp_two_apply k l).const_mul _)
  have he (ω : Ω) : (∑ i, ∑ j, a i j * H ω i j) * (∑ k, ∑ l, b k l * H ω k l) =
      ∑ i, ∑ j, ∑ k, ∑ l, a i j * H ω i j * (b k l * H ω k l) := by
    simp_rw [Finset.sum_mul _ _ (∑ k, ∑ l, b k l * H ω k l), Finset.mul_sum]
  rw [integral_congr_ae (ae_of_all _ he)]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _
    fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hi i j k l]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _
    fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hi i j k l]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hi i j k l]
  have hkl (k l : n) : ∫ ω, a i j * H ω i j * (b k l * H ω k l) ∂P =
      (if i = l then if j = k then a i j * (s i j * b k l) else 0 else 0) +
        if i = k then if j = l then a i j * (t i j * b k l) else 0 else 0 := by
    rw [integral_congr_ae (ae_of_all _ fun ω ↦
      (by ring : a i j * H ω i j * (b k l * H ω k l) = a i j * b k l * (H ω i j * H ω k l))),
      integral_const_mul, h.integral_mul, ite_and, ite_and]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun l _ ↦ hi i j k l]
  simp only [hkl, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq, mul_add]

omit [Fintype n] in
/-- Real multiples. -/
@[blueprint "lem:gaussian-hermitian-smul"
  (title := /-- Real multiples -/)
  (statement := /-- If $H$ has parameters $(s,t)$ as in \cref{def:gaussian-hermitian} and $c\in\mathbb R$, then $cH$ has parameters $(c^2s,c^2t)$. -/)
  (proof := /-- Linear images of Gaussian vectors are Gaussian. -/)
  (latexEnv := "lemma")]
theorem smul [Finite n] (h : IsGaussianHermitian H P s t) (c : ℝ) :
    IsGaussianHermitian (fun ω ↦ c • H ω) P (c ^ 2 • s) ((c ^ 2 : ℝ) • t) where
  isHermitian ω := (h.isHermitian ω).smul (star_trivial c)
  measurable i j := (h.measurable i j).const_smul c
  hasGaussianLaw := by
    have := Fintype.ofFinite n
    have hp : HasGaussianLaw (fun ω i j ↦ H ω i j) P := h.hasGaussianLaw
    exact hp.map_fun (c • ContinuousLinearMap.id ℝ (n → n → ℂ))
  integral_eq_zero i j := by
    simp only [Matrix.smul_apply]
    rw [integral_smul, h.integral_eq_zero, smul_zero]
  integral_mul i j k l := by
    simp only [Matrix.smul_apply, smul_mul_smul_comm]
    rw [integral_smul, h.integral_mul]
    split_ifs <;> simp [sq]

omit [Fintype n] in
/-- Principal submatrices of a Gaussian Hermitian matrix are Gaussian Hermitian matrices. -/
@[blueprint "lem:gaussian-hermitian-submatrix"
  (title := /-- Principal submatrices of Gaussian Hermitian matrices -/)
  (statement := /-- Let $H$ have parameters $(s,t)$ as in \cref{def:gaussian-hermitian} and let $e$ be an injective map of index sets. Then $(H_{e(i)e(j)})_{ij}$ has the parameters $(s_{e(i)e(j)},t_{e(i)e(j)})$. -/)
  (proof := /-- A linear image of a Gaussian vector is Gaussian. The moments are those of $H$. -/)
  (latexEnv := "lemma")]
theorem submatrix [Finite n] {m : Type*} [Finite m] [DecidableEq m] {e : m → n}
    (h : IsGaussianHermitian H P s t) (he : Function.Injective e) :
    IsGaussianHermitian (fun ω ↦ (H ω).submatrix e e) P (s.submatrix e e) (t.submatrix e e) where
  isHermitian ω := (h.isHermitian ω).submatrix e
  measurable i j := h.measurable _ _
  hasGaussianLaw := by
    have := Fintype.ofFinite n
    have := Fintype.ofFinite m
    have hp : HasGaussianLaw (fun ω i j ↦ H ω i j) P := h.hasGaussianLaw
    let T : (n → n → ℂ) →ₗ[ℝ] (m → m → ℂ) :=
      { toFun := fun M i j ↦ M (e i) (e j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact hp.map_fun T.toContinuousLinearMap
  integral_eq_zero i j := h.integral_eq_zero _ _
  integral_mul i j k l := by
    simp only [submatrix_apply, h.integral_mul, he.eq_iff]

omit [Fintype n] in
/-- Sums of independent matrices. -/
@[blueprint "lem:gaussian-hermitian-add"
  (title := /-- Independent sums -/)
  (statement := /-- If $H$ and $H'$ are independent with parameters $(s,t)$ and $(s',t')$ as in \cref{def:gaussian-hermitian}, then $H+H'$ has parameters $(s+s',t+t')$. -/)
  (proof := /-- Independent Gaussian vectors are jointly Gaussian, and the mixed second moments vanish. -/)
  (latexEnv := "lemma")]
theorem add [Finite n] {H' : Ω → Matrix n n ℂ} (h : IsGaussianHermitian H P s t)
    (h' : IsGaussianHermitian H' P s' t') (hind : IndepFun H H' P) :
    IsGaussianHermitian (fun ω ↦ H ω + H' ω) P (s + s') (t + t') where
  isHermitian ω := (h.isHermitian ω).add (h'.isHermitian ω)
  measurable i j := (h.measurable i j).add (h'.measurable i j)
  hasGaussianLaw := by
    have := Fintype.ofFinite n
    have hp : HasGaussianLaw (fun ω i j ↦ H ω i j) P := h.hasGaussianLaw
    have hp' : HasGaussianLaw (fun ω i j ↦ H' ω i j) P := h'.hasGaussianLaw
    have hi : IndepFun (fun ω i j ↦ H ω i j) (fun ω i j ↦ H' ω i j) P := hind
    exact (hi.hasGaussianLaw hp hp').map_fun (ContinuousLinearMap.fst ℝ (n → n → ℂ) (n → n → ℂ) +
      ContinuousLinearMap.snd ℝ (n → n → ℂ) (n → n → ℂ))
  integral_eq_zero i j := by
    have i₁ := (h.hasGaussianLaw.memLp_two_apply i j)
    have i₂ := (h'.hasGaussianLaw.memLp_two_apply i j)
    have := h.isProbabilityMeasure
    simp only [Matrix.add_apply]
    rw [integral_add (i₁.integrable one_le_two) (i₂.integrable one_le_two), h.integral_eq_zero,
      h'.integral_eq_zero, add_zero]
  integral_mul i j k l := by
    have m₁ (i j : n) := h.hasGaussianLaw.memLp_two_apply i j
    have m₂ (i j : n) := h'.hasGaussianLaw.memLp_two_apply i j
    have hx (i j k l : n) : ∫ ω, H ω i j * H' ω k l ∂P = 0 := by
      have hc := hind.comp (φ := fun A : Matrix n n ℂ ↦ A i j) (ψ := fun A : Matrix n n ℂ ↦ A k l)
        Matrix.measurable_apply Matrix.measurable_apply
      exact (IndepFun.integral_fun_mul_eq_mul_integral hc (h.measurable i j).aestronglyMeasurable
        (h'.measurable k l).aestronglyMeasurable).trans (by
          simp only [Function.comp_def]; rw [h.integral_eq_zero, zero_mul])
    have j₁ : Integrable (fun ω ↦ H ω i j * H ω k l) P := (m₁ i j).integrable_mul (m₁ k l)
    have j₂ : Integrable (fun ω ↦ H ω i j * H' ω k l) P := (m₁ i j).integrable_mul (m₂ k l)
    have j₃ : Integrable (fun ω ↦ H ω k l * H' ω i j) P := (m₁ k l).integrable_mul (m₂ i j)
    have j₄ : Integrable (fun ω ↦ H' ω i j * H' ω k l) P := (m₂ i j).integrable_mul (m₂ k l)
    have e (ω : Ω) : (H ω + H' ω) i j * (H ω + H' ω) k l = H ω i j * H ω k l + H ω i j * H' ω k l +
        (H ω k l * H' ω i j + H' ω i j * H' ω k l) := by simp only [Matrix.add_apply]; ring
    have j₅ : Integrable (fun ω ↦ H ω i j * H ω k l + H ω i j * H' ω k l) P := j₁.add j₂
    have j₆ : Integrable (fun ω ↦ H ω k l * H' ω i j + H' ω i j * H' ω k l) P := j₃.add j₄
    rw [integral_congr_ae (ae_of_all _ e), integral_add j₅ j₆, integral_add j₁ j₂,
      integral_add j₃ j₄, hx, hx, h.integral_mul, h'.integral_mul]
    split_ifs <;> simp; ring

omit [Fintype n] in
/-- **Sums of independent matrices with the same parameters**: `a U + b U'` has the law of
`√(a² + b²) U''`. -/
@[blueprint "thm:gaussian-hermitian-sum"
  (title := /-- Sums of independent Gaussian Hermitian matrices -/)
  (statement := /-- Let $U,U',U''$ have the same parameters $(s,t)$ as in \cref{def:gaussian-hermitian}, where $U,U'$ are independent and $U''$ may live on another space, and let $a,b\in\mathbb R$. Then $aU+bU'$ and $\sqrt{a^2+b^2}\,U''$ have the same law. -/)
  (proof := /-- By \cref{lem:gaussian-hermitian-smul,lem:gaussian-hermitian-add} both have the same parameters, and \cref{thm:gaussian-hermitian-map-eq} applies. -/)
  (latexEnv := "theorem")]
theorem map_smul_add_smul [Finite n] {Ω' : Type*} {_ : MeasurableSpace Ω'} {P' : Measure Ω'}
    {U U' : Ω → Matrix n n ℂ} {U'' : Ω' → Matrix n n ℂ} (h : IsGaussianHermitian U P s t)
    (h' : IsGaussianHermitian U' P s t) (h'' : IsGaussianHermitian U'' P' s t)
    (hind : IndepFun U U' P) (a b : ℝ) :
    P.map (fun ω ↦ a • U ω + b • U' ω) = P'.map fun ω ↦ √(a ^ 2 + b ^ 2) • U'' ω := by
  have hm (c : ℝ) : Measurable fun M : Matrix n n ℂ ↦ c • M :=
    Measurable.of_eval_matrix _ fun i j ↦ Matrix.measurable_apply.const_smul c
  have h₁ := (h.smul a).add (h'.smul b) (hind.comp (hm a) (hm b))
  have h₂ := h''.smul √(a ^ 2 + b ^ 2)
  rw [Real.sq_sqrt (by positivity), add_smul, add_smul] at h₂
  exact h₁.map_eq h₂

omit [Fintype n] in
/-- **Integration by parts** for a Gaussian Hermitian matrix with uncorrelated entries. -/
@[blueprint "thm:gaussian-hermitian-ibp"
  (title := /-- Integration by parts, uncorrelated entries -/)
  (statement := /-- Let $H$ have parameters $(s,t)$ as in \cref{def:gaussian-hermitian}, and let $f$ be a function of matrices with values in a complex Banach space, real-differentiable at every Hermitian matrix, such that $f(H)$ and all $\partial_{kl}f(H)$, \cref{def:entry-derivative}, are integrable. Then $\mathbb E[H_{ab}f(H)]=s_{ab}\,\mathbb E[\partial_{ba}f(H)]+t_{ab}\,\mathbb E[\partial_{ab}f(H)]$. -/)
  (proof := /-- Insert the second moments in \cref{thm:gaussian-matrix-ibp}. -/)
  (latexEnv := "theorem")]
theorem integral_apply_smul [Finite n] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F]
    (h : IsGaussianHermitian H P s t) {f : Matrix n n ℂ → F} (a b : n)
    (hf : ∀ A : Matrix n n ℂ, A.IsHermitian → DifferentiableAt ℝ f A)
    (hfi : Integrable (fun ω ↦ f (H ω)) P)
    (hdf : ∀ k l, Integrable (fun ω ↦ entryDeriv f (H ω) k l) P) :
    ∫ ω, H ω a b • f (H ω) ∂P = (s a b : ℂ) • ∫ ω, entryDeriv f (H ω) b a ∂P +
      t a b • ∫ ω, entryDeriv f (H ω) a b ∂P := by
  have := Fintype.ofFinite n
  rw [(h.hasGaussianLaw.integral_apply_smul_matrix h.isHermitian h.integral_eq_zero a b hf hfi
    hdf).2]
  simp only [h.integral_mul, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, ite_and]
  simp

section Functionals

/-- **Variance of a linear functional.** If `|s i j| + ‖t i j‖ ≤ σ` for all `i, j` and the
real-linear functional `L` is bounded by `K` times the Hilbert–Schmidt norm, then `L H` has variance
at most `σ * K ^ 2`. -/
@[blueprint "thm:gaussian-hermitian-functional-variance"
  (title := /-- Variance of linear functionals -/)
  (statement := /-- Let $H$ have parameters $(s,t)$ as in \cref{def:gaussian-hermitian}, with $|s_{ij}|+|t_{ij}|\le\sigma$ for all $i,j$. If $L$ is a real-linear functional with $|L(M)|\le K(\sum_{ij}|M_{ij}|^2)^{1/2}$ for all $M$, then $\mathbb E\,L(H)=0$ and $\mathbb E\,L(H)^2\le\sigma K^2$. -/)
  (proof := /-- By \cref{lem:hermitian-expansion}, $L(C)=\sum C_{kl}\ell_{kl}$ for Hermitian $C$, with $\ell$ Hermitian. Centering follows from \cref{lem:gaussian-matrix-centred}. By \cref{lem:gaussian-hermitian-forms}, $\mathbb EL(H)^2=\sum\ell_{ij}(s_{ij}\ell_{ji}+t_{ij}\ell_{ij})\le\sigma\sum|\ell_{ij}|^2$. Moreover $\sum|\ell_{ij}|^2=L(\bar\ell)\le K(\sum|\ell_{ij}|^2)^{1/2}$. -/)
  (latexEnv := "theorem")]
theorem integral_dual_sq_le (h : IsGaussianHermitian H P s t) {σ : ℝ≥0}
    (hσ : ∀ i j, |s i j| + ‖t i j‖ ≤ σ) (L : StrongDual ℝ (Matrix n n ℂ)) {K : ℝ}
    (hL : ∀ M, |L M| ≤ K * √(∑ i, ∑ j, ‖M i j‖ ^ 2)) :
    ∫ ω, L (H ω) ∂P = 0 ∧ ∫ ω, L (H ω) ^ 2 ∂P ≤ σ * K ^ 2 := by
  set ℓ : Matrix n n ℂ := .of fun k l ↦ (L ((2⁻¹ : ℂ) • (single k l 1 + single l k 1)) : ℂ) +
    I * L ((-(I / 2)) • (single k l 1 - single l k 1))
  have hexp {C : Matrix n n ℂ} (hC : C.IsHermitian) : (L C : ℂ) = ∑ k, ∑ l, ℓ k l * C k l := by
    have := hC.map_eq_sum_smul (ofRealCLM.toLinearMap ∘ₗ L.toLinearMap)
    refine this.trans ?_
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hℓ (k l : n) : ℓ l k = conj (ℓ k l) := by
    simp only [ℓ, of_apply, map_add, map_mul, conj_ofReal, conj_I, add_comm (single l k (1 : ℂ))]
    rw [← neg_sub (single k l (1 : ℂ)), smul_neg, map_neg]
    push_cast; ring
  set S : ℝ := ∑ i, ∑ j, ‖ℓ i j‖ ^ 2
  have hS0 : 0 ≤ S := by positivity
  -- The Hilbert–Schmidt norm of `ℓ` is at most `K`.
  have hS : S ≤ K * √S := by
    have hH : (ℓ.map conj).IsHermitian := by
      ext i j; simp [conjTranspose_apply, hℓ i j]
    have e : (L (ℓ.map conj) : ℂ) = S := by
      rw [hexp hH]
      simp only [S, map_apply, mul_conj, normSq_eq_norm_sq]
      push_cast; rfl
    have := (le_abs_self _).trans (hL (ℓ.map conj))
    rw [ofReal_injective e] at this
    simpa [S] using this
  have hSK : S ≤ K ^ 2 := by
    -- Complete the square to avoid a separate case when S vanishes.
    nlinarith [Real.sq_sqrt hS0, sq_nonneg (K - √S)]
  refine ⟨h.hasGaussianLaw.integral_dual_eq_zero h.isHermitian h.integral_eq_zero L, ?_⟩
  -- Evaluate the covariance in the Hermitian coordinates, then bound it entry by entry.
  have hsq : ((∫ ω, L (H ω) ^ 2 ∂P : ℝ) : ℂ) =
      ∑ i, ∑ j, ℓ i j * (s i j * ℓ j i + t i j * ℓ i j) := by
    rw [← integral_complex_ofReal, ← h.integral_sum_mul_sum]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    beta_reduce
    rw [← hexp (h.isHermitian ω)]
    push_cast; ring
  have hterm (i j : n) : ‖ℓ i j * (s i j * ℓ j i + t i j * ℓ i j)‖ ≤ σ * ‖ℓ i j‖ ^ 2 := by
    have : ‖ℓ j i‖ = ‖ℓ i j‖ := by rw [hℓ, RCLike.norm_conj]
    calc _ ≤ ‖ℓ i j‖ * (|s i j| * ‖ℓ i j‖ + ‖t i j‖ * ‖ℓ i j‖) := by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq ?_) (norm_nonneg _)
          rw [norm_mul, norm_mul, this, norm_real, Real.norm_eq_abs]
      _ = (|s i j| + ‖t i j‖) * ‖ℓ i j‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; exact hσ i j
  have hle : ∫ ω, L (H ω) ^ 2 ∂P ≤ σ * S := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs, ← norm_real, hsq]
    refine (norm_sum_le_of_le _ fun i _ ↦ norm_sum_le_of_le _ fun j _ ↦ hterm i j).trans_eq ?_
    simp only [S, Finset.mul_sum]
  exact hle.trans (by gcongr)

/-- A centred real Gaussian variable is sub-Gaussian. -/
@[blueprint "lem:gaussian-real-subgaussian"
  (title := /-- Gaussian variables are sub-Gaussian -/)
  (statement := /-- A real Gaussian variable $Y$ with $\mathbb EY=0$ and $\mathbb EY^2\le c$ is sub-Gaussian with variance proxy $c$. -/)
  (proof := /-- $\mathbb Ee^{uY}=e^{u^2\mathbb EY^2/2}$. -/)
  (latexEnv := "lemma")]
private theorem hasSubgaussianMGF_of_hasGaussianLaw {Y : Ω → ℝ} (hY : HasGaussianLaw Y P)
    (h0 : ∫ ω, Y ω ∂P = 0) {c : ℝ≥0} (hc : ∫ ω, Y ω ^ 2 ∂P ≤ c) : HasSubgaussianMGF Y c P := by
  have := hY.isProbabilityMeasure
  have hmap := hY.map_eq_gaussianReal
  rw [h0] at hmap
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · have h := integrable_exp_mul_gaussianReal (μ := 0) (v := Var[Y; P].toNNReal) u
    rw [← hmap] at h
    exact h.comp_aemeasurable hY.aemeasurable
  · rw [mgf_gaussianReal ⟨hY.aemeasurable, hmap⟩, zero_mul, zero_add,
      Real.coe_toNNReal _ (variance_nonneg _ _),
      variance_of_integral_eq_zero hY.aemeasurable h0]
    gcongr

/-- **Linear functionals are sub-Gaussian**, with the variance bound of `integral_dual_sq_le`. -/
@[blueprint "cor:gaussian-hermitian-functional-subgaussian"
  (title := /-- Linear functionals are sub-Gaussian -/)
  (statement := /-- In the situation of \cref{thm:gaussian-hermitian-functional-variance}, $L(H)$ is sub-Gaussian with variance proxy $\sigma K^2$. -/)
  (proof := /-- $L(H)$ is Gaussian. Combine \cref{thm:gaussian-hermitian-functional-variance,lem:gaussian-real-subgaussian}. -/)
  (latexEnv := "corollary")]
theorem hasSubgaussianMGF_dual (h : IsGaussianHermitian H P s t) {σ : ℝ≥0}
    (hσ : ∀ i j, |s i j| + ‖t i j‖ ≤ σ) (L : StrongDual ℝ (Matrix n n ℂ)) {K : ℝ≥0}
    (hL : ∀ M, |L M| ≤ K * √(∑ i, ∑ j, ‖M i j‖ ^ 2)) :
    HasSubgaussianMGF (fun ω ↦ L (H ω)) (σ * K ^ 2) P := by
  have hp : HasGaussianLaw (fun ω i j ↦ H ω i j) P := h.hasGaussianLaw
  obtain ⟨h₁, h₂⟩ := h.integral_dual_sq_le hσ L hL
  exact hasSubgaussianMGF_of_hasGaussianLaw (hp.map_fun L) h₁ (by exact_mod_cast h₂)

omit [Fintype n] in
/-- **Off-diagonal blocks.** A block of `H` whose rows and columns do not meet is a Gaussian matrix
with centred entries and `𝔼 X i a * conj (X j b) = s (r i) (c a)` if `(i, a) = (j, b)`, and `0`
otherwise. -/
@[blueprint "lem:gaussian-hermitian-block"
  (title := /-- Off-diagonal blocks of a Gaussian Hermitian matrix -/)
  (statement := /-- Let $H$ have parameters $(s,t)$ as in \cref{def:gaussian-hermitian} and let $X=H_{RS}$ with disjoint sets $R,S$ of indices. Then $X$ is a Gaussian matrix with centred entries and $\mathbb E X_{ia}\bar X_{jb}=s_{ia}\delta_{ij}\delta_{ab}$. -/)
  (proof := /-- $\bar H_{jb}=H_{bj}$, and the term with $t$ needs $i=b$. -/)
  (latexEnv := "lemma")]
theorem submatrix_of_disjoint [Finite n] {R S : Type*} [Finite R] [Finite S] [DecidableEq R]
    [DecidableEq S]
    (h : IsGaussianHermitian H P s t) {r : R → n} {c : S → n} (hr : Function.Injective r)
    (hc : Function.Injective c) (hrc : ∀ i a, r i ≠ c a) :
    HasGaussianLaw (fun ω i a ↦ (H ω).submatrix r c i a) P ∧
      (∀ i a, ∫ ω, (H ω).submatrix r c i a ∂P = 0) ∧
      ∀ i j a b, ∫ ω, (H ω).submatrix r c i a * conj ((H ω).submatrix r c j b) ∂P =
        if i = j ∧ a = b then (s (r i) (c a) : ℂ) else 0 := by
  have := Fintype.ofFinite n
  have := Fintype.ofFinite R
  have := Fintype.ofFinite S
  have hp : HasGaussianLaw (fun ω i j ↦ H ω i j) P := h.hasGaussianLaw
  let T : (n → n → ℂ) →ₗ[ℝ] (R → S → ℂ) :=
    { toFun := fun M i a ↦ M (r i) (c a)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨hp.map_fun T.toContinuousLinearMap, fun i a ↦ h.integral_eq_zero _ _, fun i j a b ↦ ?_⟩
  have e (ω : Ω) : (H ω).submatrix r c i a * conj ((H ω).submatrix r c j b) =
      H ω (r i) (c a) * H ω (c b) (r j) :=
    congrArg (H ω (r i) (c a) * ·) ((h.isHermitian ω).apply (c b) (r j))
  simp only [e, h.integral_mul, hr.eq_iff, hc.eq_iff, hrc, false_and, ite_false, add_zero]

/-- Reindexing a sum of nonnegative terms along an injective map does not increase it. -/
@[blueprint "lem:sum-comp-injective"
  (title := /-- Sums along injective maps -/)
  (statement := /-- If $g\ge0$ on a finite set and $c$ is injective, then $\sum_bg(c(b))\le\sum_jg(j)$. -/)
  (proof := /-- The left side is the sum over the image of $c$. -/)
  (latexEnv := "lemma")]
private theorem sum_comp_le {ι κ : Type*} [Fintype ι] [Fintype κ] {c : ι → κ}
    (hc : Function.Injective c) {g : κ → ℝ} (hg : ∀ j, 0 ≤ g j) : ∑ b, g (c b) ≤ ∑ j, g j := by
  exact (Finset.sum_map Finset.univ ⟨c, hc⟩ g).symm.trans_le
    (Finset.sum_le_univ_sum_of_nonneg hg)

open scoped Matrix.Norms.L2Operator in
omit [Fintype n] in
/-- **Operator norm of a block.** If `|s i j| + ‖t i j‖ ≤ σ` for all `i, j`, then the block of `H`
with rows `r` and columns `c` has operator norm at most `12 * √(σ * (|R| + |S| + u))` outside an
event of probability `exp (-u)`. The index maps are injective but may overlap. -/
@[blueprint "thm:gaussian-hermitian-block-norm"
  (title := /-- Operator norm of a block -/)
  (statement := /-- Let $H$ have parameters $(s,t)$ as in \cref{def:gaussian-hermitian}, with $|s_{ij}|+|t_{ij}|\le\sigma$ for all $i,j$. For sets $R,S$ of indices and $u\ge0$, $\mathbb P\big(\|H_{RS}\|>12\sqrt{\sigma(|R|+|S|+u)}\big)\le e^{-u}$. -/)
  (proof := /-- For unit vectors $x,y$ the functional $\operatorname{Re}\langle x,H_{RS}y\rangle$ is bounded by the Hilbert--Schmidt norm of $H$, so it is sub-Gaussian with proxy $\sigma$ by \cref{cor:gaussian-hermitian-functional-subgaussian}. Apply \cref{thm:subgaussian-matrix-norm-rclike} with $d=2$, and $8\sqrt{2(|R|+|S|)+u}\le12\sqrt{|R|+|S|+u}$. -/)
  (latexEnv := "theorem")]
theorem measureReal_lt_norm_submatrix_le [Finite n] {R S : Type*} [Fintype R] [Fintype S]
    [DecidableEq S]
    (h : IsGaussianHermitian H P s t) {σ : ℝ≥0} (hσ : ∀ i j, |s i j| + ‖t i j‖ ≤ σ)
    {r : R → n} {c : S → n} (hr : Function.Injective r) (hc : Function.Injective c) {u : ℝ}
    (hu : 0 ≤ u) :
    P.real {ω | 12 * √(σ * (Fintype.card R + Fintype.card S + u)) < ‖(H ω).submatrix r c‖} ≤
      Real.exp (-u) := by
  have := Fintype.ofFinite n
  have := h.isProbabilityMeasure
  have hle : 8 * √(σ * (Module.finrank ℝ ℂ * (Fintype.card R + Fintype.card S) + u)) ≤
      12 * √(σ * (Fintype.card R + Fintype.card S + u)) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Complex.finrank_real_complex]
    push_cast
    nlinarith [mul_nonneg σ.coe_nonneg
      (by positivity : (0 : ℝ) ≤ Fintype.card R + Fintype.card S), mul_nonneg σ.coe_nonneg hu]
  refine (measureReal_mono fun ω hω ↦ hle.trans_lt hω).trans
    (measureReal_lt_l2_opNorm_le_of_hasSubgaussianMGF (fun x y hx hy ↦ ?_) hu)
  let L : Matrix n n ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ (inner ℂ x ((M.submatrix r c).toEuclideanLin y)).re
      map_add' := fun M N ↦ by
        change (inner ℂ x ((M.submatrix r c + N.submatrix r c).toEuclideanLin y)).re = _
        rw [map_add, LinearMap.add_apply, inner_add_right, add_re]
      map_smul' := fun a M ↦ by
        change (inner ℂ x (((a : ℂ) • M.submatrix r c).toEuclideanLin y)).re = a * _
        rw [map_smul, LinearMap.smul_apply, inner_smul_right, re_ofReal_mul] }
  have hL (M : Matrix n n ℂ) : |L M| ≤ (1 : ℝ≥0) * √(∑ i, ∑ j, ‖M i j‖ ^ 2) := by
    have h₁ : ‖(M.submatrix r c).toEuclideanLin y‖ ≤ √(∑ a, ∑ b, ‖M (r a) (c b)‖ ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ ↦ ?_)
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 fun b ↦ conj (M (r a) (c b))) y
      rw [hy, mul_one, EuclideanSpace.norm_eq] at hcs
      have hcs' := (Real.le_sqrt (norm_nonneg _) (by positivity)).1 hcs
      simp only [RCLike.norm_conj] at hcs'
      refine le_of_eq_of_le ?_ hcs'
      congr 2
      simp [Matrix.ofLp_toLpLin, mulVec, dotProduct, PiLp.inner_apply, mul_comm]
    have h₂ : ∑ a, ∑ b, ‖M (r a) (c b)‖ ^ 2 ≤ ∑ i, ∑ j, ‖M i j‖ ^ 2 :=
      (Finset.sum_le_sum fun a _ ↦ sum_comp_le hc (g := fun j ↦ ‖M (r a) j‖ ^ 2)
        fun j ↦ by positivity).trans
        (sum_comp_le hr (g := fun i ↦ ∑ j, ‖M i j‖ ^ 2) fun i ↦ by positivity)
    rw [NNReal.coe_one, one_mul]
    refine (abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hx, one_mul]
    exact h₁.trans (Real.sqrt_le_sqrt h₂)
  have hsub := h.hasSubgaussianMGF_dual hσ L.toContinuousLinearMap (K := 1) hL
  rw [one_pow, mul_one] at hsub
  exact hsub

/-- **Lipschitz functions of the matrix.** Let `|s i j| + ‖t i j‖ ≤ σ` for all `i, j`, and let `f`
be `K`-Lipschitz on Hermitian matrices for the Hilbert–Schmidt norm. Then `f H` has variance at most
`σ * K ^ 2` and is sub-Gaussian about its mean with this variance proxy. The function need not be
differentiable, and its values on matrices that are not Hermitian do not matter. -/
@[blueprint "thm:gaussian-hermitian-lipschitz"
  (title := /-- Lipschitz functions of a Gaussian Hermitian matrix -/)
  (statement := /-- Let $H$ have parameters $(s,t)$ as in \cref{def:gaussian-hermitian}, with $|s_{ij}|+|t_{ij}|\le\sigma$ for all $i,j$. Let $f$ satisfy $|f(A)-f(B)|\le K(\sum_{ij}|A_{ij}-B_{ij}|^2)^{1/2}$ for Hermitian $A,B$. Then $\operatorname{Var}f(H)\le\sigma K^2$, and $f(H)-\mathbb Ef(H)$ is sub-Gaussian with variance proxy $\sigma K^2$. -/)
  (proof := /-- Regard $H$ as a Gaussian vector in a Euclidean space of dimension $n^2$ over $\mathbb C$ and compose $f$ with the projection to Hermitian matrices, which does not increase the norm. Apply \cref{cor:gaussian-vector-lipschitz-variance,thm:gaussian-vector-lipschitz}, whose hypothesis on linear functionals is \cref{thm:gaussian-hermitian-functional-variance}. -/)
  (latexEnv := "theorem")]
theorem variance_le_and_hasSubgaussianMGF_of_lipschitz (h : IsGaussianHermitian H P s t) {σ K : ℝ≥0}
    (hσ : ∀ i j, |s i j| + ‖t i j‖ ≤ σ) {f : Matrix n n ℂ → ℝ}
    (hf : ∀ A B, A.IsHermitian → B.IsHermitian →
      |f A - f B| ≤ K * √(∑ i, ∑ j, ‖A i j - B i j‖ ^ 2)) :
    Var[fun ω ↦ f (H ω); P] ≤ σ * K ^ 2 ∧
      HasSubgaussianMGF (fun ω ↦ f (H ω) - ∫ ω', f (H ω') ∂P) (σ * K ^ 2) P := by
  have := h.isProbabilityMeasure
  let E := EuclideanSpace ℂ (n × n)
  -- The matrix as a Euclidean vector, and the projection back to Hermitian matrices.
  let φ₀ : (n → n → ℂ) →ₗ[ℝ] E :=
    { toFun := fun M ↦ WithLp.toLp 2 fun p ↦ M p.1 p.2
      map_add' := fun M N ↦ rfl
      map_smul' := fun a M ↦ rfl }
  let φ : (n → n → ℂ) →L[ℝ] E := φ₀.toContinuousLinearMap
  let ψ : E → Matrix n n ℂ := fun x ↦ .of fun i j ↦ (x (i, j) + conj (x (j, i))) / 2
  have hφ (M : n → n → ℂ) (p : n × n) : φ M p = M p.1 p.2 := rfl
  have hψH (x : E) : (ψ x).IsHermitian := by
    ext i j
    simp [ψ, conjTranspose_apply, add_comm]
  have hψφ (ω : Ω) : ψ (φ (H ω)) = H ω := by
    ext i j
    have : conj (H ω j i) = H ω i j := (h.isHermitian ω).apply i j
    change (H ω i j + conj (H ω j i)) / 2 = H ω i j
    rw [this]; ring
  have hg : LipschitzWith K (f ∘ ψ) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    refine (hf _ _ (hψH x) (hψH y)).trans ?_
    gcongr
    have hterm (i j : n) : ‖ψ x i j - ψ y i j‖ ^ 2 ≤
        (‖x (i, j) - y (i, j)‖ ^ 2 + ‖x (j, i) - y (j, i)‖ ^ 2) / 2 := by
      have e : ψ x i j - ψ y i j =
          ((x (i, j) - y (i, j)) + conj (x (j, i) - y (j, i))) / 2 := by
        simp only [ψ, of_apply, map_sub]; ring
      have h2 := norm_add_le (x (i, j) - y (i, j)) (conj (x (j, i) - y (j, i)))
      rw [RCLike.norm_conj] at h2
      rw [e, norm_div, Complex.norm_two, div_pow]
      nlinarith [norm_nonneg ((x (i, j) - y (i, j)) + conj (x (j, i) - y (j, i))),
        sq_nonneg (‖x (i, j) - y (i, j)‖ - ‖x (j, i) - y (j, i)‖)]
    rw [EuclideanSpace.dist_eq, Fintype.sum_prod_type]
    refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      hterm i j).trans_eq ?_)
    simp only [← Finset.sum_div, Finset.sum_add_distrib, dist_eq_norm]
    rw [Finset.sum_comm (f := fun i j ↦ ‖x (j, i) - y (j, i)‖ ^ 2)]
    ring
  have hp : HasGaussianLaw (fun ω i j ↦ H ω i j) P := h.hasGaussianLaw
  have hφH : HasGaussianLaw (fun ω ↦ φ (H ω)) P := hp.map_fun φ
  have hL (L : StrongDual ℝ E) : ∫ ω, L (φ (H ω)) ∂P = 0 ∧
      ∫ ω, L (φ (H ω)) ^ 2 ∂P ≤ σ * ‖L‖ ^ 2 := by
    refine h.integral_dual_sq_le hσ (L.comp φ) fun M ↦ ?_
    refine (L.le_opNorm (φ M)).trans_eq ?_
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    rfl
  have key := And.intro
    (hφH.variance_le_of_lipschitzWith (fun L ↦ (hL L).1) (fun L ↦ (hL L).2) hg)
    (hφH.hasSubgaussianMGF_of_lipschitzWith (fun L ↦ (hL L).1) (fun L ↦ (hL L).2) hg)
  simpa only [Function.comp_apply, hψφ] using key

end Functionals

end IsGaussianHermitian

end ProbabilityTheory

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Gaussian.HermitianExistence
public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import ProbLib.RandomMatrix.Model.SecondMoments

import Architect

/-!
# Gaussian counterparts and splitting of Gaussian Hermitian matrices

A Gaussian Hermitian matrix with uncorrelated entries exists for all admissible variances and
pseudo-variances, in particular for those of a given Wigner-type matrix. If the covariance of such a
matrix dominates that of `√c` times a GUE or GOE matrix, then the matrix is equal in law to a sum of
two independent matrices, one of which is this multiple of the GUE or GOE. This is how a Gaussian component is extracted from a Gaussian matrix.

The new matrices are constructed on `ProbabilityTheory.stdGaussianMeasure`.

## Main statements

* `RandomMatrix.exists_isGUE`, `RandomMatrix.exists_isGOE`: the ensembles exist.
* `RandomMatrix.IsWignerType.exists_isGaussianHermitian`: every Wigner type matrix has a Gaussian
  counterpart with the same second moments.
* `RandomMatrix.IsFull.exists_map_eq_add_gue`,
  `ProbabilityTheory.IsGaussianHermitian.exists_map_eq_add_goe`,
  `ProbabilityTheory.IsGaussianHermitian.exists_map_eq_add_goe_half`: splitting.

## Tags

random matrix, Gaussian ensemble, Gaussian divisible
-/

public section

open MeasureTheory ProbabilityTheory Complex Matrix
open scoped ComplexConjugate

namespace RandomMatrix

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {H : Ω → Matrix n n ℂ} {s : Matrix n n ℝ} {t : Matrix n n ℂ}

omit [Fintype n] in
/-- The parameters of a Gaussian matrix are given by its second moments. -/
@[blueprint "lem:gaussian-hermitian-parameters"
  (title := /-- Parameters and second moments -/)
  (statement := /-- If $H$ has parameters $(s,t)$ as in \cref{def:gaussian-hermitian}, then $s_{ij}=\mathbb E|H_{ij}|^2$ and $t_{ij}=\mathbb EH_{ij}^2$ for $i\ne j$, and $s_{ii}+t_{ii}=\mathbb EH_{ii}^2$. -/)
  (proof := /-- By definition and \cref{lem:gaussian-hermitian-variance-matrix}. -/)
  (latexEnv := "lemma")]
theorem _root_.ProbabilityTheory.IsGaussianHermitian.param_eq (h : IsGaussianHermitian H P s t) :
    (∀ i j, i ≠ j → s i j = varianceMatrix H P i j ∧ t i j = ∫ ω, H ω i j * H ω i j ∂P) ∧
      ∀ i, (s i i : ℂ) + t i i = varianceMatrix H P i i := by
  refine ⟨fun i j hij ↦ ⟨by simp [h.varianceMatrix_apply, hij], by simp [h.integral_mul, hij]⟩,
    fun i ↦ ?_⟩
  have h1 := h.integral_mul i i i i
  simp only [and_self, ite_true] at h1
  rw [← h1, varianceMatrix, of_apply, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have h2 : conj (H ω i i) = H ω i i := (h.isHermitian ω).apply i i
  change H ω i i * H ω i i = ((‖H ω i i‖ ^ 2 : ℝ) : ℂ)
  rw [← normSq_eq_norm_sq, ← mul_conj, h2]

/-! ### The ensembles, and Gaussian matrices with given second moments -/

/-- **The GUE exists** in every dimension. -/
@[blueprint "cor:gue-exists"
  (title := /-- Existence of the GUE -/)
  (statement := /-- On the space of \cref{def:standard-gaussian-measure} there is a GUE matrix, \cref{def:gue}. -/)
  (proof := /-- \cref{thm:gaussian-hermitian-existence} with $s_{ij}=\frac1N$ and $t=0$. -/)
  (latexEnv := "corollary")]
theorem exists_isGUE (n : Type*) [Fintype n] [DecidableEq n] :
    ∃ U : (n × n × Bool → ℝ) → Matrix n n ℂ, IsGUE U (stdGaussianMeasure (n × n × Bool)) := by
  obtain ⟨U, hU, -⟩ := exists_isGaussianHermitian (n := n)
    (s := of fun _ _ ↦ (Fintype.card n : ℝ)⁻¹) (t := 0) (fun _ _ ↦ rfl) (by simp) (by simp)
  exact ⟨U, ⟨hU⟩⟩

/-- **The GOE exists** in every dimension. -/
@[blueprint "cor:goe-exists"
  (title := /-- Existence of the GOE -/)
  (statement := /-- On the space of \cref{def:standard-gaussian-measure} there is a GOE matrix, \cref{def:goe}. -/)
  (proof := /-- \cref{thm:gaussian-hermitian-existence} with $s_{ij}=t_{ij}=\frac1N$. -/)
  (latexEnv := "corollary")]
theorem exists_isGOE (n : Type*) [Fintype n] [DecidableEq n] :
    ∃ U : (n × n × Bool → ℝ) → Matrix n n ℂ, IsGOE U (stdGaussianMeasure (n × n × Bool)) := by
  obtain ⟨U, hU, h⟩ := exists_isGaussianHermitian (n := n)
    (s := of fun _ _ ↦ (Fintype.card n : ℝ)⁻¹)
    (t := of fun _ _ ↦ (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ)) (fun _ _ ↦ rfl) (by simp) (by simp)
  exact ⟨U, ⟨hU, h fun _ _ ↦ rfl⟩⟩

/-- A Gaussian Hermitian matrix with given variances `v` and pseudo-variances `p`. -/
@[blueprint "thm:gaussian-hermitian-given-moments"
  (title := /-- Gaussian matrices with given second moments -/)
  (statement := /-- Let $v$ be real and symmetric, $p$ complex with $p_{ji}=\overline{p_{ij}}$ and $|p_{ij}|\le v_{ij}$ for $i\ne j$, and $v_{ii}\ge0$. Then there is a centred Gaussian Hermitian matrix $Z$ with uncorrelated entries as in \cref{def:gaussian-hermitian}, $\mathbb E|Z_{ij}|^2=v_{ij}$ for all $i,j$ and $\mathbb EZ_{ij}^2=p_{ij}$ for $i\ne j$. If $p_{ij}=v_{ij}$ for $i\ne j$, it can be chosen real. -/)
  (proof := /-- \cref{thm:gaussian-hermitian-existence} with $s_{ij}=v_{ij}$, $t_{ij}=p_{ij}$ for $i\ne j$ and $s_{ii}=t_{ii}=\frac12v_{ii}$. The variances are given by \cref{lem:gaussian-hermitian-variance-matrix}. -/)
  (latexEnv := "theorem")]
theorem exists_isGaussianHermitian_of_moments {v : Matrix n n ℝ} {p : Matrix n n ℂ}
    (hv : ∀ i j, v j i = v i j) (hp : ∀ i j, i ≠ j → p j i = conj (p i j))
    (hpv : ∀ i j, i ≠ j → ‖p i j‖ ≤ v i j) (hd : ∀ i, 0 ≤ v i i) :
    ∃ (Z : (n × n × Bool → ℝ) → Matrix n n ℂ) (s : Matrix n n ℝ) (t : Matrix n n ℂ),
      IsGaussianHermitian Z (stdGaussianMeasure (n × n × Bool)) s t ∧
        (∀ i j, varianceMatrix Z (stdGaussianMeasure (n × n × Bool)) i j = v i j) ∧
        (∀ i j, i ≠ j → ∫ x, Z x i j * Z x i j ∂stdGaussianMeasure (n × n × Bool) = p i j) ∧
        ((∀ i j, i ≠ j → p i j = v i j) → ∀ x i j, (Z x i j).im = 0) := by
  let s : Matrix n n ℝ := of fun i j ↦ if i = j then v i j / 2 else v i j
  let t : Matrix n n ℂ := of fun i j ↦ if i = j then ((v i j / 2 : ℝ) : ℂ) else p i j
  have hs (i j : n) : s j i = s i j := by
    by_cases hij : i = j
    · simp [s, hij]
    · simp [s, hij, Ne.symm hij, hv i j]
  have ht (i j : n) : t j i = conj (t i j) := by
    by_cases hij : i = j
    · subst hij; simp only [t, of_apply, ite_true, conj_ofReal]
    · simp [t, hij, Ne.symm hij, hp i j hij]
  have hst (i j : n) : ‖t i j‖ ≤ s i j := by
    by_cases hij : i = j
    · subst hij
      simp only [s, t, of_apply, ite_true, norm_real, Real.norm_eq_abs]
      exact (abs_of_nonneg (by linarith [hd i])).le
    · simpa [s, t, hij] using hpv i j hij
  obtain ⟨Z, hZ, him⟩ := exists_isGaussianHermitian hs ht hst
  refine ⟨Z, s, t, hZ, fun i j ↦ ?_, fun i j hij ↦ ?_, fun h ↦ him fun i j ↦ ?_⟩
  · rw [hZ.varianceMatrix_apply]
    by_cases hij : i = j
    · simp only [s, t, of_apply, hij, ite_true, ofReal_re]; ring
    · simp [s, hij]
  · rw [← (hZ.param_eq.1 i j hij).2]; simp [t, hij]
  · by_cases hij : i = j
    · simp [s, t, hij]
    · simp [s, t, hij, h i j hij]

/-- **Gaussian counterpart of a Wigner type matrix**: a Gaussian Hermitian matrix with the same
second moments. It is again of Wigner type by `IsGaussianHermitian.isWignerType`, and full if the
given matrix is, by `IsFull.congr_moments`. -/
@[blueprint "thm:gaussian-counterpart"
  (title := /-- Gaussian counterpart of a Wigner type matrix -/)
  (statement := /-- For every Wigner type matrix $H$, \cref{def:wigner-type}, there is a centred Gaussian Hermitian matrix $Z$ with uncorrelated entries as in \cref{def:gaussian-hermitian}, $\mathbb E|Z_{ij}|^2=\mathbb E|H_{ij}|^2$ for all $i,j$ and $\mathbb EZ_{ij}^2=\mathbb EH_{ij}^2$ for $i\ne j$. If $H$ is real, $Z$ can be chosen real. -/)
  (proof := /-- \cref{thm:gaussian-hermitian-given-moments}, whose conditions hold by \cref{lem:pseudo-variance-le,lem:second-moment-symmetry}. -/)
  (latexEnv := "theorem")]
theorem IsWignerType.exists_isGaussianHermitian (h : IsWignerType H P) :
    ∃ (Z : (n × n × Bool → ℝ) → Matrix n n ℂ) (s : Matrix n n ℝ) (t : Matrix n n ℂ),
      IsGaussianHermitian Z (stdGaussianMeasure (n × n × Bool)) s t ∧
        (∀ i j, varianceMatrix Z (stdGaussianMeasure (n × n × Bool)) i j = varianceMatrix H P i j) ∧
        (∀ i j, i ≠ j →
          ∫ x, Z x i j * Z x i j ∂stdGaussianMeasure (n × n × Bool) = ∫ ω, H ω i j * H ω i j ∂P) ∧
        ((∀ ω i j, (H ω i j).im = 0) → ∀ x i j, (Z x i j).im = 0) := by
  obtain ⟨Z, s, t, hZ, h₁, h₂, h₃⟩ := exists_isGaussianHermitian_of_moments
    (v := varianceMatrix H P) (p := of fun i j ↦ ∫ ω, H ω i j * H ω i j ∂P)
    (fun i j ↦ (moments_symm h.isHermitian i j).1)
    (fun i j _ ↦ (moments_symm h.isHermitian i j).2)
    (fun i j _ ↦ norm_integral_mul_self_le i j)
    (fun i ↦ integral_nonneg fun ω ↦ sq_nonneg _)
  exact ⟨Z, s, t, hZ, h₁, h₂, fun him ↦ h₃ fun i j _ ↦ integral_mul_self_of_real him i j⟩

/-! ### Splitting -/

omit [Fintype n] in
/-- Two Gaussian matrices whose second moments add up to those of `H` give a decomposition of `H`. -/
@[blueprint "lem:gaussian-splitting"
  (title := /-- Splitting a Gaussian matrix -/)
  (statement := /-- Let $H,Z,U$ be centred Gaussian Hermitian matrices with uncorrelated entries, \cref{def:gaussian-hermitian}, and $c\ge0$, such that $\mathbb E|H_{ij}|^2=\mathbb E|Z_{ij}|^2+c\,\mathbb E|U_{ij}|^2$ for all $i,j$ and $\mathbb EH_{ij}^2=\mathbb EZ_{ij}^2+c\,\mathbb EU_{ij}^2$ for $i\ne j$. Then $H$ has the law of $Z+\sqrt c\,U$ with $Z$ and $U$ independent. -/)
  (proof := /-- By \cref{lem:gaussian-hermitian-parameters,lem:gaussian-hermitian-diagonal,lem:gaussian-hermitian-smul,lem:gaussian-hermitian-add} both sides have the same parameters, and \cref{thm:gaussian-hermitian-map-eq} applies. -/)
  (latexEnv := "lemma")]
private theorem map_eq_add [Finite n] {Ω₁ Ω₂ : Type*} {_ : MeasurableSpace Ω₁}
    {_ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {Z : Ω₁ → Matrix n n ℂ} {U : Ω₂ → Matrix n n ℂ}
    {s₁ s₂ : Matrix n n ℝ} {t₁ t₂ : Matrix n n ℂ} (h : IsGaussianHermitian H P s t)
    (hZ : IsGaussianHermitian Z P₁ s₁ t₁) (hU : IsGaussianHermitian U P₂ s₂ t₂) {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ i j, varianceMatrix H P i j = varianceMatrix Z P₁ i j + c * varianceMatrix U P₂ i j)
    (hp : ∀ i j, i ≠ j → ∫ ω, H ω i j * H ω i j ∂P =
      ∫ x, Z x i j * Z x i j ∂P₁ + c * ∫ y, U y i j * U y i j ∂P₂) :
    P.map H = (P₁.prod P₂).map fun x ↦ Z x.1 + √c • U x.2 := by
  have := hZ.isProbabilityMeasure
  have := hU.isProbabilityMeasure
  have hmZ : Measurable Z := .of_eval_matrix _ hZ.measurable
  have hmU : Measurable fun y ↦ √c • U y :=
    .of_eval_matrix _ fun i j ↦ (hU.measurable i j).const_smul √c
  have h₁ := hZ.comp_measurePreserving (measurePreserving_fst (μ := P₁) (ν := P₂))
  have h₂ := (hU.smul √c).comp_measurePreserving (measurePreserving_snd (μ := P₁) (ν := P₂))
  have h₃ := h₁.add h₂ (indepFun_prod hmZ hmU)
  refine h.map_eq (h₃.congr_param (fun i j hij ↦ ?_) (fun i j hij ↦ ?_) fun i ↦ ?_)
  · rw [(h.param_eq.1 i j hij).1, hv, ← (hZ.param_eq.1 i j hij).1, ← (hU.param_eq.1 i j hij).1]
    simp [Real.sq_sqrt hc]
  · rw [(h.param_eq.1 i j hij).2, hp i j hij, ← (hZ.param_eq.1 i j hij).2,
      ← (hU.param_eq.1 i j hij).2, Real.sq_sqrt hc]
    simp
  · rw [h.param_eq.2, hv, ofReal_add, ofReal_mul, ← hZ.param_eq.2, ← hU.param_eq.2,
      Real.sq_sqrt hc]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, real_smul, ofReal_add, ofReal_mul]
    ring

/-- **Splitting off a GUE matrix.** A `q`-full Gaussian Hermitian matrix `H` has the law of
`Z + √q U` with independent `Z` and `U`, where `U` is a GUE matrix and `Z` is again Gaussian with
uncorrelated entries. The matrix `Z` does not depend on `U`. -/
@[blueprint "thm:gue-splitting"
  (title := /-- Splitting off a GUE matrix -/)
  (statement := /-- Let $H$ be a centred Gaussian Hermitian matrix with uncorrelated entries, \cref{def:gaussian-hermitian}, that is $q$-full, \cref{def:full}, with $q\ge0$. There is a centred Gaussian Hermitian matrix $Z$ with uncorrelated entries and $\mathbb E|Z_{ij}|^2=\mathbb E|H_{ij}|^2-\frac qN$ for all $i,j$, $\mathbb EZ_{ij}^2=\mathbb EH_{ij}^2$ for $i\ne j$, such that $H$ has the law of $Z+\sqrt q\,U$ for every GUE matrix $U$, \cref{def:gue}, independent of $Z$. -/)
  (proof := /-- By \cref{lem:full-pseudo-variance}, $|\mathbb EH_{ij}^2|\le\mathbb E|H_{ij}|^2-\frac qN$ for $i\ne j$. Hence \cref{thm:gaussian-hermitian-given-moments} gives $Z$ with $\mathbb EZ_{ij}^2=\mathbb EH_{ij}^2$, and \cref{lem:gaussian-splitting} applies with \cref{lem:gue-variances}. -/)
  (latexEnv := "theorem")]
theorem IsFull.exists_map_eq_add_gue {q : ℝ} (hq : IsFull H P q) (hq0 : 0 ≤ q)
    (h : IsGaussianHermitian H P s t) :
    ∃ (Z : (n × n × Bool → ℝ) → Matrix n n ℂ) (s' : Matrix n n ℝ) (t' : Matrix n n ℂ),
      IsGaussianHermitian Z (stdGaussianMeasure (n × n × Bool)) s' t' ∧
        (∀ i j, varianceMatrix Z (stdGaussianMeasure (n × n × Bool)) i j =
          varianceMatrix H P i j - q / Fintype.card n) ∧
        (∀ i j, i ≠ j →
          ∫ x, Z x i j * Z x i j ∂stdGaussianMeasure (n × n × Bool) = ∫ ω, H ω i j * H ω i j ∂P) ∧
        ∀ {Ω' : Type*} {_ : MeasurableSpace Ω'} {P' : Measure Ω'} {U : Ω' → Matrix n n ℂ},
          IsGUE U P' →
            P.map H =
              ((stdGaussianMeasure (n × n × Bool)).prod P').map fun x ↦ Z x.1 + √q • U x.2 := by
  have := h.isProbabilityMeasure
  have hN : 0 ≤ q / Fintype.card n := by positivity
  obtain ⟨Z, s', t', hZ, h₁, h₂, -⟩ := exists_isGaussianHermitian_of_moments
    (v := of fun i j ↦ varianceMatrix H P i j - q / Fintype.card n)
    (p := of fun i j ↦ ∫ ω, H ω i j * H ω i j ∂P)
    (fun i j ↦ by simp only [of_apply, (moments_symm h.isHermitian i j).1])
    (fun i j _ ↦ (moments_symm h.isHermitian i j).2)
    (fun i j hij ↦ (hq.norm_integral_mul_self_le hij
      (h.hasGaussianLaw.memLp_two_apply i j)).trans (by simp only [of_apply]; linarith))
    (fun i ↦ by simpa using hq.1 i)
  refine ⟨Z, s', t', hZ, h₁, h₂, fun {Ω' _ P' U} hU ↦ map_eq_add h hZ hU.toIsGaussianHermitian hq0
    (fun i j ↦ ?_) fun i j hij ↦ ?_⟩
  · rw [h₁, hU.varianceMatrix_eq, of_apply]; ring
  · rw [h₂ i j hij, ← (hU.param_eq.1 i j hij).2]; simp

/-- **Splitting off a GOE matrix.** Let `H` be a real Gaussian symmetric matrix whose variances are
at least `c` times those of the GOE. Then `H` has the law of `Z + √c U` with independent `Z` and `U`,
where `U` is a GOE matrix and `Z` is again real and Gaussian with uncorrelated entries. -/
@[blueprint "thm:goe-splitting"
  (title := /-- Splitting off a GOE matrix -/)
  (statement := /-- Let $H$ be a real centred Gaussian Hermitian matrix with uncorrelated entries, \cref{def:gaussian-hermitian}, and $c\ge0$ with $\mathbb EH_{ij}^2\ge c\,\frac{1+\delta_{ij}}N$. There is a real centred Gaussian Hermitian matrix $Z$ with uncorrelated entries and $\mathbb EZ_{ij}^2=\mathbb EH_{ij}^2-c\,\frac{1+\delta_{ij}}N$, such that $H$ has the law of $Z+\sqrt c\,U$ for every GOE matrix $U$, \cref{def:goe}, independent of $Z$. -/)
  (proof := /-- \cref{thm:gaussian-hermitian-given-moments} gives $Z$, and \cref{lem:gaussian-splitting} applies with \cref{lem:goe-variances}. -/)
  (latexEnv := "theorem")]
theorem _root_.ProbabilityTheory.IsGaussianHermitian.exists_map_eq_add_goe {c : ℝ} (hc : 0 ≤ c)
    (h : IsGaussianHermitian H P s t) (him : ∀ ω i j, (H ω i j).im = 0)
    (hle : ∀ i j, c * (if i = j then 2 / (Fintype.card n : ℝ) else 1 / Fintype.card n) ≤
      varianceMatrix H P i j) :
    ∃ (Z : (n × n × Bool → ℝ) → Matrix n n ℂ) (s' : Matrix n n ℝ) (t' : Matrix n n ℂ),
      IsGaussianHermitian Z (stdGaussianMeasure (n × n × Bool)) s' t' ∧
        (∀ x i j, (Z x i j).im = 0) ∧
        (∀ i j, varianceMatrix Z (stdGaussianMeasure (n × n × Bool)) i j =
          varianceMatrix H P i j -
          c * if i = j then 2 / (Fintype.card n : ℝ) else 1 / Fintype.card n) ∧
        ∀ {Ω' : Type*} {_ : MeasurableSpace Ω'} {P' : Measure Ω'} {U : Ω' → Matrix n n ℂ},
          IsGOE U P' →
            P.map H =
              ((stdGaussianMeasure (n × n × Bool)).prod P').map fun x ↦ Z x.1 + √c • U x.2 := by
  let v : Matrix n n ℝ := of fun i j ↦ varianceMatrix H P i j -
    c * if i = j then 2 / (Fintype.card n : ℝ) else 1 / Fintype.card n
  have hv0 (i j : n) : 0 ≤ v i j := sub_nonneg.2 (hle i j)
  have hvs (i j : n) : v j i = v i j := by
    simp only [v, of_apply, (moments_symm h.isHermitian i j).1, eq_comm (a := j) (b := i)]
  obtain ⟨Z, s', t', hZ, h₁, h₂, h₃⟩ := exists_isGaussianHermitian_of_moments (v := v)
    (p := of fun i j ↦ (v i j : ℂ)) hvs
    (fun i j _ ↦ by simp only [of_apply, conj_ofReal, hvs i j])
    (fun i j _ ↦ by simp only [of_apply, norm_real, Real.norm_eq_abs, abs_of_nonneg (hv0 i j)]; rfl)
    (fun i ↦ hv0 i i)
  refine ⟨Z, s', t', hZ, h₃ fun _ _ _ ↦ rfl, h₁, fun {Ω' _ P' U} hU ↦ map_eq_add h hZ
    hU.toIsGaussianHermitian hc (fun i j ↦ ?_) fun i j hij ↦ ?_⟩
  · rw [h₁, hU.varianceMatrix_eq]; simp only [v, of_apply]; ring
  · rw [h₂ i j hij, integral_mul_self_of_real him, integral_mul_self_of_real hU.im_eq_zero,
      hU.varianceMatrix_eq]
    simp only [v, of_apply]
    push_cast
    ring

/-- **Splitting off a GOE matrix, uniform lower bound.** If all variances of the real Gaussian matrix
`H` are at least `q / N`, a GOE matrix with factor `√(q / 2)` splits off. The factor is optimal, as
the diagonal variances of the GOE are `2 / N`. -/
@[blueprint "cor:goe-splitting-half"
  (title := /-- Splitting off a GOE matrix, uniform lower bound -/)
  (statement := /-- Let $H$ be a real centred Gaussian Hermitian matrix with uncorrelated entries, \cref{def:gaussian-hermitian}, $q\ge0$ and $\mathbb EH_{ij}^2\ge\frac qN$ for all $i,j$. There is a real centred Gaussian Hermitian matrix $Z$ with uncorrelated entries and $\mathbb EZ_{ij}^2=\mathbb EH_{ij}^2-\frac q2\cdot\frac{1+\delta_{ij}}N$, such that $H$ has the law of $Z+\sqrt{q/2}\,U$ for every GOE matrix $U$, \cref{def:goe}, independent of $Z$. -/)
  (proof := /-- \cref{thm:goe-splitting} with $c=q/2$, as $\frac q2\cdot\frac2N=\frac qN$. -/)
  (latexEnv := "corollary")]
theorem _root_.ProbabilityTheory.IsGaussianHermitian.exists_map_eq_add_goe_half {q : ℝ}
    (hq : 0 ≤ q) (h : IsGaussianHermitian H P s t) (him : ∀ ω i j, (H ω i j).im = 0)
    (hle : ∀ i j, q / Fintype.card n ≤ varianceMatrix H P i j) :
    ∃ (Z : (n × n × Bool → ℝ) → Matrix n n ℂ) (s' : Matrix n n ℝ) (t' : Matrix n n ℂ),
      IsGaussianHermitian Z (stdGaussianMeasure (n × n × Bool)) s' t' ∧
        (∀ x i j, (Z x i j).im = 0) ∧
        (∀ i j, varianceMatrix Z (stdGaussianMeasure (n × n × Bool)) i j =
          varianceMatrix H P i j -
          q / 2 * if i = j then 2 / (Fintype.card n : ℝ) else 1 / Fintype.card n) ∧
        ∀ {Ω' : Type*} {_ : MeasurableSpace Ω'} {P' : Measure Ω'} {U : Ω' → Matrix n n ℂ},
          IsGOE U P' →
            P.map H =
              ((stdGaussianMeasure (n × n × Bool)).prod P').map
                fun x ↦ Z x.1 + √(q / 2) • U x.2 := by
  refine h.exists_map_eq_add_goe (by positivity) him fun i j ↦ le_trans ?_ (hle i j)
  have h0 : 0 ≤ q / Fintype.card n := by positivity
  split_ifs
  · exact le_of_eq (by ring)
  · have e : q / 2 * (1 / (Fintype.card n : ℝ)) = q / Fintype.card n / 2 := by ring
    rw [e]; linarith

end RandomMatrix

end

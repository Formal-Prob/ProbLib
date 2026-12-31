/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import ProbLib.RandomMatrix.Model.GaussianSplitting
public import ProbLib.RandomMatrix.Model.SymmetryClass
public import ProbLib.RandomMatrix.Model.WignerSum

import Architect
import ProbLib.Probability.MatrixBorelSpace

/-!
# Interpolation between a Wigner-type matrix and its Gaussian counterpart

Let `H` be a Wigner-type matrix and `Z` an independent centred Gaussian Hermitian matrix whose
entries have the same variances and pseudo-variances as those of `H`. The matrix
`H_t = e^(-t/2) H + √(1 - e^(-t)) Z` is the matrix Ornstein-Uhlenbeck flow at time `t`, up to
equality in law. All `H_t` have the same variance matrix.

If `H` is `q`-full, then `H_t` has the law of `H'_t + √(t₀) U` with `t₀ = (1 - e^(-t)) q / 2`, where
`U` is a GUE matrix independent of the matrix `H'_t`, which is again of Wigner type. Bounds for
`H'_t` depend only on the bounds for `H`. In the real case `U` is a GOE matrix.

## Main statements

* `RandomMatrix.exists_interpolation_splitting` gives the residual profile in either class.
* `RandomMatrix.exists_isWignerType_interpolation`: the matrices `H_t`.

## Tags

random matrix, Ornstein-Uhlenbeck, Gaussian divisible, Wigner-type matrix
-/

public section

open MeasureTheory ProbabilityTheory
open Matrix (IsFlat)

namespace RandomMatrix

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {H Z : Ω → Matrix n n ℂ} {s : Matrix n n ℝ} {t : Matrix n n ℂ} {μ : ℕ → ℝ}

omit [Fintype n] [DecidableEq n] in
/-- Combinations `a H + b Z` with `a² + b² = 1` of a Wigner-type matrix and an independent matrix with
the same second moments. -/
@[blueprint "lem:wigner-combination"
  (title := /-- Combinations with the same second moments -/)
  (statement := /-- Let $H,Z$ be independent Wigner type matrices, \cref{def:wigner-type}, and $a,b\in\mathbb R$. Then $aH+bZ$ is of Wigner type, with $\mathbb E|\cdot|^2$ and $\mathbb E(\cdot)^2$ of its entries equal to $a^2$ times those of $H$ plus $b^2$ times those of $Z$. If $H$ and $Z$ have relative moment bounds $(\mu_k)$ and $(\nu_k)$, \cref{def:relative-moment-bounds}, then it has the bounds $2^k(|\mu_k|+|\nu_k|)$. -/)
  (proof := /-- \cref{lem:wigner-smul,thm:wigner-add,lem:variance-matrix-smul,lem:variance-matrix-add,lem:moment-bounds-smul,thm:moment-bounds-add}. -/)
  (latexEnv := "lemma")]
private theorem combination [Finite n] {ν : ℕ → ℝ} (h : IsWignerType H P) (hZ : IsWignerType Z P)
    (hind : IndepFun H Z P) (hμ : HasRelativeMomentBounds H P μ)
    (hν : HasRelativeMomentBounds Z P ν) (a b : ℝ) :
    IsWignerType (fun ω ↦ a • H ω + b • Z ω) P ∧
      (∀ i j, varianceMatrix (fun ω ↦ a • H ω + b • Z ω) P i j =
        a ^ 2 * varianceMatrix H P i j + b ^ 2 * varianceMatrix Z P i j) ∧
      (∀ i j, ∫ ω, (a • H ω + b • Z ω) i j * (a • H ω + b • Z ω) i j ∂P =
        (a : ℂ) ^ 2 * ∫ ω, H ω i j * H ω i j ∂P + (b : ℂ) ^ 2 * ∫ ω, Z ω i j * Z ω i j ∂P) ∧
      HasRelativeMomentBounds (fun ω ↦ a • H ω + b • Z ω) P fun k ↦ 2 ^ k * (|μ k| + |ν k|) := by
  have hind' := hind.comp (measurable_const_smul a) (measurable_const_smul b)
  have hv := (h.smul a).varianceMatrix_add (hZ.smul b) hind'
  refine ⟨(h.smul a).add (hZ.smul b) hind', fun i j ↦ ?_, fun i j ↦ ?_,
    (hμ.smul a).add (hν.smul b) (h.smul a) (hZ.smul b) hind'⟩
  · rw [(hv i j).1, (varianceMatrix_smul H P a i j).1, (varianceMatrix_smul Z P b i j).1]
  · rw [(hv i j).2, (varianceMatrix_smul H P a i j).2, (varianceMatrix_smul Z P b i j).2]

/-- The squares of the two coefficients of the interpolation. -/
@[blueprint "lem:interpolation-coefficients"
  (title := /-- Coefficients of the interpolation -/)
  (statement := /-- For $r\ge0$, $(e^{-r/2})^2=e^{-r}$, $(\sqrt{1-e^{-r}})^2=1-e^{-r}$ and $0\le1-e^{-r}\le1$. -/)
  (proof := /-- $0<e^{-r}\le1$. -/)
  (latexEnv := "lemma")]
theorem interpolation_coefficients {r : ℝ} (hr : 0 ≤ r) :
    Real.exp (-r / 2) ^ 2 = Real.exp (-r) ∧
      √(1 - Real.exp (-r)) ^ 2 = 1 - Real.exp (-r) ∧ 0 ≤ 1 - Real.exp (-r) ∧
      1 - Real.exp (-r) ≤ 1 := by
  have h1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  refine ⟨?_, Real.sq_sqrt (by linarith), by linarith, by linarith [Real.exp_pos (-r)]⟩
  rw [← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- **The interpolation between a Wigner-type matrix and its Gaussian counterpart** consists of
Wigner-type matrices with the same variances and pseudo-variances. The moment bounds depend only on
those of `H`. -/
@[blueprint "thm:wigner-gaussian-interpolation"
  (title := /-- Interpolation with the Gaussian counterpart -/)
  (statement := /-- For every sequence $(\mu_k)$ there is a sequence $(\mu'_k)$ with the following property. Let $H$ be of Wigner type, \cref{def:wigner-type}, of any size and with relative moment bounds $(\mu_k)$, \cref{def:relative-moment-bounds}. Let $Z$ be an independent centred Gaussian Hermitian matrix with uncorrelated entries, \cref{def:gaussian-hermitian}, $\mathbb E|z_{ij}|^2=\mathbb E|h_{ij}|^2$ for all $i,j$ and $\mathbb Ez_{ij}^2=\mathbb Eh_{ij}^2$ for $i\ne j$. Then for $r\ge0$ the matrix $H_r=e^{-r/2}H+\sqrt{1-e^{-r}}\,Z$ is of Wigner type, has the same variances and pseudo-variances as $H$, and relative moment bounds $(\mu'_k)$. -/)
  (proof := /-- \cref{lem:wigner-combination} with $a^2+b^2=1$ by \cref{lem:interpolation-coefficients}, and \cref{thm:gaussian-hermitian-wigner-type,thm:gaussian-hermitian-moments} for $Z$. -/)
  (latexEnv := "theorem")]
theorem exists_isWignerType_interpolation (μ : ℕ → ℝ) :
    ∃ μ' : ℕ → ℝ, ∀ {n Ω : Type*} [Fintype n] [DecidableEq n] {_ : MeasurableSpace Ω}
      {P : Measure Ω} {H Z : Ω → Matrix n n ℂ} {s : Matrix n n ℝ} {t : Matrix n n ℂ},
      IsWignerType H P → HasRelativeMomentBounds H P μ → IsGaussianHermitian Z P s t →
      IndepFun H Z P → (∀ i j, varianceMatrix Z P i j = varianceMatrix H P i j) →
      (∀ i j, i ≠ j → ∫ ω, Z ω i j * Z ω i j ∂P = ∫ ω, H ω i j * H ω i j ∂P) →
      ∀ {r : ℝ}, 0 ≤ r →
        IsWignerType (fun ω ↦ Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) P ∧
        (∀ i j, varianceMatrix
          (fun ω ↦ Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) P i j =
            varianceMatrix H P i j) ∧
        (∀ i j, i ≠ j →
          ∫ ω, (Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) i j *
            (Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) i j ∂P =
              ∫ ω, H ω i j * H ω i j ∂P) ∧
        HasRelativeMomentBounds
          (fun ω ↦ Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) P μ' := by
  obtain ⟨ν, hν⟩ := exists_hasRelativeMomentBounds_of_isGaussianHermitian
  refine ⟨fun k ↦ 2 ^ k * (|μ k| + |ν k|), ?_⟩
  intro n Ω _ _ _ P H Z s t h hμ hZ hind hv hp r hr
  obtain ⟨c₁, c₂, -, -⟩ := interpolation_coefficients hr
  obtain ⟨w₁, w₂, w₃, w₄⟩ := combination h hZ.isWignerType hind hμ (hν hZ)
    (Real.exp (-r / 2)) √(1 - Real.exp (-r))
  refine ⟨w₁, fun i j ↦ ?_, fun i j hij ↦ ?_, w₄⟩
  · rw [w₂, c₁, c₂, hv]; ring
  · rw [w₃, hp i j hij, ← Complex.ofReal_pow, ← Complex.ofReal_pow, c₁, c₂]
    push_cast; ring

omit [Fintype n] [DecidableEq n] in
/-- If the independent matrix `Z` splits in law, so does `a H + b Z`. -/
@[blueprint "lem:splitting-independent-sum"
  (title := /-- Splitting one summand -/)
  (statement := /-- Let $H,Z$ be independent random matrices and suppose that $Z$ has the law of $Z'+cU$ with $Z'$ and $U$ independent. Then $aH+bZ$ has the law of $(aH+bZ')+bcU$, where $H,Z',U$ are independent. -/)
  (proof := /-- The law of $(H,Z)$ is the product of the laws of $H$ and of $Z'+cU$. -/)
  (latexEnv := "lemma")]
private theorem map_add_eq [Finite n] {Ω₁ Ω₂ : Type*} {_ : MeasurableSpace Ω₁}
    {_ : MeasurableSpace Ω₂} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Z' : Ω₁ → Matrix n n ℂ} {U : Ω₂ → Matrix n n ℂ} (hH : Measurable H)
    (hZ : Measurable Z) (hZ' : Measurable Z') (hU : Measurable U) (hind : IndepFun H Z P) {c : ℝ}
    (hlaw : P.map Z = (P₁.prod P₂).map fun x ↦ Z' x.1 + c • U x.2) (a b : ℝ) :
    P.map (fun ω ↦ a • H ω + b • Z ω) =
      ((P.prod P₁).prod P₂).map fun x ↦ (a • H x.1.1 + b • Z' x.1.2) + (b * c) • U x.2 := by
  have hsum : Measurable fun x : Ω₁ × Ω₂ ↦ Z' x.1 + c • U x.2 :=
    (hZ'.comp measurable_fst).add ((hU.comp measurable_snd).const_smul c)
  have hG : Measurable fun p : Matrix n n ℂ × Matrix n n ℂ ↦ a • p.1 + b • p.2 :=
    (measurable_fst.const_smul a).add (measurable_snd.const_smul b)
  have h₁ := (indepFun_iff_map_prod_eq_prod_map_map hH.aemeasurable hZ.aemeasurable).1 hind
  have h₂ : (P.map H).prod ((P₁.prod P₂).map fun x ↦ Z' x.1 + c • U x.2) =
      (P.prod (P₁.prod P₂)).map (Prod.map H fun x ↦ Z' x.1 + c • U x.2) :=
    Measure.map_prod_map _ _ hH hsum
  have h₃ := (measurePreserving_prodAssoc P P₁ P₂).map_eq
  calc P.map (fun ω ↦ a • H ω + b • Z ω)
      = (P.map fun ω ↦ (H ω, Z ω)).map fun p ↦ a • p.1 + b • p.2 :=
        (Measure.map_map hG (hH.prodMk hZ)).symm
    _ = (P.prod (P₁.prod P₂)).map ((fun p ↦ a • p.1 + b • p.2) ∘
          Prod.map H fun x ↦ Z' x.1 + c • U x.2) := by
        rw [h₁, hlaw, h₂, Measure.map_map hG (hH.prodMap hsum)]
    _ = _ := by
        rw [← h₃, Measure.map_map (hG.comp (hH.prodMap hsum)) MeasurableEquiv.prodAssoc.measurable]
        congr 1
        ext1 x
        change a • H x.1.1 + b • (Z' x.1.2 + c • U x.2) = _
        rw [smul_add, smul_smul, add_assoc]

omit [Fintype n] [DecidableEq n] in
/-- The common part of the complex and of the real case. -/
@[blueprint "lem:interpolation-splitting"
  (title := /-- Splitting the interpolation -/)
  (statement := /-- Let $H$ be of Wigner type, \cref{def:wigner-type}, with relative moment bounds $(\mu_k)$, \cref{def:relative-moment-bounds}, independent of $Z$, and let $Z$ have the law of $Z'+\sqrt{c}\,U$, where $Z'$ and $U$ are independent and $Z'$ is of Wigner type with relative moment bounds $(\nu_k)$. For $a\in\mathbb R$ and $b\ge0$ there is a Wigner type matrix $H'$, independent of $U$, such that $aH+bZ$ has the law of $H'+\sqrt{b^2c}\,U$. Its variances and pseudo-variances are $a^2$ times those of $H$ plus $b^2$ times those of $Z'$, and it has the relative moment bounds $2^k(|\mu_k|+|\nu_k|)$. -/)
  (proof := /-- $H'=aH+bZ'$ with independent $H$ and $Z'$. Use \cref{lem:splitting-independent-sum,lem:wigner-combination,lem:wigner-comp,lem:entry-integral-comp,lem:moment-bounds-comp}. -/)
  (latexEnv := "lemma")]
private theorem map_combination_eq [Finite n] {Ω₁ : Type*} {_ : MeasurableSpace Ω₁}
    {P₁ : Measure Ω₁} {Z' : Ω₁ → Matrix n n ℂ} {ν : ℕ → ℝ} (h : IsWignerType H P)
    (hZ : Measurable Z) (hZ' : IsWignerType Z' P₁) (hind : IndepFun H Z P)
    (hμ : HasRelativeMomentBounds H P μ) (hν : HasRelativeMomentBounds Z' P₁ ν)
    (a : ℝ) {b c : ℝ} (hb : 0 ≤ b) :
    let H' : Ω × Ω₁ → Matrix n n ℂ := fun x ↦ a • H x.1 + b • Z' x.2
    IsWignerType H' (P.prod P₁) ∧
      (∀ i j, varianceMatrix H' (P.prod P₁) i j =
        a ^ 2 * varianceMatrix H P i j + b ^ 2 * varianceMatrix Z' P₁ i j) ∧
      (∀ i j, ∫ x, H' x i j * H' x i j ∂P.prod P₁ =
        (a : ℂ) ^ 2 * ∫ ω, H ω i j * H ω i j ∂P + (b : ℂ) ^ 2 * ∫ x, Z' x i j * Z' x i j ∂P₁) ∧
      HasRelativeMomentBounds H' (P.prod P₁) (fun k ↦ 2 ^ k * (|μ k| + |ν k|)) ∧
      ∀ {Ω₂ : Type*} {_ : MeasurableSpace Ω₂} {P₂ : Measure Ω₂} {U : Ω₂ → Matrix n n ℂ},
        IsProbabilityMeasure P₂ → Measurable U →
        P.map Z = (P₁.prod P₂).map (fun x ↦ Z' x.1 + √c • U x.2) →
        P.map (fun ω ↦ a • H ω + b • Z ω) =
          ((P.prod P₁).prod P₂).map fun x ↦ H' x.1 + √(b ^ 2 * c) • U x.2 := by
  intro H'
  have := h.iIndep.isProbabilityMeasure
  have := hZ'.iIndep.isProbabilityMeasure
  have hmH : Measurable H := .of_eval_matrix _ h.measurable
  have hmZ' : Measurable Z' := .of_eval_matrix _ hZ'.measurable
  have φ₁ := measurePreserving_fst (μ := P) (ν := P₁)
  have φ₂ := measurePreserving_snd (μ := P) (ν := P₁)
  obtain ⟨w₁, w₂, w₃, w₄⟩ := combination (h.comp_measurePreserving φ₁)
    (hZ'.comp_measurePreserving φ₂) (indepFun_prod hmH hmZ')
    (hμ.comp_measurePreserving h.measurable φ₁) (hν.comp_measurePreserving hZ'.measurable φ₂) a b
  refine ⟨w₁, fun i j ↦ ?_, fun i j ↦ ?_, w₄, fun {Ω₂ _ P₂ U} _ hU hlaw ↦ ?_⟩
  · have e₁ : varianceMatrix (fun x : Ω × Ω₁ ↦ H x.1) (P.prod P₁) i j = varianceMatrix H P i j :=
      integral_entry_comp_measurePreserving φ₁ (h.measurable i j) (f := fun z ↦ ‖z‖ ^ 2)
        (by fun_prop)
    have e₂ : varianceMatrix (fun x : Ω × Ω₁ ↦ Z' x.2) (P.prod P₁) i j = varianceMatrix Z' P₁ i j :=
      integral_entry_comp_measurePreserving φ₂ (hZ'.measurable i j) (f := fun z ↦ ‖z‖ ^ 2)
        (by fun_prop)
    exact (w₂ i j).trans (by rw [e₁, e₂])
  · have e₁ := integral_entry_comp_measurePreserving φ₁ (h.measurable i j) (f := fun z ↦ z * z)
      (by fun_prop)
    have e₂ := integral_entry_comp_measurePreserving φ₂ (hZ'.measurable i j) (f := fun z ↦ z * z)
      (by fun_prop)
    exact (w₃ i j).trans (by rw [e₁, e₂])
  · rw [map_add_eq hmH hZ hmZ' hU hind hlaw a b, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]

/-- **A GUE component in the interpolation.** Let `H` be a `q`-full Wigner-type matrix and `Z` its
Gaussian counterpart. Then `H_r = e^(-r/2) H + √(1 - e^(-r)) Z` has the law of `H' + √(r₀) U` with
`r₀ = (1 - e^(-r)) q / 2` and a GUE matrix `U` independent of `H'`. The matrix `H'` is of Wigner type,
flat with the same constant as `H`, and `q / 2`-full, and its moment bounds depend only on those of
`H`. It does not depend on `U`. -/
@[blueprint "thm:interpolation-gue"
  (title := /-- A GUE component in the interpolation -/)
  (statement := /-- For every sequence $(\mu_k)$ there is a sequence $(\mu'_k)$ with the following property. Let $q\ge0$, let $H$ be a $q$-full Wigner type $N\times N$ matrix, \cref{def:full,def:wigner-type}, flat with constant $C$, \cref{def:flat}, and with relative moment bounds $(\mu_k)$, \cref{def:relative-moment-bounds}. Let $Z$ be an independent centred Gaussian Hermitian matrix with uncorrelated entries, \cref{def:gaussian-hermitian}, and with the variances and pseudo-variances of $H$. Let $r\ge0$ and $r_0=(1-e^{-r})\frac q2$. There is a Wigner type matrix $H'$, flat with constant $C$, $\frac q2$-full, with relative moment bounds $(\mu'_k)$, $\mathbb E|h'_{ij}|^2=\mathbb E|h_{ij}|^2-\frac{r_0}N$ for all $i,j$ and $\mathbb E(h'_{ij})^2=\mathbb Eh_{ij}^2$ for $i\ne j$, such that $e^{-r/2}H+\sqrt{1-e^{-r}}\,Z$ has the law of $H'+\sqrt{r_0}\,U$ for every GUE matrix $U$, \cref{def:gue}, independent of $H'$. -/)
  (proof := /-- $Z$ is $q$-full by \cref{lem:full-second-moments}, hence $\frac q2$-full by \cref{lem:full-mono}. By \cref{thm:gue-splitting} it has the law of $Z'+\sqrt{q/2}\,U$. Apply \cref{lem:interpolation-splitting}, with \cref{thm:gaussian-hermitian-moments,thm:gaussian-hermitian-wigner-type} for $Z'$. As $r_0\le\frac q2$, fullness follows from \cref{lem:full-smaller-variance}. -/)
  (latexEnv := "theorem")]
private theorem exists_map_interpolation_eq_add_gue (μ : ℕ → ℝ) :
    ∃ μ' : ℕ → ℝ, ∀ {n Ω : Type*} [Fintype n] [DecidableEq n] {_ : MeasurableSpace Ω}
      {P : Measure Ω} {H Z : Ω → Matrix n n ℂ} {s : Matrix n n ℝ} {t : Matrix n n ℂ} {C q r : ℝ},
      IsWignerType H P → HasRelativeMomentBounds H P μ → IsFlat (varianceMatrix H P) C →
      IsFull H P q → 0 ≤ q → IsGaussianHermitian Z P s t → IndepFun H Z P →
      (∀ i j, varianceMatrix Z P i j = varianceMatrix H P i j) →
      (∀ i j, i ≠ j → ∫ ω, Z ω i j * Z ω i j ∂P = ∫ ω, H ω i j * H ω i j ∂P) → 0 ≤ r →
      ∃ H' : Ω × (n × n × Bool → ℝ) → Matrix n n ℂ,
        IsWignerType H' (P.prod (stdGaussianMeasure (n × n × Bool))) ∧
        (∀ i j, varianceMatrix H' (P.prod (stdGaussianMeasure (n × n × Bool))) i j =
          varianceMatrix H P i j - (1 - Real.exp (-r)) * (q / 2) / Fintype.card n) ∧
        (∀ i j, i ≠ j → ∫ x, H' x i j * H' x i j ∂P.prod (stdGaussianMeasure (n × n × Bool)) =
          ∫ ω, H ω i j * H ω i j ∂P) ∧
        IsFlat (varianceMatrix H' (P.prod (stdGaussianMeasure (n × n × Bool)))) C ∧
        IsFull H' (P.prod (stdGaussianMeasure (n × n × Bool))) (q / 2) ∧
        HasRelativeMomentBounds H' (P.prod (stdGaussianMeasure (n × n × Bool))) μ' ∧
        ∀ {Ω₂ : Type*} {_ : MeasurableSpace Ω₂} {P₂ : Measure Ω₂} {U : Ω₂ → Matrix n n ℂ},
          IsGUE U P₂ → P.map (fun ω ↦ Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) =
            ((P.prod (stdGaussianMeasure (n × n × Bool))).prod P₂).map
              fun x ↦ H' x.1 + √((1 - Real.exp (-r)) * (q / 2)) • U x.2 := by
  obtain ⟨ν, hν⟩ := exists_hasRelativeMomentBounds_of_isGaussianHermitian
  refine ⟨fun k ↦ 2 ^ k * (|μ k| + |ν k|), ?_⟩
  intro n Ω _ _ _ P H Z s t C q r h hμ hC hq hq0 hZ hind hv hp hr
  obtain ⟨c₁, c₂, c₃, c₄⟩ := interpolation_coefficients hr
  have hZq := hq.congr_moments h.memLp_two hZ.isWignerType.memLp_two hv hp
  obtain ⟨Z', s', t', hZ', v₁, v₂, hlaw⟩ :=
    (hZq.mono (by linarith : q / 2 ≤ q)).exists_map_eq_add_gue (by positivity) hZ
  obtain ⟨w₁, w₂, w₃, w₄, w₅⟩ := map_combination_eq h (.of_eval_matrix _ hZ.measurable)
    hZ'.isWignerType hind hμ (hν hZ') (Real.exp (-r / 2)) (c := q / 2)
    (Real.sqrt_nonneg (1 - Real.exp (-r)))
  set H' : Ω × (n × n × Bool → ℝ) → Matrix n n ℂ :=
    fun x ↦ Real.exp (-r / 2) • H x.1 + √(1 - Real.exp (-r)) • Z' x.2
  have hvar (i j : n) : varianceMatrix H' (P.prod (stdGaussianMeasure (n × n × Bool))) i j =
      varianceMatrix H P i j - (1 - Real.exp (-r)) * (q / 2) / Fintype.card n := by
    rw [w₂, v₁, hv, c₁, c₂]; ring
  have hps (i j : n) (hij : i ≠ j) :
      ∫ x, H' x i j * H' x i j ∂P.prod (stdGaussianMeasure (n × n × Bool)) =
      ∫ ω, H ω i j * H ω i j ∂P := by
    rw [w₃, v₂ i j hij, hp i j hij, ← Complex.ofReal_pow, ← Complex.ofReal_pow, c₁, c₂]
    push_cast; ring
  have hr0 : 0 ≤ (1 - Real.exp (-r)) * (q / 2) := by positivity
  refine ⟨H', w₁, hvar, hps, fun i j ↦ ?_, ?_, w₄, fun {Ω₂ _ P₂ U} hU ↦ ?_⟩
  · rw [hvar]
    have : 0 ≤ (1 - Real.exp (-r)) * (q / 2) / Fintype.card n := by positivity
    linarith [hC i j]
  · refine (hq.sub_of_moments hr0 h.memLp_two w₁.memLp_two (fun i j ↦ (hvar i j).ge) hps).mono ?_
    nlinarith
  · have := w₅ hU.isProbabilityMeasure (.of_eval_matrix _ hU.measurable) (hlaw hU)
    rwa [c₂] at this

/-- **A GOE component in the interpolation.** Let `H` be a real Wigner-type matrix with all variances
at least `q / N`, and `Z` its Gaussian counterpart. Then `H_r = e^(-r/2) H + √(1 - e^(-r)) Z` has the
law of `H' + √(r₀) U` with `r₀ = (1 - e^(-r)) q / 2` and a GOE matrix `U` independent of `H'`. The
matrix `H'` is real, of Wigner type, and flat with the same constant as `H`, and its moment bounds
depend only on those of `H`. Its variances are at least `min (e^(-r)) (1/2) * q / N`, which is
`q / (2 N)` for `r ≤ log 2`. For larger `r` the diagonal variances may be smaller. -/
@[blueprint "thm:interpolation-goe"
  (title := /-- A GOE component in the interpolation -/)
  (statement := /-- For every sequence $(\mu_k)$ there is a sequence $(\mu'_k)$ with the following property. Let $q\ge0$, let $H$ be a real Wigner type $N\times N$ matrix, \cref{def:wigner-type}, with $\mathbb Eh_{ij}^2\ge\frac qN$ for all $i,j$, flat with constant $C$, \cref{def:flat}, and with relative moment bounds $(\mu_k)$, \cref{def:relative-moment-bounds}. Let $Z$ be an independent real centred Gaussian Hermitian matrix with uncorrelated entries, \cref{def:gaussian-hermitian}, and with the variances of $H$. Let $r\ge0$ and $r_0=(1-e^{-r})\frac q2$. There is a real Wigner type matrix $H'$, flat with constant $C$, with relative moment bounds $(\mu'_k)$ and $\mathbb E(h'_{ij})^2=\mathbb Eh_{ij}^2-r_0\frac{1+\delta_{ij}}N\ge\min(e^{-r},\tfrac12)\frac qN$, such that $e^{-r/2}H+\sqrt{1-e^{-r}}\,Z$ has the law of $H'+\sqrt{r_0}\,U$ for every GOE matrix $U$, \cref{def:goe}, independent of $H'$. -/)
  (proof := /-- By \cref{cor:goe-splitting-half}, $Z$ has the law of $Z'+\sqrt{q/2}\,U$. Apply \cref{lem:interpolation-splitting}, with \cref{thm:gaussian-hermitian-moments,thm:gaussian-hermitian-wigner-type} for $Z'$. -/)
  (latexEnv := "theorem")]
private theorem exists_map_interpolation_eq_add_goe (μ : ℕ → ℝ) :
    ∃ μ' : ℕ → ℝ, ∀ {n Ω : Type*} [Fintype n] [DecidableEq n] {_ : MeasurableSpace Ω}
      {P : Measure Ω} {H Z : Ω → Matrix n n ℂ} {s : Matrix n n ℝ} {t : Matrix n n ℂ} {C q r : ℝ},
      IsWignerType H P → (∀ ω i j, (H ω i j).im = 0) → HasRelativeMomentBounds H P μ →
      IsFlat (varianceMatrix H P) C → (∀ i j, q / Fintype.card n ≤ varianceMatrix H P i j) →
      0 ≤ q → IsGaussianHermitian Z P s t → (∀ ω i j, (Z ω i j).im = 0) → IndepFun H Z P →
      (∀ i j, varianceMatrix Z P i j = varianceMatrix H P i j) → 0 ≤ r →
      ∃ H' : Ω × (n × n × Bool → ℝ) → Matrix n n ℂ,
        IsWignerType H' (P.prod (stdGaussianMeasure (n × n × Bool))) ∧
        (∀ x i j, (H' x i j).im = 0) ∧
        (∀ i j, varianceMatrix H' (P.prod (stdGaussianMeasure (n × n × Bool))) i j =
          varianceMatrix H P i j -
          (1 - Real.exp (-r)) * (q / 2) *
            if i = j then 2 / (Fintype.card n : ℝ) else 1 / Fintype.card n) ∧
        IsFlat (varianceMatrix H' (P.prod (stdGaussianMeasure (n × n × Bool)))) C ∧
        (∀ i j, min (Real.exp (-r)) (1 / 2) * q / Fintype.card n ≤
          varianceMatrix H' (P.prod (stdGaussianMeasure (n × n × Bool))) i j) ∧
        HasRelativeMomentBounds H' (P.prod (stdGaussianMeasure (n × n × Bool))) μ' ∧
        ∀ {Ω₂ : Type*} {_ : MeasurableSpace Ω₂} {P₂ : Measure Ω₂} {U : Ω₂ → Matrix n n ℂ},
          IsGOE U P₂ → P.map (fun ω ↦ Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω) =
            ((P.prod (stdGaussianMeasure (n × n × Bool))).prod P₂).map
              fun x ↦ H' x.1 + √((1 - Real.exp (-r)) * (q / 2)) • U x.2 := by
  obtain ⟨ν, hν⟩ := exists_hasRelativeMomentBounds_of_isGaussianHermitian
  refine ⟨fun k ↦ 2 ^ k * (|μ k| + |ν k|), ?_⟩
  intro n Ω _ _ _ P H Z s t C q r h him hμ hC hq hq0 hZ hZim hind hv hr
  obtain ⟨c₁, c₂, c₃, c₄⟩ := interpolation_coefficients hr
  obtain ⟨Z', s', t', hZ', hZ'im, v₁, hlaw⟩ :=
    hZ.exists_map_eq_add_goe_half hq0 hZim fun i j ↦ (hq i j).trans_eq (hv i j).symm
  obtain ⟨w₁, w₂, -, w₄, w₅⟩ := map_combination_eq h (.of_eval_matrix _ hZ.measurable)
    hZ'.isWignerType hind hμ (hν hZ') (Real.exp (-r / 2)) (c := q / 2)
    (Real.sqrt_nonneg (1 - Real.exp (-r)))
  set H' : Ω × (n × n × Bool → ℝ) → Matrix n n ℂ :=
    fun x ↦ Real.exp (-r / 2) • H x.1 + √(1 - Real.exp (-r)) • Z' x.2
  have hvar (i j : n) : varianceMatrix H' (P.prod (stdGaussianMeasure (n × n × Bool))) i j =
      varianceMatrix H P i j - (1 - Real.exp (-r)) * (q / 2) *
        if i = j then 2 / (Fintype.card n : ℝ) else 1 / Fintype.card n := by
    rw [w₂, v₁, hv, c₁, c₂]; ring
  have hN : 0 ≤ q / Fintype.card n := by positivity
  refine ⟨H', w₁, fun x i j ↦ ?_, hvar, fun i j ↦ ?_, fun i j ↦ ?_, w₄, fun {Ω₂ _ P₂ U} hU ↦ ?_⟩
  · simp only [H', Matrix.add_apply, Matrix.smul_apply, Complex.add_im, Complex.smul_im, him,
      hZ'im, smul_zero, add_zero]
  · rw [hvar]
    have : 0 ≤ (1 - Real.exp (-r)) * (q / 2) *
        if i = j then 2 / (Fintype.card n : ℝ) else 1 / Fintype.card n := by
      split_ifs <;> positivity
    linarith [hC i j]
  · rw [hvar, mul_div_assoc]
    have h₁ := hq i j
    split_ifs
    · have h₂ := mul_le_mul_of_nonneg_right (min_le_left (Real.exp (-r)) (1 / 2)) hN
      have e : (1 - Real.exp (-r)) * (q / 2) * (2 / (Fintype.card n : ℝ)) =
          q / Fintype.card n - Real.exp (-r) * (q / Fintype.card n) := by ring
      rw [e]; linarith
    · have h₂ := mul_le_mul_of_nonneg_right (min_le_right (Real.exp (-r)) (1 / 2)) hN
      have h₃ := mul_le_mul_of_nonneg_right c₄ hN
      have e : (1 - Real.exp (-r)) * (q / 2) * (1 / (Fintype.card n : ℝ)) =
          (1 - Real.exp (-r)) * (q / Fintype.card n) / 2 := by ring
      rw [e]; linarith
  · have := w₅ hU.isProbabilityMeasure (.of_eval_matrix _ hU.measurable) (hlaw hU)
    rwa [c₂] at this

/-! ### Splitting in a prescribed symmetry class -/

/-- Split off any independent Gaussian ensemble of the given class up to time `log 2`.
The residual variance subtracts the actual Gaussian profile, including the GOE diagonal. -/
@[blueprint "prop:interpolation-splitting"
  (title := /-- Splitting of the interpolated matrix -/)
  (statement := /-- Given $\mu$, there is $\mu'$ with the following property. Let $H$ satisfy \cref{def:primitive-wigner-type,def:full-in-class} with $C,q,1,\mu$ in class $\beta$. Let $Z$ be independent Gaussian Hermitian noise \cref{def:gaussian-hermitian} with matching variances and off-diagonal pseudo-variances, real if $\beta=1$. For any $G$ of class $\beta$ in \cref{def:gaussian-ensemble-beta} and $0\le r\le\log 2$, set $t=(1-e^{-r})q/2$. There is $H'$ on the product with \cref{def:standard-gaussian-measure} satisfying \cref{def:primitive-wigner-type} with $C,q/2,1,\mu'$, real if $\beta=1$, with variance matrix $s(H')=s(H)-t s(G)$ in \cref{def:variance-matrix}. Then $e^{-r/2}H+\sqrt{1-e^{-r}}Z$ has the law of $H'+\sqrt tG$ on the independent product. -/)
  (proof := /-- Apply \cref{thm:interpolation-gue,thm:interpolation-goe,lem:gue-variances,lem:goe-variances} and take the larger moment bounds. Use \cref{lem:primitive-from-symmetry-class} for the GUE and $e^{-r}\ge1/2$ with \cref{lem:primitive-wigner-type-lower-bound} for the GOE. Measurability follows from \cref{lem:gaussian-ensemble-measurable}. -/)
  (latexEnv := "proposition")]
theorem exists_interpolation_splitting.{u, v, w} (μ : ℕ → ℝ) :
    ∃ μ' : ℕ → ℝ, ∀ {n : Type u} {Ω : Type v} {Ω' : Type w} [Fintype n] [DecidableEq n]
      [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
      {H Z : Ω → Matrix n n ℂ} {G : Ω' → Matrix n n ℂ} {s : Matrix n n ℝ}
      {τ : Matrix n n ℂ} {C q r β : ℝ}, IsPrimitiveWignerType H P C q 1 μ →
      IsFullInClass H P q β → IsGaussianHermitian Z P s τ →
      (β = 1 → ∀ ω i j, (Z ω i j).im = 0) → IndepFun H Z P →
      (∀ i j, varianceMatrix Z P i j = varianceMatrix H P i j) →
      (∀ i j, i ≠ j → ∫ x, Z x i j * Z x i j ∂P = ∫ x, H x i j * H x i j ∂P) →
      IsGaussianEnsemble G P' β → 0 ≤ r → r ≤ Real.log 2 →
      let t := (1 - Real.exp (-r)) * (q / 2)
      let Q := P.prod (stdGaussianMeasure (n × n × Bool))
      ∃ H' : Ω × (n × n × Bool → ℝ) → Matrix n n ℂ,
        IsPrimitiveWignerType H' Q C (q / 2) 1 μ' ∧
        (β = 1 → ∀ ω i j, (H' ω i j).im = 0) ∧
        (∀ i j, varianceMatrix H' Q i j =
          varianceMatrix H P i j - t * varianceMatrix G P' i j) ∧
        IdentDistrib (fun ω ↦ Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω)
          (fun x ↦ H' x.1 + √t • G x.2) P (Q.prod P') := by
  obtain ⟨μ₂, gue⟩ := exists_map_interpolation_eq_add_gue.{u, v, w} μ
  obtain ⟨μ₁, goe⟩ := exists_map_interpolation_eq_add_goe.{u, v, w} μ
  refine ⟨fun k ↦ max (μ₂ k) (μ₁ k), ?_⟩
  intro n Ω Ω' _ _ _ _ P P' H Z G s τ C q r β hH hclass hZ hreal hind hv hp hG hr hr' t Q
  have hq := hH.isUniformlyPrimitive.pos
  have hX : Measurable fun ω ↦ Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω :=
    ((Measurable.of_eval_matrix H hH.isWignerType.measurable).const_smul (Real.exp (-r / 2))).add
      ((Measurable.of_eval_matrix Z hZ.measurable).const_smul √(1 - Real.exp (-r)))
  have hY {H' : Ω × (n × n × Bool → ℝ) → Matrix n n ℂ} (hW : IsWignerType H' Q) :
      Measurable fun x : (Ω × (n × n × Bool → ℝ)) × Ω' ↦ H' x.1 + √t • G x.2 :=
    ((Measurable.of_eval_matrix H' hW.measurable).comp measurable_fst).add
      ((hG.measurable.comp measurable_snd).const_smul √t)
  rcases hclass with ⟨rfl, hfull⟩ | ⟨rfl, hre, hlow⟩
  · -- The GUE removes exactly t / N from every variance.
    obtain ⟨H', hW, hvar, -, hflat, hfull', hmom, hlaw⟩ :=
      gue hH.isWignerType hH.moments hH.isFlat hfull hq.le hZ hind hv hp hr
    have hU : IsGUE G P' := (hG.resolve_left (by norm_num)).2
    refine ⟨H', (show IsFullInClass H' Q (q / 2) 2 from .inl ⟨rfl, hfull'⟩).isPrimitiveWignerType
      (by positivity) hW hflat ?_, by norm_num, ?_,
      hX.aemeasurable, (hY hW).aemeasurable, hlaw hU⟩
    · intro k i j
      exact ⟨(hmom k i j).1, (hmom k i j).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
    · intro i j
      rw [hU.varianceMatrix_eq, ← div_eq_mul_inv]
      exact hvar i j
  · -- The GOE removes twice as much on the diagonal.
    obtain ⟨H', hW, hre', hvar, hflat, hmin, hmom, hlaw⟩ :=
      goe hH.isWignerType hre hH.moments hH.isFlat hlow hq.le hZ (hreal rfl) hind hv hr
    have hU : IsGOE G P' := (hG.resolve_right (by norm_num)).2
    refine ⟨H', .of_div_card_le (by positivity) hW hflat ?_ ?_, fun _ ↦ hre',
      fun i j ↦ by rw [hU.varianceMatrix_eq]; exact hvar i j,
      hX.aemeasurable, (hY hW).aemeasurable, hlaw hU⟩
    · intro i j
      refine le_trans (le_of_eq ?_) (hmin i j)
      rw [min_eq_right]
      · ring
      · rw [Real.exp_neg, one_div]
        gcongr
        exact (Real.le_log_iff_exp_le two_pos).1 hr'
    · intro k i j
      exact ⟨(hmom k i j).1, (hmom k i j).2.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

/-- The Gaussian profile added at variance `t` differs from the constant increment `t / N`
by at most `t / N` in absolute row sums. -/
-- leanbrowse: supporting = Gaussian profile perturbation
@[blueprint "lem:gaussian-reference-distance"
  (title := /-- Row error after Gaussian addition -/)
  (statement := /-- For $G$ as in \cref{def:gaussian-ensemble-beta}, $t\ge0$ and $s'=s-t s(G)$ with $s(G)$ from \cref{def:variance-matrix}, each row satisfies $\sum_j|s_{ij}-(s'_{ij}+t/N)|\le t/N$. -/)
  (proof := /-- Factor out $t$ and apply \cref{lem:gaussian-ensemble-variance}. -/)
  (latexEnv := "lemma")]
theorem IsGaussianEnsemble.variance_row_error {β t : ℝ} {s' : Matrix n n ℝ}
    (hG : IsGaussianEnsemble H P β) (ht : 0 ≤ t)
    (hv : ∀ i j, s' i j = s i j - t * varianceMatrix H P i j) (i : n) :
    ∑ j, |s i j - (s' i j + t / Fintype.card n)| ≤ t / Fintype.card n := by
  rw [div_eq_mul_inv t]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hG.varianceMatrix_bounds.2 i) ht)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ le_of_eq ?_
  rw [hv, ← abs_of_nonneg ht, ← abs_mul]
  simp only [abs_of_nonneg ht]
  congr 1
  ring

end RandomMatrix

end

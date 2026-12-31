/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Gaussian.WignerMatrix

import Architect
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration

/-!
# Existence of Gaussian Hermitian matrices

A centred Gaussian Hermitian matrix with uncorrelated entries exists for all parameters that satisfy
the obvious constraints. All matrices are constructed on `n × n × Bool → ℝ` with the product of
standard Gaussian measures.

## Main definitions

* `ProbabilityTheory.stdGaussianMeasure`: the standard Gaussian measure on `ι → ℝ`.

## Main statements

* `ProbabilityTheory.exists_isGaussianHermitian`: existence.
* `ProbabilityTheory.IsGaussianHermitian.congr_param`: on the diagonal only the sum of the two
  parameters matters.
* `ProbabilityTheory.IsGaussianHermitian.comp_measurePreserving`: change of the probability space.

## Tags

random matrix, Gaussian measure
-/

@[expose] public section

open MeasureTheory Complex Matrix
open scoped ComplexConjugate

namespace ProbabilityTheory

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {H : Ω → Matrix n n ℂ} {s : Matrix n n ℝ} {t : Matrix n n ℂ}

omit [Fintype n] in
/-- On the diagonal only `s i i + t i i` matters. -/
@[blueprint "lem:gaussian-hermitian-diagonal"
  (title := /-- Diagonal parameters -/)
  (statement := /-- If $H$ has parameters $(s,t)$ as in \cref{def:gaussian-hermitian}, and $(s',t')$ agrees with $(s,t)$ off the diagonal and satisfies $s'_{ii}+t'_{ii}=s_{ii}+t_{ii}$, then $H$ has parameters $(s',t')$. -/)
  (proof := /-- The second moments of \cref{def:gaussian-hermitian} are the same. -/)
  (latexEnv := "lemma")]
theorem IsGaussianHermitian.congr_param (h : IsGaussianHermitian H P s t)
    {s' : Matrix n n ℝ} {t' : Matrix n n ℂ} (hs : ∀ i j, i ≠ j → s' i j = s i j)
    (ht : ∀ i j, i ≠ j → t' i j = t i j) (hd : ∀ i, (s' i i : ℂ) + t' i i = s i i + t i i) :
    IsGaussianHermitian H P s' t' where
  isHermitian := h.isHermitian
  measurable := h.measurable
  hasGaussianLaw := h.hasGaussianLaw
  integral_eq_zero := h.integral_eq_zero
  integral_mul i j k l := by
    rw [h.integral_mul]
    by_cases hij : i = j
    · subst hij
      by_cases h₁ : i = l ∧ i = k
      · rw [ite_eq_left h₁, ite_eq_left h₁.symm, ite_eq_left h₁, ite_eq_left h₁.symm, hd]
      · have h₂ : ¬(i = k ∧ i = l) := fun h ↦ h₁ h.symm
        simp only [ite_eq_right h₁, ite_eq_right h₂]
    · rw [hs i j hij, ht i j hij]

omit [Fintype n] in
/-- Parameters are preserved when the matrix is composed with a measure preserving map. -/
@[blueprint "lem:gaussian-hermitian-comp"
  (title := /-- Gaussian Hermitian matrices on another probability space -/)
  (statement := /-- If $H$ has parameters $(s,t)$ as in \cref{def:gaussian-hermitian} and $\varphi$ is measure preserving, then $H\circ\varphi$ has parameters $(s,t)$. -/)
  (proof := /-- $H\circ\varphi$ and $H$ have the same law. -/)
  (latexEnv := "lemma")]
theorem IsGaussianHermitian.comp_measurePreserving {Ω' : Type*}
    {_ : MeasurableSpace Ω'} {P' : Measure Ω'} {φ : Ω' → Ω} (h : IsGaussianHermitian H P s t)
    (hφ : MeasurePreserving φ P' P) : IsGaussianHermitian (fun x ↦ H (φ x)) P' s t where
  isHermitian x := h.isHermitian (φ x)
  measurable i j := (h.measurable i j).comp hφ.measurable
  hasGaussianLaw := by
    have hp : HasGaussianLaw (fun ω i j ↦ H ω i j) P := h.hasGaussianLaw
    have hm : Measurable fun ω i j ↦ H ω i j :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ h.measurable i j
    have h1 : P'.map ((fun ω i j ↦ H ω i j) ∘ φ) = P.map fun ω i j ↦ H ω i j := by
      rw [← Measure.map_map hm hφ.measurable, hφ.map_eq]
    have h2 : HasGaussianLaw ((fun ω i j ↦ H ω i j) ∘ φ) P' :=
      ⟨(hm.comp hφ.measurable).aemeasurable, h1 ▸ hp.isGaussian_map⟩
    exact h2
  integral_eq_zero i j := by
    rw [← h.integral_eq_zero i j, ← hφ.map_eq, integral_map hφ.measurable.aemeasurable
      (h.measurable i j).aestronglyMeasurable]
  integral_mul i j k l := by
    have hm : Measurable fun ω ↦ H ω i j * H ω k l := (h.measurable i j).mul (h.measurable k l)
    rw [← h.integral_mul i j k l, ← hφ.map_eq, integral_map hφ.measurable.aemeasurable
      hm.aestronglyMeasurable]

/-- Two complex numbers with prescribed sums of squares and of absolute squares. -/
@[blueprint "lem:two-coefficients"
  (title := /-- Coefficients with prescribed second moments -/)
  (statement := /-- Let $a\in\mathbb R$, $b\in\mathbb C$ with $|b|\le a$. There are $\alpha,\beta\in\mathbb C$ with $\alpha^2+\beta^2=\frac b2$ and $|\alpha|^2+|\beta|^2=\frac a2$. If $b=a$, one can take $\alpha$ real and $\beta=0$. -/)
  (proof := /-- Write $b=|b|w^2$ with $|w|=1$ and put $\alpha=\frac w2\sqrt{a+|b|}$, $\beta=\frac{\mathrm iw}2\sqrt{a-|b|}$. -/)
  (latexEnv := "lemma")]
private theorem exists_coefficients {a : ℝ} {b : ℂ} (hab : ‖b‖ ≤ a) :
    ∃ α β : ℂ, α * α + β * β = b / 2 ∧ α * conj α + β * conj β = a / 2 ∧
      (b = a → α.im = 0 ∧ β = 0) := by
  by_cases hba : b = a
  · have ha : 0 ≤ a := (norm_nonneg b).trans hab
    have h2 : ((√(a / 2) : ℝ) : ℂ) * (√(a / 2) : ℝ) = a / 2 := by
      rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
    exact ⟨(√(a / 2) : ℝ), 0, by rw [h2, hba]; simp, by rw [conj_ofReal, h2]; simp,
      fun _ ↦ ⟨ofReal_im _, rfl⟩⟩
  set w : ℂ := exp ((arg b / 2 : ℝ) * I)
  have hw : w * conj w = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; simp
  have hww : (‖b‖ : ℂ) * (w * w) = b := by
    rw [← exp_add, ← add_mul]
    convert norm_mul_exp_arg_mul_I b using 4
    push_cast; ring
  have hp : ((√(a + ‖b‖) : ℝ) : ℂ) * (√(a + ‖b‖) : ℝ) = a + ‖b‖ := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by linarith [norm_nonneg b])]; push_cast; rfl
  have hm : ((√(a - ‖b‖) : ℝ) : ℂ) * (√(a - ‖b‖) : ℝ) = a - ‖b‖ := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by linarith)]; push_cast; rfl
  refine ⟨w / 2 * (√(a + ‖b‖) : ℝ), I * w / 2 * (√(a - ‖b‖) : ℝ), ?_, ?_, fun h ↦ absurd h hba⟩
  · linear_combination (w * w / 4) * hp + (I * I * w * w / 4) * hm + hww / 2 +
      (w * w * (a - ‖b‖) / 4) * I_mul_I
  · simp only [map_mul, map_div₀, conj_ofReal, conj_I, map_ofNat]
    linear_combination (w * conj w / 4) * hp - (I * I * w * conj w / 4) * hm + (a / 2) * hw -
      (w * conj w * (a - ‖b‖) / 4) * I_mul_I

/-- The standard Gaussian measure on `ι → ℝ`, for a finite type `ι`: the product of the measures
`gaussianReal 0 1`, that is, the law of a family of independent standard Gaussian variables. For
empty `ι` it is the Dirac measure at the only point of `ι → ℝ`. Mathlib's
`ProbabilityTheory.stdGaussian` is the corresponding measure on a finite-dimensional inner product
space; on `EuclideanSpace ℝ ι` it is the image of this measure under `WithLp.toLp 2`, see
`ProbabilityTheory.map_pi_eq_stdGaussian`. The matrices of this file are constructed with
`ι = n × n × Bool`. -/
@[blueprint "def:standard-gaussian-measure"
  (title := /-- Standard Gaussian measure -/)
  (statement := /-- For a finite set $\iota$, the standard Gaussian measure on $\mathbb R^\iota$ is the law of a family of independent standard Gaussian variables indexed by $\iota$. The space for Gaussian matrices with index set $n$ is $\mathbb R^\iota$ with $\iota=n\times n\times\{0,1\}$ and this measure; its coordinates are written $g_{ij}^{(0)},g_{ij}^{(1)}$. -/)]
noncomputable abbrev stdGaussianMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

/-- The coordinates are jointly Gaussian with the identity as covariance matrix. -/
@[blueprint "lem:gaussian-matrix-space"
  (title := /-- Coordinates of the Gaussian space -/)
  (statement := /-- Under the measure of \cref{def:standard-gaussian-measure} the identity is a Gaussian vector and the coordinates are centred and orthonormal. -/)
  (proof := /-- Independent Gaussian variables are jointly Gaussian. -/)
  (latexEnv := "lemma")]
private theorem coordinates {ι : Type*} [Fintype ι] [DecidableEq ι] :
    HasGaussianLaw (fun x : ι → ℝ ↦ x) (stdGaussianMeasure ι) ∧
      (∀ a, ∫ x, x a ∂stdGaussianMeasure ι = 0) ∧
      ∀ a b, ∫ x, x a * x b ∂stdGaussianMeasure ι = if a = b then 1 else 0 := by
  have hm (a : ι) : Measurable fun x : ι → ℝ ↦ x a := measurable_pi_apply a
  have hind : iIndepFun (fun (a : ι) (x : ι → ℝ) ↦ x a)
      (stdGaussianMeasure ι) := iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id
  have hlaw (a : ι) :
      (stdGaussianMeasure ι).map (fun x ↦ x a) = gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ ↦ gaussianReal 0 1) a).map_eq
  have hG (a : ι) : HasGaussianLaw (fun x : ι → ℝ ↦ x a)
      (stdGaussianMeasure ι) := ⟨(hm a).aemeasurable, by rw [hlaw]; infer_instance⟩
  have h0 (a : ι) : ∫ x, x a ∂stdGaussianMeasure ι = 0 := by
    have := integral_map (μ := stdGaussianMeasure ι) (φ := fun x ↦ x a) (hm a).aemeasurable
      (f := fun y : ℝ ↦ y) (by fun_prop)
    rw [← this, hlaw]
    exact integral_id_gaussianReal
  refine ⟨hind.hasGaussianLaw hG, h0, fun a b ↦ ?_⟩
  split_ifs with hab
  · subst hab
    have := integral_map (μ := stdGaussianMeasure ι) (φ := fun x ↦ x a) (hm a).aemeasurable
      (f := fun y : ℝ ↦ y * y) (by fun_prop)
    rw [← this, hlaw]
    have hv := variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
    simpa [sq] using hv.symm
  · rw [IndepFun.integral_fun_mul_eq_mul_integral (hind.indepFun hab)
      (hm a).aestronglyMeasurable (hm b).aestronglyMeasurable, h0, zero_mul]

/-- Second moments of complex linear combinations of the coordinates. -/
@[blueprint "lem:gaussian-matrix-space-forms"
  (title := /-- Linear forms on the Gaussian space -/)
  (statement := /-- Under the measure of \cref{def:standard-gaussian-measure}, $\mathbb E\sum_ac_ax_a=0$ and $\mathbb E\big[\sum_ac_ax_a\sum_bd_bx_b\big]=\sum_ac_ad_a$ for complex coefficients. -/)
  (proof := /-- Expand and use \cref{lem:gaussian-matrix-space}. -/)
  (latexEnv := "lemma")]
private theorem integral_linear_forms {ι : Type*} [Fintype ι] (c d : ι → ℂ) :
    ∫ x, ∑ a, c a * x a ∂stdGaussianMeasure ι = 0 ∧
      ∫ x, (∑ a, c a * x a) * (∑ b, d b * x b) ∂stdGaussianMeasure ι = ∑ a, c a * d a := by
  classical
  obtain ⟨hG, h0, h2⟩ := coordinates (ι := ι)
  have hL (a : ι) :
      MemLp (fun x : ι → ℝ ↦ (x a : ℂ)) 2 (stdGaussianMeasure ι) :=
    (hG.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) a)).memLp_two.ofReal
  have hi (a : ι) : Integrable (fun x : ι → ℝ ↦ c a * (x a : ℂ))
      (stdGaussianMeasure ι) := ((hL a).integrable one_le_two).const_mul _
  have hij (a b : ι) : Integrable
      (fun x : ι → ℝ ↦ c a * (x a : ℂ) * (d b * x b)) (stdGaussianMeasure ι) :=
    ((hL a).const_mul _).integrable_mul ((hL b).const_mul _)
  constructor
  · rw [integral_finsetSum _ fun a _ ↦ hi a]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [integral_const_mul, integral_complex_ofReal, h0, ofReal_zero, mul_zero]
  · simp only [Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hij a b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ hij a b]
    have e (b : ι) : ∫ x : ι → ℝ, c a * (x a : ℂ) * (d b * x b)
        ∂stdGaussianMeasure ι = if a = b then c a * d b else 0 := by
      have e' (x : ι → ℝ) : c a * (x a : ℂ) * (d b * x b) =
          c a * d b * ((x a * x b : ℝ) : ℂ) := by push_cast; ring
      simp only [e']
      rw [integral_const_mul, integral_complex_ofReal, h2]
      split_ifs <;> simp
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A sum over the index set of the Gaussian space that only sees two pairs of indices. -/
@[blueprint "lem:gaussian-matrix-space-sum"
  (title := /-- Sums over one pair of indices -/)
  (statement := /-- For pairs $p,q$ of indices, $\sum_{(a,b)}1_{a=p}u_b\,1_{a=q}v_b=1_{p=q}(u_0v_0+u_1v_1)$, where $a$ runs over all pairs and $b\in\{0,1\}$. -/)
  (proof := /-- Only $a=p$ contributes. -/)
  (latexEnv := "lemma")]
private theorem sum_ite_mul_ite (p q : n × n) (u v : Bool → ℂ) :
    ∑ a : n × n × Bool, (if (a.1, a.2.1) = p then u a.2.2 else 0) *
      (if (a.1, a.2.1) = q then v a.2.2 else 0) =
        if p = q then u false * v false + u true * v true else 0 := by
  obtain ⟨i, j⟩ := p
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun x _ hx ↦ ?_) (by simp),
    Fintype.sum_prod_type, Finset.sum_eq_single j (fun x _ hx ↦ ?_) (by simp), Fintype.sum_bool]
  · by_cases h : (i, j) = q
    · simp [h, add_comm]
    · simp [h]
  · simp [hx]
  · simp [hx]

/-- Second moments of the entries of `Z + Z*` in terms of the coefficients of `Z`. -/
@[blueprint "lem:gaussian-hermitian-coefficients"
  (title := /-- Second moments of the construction -/)
  (statement := /-- Let $s_{ji}=s_{ij}$, $t_{ji}=\overline{t_{ij}}$, and let $\gamma_{ij}\in\mathbb C^2$ satisfy $\sum_b\gamma_{ij,b}^2=\frac12t_{ij}$ and $\sum_b|\gamma_{ij,b}|^2=\frac12s_{ij}$. The coefficient vectors $c_{ij}=1_{(i,j)}\gamma_{ij}+1_{(j,i)}\overline{\gamma_{ji}}$ satisfy $\sum_ac_{ij,a}c_{kl,a}=s_{ij}1_{(i,j)=(l,k)}+t_{ij}1_{(i,j)=(k,l)}$. -/)
  (proof := /-- Expand into four sums and apply \cref{lem:gaussian-matrix-space-sum} to each. -/)
  (latexEnv := "lemma")]
private theorem sum_coeff_mul_coeff (hs : ∀ i j, s j i = s i j) (ht : ∀ i j, t j i = conj (t i j))
    {γ : n → n → Bool → ℂ}
    (h₁ : ∀ i j, γ i j false * γ i j false + γ i j true * γ i j true = t i j / 2)
    (h₂ : ∀ i j, γ i j false * conj (γ i j false) + γ i j true * conj (γ i j true) = s i j / 2)
    (i j k l : n) :
    ∑ a : n × n × Bool, ((if (a.1, a.2.1) = (i, j) then γ i j a.2.2 else 0) +
        if (a.1, a.2.1) = (j, i) then conj (γ j i a.2.2) else 0) *
      ((if (a.1, a.2.1) = (k, l) then γ k l a.2.2 else 0) +
        if (a.1, a.2.1) = (l, k) then conj (γ l k a.2.2) else 0) =
      (if i = l ∧ j = k then (s i j : ℂ) else 0) + if i = k ∧ j = l then t i j else 0 := by
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  rw [sum_ite_mul_ite (i, j) (k, l) (γ i j) (γ k l),
    sum_ite_mul_ite (j, i) (k, l) (fun b ↦ conj (γ j i b)) (γ k l),
    sum_ite_mul_ite (i, j) (l, k) (γ i j) (fun b ↦ conj (γ l k b)),
    sum_ite_mul_ite (j, i) (l, k) (fun b ↦ conj (γ j i b)) (fun b ↦ conj (γ l k b))]
  simp only [Prod.mk.injEq]
  have e₁ : (if i = k ∧ j = l then γ i j false * γ k l false + γ i j true * γ k l true else 0) =
      if i = k ∧ j = l then t i j / 2 else 0 := by
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; exact h₁ i j
    · rfl
  have e₂ : (if i = l ∧ j = k then γ i j false * conj (γ l k false) +
      γ i j true * conj (γ l k true) else 0) =
      if i = l ∧ j = k then (s i j / 2 : ℂ) else 0 := by
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; exact h₂ i j
    · rfl
  have e₃ : (if j = k ∧ i = l then conj (γ j i false) * γ k l false +
      conj (γ j i true) * γ k l true else 0) =
      if i = l ∧ j = k then (s i j / 2 : ℂ) else 0 := by
    simp only [and_comm (a := j = k) (b := i = l)]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rw [← hs i j, ← h₂ j i]
      ring
    · rfl
  have e₄ : (if j = l ∧ i = k then conj (γ j i false) * conj (γ l k false) +
      conj (γ j i true) * conj (γ l k true) else 0) =
      if i = k ∧ j = l then t i j / 2 else 0 := by
    simp only [and_comm (a := j = l) (b := i = k)]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rw [ht j i, ← map_mul, ← map_mul, ← map_add]
      rw [h₁ j i, map_div₀, map_ofNat]
    · rfl
  rw [e₁, e₂, e₃, e₄]
  split_ifs <;> ring

/-- **Existence.** For parameters with `s` symmetric, `t` Hermitian and `‖t i j‖ ≤ s i j` there is a
centred Gaussian Hermitian matrix with these parameters. If `s = t`, its entries are real. -/
@[blueprint "thm:gaussian-hermitian-existence"
  (title := /-- Existence of Gaussian Hermitian matrices -/)
  (statement := /-- Let $s$ be a real and $t$ a complex matrix with $s_{ji}=s_{ij}$, $t_{ji}=\overline{t_{ij}}$ and $|t_{ij}|\le s_{ij}$ for all $i,j$. On the space of \cref{def:standard-gaussian-measure} there is a centred Gaussian Hermitian matrix with parameters $(s,t)$, \cref{def:gaussian-hermitian}. If $s=t$, it can be chosen with real entries. -/)
  (proof := /-- Put $Z_{ij}=\alpha_{ij}g^{(0)}_{ij}+\beta_{ij}g^{(1)}_{ij}$ with $\alpha_{ij},\beta_{ij}$ from \cref{lem:two-coefficients} for $a=s_{ij}$, $b=t_{ij}$, and $H=Z+Z^*$. Compute the second moments with \cref{lem:gaussian-matrix-space-forms,lem:gaussian-hermitian-coefficients}. -/)
  (latexEnv := "theorem")]
theorem exists_isGaussianHermitian (hs : ∀ i j, s j i = s i j) (ht : ∀ i j, t j i = conj (t i j))
    (hst : ∀ i j, ‖t i j‖ ≤ s i j) :
    ∃ H : (n × n × Bool → ℝ) → Matrix n n ℂ,
      IsGaussianHermitian H (stdGaussianMeasure (n × n × Bool)) s t ∧
      ((∀ i j, t i j = s i j) → ∀ x i j, (H x i j).im = 0) := by
  choose α β h₁ h₂ h₃ using fun i j ↦ exists_coefficients (hst i j)
  let γ (i j : n) (b : Bool) : ℂ := if b then β i j else α i j
  -- The coefficients of the entry `(i, j)`.
  let c (i j : n) (a : n × n × Bool) : ℂ :=
    (if (a.1, a.2.1) = (i, j) then γ i j a.2.2 else 0) +
      if (a.1, a.2.1) = (j, i) then conj (γ j i a.2.2) else 0
  have hcc (i j : n) (a : n × n × Bool) : conj (c j i a) = c i j a := by
    simp only [c, map_add]
    rw [add_comm]
    congr 1 <;> split_ifs <;> simp
  have hc2 (i j k l : n) : ∑ a, c i j a * c k l a =
      (if i = l ∧ j = k then (s i j : ℂ) else 0) + if i = k ∧ j = l then t i j else 0 :=
    sum_coeff_mul_coeff hs ht h₁ h₂ i j k l
  let T : (n × n × Bool → ℝ) →ₗ[ℝ] (n → n → ℂ) :=
    { toFun := fun x i j ↦ ∑ a, c i j a * x a
      map_add' := fun x y ↦ by
        funext i j; simp only [Pi.add_apply, ofReal_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        funext i j
        simp only [Pi.smul_apply, smul_eq_mul, ofReal_mul, RingHom.id_apply, real_smul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring }
  refine ⟨fun x ↦ T x, ⟨fun x ↦ ?_, fun i j ↦ ?_, ?_, fun i j ↦ ?_, fun i j k l ↦ ?_⟩,
    fun h x i j ↦ ?_⟩
  · ext i j
    change conj (∑ a, c j i a * (x a : ℂ)) = ∑ a, c i j a * (x a : ℂ)
    simp only [map_sum, map_mul, hcc, conj_ofReal]
  · change Measurable fun x : n × n × Bool → ℝ ↦ ∑ a, c i j a * (x a : ℂ)
    fun_prop
  · exact (coordinates (ι := n × n × Bool)).1.map_fun T.toContinuousLinearMap
  · exact (integral_linear_forms (c i j) 0).1
  · exact (integral_linear_forms (c i j) (c k l)).2.trans (hc2 i j k l)
  · have hγ (i j : n) (b : Bool) : (γ i j b).im = 0 := by
      cases b
      · exact (h₃ i j (h i j)).1
      · simp [γ, (h₃ i j (h i j)).2]
    have hcr (a : n × n × Bool) : (c i j a).im = 0 := by
      simp only [c]
      split_ifs <;> simp [hγ]
    change (∑ a, c i j a * (x a : ℂ)).im = 0
    simp [im_sum, hcr]

end ProbabilityTheory

end

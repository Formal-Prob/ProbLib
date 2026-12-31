/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Gaussian.WignerMatrix
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# The Gaussian orthogonal and unitary ensembles

An `N × N` random matrix is a GUE matrix if it is a centred Gaussian Hermitian matrix whose entries
are uncorrelated up to the symmetry, with `𝔼 |H i j| ^ 2 = 1 / N` and `𝔼 (H i j) ^ 2 = 0` for `i ≠ j`
and `𝔼 (H i i) ^ 2 = 1 / N`. It is a GOE matrix if it is real symmetric with `𝔼 (H i j) ^ 2 = 1 / N`
for `i ≠ j` and `𝔼 (H i i) ^ 2 = 2 / N`. Both are matrices over `ℂ`. The definitions do not use an
order on the index type.

## Main definitions

* `RandomMatrix.IsGUE`, `RandomMatrix.IsGOE`.
* `RandomMatrix.IsGaussianEnsemble`: GOE matrices (`β = 1`) and GUE matrices (`β = 2`).

## Main statements

* `ProbabilityTheory.IsGaussianHermitian.isWignerType`: Gaussian Hermitian matrices with uncorrelated
  entries are of Wigner type.
* `RandomMatrix.exists_hasRelativeMomentBounds_of_isGaussianHermitian`: moment bounds.
* `RandomMatrix.IsGUE.conj`, `RandomMatrix.IsGOE.conj`: invariance under conjugation.

## Tags

random matrix, GOE, GUE, Gaussian ensemble
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex Matrix
open scoped ComplexConjugate NNReal

namespace RandomMatrix

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {H : Ω → Matrix n n ℂ} {s : Matrix n n ℝ}
  {t : Matrix n n ℂ}

/-- Products of the real and imaginary parts of two complex variables. -/
@[blueprint "lem:real-parts-uncorrelated"
  (title := /-- Real and imaginary parts of uncorrelated variables -/)
  (statement := /-- Let $z,w$ be square-integrable complex random variables with $\mathbb Ezw=\mathbb Ez\bar w=0$. Then the products of $\operatorname{Re}z$ or $\operatorname{Im}z$ with $\operatorname{Re}w$ or $\operatorname{Im}w$ have expectation $0$. -/)
  (proof := /-- They are combinations of the real and imaginary parts of $zw$ and $z\bar w$. -/)
  (latexEnv := "lemma")]
private theorem integral_re_im_mul_eq_zero {z w : Ω → ℂ} (hz : MemLp z 2 P) (hw : MemLp w 2 P)
    (h₁ : ∫ ω, z ω * w ω ∂P = 0) (h₂ : ∫ ω, z ω * conj (w ω) ∂P = 0) (a b : Bool) :
    ∫ ω, (if a then (z ω).re else (z ω).im) * (if b then (w ω).re else (w ω).im) ∂P = 0 := by
  have i₁ : Integrable (fun ω ↦ z ω * w ω) P := hz.integrable_mul hw
  have i₂ : Integrable (fun ω ↦ z ω * conj (w ω)) P := hz.integrable_mul hw.star
  have r₁ : ∫ ω, (z ω * w ω).re ∂P = 0 := (integral_re i₁).trans (by rw [h₁]; rfl)
  have r₂ : ∫ ω, (z ω * conj (w ω)).re ∂P = 0 := (integral_re i₂).trans (by rw [h₂]; rfl)
  have m₁ : ∫ ω, (z ω * w ω).im ∂P = 0 := (integral_im i₁).trans (by rw [h₁]; rfl)
  have m₂ : ∫ ω, (z ω * conj (w ω)).im ∂P = 0 := (integral_im i₂).trans (by rw [h₂]; rfl)
  have j₁ : Integrable (fun ω ↦ (z ω * w ω).re) P := i₁.re
  have j₂ : Integrable (fun ω ↦ (z ω * conj (w ω)).re) P := i₂.re
  have k₁ : Integrable (fun ω ↦ (z ω * w ω).im) P := i₁.im
  have k₂ : Integrable (fun ω ↦ (z ω * conj (w ω)).im) P := i₂.im
  have key {f g h : Ω → ℝ} (hg : Integrable g P) (hh : Integrable h P) (hg0 : ∫ ω, g ω ∂P = 0)
      (hh0 : ∫ ω, h ω ∂P = 0) (c : ℝ) (hf : ∀ ω, f ω = (g ω + c * h ω) / 2) :
      ∫ ω, f ω ∂P = 0 := by
    simp only [hf]
    rw [integral_div, integral_add hg (hh.const_mul c), integral_const_mul, hg0, hh0]
    simp
  cases a <;> cases b
  · exact key j₂ j₁ r₂ r₁ (-1) fun ω ↦ by simp; ring
  · exact key k₁ k₂ m₁ m₂ 1 fun ω ↦ by simp; ring
  · exact key k₁ k₂ m₁ m₂ (-1) fun ω ↦ by simp
  · exact key j₁ j₂ r₁ r₂ 1 fun ω ↦ by simp

omit [Fintype n] in
/-- The real or imaginary part of an entry. -/
@[blueprint "lem:gaussian-real-coordinate"
  (title := /-- Real coordinates of a Gaussian matrix -/)
  (statement := /-- Let $H$ be as in \cref{def:gaussian-hermitian}. The real and the imaginary part of $H_{ij}$ are centred Gaussian variables with second moment at most $\mathbb E|H_{ij}|^2$. -/)
  (proof := /-- They are real-linear functionals of $H$. -/)
  (latexEnv := "lemma")]
private theorem hasGaussianLaw_part [Finite n] (h : IsGaussianHermitian H P s t) (i j : n)
    (b : Bool) :
    HasGaussianLaw (fun ω ↦ if b then (H ω i j).re else (H ω i j).im) P ∧
      ∫ ω, (if b then (H ω i j).re else (H ω i j).im) ∂P = 0 ∧
      ∫ ω, (if b then (H ω i j).re else (H ω i j).im) ^ 2 ∂P ≤ varianceMatrix H P i j := by
  have := Fintype.ofFinite n
  have hp : HasGaussianLaw (fun ω i j ↦ H ω i j) P := h.hasGaussianLaw
  let e : (n → n → ℂ) →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ n → ℂ) i)
  have hm := h.hasGaussianLaw.memLp_two_apply i j
  have := h.isProbabilityMeasure
  have hi := hm.integrable one_le_two
  have hsq : Integrable (fun ω ↦ ‖H ω i j‖ ^ 2) P := hm.integrable_norm_pow two_ne_zero
  have h0 := h.integral_eq_zero i j
  cases b
  · refine ⟨hp.map_fun (imCLM.comp e), (integral_im hi).trans (by rw [h0]; rfl), ?_⟩
    refine integral_mono (hm.im.integrable_sq) hsq fun ω ↦ ?_
    simpa using sq_le_sq' (abs_le.1 (abs_im_le_norm (H ω i j))).1
      (abs_le.1 (abs_im_le_norm (H ω i j))).2
  · refine ⟨hp.map_fun (reCLM.comp e), (integral_re hi).trans (by rw [h0]; rfl), ?_⟩
    refine integral_mono (hm.re.integrable_sq) hsq fun ω ↦ ?_
    simpa using sq_le_sq' (abs_le.1 (abs_re_le_norm (H ω i j))).1
      (abs_le.1 (abs_re_le_norm (H ω i j))).2

omit [Fintype n] in
/-- **Gaussian Hermitian matrices with uncorrelated entries are of Wigner type.** -/
@[blueprint "thm:gaussian-hermitian-wigner-type"
  (title := /-- Gaussian matrices are of Wigner type -/)
  (statement := /-- A centred Gaussian Hermitian matrix as in \cref{def:gaussian-hermitian} is of Wigner type, \cref{def:wigner-type}. -/)
  (proof := /-- The real and imaginary parts of all entries are jointly Gaussian. By \cref{lem:real-parts-uncorrelated} those that belong to different unordered pairs of indices are uncorrelated, hence independent. -/)
  (latexEnv := "theorem")]
theorem _root_.ProbabilityTheory.IsGaussianHermitian.isWignerType [Finite n]
    (h : IsGaussianHermitian H P s t) : IsWignerType H P where
  isHermitian := h.isHermitian
  measurable := h.measurable
  integral_eq_zero := h.integral_eq_zero
  memLp_two := h.hasGaussianLaw.memLp_two_apply
  iIndep := by
    have := Fintype.ofFinite n
    have := h.isProbabilityMeasure
    let κ (e : Sym2 n) : Type _ := {p : n × n // s(p.1, p.2) = e} × Bool
    let X (e : Sym2 n) (k : κ e) (ω : Ω) : ℝ :=
      let (i, j) := k.1.val
      if k.2 then (H ω i j).re else (H ω i j).im
    have hp : HasGaussianLaw (fun ω i j ↦ H ω i j) P := h.hasGaussianLaw
    let ev (p : n × n) : (n → n → ℂ) →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℂ) p.2).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ n → ℂ) p.1)
    let T : (n → n → ℂ) →L[ℝ] ((e : Sym2 n) → κ e → ℝ) := ContinuousLinearMap.pi fun e ↦
      ContinuousLinearMap.pi fun k ↦ (if k.2 then reCLM else imCLM).comp (ev k.1.val)
    have hX : HasGaussianLaw (fun ω e k ↦ X e k ω) P := by
      refine (hp.map_fun T).congr (ae_of_all _ fun ω ↦ ?_)
      funext e k
      simp only [T, X, ev, ContinuousLinearMap.coe_pi']
      split_ifs <;> rfl
    have hcov (e e' : Sym2 n) (hne : e ≠ e') (k : κ e) (l : κ e') : cov[X e k, X e' l; P] = 0 := by
      obtain ⟨⟨⟨i, j⟩, rfl⟩, a⟩ := k
      obtain ⟨⟨⟨i', j'⟩, rfl⟩, b⟩ := l
      have hz := hasGaussianLaw_part h i j a
      have hw := hasGaussianLaw_part h i' j' b
      rw [covariance_eq_sub hz.1.memLp_two hw.1.memLp_two, hz.2.1, zero_mul, sub_zero]
      have hn : ¬((i = i' ∧ j = j') ∨ (i = j' ∧ j = i')) := fun h ↦ hne (Sym2.eq_iff.2 h)
      rw [not_or] at hn
      refine integral_re_im_mul_eq_zero (h.hasGaussianLaw.memLp_two_apply i j)
        (h.hasGaussianLaw.memLp_two_apply i' j') ?_ ?_ a b
      · rw [h.integral_mul, ite_eq_right hn.2, ite_eq_right hn.1, add_zero]
      · have : ∀ ω, conj (H ω i' j') = H ω j' i' := fun ω ↦ (h.isHermitian ω).apply j' i'
        simp only [this]
        rw [h.integral_mul, ite_eq_right hn.1, ite_eq_right hn.2, add_zero]
    have hind := hX.iIndepFun_of_covariance_eval hcov
    rw [iIndepFun_iff_iIndep] at hind
    refine iIndep_of_iIndep_of_le hind fun e ↦ iSup_le fun p ↦ ?_
    rw [← measurable_iff_comap_le]
    have hY : Measurable[MeasurableSpace.comap (fun ω k ↦ X e k ω) inferInstance]
        fun ω k ↦ X e k ω := comap_measurable _
    have hg : Measurable fun y : κ e → ℝ ↦ (y (p, true) : ℂ) + y (p, false) * I := by fun_prop
    have e : (fun ω ↦ H ω p.val.1 p.val.2) =
        (fun y : κ e → ℝ ↦ (y (p, true) : ℂ) + y (p, false) * I) ∘ fun ω k ↦ X e k ω := by
      ext ω; simp [X, re_add_im]
    rw [e]
    exact hg.comp hY

omit [Fintype n] in
/-- The variance matrix of a Gaussian Hermitian matrix. -/
@[blueprint "lem:gaussian-hermitian-variance-matrix"
  (title := /-- Variance matrix of a Gaussian Hermitian matrix -/)
  (statement := /-- If $H$ has parameters $(s,t)$ as in \cref{def:gaussian-hermitian}, its variance matrix, \cref{def:variance-matrix}, has the entries $s_{ij}$ for $i\ne j$ and $s_{ii}+\operatorname{Re}t_{ii}$. -/)
  (proof := /-- $|H_{ij}|^2=H_{ij}H_{ji}$. -/)
  (latexEnv := "lemma")]
theorem _root_.ProbabilityTheory.IsGaussianHermitian.varianceMatrix_apply
    (h : IsGaussianHermitian H P s t) (i j : n) :
    varianceMatrix H P i j = s i j + if i = j then (t i j).re else 0 := by
  have e (ω : Ω) : ((‖H ω i j‖ ^ 2 : ℝ) : ℂ) = H ω i j * H ω j i := by
    rw [← (h.isHermitian ω).apply j i, RCLike.star_def, mul_conj, normSq_eq_norm_sq]
  have h1 : ((varianceMatrix H P i j : ℝ) : ℂ) = ∫ ω, H ω i j * H ω j i ∂P := by
    rw [varianceMatrix, of_apply, ← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ e)
  rw [h.integral_mul] at h1
  have h2 := congrArg re h1
  rw [ofReal_re] at h2
  rw [h2]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Absolute moments of a centred Gaussian variable. -/
@[blueprint "lem:gaussian-absolute-moments"
  (title := /-- Absolute moments of a Gaussian variable -/)
  (statement := /-- A centred real Gaussian variable $Y$ satisfies $\mathbb E|Y|^k=(\mathbb EY^2)^{k/2}\,\mathbb E|G|^k$ with a standard Gaussian variable $G$. -/)
  (proof := /-- $Y$ has the law of $(\mathbb EY^2)^{1/2}G$. -/)
  (latexEnv := "lemma")]
private theorem integral_abs_pow_eq {Y : Ω → ℝ} (hY : HasGaussianLaw Y P) (h0 : ∫ ω, Y ω ∂P = 0)
    (k : ℕ) : ∫ ω, |Y ω| ^ k ∂P = √(∫ ω, Y ω ^ 2 ∂P) ^ k * ∫ x, |x| ^ k ∂gaussianReal 0 1 := by
  set v : ℝ := ∫ ω, Y ω ^ 2 ∂P
  have hv : 0 ≤ v := integral_nonneg fun ω ↦ sq_nonneg _
  have hmap : P.map Y = (gaussianReal 0 1).map (√v * ·) := by
    rw [hY.map_eq_gaussianReal, h0, variance_of_integral_eq_zero hY.aemeasurable h0,
      gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp only [NNReal.coe_mk]
    rw [Real.sq_sqrt hv, Real.coe_toNNReal _ hv]
  have hc : Continuous fun x : ℝ ↦ |x| ^ k := by fun_prop
  calc ∫ ω, |Y ω| ^ k ∂P = ∫ y, |y| ^ k ∂P.map Y :=
        (integral_map hY.aemeasurable hc.aestronglyMeasurable).symm
    _ = ∫ x, |√v * x| ^ k ∂gaussianReal 0 1 := by
        rw [hmap, integral_map (by fun_prop) hc.aestronglyMeasurable]
    _ = _ := by
        simp only [abs_mul, mul_pow, abs_of_nonneg (Real.sqrt_nonneg v)]
        rw [integral_const_mul]

/-- **Moment bounds.** The absolute moments of the entries are bounded relative to the variances,
with constants that do not depend on the matrix. -/
@[blueprint "thm:gaussian-hermitian-moments"
  (title := /-- Moment bounds for Gaussian matrices -/)
  (statement := /-- There are constants $(\mu_k)$ such that every centred Gaussian Hermitian matrix as in \cref{def:gaussian-hermitian}, of any size and with any parameters, satisfies relative moment bounds, \cref{def:relative-moment-bounds}, with these constants. -/)
  (proof := /-- $|H_{ij}|^k\le2^k(|\operatorname{Re}H_{ij}|^k+|\operatorname{Im}H_{ij}|^k)$. Apply \cref{lem:gaussian-absolute-moments} to both parts, whose variances are at most $\mathbb E|H_{ij}|^2$ by \cref{lem:gaussian-real-coordinate}. -/)
  (latexEnv := "theorem")]
theorem exists_hasRelativeMomentBounds_of_isGaussianHermitian :
    ∃ μ : ℕ → ℝ, ∀ {n : Type*} {Ω : Type*} [Fintype n] [DecidableEq n] {_ : MeasurableSpace Ω}
      {P : Measure Ω} {H : Ω → Matrix n n ℂ} {s : Matrix n n ℝ} {t : Matrix n n ℂ},
      IsGaussianHermitian H P s t → HasRelativeMomentBounds H P μ := by
  refine ⟨fun k ↦ 2 ^ k * (2 * ∫ x, |x| ^ k ∂gaussianReal 0 1), ?_⟩
  intro n Ω _ _ _ P H s t h k i j
  set v := varianceMatrix H P i j
  have := h.isProbabilityMeasure
  set m : ℝ := ∫ x, |x| ^ k ∂gaussianReal 0 1
  have hm : 0 ≤ m := integral_nonneg fun x ↦ by positivity
  have hI {Y : Ω → ℝ} (hY : HasGaussianLaw Y P) : Integrable (fun ω ↦ |Y ω| ^ k) P := by
    simpa using (hY.memLp (p := k) (by simp)).integrable_norm_pow'
  have hpart (b : Bool) := hasGaussianLaw_part h i j b
  have hE (b : Bool) : ∫ ω, |if b then (H ω i j).re else (H ω i j).im| ^ k ∂P ≤ √v ^ k * m := by
    rw [integral_abs_pow_eq (hpart b).1 (hpart b).2.1]
    gcongr
    exact (hpart b).2.2
  have hre := hI (hpart true).1
  have him := hI (hpart false).1
  have hE₁ := hE true
  have hE₂ := hE false
  simp only [ite_true, Bool.false_eq_true, ite_false] at hre him hE₁ hE₂
  have hle (ω : Ω) : ‖H ω i j‖ ^ k ≤ 2 ^ k * (|(H ω i j).re| ^ k + |(H ω i j).im| ^ k) := by
    set a := |(H ω i j).re|
    set b := |(H ω i j).im|
    have ha : 0 ≤ a := abs_nonneg _
    have hb : 0 ≤ b := abs_nonneg _
    have hmax : max a b ^ k ≤ a ^ k + b ^ k := by
      rcases max_choice a b with h | h <;> rw [h]
      · linarith [pow_nonneg hb k]
      · linarith [pow_nonneg ha k]
    calc ‖H ω i j‖ ^ k ≤ (2 * max a b) ^ k := by
          gcongr
          exact (norm_le_abs_re_add_abs_im _).trans
            (by linarith [le_max_left a b, le_max_right a b])
      _ ≤ _ := by rw [mul_pow]; gcongr
  have hbd := (hre.add him).const_mul (2 ^ k)
  have hint : Integrable (fun ω ↦ ‖H ω i j‖ ^ k) P :=
    hbd.mono' ((h.measurable i j).norm.pow_const k).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa using hle ω)
  refine ⟨hint, ?_⟩
  calc ∫ ω, ‖H ω i j‖ ^ k ∂P
      ≤ ∫ ω, 2 ^ k * (|(H ω i j).re| ^ k + |(H ω i j).im| ^ k) ∂P := integral_mono hint hbd hle
    _ = 2 ^ k * (∫ ω, |(H ω i j).re| ^ k ∂P + ∫ ω, |(H ω i j).im| ^ k ∂P) := by
        rw [integral_const_mul, integral_add hre him]
    _ ≤ 2 ^ k * (√v ^ k * m + √v ^ k * m) := by gcongr
    _ = _ := by ring

/-! ### The two ensembles -/

/-- `IsGUE H P` means that the random matrix `H` belongs to the Gaussian unitary ensemble: it is a
centred Gaussian Hermitian matrix, uncorrelated up to the symmetry, with `𝔼 |H i j| ^ 2 = 1 / N` for
all `i, j` and `𝔼 (H i j) ^ 2 = 0` for `i ≠ j`, where `N` is the dimension. For `N = 0` this says only
that `P` is a probability measure. -/
@[blueprint "def:gue"
  (title := /-- Gaussian unitary ensemble -/)
  (statement := /-- An $N\times N$ random matrix is a GUE matrix if it is a centred Gaussian Hermitian matrix as in \cref{def:gaussian-hermitian} with $s_{ij}=\frac1N$ and $t=0$. -/)]
structure IsGUE (H : Ω → Matrix n n ℂ) (P : Measure Ω) : Prop extends
  IsGaussianHermitian H P (of fun _ _ ↦ (Fintype.card n : ℝ)⁻¹) 0

/-- `IsGOE H P` means that the random matrix `H`, with entries in `ℂ`, belongs to the Gaussian
orthogonal ensemble: it is a centred Gaussian real symmetric matrix, uncorrelated up to the symmetry,
with `𝔼 (H i j) ^ 2 = 1 / N` for `i ≠ j` and `𝔼 (H i i) ^ 2 = 2 / N`, where `N` is the dimension. For
`N = 0` this says only that `P` is a probability measure. -/
@[blueprint "def:goe"
  (title := /-- Gaussian orthogonal ensemble -/)
  (statement := /-- An $N\times N$ random matrix is a GOE matrix if it has real entries and is a centred Gaussian Hermitian matrix as in \cref{def:gaussian-hermitian} with $s_{ij}=t_{ij}=\frac1N$. -/)]
structure IsGOE (H : Ω → Matrix n n ℂ) (P : Measure Ω) : Prop extends
  IsGaussianHermitian H P (of fun _ _ ↦ (Fintype.card n : ℝ)⁻¹)
    (of fun _ _ ↦ (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ)) where
  /-- The entries are real. -/
  im_eq_zero : ∀ ω i j, (H ω i j).im = 0

/-- `IsGaussianEnsemble H P β` says that `H` is a GOE matrix and `β = 1`, or that `H` is a GUE matrix
and `β = 2`. For other values of `β` it is false. -/
@[blueprint "def:gaussian-ensemble-beta"
  (title := /-- The Gaussian ensembles for $\beta=1,2$ -/)
  (statement := /-- A random matrix belongs to the Gaussian ensemble with parameter $\beta=1$ if it is a GOE matrix, \cref{def:goe}, and with parameter $\beta=2$ if it is a GUE matrix, \cref{def:gue}. -/)]
def IsGaussianEnsemble (H : Ω → Matrix n n ℂ) (P : Measure Ω) (β : ℝ) : Prop :=
  (β = 1 ∧ IsGOE H P) ∨ (β = 2 ∧ IsGUE H P)

/-- The parameters of the ensemble as a Gaussian Hermitian matrix. -/
@[blueprint "lem:gaussian-ensemble-parameters"
  (title := /-- Parameters of the ensembles -/)
  (statement := /-- A matrix as in \cref{def:gaussian-ensemble-beta} is a centred Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, with $s_{ij}=\frac1N$ and $t_{ij}=\frac{2-\beta}N$. -/)
  (proof := /-- This is the definition for $\beta=1$ and $\beta=2$. -/)
  (latexEnv := "lemma")]
theorem IsGaussianEnsemble.isGaussianHermitian {β : ℝ} (h : IsGaussianEnsemble H P β) :
    IsGaussianHermitian H P (of fun _ _ ↦ (Fintype.card n : ℝ)⁻¹)
      (of fun _ _ ↦ (((2 - β) * (Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ)) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · convert h.toIsGaussianHermitian using 5
    ring
  · convert h.toIsGaussianHermitian using 1
    ext; simp

/-- The variance matrix of the GUE is constant. -/
@[blueprint "lem:gue-variances"
  (title := /-- Variances of the GUE -/)
  (statement := /-- For a GUE matrix, \cref{def:gue}, $\mathbb E|H_{ij}|^2=\frac1N$ for all $i,j$. -/)
  (proof := /-- By \cref{lem:gaussian-hermitian-variance-matrix}. -/)
  (latexEnv := "lemma")]
theorem IsGUE.varianceMatrix_eq (h : IsGUE H P) (i j : n) :
    varianceMatrix H P i j = (Fintype.card n : ℝ)⁻¹ := by
  simp [h.varianceMatrix_apply]

/-- The variance matrix of the GOE. -/
@[blueprint "lem:goe-variances"
  (title := /-- Variances of the GOE -/)
  (statement := /-- For a GOE matrix, \cref{def:goe}, $\mathbb EH_{ij}^2=\frac{1+\delta_{ij}}N$. -/)
  (proof := /-- By \cref{lem:gaussian-hermitian-variance-matrix}. -/)
  (latexEnv := "lemma")]
theorem IsGOE.varianceMatrix_eq (h : IsGOE H P) (i j : n) :
    varianceMatrix H P i j = if i = j then 2 / (Fintype.card n : ℝ) else 1 / Fintype.card n := by
  rw [h.varianceMatrix_apply]
  simp only [of_apply, ofReal_re]
  split_ifs <;> ring

/-- The excess variance on the diagonal increases every GOE row sum by one over the size. -/
-- leanbrowse: supporting = variance profile of the GOE
@[blueprint "lem:goe-variance-row-sum"
  (title := /-- Variance row sums of the GOE -/)
  (statement := /-- In the GOE of \cref{def:goe} every row of the variance matrix sums to $1+1/N$. -/)
  (proof := /-- Sum \cref{lem:goe-variances}, separating the extra diagonal term. -/)
  (latexEnv := "lemma")]
theorem IsGOE.sum_varianceMatrix (h : IsGOE H P) (i : n) :
    ∑ j, varianceMatrix H P i j = 1 + 1 / (Fintype.card n : ℝ) := by
  have : Nonempty n := ⟨i⟩
  have hentry (j : n) : varianceMatrix H P i j =
      1 / (Fintype.card n : ℝ) + if i = j then 1 / (Fintype.card n : ℝ) else 0 := by
    rw [h.varianceMatrix_eq]
    split <;> ring
  simp [hentry, Finset.sum_add_distrib]

/-- The variances of the Gaussian ensembles are between `1 / N` and `2 / N`, and close to `1 / N` in the
sum over a row. -/
-- leanbrowse: supporting = both ensembles at once
@[blueprint "lem:gaussian-ensemble-variance"
  (title := /-- Variances of the Gaussian ensembles -/)
  (statement := /-- Let $H$ be an $N\times N$ matrix as in \cref{def:gaussian-ensemble-beta} with variance matrix $s$, \cref{def:variance-matrix}. Then $\frac1N\le s_{ij}\le\frac2N$, and $\sum_j|s_{ij}-\frac1N|\le\frac1N$ for all $i$. -/)
  (proof := /-- The variances are $\frac1N$ for the GUE, \cref{lem:gue-variances}. For the GOE they are $\frac1N$ outside the diagonal and $\frac2N$ on it, \cref{lem:goe-variances}. -/)
  (latexEnv := "lemma")]
theorem IsGaussianEnsemble.varianceMatrix_bounds {β : ℝ}
    (hH : IsGaussianEnsemble H P β) :
    (∀ i j, 1 / (Fintype.card n : ℝ) ≤ varianceMatrix H P i j ∧
      varianceMatrix H P i j ≤ 2 / Fintype.card n) ∧
    ∀ i, ∑ j, |varianceMatrix H P i j - 1 / Fintype.card n| ≤ (Fintype.card n : ℝ)⁻¹ := by
  have hN : 0 ≤ (Fintype.card n : ℝ)⁻¹ := by positivity
  rcases hH with ⟨-, h⟩ | ⟨-, h⟩
  · simp only [h.varianceMatrix_eq]
    refine ⟨fun i j ↦ ?_, fun i ↦ le_of_eq ?_⟩
    · split_ifs <;> constructor <;> simp only [div_eq_mul_inv] <;> linarith
    · rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp), ite_eq_left rfl,
        ← sub_div, abs_of_nonneg (by positivity)]
      norm_num
  · simp only [h.varianceMatrix_eq]
    refine ⟨fun i j ↦ ?_, fun i ↦ by simp⟩
    constructor <;> simp only [div_eq_mul_inv] <;> linarith

/-- Conjugation by a unitary matrix `V` preserves the law if `t = 0` or if `V` is real. -/
@[blueprint "lem:gaussian-hermitian-conjugation"
  (title := /-- Conjugation by unitary matrices -/)
  (statement := /-- Let $H$ have constant parameters $s_{ij}=c$, $t_{ij}=d$ as in \cref{def:gaussian-hermitian}, and let $V$ be unitary. If $d=0$ or if $V$ is real, then $VHV^*$ has the same parameters. -/)
  (proof := /-- By \cref{lem:gaussian-hermitian-forms}, $\mathbb E[(VHV^*)_{ij}(VHV^*)_{kl}]=c\,(VV^*)_{il}(VV^*)_{kj}+d\,(VV^{\mathsf T})_{ik}\overline{(VV^{\mathsf T})_{jl}}$. -/)
  (latexEnv := "lemma")]
private theorem conj_unitary {c : ℝ} {d : ℂ}
    (h : IsGaussianHermitian H P (of fun _ _ ↦ c) (of fun _ _ ↦ d)) {V : Matrix n n ℂ}
    (hV : V * Vᴴ = 1) (hd : d = 0 ∨ ∀ i j, conj (V i j) = V i j) :
    IsGaussianHermitian (fun ω ↦ V * H ω * Vᴴ) P (of fun _ _ ↦ c) (of fun _ _ ↦ d) := by
  have hent (ω : Ω) (i j : n) : (V * H ω * Vᴴ) i j =
      ∑ a, ∑ b, (of fun a b ↦ V i a * conj (V j b) : Matrix n n ℂ) a b * H ω a b := by
    simp only [Matrix.mul_apply, Finset.sum_mul, conjTranspose_apply, RCLike.star_def, of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hone (i l : n) : ∑ a, V i a * conj (V l a) = if i = l then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hV i) l
  refine ⟨fun ω ↦ isHermitian_mul_mul_conjTranspose V (h.isHermitian ω), fun i j ↦ ?_, ?_,
    fun i j ↦ ?_, fun i j k l ↦ ?_⟩
  · simp only [hent]
    exact Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
      (h.measurable a b).const_mul _
  · have hp : HasGaussianLaw (fun ω i j ↦ H ω i j) P := h.hasGaussianLaw
    let T : (n → n → ℂ) →ₗ[ℝ] (n → n → ℂ) :=
      { toFun := fun M ↦ V * of M * Vᴴ
        map_add' := fun M N ↦ (congrArg (· * Vᴴ) (Matrix.mul_add V (of M) (of N))).trans
          (Matrix.add_mul _ _ _)
        map_smul' := fun a M ↦ (congrArg (· * Vᴴ) (Matrix.mul_smul V a (of M))).trans
          (Matrix.smul_mul _ _ _) }
    exact hp.map_fun T.toContinuousLinearMap
  · have := h.isProbabilityMeasure
    have hi (a b : n) := ((h.hasGaussianLaw.memLp_two_apply a b).integrable one_le_two).const_mul
      ((of fun a b ↦ V i a * conj (V j b) : Matrix n n ℂ) a b)
    simp only [hent]
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hi a b]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ hi a b]
    exact Finset.sum_eq_zero fun b _ ↦ by rw [integral_const_mul, h.integral_eq_zero, mul_zero]
  · simp only [hent]
    rw [h.integral_sum_mul_sum]
    simp only [of_apply]
    have e₁ : ∑ a, ∑ b, V i a * conj (V j b) * (c * (V k b * conj (V l a))) =
        c * ((∑ a, V i a * conj (V l a)) * ∑ b, V k b * conj (V j b)) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    have e₂ : ∑ a, ∑ b, V i a * conj (V j b) * (d * (V k a * conj (V l b))) =
        d * if i = k ∧ j = l then 1 else 0 := by
      rcases hd with rfl | hd
      · simp
      have hr (i k : n) : ∑ a, V i a * V k a = if i = k then 1 else 0 := by
        rw [← hone]; exact Finset.sum_congr rfl fun a _ ↦ by rw [hd]
      calc _ = d * ((∑ a, V i a * V k a) * ∑ b, V j b * V l b) := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ ↦ by rw [hd, hd]; ring
        _ = _ := by rw [hr, hr, ite_and]; split_ifs <;> simp
    simp only [mul_add, Finset.sum_add_distrib]
    rw [e₁, e₂, hone, hone]
    simp only [eq_comm (a := k) (b := j)]
    split_ifs <;> simp_all

/-- **Unitary invariance of the GUE.** -/
@[blueprint "thm:gue-invariance"
  (title := /-- Unitary invariance of the GUE -/)
  (statement := /-- If $H$ is a GUE matrix, \cref{def:gue}, and $V$ is a fixed unitary matrix, then $VHV^*$ is a GUE matrix. In particular it has the law of $H$. -/)
  (proof := /-- By \cref{lem:gaussian-hermitian-conjugation} with $d=0$. -/)
  (latexEnv := "theorem")]
theorem IsGUE.conj (h : IsGUE H P) {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) :
    IsGUE (fun ω ↦ V * H ω * Vᴴ) P :=
  ⟨conj_unitary (d := 0) h.toIsGaussianHermitian (mem_unitaryGroup_iff.1 hV) (.inl rfl)⟩

/-- **Orthogonal invariance of the GOE.** -/
@[blueprint "thm:goe-invariance"
  (title := /-- Orthogonal invariance of the GOE -/)
  (statement := /-- If $H$ is a GOE matrix, \cref{def:goe}, and $O$ is a fixed real orthogonal matrix, then $OHO^{\mathsf T}$ is a GOE matrix. In particular it has the law of $H$. -/)
  (proof := /-- By \cref{lem:gaussian-hermitian-conjugation} with $c=d=\frac1N$. The entries stay real. -/)
  (latexEnv := "theorem")]
theorem IsGOE.conj (h : IsGOE H P) {O : Matrix n n ℝ} (hO : O ∈ orthogonalGroup n ℝ) :
    IsGOE (fun ω ↦ O.map ofReal * H ω * (O.map ofReal)ᴴ) P where
  toIsGaussianHermitian := by
    refine conj_unitary h.toIsGaussianHermitian ?_ (.inr fun i j ↦ by simp)
    have h1 : O * Oᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).1 hO
    ext i j
    have h2 := congrArg (fun x : ℝ ↦ (x : ℂ)) (congrFun (congrFun h1 i) j)
    simp only [Matrix.mul_apply, transpose_apply, ofReal_sum, ofReal_mul,
      Matrix.one_apply] at h2
    simp only [Matrix.mul_apply, map_apply, conjTranspose_apply, RCLike.star_def, conj_ofReal, h2,
      Matrix.one_apply]
    split_ifs <;> simp
  im_eq_zero ω i j := by
    simp only [Matrix.mul_apply, map_apply, conjTranspose_apply, RCLike.star_def, conj_ofReal,
      im_sum, mul_im, re_sum, mul_re, h.im_eq_zero, ofReal_im, ofReal_re]
    simp

/-! ### The law of the ensembles -/

section Law

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} {β : ℝ} {U : Ω → Matrix n n ℂ}
  {U' : Ω' → Matrix n n ℂ}

/-- An ensemble lives on a probability space. -/
@[blueprint "lem:gaussian-ensemble-probability"
  (title := /-- The probability space of an ensemble -/)
  (statement := /-- A matrix from the ensemble with parameter $\beta$, \cref{def:gaussian-ensemble-beta}, is defined on a probability space. -/)
  (proof := /-- \cref{lem:gaussian-hermitian-probability}. -/)
  (latexEnv := "lemma")]
theorem IsGaussianEnsemble.isProbabilityMeasure (hU : IsGaussianEnsemble U P β) :
    IsProbabilityMeasure P := by
  rcases hU with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h.isProbabilityMeasure

/-- An ensemble is a measurable function with values in the matrices. -/
@[blueprint "lem:gaussian-ensemble-measurable"
  (title := /-- Measurability of an ensemble -/)
  (statement := /-- A matrix from the ensemble with parameter $\beta$, \cref{def:gaussian-ensemble-beta}, is a measurable function of the sample point. -/)
  (proof := /-- The entries are measurable. -/)
  (latexEnv := "lemma")]
theorem IsGaussianEnsemble.measurable (hU : IsGaussianEnsemble U P β) : Measurable U := by
  rcases hU with ⟨-, h⟩ | ⟨-, h⟩ <;> exact .of_eval_matrix _ h.measurable

/-- An ensemble is Hermitian at every sample point. -/
@[blueprint "lem:gaussian-ensemble-hermitian"
  (title := /-- An ensemble is Hermitian -/)
  (statement := /-- A matrix from the ensemble with parameter $\beta$, \cref{def:gaussian-ensemble-beta}, is Hermitian at every sample point. -/)
  (proof := /-- Part of the definition of a Gaussian Hermitian matrix. -/)
  (latexEnv := "lemma")]
theorem IsGaussianEnsemble.isHermitian (hU : IsGaussianEnsemble U P β) (ω : Ω) :
    (U ω).IsHermitian := by
  rcases hU with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h.isHermitian ω

/-- Two ensembles with the same parameter have the same law. -/
-- leanbrowse: supporting = law of the ensembles
@[blueprint "lem:gaussian-ensemble-same-law"
  (title := /-- The law of the ensembles -/)
  (statement := /-- Two matrices from the ensemble with the same parameter $\beta$, \cref{def:gaussian-ensemble-beta}, have the same law. -/)
  (proof := /-- \cref{thm:gaussian-hermitian-map-eq}. -/)
  (latexEnv := "lemma")]
theorem IsGaussianEnsemble.map_eq (hU : IsGaussianEnsemble U P β)
    (hU' : IsGaussianEnsemble U' P' β) : P.map U = P'.map U' := by
  rcases hU with ⟨h₁, h⟩ | ⟨h₁, h⟩ <;> rcases hU' with ⟨h₂, h'⟩ | ⟨h₂, h'⟩
  · exact h.toIsGaussianHermitian.map_eq h'.toIsGaussianHermitian
  · exact absurd (h₁.symm.trans h₂) (by norm_num)
  · exact absurd (h₁.symm.trans h₂) (by norm_num)
  · exact h.toIsGaussianHermitian.map_eq h'.toIsGaussianHermitian

/-- Expectations of functions of two ensembles with the same parameter agree. -/
-- leanbrowse: supporting = law of the ensembles
@[blueprint "lem:gaussian-ensemble-same-expectation"
  (title := /-- Expectations for the ensembles -/)
  (statement := /-- If $U$ and $U^\prime$ belong to the ensemble with the same parameter and $\Phi$ is measurable, then $E\Phi(U)=E\Phi(U^\prime)$. -/)
  (proof := /-- \cref{lem:gaussian-ensemble-same-law,lem:gaussian-ensemble-measurable}. -/)
  (latexEnv := "lemma")]
theorem IsGaussianEnsemble.integral_eq (hU : IsGaussianEnsemble U P β)
    (hU' : IsGaussianEnsemble U' P' β) {Φ : Matrix n n ℂ → ℝ} (hΦ : Measurable Φ) :
    ∫ ω, Φ (U ω) ∂P = ∫ ω, Φ (U' ω) ∂P' := by
  rw [← integral_map hU.measurable.aemeasurable hΦ.aestronglyMeasurable, hU.map_eq hU',
    integral_map hU'.measurable.aemeasurable hΦ.aestronglyMeasurable]

end Law

end RandomMatrix

end

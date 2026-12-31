/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import ProbLib.Probability.StochasticDomination.Basic

import Architect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import ProbLib.Probability.Concentration.MatrixNet
import ProbLib.Probability.Concentration.SubExponential
import ProbLib.Probability.Gaussian.Poincare

/-!
# Quadratic forms of Gaussian matrices

Let `X` be a complex Gaussian `F × S` matrix with uncorrelated centred entries of variance `v`, and
let `D` be Hermitian with `‖D‖ ≤ K`. Then `X* D X` is close to `v * tr D` times the identity in
operator norm. This holds for a fixed matrix `D`, and hence for a random matrix independent of `X`.

For a unit vector `a` the vector `g = X a` is Gaussian and `⟪D g, g⟫ = ‖B g‖² - K ‖g‖²` with
`B* B = D + K`. Both norms are Lipschitz functions of `g`, so they concentrate. A net argument
gives the operator norm.

## Main statements

* `ProbabilityTheory.measureReal_lt_norm_conjTranspose_mul_mul_sub_le`: fixed `D`.
* `ProbabilityTheory.measureReal_lt_norm_conjTranspose_mul_mul_sub_le_of_indepFun`: random `D`.
* `ProbabilityTheory.overwhelminglyLikely_norm_conjTranspose_mul_mul_sub_le`: with overwhelming
  probability, for `v = 1 / N`.

## References

* [R. Vershynin, *High-Dimensional Probability*, §4.4 and §6.2]

## Tags

Hanson-Wright inequality, Gaussian matrix, quadratic form, operator norm
-/

public section

open MeasureTheory Complex Matrix
open scoped NNReal InnerProductSpace ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {F S Ω : Type*} [Fintype F] [Fintype S] [DecidableEq F] [DecidableEq S]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}

omit [Fintype F] [DecidableEq F] in
/-- Two-sided tail bound for a sub-Gaussian variable, also when the variance proxy vanishes. -/
@[blueprint "lem:subgaussian-abs-tail"
  (title := /-- Two-sided sub-Gaussian tail -/)
  (statement := /-- If $Y$ is sub-Gaussian with variance proxy $c\ge0$, then $\mathbb P(|Y|>\sqrt{2cw})\le2e^{-w}$ for $w\ge0$. -/)
  (proof := /-- Apply \cref{cor:subexponential-tail-inverse} with $b=0$ to $Y$ and $-Y$, which is possible by \cref{lem:subexponential-zero}. -/)
  (latexEnv := "lemma")]
private theorem measureReal_sqrt_lt_abs_le [IsFiniteMeasure P] {Y : Ω → ℝ} {c : ℝ≥0}
    (hY : HasSubgaussianMGF Y c P) {w : ℝ} (hw : 0 ≤ w) :
    P.real {ω | √(2 * c * w) < |Y ω|} ≤ 2 * Real.exp (-w) := by
  have key {Z : Ω → ℝ} (hZ : HasSubgaussianMGF Z c P) :
      P.real {ω | √(2 * c * w) < Z ω} ≤ Real.exp (-w) := by
    simpa using (hasSubexponentialMGF_zero_iff.2 hZ).measureReal_sqrt_add_lt_le hw
  refine le_trans ?_ ((add_le_add (key hY) (key hY.neg)).trans_eq (two_mul _).symm)
  refine le_trans (measureReal_mono fun ω hω ↦ ?_) (measureReal_union_le _ _)
  exact lt_abs.1 (show √(2 * c * w) < |Y ω| from hω)

/-- Real-linear functionals of a Gaussian vector with covariance `v` times the identity. -/
@[blueprint "lem:isotropic-vector-functional"
  (title := /-- Functionals of an isotropic vector -/)
  (statement := /-- Let $g$ be a random vector in $\mathbb C^F$ with square integrable centred coordinates and $\mathbb E g_i\bar g_j=v\delta_{ij}$. If $L$ is a real-linear functional on $\mathbb C^F$, then $\mathbb EL(g)=0$ and $\mathbb EL(g)^2\le v\|L\|^2$. -/)
  (proof := /-- $L(g)=\operatorname{Re}\langle w,g\rangle$ with $\|w\|=\|L\|$, and $\mathbb E|\langle w,g\rangle|^2=v\|w\|^2$. -/)
  (latexEnv := "lemma")]
private theorem integral_dual_isotropic [IsFiniteMeasure P] {g : Ω → EuclideanSpace ℂ F}
    (hg : ∀ i, MemLp (fun ω ↦ g ω i) 2 P) (h0 : ∀ i, ∫ ω, g ω i ∂P = 0) {v : ℝ}
    (hv : ∀ i j, ∫ ω, g ω i * conj (g ω j) ∂P = if i = j then (v : ℂ) else 0)
    (L : StrongDual ℝ (EuclideanSpace ℂ F)) :
    ∫ ω, L (g ω) ∂P = 0 ∧ ∫ ω, L (g ω) ^ 2 ∂P ≤ v * ‖L‖ ^ 2 := by
  set w : EuclideanSpace ℂ F := (InnerProductSpace.toDual ℝ _).symm L
  have hw : ‖w‖ = ‖L‖ := LinearIsometryEquiv.norm_map _ _
  set z : Ω → ℂ := fun ω ↦ ∑ i, conj (w i) * g ω i
  have hL (ω : Ω) : L (g ω) = (z ω).re := by
    have h1 : L (g ω) = ⟪w, g ω⟫_ℝ := by simp [w]
    rw [h1]
    simp [z, PiLp.inner_apply, Complex.inner, re_sum, mul_comm]
  have hz : MemLp z 2 P := memLp_finsetSum _ fun i _ ↦ (hg i).const_mul _
  have hzi : Integrable z P := hz.integrable one_le_two
  have hz0 : ∫ ω, z ω ∂P = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ ((hg i).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, h0, mul_zero]
  have hg' (j : F) : MemLp (fun ω ↦ conj (g ω j)) 2 P := (hg j).star
  have hzz : ((∫ ω, ‖z ω‖ ^ 2 ∂P : ℝ) : ℂ) = v * ‖w‖ ^ 2 := by
    have e (ω : Ω) : ((‖z ω‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, conj (w i) * w j * (g ω i * conj (g ω j)) := by
      rw [← normSq_eq_norm_sq, ← mul_conj]
      simp only [z, map_sum, map_mul, conj_conj, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hi (i j : F) : Integrable (fun ω ↦ conj (w i) * w j * (g ω i * conj (g ω j))) P :=
      ((hg i).integrable_mul (hg' j)).const_mul _
    rw [← integral_complex_ofReal]
    simp only [e]
    have hn : (‖w‖ : ℂ) ^ 2 = ∑ i, w i * conj (w i) := by
      rw [← ofReal_pow, EuclideanSpace.norm_sq_eq, ofReal_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_conj, normSq_eq_norm_sq]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j, hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hi i j]
    simp only [integral_const_mul, hv, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    ring
  simp only [hL]
  constructor
  · have := integral_re hzi
    exact this.trans (by rw [hz0]; rfl)
  · rw [← hw]
    have h1 : ∫ ω, ‖z ω‖ ^ 2 ∂P = v * ‖w‖ ^ 2 := by exact_mod_cast hzz
    rw [← h1]
    refine integral_mono hz.re.integrable_sq (hz.integrable_norm_pow two_ne_zero) fun ω ↦ ?_
    exact sq_le_sq' (by linarith [neg_abs_le (z ω).re, abs_re_le_norm (z ω)])
      ((le_abs_self _).trans (abs_re_le_norm _))

/-- The mean of a quadratic form of an isotropic vector. -/
@[blueprint "lem:isotropic-vector-quadratic-mean"
  (title := /-- Mean of a quadratic form -/)
  (statement := /-- Let $g$ be a random vector in $\mathbb C^F$ with square integrable coordinates and $\mathbb E g_i\bar g_j=v\delta_{ij}$. Then $\mathbb E\operatorname{Re}\langle Dg,g\rangle=v\operatorname{Re}\operatorname{Tr}D$. -/)
  (proof := /-- Expand the form in coordinates. -/)
  (latexEnv := "lemma")]
private theorem integral_inner_isotropic {g : Ω → EuclideanSpace ℂ F}
    (hg : ∀ i, MemLp (fun ω ↦ g ω i) 2 P) {v : ℝ}
    (hv : ∀ i j, ∫ ω, g ω i * conj (g ω j) ∂P = if i = j then (v : ℂ) else 0)
    (D : Matrix F F ℂ) :
    ∫ ω, (⟪D.toEuclideanLin (g ω), g ω⟫_ℂ).re ∂P = v * D.trace.re := by
  have hg' (j : F) : MemLp (fun ω ↦ conj (g ω j)) 2 P := (hg j).star
  have hi (i j : F) : Integrable (fun ω ↦ D i j * (g ω j * conj (g ω i))) P :=
    ((hg j).integrable_mul (hg' i)).const_mul _
  have e (ω : Ω) : (⟪D.toEuclideanLin (g ω), g ω⟫_ℂ).re =
      (∑ i, ∑ j, D i j * (g ω j * conj (g ω i))).re := by
    rw [← inner_conj_symm, conj_re]
    simp only [PiLp.inner_apply, RCLike.inner_apply, ofLp_toLpLin, mulVec, dotProduct,
      Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∫ ω, ∑ i, ∑ j, D i j * (g ω j * conj (g ω i)) ∂P = v * D.trace := by
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j, trace,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hi i j]
    simp only [integral_const_mul, hv, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, diag_apply]
    ring
  simp only [e]
  refine (integral_re (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    hi i j)).trans ?_
  rw [hint]
  exact re_ofReal_mul _ _

/-- Lipschitz functions of an isotropic Gaussian vector concentrate. -/
@[blueprint "lem:isotropic-gaussian-concentration"
  (title := /-- Concentration for an isotropic Gaussian vector -/)
  (statement := /-- Let $g$ be a Gaussian vector in $\mathbb C^F$ with centred coordinates and $\mathbb E g_i\bar g_j=v\delta_{ij}$, and let $\varphi$ be $\sqrt\kappa$-Lipschitz. Then $\varphi(g)$ has variance at most $\kappa v$ and is sub-Gaussian about its mean with proxy $\kappa v$. -/)
  (proof := /-- \cref{lem:isotropic-vector-functional} bounds the variances of linear functionals. Apply \cref{cor:gaussian-vector-lipschitz-variance,thm:gaussian-vector-lipschitz}. -/)
  (latexEnv := "lemma")]
private theorem variance_le_and_hasSubgaussianMGF_isotropic {g : Ω → EuclideanSpace ℂ F}
    (hG : HasGaussianLaw g P)
    (h0 : ∀ i, ∫ ω, g ω i ∂P = 0) {v : ℝ≥0}
    (hv : ∀ i j, ∫ ω, g ω i * conj (g ω j) ∂P = if i = j then (v : ℂ) else 0) {κ : ℝ≥0}
    {φ : EuclideanSpace ℂ F → ℝ} (hφ : LipschitzWith (NNReal.sqrt κ) φ) :
    Var[fun ω ↦ φ (g ω); P] ≤ v * κ ∧
      HasSubgaussianMGF (fun ω ↦ φ (g ω) - ∫ ω', φ (g ω') ∂P) (v * κ) P := by
  have := hG.isProbabilityMeasure
  have hgi (i : F) : MemLp (fun ω ↦ g ω i) 2 P :=
    (hG.map_fun ((EuclideanSpace.proj i : EuclideanSpace ℂ F →L[ℂ] ℂ).restrictScalars ℝ)).memLp_two
  have hL := integral_dual_isotropic hgi h0 hv
  have key := And.intro
    (hG.variance_le_of_lipschitzWith (fun L ↦ (hL L).1) (fun L ↦ (hL L).2) hφ)
    (hG.hasSubgaussianMGF_of_lipschitzWith (fun L ↦ (hL L).1) (fun L ↦ (hL L).2) hφ)
  have hκ : (NNReal.sqrt κ : ℝ) ^ 2 = κ := by exact_mod_cast NNReal.sq_sqrt κ
  rwa [hκ, NNReal.sq_sqrt] at key

/-- Second moment of a Lipschitz function of an isotropic vector. -/
@[blueprint "lem:isotropic-gaussian-second-moment"
  (title := /-- Second moment of a Lipschitz function -/)
  (statement := /-- Let $g$ be a Gaussian vector in $\mathbb C^F$ with $\mathbb E g_i\bar g_j=v\delta_{ij}$ and let $\varphi$ be $\sqrt\kappa$-Lipschitz with $\varphi(0)=0$. Then $\varphi(g)$ is square integrable and $\mathbb E\varphi(g)^2\le\kappa v|F|$. -/)
  (proof := /-- $\varphi(g)^2\le\kappa\|g\|^2$ and $\mathbb E\|g\|^2=v|F|$. -/)
  (latexEnv := "lemma")]
private theorem memLp_two_and_integral_sq_le {g : Ω → EuclideanSpace ℂ F} (hG : HasGaussianLaw g P)
    {v : ℝ≥0}
    (hv : ∀ i j, ∫ ω, g ω i * conj (g ω j) ∂P = if i = j then (v : ℂ) else 0) {κ : ℝ≥0}
    {φ : EuclideanSpace ℂ F → ℝ} (hφ : LipschitzWith (NNReal.sqrt κ) φ) (hφ0 : φ 0 = 0) :
    MemLp (fun ω ↦ φ (g ω)) 2 P ∧
      ∫ ω, φ (g ω) ^ 2 ∂P ≤ κ * (v * Fintype.card F) := by
  have := hG.isProbabilityMeasure
  have hm := hG.aemeasurable
  have hgi (i : F) : MemLp (fun ω ↦ g ω i) 2 P :=
    (hG.map_fun ((EuclideanSpace.proj i : EuclideanSpace ℂ F →L[ℂ] ℂ).restrictScalars ℝ)).memLp_two
  have hκ : (NNReal.sqrt κ : ℝ) ^ 2 = κ := by exact_mod_cast NNReal.sq_sqrt κ
  have hle (x : EuclideanSpace ℂ F) : φ x ^ 2 ≤ κ * ‖x‖ ^ 2 := by
    have h1 := hφ.dist_le_mul x 0
    rw [hφ0, Real.dist_eq, sub_zero, dist_zero_right] at h1
    calc φ x ^ 2 ≤ (NNReal.sqrt κ * ‖x‖) ^ 2 := sq_le_sq' (neg_le_of_abs_le h1) (le_of_abs_le h1)
      _ = _ := by rw [mul_pow, hκ]
  have hgn : MemLp (fun ω ↦ ‖g ω‖) 2 P := hG.memLp_two.norm
  have hφ2 : MemLp (fun ω ↦ φ (g ω)) 2 P := by
    refine (hgn.const_mul (NNReal.sqrt κ : ℝ)).mono'
      (hφ.continuous.comp_aestronglyMeasurable hm.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    have h1 := hφ.dist_le_mul (g ω) 0
    rwa [hφ0, Real.dist_eq, sub_zero, dist_zero_right] at h1
  refine ⟨hφ2, ?_⟩
  refine (integral_mono hφ2.integrable_sq (hgn.integrable_sq.const_mul _)
    fun ω ↦ hle (g ω)).trans_eq ?_
  rw [integral_const_mul]
  congr 1
  have h1 (i : F) : ∫ ω, ‖g ω i‖ ^ 2 ∂P = v := by
    have h2 := hv i i
    simp only [mul_conj, normSq_eq_norm_sq, ite_true] at h2
    rw [integral_complex_ofReal] at h2
    exact_mod_cast h2
  simp only [EuclideanSpace.norm_sq_eq]
  rw [integral_finsetSum _ fun i _ ↦ (hgi i).integrable_norm_pow two_ne_zero]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Squares of Lipschitz functions of an isotropic Gaussian vector.** -/
@[blueprint "lem:isotropic-gaussian-square"
  (title := /-- Squares of Lipschitz functions -/)
  (statement := /-- Let $g$ be a Gaussian vector in $\mathbb C^F$ with centred coordinates and $\mathbb E g_i\bar g_j=v\delta_{ij}$, and let $\varphi\ge0$ be a $\sqrt\kappa$-Lipschitz function with $\varphi(0)=0$. Then $\mathbb P\big(|\varphi(g)^2-\mathbb E\varphi(g)^2|>\kappa v(2w+3\sqrt{w|F|}+1)\big)\le2e^{-w}$ for $w\ge0$. -/)
  (proof := /-- By \cref{lem:isotropic-gaussian-concentration}, $\varphi(g)$ has variance at most $\kappa v$ and is sub-Gaussian with proxy $\kappa v$. So $|\varphi(g)-m|\le r=\sqrt{2\kappa vw}$ with $m=\mathbb E\varphi(g)$, outside an event of probability $2e^{-w}$, by \cref{lem:subgaussian-abs-tail}. There $|\varphi(g)^2-m^2|\le r^2+2rm$, and $m^2\le\mathbb E\varphi(g)^2\le\kappa v|F|$ by \cref{lem:isotropic-gaussian-second-moment}. -/)
  (latexEnv := "lemma")]
private theorem measureReal_lt_abs_sq_sub_le {g : Ω → EuclideanSpace ℂ F} (hG : HasGaussianLaw g P)
    (h0 : ∀ i, ∫ ω, g ω i ∂P = 0) {v : ℝ≥0}
    (hv : ∀ i j, ∫ ω, g ω i * conj (g ω j) ∂P = if i = j then (v : ℂ) else 0) {κ : ℝ≥0}
    {φ : EuclideanSpace ℂ F → ℝ} (hφ : LipschitzWith (NNReal.sqrt κ) φ) (hφ0 : φ 0 = 0)
    (hφp : ∀ x, 0 ≤ φ x) {w : ℝ} (hw : 0 ≤ w) :
    MemLp (fun ω ↦ φ (g ω)) 2 P ∧
    P.real {ω | κ * v * (2 * w + 3 * √(w * Fintype.card F) + 1) <
      |φ (g ω) ^ 2 - ∫ ω', φ (g ω') ^ 2 ∂P|} ≤ 2 * Real.exp (-w) := by
  have := hG.isProbabilityMeasure
  obtain ⟨hvar, hsub⟩ := variance_le_and_hasSubgaussianMGF_isotropic hG h0 hv hφ
  obtain ⟨hφ2, hMle⟩ := memLp_two_and_integral_sq_le hG hv hφ hφ0
  refine ⟨hφ2, ?_⟩
  set m := ∫ ω, φ (g ω) ∂P
  set M := ∫ ω, φ (g ω) ^ 2 ∂P
  have hm0 : 0 ≤ m := integral_nonneg fun ω ↦ hφp _
  have hM : Var[fun ω ↦ φ (g ω); P] = M - m ^ 2 := variance_eq_sub hφ2
  set r := √(2 * ((v * κ : ℝ≥0) : ℝ) * w)
  set q := √(w * Fintype.card F)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 2 * (v * κ) * w := by
    rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  have hq2 : q ^ 2 = w * Fintype.card F := Real.sq_sqrt (by positivity)
  have hvκ : (0 : ℝ) ≤ v * κ := by positivity
  have hvar0 := variance_nonneg (fun ω ↦ φ (g ω)) P
  have hrm : 2 * (r * m) ≤ 3 * (v * κ * q) := by
    have h1 : m ^ 2 ≤ κ * (v * Fintype.card F) := by linarith
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (2 * (r * m)) ^ 2 = 4 * r ^ 2 * m ^ 2 := by ring
      _ ≤ 4 * r ^ 2 * (κ * (v * Fintype.card F)) := by gcongr
      _ = 8 * ((v * κ) ^ 2 * q ^ 2) := by rw [hr2, hq2]; ring
      _ ≤ 9 * ((v * κ) ^ 2 * q ^ 2) := by gcongr; norm_num
      _ = _ := by ring
  refine le_trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
    (measureReal_sqrt_lt_abs_le hsub hw)
  change r < |φ (g ω) - m|
  by_contra! hcon
  have hω' : κ * v * (2 * w + 3 * q + 1) < |φ (g ω) ^ 2 - M| := hω
  obtain ⟨h1, h2⟩ := abs_le.1 hcon
  have h3 : |φ (g ω) ^ 2 - M| ≤ r ^ 2 + 2 * (r * m) + v * κ := by
    rw [abs_le]
    constructor <;> nlinarith [hφp (g ω)]
  linarith

open scoped MatrixOrder in
/-- A Hermitian matrix is a difference of a Gram matrix and a multiple of the identity. -/
@[blueprint "lem:hermitian-gram"
  (title := /-- Quadratic forms as differences of squares -/)
  (statement := /-- Let $D$ be Hermitian with $\|D\|\le K$. There is a matrix $B$ with $\|Bx\|^2=\langle Dx,x\rangle+K\|x\|^2$ and $\|Bx\|^2\le2K\|x\|^2$ for all $x$. -/)
  (proof := /-- $D+K$ is positive semidefinite, so $D+K=B^*B$. -/)
  (latexEnv := "lemma")]
private theorem exists_gram {D : Matrix F F ℂ} (hD : D.IsHermitian) {K : ℝ} (hK : ‖D‖ ≤ K) :
    ∃ B : Matrix F F ℂ, ∀ x : EuclideanSpace ℂ F,
      ‖B.toEuclideanLin x‖ ^ 2 = (⟪D.toEuclideanLin x, x⟫_ℂ).re + K * ‖x‖ ^ 2 ∧
        ‖B.toEuclideanLin x‖ ^ 2 ≤ 2 * K * ‖x‖ ^ 2 := by
  have hq (x : EuclideanSpace ℂ F) : |(⟪D.toEuclideanLin x, x⟫_ℂ).re| ≤ K * ‖x‖ ^ 2 := by
    calc |(⟪D.toEuclideanLin x, x⟫_ℂ).re| ≤ ‖⟪D.toEuclideanLin x, x⟫_ℂ‖ := abs_re_le_norm _
      _ ≤ ‖D.toEuclideanLin x‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ (‖D‖ * ‖x‖) * ‖x‖ := by gcongr; exact D.l2_opNorm_mulVec x
      _ ≤ _ := by rw [mul_assoc, ← sq]; gcongr
  have hadd (x : EuclideanSpace ℂ F) :
      (D + (K : ℂ) • 1).toEuclideanLin x = D.toEuclideanLin x + (K : ℂ) • x := by
    rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, toLpLin_one,
      LinearMap.id_apply]
  have hin (x : EuclideanSpace ℂ F) : (⟪(D + (K : ℂ) • 1).toEuclideanLin x, x⟫_ℂ).re =
      (⟪D.toEuclideanLin x, x⟫_ℂ).re + K * ‖x‖ ^ 2 := by
    rw [hadd, inner_add_left, inner_smul_left, add_re, conj_ofReal, inner_self_eq_norm_sq_to_K]
    congr 1
    rw [re_ofReal_mul]
    norm_cast
  have hH : (D + (K : ℂ) • (1 : Matrix F F ℂ)).IsHermitian :=
    hD.add (by simp [IsHermitian, conjTranspose_smul])
  have hpos : (D + (K : ℂ) • (1 : Matrix F F ℂ)).PosSemidef := by
    rw [← Matrix.isPositive_toEuclideanLin_iff]
    refine ⟨Matrix.isSymmetric_toEuclideanLin_iff.2 hH, fun x ↦ ?_⟩
    change 0 ≤ (⟪(D + (K : ℂ) • 1).toEuclideanLin x, x⟫_ℂ).re
    rw [hin]
    linarith [neg_le_of_abs_le (hq x)]
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hpos.nonneg
  have e (x : EuclideanSpace ℂ F) : ‖B.toEuclideanLin x‖ ^ 2 =
      (⟪D.toEuclideanLin x, x⟫_ℂ).re + K * ‖x‖ ^ 2 := by
    rw [← hin, hB, star_eq_conjTranspose, toLpLin_mul_same, LinearMap.comp_apply,
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  exact ⟨B, fun x ↦ ⟨e x, by rw [e]; linarith [le_of_abs_le (hq x)]⟩⟩

/-- **Quadratic form of an isotropic Gaussian vector.** -/
@[blueprint "lem:isotropic-gaussian-quadratic"
  (title := /-- Quadratic form of an isotropic Gaussian vector -/)
  (statement := /-- Let $g$ be a Gaussian vector in $\mathbb C^F$ with centred coordinates and $\mathbb E g_i\bar g_j=v\delta_{ij}$, let $D$ be Hermitian with $\|D\|\le K$, and $w\ge1$. Then $\mathbb P\big(|\langle Dg,g\rangle-v\operatorname{Tr}D|>12Kv(w+\sqrt{w|F|})\big)\le4e^{-w}$. -/)
  (proof := /-- By \cref{lem:hermitian-gram}, $\langle Dg,g\rangle=\|Bg\|^2-K\|g\|^2$. Both terms are squares of $\sqrt{2K}$-Lipschitz functions of $g$, and \cref{lem:isotropic-gaussian-square} applies to each. The mean is given by \cref{lem:isotropic-vector-quadratic-mean}. -/)
  (latexEnv := "lemma")]
private theorem measureReal_lt_abs_inner_sub_le {g : Ω → EuclideanSpace ℂ F}
    (hG : HasGaussianLaw g P) (h0 : ∀ i, ∫ ω, g ω i ∂P = 0) {v : ℝ≥0}
    (hv : ∀ i j, ∫ ω, g ω i * conj (g ω j) ∂P = if i = j then (v : ℂ) else 0)
    {D : Matrix F F ℂ} (hD : D.IsHermitian) {K : ℝ≥0} (hK : ‖D‖ ≤ K) {w : ℝ} (hw : 1 ≤ w) :
    P.real {ω | 12 * K * v * (w + √(w * Fintype.card F)) <
      |(⟪D.toEuclideanLin (g ω), g ω⟫_ℂ).re - v * D.trace.re|} ≤ 4 * Real.exp (-w) := by
  have := hG.isProbabilityMeasure
  have hw0 : 0 ≤ w := by linarith
  obtain ⟨B, hB⟩ := exists_gram hD hK
  have hsq : (NNReal.sqrt (2 * K) : ℝ) ^ 2 = 2 * K := by exact_mod_cast NNReal.sq_sqrt (2 * K)
  have hlip (T : EuclideanSpace ℂ F →ₗ[ℂ] EuclideanSpace ℂ F)
      (hT : ∀ x, ‖T x‖ ^ 2 ≤ 2 * K * ‖x‖ ^ 2) :
      LipschitzWith (NNReal.sqrt (2 * K)) fun x ↦ ‖T x‖ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hsq]
    exact hT _
  let T : EuclideanSpace ℂ F →ₗ[ℂ] EuclideanSpace ℂ F := ((√K : ℝ) : ℂ) • LinearMap.id
  have hTn (x : EuclideanSpace ℂ F) : ‖T x‖ ^ 2 = K * ‖x‖ ^ 2 := by
    simp only [T, LinearMap.smul_apply, LinearMap.id_apply, norm_smul, norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    rw [Real.sq_sqrt (NNReal.coe_nonneg K)]
  obtain ⟨hm₁, h₁⟩ := measureReal_lt_abs_sq_sub_le hG h0 hv (hlip _ fun x ↦ (hB x).2) (by simp)
    (fun x ↦ norm_nonneg _) hw0
  obtain ⟨hm₂, h₂⟩ := measureReal_lt_abs_sq_sub_le hG h0 hv (φ := fun x ↦ ‖T x‖)
    (hlip T fun x ↦ by
      rw [hTn]
      nlinarith [K.val_nonneg, sq_nonneg ‖x‖, mul_nonneg K.val_nonneg (sq_nonneg ‖x‖)])
    (by simp) (fun x ↦ norm_nonneg _) hw0
  have hdiff (ω : Ω) : (⟪D.toEuclideanLin (g ω), g ω⟫_ℂ).re =
      ‖B.toEuclideanLin (g ω)‖ ^ 2 - ‖T (g ω)‖ ^ 2 := by rw [(hB _).1, hTn]; ring
  have hE : ∫ ω, ‖B.toEuclideanLin (g ω)‖ ^ 2 ∂P - ∫ ω, ‖T (g ω)‖ ^ 2 ∂P = v * D.trace.re := by
    rw [← integral_sub hm₁.integrable_sq hm₂.integrable_sq]
    simp only [← hdiff]
    exact integral_inner_isotropic (fun i ↦ (hG.map_fun ((EuclideanSpace.proj i :
      EuclideanSpace ℂ F →L[ℂ] ℂ).restrictScalars ℝ)).memLp_two) hv D
  set q := √(w * Fintype.card F)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hKv : (0 : ℝ) ≤ K * v := by positivity
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring)))
  have hω' : 12 * K * v * (w + q) <
    |(⟪D.toEuclideanLin (g ω), g ω⟫_ℂ).re - v * D.trace.re| := hω
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
  obtain ⟨c₁, c₂⟩ := hcon
  rw [hdiff, ← hE] at hω'
  have h3 := abs_sub (‖B.toEuclideanLin (g ω)‖ ^ 2 - ∫ ω, ‖B.toEuclideanLin (g ω)‖ ^ 2 ∂P)
    (‖T (g ω)‖ ^ 2 - ∫ ω, ‖T (g ω)‖ ^ 2 ∂P)
  rw [sub_sub_sub_comm] at h3
  push_cast at c₁ c₂
  have h4 : (2 * K * v * (2 * w + 3 * q + 1) : ℝ) ≤ 6 * (K * v) * (w + q) := by nlinarith
  linarith

/-! ### Matrices -/

section Matrix

variable {X : Ω → Matrix F S ℂ} {v : ℝ≥0}

omit [Fintype F] in
/-- A Gaussian matrix applied to a unit vector is an isotropic Gaussian vector. -/
@[blueprint "lem:gaussian-matrix-vector"
  (title := /-- A Gaussian matrix applied to a unit vector -/)
  (statement := /-- Let $X$ be a complex Gaussian $F\times S$ matrix with centred entries and $\mathbb E X_{ia}\bar X_{jb}=v\delta_{ij}\delta_{ab}$, and $x\in\mathbb C^S$ a unit vector. Then $g=Xx$ is a Gaussian vector with centred coordinates and $\mathbb E g_i\bar g_j=v\delta_{ij}$. -/)
  (proof := /-- $g$ is a linear image of $X$. Expand the second moments. -/)
  (latexEnv := "lemma")]
private theorem toEuclideanLin_gaussian [Finite F] (hX : HasGaussianLaw (fun ω i a ↦ X ω i a) P)
    (h0 : ∀ i a, ∫ ω, X ω i a ∂P = 0)
    (hv : ∀ i j a b, ∫ ω, X ω i a * conj (X ω j b) ∂P = if i = j ∧ a = b then (v : ℂ) else 0)
    {x : EuclideanSpace ℂ S} (hx : ‖x‖ = 1) :
    HasGaussianLaw (fun ω ↦ (X ω).toEuclideanLin x) P ∧
      (∀ i, ∫ ω, (X ω).toEuclideanLin x i ∂P = 0) ∧
      ∀ i j, ∫ ω, (X ω).toEuclideanLin x i * conj ((X ω).toEuclideanLin x j) ∂P =
        if i = j then (v : ℂ) else 0 := by
  have := Fintype.ofFinite F
  have := hX.isProbabilityMeasure
  have hXi (i : F) (a : S) : MemLp (fun ω ↦ X ω i a) 2 P :=
    (hX.map_fun ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℂ) a).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ S → ℂ) i))).memLp_two
  have hXi' (i : F) (a : S) : MemLp (fun ω ↦ conj (X ω i a)) 2 P := (hXi i a).star
  have hent (ω : Ω) (i : F) : (X ω).toEuclideanLin x i = ∑ a, x a * X ω i a := by
    simp only [ofLp_toLpLin, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  let T : (F → S → ℂ) →ₗ[ℝ] EuclideanSpace ℂ F :=
    ((LinearMap.applyₗ x).comp (Matrix.toEuclideanLin (𝕜 := ℂ) (m := F) (n := S)).toLinearMap
      ).restrictScalars ℝ
  refine ⟨hX.map_fun T.toContinuousLinearMap, fun i ↦ ?_, fun i j ↦ ?_⟩
  · simp only [hent]
    rw [integral_finsetSum _ fun a _ ↦ ((hXi i a).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun a _ ↦ by rw [integral_const_mul, h0, mul_zero]
  · have e (ω : Ω) : (X ω).toEuclideanLin x i * conj ((X ω).toEuclideanLin x j) =
        ∑ a, ∑ b, x a * conj (x b) * (X ω i a * conj (X ω j b)) := by
      simp only [hent, map_sum, map_mul, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hi (a b : S) : Integrable (fun ω ↦ x a * conj (x b) * (X ω i a * conj (X ω j b))) P :=
      ((hXi i a).integrable_mul (hXi' j b)).const_mul _
    have hn : ∑ a, x a * conj (x a) = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq x
      rw [hx, one_pow] at h1
      simp only [mul_conj, normSq_eq_norm_sq]
      exact_mod_cast h1.symm
    simp only [e]
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hi a b]
    have h2 (a : S) : ∫ ω, ∑ b, x a * conj (x b) * (X ω i a * conj (X ω j b)) ∂P =
        x a * conj (x a) * if i = j then (v : ℂ) else 0 := by
      rw [integral_finsetSum _ fun b _ ↦ hi a b]
      simp only [integral_const_mul, hv, ite_and]
      split_ifs <;> simp
    simp only [h2]
    rw [← Finset.sum_mul, hn, one_mul]

/-- **Quadratic form of a Gaussian matrix, fixed middle matrix.** Let `X` be a complex Gaussian
`F × S` matrix with centred uncorrelated entries of variance `v`, and `D` Hermitian with `‖D‖ ≤ K`.
With `w = 4 * |S| + u + 2`, the norm of `X* D X - v * tr D` is at most
`384 * K * v * (w + √(w * |F|))` outside an event of probability `exp (-u)`. -/
@[blueprint "thm:gaussian-matrix-quadratic"
  (title := /-- Quadratic form of a Gaussian matrix -/)
  (statement := /-- Let $X$ be a complex Gaussian $F\times S$ matrix with centred entries and $\mathbb E X_{ia}\bar X_{jb}=v\delta_{ij}\delta_{ab}$, let $D$ be a Hermitian matrix with $\|D\|\le K$, and $u\ge0$, $w=4|S|+u+2$. Then $\mathbb P\big(\|X^*DX-v\operatorname{Tr}D\cdot I\|>384Kv(w+\sqrt{w|F|})\big)\le e^{-u}$. -/)
  (proof := /-- For a unit vector $x$, \cref{lem:gaussian-matrix-vector,lem:isotropic-gaussian-quadratic} bound the quadratic form of $X^*DX-v\operatorname{Tr}D$ at $x$ outside an event of probability $4e^{-w}$. By \cref{thm:hermitian-matrix-norm-union} the norm exceeds $32$ times this bound with probability at most $25^{|S|}4e^{-w}\le e^{-u}$. -/)
  (latexEnv := "theorem")]
theorem measureReal_lt_norm_conjTranspose_mul_mul_sub_le
    (hX : HasGaussianLaw (fun ω i a ↦ X ω i a) P) (h0 : ∀ i a, ∫ ω, X ω i a ∂P = 0)
    (hv : ∀ i j a b, ∫ ω, X ω i a * conj (X ω j b) ∂P = if i = j ∧ a = b then (v : ℂ) else 0)
    {D : Matrix F F ℂ} (hD : D.IsHermitian) {K : ℝ≥0} (hK : ‖D‖ ≤ K) {u w : ℝ} (hu : 0 ≤ u)
    (hw : w = 4 * Fintype.card S + u + 2) :
    P.real {ω | 384 * K * v * (w + √(w * Fintype.card F)) <
      ‖(X ω)ᴴ * D * X ω - ((v : ℂ) * D.trace) • 1‖} ≤ Real.exp (-u) := by
  have := hX.isProbabilityMeasure
  have hw1 : 1 ≤ w := by rw [hw]; linarith [(Nat.cast_nonneg (Fintype.card S) : (0 : ℝ) ≤ _)]
  have htr : conj D.trace = D.trace := by
    have h1 := trace_conjTranspose D
    rw [hD.eq] at h1
    exact h1.symm
  have htr' : D.trace = D.trace.re := (conj_eq_iff_re.1 htr).symm
  have hH (ω : Ω) : ((X ω)ᴴ * D * X ω - ((v : ℂ) * D.trace) • 1).IsHermitian := by
    refine (isHermitian_conjTranspose_mul_mul _ hD).sub ?_
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_def, map_mul, htr, conj_ofReal]
  have hq (ω : Ω) {x : EuclideanSpace ℂ S} (hx : ‖x‖ = 1) :
      (⟪((X ω)ᴴ * D * X ω - ((v : ℂ) * D.trace) • 1).toEuclideanLin x, x⟫_ℂ).re =
        (⟪D.toEuclideanLin ((X ω).toEuclideanLin x), (X ω).toEuclideanLin x⟫_ℂ).re -
          v * D.trace.re := by
    have h1 : ((X ω)ᴴ * D * X ω).toEuclideanLin x =
        (X ω)ᴴ.toEuclideanLin (D.toEuclideanLin ((X ω).toEuclideanLin x)) := by
      rw [toLpLin_mul_same, toLpLin_mul_same]; rfl
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, toLpLin_one,
      LinearMap.id_apply, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, hx, h1,
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left, htr', sub_re]
    simp
  have hτ : 0 ≤ 12 * K * v * (w + √(w * Fintype.card F)) := by positivity
  have hmain := measureReal_lt_l2_opNorm_le_of_quadratic (P := P) hH hτ
    (p := 4 * Real.exp (-w)) (by positivity) fun x hx ↦ by
      obtain ⟨g₁, g₂, g₃⟩ := toEuclideanLin_gaussian hX h0 hv hx
      simp only [hq _ hx]
      exact measureReal_lt_abs_inner_sub_le g₁ g₂ g₃ hD hK hw1
  have e : 32 * (12 * K * v * (w + √(w * Fintype.card F))) =
      384 * K * v * (w + √(w * Fintype.card F)) := by ring
  rw [e] at hmain
  refine hmain.trans ?_
  have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h25 : (25 : ℝ) ≤ Real.exp 4 := by
    calc (25 : ℝ) ≤ 2.7 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := by gcongr
      _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    calc (4 : ℝ) ≤ 2.7 ^ 2 := by norm_num
      _ ≤ Real.exp 1 ^ 2 := by gcongr
      _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
  calc (25 : ℝ) ^ Fintype.card S * (4 * Real.exp (-w))
      ≤ Real.exp 4 ^ Fintype.card S * (Real.exp 2 * Real.exp (-w)) := by gcongr
    _ = Real.exp (-u) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add, hw]
        congr 1
        ring

omit [Fintype S] [DecidableEq F] in
/-- The operator norm is measurable with respect to the entries. -/
@[blueprint "lem:l2-norm-measurable"
  (title := /-- Measurability of the operator norm -/)
  (statement := /-- The operator norm is a continuous, hence measurable, function of the entries of a matrix. -/)
  (proof := /-- Every norm on a finite-dimensional space is continuous for the product topology. -/)
  (latexEnv := "lemma")]
private theorem measurable_l2_opNorm [Fintype S] :
    Measurable fun M : F → S → ℂ ↦ ‖(of M : Matrix F S ℂ)‖ := by
  let T : (F → S → ℂ) →ₗ[ℂ] (EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ F) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.toEuclideanLin (𝕜 := ℂ) (m := F) (n := S)).toLinearMap
  exact (T.continuous_of_finiteDimensional.norm).measurable

/-- **Quadratic form of a Gaussian matrix, independent middle matrix.** The bound of
`measureReal_lt_norm_conjTranspose_mul_mul_sub_le` for a random Hermitian matrix `D` independent of
`X`, on the event `‖D‖ ≤ K`. -/
@[blueprint "thm:gaussian-matrix-quadratic-independent"
  (title := /-- Quadratic form with an independent matrix -/)
  (statement := /-- Let $X$ be as in \cref{thm:gaussian-matrix-quadratic}, $D$ a random Hermitian matrix independent of $X$, $K,u\ge0$ and $w=4|S|+u+2$. Then $\mathbb P\big(\|D\|\le K,\ \|X^*DX-v\operatorname{Tr}D\cdot I\|>384Kv(w+\sqrt{w|F|})\big)\le e^{-u}$. -/)
  (proof := /-- Condition on $D$, that is, apply Fubini's theorem to the law of $(X,D)$, and use \cref{thm:gaussian-matrix-quadratic} for every value of $D$. The event is measurable by \cref{lem:l2-norm-measurable}. -/)
  (latexEnv := "theorem")]
theorem measureReal_lt_norm_conjTranspose_mul_mul_sub_le_of_indepFun
    (hX : HasGaussianLaw (fun ω i a ↦ X ω i a) P) (h0 : ∀ i a, ∫ ω, X ω i a ∂P = 0)
    (hv : ∀ i j a b, ∫ ω, X ω i a * conj (X ω j b) ∂P = if i = j ∧ a = b then (v : ℂ) else 0)
    {D : Ω → Matrix F F ℂ} (hD : ∀ ω, (D ω).IsHermitian) (hDm : ∀ i j, Measurable fun ω ↦ D ω i j)
    (hind : IndepFun X D P) {K : ℝ≥0} {u w : ℝ} (hu : 0 ≤ u)
    (hw : w = 4 * Fintype.card S + u + 2) :
    P.real {ω | ‖D ω‖ ≤ K ∧ 384 * K * v * (w + √(w * Fintype.card F)) <
      ‖(X ω)ᴴ * D ω * X ω - ((v : ℂ) * (D ω).trace) • 1‖} ≤ Real.exp (-u) := by
  have := hX.isProbabilityMeasure
  set C := 384 * K * v * (w + √(w * Fintype.card F))
  let X' : Ω → F → S → ℂ := fun ω i a ↦ X ω i a
  let D' : Ω → F → F → ℂ := fun ω i j ↦ D ω i j
  -- Express the event in entry coordinates for the product law.
  let N (p : (F → S → ℂ) × (F → F → ℂ)) : S → S → ℂ := fun a b ↦
    ∑ j, (∑ i, conj (p.1 i a) * p.2 i j) * p.1 j b - (v * ∑ i, p.2 i i) * (1 : Matrix S S ℂ) a b
  have hN (M : Matrix F S ℂ) (E : Matrix F F ℂ) :
      of (N (fun i a ↦ M i a, fun i j ↦ E i j)) = Mᴴ * E * M - ((v : ℂ) * E.trace) • 1 := by
    ext a b
    simp only [N, of_apply, Matrix.sub_apply, Matrix.mul_apply, conjTranspose_apply, star_def,
      Matrix.smul_apply, smul_eq_mul, trace, diag_apply]
  have hNm : Measurable N := by
    refine measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦ ?_
    fun_prop
  let A : Set ((F → S → ℂ) × (F → F → ℂ)) :=
    {p | (∀ i j, conj (p.2 j i) = p.2 i j) ∧ ‖(of p.2 : Matrix F F ℂ)‖ ≤ K ∧
      C < ‖(of (N p) : Matrix S S ℂ)‖}
  have hA : MeasurableSet A := by
    change MeasurableSet ({p | ∀ i j, conj (p.2 j i) = p.2 i j} ∩
      ({p | ‖(of p.2 : Matrix F F ℂ)‖ ≤ K} ∩ {p | C < ‖(of (N p) : Matrix S S ℂ)‖}) :
      Set ((F → S → ℂ) × (F → F → ℂ)))
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        measurableSet_eq_fun (by fun_prop) (by fun_prop)
    · exact measurableSet_le (measurable_l2_opNorm.comp measurable_snd) measurable_const
    · exact measurableSet_lt measurable_const (measurable_l2_opNorm.comp hNm)
  -- Independence lets us integrate the fixed-matrix estimate over the law of D.
  have hX'm : AEMeasurable X' P := hX.aemeasurable
  have hD'm : AEMeasurable D' P :=
    (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ hDm i j).aemeasurable
  have hind' : IndepFun X' D' P := hind
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hX'm hD'm).1 hind'
  have : IsProbabilityMeasure (P.map D') :=
    (Measure.isProbabilityMeasure_map_iff hD'm).2 inferInstance
  have hslice (E : F → F → ℂ) :
      (P.map X') ((fun x ↦ (x, E)) ⁻¹' A) ≤ ENNReal.ofReal (Real.exp (-u)) := by
    rw [Measure.map_apply_of_aemeasurable hX'm (measurable_prodMk_right hA)]
    by_cases hE : (∀ i j, conj (E j i) = E i j) ∧ ‖(of E : Matrix F F ℂ)‖ ≤ K
    · have hEH : (of E : Matrix F F ℂ).IsHermitian := by ext i j; exact hE.1 i j
      have hb := measureReal_lt_norm_conjTranspose_mul_mul_sub_le hX h0 hv hEH hE.2 hu hw
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
      refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono (fun ω hω ↦ ?_)
        (measure_ne_top _ _)) hb)
      exact hω.2.2.trans_eq (congrArg norm (hN (X ω) (of E)))
    · have hempty : X' ⁻¹' ((fun x ↦ (x, E)) ⁻¹' A) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hω ↦ hE ⟨hω.1, hω.2.1⟩
      rw [hempty, measure_empty]
      exact zero_le
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) ?_
  calc P {ω | ‖D ω‖ ≤ K ∧ C < ‖(X ω)ᴴ * D ω * X ω - ((v : ℂ) * (D ω).trace) • 1‖}
      ≤ P ((fun ω ↦ (X' ω, D' ω)) ⁻¹' A) := by
        refine measure_mono fun ω hω ↦ ⟨fun i j ↦ (hD ω).apply i j, hω.1, ?_⟩
        exact hω.2.trans_eq (congrArg norm (hN (X ω) (D ω)).symm)
    _ = ((P.map X').prod (P.map D')) A := by
        rw [← hlaw, Measure.map_apply_of_aemeasurable (hX'm.prodMk hD'm) hA]
    _ = ∫⁻ E, (P.map X') ((fun x ↦ (x, E)) ⁻¹' A) ∂P.map D' := Measure.prod_apply_symm hA
    _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (-u)) ∂P.map D' := lintegral_mono hslice
    _ = _ := by simp

end Matrix

/-! ### Overwhelming probability -/

/-- The bound of the theorem below in terms of powers of the dimension. -/
@[blueprint "lem:gaussian-quadratic-numerics"
  (title := /-- Size of the error -/)
  (statement := /-- Let $N\ge1$, $0\le s,f\le N$, $\varepsilon>0$, $\delta=\min(\varepsilon,1)$, $N^\delta\ge2$ and $w=4s+N^\delta+2$. Then $\frac1N(w+\sqrt{wf})\le7(\sqrt{s/N}+N^{-1/2+\varepsilon})$. -/)
  (proof := /-- With $y=\sqrt{w/N}$ the left side is at most $y^2+y$. Here $w\le4s+2N^\delta\le6N$, so $y\le\frac52$, and $y\le2\sqrt{s/N}+2N^{(\delta-1)/2}$. -/)
  (latexEnv := "lemma")]
private theorem error_le {N s f ε w : ℝ} (hN : 1 ≤ N) (hs0 : 0 ≤ s) (hs : s ≤ N) (hf0 : 0 ≤ f)
    (hf : f ≤ N) (hε : 0 < ε) (h2 : 2 ≤ N ^ min ε 1) (hw : w = 4 * s + N ^ min ε 1 + 2) :
    N⁻¹ * (w + √(w * f)) ≤ 7 * (√(s / N) + N ^ (-(1 / 2) + ε)) := by
  have hN0 : 0 < N := by linarith
  set δ := min ε 1
  have hδN : N ^ δ ≤ N := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN (min_le_right ε 1)
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  set y := √(w / N)
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy2 : y ^ 2 = w / N := Real.sq_sqrt (by positivity)
  have hy : y ≤ 5 / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ hN0, hw]
    linarith
  have h1 : N⁻¹ * √(w * f) ≤ y := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), inv_pow, inv_mul_eq_div, div_le_div_iff₀
      (by positivity) hN0]
    nlinarith [mul_le_mul_of_nonneg_left hf (mul_nonneg hw0 hN0.le)]
  set a := √(s / N)
  set b := N ^ (-(1 / 2) + ε)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.rpow_nonneg hN0.le _
  have hyab : y ≤ 2 * (a + b) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have ha2 : a ^ 2 = s / N := Real.sq_sqrt (by positivity)
    have hb2 : N ^ δ / N ≤ b ^ 2 := by
      rw [← Real.rpow_natCast b 2, ← Real.rpow_mul hN0.le, ← Real.rpow_sub_one hN0.ne']
      refine Real.rpow_le_rpow_of_exponent_le hN ?_
      push_cast
      linarith [min_le_left ε 1]
    calc w / N ≤ (4 * s + 2 * N ^ δ) / N := by rw [hw]; gcongr ?_ / N; linarith
      _ = 4 * (s / N) + 2 * (N ^ δ / N) := by ring
      _ ≤ 4 * a ^ 2 + 2 * b ^ 2 := by rw [ha2]; linarith
      _ ≤ _ := by nlinarith [mul_nonneg ha0 hb0]
  calc N⁻¹ * (w + √(w * f)) = w / N + N⁻¹ * √(w * f) := by ring
    _ ≤ y ^ 2 + y := by rw [hy2]; linarith
    _ ≤ 7 / 2 * y := by nlinarith
    _ ≤ _ := by linarith

variable {I : Type*} {F S Ω : I → Type*} [∀ i, Fintype (F i)] [∀ i, Fintype (S i)]
  [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (S i)] [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} {size : I → ℕ} {X : ∀ i, Ω i → Matrix (F i) (S i) ℂ}
  {D : ∀ i, Ω i → Matrix (F i) (F i) ℂ}

open Filter in
/-- **Quadratic form of a Gaussian matrix, with overwhelming probability.** Let `X i` be complex
Gaussian matrices with centred uncorrelated entries of variance `1 / N i` and at most `N i` rows and
columns, and `D i` random Hermitian matrices independent of `X i`. With overwhelming probability,
`‖D‖ ≤ K` implies that `X* D X - tr D / N` has norm at most
`2688 * K * (√(|S| / N) + N ^ (-1/2 + ε))`. -/
@[blueprint "thm:gaussian-matrix-quadratic-overwhelming"
  (title := /-- Quadratic form with overwhelming probability -/)
  (statement := /-- For $i\in I$ let $X_i$ be a complex Gaussian $F_i\times S_i$ matrix with centred uncorrelated entries of variance $1/N_i$ as in \cref{thm:gaussian-matrix-quadratic}, where $|F_i|,|S_i|\le N_i$, and $D_i$ a random Hermitian matrix independent of $X_i$. Let $K\ge0$ and $\varepsilon>0$. With overwhelming probability, \cref{def:overwhelming}, $\|D_i\|\le K$ implies $\|X_i^*D_iX_i-\frac1{N_i}\operatorname{Tr}D_i\cdot I\|\le2688K\big(\sqrt{|S_i|/N_i}+N_i^{-1/2+\varepsilon}\big)$. -/)
  (proof := /-- \cref{thm:gaussian-matrix-quadratic-independent} with $v=1/N_i$ and $u=N_i^{\min(\varepsilon,1)}$. The bound is estimated by \cref{lem:gaussian-quadratic-numerics}, the probability by \cref{lem:overwhelming-of-exponential}. -/)
  (latexEnv := "theorem")]
theorem overwhelminglyLikely_norm_conjTranspose_mul_mul_sub_le
    (hX : ∀ i, HasGaussianLaw (fun ω k a ↦ X i ω k a) (P i))
    (h0 : ∀ i k a, ∫ ω, X i ω k a ∂P i = 0)
    (hv : ∀ i k l a b, ∫ ω, X i ω k a * conj (X i ω l b) ∂P i =
      if k = l ∧ a = b then (size i : ℂ)⁻¹ else 0)
    (hD : ∀ i ω, (D i ω).IsHermitian) (hDm : ∀ i k l, Measurable fun ω ↦ D i ω k l)
    (hind : ∀ i, IndepFun (X i) (D i) (P i)) (hF : ∀ i, Fintype.card (F i) ≤ size i)
    (hS : ∀ i, Fintype.card (S i) ≤ size i) (K : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P size fun i ↦
      {ω | ‖D i ω‖ ≤ K → ‖(X i ω)ᴴ * D i ω * X i ω - ((D i ω).trace / size i) • 1‖ ≤
        2688 * K * (√(Fintype.card (S i) / size i) + (size i : ℝ) ^ (-(1 / 2) + ε))} := by
  have hδ : 0 < min ε 1 := lt_min hε one_pos
  have := fun i ↦ (hX i).isProbabilityMeasure
  refine .of_measureReal_le_exp hδ ?_
  filter_upwards [eventually_le_size size 1, eventually_const_le_rpow size 2 hδ] with i h1 h2
  have hb := measureReal_lt_norm_conjTranspose_mul_mul_sub_le_of_indepFun (hX i) (h0 i)
    (v := (size i : ℝ≥0)⁻¹) (fun k l a b ↦ by rw [hv]; push_cast; rfl) (hD i) (hDm i) (hind i)
    (K := K) (u := (size i : ℝ) ^ min ε 1) (by positivity) rfl
  refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans hb
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Classical.not_imp, not_le] at hω
  refine ⟨hω.1, lt_of_le_of_lt ?_ (hω.2.trans_eq ?_)⟩
  · have he := error_le h1 (Nat.cast_nonneg (Fintype.card (S i))) (by exact_mod_cast hS i)
      (Nat.cast_nonneg (Fintype.card (F i))) (by exact_mod_cast hF i) hε h2 rfl
    push_cast
    calc _ = 384 * K * ((size i : ℝ)⁻¹ * (4 * Fintype.card (S i) + (size i : ℝ) ^ min ε 1 + 2 +
          √((4 * Fintype.card (S i) + (size i : ℝ) ^ min ε 1 + 2) * Fintype.card (F i)))) := by ring
      _ ≤ 384 * K * (7 * (√(Fintype.card (S i) / size i) + (size i : ℝ) ^ (-(1 / 2) + ε))) := by
          gcongr
      _ = _ := by ring
  · push_cast
    rw [div_eq_inv_mul]

end ProbabilityTheory

end

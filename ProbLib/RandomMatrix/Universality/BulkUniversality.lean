/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.QVE.BulkPoint
public import ProbLib.QVE.Regularity.Dependence
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType
public import ProbLib.RandomMatrix.Model.SymmetryClass
public import ProbLib.RandomMatrix.Universality.InterpolationGaps

import Architect
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import ProbLib.Analysis.PowerScales
import ProbLib.Probability.Quantile
import ProbLib.QVE.Regularity.BulkDensity
import ProbLib.RandomMatrix.Universality.GaussianPartRemoval
import ProbLib.RandomMatrix.Universality.LocalDensity

/-!
# Universality of the gaps in the bulk

Let `H` be a Wigner-type matrix of dimension `N`, complex Hermitian and full or real symmetric with variances
bounded below by `q / N`. Assume flat variances and relative moment bounds.
In the bulk of the spectrum the gaps between eigenvalues with fixed labels,
normalised by the density of states, have asymptotically the same joint law as the gaps in the middle of the
spectrum of the GUE, respectively of the GOE. The errors are powers of `N` and are uniform in `H`.

The proof has three steps. The density at the random eigenvalue is replaced by the density at a fixed
point. A Gaussian matrix with the first two moments of `H` is mixed into `H` with a small weight, which
changes the gaps little. The result has a Gaussian part that is large enough for the comparison with the
Gaussian ensemble.

The eigenvalues `Matrix.sortedEigenvalues` are in decreasing order with labels from `0`. The label `i` that
belongs to the point `τ` satisfies `N * ρ (-∞, τ] ≈ N - i`. The last results use the increasing order and
labels from `1`, as in the paper, and prove that the labels exist.

## Main statements

* `RandomMatrix.exists_forall_abs_integral_gap_label_sub_le` proves Theorem 1.16 for both classes.
* `RandomMatrix.exists_forall_abs_integral_gap_sub_le` compares bounded Lipschitz tests at matching
  offsets from two given labels.

## Differences from the reference

* The gaps of the Gaussian ensembles are multiplied by the semicircle density at `0`, which is `1 / π`. The
  paper has `1 / (2π)`, and with this value the theorem fails for `H` equal to a GUE matrix.
* In the complex case the paper asks for fullness of all entries. The diagonal entries are real, so this
  condition cannot hold for them. We ask for a lower bound of their variances, see `RandomMatrix.IsFull`.
* The variances are at most `C / N` with any constant `C`. The paper has `1 / N`, which excludes the GOE, whose
  diagonal entries have variance `2 / N`.
* The statements hold for `N ≥ N₀`. The exponent `c` and the threshold `N₀` do not depend on the function `F`.
The proof of moment matching in the paper refers to Lemma 6.5 of Erdős, Yau and Yin, *Bulk universality for
generalized Wigner matrices* (arXiv:1001.3453), which needs a lower bound for the fourth moments. Such a bound is not an assumption of
Theorem 1.16. Here `H` is compared with a Gaussian matrix with the same covariances, and no bound is needed.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*][ajanki_erdos_kruger2017],
  Theorem 1.16.

## Tags

random matrix, bulk universality, eigenvalue gap, Wigner-type matrix, GUE, GOE
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal Topology

namespace RandomMatrix

/-- The scales in the proof of universality. -/
@[blueprint "lem:bulk-universality-scales"
  (title := /-- Scales for bulk universality -/)
  (statement := /-- Let $\nu>0$ and $c=\frac12\min(\nu,\frac1{300})$. For large $x$ we have $x^{-7/8}\le x^{-3/4}$ and $x^{-1/2}+x^{-\nu}+x^{-1/300}\le x^{-c}$. -/)
  (proof := /-- \cref{lem:smaller-power-negligible}. -/)
  (latexEnv := "lemma")]
private theorem eventually_assembly_scales {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ x : ℝ in atTop, x ^ (-1 + 1 / 8 : ℝ) ≤ x ^ (-1 / 2 - 1 / 4 : ℝ) ∧
      x ^ (-1 / 2 : ℝ) + x ^ (-ν) + x ^ (-(1 / 300) : ℝ) ≤ x ^ (-(min ν (1 / 300) / 2)) := by
  have hm : 0 < min ν (1 / 300) := by positivity
  filter_upwards [eventually_ge_atTop 1,
    Real.eventually_mul_rpow_le (by linarith : -min ν (1 / 300) < -(min ν (1 / 300) / 2)) 3]
    with x h1 h3
  refine ⟨Real.rpow_le_rpow_of_exponent_le h1 (by norm_num), ?_⟩
  have densityRate : x ^ (-1 / 2 : ℝ) ≤ x ^ (-min ν (1 / 300)) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith [min_le_right ν (1 / 300)])
  have interpolationRate : x ^ (-ν) ≤ x ^ (-min ν (1 / 300)) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith [min_le_left ν (1 / 300)])
  have referenceRate : x ^ (-(1 / 300) : ℝ) ≤ x ^ (-min ν (1 / 300)) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith [min_le_right ν (1 / 300)])
  linarith

/-- **Bulk gap comparison.** For a Wigner-type matrix with flat variances, relative moment bounds
and fullness in its symmetry class, compare bounded Lipschitz tests of gaps at matching offsets.
The two density factors are the density at the random eigenvalue and `1 / π`. -/
@[blueprint "prop:bulk-universality-both"
  (title := /-- Bulk universality for both symmetry classes -/)
  (statement := /-- Let $C,M,\mu$, $m\in\mathbb N$ and $q,r>0$ be given. There are $c>0$ and $N_0$ with the following property. Let $H$ be of Wigner type of dimension $N\ge N_0$, \cref{def:wigner-type}, with $\mathbb E|h_{ij}|^2\le\frac CN$, \cref{def:variance-matrix,def:flat}, and moment bounds $\mu$, \cref{def:relative-moment-bounds}. Let $H$ be $q$-full in the class $\beta$, \cref{def:full-in-class}. Let $G$ belong to the Gaussian ensemble with parameter $\beta$, \cref{def:gaussian-ensemble-beta}. Let $\tau$ be in the bulk with constant $r$, \cref{def:qve-bulk-point}, and let $\rho$ be the density of states of the variance matrix of $H$, \cref{def:matrix-density-of-states,def:qve-density-at}. All eigenvalues are in decreasing order with labels from $0$, \cref{def:sorted-eigenvalues}. Let $|N\rho((-\infty,\tau])-(N-i)|\le1$ and $|\frac N2-k|\le1$, and let $l_j,l'_j$ be labels with matching offsets bounded by $M$, \cref{def:matching-offsets}. Let $F\colon\mathbb R^m\to\mathbb R$ be $K$-Lipschitz for the maximum norm with $|F|\le B$. Then $\bigl|\mathbb EF(N\rho(\lambda_i)(\lambda_i-\lambda_{l_j})_j)-\mathbb EF(\frac N\pi(g_k-g_{l'_j})_j)\bigr|\le(K+B)N^{-c}$, where $\lambda$ and $g$ are the eigenvalues of $H$ and $G$. -/)
  (proof := /-- The matrix $H$ is uniformly primitive, \cref{lem:primitive-from-symmetry-class}. Replace $\rho(\lambda_i)$ by $\rho(\tau)$ with \cref{prop:local-density-replacement}. Take $Z$ from \cref{lem:independent-gaussian-counterpart} and replace $H$, which has the same second moments on the larger space, \cref{lem:full-in-class-comp}, by $e^{-u/2}H+\sqrt{1-e^{-u}}Z$ with $u=N^{-7/8}$, \cref{prop:gap-gaussian-part-removal} with $b=\frac14$. Compare with $G$ by \cref{prop:interpolation-reference-gaps}. Add the errors with \cref{lem:bulk-universality-scales}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_abs_integral_gap_sub_le.{u, v, w} (C q M : ℝ) (μ : ℕ → ℝ) (m : ℕ) {r : ℝ}
    (hq : 0 < q) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} {Ω' : Type w} [Fintype n]
      [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n] [MeasurableSpace Ω]
      [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {H : Ω → Matrix n n ℂ}
      {G : Ω' → Matrix n n ℂ} {τ β : ℝ},
      IsWignerType H P → IsFlat (varianceMatrix H P) C → HasRelativeMomentBounds H P μ →
      IsFullInClass H P q β →
      IsGaussianEnsemble G P' β → QVE.IsBulkPoint (varianceMatrix H P) r 1 1 τ →
      N₀ ≤ Fintype.card n → ∀ {i k : Fin (Fintype.card n)},
      |Fintype.card n * (densityOfStates (varianceMatrix H P)).real (Set.Iic τ) -
        (Fintype.card n - i)| ≤ 1 →
      |(Fintype.card n / 2 : ℝ) - k| ≤ 1 →
      ∀ {l l' : Fin m → Fin (Fintype.card n)}, HasMatchingOffsets i k l l' M →
      ∀ {F : (Fin m → ℝ) → ℝ} {K : ℝ≥0} {B : ℝ}, LipschitzWith K F →
      (∀ x, |F x| ≤ B) →
      let d := QVE.densityAt (varianceMatrix H P).toKernel 0 (uniformOn Set.univ)
      |∫ ω, F (fun j ↦ Fintype.card n * d ((H ω).sortedEigenvalues i) *
            ((H ω).sortedEigenvalues i - (H ω).sortedEigenvalues (l j))) ∂P -
        ∫ ω, F (fun j ↦ Fintype.card n * Real.pi⁻¹ *
            ((G ω).sortedEigenvalues k - (G ω).sortedEigenvalues (l' j))) ∂P'| ≤
        (K + B) * (Fintype.card n : ℝ) ^ (-c) := by
  obtain ⟨Ndensity, replaceDensity⟩ :=
    exists_forall_abs_integral_densityAt_sub_le.{u, v} C q 1 M μ hr one_pos
  obtain ⟨ν, hν, Ninterpolation, interpolate⟩ :=
    exists_forall_abs_integral_interpolation_gap_sub_le.{u, max u v} C q M
    μ m (b := 1 / 4) hr (by norm_num)
  obtain ⟨Nreference, compareReference⟩ :=
    exists_forall_abs_integral_interpolation_gap_sub_reference_le.{u, max u v, w}
    C q M μ m hq hr
  obtain ⟨Nscales, combineScales⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    (eventually_assembly_scales hν))
  refine ⟨min ν (1 / 300) / 2, by positivity,
    max (max Ndensity Ninterpolation) (max Nreference Nscales), ?_⟩
  intro n Ω Ω' _ _ _ _ _ _ P P' H G τ β hH hC hμ hsym hG hb hN i k hi hk l l' offsets F K B hF hB d
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNdensity, hNinterpolation⟩, hNreference, hNscales⟩ := hN
  obtain ⟨timeBound, totalRate⟩ := combineScales _ hNscales
  have := hH.isProbabilityMeasure
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hprim := hsym.isPrimitiveWignerType hq hH hC hμ
  obtain ⟨hH₁, hv, -, Z, s, t, hZ, hind, hZv, hZp, hZr⟩ := exists_indepFun_isGaussianHermitian hprim
  have hsym₁ := hsym.comp_measurePreserving hH.measurable
    (measurePreserving_fst (ν := stdGaussianMeasure (n × n × Bool)))
  have densityError := replaceDensity hprim hb hNdensity hi offsets.2 hF hB
  have interpolationError := interpolate hH₁ hZ hind hZv hZp
    (by rw [hv]; exact hb) hNinterpolation (by rw [hv]; exact hi) offsets.2 hF hB
    (Real.rpow_nonneg (by positivity) _) timeBound
  have referenceError := compareReference hH₁.isWignerType hH₁.isFlat hH₁.moments hsym₁ hZ
    (fun hβ ↦ hZr ((hsym.resolve_left (by
      rintro ⟨h, -⟩; rw [hβ] at h; norm_num at h)).2.1)) hind hZv hZp hG (by rw [hv]; exact hb)
    hNreference (by rw [hv]; exact hi) hk offsets hF hB
  have liftIntegral := integral_fun_fst (μ := P) (ν := stdGaussianMeasure (n × n × Bool))
    fun ω ↦ F fun j ↦
      Fintype.card n * d τ * ((H ω).sortedEigenvalues i - (H ω).sortedEigenvalues (l j))
  rw [probReal_univ, one_smul] at liftIntegral
  simp only [hv] at interpolationError referenceError
  rw [liftIntegral] at interpolationError
  have totalError := mul_le_mul_of_nonneg_left totalRate (by positivity : 0 ≤ K + B)
  refine (abs_sub_le _ _ _).trans ((add_le_add densityError ((abs_sub_le _ _ _).trans
    (add_le_add ((abs_sub_comm _ _).trans_le interpolationError) referenceError))).trans ?_)
  linarith

/-! ### Consecutive labels in increasing order -/

/-- The labels `⌈x⌉, …, ⌈x⌉ + m` in increasing order and from `1`, and their reversals in decreasing order and
from `0`. -/
@[blueprint "lem:consecutive-labels"
  (title := /-- Consecutive labels -/)
  (statement := /-- Let $x>0$ and $x+1+m\le N$. There are $a_0,\dots,a_m\in\{0,\dots,N-1\}$ with $a_j+1=\lceil x\rceil+j$. Let $\bar a=N-1-a$. Then $|x-(N-\bar a_0)|\le1$ and $\bar a_0=\bar a_j+j$. -/)
  (proof := /-- $1\le\lceil x\rceil<x+1$. -/)
  (latexEnv := "lemma")]
private theorem exists_labels {N m : ℕ} {x : ℝ} (h0 : 0 < x) (h : x + 1 + m ≤ N) :
    ∃ a : Fin (m + 1) → Fin N, (∀ j, (a j : ℕ) + 1 = ⌈x⌉₊ + j) ∧
      |x - (N - ((a 0).rev : ℕ))| ≤ 1 ∧ (∀ j, ((a 0).rev : ℕ) = (a j).rev + j) := by
  have hceil_pos : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 h0
  have hceil_lt : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one h0.le
  have hlast : ⌈x⌉₊ + m ≤ N := by
    have : (⌈x⌉₊ : ℝ) + m < N := by linarith
    exact_mod_cast this.le
  refine ⟨fun j ↦ ⟨⌈x⌉₊ - 1 + j, by omega⟩, fun j ↦ by simp only; omega, ?_, fun j ↦ ?_⟩
  · have e : (N : ℝ) - (((⟨⌈x⌉₊ - 1 + (0 : Fin (m + 1)), by omega⟩ : Fin N).rev : ℕ) : ℝ) =
        ⌈x⌉₊ := by
      rw [sub_eq_iff_eq_add]
      norm_cast
      rw [Fin.val_rev]
      simp only [Fin.val_zero]
      omega
    rw [e, abs_le]
    constructor <;> linarith [Nat.le_ceil x]
  · simp only [Fin.val_rev, Fin.val_zero]
    omega

/-- **Bulk universality (Theorem 1.16).** Assume flat variances, relative moment bounds and fullness
in the real or complex symmetry class. At positive density, compare the gaps from the label
`⌈N F(τ)⌉` to the next `m` labels with the corresponding gaps from `⌈N / 2⌉` in the GOE or GUE.
Labels start at one in increasing order. The matrix gaps use the density at the random eigenvalue,
and the Gaussian gaps use `1 / π`. -/
@[blueprint "prop:bulk-universality-labels-both"
  (title := /-- Bulk universality with explicit labels for both symmetry classes -/)
  (statement := /-- Let $C,\mu$, $m\in\mathbb N$ and $q,\varepsilon>0$ be given. There are $c>0$ and $N_0$, and for every smooth $F\colon\mathbb R^m\to\mathbb R$ with compact support a constant $A$, with the following property. Let $H$ be of Wigner type of dimension $N\ge N_0$, \cref{def:wigner-type}, with $\mathbb E|h_{ij}|^2\le\frac CN$, \cref{def:variance-matrix,def:flat}, and moment bounds $\mu$, \cref{def:relative-moment-bounds}. Let $H$ be $q$-full in the class $\beta$, \cref{def:full-in-class}. Let $G$ belong to the Gaussian ensemble with parameter $\beta$, \cref{def:gaussian-ensemble-beta}. Let $\frac1N\sum_i\operatorname{Im}m_i(\tau+i\eta)\to\pi\rho_\tau$ as $\eta\to0^+$ with $\rho_\tau\ge\varepsilon$, where $m$ is the solution for the variance matrix of $H$, \cref{def:qve-the-solution}, and let $\rho$ be the density of states, \cref{def:matrix-density-of-states,def:qve-density-at}. Let $\lambda_1\le\dots\le\lambda_N$ and $g_1\le\dots\le g_N$ be the eigenvalues of $H$ and $G$, \cref{def:sorted-eigenvalues}, $i=\lceil N\rho((-\infty,\tau])\rceil$ and $k=\lceil\frac N2\rceil$. Then $i,k\ge1$ and $i+m,k+m\le N$, and $\bigl|\mathbb EF(N\rho(\lambda_i)(\lambda_i-\lambda_{i+j})_{j=1}^m)-\mathbb EF(\frac N\pi(g_k-g_{k+j})_{j=1}^m)\bigr|\le AN^{-c}$. -/)
  (proof := /-- The point $\tau$ is in the bulk with constant $\frac{\pi\varepsilon}2$, \cref{def:qve-bulk-point,lem:qve-bulk-perturbation-refl}. By \cref{cor:bulk-density-lower,lem:distribution-function-increment} the number $\rho((-\infty,\tau])$ is away from $0$ and $1$, so the labels exist for large $N$, \cref{lem:consecutive-labels}. The function $F$ is bounded and Lipschitz. Use \cref{prop:bulk-universality-both} with $M=m$, where the matrix is uniformly primitive by \cref{lem:primitive-from-symmetry-class}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_abs_integral_gap_label_sub_le.{u, v, w} (C q : ℝ) (μ : ℕ → ℝ) (m : ℕ)
    {ε : ℝ} (hq : 0 < q) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {F : (Fin m → ℝ) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) F →
      HasCompactSupport F → ∃ A : ℝ, ∀ {n : Type u} {Ω : Type v} {Ω' : Type w} [Fintype n]
      [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n] [MeasurableSpace Ω]
      [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {H : Ω → Matrix n n ℂ}
      {G : Ω' → Matrix n n ℂ} {τ ρ β : ℝ},
      IsWignerType H P → IsFlat (varianceMatrix H P) C → HasRelativeMomentBounds H P μ →
      IsFullInClass H P q β →
      IsGaussianEnsemble G P' β →
      Tendsto (fun η : ℝ ↦ (Fintype.card n : ℝ)⁻¹ * ∑ i, (QVE.solution
        (varianceMatrix H P).toKernel 0 (τ + η * Complex.I) i).im) (𝓝[>] 0) (𝓝 (Real.pi * ρ)) →
      ε ≤ ρ → N₀ ≤ Fintype.card n →
      let d := QVE.densityAt (varianceMatrix H P).toKernel 0 (uniformOn Set.univ)
      ∃ a b : Fin (m + 1) → Fin (Fintype.card n),
        (∀ j, (a j : ℕ) + 1 =
          ⌈Fintype.card n * (densityOfStates (varianceMatrix H P)).real (Set.Iic τ)⌉₊ + j) ∧
        (∀ j, (b j : ℕ) + 1 = ⌈(Fintype.card n / 2 : ℝ)⌉₊ + j) ∧
        |∫ ω, F (fun j ↦ Fintype.card n * d ((H ω).sortedEigenvalues (a 0).rev) *
              ((H ω).sortedEigenvalues (a 0).rev - (H ω).sortedEigenvalues (a j.succ).rev)) ∂P -
          ∫ ω, F (fun j ↦ Fintype.card n * Real.pi⁻¹ *
              ((G ω).sortedEigenvalues (b 0).rev - (G ω).sortedEigenvalues (b j.succ).rev)) ∂P'| ≤
          A * (Fintype.card n : ℝ) ^ (-c) := by
  have hr : 0 < Real.pi * ε / 2 := by positivity
  obtain ⟨c, hc, Ncomparison, compareGaps⟩ :=
    exists_forall_abs_integral_gap_sub_le.{u, v, w} C q m μ m hq hr
  obtain ⟨w, hw, densityLower⟩ :=
    QVE.exists_forall_smul_volume_le_densityOfStates.{u} C q 1 hr one_pos
  have hκ : 0 < Real.pi⁻¹ * (Real.pi * ε / 2) / 2 * w := by positivity
  obtain ⟨Nlabels, labelMargins⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    ((eventually_ge_atTop (2 * (1 + m : ℝ))).and
      (eventually_ge_atTop ((1 + m : ℝ) / (Real.pi⁻¹ * (Real.pi * ε / 2) / 2 * w)))))
  refine ⟨c, hc, max Ncomparison Nlabels, fun {F} hF hFs ↦ ?_⟩
  obtain ⟨K, hK⟩ := hF.lipschitzWith_of_hasCompactSupport hFs (by simp)
  obtain ⟨B, hB⟩ := hFs.exists_bound_of_continuous hF.continuous
  refine ⟨K + B, ?_⟩
  intro n Ω Ω' _ _ _ _ _ _ P P' H G τ ρ β hH hC hμ hsym hG hτ hρ hN d
  obtain ⟨referenceMargin, bulkMargin⟩ := labelMargins _ (le_of_max_le_right hN)
  have hprim := hsym.isPrimitiveWignerType hq hH hC hμ
  have hb : QVE.IsBulkPoint (varianceMatrix H P) (Real.pi * ε / 2) 1 1 τ :=
    ⟨(hτ.eventually_const_le (by nlinarith [Real.pi_pos])).frequently, .inl rfl⟩
  have hNe := hb.nonempty hr
  have hx0 : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hs : QVE.IsBulkPerturbation (varianceMatrix H P) (varianceMatrix H P) C q 1
      (Real.pi * ε / 2) 1 τ 0 :=
    hb.isBulkPerturbation (varianceMatrix_nonneg H P) hprim.isUniformlyPrimitive hC
      hH.varianceMatrix_comm
  have leftMass := (mul_sub_le_measureReal_Iic_sub (densityLower hs hw.le) le_rfl
    (sub_le_self τ hw.le)
    (le_add_of_nonneg_right hw.le)).trans (sub_le_self _ measureReal_nonneg)
  have rightMass := (mul_sub_le_measureReal_Iic_sub (densityLower hs hw.le) (sub_le_self τ hw.le)
    (le_add_of_nonneg_right hw.le) le_rfl).trans (sub_le_sub_right measureReal_le_one _)
  rw [sub_sub_cancel] at leftMass
  rw [add_sub_cancel_left] at rightMass
  rw [div_le_iff₀ hκ] at bulkMargin
  obtain ⟨a, bulkLabels, bulkCenter, bulkOffsets⟩ := exists_labels (N := Fintype.card n) (m := m)
    (mul_pos hx0 (hκ.trans_le leftMass)) (by nlinarith)
  obtain ⟨b, referenceLabels, referenceCenter, referenceOffsets⟩ :=
    exists_labels (N := Fintype.card n) (m := m)
    (x := Fintype.card n / 2) (by positivity) (by linarith)
  refine ⟨a, b, bulkLabels, referenceLabels,
    compareGaps hH hC hμ hsym hG hb (le_of_max_le_left hN) bulkCenter ?_
    ⟨fun j ↦ ?_, fun j ↦ ?_⟩ hK fun x ↦ by simpa using hB x⟩
  · rw [abs_le] at referenceCenter ⊢
    constructor <;> linarith [referenceCenter.1, referenceCenter.2]
  · have := bulkOffsets j.succ
    have := referenceOffsets j.succ
    omega
  · have e : (((a 0).rev : ℕ) : ℝ) = (a j.succ).rev + (j.succ : ℕ) := by
      exact_mod_cast bulkOffsets j.succ
    rw [e, sub_add_cancel_left, abs_neg, Nat.abs_cast]
    exact_mod_cast Nat.lt_succ_iff.1 j.succ.isLt

end RandomMatrix

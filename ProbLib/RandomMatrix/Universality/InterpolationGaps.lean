/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.QVE.BulkPoint
public import ProbLib.QVE.Regularity.Dependence
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import ProbLib.RandomMatrix.Model.GaussianSplitting
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType
public import ProbLib.RandomMatrix.Model.SymmetryClass
public import ProbLib.RandomMatrix.Universality.GaussianDivisible

import Architect
import Mathlib.Analysis.Complex.ExponentialBounds
import ProbLib.Analysis.PowerScales
import ProbLib.Probability.ComparisonBounds
import ProbLib.QVE.Regularity.BulkDensity
import ProbLib.RandomMatrix.Model.GaussianInterpolation
import ProbLib.RandomMatrix.Model.WignerSum
import ProbLib.RandomMatrix.Universality.GapComparison

/-!
# Gaps of the interpolated matrix

Let `H` be a Wigner-type matrix and `Z` an independent Gaussian matrix with the first two moments of `H`.
The matrix `exp (-ρ / 2) • H + √(1 - exp (-ρ)) • Z` has the law of `H' + √t • U`, where `H'` is again of
Wigner type and `U` is an independent matrix of a Gaussian ensemble. Hence its gaps in the bulk are
universal for `ρ = N ^ (-1 + 1 / 8)`.

## Main statements

* `RandomMatrix.exists_forall_abs_integral_interpolation_gap_sub_reference_le`: the gaps.

## Tags

random matrix, universality, eigenvalue gap, Gaussian divisible ensemble
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace RandomMatrix

/-- The scales in the comparison of the interpolated matrix. -/
@[blueprint "lem:interpolation-gap-scales"
  (title := /-- Scales for the interpolated matrix -/)
  (statement := /-- For large $x$ we have $x\ge1$, $x^{-7/8}\le\frac12$ and $(x^{-7/8})^2\le\frac1x$. -/)
  (proof := /-- \cref{lem:smaller-power-negligible}. -/)
  (latexEnv := "lemma")]
private theorem eventually_interpolation_scales :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ x ^ (-1 + 1 / 8 : ℝ) ≤ 1 / 2 ∧
      (x ^ (-1 + 1 / 8 : ℝ)) ^ 2 ≤ 1 / x := by
  filter_upwards [eventually_ge_atTop 1,
    Real.eventually_mul_rpow_le (by norm_num : (-1 + 1 / 8 : ℝ) < 0) 2] with x h1 h2
  refine ⟨h1, ?_, ?_⟩
  · rw [Real.rpow_zero] at h2
    linarith
  · rw [one_div x, ← Real.rpow_neg_one, ← Real.rpow_mul_natCast (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)

/-- The gaps of the interpolated matrix at the time `N ^ (-1 + 1 / 8)`, normalised by the density, have the same
expectations as the gaps of the Gaussian ensemble in the middle of its spectrum, up to a power of `N`. -/
@[blueprint "prop:interpolation-reference-gaps"
  (title := /-- Gaps of the interpolated matrix -/)
  (statement := /-- Let $C,M,\mu$, $m\in\mathbb N$ and $q,r>0$ be given. There is $N_0$ with the following property. Let $H$ be of Wigner type of dimension $N\ge N_0$, \cref{def:wigner-type}, with $\mathbb E|h_{ij}|^2\le\frac CN$, \cref{def:variance-matrix,def:flat}, and moment bounds $\mu$, \cref{def:relative-moment-bounds}. Let $H$ be $q$-full in the class $\beta$, \cref{def:full-in-class}. Let $Z$ be as in \cref{prop:interpolation-splitting}, let $G$ belong to the Gaussian ensemble with parameter $\beta$, \cref{def:gaussian-ensemble-beta}, let $\tau$ be in the bulk with constant $r$, \cref{def:qve-bulk-point}, and let $\rho$ be the density of states of the variance matrix of $H$, \cref{def:matrix-density-of-states,def:qve-density-at}. Let $|N\rho((-\infty,\tau])-(N-i)|\le1$ and $|\frac N2-k|\le1$, and let $l_j,l'_j$ be labels with matching offsets bounded by $M$, \cref{def:matching-offsets}. Let $F\colon\mathbb R^m\to\mathbb R$ be $K$-Lipschitz for the maximum norm with $|F|\le B$. Then $\bigl|\mathbb EF(N\rho(\tau)(\lambda_i-\lambda_{l_j})_j)-\mathbb EF(\frac N\pi(g_k-g_{l'_j})_j)\bigr|\le(K+B)N^{-1/300}$, where $\lambda$ and $g$ are the eigenvalues, \cref{def:sorted-eigenvalues}, of $e^{-u/2}H+\sqrt{1-e^{-u}}Z$ with $u=N^{-7/8}$ and of $G$. -/)
  (proof := /-- The matrix $H$ is uniformly primitive, \cref{lem:primitive-from-symmetry-class}. By \cref{prop:interpolation-splitting} the interpolated matrix has the law of $H'+\sqrt tU$ with $\frac{qu}4\le t\le qu$, \cref{lem:one-minus-exponential-lower}. By \cref{lem:gaussian-ensemble-variance} the variance matrix of $H'$ is a perturbation of size $qu$, \cref{def:qve-bulk-perturbation}, and $(qu)^2\le\frac{q^2}N$, \cref{lem:interpolation-gap-scales}. Use \cref{prop:gaussian-divisible-gaps,lem:gap-function-measurable,cor:sorted-eigenvalues-measurable}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_abs_integral_interpolation_gap_sub_reference_le.{u, v, w} (C q M : ℝ)
    (μ : ℕ → ℝ) (m : ℕ) {r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} {Ω' : Type w} [Fintype n]
      [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n] [MeasurableSpace Ω]
      [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {H Z : Ω → Matrix n n ℂ}
      {G : Ω' → Matrix n n ℂ} {s : Matrix n n ℝ} {t : Matrix n n ℂ} {τ β : ℝ},
      IsWignerType H P → IsFlat (varianceMatrix H P) C → HasRelativeMomentBounds H P μ →
      IsFullInClass H P q β →
      IsGaussianHermitian Z P s t → (β = 1 → ∀ ω i j, (Z ω i j).im = 0) → IndepFun H Z P →
      (∀ i j, varianceMatrix Z P i j = varianceMatrix H P i j) →
      (∀ i j, i ≠ j → ∫ ω, Z ω i j * Z ω i j ∂P = ∫ ω, H ω i j * H ω i j ∂P) →
      IsGaussianEnsemble G P' β → QVE.IsBulkPoint (varianceMatrix H P) r 1 1 τ →
      N₀ ≤ Fintype.card n → ∀ {i k : Fin (Fintype.card n)},
      |Fintype.card n * (densityOfStates (varianceMatrix H P)).real (Set.Iic τ) -
        (Fintype.card n - i)| ≤ 1 →
      |(Fintype.card n / 2 : ℝ) - k| ≤ 1 →
      ∀ {l l' : Fin m → Fin (Fintype.card n)}, HasMatchingOffsets i k l l' M →
      ∀ {F : (Fin m → ℝ) → ℝ} {K : ℝ≥0} {B : ℝ}, LipschitzWith K F →
      (∀ x, |F x| ≤ B) →
      let d := QVE.densityAt (varianceMatrix H P).toKernel 0 (uniformOn Set.univ) τ
      let ρ := (Fintype.card n : ℝ) ^ (-1 + 1 / 8 : ℝ)
      let X := fun ω ↦ Real.exp (-ρ / 2) • H ω + √(1 - Real.exp (-ρ)) • Z ω
      |∫ ω, F (fun j ↦ Fintype.card n * d * ((X ω).sortedEigenvalues i -
            (X ω).sortedEigenvalues (l j))) ∂P -
        ∫ ω, F (fun j ↦ Fintype.card n * Real.pi⁻¹ *
            ((G ω).sortedEigenvalues k - (G ω).sortedEigenvalues (l' j))) ∂P'| ≤
        (K + B) * (Fintype.card n : ℝ) ^ (-(1 / 300) : ℝ) := by
  obtain ⟨μ', h₁⟩ := exists_interpolation_splitting.{u, v, w} μ
  obtain ⟨N₁, h₂⟩ := exists_forall_abs_integral_gap_add_sub_le.{u, max u v, w, w} C q (q / 2)
    (q ^ 2) (max q (4 / q)) M μ' m hr (by positivity) (by positivity)
  obtain ⟨N₂, h₃⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    eventually_interpolation_scales)
  refine ⟨max N₁ N₂, ?_⟩
  intro n Ω Ω' _ _ _ _ _ _ P P' H Z G s t τ β hH hC hμ hsym hZ hZr hind hv hp hG hb hN i k hi hk l
    l' offsets F K B hF hB d ρ X
  have hH := hsym.isPrimitiveWignerType hq hH hC hμ
  obtain ⟨hx1, s₁, s₃⟩ := h₃ _ (le_of_max_le_right hN)
  have hx0 : (0 : ℝ) < Fintype.card n := by linarith
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hx0 _
  obtain ⟨H', hH', hHr', hvar, law⟩ := h₁ (r := ρ) hH hsym hZ hZr hind hv hp hG hρ0.le
    (s₁.trans (by linarith [Real.log_two_gt_d9]))
  have hexp' : 1 - Real.exp (-ρ) ≤ ρ := by linarith [Real.one_sub_le_exp_neg ρ]
  have ht : 0 ≤ (1 - Real.exp (-ρ)) * (q / 2) :=
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (by positivity)
  have hrow (a : n) : ∑ b, |varianceMatrix H' (P.prod (stdGaussianMeasure (n × n × Bool))) a b -
      varianceMatrix H P a b| ≤ ρ * q := by
    simp only [hvar, sub_sub_cancel_left, abs_neg]
    calc
      _ ≤ ∑ _b : n, (1 - Real.exp (-ρ)) * (q / 2) * (2 / Fintype.card n) := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        rw [abs_of_nonneg (mul_nonneg ht (varianceMatrix_nonneg _ _ _ _))]
        exact mul_le_mul_of_nonneg_left (hG.varianceMatrix_bounds.1 a b).2 ht
      _ = (1 - Real.exp (-ρ)) * q := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
      _ ≤ ρ * q := by gcongr
  have hpert : QVE.IsBulkPerturbation (varianceMatrix H P)
      (varianceMatrix H' (P.prod (stdGaussianMeasure (n × n × Bool)))) C q 1 r 1 τ (ρ * q) :=
    ⟨varianceMatrix_nonneg H P, hH.isFlat, hH.isWignerType.varianceMatrix_comm,
      hH.isUniformlyPrimitive, varianceMatrix_nonneg _ _, hH'.isFlat,
      hH'.isWignerType.varianceMatrix_comm, hrow, hb⟩
  have hexp : ρ / 2 ≤ 1 - Real.exp (-ρ) := Real.half_le_one_sub_exp_neg hρ0.le s₁
  have E := h₂ (t := (1 - Real.exp (-ρ)) * (q / 2)) hH' hpert (by
      rw [mul_pow, div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_left s₃ (by positivity)) hHr' hG hG (le_of_max_le_left hN) (by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right q (4 / q))
        (mul_nonneg (by linarith) (by positivity)))
      calc ρ = 4 / q * (ρ / 2 * (q / 2)) := by field_simp; ring
        _ ≤ _ := by gcongr) (by
      calc (1 - Real.exp (-ρ)) * (q / 2) ≤ ρ * q := by gcongr; linarith
        _ = q * ρ := mul_comm _ _
        _ ≤ _ := by gcongr; exact le_max_left _ _) hi hk offsets hF hB
  have test := (measurable_gap_function hF i l (Fintype.card n * d)).comp
    (measurable_sortedEigenvalues (𝕜 := ℂ) (n := n))
  exact (congrArg (fun a ↦ |a - _|) (law.comp test).integral_eq).trans_le E

end RandomMatrix

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.Probability.Gaussian.WignerMatrix
public import ProbLib.QVE.BulkPoint
public import ProbLib.QVE.Regularity.Extension
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.Probability.ComparisonBounds
import ProbLib.QVE.Regularity.BulkDensity
import ProbLib.RandomMatrix.Universality.LabelComparison

/-!
# Removal of a small Gaussian part from the gaps

The matrix `H_ρ = exp (-ρ / 2) • H + √(1 - exp (-ρ)) • Z`, where `Z` is Gaussian with the first two moments
of `H`, has nearly the same gaps in the bulk as `H` if `ρ` is smaller than `N ^ (-1 / 2)`. The comparison
`RandomMatrix.exists_forall_abs_integral_sortedEigenvalues_interpolation_sub_le` is for smooth functions of
the eigenvalues. We extend it to bounded Lipschitz functions of the gaps by smoothing.

## Main statements

* `RandomMatrix.exists_forall_abs_integral_interpolation_gap_sub_le`: the gaps of `H_ρ` and of `H`.

## Tags

random matrix, universality, eigenvalue gap, comparison
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace RandomMatrix

/-- Taking differences from the first coordinate is 2-Lipschitz in the maximum norm. -/
@[blueprint "lem:smooth-gap-function"
  (title := /-- Lipschitz constant of the gap map -/)
  (statement := /-- The map $y\mapsto(y_0-y_{j+1})_{j<m}$ is $2$-Lipschitz in the maximum norm. -/)
  (proof := /-- Bound the two coordinate differences separately. -/)
  (latexEnv := "lemma")]
private theorem lipschitzWith_gaps (m : ℕ) :
    LipschitzWith 2 (fun y : Fin (m + 1) → ℝ ↦ fun j : Fin m ↦ y 0 - y j.succ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ (dist_pi_le_iff (by positivity)).mpr fun j ↦ ?_
  rw [NNReal.coe_ofNat, two_mul, Real.dist_eq, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (dist_le_pi_dist x y 0) (dist_le_pi_dist x y j.succ))

/-- **Removal of the Gaussian part from the gaps.** Let `H` be a Wigner-type matrix with a uniformly positive
variance matrix and `Z` an independent Gaussian matrix with the same first two moments. In the bulk the gaps
of `exp (-ρ / 2) • H + √(1 - exp (-ρ)) • Z` have the same expectations as the gaps of `H`, up to a power of
`N`, if `ρ ≤ N ^ (-1 / 2 - b)`. The factor `d` is the density at the point `τ`. -/
@[blueprint "prop:gap-gaussian-part-removal"
  (title := /-- Removal of the Gaussian part from the gaps -/)
  (statement := /-- Let $C,p,M,\mu$, $m\in\mathbb N$ and $r,b>0$ be given. There are $\nu>0$ and $N_0$ with the following property. Let $H$ satisfy \cref{def:primitive-wigner-type} with constants $C,p,1,\mu$ and dimension $N\ge N_0$. Let $Z$ be a Gaussian Hermitian matrix, \cref{def:gaussian-hermitian}, independent of $H$, with $\mathbb E|z_{ij}|^2=\mathbb E|h_{ij}|^2$ for all $i,j$ and $\mathbb Ez_{ij}^2=\mathbb Eh_{ij}^2$ for $i\ne j$. Let $\tau$ be in the bulk with constant $r$, \cref{def:qve-bulk-point}, let $\rho$ be the density of states, \cref{def:matrix-density-of-states,def:qve-density-at}, and let $|N\rho((-\infty,\tau])-(N-i)|\le1$ and $|l_j-i|\le M$ for $j<m$. Let $F$ be $K$-Lipschitz with $|F|\le B$ and $0\le u\le N^{-1/2-b}$. Then the expectations of $F(N\rho(\tau)(\lambda_i-\lambda_{l_j})_j)$ for the eigenvalues, \cref{def:sorted-eigenvalues}, of $e^{-u/2}H+\sqrt{1-e^{-u}}Z$ and for those of $H$ differ by at most $(K+B)N^{-\nu}$. -/)
  (proof := /-- The density has a lower bound near $\tau$ by \cref{lem:qve-bulk-perturbation-refl,cor:bulk-density-lower} and an upper bound at $\tau$ by \cref{prop:qve-bulk-boundary-value}. Compose the test with the scaled gap map of \cref{lem:smooth-gap-function}. For the centred labels, measurable by \cref{cor:sorted-eigenvalues-measurable}, use \cref{lem:lipschitz-eigenvalue-statistics} with $h=N^{-\nu_0/4}$ for the exponent in \cref{thm:label-comparison}. Absorb constants by \cref{lem:smaller-power-negligible}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_abs_integral_interpolation_gap_sub_le.{u, v} (C p M : ℝ) (μ : ℕ → ℝ) (m : ℕ)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω}
      {H Z : Ω → Matrix n n ℂ} {s : Matrix n n ℝ} {t : Matrix n n ℂ} {τ : ℝ},
      IsPrimitiveWignerType H P C p 1 μ → IsGaussianHermitian Z P s t → IndepFun H Z P →
      (∀ i j, varianceMatrix Z P i j = varianceMatrix H P i j) →
      (∀ i j, i ≠ j → ∫ ω, Z ω i j * Z ω i j ∂P = ∫ ω, H ω i j * H ω i j ∂P) →
      QVE.IsBulkPoint (varianceMatrix H P) r 1 1 τ → N₀ ≤ Fintype.card n →
      ∀ {i : Fin (Fintype.card n)},
        |Fintype.card n * (densityOfStates (varianceMatrix H P)).real (Set.Iic τ) -
          (Fintype.card n - i)| ≤ 1 →
      ∀ {l : Fin m → Fin (Fintype.card n)}, (∀ j, |(l j : ℝ) - i| ≤ M) →
      ∀ {F : (Fin m → ℝ) → ℝ} {K : ℝ≥0} {B : ℝ}, LipschitzWith K F → (∀ x, |F x| ≤ B) →
      ∀ {ρ : ℝ}, 0 ≤ ρ → ρ ≤ (Fintype.card n : ℝ) ^ (-1 / 2 - b) →
      let d := QVE.densityAt (varianceMatrix H P).toKernel 0 (uniformOn Set.univ) τ
      let X := fun ω ↦ Real.exp (-ρ / 2) • H ω + √(1 - Real.exp (-ρ)) • Z ω
      |∫ ω, F (fun j ↦ Fintype.card n * d * ((X ω).sortedEigenvalues i -
            (X ω).sortedEigenvalues (l j))) ∂P -
        ∫ ω, F (fun j ↦ Fintype.card n * d * ((H ω).sortedEigenvalues i -
            (H ω).sortedEigenvalues (l j))) ∂P| ≤ (K + B) * (Fintype.card n : ℝ) ^ (-ν) := by
  obtain ⟨_, A₁, _, hA₁, h₁⟩ :=
    QVE.exists_forall_norm_solution_sub_extendedSolution_le_of_isBulkPerturbation.{u} C p 1 hr
      one_pos
  obtain ⟨w, hw, h₂⟩ := QVE.exists_forall_smul_volume_le_densityOfStates.{u} C p 1 hr one_pos
  obtain ⟨D, -, smooth⟩ := exists_forall_abs_integral_sub_le_of_smooth_tests.{v} (m + 1)
  obtain ⟨ν, hν, N₁, h₄⟩ := exists_forall_abs_integral_sortedEigenvalues_interpolation_sub_le.{u, v}
    C p 1 (1 + |M|) (m + 1) (by positivity : 0 < Real.pi⁻¹ * r / 2) hw one_pos hb μ
  obtain ⟨N₂, h₅⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    ((eventually_ge_atTop (1 : ℝ)).and (Real.eventually_mul_rpow_le
      (by linarith : -(ν / 4) < -(ν / 8)) (max (4 * A₁) D))))
  refine ⟨ν / 8, by positivity, max N₁ N₂, ?_⟩
  intro n Ω _ _ _ _ _ P H Z s t τ hH hZ hind hv hp hbulk hN i hi l hl F K B hF hB ρ hρ hρ' d X
  obtain ⟨hx1, hx⟩ := h₅ _ (le_of_max_le_right hN)
  have := hH.isWignerType.isProbabilityMeasure
  have hx0 : (0 : ℝ) < Fintype.card n := by linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hs : QVE.IsBulkPerturbation (varianceMatrix H P) (varianceMatrix H P) C p 1 r 1 τ 0 :=
    hbulk.isBulkPerturbation (varianceMatrix_nonneg H P) hH.isUniformlyPrimitive hH.isFlat
      hH.isWignerType.varianceMatrix_comm
  obtain ⟨_, hd, hd'⟩ := h₁ hs
  set h : ℝ := (Fintype.card n : ℝ) ^ (-(ν / 4)) with hh
  have hd₀ : 0 ≤ d := (by positivity : 0 ≤ Real.pi⁻¹ * r).trans hd
  let k : Fin (m + 1) → Fin (Fintype.card n) := Fin.cons i l
  have compare {G : (Fin (m + 1) → ℝ) → ℝ} {L : ℝ} (hG : ContDiff ℝ 3 G)
      (hL : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j G x‖ ≤ L) :=
    h₄ hH hZ hind hv hp (le_of_max_le_left hN) (k := k) (g := fun _ ↦ τ)
    (fun j ↦ ⟨.inl rfl, h₂ hs hw.le, by
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · change |_ - (_ - (i : ℝ))| ≤ _
        exact hi.trans (by linarith [abs_nonneg M])
      · change |_ - (_ - (l j : ℝ))| ≤ _
        have h6 := (hl j).trans (le_abs_self M)
        rw [abs_le] at h6 hi ⊢
        constructor <;> linarith [h6.1, h6.2, hi.1, hi.2]⟩) hG hL hρ hρ'
  have e : (Fintype.card n : ℝ) ^ (-ν) = h ^ 4 := by
    rw [hh, ← Real.rpow_mul_natCast hx0.le]
    congr 1
    push_cast
    ring
  have hX : ∀ a b, Measurable fun ω ↦ X ω a b := fun a b ↦
    ((hH.isWignerType.measurable a b).const_smul (Real.exp (-ρ / 2))).add
      ((hZ.measurable a b).const_smul √(1 - Real.exp (-ρ)))
  let V := fun (Y : Ω → Matrix n n ℂ) ω j ↦ Fintype.card n *
    ((Y ω).sortedEigenvalues (k j) - τ)
  have hm {Y : Ω → Matrix n n ℂ} (hY : ∀ a b, Measurable fun ω ↦ Y ω a b) :
      Measurable (V Y) := measurable_pi_iff.2 fun j ↦
    (((measurable_pi_apply (k j)).comp (measurable_sortedEigenvalues.comp
      (.of_eval_matrix _ hY))).sub_const τ).const_mul _
  have bound := smooth (P := P) (hm hX) (hm hH.isWignerType.measurable) (by positivity : 0 < h)
    (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith))
    (fun hG hL ↦ by rw [← e]; exact compare hG hL)
    (hF.comp ((lipschitzWith_smul d).comp (lipschitzWith_gaps m))) (fun _ ↦ hB _)
  have gaps (Y : Ω → Matrix n n ℂ) (ω : Ω) :
      d • (fun j : Fin m ↦ V Y ω 0 - V Y ω j.succ) =
        fun j ↦ Fintype.card n * d * ((Y ω).sortedEigenvalues i -
          (Y ω).sortedEigenvalues (l j)) := by
    ext j
    simp only [V, k, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [Function.comp_apply, gaps] at bound
  refine bound.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (K : ℝ) + B)))
  rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm, Real.norm_of_nonneg hd₀,
    ← mul_assoc ((K : ℝ) + B), add_mul (K : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ h)
  rw [show 2 * ((K : ℝ) * (d * 2)) = K * (4 * d) by ring, mul_comm D]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((by gcongr : 4 * d ≤ 4 * A₁).trans (le_max_left _ _)) K.coe_nonneg)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hB0)

end RandomMatrix

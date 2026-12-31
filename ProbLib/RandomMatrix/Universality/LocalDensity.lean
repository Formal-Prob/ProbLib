/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.QVE.BulkPoint
public import ProbLib.QVE.Regularity.Extension
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.Probability.MomentInequality
import ProbLib.QVE.Regularity.BulkDensity
import ProbLib.QVE.Regularity.DensityMeasurable
import ProbLib.RandomMatrix.LocalLaw.Rigidity
import ProbLib.RandomMatrix.Universality.BulkRigidity
import ProbLib.RandomMatrix.Universality.GapComparison

/-!
# The local density at a random eigenvalue

Statements on the gaps of the eigenvalues at a label `i` normalise the gaps by the density. The density is
taken at the eigenvalue `λ_i`, which is random, or at the point `τ` that belongs to the label `i`. We
show that in the bulk both choices lead to the same expectations up to a power of `N`.

## Main statements

* `RandomMatrix.exists_forall_abs_integral_densityAt_sub_le`: the comparison of the two choices.

## Tags

random matrix, universality, eigenvalue gap, density of states
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace RandomMatrix

universe u v

/-- A change of the factor in front of a vector of gaps. -/
@[blueprint "lem:gap-factor-change"
  (title := /-- Change of the factor in front of the gaps -/)
  (statement := /-- Let $F\colon\mathbb R^m\to\mathbb R$ be $K$-Lipschitz for the maximum norm, $N\ge0$, $|d-d_0|\le q$ and $|x_j|\le g$ for all $j$. Then $|F(Ndx)-F(Nd_0x)|\le KNqg$. -/)
  (proof := /-- $|Ndx_j-Nd_0x_j|\le Nqg$. -/)
  (latexEnv := "lemma")]
private theorem abs_sub_le_of_factor {m : ℕ} {F : (Fin m → ℝ) → ℝ} {K : ℝ≥0}
    (hF : LipschitzWith K F) {N d d₀ q g : ℝ} (hN : 0 ≤ N) (hq : |d - d₀| ≤ q) (hg0 : 0 ≤ g)
    {x : Fin m → ℝ} (hx : ∀ j, |x j| ≤ g) :
    |F (fun j ↦ N * d * x j) - F fun j ↦ N * d₀ * x j| ≤ K * (N * (q * g)) := by
  have hq0 := (abs_nonneg _).trans hq
  rw [← Real.dist_eq]
  refine (hF.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.val_nonneg)
  refine (dist_pi_le_iff (by positivity)).2 fun j ↦ ?_
  rw [Real.dist_eq, ← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hN, mul_assoc]
  have := hx j
  gcongr

/-- The scales in the comparison of the densities. -/
@[blueprint "lem:local-density-scales"
  (title := /-- Scales for the local density -/)
  (statement := /-- Let $c,w>0$ and $A,K_1,M\ge0$. For large $x$ we have $M\le cx$, $x^{-7/8}\le w$, $xK_1x^{-7/8}(AMx^{-1}+x^{-7/8})\le x^{-1/2}$ and $4x^{-1}\le x^{-1/2}$. -/)
  (proof := /-- \cref{lem:smaller-power-negligible}. -/)
  (latexEnv := "lemma")]
private theorem eventually_density_scales {c w A K₁ M : ℝ} (hc : 0 < c) (hw : 0 < w) :
    ∀ᶠ x : ℝ in atTop, 0 < x ∧ M ≤ c * x ∧ x ^ (-1 + 1 / 8 : ℝ) ≤ w ∧
      x * (K₁ * x ^ (-1 + 1 / 8 : ℝ) * (A * (M / x) + x ^ (-1 + 1 / 8 : ℝ))) ≤ x ^ (-1 / 2 : ℝ) ∧
      4 * x ^ (-1 : ℝ) ≤ x ^ (-1 / 2 : ℝ) := by
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (M / c),
    Real.eventually_mul_rpow_le (by norm_num : (-1 + 1 / 8 : ℝ) < 0) w⁻¹,
    Real.eventually_mul_rpow_le (by norm_num : (-1 + 1 / 8 : ℝ) < -1 / 2) (2 * (K₁ * (A * M))),
    Real.eventually_mul_rpow_le (by norm_num : (-1 + 1 / 4 : ℝ) < -1 / 2) (2 * K₁),
    Real.eventually_mul_rpow_le (by norm_num : (-1 : ℝ) < -1 / 2) 4] with x h0 h₁ h₂ h₃ h₄ h₅
  refine ⟨h0, by rwa [div_le_iff₀' hc] at h₁, ?_, ?_, h₅⟩
  · rwa [Real.rpow_zero, inv_mul_le_iff₀ hw, mul_one] at h₂
  · have e : x * (x ^ (-1 + 1 / 8 : ℝ) * x ^ (-1 + 1 / 8 : ℝ)) = x ^ (-1 + 1 / 4 : ℝ) := by
      rw [← Real.rpow_add h0, mul_comm, ← Real.rpow_add_one h0.ne']
      norm_num
    calc _ = K₁ * (A * M) * x ^ (-1 + 1 / 8 : ℝ) * (x / x) +
          K₁ * (x * (x ^ (-1 + 1 / 8 : ℝ) * x ^ (-1 + 1 / 8 : ℝ))) := by ring
      _ ≤ _ := by rw [e, div_self h0.ne']; linarith

/-- **The density at a random eigenvalue.** Let `τ` be a point of the bulk and `i` the label that belongs
to `τ`. In the expectation of a bounded Lipschitz function of the gaps at the label `i`, normalised by the
density at the eigenvalue `λ_i`, this density can be replaced by the density at `τ`. -/
@[blueprint "prop:local-density-replacement"
  (title := /-- The density at a random eigenvalue -/)
  (statement := /-- For all $C,p,L,M$, all moment bounds $\mu$ and all $r,\delta>0$ there is $N_0$ such that the following holds. Let $H$ be a matrix of Wigner type as in \cref{def:primitive-wigner-type} of dimension $N\ge N_0$, with density $\varrho$, \cref{def:qve-density-at}, and let $\tau$ be a point of the bulk, \cref{def:qve-bulk-point}. Let $\lambda$ be the ordered eigenvalues, \cref{def:sorted-eigenvalues}. Let $|N\int_{-\infty}^\tau\varrho-(N-i)|\le1$, \cref{def:matrix-density-of-states}, and $|l_j-i|\le M$ for $j<m$. If $F\colon\mathbb R^m\to\mathbb R$ is $K$-Lipschitz and $|F|\le B$, then $|EF((N\varrho(\lambda_i)(\lambda_i-\lambda_{l_j}))_j)-EF((N\varrho(\tau)(\lambda_i-\lambda_{l_j}))_j)|\le(K+B)N^{-1/2}$. -/)
  (proof := /-- With overwhelming probability $|\lambda_i-\tau|\le N^{-7/8}$, \cref{cor:rigidity-bulk-matrix}, and $|\lambda_i-\lambda_{l_j}|\le AMN^{-1}+N^{-7/8}$, \cref{def:rigid-near,lem:qve-bulk-perturbation-refl,cor:rigid-near-bulk-small,lem:rigid-close-labels}. The density is Lipschitz near $\tau$, \cref{cor:bulk-density-lower,thm:density-at-lipschitz}, and measurable, \cref{lem:qve-density-at-measurable}. Use \cref{lem:gap-factor-change,lem:local-density-scales,lem:expectation-from-likely-property}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_abs_integral_densityAt_sub_le (C p : ℝ) (L : ℕ) (M : ℝ) (μ : ℕ → ℝ)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ}
      {τ : ℝ}, IsPrimitiveWignerType H P C p L μ → QVE.IsBulkPoint (varianceMatrix H P) r δ L τ →
      N₀ ≤ Fintype.card n → ∀ {i : Fin (Fintype.card n)},
      |Fintype.card n * (densityOfStates (varianceMatrix H P)).real (Set.Iic τ) -
        (Fintype.card n - i)| ≤ 1 →
      ∀ {m : ℕ} {l : Fin m → Fin (Fintype.card n)}, (∀ j, |(l j : ℝ) - i| ≤ M) →
      ∀ {F : (Fin m → ℝ) → ℝ} {K : ℝ≥0} {B : ℝ}, LipschitzWith K F → (∀ x, |F x| ≤ B) →
      let d := QVE.densityAt (varianceMatrix H P).toKernel 0 (uniformOn Set.univ)
      |∫ ω, F (fun j ↦ Fintype.card n * d ((H ω).sortedEigenvalues i) *
            ((H ω).sortedEigenvalues i - (H ω).sortedEigenvalues (l j))) ∂P -
        ∫ ω, F (fun j ↦ Fintype.card n * d τ *
            ((H ω).sortedEigenvalues i - (H ω).sortedEigenvalues (l j))) ∂P| ≤
        (K + B) * (Fintype.card n : ℝ) ^ (-1 / 2 : ℝ) := by
  obtain ⟨w, K₁, hw, hK₁, h₁⟩ := QVE.exists_forall_abs_densityAt_sub_le.{u} C p L hr hδ
  obtain ⟨w', hw', h₂⟩ := QVE.exists_forall_smul_volume_le_densityOfStates.{u} C p L hr hδ
  obtain ⟨c₀, A, hc₀, hA, h₃⟩ :=
    exists_forall_isRigidNear_sortedEigenvalues_of_sq_le.{u, v} C p p L L μ hr hδ
  obtain ⟨N₁, h₃⟩ := h₃ c₀ hc₀ le_rfl (1 / 8) 1 0 (by norm_num) one_pos le_rfl
  obtain ⟨N₂, h₄⟩ := exists_forall_abs_sortedEigenvalues_sub_le.{u, v} C p L 1
    (by positivity : 0 < Real.pi⁻¹ * r / 2) hw' hδ (by norm_num : (0 : ℝ) < 1 / 8) one_pos μ
  obtain ⟨N₃, h₅⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    (eventually_density_scales (A := A) (K₁ := K₁) (M := |M|) hc₀ hw))
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro n Ω _ _ _ _ _ P H τ hH hb hN i hi m l hl F K B hF hB d
  simp only [max_le_iff] at hN
  obtain ⟨hx, s₁, s₂, s₃, s₄⟩ := h₅ _ hN.2.2
  have := hH.isWignerType.isProbabilityMeasure
  have hp : QVE.IsBulkPerturbation (varianceMatrix H P) (varianceMatrix H P) C p L r δ τ 0 :=
    hb.isBulkPerturbation (varianceMatrix_nonneg H P) hH.isUniformlyPrimitive hH.isFlat
      hH.isWignerType.varianceMatrix_comm
  have e₁ := h₃ hH hp hb.eq_one_or_le_abs (by simp) hN.1 hi
  have e₂ := h₄ hH hN.2.1 (S := {i}) (g := fun _ ↦ τ) (by
    rintro k rfl
    exact ⟨hb.eq_one_or_le_abs, h₂ hp hw'.le, hi⟩)
  have hm : Measurable d := QVE.measurable_densityAt measurable_zero
  have hH' : Measurable H := .of_eval_matrix _ hH.isWignerType.measurable
  have hs (k : Fin (Fintype.card n)) : Measurable fun ω ↦ (H ω).sortedEigenvalues k :=
    (measurable_pi_apply k).comp (measurable_sortedEigenvalues.comp hH')
  have hint {a : Ω → ℝ} (ha : Measurable a) : Integrable (fun ω ↦ F fun j ↦ Fintype.card n * a ω *
      ((H ω).sortedEigenvalues i - (H ω).sortedEigenvalues (l j))) P :=
    .of_bound (hF.continuous.measurable.comp (measurable_pi_iff.2 fun j ↦
      (ha.const_mul _).mul ((hs i).sub (hs (l j))))).aestronglyMeasurable B
      (.of_forall fun ω ↦ hB _)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rw [← integral_sub (hint (a := fun ω ↦ d ((H ω).sortedEigenvalues i)) (hm.comp (hs i)))
    (hint (a := fun _ ↦ d τ) measurable_const)]
  have hle (x y : Fin m → ℝ) : |F x - F y| ≤ 2 * B :=
    (abs_sub _ _).trans (by linarith [hB x, hB y])
  refine (abs_integral_le_of_measure_compl_le (p := fun ω ↦ IsRigidNear (H ω).sortedEigenvalues i
      (d τ) c₀ (c₀ / A) A ((Fintype.card n : ℝ) ^ (-1 + 1 / 8 : ℝ)) ∧
        |(H ω).sortedEigenvalues i - τ| ≤ (Fintype.card n : ℝ) ^ (-1 + 1 / 8 : ℝ))
    (M := 2 * B) (ε := 2 * (Fintype.card n : ℝ) ^ (-1 : ℝ))
    (q := K * (Fintype.card n : ℝ) ^ (-1 / 2 : ℝ)) ?_ (by positivity) (by positivity)
    (fun ω hω ↦ ?_) fun ω ↦ hle _ _).trans ?_
  · rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity), Set.ofPred_and,
      Set.compl_inter]
    refine (measure_union_le _ _).trans (add_le_add e₁ ?_)
    simpa using e₂
  · have hq : |d ((H ω).sortedEigenvalues i) - d τ| ≤ K₁ * (Fintype.card n : ℝ) ^
        (-1 + 1 / 8 : ℝ) := by
      refine (h₁ hp hw.le hH.isUniformlyPrimitive hb.eq_one_or_le_abs _ (hω.2.trans s₂)).trans ?_
      rw [add_zero]
      exact mul_le_mul_of_nonneg_left hω.2 hK₁.le
    refine (abs_sub_le_of_factor hF hx.le hq (by positivity) fun j ↦
      hω.1.abs_sub_le_of_label (sortedEigenvalues_antitone _) hA.le
        ((hl j).trans (le_abs_self M)) s₁).trans ?_
    gcongr
  · have := mul_le_mul_of_nonneg_left s₄ hB0
    linarith

end RandomMatrix

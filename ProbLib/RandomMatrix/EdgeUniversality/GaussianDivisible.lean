/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.QVE.MatrixStability
public import ProbLib.QVE.RightEdge.Defs
public import ProbLib.RandomMatrix.EdgeUniversality.Defs
public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.Probability.ComparisonBounds
import ProbLib.QVE.RightEdge.Perturbation
import ProbLib.RandomMatrix.EdgeUniversality.Matching
import ProbLib.RandomMatrix.EdgeUniversality.Unclip
import ProbLib.RandomMatrix.Model.GaussianSubmatrix
import ProbLib.RandomMatrix.Universality.GaussianDivisible

/-!
# Universality at the right edge after Gaussian addition

The target variance profile is close in absolute row sums to the initial variance
profile plus the constant matrix with entries `t / N`. The tolerance `t / N` includes
the additional diagonal variance of the real Gaussian ensemble. Perturbation of the
quadratic vector equation supplies an edge certificate and scale for the initial profile.

## Main statements

* `RandomMatrix.exists_forall_abs_integral_edge_add_sub_le` compares the first finitely
  many rescaled eigenvalues after Gaussian addition with those of a Gaussian ensemble
  of the same size and symmetry class.

## Tags

random matrix, right edge, Gaussian divisible, universality
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

namespace RandomMatrix

/-! ### Perturbing the target profile -/

/-- For `N > 0` and `t ≥ 0`, removing the constant increment costs at most another `t`
in absolute row sums. -/
@[blueprint "lem:edge-add-row-distance"
  (title := /-- Distance to the input profile -/)
  (statement := /-- If $t\ge0$, $N>0$ and $\sum_j|s_{ij}-(s'_{ij}+t/N)|\le t/N$ for each row, then $\sum_j|s_{ij}-s'_{ij}|\le2t$. -/)
  (proof := /-- Sum the triangle inequality and use $t/N\le t$. -/)
  (latexEnv := "lemma")]
private theorem row_distance_le_two_mul {n : Type*} [Fintype n] [Nonempty n]
    {s s' : Matrix n n ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i, ∑ j, |s i j - (s' i j + t / Fintype.card n)| ≤ t / Fintype.card n)
    (i : n) : ∑ j, |s i j - s' i j| ≤ 2 * t := by
  have hn : 1 ≤ (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos (α := n)
  calc
    _ ≤ ∑ j, (|s i j - (s' i j + t / Fintype.card n)| + t / Fintype.card n) := by
      refine sum_le_sum fun j _ ↦ ?_
      simpa only [add_sub_cancel_left, abs_of_nonneg (show 0 ≤ t / Fintype.card n by positivity)]
        using abs_sub_le (s i j) (s' i j + t / Fintype.card n) (s' i j)
    _ ≤ 2 * t := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
      linarith [h i, div_le_self ht hn]

/-- For `D, κ ≥ 1` and `r₀ > 0`, large dimensions put every edge time in the perturbation
range and make the scale error at most `N^(-1/75)`. -/
@[blueprint "lem:edge-add-perturbation-powers"
  (title := /-- Perturbation at the addition time -/)
  (statement := /-- Fix $D,\kappa\ge1$ and $r_0>0$. For all sufficiently large $N>0$ and all times in \cref{def:edge-time}, $0<2t\le r_0$ and $t,2Dt\le N^{-1/75}\le1$. -/)
  (proof := /-- Use \cref{lem:smaller-power-negligible} with $-3/10<-1/75$. -/)
  (latexEnv := "lemma")]
private theorem eventually_perturbation_powers {D κ r₀ : ℝ} (hD : 1 ≤ D) (hκ : 1 ≤ κ)
    (hr₀ : 0 < r₀) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ ∀ t, IsEdgeTime N κ t →
      0 < t ∧ 2 * t ≤ r₀ ∧ t ≤ (N : ℝ) ^ (-1 / 75 : ℝ) ∧
      D * (2 * t) ≤ (N : ℝ) ^ (-1 / 75 : ℝ) ∧
      (N : ℝ) ^ (-1 / 75 : ℝ) ≤ 1 := by
  have hk := zero_lt_one.trans_le hκ
  have hd := zero_lt_one.trans_le hD
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (Real.eventually_mul_rpow_le (by norm_num : (-3 / 10 : ℝ) < 0) (2 * κ / r₀)),
    tendsto_natCast_atTop_atTop.eventually
    (Real.eventually_mul_rpow_le (by norm_num : (-3 / 10 : ℝ) < -1 / 75) (D * (2 * κ)))]
    with N hn h₁ h₂
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  refine ⟨hn, fun t ht ↦ ?_⟩
  have ht₀ := pos_of_mul_pos_right ((Real.rpow_pos_of_pos (by positivity) _).trans_le ht.1) hk.le
  rw [Real.rpow_zero, div_mul_eq_mul_div, div_le_iff₀ hr₀] at h₁
  have hscale : D * (2 * t) ≤ (N : ℝ) ^ (-1 / 75 : ℝ) := by
    rw [mul_assoc D, mul_assoc] at h₂
    exact le_trans (by gcongr; exact ht.2) h₂
  exact ⟨ht₀, by linarith only [ht.2, h₁],
    (show t ≤ D * (2 * t) by nlinarith).trans hscale, hscale,
    Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)⟩

/-! ### Universality after addition -/

/-- For fixed `L` and large `N`, absorb the three exceptional costs uniformly in `K, B ≥ 0`. -/
@[blueprint "lem:edge-add-rate"
  (title := /-- Rate after averaging -/)
  (statement := /-- For fixed $L$, all large $N$ and any $K,B\ge0$, $(K+B)LN^{-23/3000}+6BN^{-2}\le(K+B)N^{-1/150}$. -/)
  (proof := /-- Use \cref{lem:smaller-power-negligible} with coefficient $L+6$ and $-23/3000<-1/150$. -/)
  (latexEnv := "lemma")]
private theorem eventually_addition_rate (L : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ K B : ℝ, 0 ≤ K → 0 ≤ B →
      (K + B) * (L * (N : ℝ) ^ (-23 / 3000 : ℝ)) + 4 * B * (N : ℝ) ^ (-2 : ℝ) +
        2 * B * (N : ℝ) ^ (-2 : ℝ) ≤ (K + B) * (N : ℝ) ^ (-1 / 150 : ℝ) := by
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (Real.eventually_mul_rpow_le (by norm_num : (-23 / 3000 : ℝ) < -1 / 150) (L + 6))]
    with N hn h K B hK hB
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hsmall := Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (-2 : ℝ) ≤ -23 / 3000)
  have hcost := mul_le_mul (le_add_of_nonneg_left hK : B ≤ K + B) hsmall
    (by positivity) (by positivity)
  linarith only [hcost, mul_le_mul_of_nonneg_left h (add_nonneg hK hB)]

/-- **Universality after Gaussian addition.** An edge certificate for the target profile
suffices even when the added variances miss that profile by up to `t / N` per row.
The rescaled top labels agree with the Gaussian reference in bounded Lipschitz tests
up to `(K + B) N^(-1/150)`. -/
@[blueprint "thm:edge-gaussian-divisible"
  (title := /-- Universality at the right edge after Gaussian addition -/)
  (statement := /-- Fix $C,\Phi$, $p>0$, $\kappa\ge1$, moment bounds $\mu$ and $m$. On a discrete index set of size $N$, let $H$ satisfy \cref{def:primitive-wigner-type} with constants $C,p,1,\mu$. Let $U,G$ be Gaussian ensembles in the same class, \cref{def:gaussian-ensemble-beta}, with $U$ independent of $H$ and $H$ real if $\beta=1$. Suppose $s$ satisfies \cref{def:variance-profile,def:edge-bound} with constants $C,p,1,\Phi$ and has edge $(e,\gamma)$ in \cref{def:right-edge}. Assume $t$ satisfies \cref{def:edge-time} with parameter $\kappa$ and $\sum_j|s_{ij}-(\mathbb E|H_{ij}|^2+t/N)|\le t/N$ for every row. For all sufficiently large $N\ge m$, the expectations of any $K$-Lipschitz test bounded by $B$ on \cref{def:edge-vector,def:sorted-eigenvalues} for $H+\sqrt t U$ at $(e,\gamma)$ and for $G$ at $(2,1)$ differ by at most $(K+B)N^{-1/150}$. -/)
  (proof := /-- Apply the edge perturbation estimate at radius $2t$ by \cref{lem:edge-add-row-distance,lem:edge-add-perturbation-powers,lem:wigner-variance-symmetric,def:matrix-uniformly-primitive}. Use the matching estimate with certificate bound $\Phi+1$ for both profiles. On the matching event apply \cref{lem:edge-add-diagonal,lem:gaussian-ensemble-reindex,def:edge-deformed-spectrum,prop:edge-fixed-addition}. On the probability spaces of \cref{lem:wigner-probability,lem:gaussian-ensemble-probability}, average by \cref{lem:average-conditional-estimate,lem:gaussian-ensemble-measurable,lem:edge-vector-measurable,cor:sorted-eigenvalues-measurable,lem:bounded-expectation} and finish by \cref{lem:edge-add-rate}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_integral_edge_add_sub_le.{u, v, w, w'}
    (C p Φ κ : ℝ) (μ : ℕ → ℝ) (m : ℕ) (hp : 0 < p) (hκ : 1 ≤ κ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} {Ω' : Type w} {Ω'' : Type w'}
      [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
      [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
      {P : Measure Ω} {P' : Measure Ω'} {P'' : Measure Ω''} {H : Ω → Matrix n n ℂ}
      {U : Ω' → Matrix n n ℂ} {G : Ω'' → Matrix n n ℂ} {s : Matrix n n ℝ} {e γ t β : ℝ},
      IsPrimitiveWignerType H P C p 1 μ → (β = 1 → ∀ ω i j, (H ω i j).im = 0) →
      IsVarianceProfile s C p 1 → EdgeBound s e Φ → IsRightEdge s e γ →
      IsGaussianEnsemble U P' β → IsGaussianEnsemble G P'' β →
      N₀ ≤ Fintype.card n → IsEdgeTime (Fintype.card n) κ t →
      (∀ i, ∑ j, |s i j - (varianceMatrix H P i j + t / Fintype.card n)| ≤
        t / Fintype.card n) →
      ∀ (hm : m ≤ Fintype.card n) {F : (Fin m → ℝ) → ℝ} {K : ℝ≥0} {B : ℝ},
      LipschitzWith K F → (∀ x, |F x| ≤ B) →
      |∫ ω, F (edgeVector hm e γ (H ω.1 + √t • U ω.2).sortedEigenvalues) ∂P.prod P' -
        ∫ ω, F (edgeVector hm 2 1 (G ω).sortedEigenvalues) ∂P''| ≤
        (K + B) * (Fintype.card n : ℝ) ^ (-1 / 150 : ℝ) := by
  obtain ⟨D, r₀, hD, hr₀, perturb⟩ := exists_forall_rightEdge_perturbation.{u} C p Φ hp
  obtain ⟨A, hA, N₁, matchH⟩ := exists_forall_measure_edge_match_le.{u, v}
    C p (Φ + 1) κ μ hp hκ
  obtain ⟨N₂, compare⟩ := exists_forall_abs_integral_deformedSpectrum_sub_le.{u, w, w'}
    A κ m hA hκ
  let L := (3 * (A + 1) + 10) * (m + 1)
  obtain ⟨N₃, powers⟩ := eventually_atTop.mp
    ((eventually_perturbation_powers hD hκ hr₀).and (eventually_addition_rate L))
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro n Ω Ω' Ω'' _ _ _ _ _ _ _ P P' P'' H U G s e γ t β hH hr hs hbound he hU hG hn ht hrow
    hm F K B hF hB
  simp only [max_le_iff] at hn
  let N := Fintype.card n
  obtain ⟨⟨hN, htime⟩, rate⟩ := powers N hn.2.2
  have := Fintype.card_pos_iff.mp hN
  obtain ⟨ht₀, hsmall, ht', hscale, hone⟩ := htime t ht
  have lower : ∀ i j, p / Fintype.card n ≤ varianceMatrix H P i j := by
    simpa using hH.isUniformlyPrimitive.div_card_le_pow
  obtain ⟨b, g, hbase, hb, -, hγ⟩ := perturb hs hbound he hH.isWignerType.varianceMatrix_comm
    lower hH.isFlat (row_distance_le_two_mul ht₀.le hrow) (by positivity) hsmall
  obtain ⟨cert, hc⟩ := hbound
  have target : EdgeBound s e (Φ + 1) :=
    ⟨cert, fun i ↦ (hc i).trans (lt_add_one Φ).le⟩
  have hmatch := matchH hH hbase hb hs target hn.1 ht hrow
  have := hG.isProbabilityMeasure
  have hB₀ := (abs_nonneg _).trans (hB 0)
  have := hH.isWignerType.isProbabilityMeasure
  have := hU.isProbabilityMeasure
  have hf : Measurable fun v ↦ F (edgeVector hm e γ v) :=
    hF.continuous.measurable.comp (measurable_edgeVector hm e γ)
  refine le_trans ?_ (rate K B K.val_nonneg hB₀)
  have hX : Measurable fun ω : Ω × Ω' ↦ H ω.1 + √t • U ω.2 :=
    ((Measurable.of_eval_matrix H hH.isWignerType.measurable).comp measurable_fst).add
      ((hU.measurable.comp measurable_snd).const_smul √t)
  refine abs_integral_prod_sub_le_of_measure_compl_le
    (hf.comp (measurable_sortedEigenvalues.comp hX)) (fun _ ↦ hB _)
    (abs_integral_le_of_abs_le fun _ ↦ hB _) (by positivity) (by positivity) hmatch ?_
  intro ω hω
  obtain ⟨hV, ξ, E, hsad, hE⟩ := hω
  have hγ' : γ ≤ A + 1 := by
    linarith only [(abs_le.mp (hγ.trans hscale)).2, hone, hV.scale_le]
  let ι := (Fintype.equivFin n).symm
  simp only
  rw [hU.integral_add_eq_diagonal (hH.isWignerType.isHermitian ω) (fun h ↦ hr h ω) ι √t hf]
  exact compare (hU.submatrix_equiv ι) hG hn.2.1 ht hV hsad hE ht' (hγ.trans hscale)
    he.pos hγ' hm hF hB

end RandomMatrix

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.QVE.RightEdge.Defs
public import ProbLib.RandomMatrix.EdgeUniversality.Defs
public import ProbLib.RandomMatrix.Model.SymmetryClass

import Architect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.IdentDistrib
import ProbLib.Analysis.PowerScales
import ProbLib.Probability.ComparisonBounds
import ProbLib.QVE.RightEdge.Shape
import ProbLib.RandomMatrix.EdgeUniversality.Comparison
import ProbLib.RandomMatrix.EdgeUniversality.GaussianDivisible
import ProbLib.RandomMatrix.EdgeUniversality.Unclip
import ProbLib.RandomMatrix.Model.GaussianInterpolation

/-!
# Universality of the largest eigenvalues

A short Gaussian interpolation preserves the variance matrix and its edge certificate.
Smoothing the test after rescaling its argument extends the comparison along this
interpolation to bounded Lipschitz tests. Fullness in the symmetry class lets us split
off an independent GOE or GUE matrix. In the real case the extra diagonal variance
accounts for the entire error in the row sums.

## Main statements

* `RandomMatrix.exists_forall_abs_integral_edge_sub_le` compares the largest eigenvalues
  with those of the Gaussian ensemble of the same class.
* `RandomMatrix.exists_forall_abs_integral_edge_interpolation_sub_le` bounds the change along the
  interpolation for Lipschitz tests.

## Tags

random matrix, edge universality, Gaussian interpolation, largest eigenvalues
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace RandomMatrix

/-! ### From smooth tests to Lipschitz tests -/

/-- **Removal of a small Gaussian part.** Matching the second moments preserves the
edge certificate, so the change in bounded Lipschitz tests of the rescaled top labels
decays as a power of the dimension up to time `N^(-1/6-b)`. -/
@[blueprint "prop:edge-gaussian-part-removal"
  (title := /-- Removal of a small Gaussian part at the right edge -/)
  (statement := /-- Fix $C,p,\Phi,\mu,m,b$ with $p,b>0$. On a discrete index set let $H$ satisfy \cref{def:primitive-wigner-type,def:edge-bound} with $C,p,1,\mu,\Phi$ and right edge $(e,\gamma)$, \cref{def:right-edge}. Let $Z$ be independent Gaussian Hermitian with matching variances, \cref{def:variance-matrix}, and off-diagonal pseudo-variances, \cref{def:gaussian-hermitian}. For some $\nu>0$ and all sufficiently large $N\ge m$, the expectations of any $K$-Lipschitz test bounded by $B$ of \cref{def:edge-vector,def:sorted-eigenvalues} for $H$ and $e^{-r/2}H+\sqrt{1-e^{-r}}Z$ differ by at most $(K+B)N^{-\nu}$ whenever $0\le r\le N^{-1/6-b}$. -/)
  (proof := /-- By \cref{lem:variance-nonneg,lem:wigner-variance-symmetric,lem:right-edge-scale-upper,prop:right-edge-unique}, $x\mapsto F(\gamma x)$ has Lipschitz constant at most $AK$. Use \cref{lem:wigner-probability,lem:edge-vector-measurable,cor:sorted-eigenvalues-measurable} for the two statistics before multiplication by $\gamma$. Apply \cref{lem:lipschitz-eigenvalue-statistics} to \cref{thm:right-edge-gaussian-comparison} with $h=N^{-\nu_0/4}$ for its exponent $\nu_0$. Absorb the constants by \cref{lem:smaller-power-negligible}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_abs_integral_edge_interpolation_sub_le.{u, v}
    (C p Φ : ℝ) (μ : ℕ → ℝ) (m : ℕ) {b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v}
      [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
      [MeasurableSpace Ω] {P : Measure Ω} {H Z : Ω → Matrix n n ℂ}
      {s : Matrix n n ℝ} {τ : Matrix n n ℂ} {e γ r : ℝ},
      IsPrimitiveWignerType H P C p 1 μ → EdgeBound (varianceMatrix H P) e Φ →
      IsRightEdge (varianceMatrix H P) e γ → IsGaussianHermitian Z P s τ → IndepFun H Z P →
      (∀ i j, varianceMatrix Z P i j = varianceMatrix H P i j) →
      (∀ i j, i ≠ j → ∫ x, Z x i j * Z x i j ∂P = ∫ x, H x i j * H x i j ∂P) →
      N₀ ≤ Fintype.card n → 0 ≤ r → r ≤ (Fintype.card n : ℝ) ^ (-1 / 6 - b) →
      ∀ (hm : m ≤ Fintype.card n) {F : (Fin m → ℝ) → ℝ} {K : ℝ≥0} {B : ℝ},
      LipschitzWith K F → (∀ x, |F x| ≤ B) →
      let X := fun ω ↦ Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω
      |∫ ω, F (edgeVector hm e γ (H ω).sortedEigenvalues) ∂P -
        ∫ ω, F (edgeVector hm e γ (X ω).sortedEigenvalues) ∂P| ≤
        (K + B) * (Fintype.card n : ℝ) ^ (-ν) := by
  obtain ⟨A, -, edge⟩ := exists_forall_rightEdge_line.{u} C p Φ hp
  obtain ⟨D, -, smooth⟩ := exists_forall_abs_integral_sub_le_of_smooth_tests.{v} m
  obtain ⟨ν, hν, N₁, compare⟩ :=
    exists_forall_abs_integral_edge_interpolation_sub_le_of_contDiff.{u, v}
      C p Φ 1 m hb μ
  obtain ⟨N₂, rate⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    ((eventually_ge_atTop (1 : ℝ)).and (Real.eventually_mul_rpow_le
      (by linarith : -(ν / 4) < -(ν / 8)) (max (2 * A) D))))
  refine ⟨ν / 8, by positivity, max N₁ N₂, ?_⟩
  intro n Ω _ _ _ _ _ P H Z s τ e γ r hH hbound he hZ hind hv hs hN hr hr' hm F K B hF hB X
  obtain ⟨hn, hrate⟩ := rate _ (le_of_max_le_right hN)
  have : Nonempty n := Fintype.card_pos_iff.1 (by exact_mod_cast hn)
  have := hH.isWignerType.isProbabilityMeasure
  obtain ⟨_, he', hscale⟩ := (edge ⟨varianceMatrix_nonneg _ _, hH.isFlat,
    hH.isUniformlyPrimitive, hH.isWignerType.varianceMatrix_comm⟩ hbound).1
  have hγ := (he.unique he').2.trans_le hscale
  let N : ℝ := Fintype.card n
  let h := N ^ (-(ν / 4))
  let T := fun v : Fin (Fintype.card n) → ℝ ↦ fun j ↦ N ^ (2 / 3 : ℝ) * (v (Fin.castLE hm j) - e)
  have hT : Measurable T := by
    have unscaled : T = edgeVector hm e 1 := by
      ext v j
      simp [T, N, edgeVector]
    rw [unscaled]
    exact measurable_edgeVector hm e 1
  have hX : Measurable X := .of_eval_matrix _ fun i j ↦
    ((hH.isWignerType.measurable i j).const_smul (Real.exp (-r / 2))).add
      ((hZ.measurable i j).const_smul √(1 - Real.exp (-r)))
  have hpow : h ^ 4 = N ^ (-ν) := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ N)]
    congr 1
    push_cast
    ring
  have bound := smooth (P := P) (hT.comp (measurable_sortedEigenvalues.comp hX))
    (hT.comp (measurable_sortedEigenvalues.comp (.of_eval_matrix H hH.isWignerType.measurable)))
    (by unfold h N; positivity : 0 < h) (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith))
    (fun hG hL ↦ by
      rw [hpow]
      exact compare hH hZ hind hv hs (le_of_max_le_left hN) hm (Or.inr ⟨rfl, hbound⟩)
        hG hL hr hr')
    (hF.comp (lipschitzWith_smul γ)) (fun x ↦ hB _)
  have rescale (v : Fin (Fintype.card n) → ℝ) : edgeVector hm e γ v = γ • T v := by
    ext j
    exact mul_assoc _ _ _
  simp only [rescale]
  rw [abs_sub_comm]
  refine bound.trans ?_
  rw [NNReal.coe_mul, coe_nnNorm, Real.norm_of_nonneg he.pos.le]
  have hB0 := (abs_nonneg _).trans (hB 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hrate (by positivity : 0 ≤ (K : ℝ) + B))
  rw [← mul_assoc ((K : ℝ) + B), add_mul (K : ℝ), mul_left_comm 2, mul_comm D]
  refine mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    (mul_le_mul_of_nonneg_left ?_ hB0)) (by unfold h N; positivity)
  · exact (mul_le_mul_of_nonneg_left hγ two_pos.le).trans (le_max_left _ _)
  · exact le_max_right _ _

/-! ### Common thresholds -/

/-- For positive `ν` and large `x`, the time is admissible and one power bounds both errors
added together. -/
@[blueprint "lem:edge-rates"
  (title := /-- Combining the two rates -/)
  (statement := /-- For $\nu>0$ and sufficiently large $x$, $x\ge1$, $x^{-3/10}\le\min(1/2,x^{-1/6-1/10})$ and $x^{-\nu}+x^{-1/150}\le x^{-\min(\nu,1/150)/2}$. -/)
  (proof := /-- Apply \cref{lem:smaller-power-negligible} with coefficient two. -/)
  (latexEnv := "lemma")]
private theorem eventually_edge_scales {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ x ^ (-3 / 10 : ℝ) ≤ 1 / 2 ∧
      x ^ (-3 / 10 : ℝ) ≤ x ^ (-1 / 6 - 1 / 10 : ℝ) ∧
      x ^ (-ν) + x ^ (-1 / 150 : ℝ) ≤ x ^ (-(min ν (1 / 150) / 2)) := by
  have hm : 0 < min ν (1 / 150) := by positivity
  filter_upwards [eventually_ge_atTop 1,
    Real.eventually_mul_rpow_le (by norm_num : (-3 / 10 : ℝ) < 0) 2,
    Real.eventually_mul_rpow_le (by linarith : -min ν (1 / 150) < -(min ν (1 / 150) / 2)) 2]
    with x hx hr hsum
  rw [Real.rpow_zero] at hr
  refine ⟨hx, by linarith, Real.rpow_le_rpow_of_exponent_le hx (by norm_num), ?_⟩
  rw [two_mul] at hsum
  exact (add_le_add
    (Real.rpow_le_rpow_of_exponent_le hx (neg_le_neg (min_le_left _ _)))
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith [min_le_right ν (1 / 150)]))).trans hsum

/-- For `q > 0` and `N^(-3/10) ≤ 1/2` the independent variance is an edge time. -/
@[blueprint "lem:edge-time"
  (title := /-- Variance of the addition -/)
  (statement := /-- For $q>0$ and $r=N^{-3/10}\le1/2$, the variance $(1-e^{-r})q/2$ satisfies \cref{def:edge-time} with $\kappa=\max(1,4/q,q/2)$. -/)
  (proof := /-- Use \cref{lem:one-minus-exponential-lower} for the lower bound and $1-r\le e^{-r}$ for the upper bound. -/)
  (latexEnv := "lemma")]
private theorem isEdgeTime_of_exp {N : ℕ} {q : ℝ} (hq : 0 < q)
    (hr : (N : ℝ) ^ (-3 / 10 : ℝ) ≤ 1 / 2) :
    IsEdgeTime N (max 1 (max (4 / q) (q / 2)))
      ((1 - Real.exp (-((N : ℝ) ^ (-3 / 10 : ℝ)))) * (q / 2)) := by
  set r := (N : ℝ) ^ (-3 / 10 : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hlo := Real.half_le_one_sub_exp_neg hr0 hr
  constructor
  · calc
      r = 4 / q * (r / 2 * (q / 2)) := by field_simp; ring
      _ ≤ _ := by
        have : 4 / q ≤ max 1 (max (4 / q) (q / 2)) :=
          (le_max_left _ _).trans (le_max_right _ _)
        gcongr
  · calc
      _ ≤ r * (q / 2) := by gcongr; linarith [Real.one_sub_le_exp_neg r]
      _ ≤ _ := by
        rw [mul_comm r]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hr0

/-! ### Comparison with the Gaussian ensemble -/

/-- Splitting off independent Gaussian noise compares the interpolated matrix at the
original edge with the Gaussian reference of its symmetry class. -/
@[blueprint "lem:edge-interpolated-comparison"
  (title := /-- Comparison of the interpolated matrix with its Gaussian ensemble -/)
  (statement := /-- Fix $C,q,\Phi,\mu,m$ with $q>0$. On a discrete index set let $H$ satisfy \cref{def:primitive-wigner-type,def:full-in-class,def:edge-bound} with these bounds and $L=1$ and right edge $(e,\gamma)$ as in \cref{def:right-edge}. Let $Z$ be an independent Gaussian Hermitian matrix \cref{def:gaussian-hermitian} with matching variances and off-diagonal pseudo-variances, real in the real case. For $r=N^{-3/10}\le1/2$ and sufficiently large $N\ge m$, the expectations of any $K$-Lipschitz test bounded by $B$ of the first $m$ rescaled eigenvalues, \cref{def:edge-vector}, of $e^{-r/2}H+\sqrt{1-e^{-r}}Z$ at $(e,\gamma)$ and of a Gaussian ensemble of the same class \cref{def:gaussian-ensemble-beta} at $(2,1)$ differ by at most $(K+B)N^{-1/150}$. -/)
  (proof := /-- By \cref{prop:interpolation-splitting,lem:gaussian-reference-distance,lem:edge-time,lem:variance-nonneg,lem:wigner-variance-symmetric}, apply \cref{thm:edge-gaussian-divisible} with the original variance matrix as target, lowering the bound in \cref{def:matrix-uniformly-primitive} to $q/2$. Transfer the estimate by equality in law using \cref{lem:edge-vector-measurable,cor:sorted-eigenvalues-measurable}. -/)
  (latexEnv := "lemma")]
private theorem exists_interpolated_comparison.{u, v, w} (C q Φ : ℝ) (μ : ℕ → ℝ)
    (m : ℕ) (hq : 0 < q) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} {Ω' : Type w} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [MeasurableSpace Ω] [MeasurableSpace Ω']
      {P : Measure Ω} {P' : Measure Ω'} {H Z : Ω → Matrix n n ℂ} {G : Ω' → Matrix n n ℂ}
      {s : Matrix n n ℝ} {τ : Matrix n n ℂ} {β e γ : ℝ},
      IsPrimitiveWignerType H P C q 1 μ → IsFullInClass H P q β →
      EdgeBound (varianceMatrix H P) e Φ → IsRightEdge (varianceMatrix H P) e γ →
      IsGaussianHermitian Z P s τ → (β = 1 → ∀ ω i j, (Z ω i j).im = 0) → IndepFun H Z P →
      (∀ i j, varianceMatrix Z P i j = varianceMatrix H P i j) →
      (∀ i j, i ≠ j → ∫ x, Z x i j * Z x i j ∂P = ∫ x, H x i j * H x i j ∂P) →
      IsGaussianEnsemble G P' β → N₀ ≤ Fintype.card n →
      (Fintype.card n : ℝ) ^ (-3 / 10 : ℝ) ≤ 1 / 2 →
      ∀ (hm : m ≤ Fintype.card n) {F : (Fin m → ℝ) → ℝ} {K : ℝ≥0} {B : ℝ},
      LipschitzWith K F → (∀ x, |F x| ≤ B) →
      let r := (Fintype.card n : ℝ) ^ (-3 / 10 : ℝ)
      let X := fun ω ↦ Real.exp (-r / 2) • H ω + √(1 - Real.exp (-r)) • Z ω
      |∫ ω, F (edgeVector hm e γ (X ω).sortedEigenvalues) ∂P -
        ∫ ω, F (edgeVector hm 2 1 (G ω).sortedEigenvalues) ∂P'| ≤
        (K + B) * (Fintype.card n : ℝ) ^ (-1 / 150 : ℝ) := by
  obtain ⟨μ', splitLaw⟩ := exists_interpolation_splitting.{u, v, w} μ
  let κ := max 1 (max (4 / q) (q / 2))
  obtain ⟨Nadd, compareAdd⟩ := exists_forall_abs_integral_edge_add_sub_le.{u, max u v, w, w}
    C (q / 2) Φ κ μ' m (by positivity) (le_max_left _ _)
  refine ⟨Nadd, ?_⟩
  intro n Ω Ω' _ _ _ _ _ _ P P' H Z G s τ β e γ prim sym hb he hZ realZ hind hZv hZp hG
    hN hr' hm F K B hF hB r X
  have hr : 0 ≤ r := by positivity
  obtain ⟨H', hH', hre, hv, law⟩ := splitLaw prim sym hZ realZ hind hZv hZp hG hr
    (hr'.trans (by linarith [Real.log_two_gt_d9]))
  have ht : 0 ≤ (1 - Real.exp (-r)) * (q / 2) :=
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))) (by positivity)
  have target : IsVarianceProfile (varianceMatrix H P) C (q / 2) 1 :=
    ⟨varianceMatrix_nonneg _ _, prim.isFlat, ⟨by positivity, one_ne_zero, fun i j ↦
      (div_le_div_of_nonneg_right (half_le_self hq.le) (by positivity)).trans
        (prim.isUniformlyPrimitive.div_card_le_pow i j)⟩, prim.isWignerType.varianceMatrix_comm⟩
  have added := compareAdd hH' hre target hb he hG hG hN (isEdgeTime_of_exp hq hr')
    (hG.variance_row_error ht hv) hm hF hB
  have test := hF.continuous.measurable.comp
    ((measurable_edgeVector hm e γ).comp (measurable_sortedEigenvalues (𝕜 := ℂ)))
  have transfer := (law.comp test).integral_eq
  simp only [Function.comp_apply] at transfer
  rw [transfer]
  exact added

/-- **Universality of the largest eigenvalues.** Fix the flatness bound `C`, fullness
constant `q > 0` in the real or complex symmetry class, relative moment bounds `μ`, edge
certificate bound `Φ` and number of labels `m`. Let `H` be a Wigner-type matrix satisfying
these bounds with right edge `e` and scale `γ`. For the largest `m` eigenvalues in
decreasing order, compare `γ N^(2/3) (λⱼ(H) - e)` with `N^(2/3) (λⱼ(G) - 2)` for a GOE
or GUE matrix `G` of the same size and symmetry class. Expectations of `K`-Lipschitz tests
in the maximum norm bounded in absolute value by `B` differ by at most `(K + B) N^(-ν)`.
The exponent `ν > 0` and the purely asymptotic size threshold depend only on the fixed
parameters. This compares only the largest eigenvalues and gives no Tracy–Widom limit. -/
@[blueprint "thm:edge-universality"
  (title := /-- Universality of the largest eigenvalues -/)
  (statement := /-- Fix $C,q,\Phi,\mu,m$ with $q>0$. There are $\nu>0$ and $N_0$ depending only on these parameters. On a discrete index set let $H$ be of Wigner type, \cref{def:wigner-type}, of size $N\ge N_0$, $N\ge m$, with variances $s_{ij}\le C/N$, \cref{def:variance-matrix,def:flat}, relative moment bounds $\mu$, \cref{def:relative-moment-bounds}, and fullness $q$ in class $\beta$, \cref{def:full-in-class}. Let $(e,\gamma)$ be the right edge and scale of $s$, \cref{def:right-edge}, and assume the certificate bound $\Phi$ at $e$, \cref{def:edge-bound}. Let $G$ be a GOE ($\beta=1$) or GUE ($\beta=2$) matrix of size $N$, \cref{def:gaussian-ensemble-beta}. Write the eigenvalues in decreasing order starting at zero, \cref{def:sorted-eigenvalues}. For any $K$-Lipschitz $F\colon\mathbb R^m\to\mathbb R$ in the maximum norm with $|F|\le B$, the vectors of \cref{def:edge-vector} satisfy $\bigl|\mathbb EF((\gamma N^{2/3}(\lambda_j(H)-e))_{j<m})-\mathbb EF((N^{2/3}(\lambda_j(G)-2))_{j<m})\bigr|\le(K+B)N^{-\nu}$. The Tracy--Widom limit is a separate result. -/)
  (proof := /-- By \cref{lem:wigner-probability,lem:primitive-from-symmetry-class,lem:independent-gaussian-counterpart}, adjoin an independent Gaussian with matching second moments on the product with \cref{def:standard-gaussian-measure}. The variance identity preserves the certificate and the edge. Fullness transfers by \cref{lem:full-in-class-comp}. At time $N^{-3/10}$, apply \cref{prop:edge-gaussian-part-removal} with $b=1/10$ and then \cref{lem:edge-interpolated-comparison}. Projection preserves the original expectation. Add the errors by \cref{lem:edge-rates}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_integral_edge_sub_le.{u, v, w} (C q Φ : ℝ) (μ : ℕ → ℝ)
    (m : ℕ) (hq : 0 < q) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} {Ω' : Type w}
      [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
      [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
      {H : Ω → Matrix n n ℂ} {G : Ω' → Matrix n n ℂ} {e γ β : ℝ},
      IsWignerType H P → IsFlat (varianceMatrix H P) C → HasRelativeMomentBounds H P μ →
      IsFullInClass H P q β → EdgeBound (varianceMatrix H P) e Φ →
      IsRightEdge (varianceMatrix H P) e γ → IsGaussianEnsemble G P' β →
      N₀ ≤ Fintype.card n → ∀ (hm : m ≤ Fintype.card n)
      {F : (Fin m → ℝ) → ℝ} {K : ℝ≥0} {B : ℝ}, LipschitzWith K F → (∀ x, |F x| ≤ B) →
      |∫ ω, F (edgeVector hm e γ (H ω).sortedEigenvalues) ∂P -
        ∫ ω, F (edgeVector hm 2 1 (G ω).sortedEigenvalues) ∂P'| ≤
        (K + B) * (Fintype.card n : ℝ) ^ (-ν) := by
  obtain ⟨ν, hν, Nremove, remove⟩ :=
    exists_forall_abs_integral_edge_interpolation_sub_le.{u, max u v} C q Φ μ m (b := 1 / 10) hq
      (by norm_num)
  obtain ⟨Nadd, compareAdd⟩ :=
    exists_interpolated_comparison.{u, max u v, w} C q Φ μ m hq
  obtain ⟨Ntime, scales⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    (eventually_edge_scales hν))
  refine ⟨min ν (1 / 150) / 2, by positivity, max Nremove (max Nadd Ntime), ?_⟩
  intro n Ω Ω' _ _ _ _ _ _ P P' H G e γ β hH hC hμ hsym hb he hG hN hm F K B hF hB
  simp only [max_le_iff] at hN
  obtain ⟨-, hr', htime, rate⟩ := scales _ hN.2.2
  let r := (Fintype.card n : ℝ) ^ (-3 / 10 : ℝ)
  have hr : 0 ≤ r := by positivity
  have := hH.isProbabilityMeasure
  -- Adjoin an independent Gaussian matrix without changing the law of H.
  have prim := hsym.isPrimitiveWignerType hq hH hC hμ
  obtain ⟨h₁, hv, -, Z, s, τ, hZ, hind, hZv, hZp, hZr⟩ := exists_indepFun_isGaussianHermitian prim
  let H₁ := fun x : Ω × (n × n × Bool → ℝ) ↦ H x.1
  let P₁ := P.prod (stdGaussianMeasure (n × n × Bool))
  have sym₁ := hsym.comp_measurePreserving hH.measurable
    (measurePreserving_fst (ν := stdGaussianMeasure (n × n × Bool)))
  have realZ : β = 1 → ∀ ω i j, (Z ω i j).im = 0 := by
    intro hβ
    exact hZr (hsym.resolve_left (by rw [hβ]; norm_num)).2.1
  have bound₁ : EdgeBound (varianceMatrix H₁ P₁) e Φ := by rw [hv]; exact hb
  have edge₁ : IsRightEdge (varianceMatrix H₁ P₁) e γ := by rw [hv]; exact he
  -- Compare on the product space, then project the first expectation back to P.
  have removed := remove (r := r) h₁ bound₁ edge₁ hZ hind hZv hZp hN.1 hr htime hm hF hB
  have added := compareAdd h₁ sym₁ bound₁ edge₁ hZ realZ hind hZv hZp hG hN.2.1 hr' hm hF hB
  have project := integral_fun_fst (μ := P) (ν := stdGaussianMeasure (n × n × Bool)) fun ω ↦
    F (edgeVector hm e γ (H ω).sortedEigenvalues)
  rw [probReal_univ, one_smul] at project
  dsimp only at removed
  rw [project] at removed
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine (abs_sub_le _ _ _).trans ((add_le_add removed added).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left rate (by positivity)

end RandomMatrix

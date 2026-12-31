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
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.QVE.RightEdge.Quantiles
import ProbLib.QVE.RightEdge.Shape
import ProbLib.QVE.Shape.EdgeExpansion
import ProbLib.RandomMatrix.LocalLaw.CountingUniform
import ProbLib.RandomMatrix.LocalLaw.RigidityEdge
import ProbLib.RandomMatrix.LocalLaw.WholeSpectrum

/-!
# Rigidity at the right edge

At depth `x` below the largest support point, multiplying the position error by `N √x`
costs at most a small power of the dimension. At the endpoint we use the extreme estimate.
The expansion of the upper quantiles gives a common leading term for a fixed fraction
of the largest eigenvalues. The operator norm controls all remaining labels.

## Main statements

* `RandomMatrix.exists_forall_abs_sortedEigenvalues_sub_le_of_isGreatest` bounds the error
  at each such ceiling label by the local spacing up to a small power of the dimension.
* `RandomMatrix.exists_forall_isEdgeRigid_of_spacing` turns estimates at quantiles into
  rigidity of all labels.

## Tags

random matrix, eigenvalue rigidity, quantile
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace RandomMatrix

/-! ### Error at a quantile -/

/-- If the error fits within the depth, the interior estimate applies whenever it
improves the error. At smaller depths the extreme estimate alone suffices. -/
@[blueprint "lem:edge-weighted-error"
  (title := /-- Weighting the error by the square root of depth -/)
  (statement := /-- Let $N\ge1$, $\varepsilon,c>0$, $N^{\varepsilon/2}\le cN^\varepsilon$ and $v\ge c\sqrt x$, taking $\sqrt x=0$ for $x<0$. Put $w=N^{\varepsilon/2}E_N(1,v)$ with \cref{def:rigidity-error}. Suppose $0\le r\le N^{\varepsilon/2-2/3}$ and $r\le w$ whenever $w\le x$. Then $N\sqrt x\,r\le N^\varepsilon$. -/)
  (proof := /-- If $x\le r$, use $Nr^{3/2}\le N^{3\varepsilon/4}$. Otherwise $r\le w$, so \cref{lem:rigidity-error-le} gives $cN\sqrt x\,r\le N^{\varepsilon/2}$. -/)
  (latexEnv := "lemma")]
private theorem weighted_error_le {N ε c x v r : ℝ} (hN : 1 ≤ N) (hε : 0 < ε) (hc : 0 < c)
    (hlarge : N ^ (ε / 2) ≤ c * N ^ ε) (hv : c * √x ≤ v) (hr : 0 ≤ r)
    (he : r ≤ N ^ (ε / 2 - 2 / 3))
    (hi : N ^ (ε / 2) * rigidityErrorSize N 1 v ≤ x →
      r ≤ N ^ (ε / 2) * rigidityErrorSize N 1 v) :
    N * √x * r ≤ N ^ ε := by
  have hn : 0 < N := by linarith
  rcases le_total x r with h | h
  · let s := ε / 2 - 2 / 3
    calc
      _ ≤ N * √(N ^ s) * N ^ s :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h.trans he)) hn.le)
          he hr (by positivity)
      _ = N ^ (1 + s * (1 / 2) + s) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le, Real.rpow_add hn, Real.rpow_add hn,
          Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN (by unfold s; linarith)
  have hw : r ≤ N ^ (ε / 2) * rigidityErrorSize N 1 v :=
    le_of_not_gt fun hwr ↦ hwr.not_ge (hi (hwr.le.trans h))
  have hv0 : 0 ≤ v := (by positivity : 0 ≤ c * √x).trans hv
  have hcv : c * √x ≤ (1 + v) * v :=
    hv.trans (le_mul_of_one_le_left hv0 (le_add_of_nonneg_right hv0))
  apply le_of_mul_le_mul_left _ hc
  calc
    c * (N * √x * r) = r * (N * (c * √x)) := by ring
    _ ≤ N ^ (ε / 2) * rigidityErrorSize N 1 v * (N * ((1 + v) * v)) :=
      mul_le_mul hw (mul_le_mul_of_nonneg_left hcv hn.le) (by positivity) (hr.trans hw)
    _ ≤ N ^ (ε / 2) := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (rigidityErrorSize_le hn).2
    _ ≤ _ := hlarge

/-- **Rigidity with the local spacing near the largest support point.** The first
bound also covers the endpoint, where the second bound is vacuous. -/
@[blueprint "thm:edge-rigidity-spacing"
  (title := /-- Rigidity on the scale of the local spacing -/)
  (statement := /-- Fix $C,p,\Phi,L$. For some $\rho>0$, all $\varepsilon,D>0$, moment bounds $\mu$ and sufficiently large $N$, assume \cref{def:primitive-wigner-type,def:matrix-solution-bounded}. Except with probability at most $N^{-D}$, for every largest support point $b$ of \cref{def:matrix-density-of-states}, every $\tau\in[b-\rho,b]$ and $N-k=\lceil NF(\tau)\rceil$, the ordered eigenvalue satisfies $|\lambda_k-\tau|\le N^{\varepsilon-2/3}$ and $N\sqrt{b-\tau}\,|\lambda_k-\tau|\le N^\varepsilon$. -/)
  (proof := /-- Use \cref{lem:primitive-wigner-bounded-solution,lem:matrix-shape-data,lem:edge-comparison-shape} to bound the density below by a constant times the square root throughout the window of double width. Intersect \cref{thm:rigidity-extreme-edge,thm:rigidity-in-support} at exponent $\varepsilon/2$. Apply \cref{lem:smaller-power-negligible,lem:edge-weighted-error}, using the exterior gap of length one. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_sortedEigenvalues_sub_le_of_isGreatest.{u,v} (C p Φ : ℝ) (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {ε D : ℝ}, 0 < ε → 0 < D → ∀ μ : ℕ → ℝ,
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ → SolutionBoundedBy (varianceMatrix H P) Φ →
      N₀ ≤ Fintype.card n →
      let N := Fintype.card n
      let σ := densityOfStates (varianceMatrix H P)
      P {ω | ∀ b, IsGreatest σ.support b → ∀ τ ∈ Set.Icc (b - ρ) b, ∀ k : Fin N,
        (N : ℤ) - k = ⌈N * σ.real (Set.Iic τ)⌉ →
        |(H ω).sortedEigenvalues k - τ| ≤ (N : ℝ) ^ (ε - 2 / 3) ∧
        N * √(b - τ) * |(H ω).sortedEigenvalues k - τ| ≤ (N : ℝ) ^ ε}ᶜ ≤
          ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
  obtain ⟨δ, B, hδ, hB, shape⟩ := exists_forall_isShapeData_averageIm.{u} C p Φ L
  obtain ⟨_, c, -, hc, edge⟩ := QVE.exists_forall_rightEdge_shape hδ hB
  obtain ⟨a, ha, extreme⟩ :=
    exists_forall_abs_sortedEigenvalues_sub_le_of_extreme_edge.{u,v} C p Φ L
  obtain ⟨d, hd, inside⟩ :=
    exists_forall_abs_sortedEigenvalues_sub_le_of_subset_support.{u,v} C p Φ L
  refine ⟨min (min a d) (δ / 6), by positivity, ?_⟩
  intro ε D hε hD μ
  obtain ⟨N₁, h₁⟩ := extreme (half_pos hε) (by positivity : 0 < D + 1) μ
  obtain ⟨N₂, h₂⟩ := inside (half_pos hε) (by positivity : 0 < D + 1) μ
  obtain ⟨N₃, h₃⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
    ((Real.eventually_mul_rpow_le (by linarith : -(D + 1) < -D) 2).and
      (Real.eventually_mul_rpow_le (by linarith : ε / 2 < ε) (1 / c))))
  refine ⟨(N₁ ⊔ N₂) ⊔ (N₃ ⊔ 1), ?_⟩
  intro n Ω _ _ _ _ _ P H hH hΦ hN N σ
  simp only [sup_le_iff] at hN
  have hn : Nonempty n := Fintype.card_pos_iff.mp hN.2.2
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.2.2
  obtain ⟨hprob, hlarge⟩ := h₃ _ hN.2.1
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hc, mul_comm _ c] at hlarge
  have hbad := (measure_union_le _ _).trans (add_le_add (h₁ hH hΦ hN.1.1) (h₂ hH hΦ hN.1.2))
  rw [← Set.compl_inter, ← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul] at hbad
  refine (measure_mono (Set.compl_subset_compl.mpr ?_)).trans
    (hbad.trans (ENNReal.ofReal_le_ofReal hprob))
  rintro ω ⟨he, hi⟩ b hb τ ⟨hτ, hτ'⟩ k hk
  have hs := shape (hH.isVarianceProfileWithBoundedSolution hΦ)
  have lower (y : ℝ) (hy : y ≤ b) (hdist : 3 * (b - y) ≤ δ) :
      c * √(b - y) ≤ averageIm (varianceMatrix H P) y := by
    rcases hy.eq_or_lt with rfl | h
    · simpa using hs.nonneg y (by simp)
    have hsq := Real.sq_sqrt (sub_nonneg.mpr hy)
    exact (edge hs hb (Real.sqrt_pos.mpr (sub_pos.mpr h)) (by rwa [hsq])).2 y
      ⟨by linarith, by linarith⟩
  have hdepth : b - τ ≤ min (min a d) (δ / 6) := by linarith
  simp only [le_min_iff] at hdepth
  have hr := (he τ k hk).1 b hb (by linarith [hdepth.1.1]) hτ'
  refine ⟨hr.trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)),
    weighted_error_le hn1 hε hc hlarge
      (lower τ hτ' (by linarith [hdepth.2])) (abs_nonneg _) hr ?_⟩
  intro hw
  have hgap : ∀ z ∈ Set.Ioo b (b + 1), z ∉ σ.support := fun z hz hz' ↦
    (hb.2 hz').not_gt hz.1
  have hloc := hi b (b + 1) τ (by linarith) hgap (by linarith [hdepth.1.2]) (by linarith)
  rw [add_sub_cancel_left, min_self, Real.one_rpow] at hloc
  refine hloc ?_ k hk
  rintro y ⟨hleft, hright⟩
  rcases (show y ≤ b by linarith).eq_or_lt with rfl | hy
  · exact hb.1
  by_contra h
  have hv := lower y hy.le (by linarith [hdepth.2])
  rw [hs.eq_zero y h] at hv
  exact (mul_pos hc (Real.sqrt_pos.mpr (sub_pos.mpr hy))).not_ge hv

/-! ### From quantiles to eigenvalues -/

/-- At a fixed positive fraction of the dimension, boundedness suffices for the expansion. -/
@[blueprint "lem:edge-far-label"
  (title := /-- Labels away from the right edge -/)
  (statement := /-- If $0<c\le u\le1$, $|b|,|v|\le B$ and $g\ge1/A>0$, the error $|b-v-(3\pi u/2)^{2/3}/g|$ is at most $(2B+(3\pi/2)^{2/3}A)u/c$. -/)
  (proof := /-- Use the triangle inequality and $1/g\le A$, then multiply the constant bound by $u/c\ge1$. -/)
  (latexEnv := "lemma")]
private theorem far_label_le {b v B g A c u : ℝ} (hb : |b| ≤ B) (hv : |v| ≤ B)
    (hA : 0 < A) (hg : 1 / A ≤ g) (hc : 0 < c) (hu : c ≤ u) (hu' : u ≤ 1) :
    |b - v - (3 * Real.pi / 2 * u) ^ (2 / 3 : ℝ) / g| ≤
      (2 * B + (3 * Real.pi / 2) ^ (2 / 3 : ℝ) * A) / c * u := by
  have hg' := lt_of_lt_of_le (by positivity : 0 < 1 / A) hg
  have hB := (abs_nonneg _).trans hb
  have hu0 := hc.trans_le hu
  have hpow : (3 * Real.pi / 2 * u) ^ (2 / 3 : ℝ) ≤ (3 * Real.pi / 2) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (mul_le_of_le_one_right (by positivity) hu') (by norm_num)
  apply (abs_sub _ _).trans
  apply le_trans (b := 2 * B + (3 * Real.pi / 2) ^ (2 / 3 : ℝ) * A)
  · apply add_le_add
    · rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add hb hv)
    rw [abs_of_nonneg (by positivity), div_eq_mul_one_div]
    exact mul_le_mul hpow ((one_div_le hA hg').mp hg) (by positivity) (by positivity)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hc).mpr (mul_le_mul_of_nonneg_left hu (by positivity))

/-- The distribution level of a decreasing label has an integral count from below. -/
@[blueprint "lem:edge-label-ceil"
  (title := /-- Decreasing labels and distribution levels -/)
  (statement := /-- For $0\le k<N$, $\lceil N(1-k/N)\rceil=N-k$. -/)
  (proof := /-- The argument of the ceiling equals the integer $N-k$. -/)
  (latexEnv := "lemma")]
private theorem ceil_label {N : ℕ} (k : Fin N) :
    (N : ℤ) - k = ⌈(N : ℝ) * (1 - k / (N : ℝ))⌉ := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt))
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hN, ← Int.ceil_intCast (R := ℝ) ((N : ℤ) - k)]
  push_cast
  rfl

/-- A local density expansion and spacing window control every label of a bounded matrix. -/
-- leanbrowse: supporting = passage from spacings to rigidity
@[blueprint "lem:edge-rigid-of-spacing"
  (title := /-- All labels from a spacing window -/)
  (statement := /-- Fix $C\in\mathbb R$, $K\ge1$ and $r,\delta>0$. In positive dimension under \cref{def:variance-profile,def:right-edge} with $L=1$, assume $1/K\le g\le K$ and $|\pi\rho(b-x)-g^{3/2}\sqrt x|\le Kx$ on $[0,r]$. If $\|H\|\le2\sqrt C+1$ and all ceiling labels in $[b-\delta,b]$ have error at most $R\ge0$, then \cref{def:edge-rigid} holds at tolerance $R$ with a uniform constant. -/)
  (proof := /-- Apply \cref{lem:variance-profile-finite-bound,lem:right-edge-local-tail,thm:right-edge-quantile,lem:edge-label-ceil} to the leading fraction. Use \cref{lem:matrix-density-of-states-support,lem:flat-row-sum,cor:sorted-eigenvalues-norm,lem:edge-far-label} elsewhere and \cref{lem:sorted-eigenvalues-antitone} for the ordering. -/)
  (latexEnv := "lemma")]
theorem exists_forall_isEdgeRigid_of_spacing.{u} (C : ℝ) {K₁ r δ : ℝ}
    (hK₁ : 1 ≤ K₁) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [Nonempty n] {s : Matrix n n ℝ} {M : Matrix n n ℂ}
      {p b g R : ℝ}, IsVarianceProfile s C p 1 → IsRightEdge s b g → 1 / K₁ ≤ g → g ≤ K₁ →
      (∀ x ∈ Set.Icc (0 : ℝ) r, |Real.pi * QVE.densityAt s.toKernel 0 (uniformOn Set.univ)
        (b - x) - g ^ (3 / 2 : ℝ) * √x| ≤ K₁ * x) →
      0 ≤ R → ‖M‖ ≤ 2 * √C + 1 →
      (∀ τ ∈ Set.Icc (b - δ) b, ∀ k : Fin (Fintype.card n),
        (Fintype.card n : ℤ) - k = ⌈Fintype.card n * (densityOfStates s).real (Set.Iic τ)⌉ →
        |M.sortedEigenvalues k - τ| ≤ R) → IsEdgeRigid M.sortedEigenvalues b g A R := by
  obtain ⟨a, d, ha, hd, -, tail⟩ := exists_forall_rightEdge_tail_of_expansion.{u} hK₁ hr
  obtain ⟨K₂, c, -, hc, quant⟩ :=
    exists_forall_rightEdge_quantile_of_tail.{u} (by positivity : 0 < K₁) ha hd hδ
  let K := max K₁ K₂
  have hK : 1 ≤ K := hK₁.trans (le_max_left _ _)
  let B := 2 * √C + 1
  let A := max K ((2 * B + (3 * Real.pi / 2) ^ (2 / 3 : ℝ) * K) / c)
  have hK0 : 0 < K := by linarith
  have hKA : K ≤ A := le_max_left _ _
  have hA := hK.trans hKA
  refine ⟨A, hA, ?_⟩
  intro n _ _ _ _ _ s M p b g R hs he hg hg' hexp hR hm hspacing
  obtain ⟨-, hcoef, -, hmass⟩ := tail hs.isVarianceProfileWithBoundedSolution he hg hexp
  replace hg := (one_div_le_one_div_of_le (by linarith) (le_max_left K₁ K₂)).trans hg
  replace hg' := hg'.trans (le_max_left K₁ K₂)
  have hb : |b| ≤ B := by
    have hm := densityOfStates_compl_Icc_of_sum_le hs.nonneg hs.isFlat.sum_le
    exact (abs_le.mpr (Measure.support_subset_of_isClosed isClosed_Icc (mem_ae_iff.mpr hm)
      he.isGreatest.1)).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨sortedEigenvalues_antitone _, (one_div_le_one_div_of_le hK0 hKA).trans hg,
    hg'.trans hKA, fun k ↦ ?_⟩
  let u := (k : ℝ) / Fintype.card n
  by_cases hu : u ≤ c
  · obtain ⟨τ, hτ, hF, happrox⟩ :=
      quant hs.isVarianceProfileWithBoundedSolution he hcoef hmass ⟨by unfold u; positivity, hu⟩
    have hlabel := hspacing τ hτ k (by rw [hF]; exact ceil_label k)
    rw [mul_add]
    have htri := abs_sub_le (b - (3 * Real.pi / 2 * u) ^ (2 / 3 : ℝ) / g) τ
      (M.sortedEigenvalues k)
    rw [abs_sub_comm τ] at htri
    rw [sub_right_comm b τ] at happrox
    rw [sub_right_comm b]
    exact htri.trans (add_le_add (happrox.trans (mul_le_mul_of_nonneg_right
      ((le_max_right K₁ K₂).trans hKA) (by unfold u; positivity)))
      (hlabel.trans (le_mul_of_one_le_left (by positivity) hA)))
  have hu' : u ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast k.isLt.le)
  refine (far_label_le hb ((abs_sortedEigenvalues_le_norm _ k).trans hm) hK0 hg hc
    (le_of_not_ge hu) hu').trans ?_
  exact mul_le_mul (le_max_right _ _) (le_add_of_nonneg_right (by positivity))
    (by unfold u; positivity) (by linarith)

/-! ### A fixed number of leading labels -/

/-- In a rigid sequence, any fixed number of leading labels approach the edge at the
rigidity scale, allowing an arbitrarily small extra power of the dimension. -/
-- leanbrowse: supporting = leading labels
@[blueprint "lem:edge-rigid-leading"
  (title := /-- Fixed labels near the right edge -/)
  (statement := /-- For $A\ge1$, $m\in\mathbb N$ and $0<\delta<\varepsilon$, for all sufficiently large $N$ every sequence rigid as in \cref{def:edge-rigid} with constant $A$ and tolerance $N^{\delta-2/3}$ satisfies $|e-V_k|\le N^{\varepsilon-2/3}$ for $k\le m$. -/)
  (proof := /-- The quantile term is at most $A(3\pi m/2)^{2/3}N^{-2/3}$ and $k/N\le mN^{-1}$. Absorb the constants by \cref{lem:smaller-power-negligible}. -/)
  (latexEnv := "lemma")]
theorem eventually_abs_sub_le_of_isEdgeRigid {A δ ε : ℝ} (hA : 1 ≤ A) (m : ℕ)
    (hδ : 0 < δ) (hε : δ < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ {V : Fin N → ℝ} {e γ : ℝ},
      IsEdgeRigid V e γ A ((N : ℝ) ^ (δ - 2 / 3)) →
      ∀ k : Fin N, k.val ≤ m → |e - V k| ≤ (N : ℝ) ^ (ε - 2 / 3) := by
  let B := (3 * Real.pi / 2 * m) ^ (2 / 3 : ℝ)
  have hB : 0 ≤ B := by unfold B; positivity
  have ha : 0 < A := by linarith
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (Real.eventually_mul_rpow_le (by linarith : δ - 2 / 3 < ε - 2 / 3)
      (A * (m + 1) + B * A))] with N hN hlarge V e γ h k hk
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hg := (one_div_pos.mpr ha).trans_le h.le_scale
  have hscale : γ⁻¹ ≤ A := by
    rw [inv_le_iff_one_le_mul₀ hg, mul_comm]
    exact (div_le_iff₀ ha).mp h.le_scale
  let R := (N : ℝ) ^ (δ - 2 / 3)
  have hk' : (k.val : ℝ) ≤ m := by exact_mod_cast hk
  have hfrac : (k.val : ℝ) / N ≤ m * R := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul hk' (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
      (by positivity) (by positivity)
  let q := (3 * Real.pi / 2 * (k.val / (N : ℝ))) ^ (2 / 3 : ℝ) / γ
  have hq : q ≤ B * R * A := by
    unfold q B R
    rw [← mul_div_assoc, Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
      div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
    gcongr
    linarith
  calc
    |e - V k| ≤ |e - V k - q| + |q| := by
      simpa only [sub_zero] using abs_sub_le (e - V k) q 0
    _ ≤ A * (m * R + R) + B * R * A := by
      rw [abs_of_nonneg (show 0 ≤ q by unfold q; positivity)]
      exact add_le_add ((h.abs_sub_le k).trans (by gcongr)) hq
    _ = (A * (m + 1) + B * A) * R := by ring
    _ ≤ _ := hlarge

end RandomMatrix

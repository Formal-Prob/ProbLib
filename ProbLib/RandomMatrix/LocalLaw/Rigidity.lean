/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Support
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.QVE.Measure
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType

import Architect
import ProbLib.LinearAlgebra.EigenvalueCount
import ProbLib.Probability.Quantile
import ProbLib.RandomMatrix.LocalLaw.Counting

/-!
# Rigidity of the eigenvalues in the bulk

The eigenvalues of a Wigner-type matrix with labels in the bulk are at distance at most `N ^ (-1 + ε)`
from the corresponding quantiles of the density of states, with overwhelming probability. The labels are
those of `Matrix.sortedEigenvalues`, in decreasing order and from `0`. Hence a quantile for the label
`k` is a point `g` with `N * ρ (-∞, g] = N - k`, up to a bounded error. Quantiles of the bulk exist by
`ProbabilityTheory.exists_measureReal_Iic_eq`, since the density of states has a Lebesgue density there,
`QVE.exists_forall_restrict_densityOfStates_eq`.
Conversely, every point `g` of the bulk is a quantile for the label
`k` with `N - k = ⌈N * ρ (-∞, g]⌉`.

This file is for the bulk only. It needs no bound for the solution of the quadratic vector equation. The
rigidity up to the edges, for a bounded solution, is in `ProbLib.RandomMatrix.LocalLaw.RigidityEdge`.

## Main statements

* `RandomMatrix.stochDominated_abs_sortedEigenvalues_sub`: one label.
* `RandomMatrix.exists_label_of_mem_support`: every point above the lowest point of the support has a label.
* `RandomMatrix.overwhelminglyLikely_forall_abs_sortedEigenvalues_sub_le`: many labels on one event.
* `RandomMatrix.exists_forall_abs_sortedEigenvalues_sub_le`: the same for one matrix, with a threshold
  for `N` that is chosen before the matrix, the labels and the quantiles.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017]

## Tags

random matrix, rigidity, eigenvalues, quantiles
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace RandomMatrix

universe u v

/-- For one matrix: two values of the counting function locate an eigenvalue. -/
private theorem abs_sortedEigenvalues_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {ν : Measure ℝ} [IsFiniteMeasure ν] {g c δ ρ K x : ℝ}
    {k : Fin (Fintype.card n)} (hδ : 0 ≤ δ) (hδc : δ ≤ c)
    (hν : ENNReal.ofReal ρ • volume.restrict (Set.Icc (g - c) (g + c)) ≤ ν)
    (hg : |Fintype.card n * ν.real (Set.Iic g) - (Fintype.card n - k)| ≤ K)
    (h1 : |(hA.eigenvalueCount (Set.Iic (g + δ)) : ℝ) -
      Fintype.card n * ν.real (Set.Iic (g + δ))| ≤ x)
    (h2 : |(hA.eigenvalueCount (Set.Iic (g - δ)) : ℝ) -
      Fintype.card n * ν.real (Set.Iic (g - δ))| ≤ x)
    (hx : K + x < Fintype.card n * (ρ * δ)) : |A.sortedEigenvalues k - g| ≤ δ := by
  have m1 := mul_le_mul_of_nonneg_left (mul_sub_le_measureReal_Iic_sub hν (x := g) (y := g + δ)
    (by linarith) (by linarith) (by linarith)) (Nat.cast_nonneg (α := ℝ) (Fintype.card n))
  have m2 := mul_le_mul_of_nonneg_left (mul_sub_le_measureReal_Iic_sub hν (x := g - δ) (y := g)
    (by linarith) (by linarith) (by linarith)) (Nat.cast_nonneg (α := ℝ) (Fintype.card n))
  rw [add_sub_cancel_left] at m1
  rw [sub_sub_cancel] at m2
  rw [abs_le] at hg h1 h2
  have e1 : hA.eigenvalues₀ k ≤ g + δ := by
    refine hA.eigenvalues₀_le_iff.2 ?_
    have : (Fintype.card n : ℝ) ≤ k + hA.eigenvalueCount (Set.Iic (g + δ)) := by linarith
    exact_mod_cast this
  have e2 : g - δ < hA.eigenvalues₀ k := by
    refine not_le.1 fun h ↦ ?_
    have : (Fintype.card n : ℝ) ≤ k + hA.eigenvalueCount (Set.Iic (g - δ)) := by
      exact_mod_cast hA.eigenvalues₀_le_iff.1 h
    linarith
  rw [hA.sortedEigenvalues_eq, abs_le]
  constructor <;> linarith

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ}
  {C p ρ c δ K : ℝ} {L : ℕ} {μ : ℕ → ℝ}

/-- **Rigidity in the bulk, one label.** Let the density of states of the variance matrix be at least
`ρ` on `[g - c, g + c]`, and let `g` be a quantile for the label `k`, up to an error `K / N`. Then the
eigenvalue with label `k` is at distance `N ^ (-1 + ε)` from `g`. If `L ≠ 1`, the quantile must be at
distance `δ > 0` from `0`. The bound is uniform in the family, hence in the matrix, the label and the
quantile. -/
@[blueprint "thm:rigidity-bulk"
  (title := /-- Rigidity of a bulk eigenvalue -/)
  (statement := /-- Consider a family of random matrices $H$ of dimension $N$ that satisfy \cref{def:primitive-wigner-type} with the same constants $C,p,L,\mu$. Let $\lambda_0\ge\lambda_1\ge\dots$ be the eigenvalues of $H$, \cref{def:sorted-eigenvalues}, and $\rho$ the density of states of the variance matrix, \cref{def:matrix-density-of-states}. Let $\rho_*,c,\delta>0$ and $K\in\mathbb R$, and suppose that $L=1$ or $|g|\ge\delta$, that $\rho\ge\rho_*$ on $[g-c,g+c]$ and that $|N\rho((-\infty,g])-(N-k)|\le K$. Then $|\lambda_k-g|\prec\frac1N$, uniformly in $H$, $k$ and $g$, \cref{def:stoch-dominated}. -/)
  (proof := /-- Let $0<\varepsilon<1$, $c'=\min(c,\frac\delta2)$ and $t=\min(N^{-1+\varepsilon},c')$. By \cref{lem:qve-bulk-point-of-density} the points $g\pm t$ are in the bulk with the constants $\rho_*/2,\delta/2,L$, so that \cref{thm:counting-bulk} applies. Hence $\#\{l:\lambda_l\le g\pm t\}=N\rho((-\infty,g\pm t])+O(N^{\varepsilon/2})$ with overwhelming probability, and $\pm(N\rho((-\infty,g\pm t])-(N-k))\ge\rho_*N^\varepsilon-K$ if $N^{-1+\varepsilon}\le c'$. For large $N$ the number of eigenvalues in $(-\infty,g+t]$ is at least $N-k$ and the number in $(-\infty,g-t]$ is less than $N-k$. By \cref{lem:ordered-eigenvalue-le} this is $g-t<\lambda_k\le g+t$. -/)
  (latexEnv := "theorem")]
theorem stochDominated_abs_sortedEigenvalues_sub
    (hH : ∀ i, IsPrimitiveWignerType (H i) (P i) C p L μ) (hρ : 0 < ρ) (hc : 0 < c) (hδ : 0 < δ)
    {g : ι → ℝ} {k : ∀ i, Fin (Fintype.card (n i))} (hL : L = 1 ∨ ∀ i, δ ≤ |g i|)
    (hdens : ∀ i, ENNReal.ofReal ρ • volume.restrict (Set.Icc (g i - c) (g i + c)) ≤
      densityOfStates (varianceMatrix (H i) (P i)))
    (hg : ∀ i, |Fintype.card (n i) *
      (densityOfStates (varianceMatrix (H i) (P i))).real (Set.Iic (g i)) -
      (Fintype.card (n i) - k i)| ≤ K) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ |(H i ω).sortedEigenvalues (k i) - g i|) fun i _ ↦ (Fintype.card (n i) : ℝ)⁻¹ := by
  intro ε hε
  obtain ⟨γ, hγ, hγε, hγ1⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ ε ∧ γ < 1 :=
    ⟨min ε 1 / 2, by positivity, by linarith [min_le_left ε 1, lt_min hε one_pos],
      by linarith [min_le_right ε 1]⟩
  have hc' : 0 < min c (δ / 2) := lt_min hc (half_pos hδ)
  let t (i : ι) : ℝ := min ((Fintype.card (n i) : ℝ) ^ (-1 + γ)) (min c (δ / 2))
  have ht (i : ι) : 0 ≤ t i := le_min (by positivity) hc'.le
  have htc (i : ι) : t i ≤ c := (min_le_right _ _).trans (min_le_left _ _)
  have htδ (i : ι) : t i ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hcount (E : ι → ℝ) (hE : ∀ i, E i ∈ Set.Icc (g i - t i) (g i + t i)) :=
    stochDominated_abs_eigenvalueCount_sub (E := E) hH (half_pos hρ) (half_pos hδ)
      (fun i ↦ .of_smul_volume_le (by linarith) (hdens i)
        ⟨by linarith [(hE i).1, htc i], by linarith [(hE i).2, htc i]⟩ (hL.imp_right fun h ↦ by
          have h1 := abs_sub_abs_le_abs_sub (g i) (E i)
          have h2 : |g i - E i| ≤ t i := abs_le.2 ⟨by linarith [(hE i).2], by linarith [(hE i).1]⟩
          linarith [h i, htδ i])) (γ / 2) (half_pos hγ)
  have h1 := hcount (fun i ↦ g i + t i) fun i ↦ ⟨by linarith [ht i], le_rfl⟩
  have h2 := hcount (fun i ↦ g i - t i) fun i ↦ ⟨le_rfl, by linarith [ht i]⟩
  refine (h1.inter h2).mono_eventually ?_
  have hsize (b : ℝ) := eventually_const_le_rpow (fun i ↦ Fintype.card (n i)) b (half_pos hγ)
  filter_upwards [eventually_le_size (fun i ↦ Fintype.card (n i)) 1, hsize ((|K| + 2) / ρ),
    eventually_const_le_rpow (fun i ↦ Fintype.card (n i)) (min c (δ / 2))⁻¹
      (show 0 < 1 - γ by linarith)] with i hN hi hci ω ⟨ω1, ω2⟩
  simp only [Set.mem_ofPred_eq, mul_one] at ω1 ω2 ⊢
  set N : ℝ := (Fintype.card (n i) : ℝ)
  have h0 : 0 < N := by linarith
  have hti : t i = N ^ (-1 + γ) := by
    refine min_eq_left ?_
    rw [show -1 + γ = -(1 - γ) by ring, Real.rpow_neg h0.le]
    exact inv_le_of_inv_le₀ hc' hci
  have hNt : N * t i = N ^ γ := by
    rw [hti, Real.rpow_add h0, Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]
  refine (abs_sortedEigenvalues_sub_le ((hH i).isWignerType.isHermitian ω) (ht i) (htc i)
    (hdens i) (hg i) ω1 ω2 ?_).trans ?_
  · have h3 : N ^ γ = N ^ (γ / 2) * N ^ (γ / 2) := by rw [← Real.rpow_add h0, add_halves]
    have h4 : 1 ≤ N ^ (γ / 2) := Real.one_le_rpow hN (by linarith)
    rw [div_le_iff₀ hρ] at hi
    rw [show N * (ρ * t i) = ρ * (N * t i) by ring, hNt, h3]
    nlinarith [le_abs_self K, abs_nonneg K, mul_le_mul_of_nonneg_right hi (by linarith :
      0 ≤ N ^ (γ / 2)), mul_le_mul_of_nonneg_left h4 (abs_nonneg K)]
  · rw [hti, Real.rpow_add h0, Real.rpow_neg_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN hγε) (by positivity)

/-- **The label of a point above the lowest point of the support.** Let `x` be a point of the support of a probability
measure `ν` on the line. Every `τ > x` has a label `k`, which means `N - k = ⌈N * ν (-∞, τ]⌉`. -/
@[blueprint "lem:label-above-support-point"
  (title := /-- The label of a point above a point of the support -/)
  (statement := /-- Let $N\ge1$, let $\nu$ be a probability measure on $\mathbb R$, $x\in\operatorname{supp}\nu$ and $\tau>x$. There is $k\in\{0,\dots,N-1\}$ with $N-k=\lceil N\nu((-\infty,\tau])\rceil$. In particular, every point of the support above its minimum has such a label. -/)
  (proof := /-- The set $(-\infty,\tau]$ is a neighbourhood of $x$, so its mass $F$ is positive. Hence $1\le\lceil NF\rceil\le N$. -/)
  (latexEnv := "lemma")]
theorem exists_label_of_mem_support {N : ℕ} (hN : 0 < N) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {x τ : ℝ} (hx : x ∈ ν.support) (hxτ : x < τ) :
    ∃ k : Fin N, (N : ℤ) - k = ⌈(N : ℝ) * ν.real (Set.Iic τ)⌉ := by
  have hF : 0 < ν.real (Set.Iic τ) := ENNReal.toReal_pos
    ((Measure.mem_support_iff_forall x).1 hx _ (Iic_mem_nhds hxτ)).ne' (measure_ne_top _ _)
  have hF1 : ν.real (Set.Iic τ) ≤ 1 := measureReal_le_one
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : 0 < ⌈(N : ℝ) * ν.real (Set.Iic τ)⌉ := Int.ceil_pos.2 (by positivity)
  have h2 : ⌈(N : ℝ) * ν.real (Set.Iic τ)⌉ ≤ N := Int.ceil_le.2 (by push_cast; nlinarith)
  exact ⟨⟨(N - ⌈(N : ℝ) * ν.real (Set.Iic τ)⌉).toNat, by omega⟩, by simp; omega⟩

/-- **Rigidity in the bulk, many labels.** Let `S i` be a set of labels and `g i k` a quantile for the
label `k ∈ S i`, up to an error `K / N`, such that the density of states is at least `ρ` on
`[g i k - c, g i k + c]`, and `δ ≤ |g i k|` if `L ≠ 1`. Then with overwhelming probability all
eigenvalues with labels in `S i` are at distance at most `N ^ (-1 + ε)` from their quantiles. -/
@[blueprint "cor:rigidity-bulk-uniform"
  (title := /-- Rigidity of the bulk eigenvalues -/)
  (statement := /-- In the situation of \cref{thm:rigidity-bulk} let $S$ be a set of labels and $g_k$, $k\in S$, points with $\rho\ge\rho_*$ on $[g_k-c,g_k+c]$ and, if $L\ne1$, $|g_k|\ge\delta$, and $|N\rho((-\infty,g_k])-(N-k)|\le K$. Then for every $\varepsilon>0$, with overwhelming probability, \cref{def:overwhelming}, $|\lambda_k-g_k|\le N^{-1+\varepsilon}$ for all $k\in S$. -/)
  (proof := /-- \cref{thm:rigidity-bulk} is uniform in the label. Take the union bound over at most $N$ labels, \cref{lem:stoch-dominated-forall}. -/)
  (latexEnv := "corollary")]
theorem overwhelminglyLikely_forall_abs_sortedEigenvalues_sub_le
    (hH : ∀ i, IsPrimitiveWignerType (H i) (P i) C p L μ) (hρ : 0 < ρ) (hc : 0 < c) (hδ : 0 < δ)
    {S : ∀ i, Set (Fin (Fintype.card (n i)))} {g : ∀ i, Fin (Fintype.card (n i)) → ℝ}
    (hL : L = 1 ∨ ∀ i, ∀ k ∈ S i, δ ≤ |g i k|)
    (hdens : ∀ i, ∀ k ∈ S i,
      ENNReal.ofReal ρ • volume.restrict (Set.Icc (g i k - c) (g i k + c)) ≤
        densityOfStates (varianceMatrix (H i) (P i)))
    (hg : ∀ i, ∀ k ∈ S i,
      |Fintype.card (n i) * (densityOfStates (varianceMatrix (H i) (P i))).real (Set.Iic (g i k)) -
      (Fintype.card (n i) - k)| ≤ K) {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | ∀ k ∈ S i, |(H i ω).sortedEigenvalues k - g i k| ≤
        (Fintype.card (n i) : ℝ) ^ (-1 + ε)} := by
  classical
  have h := stochDominated_abs_sortedEigenvalues_sub (ι := Σ i, S i) (P := fun q ↦ P q.1)
    (n := fun q ↦ n q.1) (H := fun q ↦ H q.1) (g := fun q ↦ g q.1 q.2) (k := fun q ↦ q.2)
    (fun q ↦ hH q.1) hρ hc hδ (hL.imp_right fun h q ↦ h q.1 q.2 q.2.property)
    (fun q ↦ hdens q.1 q.2 q.2.property) fun q ↦ hg q.1 q.2 q.2.property
  refine (StochDominated.forall_le (κ := fun i ↦ S i) (C := 1)
    (U := fun i k ω ↦ |(H i ω).sortedEigenvalues k - g i k|)
    (V := fun i _ _ ↦ (Fintype.card (n i) : ℝ)⁻¹) (.of_forall fun i ↦ ?_) h hε).mono
    fun i ω hω k hk ↦ ?_
  · rw [Real.rpow_one]
    exact_mod_cast (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  · have h0 : (0 : ℝ) < Fintype.card (n i) := by exact_mod_cast k.pos
    rw [Real.rpow_add h0, Real.rpow_neg_one, mul_comm]
    exact hω ⟨k, hk⟩

/-- **Rigidity in the bulk for one matrix.** Let `H` be a Wigner-type matrix of dimension `N` with a flat
and uniformly primitive variance matrix and relative moment bounds. Let `S` be a set of labels and `g k` a
quantile for the label `k ∈ S`, up to an error `K / N`, such that the density of states is at least `ρ`
on `[g k - c, g k + c]`, and `δ ≤ |g k|` if `L ≠ 1`. Then with probability at least `1 - N ^ (-D)` all
eigenvalues with labels in `S` are at distance at most `N ^ (-1 + ε)` from their quantiles. The threshold
`N₀` depends only on the constants. -/
@[blueprint "cor:rigidity-bulk-matrix"
  (title := /-- Rigidity of the bulk eigenvalues, one matrix -/)
  (statement := /-- For all $C,p,K\in\mathbb R$, $L\in\mathbb N$, $\rho_*,c,\delta,\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, with eigenvalues $\lambda_0\ge\lambda_1\ge\dots$, and let $\rho$ be the density of states of its variance matrix. Let $S$ be a set of labels and $g_k$, $k\in S$, points with $\rho\ge\rho_*$ on $[g_k-c,g_k+c]$ and $|N\rho((-\infty,g_k])-(N-k)|\le K$, and, if $L\ne1$, $|g_k|\ge\delta$. Then, with probability at least $1-N^{-D}$, $|\lambda_k-g_k|\le N^{-1+\varepsilon}$ for all $k\in S$. -/)
  (proof := /-- Apply \cref{cor:rigidity-bulk-uniform} to the family of all such data, \cref{def:primitive-wigner-type-bundled}. -/)
  (latexEnv := "corollary")]
theorem exists_forall_abs_sortedEigenvalues_sub_le (C p : ℝ) (L : ℕ) (K : ℝ) {ρ c δ ε D : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hδ : 0 < δ) (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ → N₀ ≤ Fintype.card n →
      ∀ {S : Set (Fin (Fintype.card n))} {g : Fin (Fintype.card n) → ℝ},
      (∀ k ∈ S, (L = 1 ∨ δ ≤ |g k|) ∧
        ENNReal.ofReal ρ • volume.restrict (Set.Icc (g k - c) (g k + c)) ≤
          densityOfStates (varianceMatrix H P) ∧
        |Fintype.card n * (densityOfStates (varianceMatrix H P)).real (Set.Iic (g k)) -
          (Fintype.card n - k)| ≤ K) →
      P {ω | ∀ k ∈ S, |(H ω).sortedEigenvalues k - g k| ≤ (Fintype.card n : ℝ) ^ (-1 + ε)}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  let I := Σ d : PrimitiveWignerIndex.{u, v} C p L μ,
      {x : Set (Fin (Fintype.card d.n)) × (Fin (Fintype.card d.n) → ℝ) // ∀ k ∈ x.1,
        (L = 1 ∨ δ ≤ |x.2 k|) ∧
        ENNReal.ofReal ρ • volume.restrict (Set.Icc (x.2 k - c) (x.2 k + c)) ≤
          densityOfStates (varianceMatrix d.H d.P) ∧
        |Fintype.card d.n * (densityOfStates (varianceMatrix d.H d.P)).real (Set.Iic (x.2 k)) -
          (Fintype.card d.n - k)| ≤ K}
  have data := fun i : I ↦ i.2.property
  simp only [forall_and] at data
  obtain ⟨haway, hdensity, hquantile⟩ := data
  obtain ⟨N₀, h⟩ := overwhelminglyLikely_forall_abs_sortedEigenvalues_sub_le (ι := I)
    (P := fun i ↦ i.1.P) (H := fun i ↦ i.1.H) (S := fun i ↦ i.2.val.1) (g := fun i ↦ i.2.val.2)
    (fun i ↦ i.1.prop) hρ hc hδ (or_iff_not_imp_left.2 fun hL i k hk ↦
      (haway i k hk).resolve_left hL) hdensity hquantile hε D hD
  exact ⟨N₀, fun {n Ω _ _ _ _ _ P H} hH hN {S g} hS ↦ h ⟨⟨n, Ω, P, H, hH⟩, (S, g), hS⟩ hN⟩

end RandomMatrix

end

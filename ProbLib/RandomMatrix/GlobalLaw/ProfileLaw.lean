/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Topology.ContinuousMap.Basic
public import ProbLib.QVE.Profile
public import ProbLib.RandomMatrix.GlobalLaw.EmpiricalLaw

import Architect
import ProbLib.QVE.ProfileLimit

/-!
# The global law for variances given by a fixed profile

If the variances of the entries are given approximately by a fixed profile, then the empirical
spectral measure has a limit. It is the density of states of the quadratic vector equation for the
profile. We treat three cases.

* The profile `S` is a bounded function on the unit square that is continuous almost everywhere, and
  the variance of the entry `(i, j)` is about `S (i / N) (j / N) / N`. Band matrices, whose band width
  is proportional to the dimension, are an example.
* The profile is a continuous function on a compact space `X` with a probability measure.
* The space `X` is finite, and the matrix consists of finitely many blocks with constant variance.

## Main statements

* `RandomMatrix.weaklyAsymptoticInProb_empiricalSpectralMeasure_profile`,
  `RandomMatrix.ae_tendsto_integral_empiricalSpectralMeasure_profile`: compact spaces.
* `RandomMatrix.weaklyAsymptoticInProb_empiricalSpectralMeasure_grid`,
  `RandomMatrix.ae_tendsto_integral_empiricalSpectralMeasure_grid`: the unit interval.
* `RandomMatrix.weaklyAsymptoticInProb_empiricalSpectralMeasure_band`,
  `RandomMatrix.ae_tendsto_integral_empiricalSpectralMeasure_band`: band matrices.
* `RandomMatrix.weaklyAsymptoticInProb_empiricalSpectralMeasure_types`,
  `RandomMatrix.ae_tendsto_integral_empiricalSpectralMeasure_types`: finitely many types.

## Tags

variance profile, global law, band matrix, block random matrix, generalized Wigner matrix
-/

public section

open Filter MeasureTheory ProbabilityTheory
open Matrix (IsFlat)
open scoped BoundedContinuousFunction ENNReal Finset Topology

namespace RandomMatrix

universe u v w

/-- Matrices with entries `1 / N` on a band and `0` elsewhere are flat. -/
private theorem isFlat_band {N : ℕ} {s : Matrix (Fin N) (Fin N) ℝ}
    {p : Fin N → Fin N → Prop} [∀ i j, Decidable (p i j)]
    (hs : ∀ i j, s i j = if p i j then (N : ℝ)⁻¹ else 0) :
    IsFlat s 1 := fun i j ↦ by
  rw [hs, Fintype.card_fin, one_div]
  split_ifs
  exacts [le_rfl, by positivity]

section Varying

variable {ι : Type*} {l : Filter ι} {C : ℝ} {Ω : ι → Type v} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)}

section General

variable {n : ι → Type u} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
  {H : ∀ k, Ω k → Matrix (n k) (n k) ℂ}

/-- **Global law for a continuous profile on a compact space**, in probability. The map `x k` places
the indices of the matrix `H k` in the space `X`. -/
@[blueprint "thm:profile-law-probability"
  (title := /-- Global law for a continuous profile, in probability -/)
  (statement := /-- Let $X$ be a compact space with a countable base, $\pi$ a Borel probability measure on $X$ and $S\colon X\times X\to[0,\infty)$ continuous and symmetric. Let $H_k$ be matrices of Wigner type, \cref{def:wigner-type}, of dimensions $N_k\to\infty$ along a filter, whose variance matrices $s_k$ are flat with a common constant, \cref{def:flat}, and whose sums of \cref{def:lindeberg-sum} satisfy $L_{H_k}(a)\to0$ for every $a>0$. Let $x_k$ map the indices of $H_k$ to $X$ such that $\frac1{N_k}\sum_if(x_k(i))\to\int f\,d\pi$ for all continuous $f\colon X\to\mathbb R$ and $\frac1{N_k}\sum_{i,j}\bigl|(s_k)_{ij}-\frac1{N_k}S(x_k(i),x_k(j))\bigr|\to0$. Let $\nu$ be the density of states, \cref{def:density-of-states}, for $\pi$ and the kernel $S_{xy}\,\pi(dy)$ of \cref{def:qve-profile-kernel}. Then the empirical spectral measures of \cref{def:empirical-spectral-measure} satisfy $\int f\,d\mu_{H_k}\to\int f\,d\nu$ in probability for every bounded continuous $f\colon\mathbb R\to\mathbb R$, \cref{def:weakly-asymptotic}. -/)
  (proof := /-- \cref{cor:global-law-probability-limit} and \cref{thm:qve-profile-limit}. -/)
  (latexEnv := "theorem")]
theorem weaklyAsymptoticInProb_empiricalSpectralMeasure_profile {X : Type w}
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ}
    (hS : Continuous (Function.uncurry S)) (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x y, S x y = S y x)
    (h : ∀ k, IsWignerType (H k) (P k)) (hC : ∀ k, IsFlat (varianceMatrix (H k) (P k)) C)
    (hN : Tendsto (fun k ↦ Fintype.card (n k)) l atTop)
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun k ↦ lindebergSum (H k) (P k) a) l (𝓝 0))
    (x : ∀ k, n k → X)
    (hπ : ∀ f : C(X, ℝ), Tendsto (fun k ↦ (Fintype.card (n k) : ℝ)⁻¹ * ∑ i, f (x k i)) l
      (𝓝 (∫ t, f t ∂π)))
    (hs : Tendsto (fun k ↦ (Fintype.card (n k) : ℝ)⁻¹ * ∑ i, ∑ j,
      |varianceMatrix (H k) (P k) i j - S (x k i) (x k j) / Fintype.card (n k)|) l (𝓝 0)) :
    WeaklyAsymptoticInProb P l (fun k ω ↦ ((h k).isHermitian ω).empiricalSpectralMeasure)
      fun _ _ ↦ QVE.densityOfStates (QVE.profileKernel π S) 0 π := by
  let _ (k : ι) : MeasurableSpace (n k) := ⊤
  have _ (k : ι) : DiscreteMeasurableSpace (n k) := ⟨fun _ ↦ trivial⟩
  exact weaklyAsymptoticInProb_empiricalSpectralMeasure_of_tendsto h hC hN hL
    (QVE.tendsto_integral_densityOfStates_profile hS hS0 hS1
      (fun k ↦ varianceMatrix_nonneg _ _) (fun k ↦ (h k).varianceMatrix_comm)
      (fun k ↦ (hC k).sum_le) x hπ hs)

/-- **Global law for finitely many types**, in probability. The index `i` of `H k` has the type
`x k i` in the finite set `X`, and the variance of the entry `(i, j)` is about `S c d / N`, where `c`
and `d` are the types of `i` and `j`. -/
@[blueprint "cor:types-law-probability"
  (title := /-- Global law for finitely many types, in probability -/)
  (statement := /-- Let $X$ be a finite set, $\pi$ a probability measure on $X$ and $S$ a symmetric matrix with non-negative entries, indexed by $X$. Let $H_k$ be matrices of Wigner type, \cref{def:wigner-type}, of dimensions $N_k\to\infty$ along a filter, whose variance matrices $s_k$ are flat with a common constant, \cref{def:flat}, and whose sums of \cref{def:lindeberg-sum} satisfy $L_{H_k}(a)\to0$ for every $a>0$. Let $x_k(i)\in X$ be the type of the index $i$. If the proportion of indices of type $c$ tends to $\pi(\{c\})$ for every $c\in X$ and $\frac1{N_k}\sum_{i,j}\bigl|(s_k)_{ij}-\frac1{N_k}S_{x_k(i)x_k(j)}\bigr|\to0$, then $\int f\,d\mu_{H_k}\to\sum_c\pi(\{c\})\int f\,d\rho_c$ in probability for every bounded continuous $f$, \cref{def:weakly-asymptotic}. Here $\mu_{H_k}$ are the empirical spectral measures of \cref{def:empirical-spectral-measure} and $\sum_c\pi(\{c\})\rho_c$ is the density of states of \cref{def:density-of-states} for $\pi$ and the kernel $S_{cd}\,\pi(\{d\})$. -/)
  (proof := /-- \cref{cor:global-law-probability-limit} and \cref{cor:qve-types-limit}. -/)
  (latexEnv := "corollary")]
theorem weaklyAsymptoticInProb_empiricalSpectralMeasure_types {X : Type w} [Finite X]
    [DecidableEq X] [MeasurableSpace X] [DiscreteMeasurableSpace X] {π : Measure X}
    [IsProbabilityMeasure π] {S : X → X → ℝ} (hS0 : ∀ x y, 0 ≤ S x y)
    (hS1 : ∀ x y, S x y = S y x)
    (h : ∀ k, IsWignerType (H k) (P k)) (hC : ∀ k, IsFlat (varianceMatrix (H k) (P k)) C)
    (hN : Tendsto (fun k ↦ Fintype.card (n k)) l atTop)
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun k ↦ lindebergSum (H k) (P k) a) l (𝓝 0))
    (x : ∀ k, n k → X)
    (hπ : ∀ c, Tendsto (fun k ↦ (#{i | x k i = c} : ℝ) / Fintype.card (n k)) l (𝓝 (π.real {c})))
    (hs : Tendsto (fun k ↦ (Fintype.card (n k) : ℝ)⁻¹ * ∑ i, ∑ j,
      |varianceMatrix (H k) (P k) i j - S (x k i) (x k j) / Fintype.card (n k)|) l (𝓝 0)) :
    WeaklyAsymptoticInProb P l (fun k ω ↦ ((h k).isHermitian ω).empiricalSpectralMeasure)
      fun _ _ ↦ QVE.densityOfStates (QVE.profileKernel π S) 0 π := by
  let _ (k : ι) : MeasurableSpace (n k) := ⊤
  have _ (k : ι) : DiscreteMeasurableSpace (n k) := ⟨fun _ ↦ trivial⟩
  exact weaklyAsymptoticInProb_empiricalSpectralMeasure_of_tendsto h hC hN hL
    (QVE.tendsto_integral_densityOfStates_types hS0 hS1
      (fun k ↦ varianceMatrix_nonneg _ _) (fun k ↦ (h k).varianceMatrix_comm)
      (fun k ↦ (hC k).sum_le) x hπ hs)

end General

section UnitInterval

variable {N : ι → ℕ} {H : ∀ k, Ω k → Matrix (Fin (N k)) (Fin (N k)) ℂ}

/-- **Global law for a profile on the unit interval**, in probability. The variance of the entry
`(i, j)` is about `S (i / N) (j / N) / N`, where `S` is bounded and continuous at almost every point of
the unit square. The points `i / N` may be replaced by any points of the cells
`[i / N, (i + 1) / N]`. -/
@[blueprint "cor:grid-law-probability"
  (title := /-- Global law for a profile on the unit interval, in probability -/)
  (statement := /-- Let $S\colon[0,1]^2\to[0,B]$ be measurable, symmetric and continuous at almost every point. Let $H_k$ be matrices of Wigner type, \cref{def:wigner-type}, of dimensions $N_k\to\infty$ along a filter, whose variance matrices $s_k$ are flat with a common constant, \cref{def:flat}, and whose sums of \cref{def:lindeberg-sum} satisfy $L_{H_k}(a)\to0$ for every $a>0$. Let the matrices be indexed by $0\le i<N_k$, and let $x_{k,i}\in\bigl[\frac i{N_k},\frac{i+1}{N_k}\bigr]$. If $\frac1{N_k}\sum_{i,j}\bigl|(s_k)_{ij}-\frac1{N_k}S(x_{k,i},x_{k,j})\bigr|\to0$, then $\int f\,d\mu_{H_k}\to\int_0^1\int f\,d\rho_x\,dx$ in probability for every bounded continuous $f$, \cref{def:weakly-asymptotic}. Here $\mu_{H_k}$ are the empirical spectral measures of \cref{def:empirical-spectral-measure} and $\int_0^1\rho_x\,dx$ is the density of states of \cref{def:density-of-states} for the kernel $S_{xy}\,dy$ of \cref{def:qve-profile-kernel} and Lebesgue measure. -/)
  (proof := /-- \cref{cor:global-law-probability-limit} and \cref{cor:qve-grid-limit}. -/)
  (latexEnv := "corollary")]
theorem weaklyAsymptoticInProb_empiricalSpectralMeasure_grid
    {S : unitInterval → unitInterval → ℝ} (hS : Measurable (Function.uncurry S))
    (hc : ∀ᵐ p, ContinuousAt (Function.uncurry S) p) (hS0 : ∀ x y, 0 ≤ S x y)
    (hS1 : ∀ x y, S x y = S y x) {B : ℝ} (hB : ∀ x y, S x y ≤ B)
    (h : ∀ k, IsWignerType (H k) (P k)) (hC : ∀ k, IsFlat (varianceMatrix (H k) (P k)) C)
    (hN : Tendsto N l atTop)
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun k ↦ lindebergSum (H k) (P k) a) l (𝓝 0))
    {x : ∀ k, Fin (N k) → unitInterval}
    (hx : ∀ k (i : Fin (N k)), (x k i : ℝ) ∈ Set.Icc ((i : ℕ) / N k : ℝ) (((i : ℕ) + 1) / N k))
    (hs : Tendsto (fun k ↦ (N k : ℝ)⁻¹ * ∑ i, ∑ j,
      |varianceMatrix (H k) (P k) i j - S (x k i) (x k j) / N k|) l (𝓝 0)) :
    WeaklyAsymptoticInProb P l (fun k ω ↦ ((h k).isHermitian ω).empiricalSpectralMeasure)
      fun _ _ ↦ QVE.densityOfStates (QVE.profileKernel volume S) 0 volume :=
  weaklyAsymptoticInProb_empiricalSpectralMeasure_of_tendsto h hC
    (by simpa only [Fintype.card_fin] using hN) hL
    (QVE.tendsto_integral_densityOfStates_grid hS hc hS0 hS1 hB hN
      (fun k ↦ varianceMatrix_nonneg _ _) hx hs)

/-- **Global law for band matrices**, in probability. The entry `(i, j)` has the variance `1 / N` if
`|i - j| < w N`, and vanishes almost surely otherwise. The width of the band is proportional to the
dimension. -/
@[blueprint "cor:band-law-probability"
  (title := /-- Global law for band matrices, in probability -/)
  (statement := /-- Let $w\in\mathbb R$. Let $H_k$ be matrices of Wigner type, \cref{def:wigner-type}, of dimensions $N_k\to\infty$ along a filter, with the variances $\mathbb E|h_{ij}|^2=\frac1{N_k}\mathbf 1(|i-j|<wN_k)$, whose sums of \cref{def:lindeberg-sum} satisfy $L_{H_k}(a)\to0$ for every $a>0$. Then the empirical spectral measures of \cref{def:empirical-spectral-measure} and the density of states of \cref{def:density-of-states} for the kernel $\mathbf 1(|x-y|<w)\,dy$ of \cref{def:qve-profile-kernel} and Lebesgue measure on $[0,1]$ satisfy the relation of \cref{def:weakly-asymptotic}. -/)
  (proof := /-- The variance matrices are flat with the constant $1$, \cref{def:flat}. Use \cref{cor:global-law-probability-limit} and \cref{cor:qve-band-limit}. -/)
  (latexEnv := "corollary")]
theorem weaklyAsymptoticInProb_empiricalSpectralMeasure_band (w : ℝ)
    (h : ∀ k, IsWignerType (H k) (P k)) (hN : Tendsto N l atTop)
    (hs : ∀ k (i j : Fin (N k)), varianceMatrix (H k) (P k) i j =
      if |((i : ℕ) : ℝ) - (j : ℕ)| < w * N k then (N k : ℝ)⁻¹ else 0)
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun k ↦ lindebergSum (H k) (P k) a) l (𝓝 0)) :
    WeaklyAsymptoticInProb P l (fun k ω ↦ ((h k).isHermitian ω).empiricalSpectralMeasure)
      fun _ _ ↦ QVE.densityOfStates (QVE.profileKernel volume fun x y : unitInterval ↦
        if |(x : ℝ) - y| < w then 1 else 0) 0 volume :=
  weaklyAsymptoticInProb_empiricalSpectralMeasure_of_tendsto h (fun k ↦ isFlat_band (hs k))
    (by simpa only [Fintype.card_fin] using hN) hL
    (QVE.tendsto_integral_densityOfStates_band w hN hs)

end UnitInterval

end Varying

section OneSpace

variable {C : ℝ} {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}

section General

variable {n : ℕ → Type u} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)] [∀ k, Nonempty (n k)]
  {H : ∀ k, Ω → Matrix (n k) (n k) ℂ}

/-- **Global law for a continuous profile on a compact space**, almost surely. -/
@[blueprint "thm:profile-law-almost-sure"
  (title := /-- Global law for a continuous profile, almost surely -/)
  (statement := /-- Let $X$ be a compact space with a countable base, $\pi$ a Borel probability measure on $X$ and $S\colon X\times X\to[0,\infty)$ continuous and symmetric. Let $H_k$, $k\in\mathbb N$, be matrices of Wigner type, \cref{def:wigner-type}, on one probability space, whose variance matrices $s_k$ are flat with a common constant, \cref{def:flat}, and whose sums of \cref{def:lindeberg-sum} satisfy $L_{H_k}(a)\to0$ for every $a>0$. Let their dimensions satisfy $\sum_ke^{-cN_k}<\infty$ for every $c>0$. Let $x_k$ map the indices of $H_k$ to $X$ such that $\frac1{N_k}\sum_if(x_k(i))\to\int f\,d\pi$ for all continuous $f\colon X\to\mathbb R$ and $\frac1{N_k}\sum_{i,j}\bigl|(s_k)_{ij}-\frac1{N_k}S(x_k(i),x_k(j))\bigr|\to0$. Then almost surely the empirical spectral measures of \cref{def:empirical-spectral-measure} converge weakly to the density of states of \cref{def:density-of-states} for $\pi$ and the kernel $S_{xy}\,\pi(dy)$ of \cref{def:qve-profile-kernel}. -/)
  (proof := /-- \cref{cor:global-law-almost-sure-limit} and \cref{thm:qve-profile-limit}. -/)
  (latexEnv := "theorem")]
theorem ae_tendsto_integral_empiricalSpectralMeasure_profile {X : Type w}
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ}
    (hS : Continuous (Function.uncurry S)) (hS0 : ∀ x y, 0 ≤ S x y) (hS1 : ∀ x y, S x y = S y x)
    (h : ∀ k, IsWignerType (H k) P) (hC : ∀ k, IsFlat (varianceMatrix (H k) P) C)
    (hN : ∀ c : ℝ, 0 < c → Summable fun k ↦ Real.exp (-(c * Fintype.card (n k))))
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun k ↦ lindebergSum (H k) P a) atTop (𝓝 0))
    (x : ∀ k, n k → X)
    (hπ : ∀ f : C(X, ℝ), Tendsto (fun k ↦ (Fintype.card (n k) : ℝ)⁻¹ * ∑ i, f (x k i)) atTop
      (𝓝 (∫ t, f t ∂π)))
    (hs : Tendsto (fun k ↦ (Fintype.card (n k) : ℝ)⁻¹ * ∑ i, ∑ j,
      |varianceMatrix (H k) P i j - S (x k i) (x k j) / Fintype.card (n k)|) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ f : ℝ →ᵇ ℝ, Tendsto (fun k ↦
      ∫ t, f t ∂((h k).isHermitian ω).empiricalSpectralMeasure) atTop
        (𝓝 (∫ t, f t ∂QVE.densityOfStates (QVE.profileKernel π S) 0 π)) := by
  let _ (k : ℕ) : MeasurableSpace (n k) := ⊤
  have _ (k : ℕ) : DiscreteMeasurableSpace (n k) := ⟨fun _ ↦ trivial⟩
  exact ae_tendsto_integral_empiricalSpectralMeasure_of_tendsto h hC hN hL
    (QVE.tendsto_integral_densityOfStates_profile hS hS0 hS1
      (fun k ↦ varianceMatrix_nonneg _ _) (fun k ↦ (h k).varianceMatrix_comm)
      (fun k ↦ (hC k).sum_le) x hπ hs)

/-- **Global law for finitely many types**, almost surely. -/
@[blueprint "cor:types-law-almost-sure"
  (title := /-- Global law for finitely many types, almost surely -/)
  (statement := /-- Let $X$ be a finite set, $\pi$ a probability measure on $X$ and $S$ a symmetric matrix with non-negative entries, indexed by $X$. Let $H_k$, $k\in\mathbb N$, be matrices of Wigner type, \cref{def:wigner-type}, on one probability space, whose variance matrices $s_k$ are flat with a common constant, \cref{def:flat}, and whose sums of \cref{def:lindeberg-sum} satisfy $L_{H_k}(a)\to0$ for every $a>0$. Let their dimensions satisfy $\sum_ke^{-cN_k}<\infty$ for every $c>0$. Let $x_k(i)\in X$ be the type of the index $i$. If the proportion of indices of type $c$ tends to $\pi(\{c\})$ for every $c\in X$ and $\frac1{N_k}\sum_{i,j}\bigl|(s_k)_{ij}-\frac1{N_k}S_{x_k(i)x_k(j)}\bigr|\to0$, then almost surely the empirical spectral measures of \cref{def:empirical-spectral-measure} converge weakly to the density of states of \cref{def:density-of-states} for $\pi$ and the kernel $S_{cd}\,\pi(\{d\})$. -/)
  (proof := /-- \cref{cor:global-law-almost-sure-limit} and \cref{cor:qve-types-limit}. -/)
  (latexEnv := "corollary")]
theorem ae_tendsto_integral_empiricalSpectralMeasure_types {X : Type w} [Finite X]
    [DecidableEq X] [MeasurableSpace X] [DiscreteMeasurableSpace X] {π : Measure X}
    [IsProbabilityMeasure π] {S : X → X → ℝ} (hS0 : ∀ x y, 0 ≤ S x y)
    (hS1 : ∀ x y, S x y = S y x)
    (h : ∀ k, IsWignerType (H k) P) (hC : ∀ k, IsFlat (varianceMatrix (H k) P) C)
    (hN : ∀ c : ℝ, 0 < c → Summable fun k ↦ Real.exp (-(c * Fintype.card (n k))))
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun k ↦ lindebergSum (H k) P a) atTop (𝓝 0))
    (x : ∀ k, n k → X)
    (hπ : ∀ c, Tendsto (fun k ↦ (#{i | x k i = c} : ℝ) / Fintype.card (n k)) atTop
      (𝓝 (π.real {c})))
    (hs : Tendsto (fun k ↦ (Fintype.card (n k) : ℝ)⁻¹ * ∑ i, ∑ j,
      |varianceMatrix (H k) P i j - S (x k i) (x k j) / Fintype.card (n k)|) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ f : ℝ →ᵇ ℝ, Tendsto (fun k ↦
      ∫ t, f t ∂((h k).isHermitian ω).empiricalSpectralMeasure) atTop
        (𝓝 (∫ t, f t ∂QVE.densityOfStates (QVE.profileKernel π S) 0 π)) := by
  let _ (k : ℕ) : MeasurableSpace (n k) := ⊤
  have _ (k : ℕ) : DiscreteMeasurableSpace (n k) := ⟨fun _ ↦ trivial⟩
  exact ae_tendsto_integral_empiricalSpectralMeasure_of_tendsto h hC hN hL
    (QVE.tendsto_integral_densityOfStates_types hS0 hS1
      (fun k ↦ varianceMatrix_nonneg _ _) (fun k ↦ (h k).varianceMatrix_comm)
      (fun k ↦ (hC k).sum_le) x hπ hs)

end General

section UnitInterval

variable {N : ℕ → ℕ} [∀ k, NeZero (N k)] {H : ∀ k, Ω → Matrix (Fin (N k)) (Fin (N k)) ℂ}

/-- **Global law for a profile on the unit interval**, almost surely. -/
@[blueprint "cor:grid-law-almost-sure"
  (title := /-- Global law for a profile on the unit interval, almost surely -/)
  (statement := /-- Let $S\colon[0,1]^2\to[0,B]$ be measurable, symmetric and continuous at almost every point. Let $H_k$, $k\in\mathbb N$, be matrices of Wigner type, \cref{def:wigner-type}, on one probability space, whose variance matrices $s_k$ are flat with a common constant, \cref{def:flat}, and whose sums of \cref{def:lindeberg-sum} satisfy $L_{H_k}(a)\to0$ for every $a>0$. Let their dimensions satisfy $\sum_ke^{-cN_k}<\infty$ for every $c>0$. Let the matrices be indexed by $0\le i<N_k$, and let $x_{k,i}\in\bigl[\frac i{N_k},\frac{i+1}{N_k}\bigr]$. If $\frac1{N_k}\sum_{i,j}\bigl|(s_k)_{ij}-\frac1{N_k}S(x_{k,i},x_{k,j})\bigr|\to0$, then almost surely the empirical spectral measures of \cref{def:empirical-spectral-measure} converge weakly to the density of states of \cref{def:density-of-states} for the kernel $S_{xy}\,dy$ of \cref{def:qve-profile-kernel} and Lebesgue measure. -/)
  (proof := /-- The dimensions tend to infinity by \cref{lem:dimensions-tend}. Use \cref{cor:global-law-almost-sure-limit} and \cref{cor:qve-grid-limit}. -/)
  (latexEnv := "corollary")]
theorem ae_tendsto_integral_empiricalSpectralMeasure_grid
    {S : unitInterval → unitInterval → ℝ} (hS : Measurable (Function.uncurry S))
    (hc : ∀ᵐ p, ContinuousAt (Function.uncurry S) p) (hS0 : ∀ x y, 0 ≤ S x y)
    (hS1 : ∀ x y, S x y = S y x) {B : ℝ} (hB : ∀ x y, S x y ≤ B)
    (h : ∀ k, IsWignerType (H k) P) (hC : ∀ k, IsFlat (varianceMatrix (H k) P) C)
    (hN : ∀ c : ℝ, 0 < c → Summable fun k ↦ Real.exp (-(c * N k)))
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun k ↦ lindebergSum (H k) P a) atTop (𝓝 0))
    {x : ∀ k, Fin (N k) → unitInterval}
    (hx : ∀ k (i : Fin (N k)), (x k i : ℝ) ∈ Set.Icc ((i : ℕ) / N k : ℝ) (((i : ℕ) + 1) / N k))
    (hs : Tendsto (fun k ↦ (N k : ℝ)⁻¹ * ∑ i, ∑ j,
      |varianceMatrix (H k) P i j - S (x k i) (x k j) / N k|) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ f : ℝ →ᵇ ℝ, Tendsto (fun k ↦
      ∫ t, f t ∂((h k).isHermitian ω).empiricalSpectralMeasure) atTop
        (𝓝 (∫ t, f t ∂QVE.densityOfStates (QVE.profileKernel volume S) 0 volume)) :=
  ae_tendsto_integral_empiricalSpectralMeasure_of_tendsto h hC
    (by simpa only [Fintype.card_fin] using hN) hL
    (QVE.tendsto_integral_densityOfStates_grid hS hc hS0 hS1 hB (tendsto_atTop_of_summable_exp hN)
      (fun k ↦ varianceMatrix_nonneg _ _) hx hs)

/-- **Global law for band matrices**, almost surely. -/
@[blueprint "cor:band-law-almost-sure"
  (title := /-- Global law for band matrices, almost surely -/)
  (statement := /-- Let $w\in\mathbb R$. Let $H_k$, $k\in\mathbb N$, be matrices of Wigner type, \cref{def:wigner-type}, on one probability space, with the variances $\mathbb E|h_{ij}|^2=\frac1{N_k}\mathbf 1(|i-j|<wN_k)$, whose sums of \cref{def:lindeberg-sum} satisfy $L_{H_k}(a)\to0$ for every $a>0$. Let their dimensions satisfy $\sum_ke^{-cN_k}<\infty$ for every $c>0$. Then almost surely the empirical spectral measures of \cref{def:empirical-spectral-measure} converge weakly to the density of states of \cref{def:density-of-states} for the kernel $\mathbf 1(|x-y|<w)\,dy$ of \cref{def:qve-profile-kernel} and Lebesgue measure on $[0,1]$. -/)
  (proof := /-- The variance matrices are flat with the constant $1$, \cref{def:flat}, and the dimensions tend to infinity by \cref{lem:dimensions-tend}. Use \cref{cor:global-law-almost-sure-limit} and \cref{cor:qve-band-limit}. -/)
  (latexEnv := "corollary")]
theorem ae_tendsto_integral_empiricalSpectralMeasure_band (w : ℝ)
    (h : ∀ k, IsWignerType (H k) P)
    (hN : ∀ c : ℝ, 0 < c → Summable fun k ↦ Real.exp (-(c * N k)))
    (hs : ∀ k (i j : Fin (N k)), varianceMatrix (H k) P i j =
      if |((i : ℕ) : ℝ) - (j : ℕ)| < w * N k then (N k : ℝ)⁻¹ else 0)
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun k ↦ lindebergSum (H k) P a) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ f : ℝ →ᵇ ℝ, Tendsto (fun k ↦
      ∫ t, f t ∂((h k).isHermitian ω).empiricalSpectralMeasure) atTop
        (𝓝 (∫ t, f t ∂QVE.densityOfStates (QVE.profileKernel volume fun x y : unitInterval ↦
          if |(x : ℝ) - y| < w then 1 else 0) 0 volume)) :=
  ae_tendsto_integral_empiricalSpectralMeasure_of_tendsto h (fun k ↦ isFlat_band (hs k))
    (by simpa only [Fintype.card_fin] using hN) hL
    (QVE.tendsto_integral_densityOfStates_band w (tendsto_atTop_of_summable_exp hN) hs)

end UnitInterval

end OneSpace

end RandomMatrix

end

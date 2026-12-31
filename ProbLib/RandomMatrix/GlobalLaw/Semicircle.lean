/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Semicircle
public import ProbLib.RandomMatrix.GlobalLaw.EmpiricalLaw

import Architect
import ProbLib.QVE.Comparison

/-!
# The semicircle law

If the row sums of the variance matrix are close to one on average, the empirical spectral measure
of a Wigner-type matrix converges to the semicircle distribution, which has the density
`√(4 - x ^ 2) / (2 π)` on `[-2, 2]`. The variances themselves may be very different from each other,
and some may vanish. The hypotheses on the matrices are those of the global law: flatness and
Lindeberg's condition. Relative moment bounds imply the latter by
`RandomMatrix.tendsto_lindebergSum_of_hasRelativeMomentBounds`.

## Main statements

* `RandomMatrix.weaklyAsymptoticInProb_empiricalSpectralMeasure_semicircle`: the semicircle law in
  probability.
* `RandomMatrix.ae_tendsto_integral_empiricalSpectralMeasure_semicircle`: the almost sure semicircle
  law.

## Tags

semicircle law, Wigner matrix, global law
-/

public section

open Filter MeasureTheory ProbabilityTheory
open Matrix (IsFlat)
open scoped BoundedContinuousFunction ENNReal Topology

namespace RandomMatrix

universe u v

section Varying

variable {ι : Type*} {l : Filter ι} {n : ι → Type u} [∀ k, Fintype (n k)]
  [∀ k, DecidableEq (n k)] [∀ k, Nonempty (n k)] {C : ℝ} {Ω : ι → Type v}
  [∀ k, MeasurableSpace (Ω k)] {H : ∀ k, Ω k → Matrix (n k) (n k) ℂ} {P : ∀ k, Measure (Ω k)}

/-- **The semicircle law in probability**, for matrices of Wigner type with flat variance matrices
whose row sums tend to one on average, under Lindeberg's condition. -/
@[blueprint "thm:semicircle-law-probability"
  (title := /-- Semicircle law in probability -/)
  (statement := /-- Let $H_k$ be matrices of Wigner type, \cref{def:wigner-type}, of dimensions $N_k\to\infty$ along a filter, whose variance matrices $s_k$ are flat with a common constant, \cref{def:flat}. Suppose that $\frac1{N_k}\sum_i\bigl|\sum_j(s_k)_{ij}-1\bigr|\to0$ and that the sums of \cref{def:lindeberg-sum} satisfy $L_{H_k}(a)\to0$ for every $a>0$. Then $\mu_{H_k}$ and the semicircle distribution satisfy the relation of \cref{def:weakly-asymptotic}: for every bounded continuous $f\colon\mathbb R\to\mathbb R$ the integrals $\int f\,d\mu_{H_k}$ against the empirical spectral measures, \cref{def:empirical-spectral-measure}, converge in probability to $\frac1{2\pi}\int_{-2}^2f(x)\sqrt{4-x^2}\,dx$, the integral against the semicircle distribution of \cref{def:semicircle}. -/)
  (proof := /-- \cref{cor:global-law-probability-limit} and \cref{cor:qve-matrix-semicircle-limit}. -/)
  (latexEnv := "theorem")]
theorem weaklyAsymptoticInProb_empiricalSpectralMeasure_semicircle
    (h : ∀ k, IsWignerType (H k) (P k)) (hC : ∀ k, IsFlat (varianceMatrix (H k) (P k)) C)
    (hN : Tendsto (fun k ↦ Fintype.card (n k)) l atTop)
    (h1 : Tendsto (fun k ↦ (Fintype.card (n k) : ℝ)⁻¹ *
      ∑ i, |∑ j, varianceMatrix (H k) (P k) i j - 1|) l (𝓝 0))
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun k ↦ lindebergSum (H k) (P k) a) l (𝓝 0)) :
    WeaklyAsymptoticInProb P l (fun k ω ↦ ((h k).isHermitian ω).empiricalSpectralMeasure)
      fun _ _ ↦ semicircle 0 1 := by
  let _ (k : ι) : MeasurableSpace (n k) := ⊤
  have _ (k : ι) : DiscreteMeasurableSpace (n k) := ⟨fun _ ↦ trivial⟩
  exact weaklyAsymptoticInProb_empiricalSpectralMeasure_of_tendsto h hC hN hL
    (QVE.tendsto_integral_densityOfStates_toKernel_semicircle (fun k ↦ varianceMatrix_nonneg _ _)
      (fun k ↦ (h k).varianceMatrix_comm) (fun k ↦ (hC k).sum_le) h1)

end Varying

section OneSpace

variable {n : ℕ → Type u} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)] [∀ k, Nonempty (n k)]
  {C : ℝ} {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {H : ∀ k, Ω → Matrix (n k) (n k) ℂ}

/-- **The almost sure semicircle law.** On one event of full probability the integrals of all bounded
continuous functions against the empirical spectral measures converge to those against the
semicircle distribution. Matrices of different dimensions may depend on each other in an arbitrary
way. The hypothesis `hS` on the dimensions holds if no dimension occurs twice, or if a power of the
inverse dimensions is summable. -/
@[blueprint "thm:semicircle-law-almost-sure"
  (title := /-- Almost sure semicircle law -/)
  (statement := /-- Let $H_k$, $k\in\mathbb N$, be matrices of Wigner type, \cref{def:wigner-type}, on one probability space, whose variance matrices $s_k$ are flat with a common constant, \cref{def:flat}. Let their dimensions satisfy $\sum_ke^{-cN_k}<\infty$ for every $c>0$, let $\frac1{N_k}\sum_i\bigl|\sum_j(s_k)_{ij}-1\bigr|\to0$, and let the sums of \cref{def:lindeberg-sum} satisfy $L_{H_k}(a)\to0$ for every $a>0$. Then almost surely the empirical spectral measures, \cref{def:empirical-spectral-measure}, converge weakly to the semicircle distribution of \cref{def:semicircle}. -/)
  (proof := /-- \cref{cor:global-law-almost-sure-limit} and \cref{cor:qve-matrix-semicircle-limit}. -/)
  (latexEnv := "theorem")]
theorem ae_tendsto_integral_empiricalSpectralMeasure_semicircle (h : ∀ k, IsWignerType (H k) P)
    (hC : ∀ k, IsFlat (varianceMatrix (H k) P) C)
    (hS : ∀ c : ℝ, 0 < c → Summable fun k ↦ Real.exp (-(c * Fintype.card (n k))))
    (h1 : Tendsto (fun k ↦ (Fintype.card (n k) : ℝ)⁻¹ *
      ∑ i, |∑ j, varianceMatrix (H k) P i j - 1|) atTop (𝓝 0))
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun k ↦ lindebergSum (H k) P a) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ f : ℝ →ᵇ ℝ, Tendsto (fun k ↦
      ∫ x, f x ∂((h k).isHermitian ω).empiricalSpectralMeasure) atTop
        (𝓝 (∫ x, f x ∂semicircle 0 1)) := by
  let _ (k : ℕ) : MeasurableSpace (n k) := ⊤
  have _ (k : ℕ) : DiscreteMeasurableSpace (n k) := ⟨fun _ ↦ trivial⟩
  exact ae_tendsto_integral_empiricalSpectralMeasure_of_tendsto h hC hS hL
    (QVE.tendsto_integral_densityOfStates_toKernel_semicircle (fun k ↦ varianceMatrix_nonneg _ _)
      (fun k ↦ (h k).varianceMatrix_comm) (fun k ↦ (hC k).sum_le) h1)

end OneSpace

end RandomMatrix

end

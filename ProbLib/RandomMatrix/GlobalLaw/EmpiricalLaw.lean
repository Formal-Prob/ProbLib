/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.UniformOn
public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.Probability.WeaklyAsymptotic.Stieltjes
public import ProbLib.QVE.Measure
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.Model.Lindeberg
public import ProbLib.RandomMatrix.Model.WignerType
public import ProbLib.RandomMatrix.Spectral.EmpiricalMeasure

import Architect
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import ProbLib.Analysis.Stieltjes.Convergence
import ProbLib.QVE.Comparison
import ProbLib.RandomMatrix.GlobalLaw.TraceComparison
import ProbLib.RandomMatrix.GlobalLaw.TraceConcentration
import ProbLib.RandomMatrix.Model.MomentBounds

/-!
# The global law for Wigner-type matrices

Consider matrices of Wigner type whose dimensions tend to infinity, whose variance matrices are flat
with a common constant, and which satisfy Lindeberg's condition. The empirical spectral measure is
asymptotic to the self-consistent density of states, the averaged measure of the quadratic vector
equation for the variance matrix of the same matrix. This is a comparison with a deterministic
measure that may change with the dimension. The variance matrices need not converge.

## Main statements

* `RandomMatrix.weaklyAsymptoticInProb_empiricalSpectralMeasure`: the law in
  probability, along an arbitrary filter, with a probability space for every matrix.
* `RandomMatrix.ae_tendsto_integral_empiricalSpectralMeasure_sub`: the almost sure law for matrices
  on one probability space, if `∑ exp (-c N) < ∞` for every `c > 0`.
* `RandomMatrix.summable_exp_neg_mul_of_tendsto_div_log`,
  `RandomMatrix.summable_exp_neg_mul_of_injective`: this holds if `N k / log k → ∞`, and if no
  dimension occurs twice.
* `RandomMatrix.weaklyAsymptoticInProb_empiricalSpectralMeasure_of_tendsto`,
  `RandomMatrix.ae_tendsto_integral_empiricalSpectralMeasure_of_tendsto`: the case that the
  densities of states converge.
* `RandomMatrix.tendsto_lindebergSum_of_eLpNorm_four_le`: Lindeberg's condition for entries with
  fourth moments.

## Tags

random matrix, global law, empirical spectral measure, quadratic vector equation, Lindeberg condition
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open Matrix (IsFlat)
open scoped BoundedContinuousFunction ENNReal

namespace RandomMatrix

universe u v

section AlongFilter

variable {ι : Type*} {l : Filter ι} {n : ι → Type u} [∀ k, Fintype (n k)] {C : ℝ}

/-- **Fourth moments imply Lindeberg's condition.** -/
@[blueprint "lem:lindeberg-condition-fourth-moment"
  (title := /-- Lindeberg's condition from fourth moments -/)
  (statement := /-- Let $H_k$ be random matrices with measurable entries, of dimensions $N_k\to\infty$, such that $\|h_{ij}\|_4\le B/\sqrt{N_k}$ for all $k,i,j$ with one constant $B\ge0$. Then the sums of \cref{def:lindeberg-sum} satisfy $L_{H_k}(a)\to0$ for every $a>0$. -/)
  (proof := /-- \cref{lem:lindeberg-fourth-moment}. -/)
  (latexEnv := "lemma")]
theorem tendsto_lindebergSum_of_eLpNorm_four_le {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {H : ∀ k, Ω k → Matrix (n k) (n k) ℂ} {P : ∀ k, Measure (Ω k)}
    (hm : ∀ k i j, Measurable fun ω ↦ H k ω i j)
    (hN : Tendsto (fun k ↦ Fintype.card (n k)) l atTop) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ k i j, eLpNorm (fun ω ↦ H k ω i j) 4 (P k) ≤
      ENNReal.ofReal (B / √(Fintype.card (n k)))) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k ↦ lindebergSum (H k) (P k) a) l (𝓝 0) := by
  refine squeeze_zero (fun k ↦ lindebergSum_nonneg _ _ _)
    (fun k ↦ lindebergSum_le_of_eLpNorm_four_le (hm k) hB0 (hB k) ha) ?_
  exact ((tendsto_natCast_atTop_atTop.comp hN).atTop_mul_const (by positivity)).const_div_atTop _

/-- **Relative moment bounds imply Lindeberg's condition** for flat variance matrices. Only the
constant for the fourth moment matters. -/
@[blueprint "lem:lindeberg-condition-relative"
  (title := /-- Lindeberg's condition from relative moment bounds -/)
  (statement := /-- Let $H_k$ be matrices of Wigner type, \cref{def:wigner-type}, of dimensions $N_k\to\infty$, whose variance matrices are flat with a common constant, \cref{def:flat}, and which satisfy the moment bounds of \cref{def:relative-moment-bounds} with common constants. Then the sums of \cref{def:lindeberg-sum} satisfy $L_{H_k}(a)\to0$ for every $a>0$. -/)
  (proof := /-- The norms of the entries in $L^4$ are at most a constant times $N_k^{-1/2}$. Use \cref{lem:lindeberg-condition-fourth-moment}. -/)
  (latexEnv := "lemma")]
theorem tendsto_lindebergSum_of_hasRelativeMomentBounds {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] {H : ∀ k, Ω k → Matrix (n k) (n k) ℂ} {P : ∀ k, Measure (Ω k)}
    (h : ∀ k, IsWignerType (H k) (P k)) (hC : ∀ k, IsFlat (varianceMatrix (H k) (P k)) C)
    {μ : ℕ → ℝ} (hμ : ∀ k, HasRelativeMomentBounds (H k) (P k) μ)
    (hN : Tendsto (fun k ↦ Fintype.card (n k)) l atTop) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k ↦ lindebergSum (H k) (P k) a) l (𝓝 0) := by
  refine tendsto_lindebergSum_of_eLpNorm_four_le (fun k ↦ (h k).measurable) hN
    (B := (|μ 4| + 1) * √C) (by positivity) (fun k i j ↦ ?_) ha
  have h1 := (hμ k).eLpNorm_le_of_isFlat (hC k) (h k).measurable four_ne_zero i j
  rw [Real.sqrt_div' _ (Nat.cast_nonneg _), ← mul_div_assoc] at h1
  exact_mod_cast h1

variable [∀ k, MeasurableSpace (n k)] [∀ k, DiscreteMeasurableSpace (n k)]

variable [∀ k, DecidableEq (n k)] [∀ k, Nonempty (n k)]

section Varying

variable {Ω : ι → Type v} [∀ k, MeasurableSpace (Ω k)] {H : ∀ k, Ω k → Matrix (n k) (n k) ℂ}
  {P : ∀ k, Measure (Ω k)}

/-- **The global law for Stieltjes transforms, in mean.** -/
@[blueprint "thm:global-law-transform"
  (title := /-- Global law for Stieltjes transforms -/)
  (statement := /-- Let $H_k$ be matrices of Wigner type, \cref{def:wigner-type}, of dimensions $N_k\to\infty$ along a filter, whose variance matrices are flat with a common constant, \cref{def:flat}. Suppose that the sums of \cref{def:lindeberg-sum} satisfy $L_{H_k}(a)\to0$ for every $a>0$. Then for every $z$ in the upper half-plane the Stieltjes transforms of the empirical spectral measure $\mu_{H_k}$ and of the density of states $\bar\rho_{H_k}$, \cref{def:matrix-density-of-states}, without shift, for the variance matrix of $H_k$ and the uniform probability measure satisfy $\mathbb E\,|m_{\mu_{H_k}}(z)-m_{\bar\rho_{H_k}}(z)|\to0$. -/)
  (proof := /-- In \cref{thm:trace-comparison} choose first $\varepsilon$ small, then $a$ small in terms of $K$, and then $k$ large. -/)
  (latexEnv := "theorem")]
theorem tendsto_integral_norm_resolventTransform_empiricalSpectralMeasure_sub
    (h : ∀ k, IsWignerType (H k) (P k)) (hC : ∀ k, IsFlat (varianceMatrix (H k) (P k)) C)
    (hN : Tendsto (fun k ↦ Fintype.card (n k)) l atTop)
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun k ↦ lindebergSum (H k) (P k) a) l (𝓝 0)) {z : ℂ}
    (hz : 0 < z.im) :
    Tendsto (fun k ↦ ∫ ω, ‖resolventTransform ((h k).isHermitian ω).empiricalSpectralMeasure z -
      resolventTransform (densityOfStates (varianceMatrix (H k) (P k))) z‖ ∂P k) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK0, hK⟩ := exists_forall_integral_norm_resolventTransform_sub_le.{u, v} C hz
    (ε := ε / 2) (by positivity)
  have ha : 0 < ε / (4 * K) := by positivity
  have h1 : Tendsto (fun k ↦ (√(Fintype.card (n k) : ℝ))⁻¹ +
      lindebergSum (H k) (P k) (ε / (4 * K))) l (𝓝 (0 + 0)) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)).inv_tendsto_atTop.add
      (hL _ ha)
  rw [add_zero] at h1
  filter_upwards [h1.eventually_lt_const ha] with k hk
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun ω ↦ norm_nonneg _)]
  refine (hK _ _ (H k) (P k) (h k) (hC k) z le_rfl _ ha.le).trans_lt ?_
  have h2 := mul_lt_mul_of_pos_left hk hK0
  have h3 : K * (ε / (4 * K)) = ε / 4 := by field_simp
  linarith

/-- **The global law for Stieltjes transforms, in probability.** -/
@[blueprint "cor:global-law-transform-probability"
  (title := /-- Global law for Stieltjes transforms, in probability -/)
  (statement := /-- In the setting of \cref{thm:global-law-transform}, $m_{\mu_{H_k}}(z)-m_{\bar\rho_{H_k}}(z)\to0$ in probability, \cref{def:vanish-in-prob}, for every $z$ in the upper half-plane. -/)
  (proof := /-- Convergence in $L^1$ is sufficient by \cref{lem:vanish-lp}. The transforms are integrable by \cref{lem:empirical-transform-integrable}. -/)
  (latexEnv := "corollary")]
theorem vanishInProb_resolventTransform_empiricalSpectralMeasure_sub
    (h : ∀ k, IsWignerType (H k) (P k)) (hC : ∀ k, IsFlat (varianceMatrix (H k) (P k)) C)
    (hN : Tendsto (fun k ↦ Fintype.card (n k)) l atTop)
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun k ↦ lindebergSum (H k) (P k) a) l (𝓝 0)) {z : ℂ}
    (hz : 0 < z.im) :
    VanishInProb P l fun k ω ↦
      resolventTransform ((h k).isHermitian ω).empiricalSpectralMeasure z - resolventTransform
        (densityOfStates (varianceMatrix (H k) (P k))) z := by
  have hP (k : ι) : IsProbabilityMeasure (P k) := (h k).isProbabilityMeasure
  have h1 := ENNReal.tendsto_ofReal
    (tendsto_integral_norm_resolventTransform_empiricalSpectralMeasure_sub h hC hN hL hz)
  rw [ENNReal.ofReal_zero] at h1
  refine .of_eLpNorm one_ne_zero ENNReal.one_ne_top (h1.congr fun k ↦ ?_)
  have h2 := ((h k).integrable_resolventTransform_empiricalSpectralMeasure hz.ne').sub
    (integrable_const (resolventTransform (densityOfStates (varianceMatrix (H k) (P k))) z))
  exact (ofReal_integral_norm_eq_lintegral_eNorm h2).trans
    (eLpNorm_one_eq_lintegral_eNorm h2.aestronglyMeasurable).symm

omit [∀ k, Nonempty (n k)] in
/-- **The global law in probability.** For matrices of Wigner type with uniformly flat variance
matrices that satisfy Lindeberg's condition, the empirical spectral measure and the self-consistent
density of states are weakly asymptotic in probability. The matrices may live on different
probability spaces. Their dimensions may vanish initially and their variance matrices need not converge. -/
@[blueprint "thm:global-law-probability"
  (title := /-- Global law in probability -/)
  (statement := /-- Let $H_k$ be matrices of Wigner type, \cref{def:wigner-type}, of dimensions $N_k\to\infty$ along a filter, whose variance matrices are flat with a common constant, \cref{def:flat}. Suppose that the sums of \cref{def:lindeberg-sum} satisfy $L_{H_k}(a)\to0$ for every $a>0$. Then the empirical spectral measures $\mu_{H_k}$, \cref{def:empirical-spectral-measure}, and the densities of states $\bar\rho_{H_k}$, \cref{def:matrix-density-of-states}, without shift, for the variance matrices of $H_k$ and the uniform probability measures, are weakly asymptotic in probability, \cref{def:weakly-asymptotic}: $\int f\,d\mu_{H_k}-\int f\,d\bar\rho_{H_k}\to0$ in probability for every bounded continuous $f\colon\mathbb R\to\mathbb R$. -/)
  (proof := /-- Restrict to the eventual set $N_k>0$. The measures $\bar\rho_{H_k}$ are tight, \cref{lem:density-of-states-tight}. By \cref{cor:global-law-transform-probability} the Stieltjes transforms are asymptotic in probability. Apply \cref{thm:random-measure-probability} on the upper half-plane, with the accumulation point of \cref{lem:upper-half-plane-accumulation}. -/)
  (latexEnv := "theorem")]
theorem weaklyAsymptoticInProb_empiricalSpectralMeasure
    (h : ∀ k, IsWignerType (H k) (P k)) (hC : ∀ k, IsFlat (varianceMatrix (H k) (P k)) C)
    (hN : Tendsto (fun k ↦ Fintype.card (n k)) l atTop)
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun k ↦ lindebergSum (H k) (P k) a) l (𝓝 0)) :
    WeaklyAsymptoticInProb P l (fun k ω ↦ ((h k).isHermitian ω).empiricalSpectralMeasure)
      fun k _ ↦ densityOfStates (varianceMatrix (H k) (P k)) := by
  let J := {k // Nonempty (n k)}
  have (j : J) : Nonempty (n j.val) := j.property
  have hJ : Set.range (Subtype.val : J → ι) ∈ l := by
    filter_upwards [hN.eventually_gt_atTop 0] with k hk
    exact ⟨⟨k, Fintype.card_pos_iff.mp hk⟩, rfl⟩
  intro f ε hε
  apply (tendsto_comap'_iff hJ).mp
  refine weaklyAsymptoticInProb_of_resolventTransform
    (P := fun j : J ↦ P j.val) (l := comap Subtype.val l)
    (ρ := fun j ω ↦ ((h j.val).isHermitian ω).empiricalSpectralMeasure)
    (ν := fun j ↦ densityOfStates (varianceMatrix (H j.val) (P j.val)))
    (QVE.isTightMeasureSet_range_densityOfStates_toKernel (fun j ↦ varianceMatrix_nonneg _ _)
      fun j ↦ (hC j.val).sum_le) (by simp) Complex.accPt_I_setOf_im_pos ?_ f ε hε
  exact fun _ hz ↦ vanishInProb_resolventTransform_empiricalSpectralMeasure_sub
    (n := fun j : J ↦ n j.val) (H := fun j ↦ H j.val) (P := fun j ↦ P j.val)
    (fun j ↦ h j.val) (fun j ↦ hC j.val) ((tendsto_comap'_iff hJ).mpr hN)
    (fun a ha ↦ (tendsto_comap'_iff hJ).mpr (hL a ha)) hz

omit [∀ k, Nonempty (n k)] in
/-- **The global law in probability with a limit.** If the densities of states converge weakly to
`ν`, then the empirical spectral measures converge weakly to `ν`, in probability. -/
@[blueprint "cor:global-law-probability-limit"
  (title := /-- Global law in probability with a limit -/)
  (statement := /-- In the setting of \cref{thm:global-law-probability} suppose that $\int f\,d\bar\rho_{H_k}\to\int f\,d\nu$ for a measure $\nu$ and all bounded continuous $f$. Then $\int f\,d\mu_{H_k}\to\int f\,d\nu$ in probability for every bounded continuous $f$, that is, $\mu_{H_k}$ and $\nu$ satisfy the relation of \cref{def:weakly-asymptotic}. -/)
  (proof := /-- \cref{thm:global-law-probability}, \cref{lem:weakly-asymptotic-trans} and \cref{lem:weakly-asymptotic-deterministic}. -/)
  (latexEnv := "corollary")]
theorem weaklyAsymptoticInProb_empiricalSpectralMeasure_of_tendsto
    (h : ∀ k, IsWignerType (H k) (P k)) (hC : ∀ k, IsFlat (varianceMatrix (H k) (P k)) C)
    (hN : Tendsto (fun k ↦ Fintype.card (n k)) l atTop)
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun k ↦ lindebergSum (H k) (P k) a) l (𝓝 0)) {ν : Measure ℝ}
    (hν : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun k ↦ ∫ x, f x ∂densityOfStates (varianceMatrix (H k) (P k))) l
      (𝓝 (∫ x, f x ∂ν))) :
    WeaklyAsymptoticInProb P l (fun k ω ↦ ((h k).isHermitian ω).empiricalSpectralMeasure)
      fun _ _ ↦ ν := by
  have hP (k : ι) : IsProbabilityMeasure (P k) := (h k).isProbabilityMeasure
  exact (weaklyAsymptoticInProb_empiricalSpectralMeasure h hC hN hL).trans
    (weaklyAsymptoticInProb_const_iff.2 fun f ↦ tendsto_sub_nhds_zero_iff.2 (hν f))

end Varying

end AlongFilter

section OneSpace

/-- The hypothesis on the dimensions in the almost sure global law implies that they tend to
infinity. -/
@[blueprint "lem:dimensions-tend"
  (title := /-- The dimensions tend to infinity -/)
  (statement := /-- Let $N_k$, $k\in\mathbb N$, be non-negative integers with $\sum_ke^{-cN_k}<\infty$ for every $c>0$. Then $N_k\to\infty$. -/)
  (proof := /-- The terms of the series with $c=1$ tend to zero. -/)
  (latexEnv := "lemma")]
theorem tendsto_atTop_of_summable_exp {N : ℕ → ℕ}
    (hN : ∀ c : ℝ, 0 < c → Summable fun k ↦ Real.exp (-(c * N k))) : Tendsto N atTop atTop := by
  have h1 := (hN 1 one_pos).tendsto_atTop_zero
  simp only [one_mul, Real.tendsto_exp_comp_nhds_zero, tendsto_neg_atBot_iff] at h1
  exact tendsto_natCast_atTop_iff.1 h1

variable {n : ℕ → Type u} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)] {C : ℝ}
  {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {H : ∀ k, Ω → Matrix (n k) (n k) ℂ}

/-- The Stieltjes transform of the empirical spectral measure is almost surely asymptotic to its
expectation. -/
@[blueprint "prop:trace-almost-sure"
  (title := /-- Almost sure concentration of the trace -/)
  (statement := /-- Let $H_k$, $k\in\mathbb N$, be matrices of Wigner type, \cref{def:wigner-type}, on one probability space, of dimensions $N_k$ with $\sum_ke^{-cN_k}<\infty$ for every $c>0$. Then the Stieltjes transforms $m_k(z)$ of the empirical spectral measures satisfy $m_k(z)-\mathbb E\,m_k(z)\to0$ almost surely, for every fixed $z$ off the real axis. -/)
  (proof := /-- By \cref{thm:trace-concentration} the probabilities of $|m_k(z)-\mathbb E\,m_k(z)|\ge\varepsilon$ are summable for every $\varepsilon>0$. Use the Borel--Cantelli lemma for $\varepsilon=1/j$, $j\ge1$. -/)
  (latexEnv := "proposition")]
theorem ae_tendsto_resolventTransform_empiricalSpectralMeasure_sub_integral [IsProbabilityMeasure P]
    (h : ∀ k, IsWignerType (H k) P)
    (hS : ∀ c : ℝ, 0 < c → Summable fun k ↦ Real.exp (-(c * Fintype.card (n k)))) {z : ℂ}
    (hz : z.im ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ resolventTransform ((h k).isHermitian ω).empiricalSpectralMeasure z -
      ∫ ω', resolventTransform ((h k).isHermitian ω').empiricalSpectralMeasure z ∂P)
      atTop (𝓝 0) := by
  have key (j : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      ‖resolventTransform ((h k).isHermitian ω).empiricalSpectralMeasure z -
        ∫ ω', resolventTransform ((h k).isHermitian ω').empiricalSpectralMeasure z ∂P‖ <
          1 / ((j : ℝ) + 1) := by
    set ε : ℝ := 1 / ((j : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hsum := (hS ((ε * z.im) ^ 2 / 4) (by positivity)).mul_left 4
    have h1 := ae_eventually_notMem (μ := P) (s := fun k ↦
      {ω | ε ≤ ‖resolventTransform ((h k).isHermitian ω).empiricalSpectralMeasure z -
        ∫ ω', resolventTransform ((h k).isHermitian ω').empiricalSpectralMeasure z ∂P‖})
      (ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (tsum_le_tsum fun k ↦ by
        rw [← ofReal_measureReal]
        refine ENNReal.ofReal_le_ofReal
          (((h k).measureReal_norm_resolventTransform_sub_integral_ge_le hz hε.le).trans_eq ?_)
        congr 2
        ring))
    filter_upwards [h1] with ω hω
    filter_upwards [hω] with k hk
    exact not_le.1 hk
  filter_upwards [ae_all_iff.2 key] with ω hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω j] with k hk
  rw [dist_zero_right]
  exact hk.trans hj

variable [∀ k, MeasurableSpace (n k)] [∀ k, DiscreteMeasurableSpace (n k)] [∀ k, Nonempty (n k)]

/-- **The almost sure global law.** For matrices of Wigner type on one probability space with
uniformly flat variance matrices that satisfy Lindeberg's condition, almost surely the integrals of
all bounded continuous functions against the empirical spectral measure and against the
self-consistent density of states are asymptotic. The dimensions must grow so fast that
`∑ exp (-c N) < ∞` for every `c > 0`, for example faster than `log k`, see
`RandomMatrix.summable_exp_neg_mul_of_tendsto_div_log`, or be distinct, see
`RandomMatrix.summable_exp_neg_mul_of_injective`. Matrices of different dimensions may depend on each
other in an arbitrary way. -/
@[blueprint "thm:global-law-almost-sure"
  (title := /-- Almost sure global law -/)
  (statement := /-- Let $H_k$, $k\in\mathbb N$, be matrices of Wigner type, \cref{def:wigner-type}, on one probability space, whose variance matrices are flat with a common constant, \cref{def:flat}. Let their dimensions $N_k$ satisfy $\sum_ke^{-cN_k}<\infty$ for every $c>0$, and let the sums of \cref{def:lindeberg-sum} satisfy $L_{H_k}(a)\to0$ for every $a>0$. Let $\mu_{H_k}$ be the empirical spectral measure, \cref{def:empirical-spectral-measure}, and $\bar\rho_{H_k}$ the density of states, \cref{def:matrix-density-of-states}, without shift, for the variance matrix of $H_k$ and the uniform probability measure. Then almost surely $\int f\,d\mu_{H_k}-\int f\,d\bar\rho_{H_k}\to0$ for all bounded continuous $f\colon\mathbb R\to\mathbb R$ simultaneously. No assumption on the joint law of matrices with different $k$ is made. -/)
  (proof := /-- By \cref{lem:dimensions-tend}, $N_k\to\infty$. For fixed $z$ in the upper half-plane the Stieltjes transforms are almost surely asymptotic by \cref{prop:trace-almost-sure,thm:global-law-transform}, since they are integrable by \cref{lem:empirical-transform-integrable}. Apply \cref{thm:random-measure-almost-sure} with \cref{lem:density-of-states-tight,lem:upper-half-plane-accumulation}. -/)
  (latexEnv := "theorem")]
theorem ae_tendsto_integral_empiricalSpectralMeasure_sub (h : ∀ k, IsWignerType (H k) P)
    (hC : ∀ k, IsFlat (varianceMatrix (H k) P) C)
    (hS : ∀ c : ℝ, 0 < c → Summable fun k ↦ Real.exp (-(c * Fintype.card (n k))))
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun k ↦ lindebergSum (H k) P a) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ f : ℝ →ᵇ ℝ, Tendsto (fun k ↦
      ∫ x, f x ∂((h k).isHermitian ω).empiricalSpectralMeasure -
        ∫ x, f x ∂densityOfStates (varianceMatrix (H k) P)) atTop (𝓝 0) := by
  have hP : IsProbabilityMeasure P := (h 0).isProbabilityMeasure
  have hN := tendsto_atTop_of_summable_exp hS
  refine ae_tendsto_integral_sub_of_resolventTransform
    (QVE.isTightMeasureSet_range_densityOfStates_toKernel (fun k ↦ varianceMatrix_nonneg _ _)
      fun k ↦ (hC k).sum_le) (by simp) Complex.accPt_I_setOf_im_pos fun z hz ↦ ?_
  have h2 := tendsto_integral_norm_resolventTransform_empiricalSpectralMeasure_sub
    (Ω := fun _ ↦ Ω) (P := fun _ ↦ P) h hC hN hL hz
  have h3 : Tendsto (fun k ↦
      ∫ ω, resolventTransform ((h k).isHermitian ω).empiricalSpectralMeasure z ∂P -
        resolventTransform (densityOfStates (varianceMatrix (H k) P)) z) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) h2
    refine le_of_eq_of_le (congrArg _ ?_) (norm_integral_le_integral_norm _)
    rw [integral_sub ((h k).integrable_resolventTransform_empiricalSpectralMeasure hz.ne')
      (integrable_const _), integral_const, probReal_univ, one_smul]
  filter_upwards [ae_tendsto_resolventTransform_empiricalSpectralMeasure_sub_integral h hS hz.ne']
    with ω hω
  simpa using hω.add h3

/-- **Dimensions that grow faster than the logarithm** satisfy the hypothesis of the almost sure
global law. If `N k` is only of the order of `log k`, then the series diverges for small `c`. The
proof of the almost sure law given here does not apply to such dimensions, but we do not claim that
the law fails for them. -/
-- leanbrowse: supporting = growth of the dimensions
@[blueprint "lem:dimensions-log"
  (title := /-- Dimensions that grow faster than the logarithm -/)
  (statement := /-- Let $N_k$, $k\in\mathbb N$, be non-negative integers with $N_k/\log k\to\infty$. Then $\sum_ke^{-cN_k}<\infty$ for every $c>0$. -/)
  (proof := /-- Eventually $cN_k\ge2\log k$, and then $e^{-cN_k}\le k^{-2}$. -/)
  (latexEnv := "lemma")]
theorem summable_exp_neg_mul_of_tendsto_div_log {N : ℕ → ℕ}
    (hN : Tendsto (fun k ↦ (N k : ℝ) / Real.log k) atTop atTop) {c : ℝ} (hc : 0 < c) :
    Summable fun k ↦ Real.exp (-(c * N k)) := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹)
    (by simp) ?_
  filter_upwards [hN.eventually_ge_atTop (2 / c), eventually_gt_atTop 1] with k hk h1
  have hk0 : (0 : ℝ) < k := by positivity
  have hl : 0 < Real.log k := Real.log_pos (by exact_mod_cast h1)
  rw [div_le_div_iff₀ hc hl] at hk
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg]
  refine inv_anti₀ (by positivity) ?_
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  push_cast
  linarith

/-- **Distinct dimensions** satisfy the hypothesis of the almost sure global law, for example those of
`N × N` matrices for `N = 1, 2, …`. -/
-- leanbrowse: supporting = growth of the dimensions
@[blueprint "lem:dimensions-distinct"
  (title := /-- Distinct dimensions -/)
  (statement := /-- Let $N_k$, $k\in\mathbb N$, be non-negative integers with $N_k\ne N_l$ for $k\ne l$. Then $\sum_ke^{-cN_k}<\infty$ for every $c>0$. -/)
  (proof := /-- $\sum_ke^{-cN_k}\le\sum_{N\ge0}e^{-cN}<\infty$. -/)
  (latexEnv := "lemma")]
theorem summable_exp_neg_mul_of_injective {N : ℕ → ℕ} (hN : N.Injective) {c : ℝ} (hc : 0 < c) :
    Summable fun k ↦ Real.exp (-(c * N k)) := by
  have h : Summable fun N : ℕ ↦ Real.exp (-(c * N)) := by
    simpa [mul_comm] using Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 hc)
  exact h.comp_injective hN

/-- **The almost sure global law with a limit.** If the densities of states converge weakly to `ν`,
then almost surely the empirical spectral measures converge weakly to `ν`. -/
@[blueprint "cor:global-law-almost-sure-limit"
  (title := /-- Almost sure global law with a limit -/)
  (statement := /-- In the setting of \cref{thm:global-law-almost-sure} suppose that $\int f\,d\bar\rho_{H_k}\to\int f\,d\nu$ for a measure $\nu$ and all bounded continuous $f$. Then almost surely $\int f\,d\mu_{H_k}\to\int f\,d\nu$ for all bounded continuous $f\colon\mathbb R\to\mathbb R$. -/)
  (proof := /-- Add the limits of \cref{thm:global-law-almost-sure} and of the hypothesis. -/)
  (latexEnv := "corollary")]
theorem ae_tendsto_integral_empiricalSpectralMeasure_of_tendsto (h : ∀ k, IsWignerType (H k) P)
    (hC : ∀ k, IsFlat (varianceMatrix (H k) P) C)
    (hS : ∀ c : ℝ, 0 < c → Summable fun k ↦ Real.exp (-(c * Fintype.card (n k))))
    (hL : ∀ a : ℝ, 0 < a → Tendsto (fun k ↦ lindebergSum (H k) P a) atTop (𝓝 0))
    {ν : Measure ℝ} (hν : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun k ↦
      ∫ x, f x ∂densityOfStates (varianceMatrix (H k) P))
        atTop (𝓝 (∫ x, f x ∂ν))) :
    ∀ᵐ ω ∂P, ∀ f : ℝ →ᵇ ℝ, Tendsto (fun k ↦
      ∫ x, f x ∂((h k).isHermitian ω).empiricalSpectralMeasure) atTop (𝓝 (∫ x, f x ∂ν)) := by
  filter_upwards [ae_tendsto_integral_empiricalSpectralMeasure_sub h hC hS hL] with ω hω f
  simpa using (hω f).add (hν f)

end OneSpace

end RandomMatrix

end

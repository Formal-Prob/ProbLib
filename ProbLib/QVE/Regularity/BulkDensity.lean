/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.BulkPoint
public import ProbLib.QVE.Finite
public import ProbLib.QVE.Regularity.Dependence

import Architect
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import ProbLib.Analysis.Stieltjes.Boundary
import ProbLib.Analysis.Stieltjes.Inversion
import ProbLib.Analysis.Stieltjes.VerticalBound
import ProbLib.Probability.Kernel.MatrixReversible

/-!
# The density of states near a point of the bulk

Let `s` be a flat and uniformly primitive variance matrix of size `N × N`, let `τ` be a point of the
bulk, and let `s'` be a second variance matrix whose rows are at distance at most `t` from the rows of
`s`. We show that the density of states of `s'` has, in a neighbourhood of `τ`, a density that differs
from the value `ϱ` of the density for `s` at `τ` by at most `K (|x - τ| + t)`, and that the masses of
`(-∞, τ]` differ by at most `K t`. The constants do not depend on `N`. For `s' = s` this says that the
density is Lipschitz at the points of the bulk. All statements about the density are statements about
the distribution function `x ↦ ρ (-∞, x]`.

## Main definitions

* `QVE.IsBulkPerturbation`: the hypotheses on `s`, `s'`, `τ` and `t`.

## Main statements

* `QVE.IsBulkPoint.tendsto_im_resolventTransform`: the density as a boundary value.
* `QVE.exists_forall_norm_solution_sub_le_of_isBulkPerturbation`: the solutions at all heights.
* `QVE.exists_forall_abs_densityOfStates_Iic_sub_le`: the distribution functions.
* `QVE.exists_forall_smul_volume_le_densityOfStates`: a lower bound for the density near `τ`.
* `QVE.exists_forall_abs_densityAt_sub_le`: the density is Lipschitz near `τ`.
* `QVE.exists_forall_restrict_densityOfStates_eq`: `QVE.densityAt` is the Lebesgue density near `τ`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorems 2.6 and 2.12.

## Tags

quadratic vector equation, density of states, bulk, variance profile, stability
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Measures and their transforms -/

namespace MeasureTheory

/-- If the imaginary part of the transform is close to `A` above an interval, then the distribution
function has a slope close to `A / π` there. -/
@[blueprint "lem:mass-of-almost-constant-transform"
  (title := /-- Transforms that are almost constant above an interval -/)
  (statement := /-- Let $\mu$ be a finite measure on $\mathbb R$, $x\le y$, $\eta_1>0$, and suppose that $|\operatorname{Im}m_\mu(u+i\eta)-A|\le\varepsilon+K\eta$ for all $u\in[x,y]$ and $0<\eta\le\eta_1$. Then $\bigl|\mu((-\infty,y])-\mu((-\infty,x])-\frac A\pi(y-x)\bigr|\le\frac\varepsilon\pi(y-x)$. -/)
  (proof := /-- By \cref{prop:stieltjes-mass-interval} the points of $[x,y]$ are not atoms. Integrate the hypothesis over $[x,y]$ and let $\eta\to0$, \cref{thm:stieltjes-inversion-interval}. -/)
  (latexEnv := "lemma")]
private theorem abs_measureReal_Iic_sub_le_of_im {μ : Measure ℝ} [IsFiniteMeasure μ]
    {x y A ε K η₁ : ℝ} (hxy : x ≤ y) (hη₁ : 0 < η₁)
    (h : ∀ u ∈ Icc x y, ∀ η ∈ Ioc 0 η₁,
      |(resolventTransform μ (u + η * Complex.I)).im - A| ≤ ε + K * η) :
    |μ.real (Iic y) - μ.real (Iic x) - Real.pi⁻¹ * A * (y - x)| ≤ Real.pi⁻¹ * ε * (y - x) := by
  obtain rfl | hlt := hxy.eq_or_lt
  · simp
  have h0 (u : ℝ) (hu : u ∈ Icc x y) : μ {u} = 0 := by
    rw [← measureReal_eq_zero_iff]
    have ht : Tendsto (fun η : ℝ ↦ 2 * η * (A + (ε + K * η))) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun η : ℝ ↦ 2 * η * (A + (ε + K * η))) (𝓝 0)
        (𝓝 (2 * 0 * (A + (ε + K * 0)))) := Continuous.tendsto (by fun_prop) 0
      simpa using this.mono_left nhdsWithin_le_nhds
    refine le_antisymm (ge_of_tendsto ht ?_) measureReal_nonneg
    filter_upwards [Ioc_mem_nhdsGT hη₁] with η hη
    refine (measureReal_mono (by simp [hη.1.le])).trans
      ((measureReal_closedBall_le_mul_im_resolventTransform u hη.1).trans ?_)
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (h u hu η hη)).2])
      (by linarith [hη.1])
  have hd : Disjoint (Iio x) (Icc x y) := Set.disjoint_left.2 fun u h1 h2 ↦ not_le.2 h1 h2.1
  have hF : μ.real (Iic y) - μ.real (Iic x) = μ.real (Icc x y) := by
    rw [← Iio_union_Icc_eq_Iic hxy, measureReal_union hd measurableSet_Icc,
      measureReal_congr (Iio_ae_eq_Iic' (h0 x ⟨le_rfl, hxy⟩)), add_sub_cancel_left]
  rw [hF]
  have hx := h0 x ⟨le_rfl, hxy⟩
  have hy := h0 y ⟨hxy, le_rfl⟩
  rw [measureReal_congr (Ioo_ae_eq_Icc' hx hy).symm]
  have hlim := tendsto_intervalIntegral_im_resolventTransform (μ := μ) hlt
  rw [← measureReal_eq_zero_iff] at hx hy
  rw [hx, hy, zero_add, zero_div, add_zero] at hlim
  have h1 := (hlim.sub_const (Real.pi⁻¹ * A * (y - x))).abs
  have h2 : Tendsto (fun η : ℝ ↦ Real.pi⁻¹ * (ε + K * η) * (y - x)) (𝓝[>] 0)
      (𝓝 (Real.pi⁻¹ * (ε + K * 0) * (y - x))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero] at h2
  refine le_of_tendsto_of_tendsto h1 h2 ?_
  filter_upwards [Ioc_mem_nhdsGT hη₁] with η hη
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y)
    (f := fun u : ℝ ↦ (resolventTransform μ (u + η * Complex.I)).im - A) (C := ε + K * η)
    fun u hu ↦ h u (Ioc_subset_Icc_self (by rwa [uIoc_of_le hxy] at hu)) η hη
  rw [intervalIntegral.integral_sub ((continuous_im_resolventTransform_horizontal
    hη.1.ne').intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const,
    abs_of_nonneg (sub_nonneg.2 hxy), smul_eq_mul, Real.norm_eq_abs] at h3
  have e : Real.pi⁻¹ * (∫ u in x..y, (resolventTransform μ (u + η * Complex.I)).im) -
      Real.pi⁻¹ * A * (y - x) = Real.pi⁻¹ *
        ((∫ u in x..y, (resolventTransform μ (u + η * Complex.I)).im) - (y - x) * A) := by ring
  rw [e, abs_mul, abs_of_pos (inv_pos.2 Real.pi_pos), mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Two measures whose transforms are close on the vertical line above `E`, with an integrable bound. -/
@[blueprint "lem:distribution-function-vertical-decay"
  (title := /-- Distribution functions of measures with close transforms -/)
  (statement := /-- Let $\mu,\nu$ be probability measures on $\mathbb R$ with finite first moments, $E\in\mathbb R$ and $B,\Phi\ge0$. Suppose that $|m_\mu(E+iy)-m_\nu(E+iy)|\le B\min(1,y^{-3})$ for all $y>0$ and $\operatorname{Im}m_\nu(E+iy)\le\Phi$ for $0<y\le1$. Then $|\mu((-\infty,E])-\nu((-\infty,E])|\le20\pi B$. -/)
  (proof := /-- $\min(1,y^{-3})\le\frac2{1+y^2}$. Use \cref{thm:distribution-function-vertical} on the segment $[\eta,\frac1\eta]$ and let $\eta\to0$. -/)
  (latexEnv := "lemma")]
private theorem abs_measureReal_Iic_sub_le_of_decay {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {E B Φ : ℝ} (hB : 0 ≤ B)
    (hμ : Integrable (fun t ↦ |t - E|) μ) (hν : Integrable (fun t ↦ |t - E|) ν)
    (h : ∀ y : ℝ, 0 < y → ‖resolventTransform μ (E + y * Complex.I) -
      resolventTransform ν (E + y * Complex.I)‖ ≤ B / max 1 (y ^ 3))
    (hΦ : ∀ y ∈ Ioc (0 : ℝ) 1, (resolventTransform ν (E + y * Complex.I)).im ≤ Φ) :
    |μ.real (Iic E) - ν.real (Iic E)| ≤ 20 * Real.pi * B := by
  have hint {η T : ℝ} (hη : 0 < η) (hηT : η ≤ T) : ∫ y in η..T, ‖resolventTransform μ
      (E + y * Complex.I) - resolventTransform ν (E + y * Complex.I)‖ ≤ 2 * Real.pi * B := by
    have hc : ContinuousOn (fun y : ℝ ↦ ‖resolventTransform μ (E + y * Complex.I) -
        resolventTransform ν (E + y * Complex.I)‖) (uIcc η T) := by
      intro y hy
      rw [uIcc_of_le hηT] at hy
      have hy0 : ((E : ℂ) + y * Complex.I).im ≠ 0 := by simpa using (hη.trans_le hy.1).ne'
      have hl : ContinuousAt (fun y : ℝ ↦ (E : ℂ) + y * Complex.I) y := by fun_prop
      have hc (μ : Measure ℝ) [IsFiniteMeasure μ] :
          ContinuousAt (fun y : ℝ ↦ resolventTransform μ (E + y * Complex.I)) y :=
        ContinuousAt.comp (f := fun y : ℝ ↦ (E : ℂ) + y * Complex.I)
          (continuousAt_resolventTransform hy0) hl
      exact ((hc μ).sub (hc ν)).norm.continuousWithinAt
    refine (intervalIntegral.integral_mono_on (g := fun y ↦ 2 * B * (1 + y ^ 2)⁻¹) hηT
      hc.intervalIntegrable (integrable_inv_one_add_sq.const_mul _).intervalIntegrable
      fun y hy ↦ (h y (hη.trans_le hy.1)).trans ?_).trans ?_
    · have hy0 := hη.trans_le hy.1
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 1 + y ^ 2 ≤ 2 * max 1 (y ^ 3) := by
        rcases le_total y 1 with h1 | h1
        · nlinarith [le_max_left 1 (y ^ 3)]
        · nlinarith [le_max_right 1 (y ^ 3), mul_nonneg (sq_nonneg y) (sub_nonneg.2 h1)]
      nlinarith
    · rw [intervalIntegral.integral_const_mul, integral_inv_one_add_sq]
      nlinarith [Real.arctan_lt_pi_div_two T, Real.neg_pi_div_two_lt_arctan η]
  have key : ∀ᶠ η : ℝ in 𝓝[>] 0, |μ.real (Iic E) - ν.real (Iic E)| ≤
      10 * (η * (Φ + 1) - Φ * (η * Real.log η) + η * B + 2 * Real.pi * B +
        η * (∫ t, |t - E| ∂μ + ∫ t, |t - E| ∂ν)) := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with η hη
    have hη' : 1 ≤ η⁻¹ := (one_le_inv₀ hη.1).2 hη.2
    refine (abs_measureReal_Iic_sub_le_of_vertical hη.1 hη.2 hη' hμ hν
      fun y hy ↦ hΦ y ⟨hη.1.trans_le hy.1, hy.2⟩).trans ?_
    have h1 : η * ‖resolventTransform μ (E + η * Complex.I) -
        resolventTransform ν (E + η * Complex.I)‖ ≤ η * B :=
      mul_le_mul_of_nonneg_left ((h η hη.1).trans (div_le_self hB (le_max_left _ _))) hη.1.le
    have h2 := hint hη.1 (hη.2.trans hη')
    have e : η * (Φ * (1 + Real.log η⁻¹) + 1) = η * (Φ + 1) - Φ * (η * Real.log η) := by
      rw [Real.log_inv]; ring
    rw [inv_inv, e]
    linarith
  have hid : Tendsto (fun η : ℝ ↦ η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlog : Tendsto (fun η : ℝ ↦ η * Real.log η) (𝓝[>] 0) (𝓝 0) :=
    (Real.continuous_mul_log.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hlim := (((((hid.mul_const (Φ + 1)).sub (hlog.const_mul Φ)).add (hid.mul_const B)).add_const
      (2 * Real.pi * B)).add (hid.mul_const (∫ t, |t - E| ∂μ + ∫ t, |t - E| ∂ν))).const_mul 10
  refine (ge_of_tendsto hlim key).trans_eq ?_
  ring

end MeasureTheory

namespace QVE

universe u

/-- The variance matrix `s'` is a perturbation of `s` of size `t`, and `τ` is a point of the bulk for
`s`: both matrices are symmetric with entries between `0` and `C / N`, their rows differ by at most `t` in
the `ℓ¹` norm, `s` is uniformly primitive with constants `p` and `L`, and `τ` is in the bulk with constants
`r`, `δ` and `L`. It is not assumed that `s'` is primitive or that `τ` is in the bulk for `s'`. The case
`s' = s`, `t = 0` is allowed. For an empty index type and `r > 0` the last condition fails. -/
@[blueprint "def:qve-bulk-perturbation"
  (title := /-- Perturbations of a variance matrix near a point of the bulk -/)
  (statement := /-- Let $s,s'$ be symmetric $N\times N$ matrices with $0\le s_{ij},s'_{ij}\le C/N$ and $\sum_j|s'_{ij}-s_{ij}|\le t$ for all $i$, let $s$ be uniformly primitive with constants $p,L$, \cref{def:matrix-uniformly-primitive}, and let $\tau\in\mathbb R$ be in the bulk with constants $r,\delta,L$ for $s$, \cref{def:qve-bulk-point}. Then $s'$ is called a perturbation of $s$ of size $t$ at the bulk point $\tau$. -/)]
structure IsBulkPerturbation {n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace n]
    [DiscreteMeasurableSpace n] (s s' : Matrix n n ℝ) (C p : ℝ) (L : ℕ) (r δ τ t : ℝ) : Prop where
  /-- The entries of `s` are not negative. -/
  nonneg : ∀ i j, 0 ≤ s i j
  /-- The entries of `s` are at most `C / N`. -/
  le_div_card : ∀ i j, s i j ≤ C / Fintype.card n
  /-- The matrix `s` is symmetric. -/
  symm : ∀ i j, s i j = s j i
  /-- The matrix `s` is uniformly primitive. -/
  isUniformlyPrimitive : s.IsUniformlyPrimitive p L
  /-- The entries of `s'` are not negative. -/
  nonneg' : ∀ i j, 0 ≤ s' i j
  /-- The entries of `s'` are at most `C / N`. -/
  le_div_card' : ∀ i j, s' i j ≤ C / Fintype.card n
  /-- The matrix `s'` is symmetric. -/
  symm' : ∀ i j, s' i j = s' j i
  /-- The rows of `s'` are close to the rows of `s`. -/
  sum_abs_sub_le : ∀ i, ∑ j, |s' i j - s i j| ≤ t
  /-- The point `τ` is in the bulk for `s`. -/
  isBulkPoint : IsBulkPoint s r δ L τ

variable {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
  {s s' : Matrix n n ℝ} {C p r δ τ t : ℝ} {L : ℕ}

/-- Every variance matrix is a perturbation of itself of size `0`. -/
-- leanbrowse: supporting = trivial case
@[blueprint "lem:qve-bulk-perturbation-refl"
  (title := /-- The trivial perturbation -/)
  (statement := /-- Let $s$ be a symmetric $N\times N$ matrix with $0\le s_{ij}\le C/N$ that is uniformly primitive with constants $p,L$, \cref{def:matrix-uniformly-primitive}, and let $\tau$ be in the bulk with constants $r,\delta,L$ for $s$, \cref{def:qve-bulk-point}. Then $s$ is a perturbation of $s$ of size $0$ at $\tau$, \cref{def:qve-bulk-perturbation}. -/)
  (proof := /-- Immediate. -/)
  (latexEnv := "lemma")]
theorem IsBulkPoint.isBulkPerturbation (hb : IsBulkPoint s r δ L τ) (h0 : ∀ i j, 0 ≤ s i j)
    (hp : s.IsUniformlyPrimitive p L) (hC : ∀ i j, s i j ≤ C / Fintype.card n)
    (hs : ∀ i j, s i j = s j i) : IsBulkPerturbation s s C p L r δ τ 0 :=
  ⟨h0, hC, hs, hp, h0, hC, hs, by simp, hb⟩

private theorem IsBulkPerturbation.integral_abs_sub_le
    (h : IsBulkPerturbation s s' C p L r δ τ t) (i : n) :
    ∫ j, |Fintype.card n * s' i j - Fintype.card n * s i j| ∂uniformOn (univ : Set n) ≤ t := by
  have : Nonempty n := ⟨i⟩
  have hN : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [integral_uniformOn_univ]
  refine le_of_eq_of_le ?_ (h.sum_abs_sub_le i)
  simp_rw [← mul_sub, abs_mul, Nat.abs_cast]
  rw [smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel_left₀ hN]

/-- The size of a perturbation at a point of the bulk is not negative, since the matrix is not empty. -/
-- leanbrowse: supporting = the size of a perturbation is not negative
@[blueprint "lem:bulk-perturbation-size-nonneg"
  (title := /-- The size of a perturbation -/)
  (statement := /-- If $s'$ is a perturbation of $s$ of size $t$ at $\tau$, \cref{def:qve-bulk-perturbation}, with a constant $r>0$, then $t\ge0$. -/)
  (proof := /-- There is at least one row, \cref{lem:qve-bulk-point-nonempty}, and $t$ bounds a sum of absolute values. -/)
  (latexEnv := "lemma")]
theorem IsBulkPerturbation.nonneg_size (h : IsBulkPerturbation s s' C p L r δ τ t)
    (hr : 0 < r) : 0 ≤ t := by
  obtain ⟨i⟩ := h.isBulkPoint.nonempty hr
  exact (Finset.sum_nonneg fun j _ ↦ abs_nonneg _).trans (h.sum_abs_sub_le i)

/-- **The solution near a point of the bulk, boundary values.** The solution for the perturbed matrix is
close to the boundary value at `τ` of the solution for `s`. -/
@[blueprint "prop:qve-bulk-boundary-value"
  (title := /-- Boundary values in the bulk -/)
  (statement := /-- For all $C,p,L$ and $r,\delta>0$ there are $c,K>0$ such that the following holds. Let $s'$ be a perturbation of $s$ of size $t$ at the bulk point $\tau$, \cref{def:qve-bulk-perturbation}, with solution $m'$, \cref{def:qve-the-solution}, and let $m(\tau)$ be the boundary value of the solution for $s$, \cref{def:qve-extended-solution}. Then $|m'_i(z)-m_i(\tau)|\le K(|z-\tau|+t)$ for all $i$ and all $z$ in the upper half-plane with $|z-\tau|+t\le c$, and the density of \cref{def:qve-density-at} satisfies $\frac r\pi\le\rho(\tau)\le K$. -/)
  (proof := /-- The matrices $Ns,Ns'$ are profiles, \cref{lem:flat-matrix-profile}, and the kernel of $Ns$ is uniformly primitive, \cref{lem:uniformly-primitive-iff}. The solution for $s$ is bounded above $\tau$ by \cref{prop:qve-bulk-point-bounds}. Apply \cref{thm:qve-boundary-value}, and pass to the limit in the bounds for $m$, \cref{lem:vertical-approach}. Here $t\ge0$ by \cref{lem:bulk-perturbation-size-nonneg}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_norm_solution_sub_extendedSolution_le_of_isBulkPerturbation (C p : ℝ) (L : ℕ)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] {s s' : Matrix n n ℝ} {τ t : ℝ},
      IsBulkPerturbation s s' C p L r δ τ t →
      (∀ i, ∀ z : ℂ, 0 < z.im → ‖z - τ‖ + t ≤ c →
        ‖solution s'.toKernel 0 z i - extendedSolution s.toKernel 0 τ i‖ ≤ K * (‖z - τ‖ + t)) ∧
      Real.pi⁻¹ * r ≤ densityAt s.toKernel 0 (uniformOn univ) τ ∧
      densityAt s.toKernel 0 (uniformOn univ) τ ≤ K := by
  obtain ⟨r₁, Φ, hr₁, hbd⟩ := exists_forall_isBulkPoint_bounds.{u} C p L hr hδ one_pos
  obtain ⟨c, K, hc, hK, h⟩ := exists_forall_norm_solution_sub_extendedSolution_le.{u} C.toNNReal 0
    Φ (ENNReal.ofReal p) L hr
  refine ⟨c, K + |Φ|, hc, by positivity, fun {n _ _ _ _ s s' τ t} hs ↦ ?_⟩
  have := hs.isBulkPoint.nonempty hr
  have hb (η : ℝ) (hη : η ∈ Ioc (0 : ℝ) 1) (i : n) :
      ‖solution s.toKernel 0 (τ + η * Complex.I) i‖ ≤ Φ :=
    (hbd (z := τ + η * Complex.I) hs.nonneg hs.isUniformlyPrimitive hs.le_div_card hs.symm
      (by simpa using hη.1) (by simpa using hη.2) (by simpa using hs.isBulkPoint)).2.1.norm_le i
  have h1 := h (a := 0) (τ := τ) (t := t)
    (isProfile_card_mul_of_le_div_card hs.nonneg hs.le_div_card hs.symm)
    (isProfile_card_mul_of_le_div_card hs.nonneg' hs.le_div_card' hs.symm')
  simp only [profileKernel_uniformOn] at h1
  replace h1 := h1 ((Matrix.isUniformlyPrimitive_toKernel_iff hs.nonneg).2 hs.isUniformlyPrimitive)
    measurable_zero (by simp) ((hs.isBulkPoint.frequently_le.and_eventually
      (Ioc_mem_nhdsGT one_pos)).mono fun η hη ↦
        ⟨hb η hη.2, by simpa [integral_uniformOn_univ] using hη.1⟩) hs.integral_abs_sub_le
  have hlim (i : n) := (h1 i).1.comp (tendsto_add_mul_I_nhdsWithin τ)
  have hΦ (i : n) : ‖extendedSolution s.toKernel 0 τ i‖ ≤ |Φ| :=
    (le_of_tendsto (hlim i).norm (by
      filter_upwards [Ioc_mem_nhdsGT one_pos] with η hη using hb η hη i)).trans (le_abs_self Φ)
  have hav := (tendsto_finsetSum Finset.univ fun i _ ↦
    (Complex.continuous_im.tendsto _).comp (hlim i)).const_mul (Fintype.card n : ℝ)⁻¹
  have hπ := Real.pi_pos
  refine ⟨fun i z hz hzt ↦ ((h1 i).2 z hz hzt).trans ?_, ?_, ?_⟩
  · have := hs.nonneg_size hr
    gcongr
    exact le_add_of_nonneg_right (abs_nonneg Φ)
  · rw [densityAt, integral_uniformOn_univ, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (ge_of_tendsto_of_frequently hav hs.isBulkPoint.frequently_le) (by positivity)
  · have h2 := norm_integral_le_of_norm_le_const (μ := uniformOn (univ : Set n))
      (f := fun i ↦ (extendedSolution s.toKernel 0 τ i).im)
      (.of_forall fun i ↦ (Complex.abs_im_le_norm _).trans (hΦ i))
    rw [probReal_univ, mul_one] at h2
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) (by positivity)).trans ?_
    have h3 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    nlinarith [abs_nonneg Φ]

omit [DecidableEq n] in
/-- The average of the solution, compared with a boundary value. -/
@[blueprint "lem:transform-near-density"
  (title := /-- Transform and density -/)
  (statement := /-- Let $s,s'$ be $N\times N$ matrices with $N\ge1$, let $m'$ be the solution for $s'$, \cref{def:qve-the-solution}, and $m(\tau)$ the boundary value of the solution for $s$, \cref{def:qve-extended-solution}. If $\operatorname{Im}z>0$ and $|m'_i(z)-m_i(\tau)|\le B$ for all $i$, then the transform $m_{\rho'}$ of the density of states of $s'$, \cref{def:density-of-states}, satisfies $|\operatorname{Im}m_{\rho'}(z)-\pi\rho(\tau)|\le B$, with the density of \cref{def:qve-density-at} for $s$. -/)
  (proof := /-- $m_{\rho'}$ is the average of $m'$, \cref{thm:density-of-states-transform}. -/)
  (latexEnv := "lemma")]
private theorem abs_im_resolventTransform_sub_le [Nonempty n] {z : ℂ} {B : ℝ} (hz : 0 < z.im)
    (h : ∀ i, ‖solution s'.toKernel 0 z i - extendedSolution s.toKernel 0 τ i‖ ≤ B) :
    |(resolventTransform (densityOfStates s'.toKernel 0 (uniformOn univ)) z).im -
      Real.pi * densityAt s.toKernel 0 (uniformOn univ) τ| ≤ B := by
  rw [resolventTransform_densityOfStates measurable_zero _ hz, densityAt,
    mul_inv_cancel_left₀ Real.pi_pos.ne', ← RCLike.im_eq_complex_im, ← integral_im .of_finite,
    ← integral_sub .of_finite .of_finite, ← Real.norm_eq_abs]
  have h1 := norm_integral_le_of_norm_le_const (μ := uniformOn (univ : Set n))
    (f := fun i ↦ (solution s'.toKernel 0 z i).im - (extendedSolution s.toKernel 0 τ i).im)
    (.of_forall fun i ↦ by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (h i))
  simpa using h1

/-- **The density is the boundary value of the transform.** At a point `τ` of the bulk the imaginary part of
the transform of the density of states tends to `π` times the density at `τ`. -/
@[blueprint "cor:qve-density-at-limit"
  (title := /-- The density as a boundary value -/)
  (statement := /-- Let $r,\delta>0$ and let $\tau$ be in the bulk with constants $r,\delta,L$, \cref{def:qve-bulk-point}, for a symmetric $N\times N$ matrix $s$ with $0\le s_{ij}\le C/N$ that is uniformly primitive with constants $p,L$, \cref{def:matrix-uniformly-primitive}. Let $m$ be the transform of the density of states of $s$, \cref{def:density-of-states}. Then $\operatorname{Im}m(\tau+i\eta)\to\pi\rho(\tau)$ as $\eta\to0^+$, with the density of \cref{def:qve-density-at}. -/)
  (proof := /-- Use \cref{lem:transform-near-density,prop:qve-bulk-boundary-value} with $s'=s$ and $t=0$, \cref{lem:qve-bulk-perturbation-refl}. -/)
  (latexEnv := "corollary")]
theorem IsBulkPoint.tendsto_im_resolventTransform (hb : IsBulkPoint s r δ L τ) (hr : 0 < r)
    (hδ : 0 < δ) (h0 : ∀ i j, 0 ≤ s i j) (hp : s.IsUniformlyPrimitive p L)
    (hC : ∀ i j, s i j ≤ C / Fintype.card n) (hs : ∀ i j, s i j = s j i) :
    Tendsto (fun η : ℝ ↦ (resolventTransform (densityOfStates s.toKernel 0 (uniformOn univ))
      (τ + η * Complex.I)).im) (𝓝[>] 0)
        (𝓝 (Real.pi * densityAt s.toKernel 0 (uniformOn univ) τ)) := by
  have := hb.nonempty hr
  obtain ⟨c, K, hc, hK, h⟩ :=
    exists_forall_norm_solution_sub_extendedSolution_le_of_isBulkPerturbation.{u} C p L hr hδ
  have h1 := (h (hb.isBulkPerturbation h0 hp hC hs)).1
  have h2 : Tendsto (fun η : ℝ ↦ K * η) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h2)
  filter_upwards [Ioc_mem_nhdsGT hc] with η hη
  have hη0 : 0 < ((τ : ℂ) + η * Complex.I).im := by simpa using hη.1
  rw [Real.norm_eq_abs]
  refine abs_im_resolventTransform_sub_le hη0 fun i ↦ (h1 i _ hη0 ?_).trans_eq ?_
  · simpa [abs_of_pos hη.1] using hη.2
  · simp [abs_of_pos hη.1]

/-- **Two solutions above a point of the bulk, all heights.** The solutions for `s` and for a perturbation
of size `t` differ by at most `K t` at all heights above `τ`, and by at most `K t / y ^ 3` at large
heights `y`. -/
@[blueprint "thm:qve-bulk-dependence"
  (title := /-- Two solutions above a point of the bulk -/)
  (statement := /-- For all $C,p,L$ and $r,\delta>0$ there are $c,K>0$ such that the following holds. Let $s'$ be a perturbation of $s$ of size $t\le c$ at the bulk point $\tau$, \cref{def:qve-bulk-perturbation}, and let $m,m'$ be the solutions of \cref{def:qve-the-solution} for $s$ and $s'$. Then $|m'_i(\tau+iy)-m_i(\tau+iy)|\le Kt\min(1,y^{-3})$ for all $i$ and $y>0$. -/)
  (proof := /-- The matrices $Ns,Ns'$ are profiles, \cref{lem:flat-matrix-profile}, and the kernel of $Ns$ is uniformly primitive, \cref{lem:uniformly-primitive-iff}. For $y^2\ge2C$ use \cref{prop:qve-dependence-large-height}. For smaller $y$ use \cref{thm:qve-dependence} with the bounds of \cref{prop:qve-bulk-point-bounds}. Here $t\ge0$ by \cref{lem:bulk-perturbation-size-nonneg}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_solution_sub_le_of_isBulkPerturbation (C p : ℝ) (L : ℕ) {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] {s s' : Matrix n n ℝ} {τ t : ℝ},
      IsBulkPerturbation s s' C p L r δ τ t → t ≤ c → ∀ i, ∀ y : ℝ, 0 < y →
        ‖solution s'.toKernel 0 (τ + y * Complex.I) i -
          solution s.toKernel 0 (τ + y * Complex.I) i‖ ≤ K * t / max 1 (y ^ 3) := by
  set Y := 1 + √(2 * C.toNNReal)
  have hY : 1 ≤ Y := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  obtain ⟨r₁, Φ, hr₁, hbd⟩ := exists_forall_isBulkPoint_bounds.{u} C p L hr hδ
    (zero_lt_one.trans_le hY)
  obtain ⟨c, K, hc, hK, h⟩ := exists_forall_norm_solution_profile_sub_le.{u} C.toNNReal 0
    Φ (ENNReal.ofReal p) L hr₁
  refine ⟨c, K * Y ^ 3 + 2, hc, by positivity, fun {n _ _ _ _ s s' τ t} hs ht i y hy ↦ ?_⟩
  have := hs.isBulkPoint.nonempty hr
  have ht0 := hs.nonneg_size hr
  have hP := isProfile_card_mul_of_le_div_card hs.nonneg hs.le_div_card hs.symm
  have hP' := isProfile_card_mul_of_le_div_card hs.nonneg' hs.le_div_card' hs.symm'
  have hy0 : 0 < ((τ : ℂ) + y * Complex.I).im := by simpa using hy
  rcases le_total y Y with hyY | hyY
  · obtain ⟨-, hm, hv⟩ := hbd (z := τ + y * Complex.I) hs.nonneg hs.isUniformlyPrimitive
      hs.le_div_card hs.symm hy0 (by simpa using hyY) (by simpa using hs.isBulkPoint)
    have h1 := h (a := 0) (z := τ + y * Complex.I) (z' := τ + y * Complex.I) (t := t) hP hP'
    simp only [profileKernel_uniformOn] at h1
    replace h1 := h1 ((Matrix.isUniformlyPrimitive_toKernel_iff hs.nonneg).2
      hs.isUniformlyPrimitive) measurable_zero (by simp) hy0 hy0 hm.norm_le hv
      hs.integral_abs_sub_le (by simpa using ht) i
    rw [sub_self, norm_zero, zero_add] at h1
    rw [le_div_iff₀ (by positivity)]
    have h2 : max 1 (y ^ 3) ≤ Y ^ 3 := max_le (one_le_pow₀ hY) (by gcongr)
    calc _ ≤ K * t * Y ^ 3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ _ := by nlinarith
  · have h1 := norm_solution_profile_sub_le_of_two_mul_le hP hP' (a := 0) measurable_zero hy0
      (by
        have h2 : √(2 * C.toNNReal) ≤ y := by linarith
        have h3 := (Real.sqrt_le_left hy.le).1 h2
        simpa using h3) hs.integral_abs_sub_le i
    simp only [profileKernel_uniformOn] at h1
    have hy1 : 1 ≤ y ^ 3 := one_le_pow₀ (hY.trans hyY)
    rw [max_eq_right hy1]
    refine h1.trans ?_
    have e : ((τ : ℂ) + y * Complex.I).im = y := by simp
    rw [e]
    gcongr
    exact le_add_of_nonneg_left (by positivity)

omit [DecidableEq n] in
private theorem integrable_abs_sub_densityOfStates (h0 : ∀ i j, 0 ≤ s i j)
    (hC : ∀ i j, s i j ≤ C / Fintype.card n) (E : ℝ) :
    Integrable (fun t ↦ |t - E|) (densityOfStates s.toKernel 0 (uniformOn univ)) := by
  have h1 := densityOfStates_compl_Icc (κ := s.toKernel) (a := 0) (A := 0) (M := C)
    measurable_zero (by simp) (fun i ↦ by
      have : Nonempty n := ⟨i⟩
      rw [Matrix.measureReal_toKernel_univ h0]
      refine (Finset.sum_le_sum fun j _ ↦ hC i j).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)]) (uniformOn univ)
  refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (2 * √C + |E|)
    (measure_mono_null (fun t ht ↦ ?_) h1)
  simp only [mem_compl_iff, mem_ofPred_eq, Real.norm_eq_abs, abs_abs, not_le, mem_Icc,
    zero_add] at ht ⊢
  intro h
  linarith [abs_sub t E, abs_le.2 h]

/-- **The density of states near a point of the bulk.** Let `ϱ` be the density for `s` at the bulk point `τ`,
and let `F'` be the distribution function of the density of states of a perturbation `s'` of size `t`.
Then `F' y - F' x = (ϱ + O(|x - τ| + |y - τ| + t)) (y - x)` for `x ≤ y` near `τ`, and `F' τ` differs from the
value for `s` by `O(t)`. For `s' = s` the first statement says that the density is Lipschitz at `τ`. -/
@[blueprint "thm:bulk-density-perturbation"
  (title := /-- The density of states near a point of the bulk -/)
  (statement := /-- For all $C,p,L$ and $r,\delta>0$ there are $w,K>0$ such that the following holds. Let $s'$ be a perturbation of $s$ of size $t\le w$ at the bulk point $\tau$, \cref{def:qve-bulk-perturbation}. Let $F,F'$ be the distribution functions of the densities of states of $s$ and $s'$, \cref{def:density-of-states}, and $\varrho=\rho(\tau)$ the density for $s$ at $\tau$, \cref{def:qve-density-at}. Then $\frac r\pi\le\varrho\le K$, $|F'(\tau)-F(\tau)|\le Kt$, and $|F'(y)-F'(x)-\varrho(y-x)|\le K(|x-\tau|+|y-\tau|+t)(y-x)$ for $\tau-w\le x\le y\le\tau+w$. -/)
  (proof := /-- The transforms of the densities of states are the averages of the solutions, \cref{thm:density-of-states-transform}. The second statement follows from \cref{thm:qve-bulk-dependence,lem:distribution-function-vertical-decay}, where the first moments are finite by \cref{cor:density-of-states-support} and the transform for $s$ is bounded by \cref{prop:qve-bulk-point-bounds}. The others follow from \cref{prop:qve-bulk-boundary-value,lem:transform-near-density,lem:mass-of-almost-constant-transform}. Here $t\ge0$ by \cref{lem:bulk-perturbation-size-nonneg}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_densityOfStates_Iic_sub_le (C p : ℝ) (L : ℕ) {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) :
    ∃ w K : ℝ, 0 < w ∧ 0 < K ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] {s s' : Matrix n n ℝ} {τ t : ℝ},
      IsBulkPerturbation s s' C p L r δ τ t → t ≤ w →
      (Real.pi⁻¹ * r ≤ densityAt s.toKernel 0 (uniformOn univ) τ ∧
        densityAt s.toKernel 0 (uniformOn univ) τ ≤ K) ∧
      |(densityOfStates s'.toKernel 0 (uniformOn univ)).real (Iic τ) -
        (densityOfStates s.toKernel 0 (uniformOn univ)).real (Iic τ)| ≤ K * t ∧
      ∀ x y : ℝ, |x - τ| ≤ w → |y - τ| ≤ w → x ≤ y →
        |(densityOfStates s'.toKernel 0 (uniformOn univ)).real (Iic y) -
          (densityOfStates s'.toKernel 0 (uniformOn univ)).real (Iic x) -
            densityAt s.toKernel 0 (uniformOn univ) τ * (y - x)| ≤
          K * (|x - τ| + |y - τ| + t) * (y - x) := by
  obtain ⟨c₁, K₁, hc₁, hK₁, h1⟩ :=
    exists_forall_norm_solution_sub_extendedSolution_le_of_isBulkPerturbation.{u} C p L hr hδ
  obtain ⟨c₂, K₂, hc₂, hK₂, h2⟩ :=
    exists_forall_norm_solution_sub_le_of_isBulkPerturbation.{u} C p L hr hδ
  obtain ⟨r₁, Φ, hr₁, hbd⟩ := exists_forall_isBulkPoint_bounds.{u} C p L hr hδ one_pos
  have hπ := Real.pi_pos
  refine ⟨min (c₁ / 3) c₂, K₁ + 20 * Real.pi * K₂, by positivity, by positivity,
    fun {n _ _ _ _ s s' τ t} hs ht ↦ ?_⟩
  have := hs.isBulkPoint.nonempty hr
  have ht0 := hs.nonneg_size hr
  obtain ⟨hz, hϱ, hϱ'⟩ := h1 hs
  have hT (s : Matrix n n ℝ) {z : ℂ} (hz : 0 < z.im) := resolventTransform_densityOfStates
    (κ := s.toKernel) (a := 0) measurable_zero (uniformOn univ) hz
  refine ⟨⟨hϱ, hϱ'.trans (le_add_of_nonneg_right (by positivity))⟩, ?_, fun x y hx hy hxy ↦ ?_⟩
  · refine (abs_measureReal_Iic_sub_le_of_decay (B := K₂ * t) (Φ := Φ) (by positivity)
      (integrable_abs_sub_densityOfStates hs.nonneg' hs.le_div_card' τ)
      (integrable_abs_sub_densityOfStates hs.nonneg hs.le_div_card τ) (fun y hy ↦ ?_)
      fun y hy ↦ ?_).trans ?_
    · have hy0 : 0 < ((τ : ℂ) + y * Complex.I).im := by simpa using hy
      rw [hT s' hy0, hT s hy0, ← integral_sub .of_finite .of_finite]
      simpa using norm_integral_le_of_norm_le_const (μ := uniformOn (univ : Set n))
        (.of_forall fun i ↦ h2 hs (ht.trans (min_le_right _ _)) i y hy)
    · have hy0 : 0 < ((τ : ℂ) + y * Complex.I).im := by simpa using hy.1
      have hm := (hbd (z := τ + y * Complex.I) hs.nonneg hs.isUniformlyPrimitive hs.le_div_card
        hs.symm hy0 (by simpa using hy.2) (by simpa using hs.isBulkPoint)).2.1
      rw [hT s hy0]
      refine (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans ?_)
      simpa using norm_integral_le_of_norm_le_const (μ := uniformOn (univ : Set n))
        (.of_forall hm.norm_le)
    · nlinarith [mul_nonneg hK₁.le ht0]
  · have hw := min_le_left (c₁ / 3) c₂
    have h3 := abs_measureReal_Iic_sub_le_of_im
      (μ := densityOfStates s'.toKernel 0 (uniformOn univ)) (η₁ := c₁ / 3) (K := K₁)
      (A := Real.pi * densityAt s.toKernel 0 (uniformOn univ) τ)
      (ε := K₁ * (|x - τ| + |y - τ| + t)) hxy (by positivity) fun u hu η hη ↦ ?_
    · rw [inv_mul_cancel_left₀ hπ.ne'] at h3
      refine h3.trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hxy))
      have h4 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
      have h5 : 0 ≤ |x - τ| + |y - τ| + t := by positivity
      nlinarith [mul_nonneg hK₁.le h5, mul_nonneg (mul_nonneg hπ.le hK₂.le) h5,
        mul_le_mul_of_nonneg_right h4 (mul_nonneg hK₁.le h5)]
    · have hη0 : 0 < ((u : ℂ) + η * Complex.I).im := by simpa using hη.1
      have h4 : |u - τ| ≤ max |x - τ| |y - τ| :=
        abs_le_max_abs_abs (by linarith [hu.1]) (by linarith [hu.2])
      have h5 : ‖(u : ℂ) + η * Complex.I - τ‖ ≤ |u - τ| + η := by
        rw [add_sub_right_comm]
        refine (norm_add_le _ _).trans_eq ?_
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        simp [abs_of_pos hη.1]
      have h6 : max |x - τ| |y - τ| ≤ c₁ / 3 := (max_le hx hy).trans hw
      have h7 : max |x - τ| |y - τ| ≤ |x - τ| + |y - τ| :=
        max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)
      refine abs_im_resolventTransform_sub_le hη0 fun i ↦
        (hz i _ hη0 (by linarith [hη.2])).trans ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hK₁.le

/-- **A lower bound for the density near a point of the bulk**, uniformly for all small perturbations. By
`QVE.IsBulkPoint.of_smul_volume_le` all points of the interval are in the bulk for `s'`. -/
@[blueprint "cor:bulk-density-lower"
  (title := /-- A lower bound for the density near a point of the bulk -/)
  (statement := /-- For all $C,p,L$ and $r,\delta>0$ there is $w>0$ such that the following holds. Let $s'$ be a perturbation of $s$ of size $t\le w$ at the bulk point $\tau$, \cref{def:qve-bulk-perturbation}. On $[\tau-w,\tau+w]$ the density of states of $s'$, \cref{def:density-of-states}, is at least $\frac r{2\pi}$ times Lebesgue measure. -/)
  (proof := /-- By \cref{thm:bulk-density-perturbation} intervals near $\tau$ have at least this mass. Now use \cref{lem:measure-le-of-balls}. -/)
  (latexEnv := "corollary")]
theorem exists_forall_smul_volume_le_densityOfStates (C p : ℝ) (L : ℕ) {r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) :
    ∃ w : ℝ, 0 < w ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] {s s' : Matrix n n ℝ} {τ t : ℝ},
      IsBulkPerturbation s s' C p L r δ τ t → t ≤ w →
      ENNReal.ofReal (Real.pi⁻¹ * r / 2) • volume.restrict (Icc (τ - w) (τ + w)) ≤
        densityOfStates s'.toKernel 0 (uniformOn univ) := by
  obtain ⟨w, K, hw, hK, h⟩ := exists_forall_abs_densityOfStates_Iic_sub_le.{u} C p L hr hδ
  have hπ := Real.pi_pos
  have hw' : 0 < min (w / 2) (Real.pi⁻¹ * r / 2 / (5 * K)) := by positivity
  refine ⟨_, hw', fun {n _ _ _ _ s s' τ t} hs ht ↦ ?_⟩
  set w' := min (w / 2) (Real.pi⁻¹ * r / 2 / (5 * K))
  have := hs.isBulkPoint.nonempty hr
  have hww : w' ≤ w / 2 := min_le_left _ _
  have hwK : w' * (5 * K) ≤ Real.pi⁻¹ * r / 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨⟨hϱ, -⟩, -, hF⟩ := h hs (by linarith)
  set μ := densityOfStates s'.toKernel 0 (uniformOn univ)
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [smul_apply, Measure.restrict_apply hA, ← smul_apply]
  refine (measure_le_of_eventually_closedBall_le (ν := μ) fun x hx ↦ ?_).trans
    (measure_mono inter_subset_left)
  filter_upwards [Ioc_mem_nhdsGT hw'] with η hη
  have h1 : |x - τ| ≤ w' := abs_le.2 ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
  have h2 : |x - η - τ| ≤ 2 * w' := by
    rw [sub_right_comm]; exact (abs_sub _ _).trans (by rw [abs_of_pos hη.1]; linarith [hη.2])
  have h3 : |x + η - τ| ≤ 2 * w' := by
    rw [add_sub_right_comm]; exact (abs_add_le _ _).trans (by rw [abs_of_pos hη.1]; linarith [hη.2])
  have h4 := (abs_le.1 (hF (x - η) (x + η) (by linarith) (by linarith) (by linarith [hη.1]))).1
  have h5 : K * (|x - η - τ| + |x + η - τ| + t) ≤ Real.pi⁻¹ * r / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add h2 h3) ht) hK.le]
  have h6 : Real.pi⁻¹ * r / 2 * (x + η - (x - η)) ≤
      μ.real (Iic (x + η)) - μ.real (Iic (x - η)) := by
    have h7 : 0 ≤ x + η - (x - η) := by linarith [hη.1]
    nlinarith [mul_le_mul_of_nonneg_right h5 h7, mul_le_mul_of_nonneg_right hϱ h7]
  have h7 : μ.real (Iic (x + η)) - μ.real (Iic (x - η)) ≤ μ.real (Metric.closedBall x η) := by
    have h8 : Iic (x + η) ⊆ Icc (x - η) (x + η) ∪ Iic (x - η) := fun u hu ↦
      (le_total u (x - η)).elim .inr fun h ↦ .inl ⟨h, hu⟩
    rw [Real.closedBall_eq_Icc, sub_le_iff_le_add]
    exact (measureReal_mono h8).trans (measureReal_union_le _ _)
  rw [smul_apply, Real.volume_closedBall, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_of_le_toReal (le_trans (le_of_eq (by ring)) (h6.trans h7))

/-- **The density is Lipschitz near a point of the bulk, and depends on the matrix in a Lipschitz way.** Let
`s'` be a perturbation of `s` of size `t` at the bulk point `τ`. If `s'` is uniformly primitive, its density
at `x` differs from the density for `s` at `τ` by at most `K (|x - τ| + t)`. The constants do not depend on
the constants `p'` and `L'` of `s'`. For `s' = s` and `t = 0` see `QVE.IsBulkPoint.isBulkPerturbation`. -/
@[blueprint "thm:density-at-lipschitz"
  (title := /-- The density is Lipschitz near a point of the bulk -/)
  (statement := /-- For all $C,p,L$ and $r,\delta>0$ there are $w,K>0$ such that the following holds. Let $s'$ be a perturbation of $s$ of size $t\le w$ at the bulk point $\tau$, \cref{def:qve-bulk-perturbation}, and let $s'$ be uniformly primitive with some constants $p',L'$, \cref{def:matrix-uniformly-primitive}, where $L'=1$ or $|\tau|\ge\delta$. Then the densities of \cref{def:qve-density-at} for $s$ and $s'$ satisfy $|\rho'(x)-\rho(\tau)|\le K(|x-\tau|+t)$ for $|x-\tau|\le w$. -/)
  (proof := /-- By \cref{cor:bulk-density-lower,lem:qve-bulk-point-of-density} the point $x$ is in the bulk for $s'$, so that $\pi\rho'(x)$ is the limit of the imaginary part of the transform at $x+i\eta$, \cref{cor:qve-density-at-limit}. This is close to $\pi\rho(\tau)$ by \cref{prop:qve-bulk-boundary-value,lem:transform-near-density}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_densityAt_sub_le (C p : ℝ) (L : ℕ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    ∃ w K : ℝ, 0 < w ∧ 0 < K ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] {s s' : Matrix n n ℝ} {τ t p' : ℝ} {L' : ℕ},
      IsBulkPerturbation s s' C p L r δ τ t → t ≤ w → s'.IsUniformlyPrimitive p' L' →
      (L' = 1 ∨ δ ≤ |τ|) → ∀ x : ℝ, |x - τ| ≤ w →
        |densityAt s'.toKernel 0 (uniformOn univ) x - densityAt s.toKernel 0 (uniformOn univ) τ| ≤
          K * (|x - τ| + t) := by
  obtain ⟨c, K, hc, hK, h⟩ :=
    exists_forall_norm_solution_sub_extendedSolution_le_of_isBulkPerturbation.{u} C p L hr hδ
  obtain ⟨w, hw, hd⟩ := exists_forall_smul_volume_le_densityOfStates.{u} C p L hr hδ
  have hπ := Real.pi_pos
  refine ⟨min (min (c / 3) w) (δ / 2), K, by positivity, hK, ?_⟩
  intro n _ _ _ _ s s' τ t p' L' hs ht hp' hL x hx
  have := hs.isBulkPoint.nonempty hr
  obtain ⟨⟨htc, htw⟩, -⟩ := (le_min_iff.1 ht).imp_left le_min_iff.1
  obtain ⟨⟨hxc, hxw⟩, hxδ⟩ := (le_min_iff.1 hx).imp_left le_min_iff.1
  have hx' := abs_le.1 hxw
  have hb := (IsBulkPoint.of_smul_volume_le (L := L') (δ := δ / 2) (by linarith) (hd hs htw)
    (τ := x) ⟨by linarith, by linarith⟩ (hL.imp_right fun h ↦ by
      linarith [abs_sub_abs_le_abs_sub τ x, abs_sub_comm τ x])).tendsto_im_resolventTransform
    (by positivity) (by positivity) hs.nonneg' hp' hs.le_div_card' hs.symm'
  have h1 := (hb.sub_const (Real.pi * densityAt s.toKernel 0 (uniformOn univ) τ)).abs
  have h2 : Tendsto (fun η : ℝ ↦ K * (|x - τ| + η + t)) (𝓝[>] 0) (𝓝 (K * (|x - τ| + 0 + t))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h3 := le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [Ioc_mem_nhdsGT (show 0 < c / 3 by positivity)] with η hη
    have hη0 : 0 < ((x : ℂ) + η * Complex.I).im := by simpa using hη.1
    have h5 : ‖(x : ℂ) + η * Complex.I - τ‖ ≤ |x - τ| + η := by
      rw [add_sub_right_comm]
      refine (norm_add_le _ _).trans_eq ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      simp [abs_of_pos hη.1]
    exact abs_im_resolventTransform_sub_le hη0 fun i ↦
      ((h hs).1 i _ hη0 (by linarith [hη.2])).trans (by gcongr))
  rw [add_zero, ← mul_sub, abs_mul, abs_of_pos hπ] at h3
  refine le_trans ?_ h3
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])

/-- **The density of states has the density `QVE.densityAt` near a point of the bulk.** The size of the
neighbourhood depends only on the constants. -/
@[blueprint "thm:bulk-density-of-states-density"
  (title := /-- The Lebesgue density of the density of states in the bulk -/)
  (statement := /-- For all $C,p,L$ and $r,\delta>0$ there is $w>0$ such that the following holds. Let $s$ be a symmetric $N\times N$ matrix with $0\le s_{ij}\le C/N$ that is uniformly primitive with constants $p,L$, \cref{def:matrix-uniformly-primitive}, and let $\tau$ be in the bulk with constants $r,\delta,L$, \cref{def:qve-bulk-point}. On $(\tau-w,\tau+w)$ the density of states of $s$, \cref{def:density-of-states}, has the density $\rho(x)$ of \cref{def:qve-density-at} with respect to Lebesgue measure. -/)
  (proof := /-- By \cref{cor:bulk-density-lower,lem:qve-bulk-point-of-density}, applied to $s$ as a perturbation of itself, \cref{lem:qve-bulk-perturbation-refl}, all points near $\tau$ are in the bulk. There the imaginary part of the transform tends to $\pi\rho(x)$, \cref{cor:qve-density-at-limit}, and $\rho$ is continuous, \cref{thm:density-at-lipschitz}. Apply \cref{thm:stieltjes-density}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_restrict_densityOfStates_eq (C p : ℝ) (L : ℕ) {r δ : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) :
    ∃ w : ℝ, 0 < w ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {τ : ℝ}, IsBulkPoint s r δ L τ →
      (∀ i j, 0 ≤ s i j) → s.IsUniformlyPrimitive p L → (∀ i j, s i j ≤ C / Fintype.card n) →
      (∀ i j, s i j = s j i) →
      (densityOfStates s.toKernel 0 (uniformOn univ)).restrict (Ioo (τ - w) (τ + w)) =
        (volume.restrict (Ioo (τ - w) (τ + w))).withDensity fun x ↦
          ENNReal.ofReal (densityAt s.toKernel 0 (uniformOn univ) x) := by
  obtain ⟨w₀, hw₀, hd⟩ := exists_forall_smul_volume_le_densityOfStates.{u} C p L hr hδ
  have hπ := Real.pi_pos
  have hr' : 0 < Real.pi⁻¹ * r / 2 / 2 := by positivity
  obtain ⟨w₁, K, hw₁, hK, hl⟩ := exists_forall_abs_densityAt_sub_le.{u} C p L hr' (half_pos hδ)
  refine ⟨min w₀ (δ / 2), by positivity, fun {n _ _ _ _ s τ} hτ h0 hp hC hs ↦ ?_⟩
  set w := min w₀ (δ / 2)
  have := hτ.nonempty hr
  have hb {x : ℝ} (hx : x ∈ Ioo (τ - w) (τ + w)) :
      IsBulkPoint s (Real.pi⁻¹ * r / 2 / 2) (δ / 2) L x := by
    have h1 : w ≤ w₀ := min_le_left _ _
    have h2 : w ≤ δ / 2 := min_le_right _ _
    have h3 : |τ - x| ≤ δ / 2 := abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact .of_smul_volume_le (by linarith) (hd (hτ.isBulkPerturbation h0 hp hC hs) hw₀.le)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ (hτ.eq_one_or_le_abs.imp_right
        fun h ↦ by linarith [abs_sub_abs_le_abs_sub τ x])
  have h := Measure.restrict_eq_withDensity_of_tendsto_im_resolventTransform
    (μ := densityOfStates s.toKernel 0 (uniformOn univ)) (s := Ioo (τ - w) (τ + w))
    (g := fun x ↦ Real.pi * densityAt s.toKernel 0 (uniformOn univ) x) isOpen_Ioo ?_
    fun x hx ↦ (hb hx).tendsto_im_resolventTransform hr' (half_pos hδ) h0 hp hC hs
  · simpa only [inv_mul_cancel_left₀ hπ.ne'] using h
  · refine continuousOn_const.mul fun x hx ↦ ContinuousAt.continuousWithinAt ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
      (g := fun y ↦ K * (|y - x| + 0)) ?_ ?_)
    · filter_upwards [Metric.closedBall_mem_nhds x hw₁] with y hy
      exact hl ((hb hx).isBulkPerturbation h0 hp hC hs) hw₁.le hp (hb hx).eq_one_or_le_abs y
        (by simpa [Real.dist_eq] using hy)
    · exact Continuous.tendsto' (by fun_prop) _ _ (by simp)

end QVE

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.EigenvalueCount
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.QVE.MatrixStability
public import ProbLib.QVE.Measure
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.LocalLaw.RigidityError
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType

import Architect
import ProbLib.Probability.IntervalGrid
import ProbLib.QVE.Finite
import ProbLib.QVE.Regularity.Density
import ProbLib.QVE.Shape.EdgeGap
import ProbLib.QVE.Shape.ShapeTheorem
import ProbLib.QVE.Shape.Support
import ProbLib.QVE.Shape.TwoSidedMass
import ProbLib.QVE.Shape.Zeros
import ProbLib.RandomMatrix.LocalLaw.CountingUniform
import ProbLib.RandomMatrix.LocalLaw.NoEigenvalues
import ProbLib.RandomMatrix.LocalLaw.RigidityOneMatrix
import ProbLib.RandomMatrix.LocalLaw.WholeSpectrum

/-!
# Rigidity of the eigenvalues up to the edges

Let `H` be a Wigner-type matrix of dimension `N` with relative moment bounds, flat and uniformly
primitive variances and a bounded solution. Let `ρ` be its density of states and `v` the
average of the imaginary part of the solution on the real line, which is `π` times the density. For
a point `τ` of the support the eigenvalue that belongs to `τ` is the one whose position from below
is `⌈N * ρ (-∞, τ]⌉`. In decreasing order and from `0` its label is `k` with
`N - k = ⌈N * ρ (-∞, τ]⌉`, as in `ProbLib.RandomMatrix.LocalLaw.Rigidity`. If `ρ (-∞, τ] = 0`, there
is no such label.

As in the other files a gap is an interval `(a, b)` that does not meet the support. It is not
assumed to be maximal. Each theorem holds on one event for all `τ` and all gaps. The reference has
three regimes:

* Inside the support the distance of the eigenvalue to `τ` is at most `N ^ ε` times
  `min {1 / (N (q + v) v), N ^ (-3 / 5)}`, `RandomMatrix.rigidityErrorSize`, where
  `q = min {1, Δ} ^ (1 / 3)` and `Δ` is the length of a gap close to `τ`. Here `τ` has at least the
  distance `RandomMatrix.edgeMargin` to the next gaps.
* At the two extreme edges the distance is at most `N ^ (-2 / 3 + ε)`.
* Near an internal gap the eigenvalue is close to one of the two edges.

For the printed statement of the reference let `[α, β]` be a component of the support, and let `a`
be the upper end of the component below it, or `α - 1` if there is none, and similarly for `b`. The
three regimes cover the support, `RandomMatrix.exists_regime_of_mem_support`: a point of the support
that has less than the margin to an end of its component is close to an internal gap or to an
extreme edge. Every point above the minimum of the support has a label, by
`RandomMatrix.exists_label_of_mem_support`.

The bound near an internal gap `(a, b)` is stated for all `γ > 0` and all gaps whose margin
`m = edgeMargin N γ (b - a)` is at most a constant `δ`. For large `N` these are all gaps if
`γ < 3 / 5`, and all gaps of length bounded below if `γ < 2 / 3`. The components of the support
have a fixed minimal length, so `a - m` and `b + m` are then in the two components next to the gap.
Without a condition of this kind one cannot expect the bound, although the reference does not state
one: if `m` is larger than the component below `a`, then `τ > a - m` can be in the next gap, and its
eigenvalue at the lower edge of that gap, which can be less than `a - 2 m`.

The case of the bulk, which needs no bound for the solution of the quadratic vector equation, is in
`ProbLib.RandomMatrix.LocalLaw.Rigidity`.

## Main statements

* `RandomMatrix.exists_forall_abs_sortedEigenvalues_sub_le_of_subset_support`: the bound at every
  point `τ` such that the interval of the size of the error around `τ` is contained in the support.
* `RandomMatrix.exists_forall_abs_sortedEigenvalues_sub_le_of_edgeMargin`: the bound between two
  gaps.
* `RandomMatrix.exists_forall_abs_sortedEigenvalues_sub_le_of_extreme_edge`: the extreme edges.
* `RandomMatrix.exists_forall_sortedEigenvalues_mem_of_edgeMargin_le`: the internal edges, for gaps
  with small margin.
* `RandomMatrix.exists_regime_of_mem_support`: every point of the support is in one of the regimes.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Corollary 1.11

## Tags

random matrix, rigidity, eigenvalues, spectral edge, spectral gap
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory

namespace RandomMatrix

universe u v

/-- The mass of an interval in terms of the distribution function. -/
private theorem measureReal_uIcc_eq {ρ : Measure ℝ} [IsFiniteMeasure ρ] [NullSingletonClass ρ]
    (x y : ℝ) : ρ.real (Set.uIcc x y) = |ρ.real (Set.Iic y) - ρ.real (Set.Iic x)| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [Set.uIcc_comm, abs_sub_comm]
    exact this y x (le_of_not_ge hxy)
  rw [Set.uIcc_of_le hxy, ← Set.Iic_union_Ioc_eq_Iic hxy,
    measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, add_sub_cancel_left,
    abs_of_nonneg measureReal_nonneg, measureReal_congr Ioc_ae_eq_Icc]

/-- The lower bound for the mass of short intervals, for variance matrices. -/
private theorem exists_forall_mass (C p Φ : ℝ) (L : ℕ) : ∃ δ C' : ℝ, 0 < δ ∧ 1 ≤ C' ∧
    ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
      [Nonempty n] {s : Matrix n n ℝ}, IsVarianceProfileWithBoundedSolution s C p L Φ → ∀ t r : ℝ,
      Set.uIcc t (t + r) ⊆ (densityOfStates s).support →
      |r| ≤ δ → |r| * (averageIm s t + CubicEquation.edgeSize (|QVE.shapeSigma (uniformOn Set.univ)
        (fun i j ↦ Fintype.card n * s i j) 0 t| ^ 3) |r|) ≤
        C' * |(densityOfStates s).real (Set.Iic (t + r)) -
          (densityOfStates s).real (Set.Iic t)| := by
  obtain ⟨δ, C', hδ, hC', h⟩ := QVE.exists_forall_le_measureReal_uIcc.{u} C.toNNReal 0 Φ
    (ENNReal.ofReal p) L
  refine ⟨δ, C', hδ, hC', fun {n _ _ _ _ _ s} hs t r hK hr ↦ ?_⟩
  have g := h hs.hasBoundedSolution_profile
  have g' := QVE.densityOfStates_eq_withDensity_densityAt hs.hasBoundedSolution_profile
  have e (z : ℂ) : ∫ x, (QVE.extendedSolution s.toKernel 0 z x).im ∂uniformOn Set.univ =
      averageIm s z := by rw [averageIm, QVE.averageIm, QVE.profileKernel_uniformOn]
  simp only [QVE.profileKernel_uniformOn, e] at g g'
  have g := g t r hK hr
  set ρ := densityOfStates s
  have : NullSingletonClass ρ := by rw [show ρ = _ from g']; infer_instance
  rwa [inv_mul_le_iff₀ (by linarith), measureReal_uIcc_eq] at g

/-- The density of states of a variance matrix has the properties of `IsRigidityData`. -/
@[blueprint "lem:matrix-rigidity-data"
  (title := /-- The density of states has enough mass in short intervals -/)
  (statement := /-- For all $C,p,\Phi\in\mathbb R$, $L\in\mathbb N$ and $\delta_0>0$ there are $0<\delta\le\delta_0$ and $C'\ge1$ such that for all variance matrices as in \cref{def:matrix-bounded-solution} with constants $C,p,L,\Phi$ the density of states, \cref{def:matrix-density-of-states}, together with the average of \cref{def:matrix-average-im} on the real line, the coefficient $\sigma$ of \cref{def:shape-sigma} and $\delta,C'$, satisfies \cref{def:rigidity-data}. -/)
  (proof := /-- The bounds, the Hölder continuity and the lower bound at a zero are in \cref{lem:matrix-shape-data}, with the sign of $\sigma$ from \cref{lem:shape-data-zero-sign}. The lower bound for the mass is \cref{thm:mass-two-sided}. The intervals that do not meet the support are given by \cref{thm:sigma-gap,thm:edge-sigma-gap-right,thm:edge-sigma-gap-left}, and the intervals of fixed length in the support by \cref{lem:shape-data-interval}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_isRigidityData (C p Φ : ℝ) (L : ℕ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ C' : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ 1 ≤ C' ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [Nonempty n] {s : Matrix n n ℝ},
      IsVarianceProfileWithBoundedSolution s C p L Φ → IsRigidityData (fun x ↦ averageIm s x)
        (fun x ↦ QVE.shapeSigma (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 x)
        (densityOfStates s) δ C' := by
  obtain ⟨δ₁, C₁, hδ₁, hC₁, h₁⟩ := exists_forall_isShapeData_averageIm.{u} C p Φ L
  obtain ⟨δ₂, C₂, hδ₂, hC₂, h₂⟩ := exists_forall_mass.{u} C p Φ L
  have hC₁' : 0 < C₁ := by linarith
  obtain ⟨C₄, hC₄, h₄⟩ := QVE.exists_forall_exists_gap_right.{u} C.toNNReal 0 Φ (ENNReal.ofReal p) L
  obtain ⟨C₅, hC₅, h₅⟩ := QVE.exists_forall_exists_gap_left.{u} C.toNNReal 0 Φ (ENNReal.ofReal p) L
  set δ := min (min 1 δ₀) (min δ₁ (min δ₂ ((δ₁ / C₁) ^ 3 / 2)))
  have hδ : 0 < δ := by positivity
  have d0 : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have d1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have d2 : δ ≤ δ₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have d3 : δ ≤ (δ₁ / C₁) ^ 3 / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C₆, hC₆, h₆⟩ := QVE.exists_forall_abs_shapeSigma_le_gap_add.{u} C.toNNReal 0 Φ
    (ENNReal.ofReal p) L hδ
  refine ⟨δ, C₁ + C₂ + C₄ + C₅ + C₆, hδ, (min_le_left _ _).trans (min_le_right _ _), by linarith,
    fun {n _ _ _ _ _ s} hs ↦ ?_⟩
  have h := h₁ hs
  have g₄ := h₄ hs.hasBoundedSolution_profile
  have g₅ := h₅ hs.hasBoundedSolution_profile
  have g₆ := h₆ hs.hasBoundedSolution_profile
  have e (z : ℂ) : ∫ x, (QVE.extendedSolution s.toKernel 0 z x).im ∂uniformOn Set.univ =
      averageIm s z := by rw [averageIm, QVE.averageIm, QVE.profileKernel_uniformOn]
  simp only [QVE.profileKernel_uniformOn, e] at g₄ g₅ g₆
  have hCle {C₀ x : ℝ} (hC₀ : C₀ ≤ C₁ + C₂ + C₄ + C₅ + C₆) (hx : 0 ≤ x) :
      C₀ * x ≤ (C₁ + C₂ + C₄ + C₅ + C₆) * x := mul_le_mul_of_nonneg_right hC₀ hx
  have hm {x : ℝ} (hx : 0 ≤ x) : 0 ≤ min 1 x ^ (3⁻¹ : ℝ) :=
    Real.rpow_nonneg (le_min zero_le_one hx) _
  refine ⟨hδ, d0, by linarith, fun x ↦ h.nonneg _ (by simp), fun x ↦ (h.le _ (by simp)).trans
    (by linarith), fun x y ↦ ?_, fun e' t hK hv ht ↦ ?_, fun t r hK hr ↦ ?_, fun t ht ↦ ?_,
    fun x b hx hb hg ↦ ?_, fun x b hx hb hg ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 := (abs_le.1 (h.abs_sub_le x y (by simp) (by simp))).2
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [hCle (C₀ := C₁) (by linarith) (Real.rpow_nonneg (abs_nonneg (x - y)) 3⁻¹)]
  · have h1 := (h.edge e' (hK Set.left_mem_uIcc) hv t (by simp) (by simpa using ht.trans d1)).2
      (.inl (by simpa using h.sigma_mul_nonneg hv hK))
    rw [Complex.norm_real, Real.norm_eq_abs, inv_mul_le_iff₀
      (by linarith), ← Complex.ofReal_add] at h1
    exact h1.trans (hCle (by linarith) (h.nonneg _ (by simp)))
  · exact (h₂ hs t r hK (hr.trans d2)).trans (hCle (by linarith) (abs_nonneg _))
  · obtain ⟨c, d, h1, h2, h3, h4, h5⟩ := g₆ t ht
    refine ⟨c, d, h1, h2, h3, h4, h5.trans (hCle (by linarith) ?_)⟩
    exact add_nonneg (hm (sub_nonneg.2 h1)) (h.nonneg _ (by simp))
  · obtain ⟨h1, b', h2, h3, h4⟩ := g₄ x b hx hb hg
    exact ⟨h1, b', h2, h3, h4.trans (hCle (by linarith) (hm (by linarith)))⟩
  · obtain ⟨h1, b', h2, h3, h4⟩ := g₅ x b hx hb hg
    exact ⟨h1, b', h2, h3, h4.trans (hCle (by linarith) (hm (by linarith)))⟩
  · obtain ⟨c, hc, hcK⟩ := h.exists_Icc_subset ht
    refine ⟨max c (t - δ), ⟨max_le hc.1 (by linarith), by linarith [le_max_right c (t - δ)]⟩,
      (Set.Icc_subset_Icc (le_max_left _ _) ?_).trans hcK⟩
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith) (by linarith [hc.2])

/-- The conditions on the dimension hold for all large dimensions. -/
private theorem exists_forall_isLarge {ε γ δ C : ℝ} (hε : 0 < ε) (hε1 : ε < 3 / 5) (hεγ : ε ≤ γ)
    (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → IsRigidityDimension N ε δ C ∧
      2 * C ^ 9 * ((N : ℝ) ^ ε) ^ 7 ≤ ((N : ℝ) ^ γ) ^ 9 := by
  have h1 {b : ℝ} (hb : 0 < b) (K : ℝ) : ∀ᶠ N : ℕ in atTop, K < (N : ℝ) ^ b :=
    ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop K
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop 1, h1 (by positivity : 0 < ε / 5) (7776 * C ^ 11),
    h1 (by linarith : 0 < 3 / 5 - ε) (2 / δ), h1 hε (2 * C ^ 9)] with N hN h2 h3 h4
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  refine ⟨⟨hN1, h2, ?_⟩, ?_⟩
  · rw [← Real.rpow_add hN0, show ε + -(3 / 5) = -(3 / 5 - ε) by ring, Real.rpow_neg hN0.le,
      show δ / 2 = (2 / δ)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by positivity) h3.le
  · have h5 : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN1 hε.le
    have h6 : (N : ℝ) ^ ε ≤ (N : ℝ) ^ γ := Real.rpow_le_rpow_of_exponent_le hN1 hεγ
    calc 2 * C ^ 9 * ((N : ℝ) ^ ε) ^ 7 ≤ (N : ℝ) ^ ε * ((N : ℝ) ^ ε) ^ 7 := by gcongr
      _ = ((N : ℝ) ^ ε) ^ 8 := by ring
      _ ≤ ((N : ℝ) ^ ε) ^ 9 := pow_le_pow_right₀ h5 (by norm_num)
      _ ≤ _ := by gcongr

/-- All inputs for one random matrix: the properties of the density of states and the bound for the
counting function on one event. -/
@[blueprint "lem:rigidity-inputs"
  (title := /-- The inputs of the rigidity bound -/)
  (statement := /-- For all $C,p,\Phi\in\mathbb R$ and $L\in\mathbb N$ there are $\delta>0$ and $C'\ge1$ such that for all $\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, and let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, such that the solution for the variance matrix is bounded by $\Phi$, \cref{def:matrix-solution-bounded}. Then the density of states satisfies \cref{def:rigidity-data} with $\delta,C'$, and with probability at least $1-N^{-D}$ the ordered eigenvalues, \cref{def:sorted-eigenvalues}, satisfy \cref{def:rigidity-counting} with $\varepsilon,\delta$. -/)
  (proof := /-- The first part is \cref{lem:matrix-rigidity-data}. The second part is \cref{thm:counting-gap-uniform} with $\frac\varepsilon5$ in place of $\varepsilon$, and \cref{lem:ordered-eigenvalue-le}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_isCounted (C p Φ : ℝ) (L : ℕ) : ∃ δ C' : ℝ, 0 < δ ∧ 1 ≤ C' ∧
    ∀ {ε D : ℝ}, 0 < ε → 0 < D → ∀ μ : ℕ → ℝ,
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ →
      SolutionBoundedBy (varianceMatrix H P) Φ →
      N₀ ≤ Fintype.card n → Nonempty n ∧
      (∃ σ, IsRigidityData (fun x ↦ averageIm (varianceMatrix H P) x) σ
        (densityOfStates (varianceMatrix H P)) δ C') ∧ ∃ F : Ω → ℝ → ℝ,
      P {ω | HasCountingBound (H ω).sortedEigenvalues (F ω)
        (fun x ↦ averageIm (varianceMatrix H P) x) (densityOfStates (varianceMatrix H P)) ε δ}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨δ₀, hδ₀, hcount⟩ := exists_forall_forall_abs_eigenvalueCount_sub_le.{u, v} C p Φ L
  obtain ⟨δ, C', hδ, hδδ, hC', hdata⟩ := exists_forall_isRigidityData.{u} C p Φ L (half_pos hδ₀)
  refine ⟨δ, C', hδ, hC', fun {ε D} hε hD μ ↦ ?_⟩
  obtain ⟨N₀, h⟩ := hcount (by positivity : 0 < ε / 5) hD μ
  refine ⟨N₀ ⊔ 1, fun {n Ω _ _ _ _ _ P H} hH hb hN ↦ ?_⟩
  have hne : Nonempty n := Fintype.card_pos_iff.1 (le_sup_right.trans hN)
  have hA (ω : Ω) := hH.isWignerType.isHermitian ω
  refine ⟨hne, ⟨_, hdata (hH.isVarianceProfileWithBoundedSolution hb)⟩,
    fun ω E ↦ ((hA ω).eigenvalueCount (Set.Iic E) : ℝ), ?_⟩
  refine (measure_mono (Set.compl_subset_compl.2 ?_)).trans (h hH hb (le_sup_left.trans hN))
  refine fun ω hω ↦ ⟨sortedEigenvalues_antitone _, fun k E ↦ ?_, fun a b E hab hg h1 h2 ↦
    hω a b E hab hg (by linarith) (by linarith)⟩
  rw [(hA ω).sortedEigenvalues_eq, (hA ω).eigenvalues₀_le_iff]
  change _ ↔ (Fintype.card n : ℝ) ≤ (k : ℕ) + ((hA ω).eigenvalueCount (Set.Iic E) : ℝ)
  exact_mod_cast Iff.rfl

/-- The absence of eigenvalues in gaps, for the ordered eigenvalues. -/
private theorem exists_forall_sortedEigenvalues_notMem_gap (C p Φ : ℝ) (L : ℕ) {γ D : ℝ}
    (hγ : 0 < γ) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ →
      SolutionBoundedBy (varianceMatrix H P) Φ →
      N₀ ≤ Fintype.card n →
      P {ω | ∀ a b : ℝ, a < b → (∀ t ∈ Set.Ioo a b, t ∉
          (densityOfStates (varianceMatrix H P)).support) →
          ∀ k, (H ω).sortedEigenvalues k ∉
            Set.Ioo (a + (Fintype.card n : ℝ) ^ (γ - 2 / 3) * min 1 (b - a) ^ (-3⁻¹ : ℝ))
              (b - (Fintype.card n : ℝ) ^ (γ - 2 / 3) * min 1 (b - a) ^ (-3⁻¹ : ℝ))}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨N₀, h⟩ := exists_forall_eigenvalues_notMem_gap.{u, v} C p Φ L hγ hD μ
  refine ⟨N₀, fun {n Ω _ _ _ _ _ P H} hH hb hN ↦ ?_⟩
  refine (measure_mono (Set.compl_subset_compl.2 ?_)).trans (h hH hb hN)
  intro ω hω a b hab hg k
  rw [(hH.isWignerType.isHermitian ω).sortedEigenvalues_eq]
  have := hω a b hab hg (Fintype.equivOfCardEq (Fintype.card_fin _) k)
  rwa [IsHermitian.eigenvalues, Equiv.symm_apply_apply] at this

/-- **Rigidity inside the support.** Let `H` be a Wigner-type matrix of dimension `N ≥ N₀` with a
flat and uniformly primitive variance matrix and relative moment bounds, such that the solution of
the quadratic vector equation is bounded by `Φ` on the upper half-plane. Then with probability at
least `1 - N ^ (-D)` the following holds for all `τ` and all intervals `(a, b)`, `a ≤ b`, that do
not meet the support and have distance at most `δ` to `τ`. Let
`t = N ^ ε * rigidityErrorSize N (min {1, b - a} ^ (1 / 3)) v(τ)`. If `[τ - t, τ + t]` is contained
in the support, then the eigenvalue that belongs to `τ` is at distance at most `t` from `τ`. With
`a = b = τ` the interval is empty, and the bound is `N ^ ε * min {1 / (N v(τ) ^ 2), N ^ (-3 / 5)}`.
-/
@[blueprint "thm:rigidity-in-support"
  (title := /-- Rigidity inside the support -/)
  (statement := /-- For all $C,p,\Phi\in\mathbb R$ and $L\in\mathbb N$ there is $\delta>0$ such that for all $\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, and let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, such that the solution for the variance matrix is bounded by $\Phi$, \cref{def:matrix-solution-bounded}. Let $\rho$ be the density of states of the variance matrix, \cref{def:matrix-density-of-states}, with support $K$, let $v$ be the average of \cref{def:matrix-average-im} on the real line, and let $\lambda_0\ge\lambda_1\ge\dots$ be the eigenvalues of $H$, \cref{def:sorted-eigenvalues}. Then, with probability at least $1-N^{-D}$, the following holds for all $\tau\in\mathbb R$ and all intervals $(a,b)$, $a\le b$, that do not meet $K$ and satisfy $a-\delta\le\tau\le b+\delta$. Let $t=N^\varepsilon E_N(\min\{1,b-a\}^{1/3},v(\tau))$, \cref{def:rigidity-error}. If $[\tau-t,\tau+t]\subseteq K$ and $N-k=\lceil N\rho((-\infty,\tau])\rceil$, then $|\lambda_k-\tau|\le t$. -/)
  (proof := /-- The bound increases with $\varepsilon$, so we can suppose that $\varepsilon$ is small. By \cref{lem:rigidity-inputs} there is an event of probability at least $1-N^{-D}$ on which the assumptions of \cref{lem:rigidity-between-ends} hold for large $N$. Apply it with $\alpha=\tau-t$ and $\beta=\tau+t$, and with the given interval $(a,b)$ for $q_1$, $q_2$ and $q$. The error is positive, \cref{lem:rigidity-error-pos}. The main idea of that lemma is that the mass of $[\tau,\tau+t]$, multiplied by $N$, is larger than the error of the counting function. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_sortedEigenvalues_sub_le_of_subset_support (C p Φ : ℝ) (L : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ε D : ℝ}, 0 < ε → 0 < D → ∀ μ : ℕ → ℝ,
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ →
      SolutionBoundedBy (varianceMatrix H P) Φ →
      N₀ ≤ Fintype.card n →
      P {ω | ∀ a b τ : ℝ, a ≤ b → (∀ t ∈ Set.Ioo a b, t ∉
          (densityOfStates (varianceMatrix H P)).support) →
          a - δ ≤ τ → τ ≤ b + δ →
          Set.Icc (τ - (Fintype.card n : ℝ) ^ ε * rigidityErrorSize (Fintype.card n)
              (min 1 (b - a) ^ (3⁻¹ : ℝ)) (averageIm (varianceMatrix H P) τ))
            (τ + (Fintype.card n : ℝ) ^ ε * rigidityErrorSize (Fintype.card n)
              (min 1 (b - a) ^ (3⁻¹ : ℝ)) (averageIm (varianceMatrix H P) τ)) ⊆
            (densityOfStates (varianceMatrix H P)).support →
          ∀ k : Fin (Fintype.card n), (Fintype.card n : ℤ) - k =
            ⌈Fintype.card n * (densityOfStates (varianceMatrix H P)).real (Set.Iic τ)⌉ →
          |(H ω).sortedEigenvalues k - τ| ≤ (Fintype.card n : ℝ) ^ ε * rigidityErrorSize
            (Fintype.card n) (min 1 (b - a) ^ (3⁻¹ : ℝ)) (averageIm (varianceMatrix H P) τ)}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨δ, C', hδ, hC', h⟩ := exists_forall_isCounted.{u, v} C p Φ L
  refine ⟨δ, hδ, fun {ε D} hε hD μ ↦ ?_⟩
  set ε' := min ε (1 / 5)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  obtain ⟨N₁, h1⟩ := h hε' hD μ
  obtain ⟨N₂, h2⟩ := exists_forall_isLarge (C := C') hε'
    ((min_le_right _ _).trans_lt (by norm_num)) le_rfl hδ
  refine ⟨N₁ ⊔ N₂, fun {n Ω _ _ _ _ _ P H} hH hb hN ↦ ?_⟩
  obtain ⟨hne, ⟨σ, hdata⟩, F, hF⟩ := h1 hH hb (le_sup_left.trans hN)
  have hL := (h2 _ (le_sup_right.trans hN)).1
  have hN0 : (0 : ℝ) < Fintype.card n := by linarith [hL.one_le]
  refine (measure_mono (Set.compl_subset_compl.2 ?_)).trans hF
  intro ω hω a b τ hab hg h3 h4 hK k hk
  have hq : min 1 (b - a) ^ (3⁻¹ : ℝ) ∈ gapRoots (densityOfStates (varianceMatrix H P)) δ τ :=
    ⟨a, b, hab, h3, h4, hg, rfl⟩
  have hle : (Fintype.card n : ℝ) ^ ε' * rigidityErrorSize (Fintype.card n)
      (min 1 (b - a) ^ (3⁻¹ : ℝ)) (averageIm (varianceMatrix H P) τ) ≤
      (Fintype.card n : ℝ) ^ ε * rigidityErrorSize (Fintype.card n)
        (min 1 (b - a) ^ (3⁻¹ : ℝ)) (averageIm (varianceMatrix H P) τ) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL.one_le (min_le_left _ _))
      (rigidityErrorSize_pos hN0).le
  exact ((hdata.abs_sub_le_of_ends hω hL hK ⟨_, hq, by simpa using hle⟩
    ⟨_, hq, by simpa using hle⟩ hk).1 _ hq).trans hle

/-- **Rigidity between two gaps.** Assume flat, uniformly primitive variances, relative
moment bounds and a bounded solution as in
`RandomMatrix.exists_forall_abs_sortedEigenvalues_sub_le_of_subset_support`. Let `[α, β]` be
contained in the support, and let `(a, α)` and `(β, b)` not meet the support. If the distances of
`τ ∈ [α, β]` to `α` and `β` are at least `edgeMargin N γ (α - a)` and `edgeMargin N γ (b - β)`, then
the bound holds for `τ`, for every interval `(c, d)` close to `τ` that does not meet the support, in
particular for `(a, α)` and `(β, b)` if they are close. For the first and the last component take
`a = α - 1` and `b = β + 1`. -/
@[blueprint "thm:rigidity-between-gaps"
  (title := /-- Rigidity between two gaps -/)
  (statement := /-- For all $C,p,\Phi\in\mathbb R$ and $L\in\mathbb N$ there is $\delta>0$ such that for all $\gamma,\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, and let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, such that the solution for the variance matrix is bounded by $\Phi$, \cref{def:matrix-solution-bounded}. Let $\rho$ be the density of states of the variance matrix, \cref{def:matrix-density-of-states}, with support $K$, let $v$ be the average of \cref{def:matrix-average-im} on the real line, and let $\lambda_0\ge\lambda_1\ge\dots$ be the eigenvalues of $H$, \cref{def:sorted-eigenvalues}. Then, with probability at least $1-N^{-D}$, the following holds for all $a<\alpha$ and $\beta<b$ such that $[\alpha,\beta]\subseteq K$ and $(a,\alpha)$ and $(\beta,b)$ do not meet $K$, and all $\tau$ with $\alpha+\varepsilon_N(\gamma,\alpha-a)\le\tau\le\beta-\varepsilon_N(\gamma,b-\beta)$, \cref{def:edge-margin}. Let $(c,d)$, $c\le d$, be an interval that does not meet $K$ with $c-\delta\le\tau\le d+\delta$, and let $N-k=\lceil N\rho((-\infty,\tau])\rceil$. Then $|\lambda_k-\tau|\le N^\varepsilon E_N(\min\{1,d-c\}^{1/3},v(\tau))$, \cref{def:rigidity-error}. -/)
  (proof := /-- The bound increases with $\varepsilon$, so we can suppose that $\varepsilon\le\gamma$ and that $\varepsilon$ is small. By \cref{lem:rigidity-inputs} there is an event of probability at least $1-N^{-D}$ on which the assumptions of the following lemmas hold for large $N$. The distances of $\tau$ to $\alpha$ and $\beta$ are positive, \cref{lem:edge-margin-pos}. By \cref{lem:rigidity-error-left} for $(a,\alpha)$ and \cref{lem:rigidity-error-right} for $(\beta,b)$ they are at least $N^\varepsilon E_N(q,v(\tau))$, each for some $q=\min\{1,d-c\}^{1/3}$ that is allowed in the statement. So \cref{lem:rigidity-between-ends} applies. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_sortedEigenvalues_sub_le_of_edgeMargin (C p Φ : ℝ) (L : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {γ ε D : ℝ}, 0 < γ → 0 < ε → 0 < D → ∀ μ : ℕ → ℝ,
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ →
      SolutionBoundedBy (varianceMatrix H P) Φ →
      N₀ ≤ Fintype.card n →
      P {ω | ∀ a α β b τ : ℝ, a < α → β < b → Set.Icc α β ⊆
          (densityOfStates (varianceMatrix H P)).support →
          (∀ t ∈ Set.Ioo a α, t ∉ (densityOfStates (varianceMatrix H P)).support) →
          (∀ t ∈ Set.Ioo β b, t ∉ (densityOfStates (varianceMatrix H P)).support) →
          α + edgeMargin (Fintype.card n) γ (α - a) ≤ τ →
          τ ≤ β - edgeMargin (Fintype.card n) γ (b - β) →
          ∀ c d : ℝ, c ≤ d → (∀ t ∈ Set.Ioo c d, t ∉
            (densityOfStates (varianceMatrix H P)).support) →
          c - δ ≤ τ → τ ≤ d + δ →
          ∀ k : Fin (Fintype.card n), (Fintype.card n : ℤ) - k =
            ⌈Fintype.card n * (densityOfStates (varianceMatrix H P)).real (Set.Iic τ)⌉ →
          |(H ω).sortedEigenvalues k - τ| ≤ (Fintype.card n : ℝ) ^ ε * rigidityErrorSize
            (Fintype.card n) (min 1 (d - c) ^ (3⁻¹ : ℝ)) (averageIm (varianceMatrix H P) τ)}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨δ, C', hδ, hC', h⟩ := exists_forall_isCounted.{u, v} C p Φ L
  refine ⟨δ, hδ, fun {γ ε D} hγ hε hD μ ↦ ?_⟩
  set ε' := min (min ε γ) (1 / 5)
  have hε' : 0 < ε' := lt_min (lt_min hε hγ) (by norm_num)
  have hεγ : ε' ≤ γ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨N₁, h1⟩ := h hε' hD μ
  obtain ⟨N₂, h2⟩ := exists_forall_isLarge (C := C') hε'
    ((min_le_right _ _).trans_lt (by norm_num)) hεγ hδ
  refine ⟨N₁ ⊔ N₂, fun {n Ω _ _ _ _ _ P H} hH hb hN ↦ ?_⟩
  obtain ⟨hne, ⟨σ, hdata⟩, F, hF⟩ := h1 hH hb (le_sup_left.trans hN)
  obtain ⟨hL, hL'⟩ := h2 _ (le_sup_right.trans hN)
  have hN0 : (0 : ℝ) < Fintype.card n := by linarith [hL.one_le]
  refine (measure_mono (Set.compl_subset_compl.2 ?_)).trans hF
  intro ω hω a α β b τ ha hb' hK hga hgb h3 h4 c d hcd hg h5 h6 k hk
  have m1 := edgeMargin_pos (γ := γ) hN0 (sub_pos.2 ha)
  have m2 := edgeMargin_pos (γ := γ) hN0 (sub_pos.2 hb')
  refine ((hdata.abs_sub_le_of_ends hω hL hK
    (hdata.exists_le_of_left hL hε'.le hεγ hL' ((Set.Icc_subset_Icc_right (by linarith)).trans hK)
      ha hga (by linarith))
    (hdata.exists_le_of_right hL hε'.le hεγ hL' ((Set.Icc_subset_Icc_left (by linarith)).trans hK)
      hb' hgb (by linarith)) hk).1 _ ⟨c, d, hcd, h5, h6, hg, rfl⟩).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL.one_le
    ((min_le_left _ _).trans (min_le_left _ _))) (rigidityErrorSize_pos hN0).le

/-- **Rigidity near an internal gap.** Assume flat, uniformly primitive variances, relative
moment bounds and a bounded solution. Let `a < b` be points of
the support such that `(a, b)` does not meet the support, and let `m = edgeMargin N γ (b - a)`. If
`m ≤ δ`, where `δ` depends only on `C`, `p`, `Φ` and `L`, then for
`a - m < τ < b + m` the eigenvalue that belongs to `τ` is in `[a - 2 m, a + d] ∪ [b - d, b + 2 m]`,
where `d = N ^ (γ - 2 / 3) * min {1, b - a} ^ (-1 / 3)`. The two intervals overlap if the gap is
short. The exponent `γ > 0` is arbitrary. -/
@[blueprint "thm:rigidity-internal-edge-margin"
  (title := /-- Rigidity near an internal gap with small margin -/)
  (statement := /-- For all $C,p,\Phi\in\mathbb R$, $L\in\mathbb N$ there is $\delta>0$ such that for all $\gamma,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, and let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, such that the solution for the variance matrix is bounded by $\Phi$, \cref{def:matrix-solution-bounded}. Let $\rho$ be the density of states of the variance matrix, \cref{def:matrix-density-of-states}, with support $K$, and let $\lambda_0\ge\lambda_1\ge\dots$ be the eigenvalues of $H$, \cref{def:sorted-eigenvalues}. Then, with probability at least $1-N^{-D}$, the following holds for all $a<b$ in $K$ such that $(a,b)$ does not meet $K$. Let $m=\varepsilon_N(\gamma,b-a)$, \cref{def:edge-margin}, and $d=N^{\gamma-2/3}\min\{1,b-a\}^{-1/3}$. If $m\le\delta$, $a-m<\tau<b+m$, and $N-k=\lceil N\rho((-\infty,\tau])\rceil$, then $\lambda_k\in[a-2m,a+d]\cup[b-d,b+2m]$. -/)
  (proof := /-- Let $0<\varepsilon\le\gamma$ be small, and apply \cref{lem:rigidity-inputs} with $D+1$ in place of $D$. If $m$ is at most half of the constant of that lemma, then \cref{lem:rigidity-internal-edge-matrix} gives $a-2m\le\lambda_k\le b+2m$ for large $N$. By \cref{lem:two-power-exceptions,thm:no-eigenvalues-in-gap}, also with $D+1$, $\lambda_k\notin(a+d,b-d)$. -/)
  (latexEnv := "theorem")]
theorem exists_forall_sortedEigenvalues_mem_of_edgeMargin_le (C p Φ : ℝ) (L : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {γ D : ℝ}, 0 < γ → 0 < D → ∀ μ : ℕ → ℝ,
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ →
      SolutionBoundedBy (varianceMatrix H P) Φ →
      N₀ ≤ Fintype.card n →
      P {ω | ∀ a b τ : ℝ, a < b →
          a ∈ (densityOfStates (varianceMatrix H P)).support →
          b ∈ (densityOfStates (varianceMatrix H P)).support →
          (∀ t ∈ Set.Ioo a b, t ∉ (densityOfStates (varianceMatrix H P)).support) →
          edgeMargin (Fintype.card n) γ (b - a) ≤ δ →
          a - edgeMargin (Fintype.card n) γ (b - a) < τ →
          τ < b + edgeMargin (Fintype.card n) γ (b - a) →
          ∀ k : Fin (Fintype.card n), (Fintype.card n : ℤ) - k =
            ⌈Fintype.card n * (densityOfStates (varianceMatrix H P)).real (Set.Iic τ)⌉ →
          (H ω).sortedEigenvalues k ∈
            Set.Icc (a - 2 * edgeMargin (Fintype.card n) γ (b - a))
              (a + (Fintype.card n : ℝ) ^ (γ - 2 / 3) * min 1 (b - a) ^ (-3⁻¹ : ℝ)) ∪
            Set.Icc (b - (Fintype.card n : ℝ) ^ (γ - 2 / 3) * min 1 (b - a) ^ (-3⁻¹ : ℝ))
              (b + 2 * edgeMargin (Fintype.card n) γ (b - a))}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨δ, C', hδ, hC', h⟩ := exists_forall_isCounted.{u, v} C p Φ L
  refine ⟨δ / 2, half_pos hδ, fun {γ D} hγ hD μ ↦ ?_⟩
  have hD' : 0 < D + 1 := by linarith
  have hε : 0 < min γ (1 / 5) := lt_min hγ (by norm_num)
  obtain ⟨N₁, h1⟩ := h hε hD' μ
  obtain ⟨N₂, h2⟩ := exists_forall_isLarge (C := C') hε
    ((min_le_right _ _).trans_lt (by norm_num)) (min_le_left _ _) hδ
  obtain ⟨N₃, h3⟩ := exists_forall_sortedEigenvalues_notMem_gap.{u, v} C p Φ L hγ hD' μ
  refine ⟨(N₁ ⊔ N₂) ⊔ (N₃ ⊔ 2), fun {n Ω _ _ _ _ _ P H} hH hb hN ↦ ?_⟩
  obtain ⟨hN1, hN2⟩ := sup_le_iff.1 hN
  obtain ⟨hne, ⟨σ, hdata⟩, F, hF⟩ := h1 hH hb (le_sup_left.trans hN1)
  obtain ⟨hL, hL'⟩ := h2 _ (le_sup_right.trans hN1)
  refine (measure_mono (Set.compl_subset_compl.2 ?_)).trans (measure_compl_inter_le_rpow
    (by exact_mod_cast le_sup_right.trans hN2) hF (h3 hH hb (le_sup_left.trans hN2)))
  rintro ω ⟨hω, hω'⟩ a b τ hab ha hb' hg hm h4 h5 k hk
  obtain ⟨h6, h7⟩ := hdata.mem_Icc_of_internal_edge hω hL hε.le (min_le_left _ _) hL' hm ha hb' hab
    hg h4 h5 hk
  have h8 := hω' a b hab hg k
  rcases le_or_gt ((H ω).sortedEigenvalues k)
    (a + (Fintype.card n : ℝ) ^ (γ - 2 / 3) * min 1 (b - a) ^ (-3⁻¹ : ℝ)) with h9 | h9
  · exact .inl ⟨h6, h9⟩
  · exact .inr ⟨not_lt.1 fun h10 ↦ h8 ⟨h9, h10⟩, h7⟩

/-- **Rigidity at the extreme edges.** Assume flat, uniformly primitive variances, relative
moment bounds and a bounded solution. The eigenvalue that
belongs to a point `τ` at distance at most `δ` from the largest or the smallest point `e` of the
support, on the side of the support, is at distance at most `N ^ (-2 / 3 + ε)` from `τ`. For the
smallest point itself there is no such eigenvalue. The neighbourhood is fixed; in [W, (1.35)] it has
length `N ^ (γ - 2 / 3)`, with `γ` small. -/
@[blueprint "thm:rigidity-extreme-edge"
  (title := /-- Rigidity at the extreme edges -/)
  (statement := /-- For all $C,p,\Phi\in\mathbb R$ and $L\in\mathbb N$ there is $\delta>0$ such that for all $\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, and let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, such that the solution for the variance matrix is bounded by $\Phi$, \cref{def:matrix-solution-bounded}. Let $\rho$ be the density of states of the variance matrix, \cref{def:matrix-density-of-states}, with support $K$, and let $\lambda_0\ge\lambda_1\ge\dots$ be the eigenvalues of $H$, \cref{def:sorted-eigenvalues}. Then, with probability at least $1-N^{-D}$, the following holds for all $\tau$ and $k$ with $N-k=\lceil N\rho((-\infty,\tau])\rceil$. If $\max K-\delta\le\tau\le\max K$ or $\min K\le\tau\le\min K+\delta$, then $|\lambda_k-\tau|\le N^{\varepsilon-2/3}$. -/)
  (proof := /-- Let $0<\gamma\le\frac\varepsilon2$ be small and $m=N^{\gamma-2/3}$. By \cref{lem:two-power-exceptions,thm:no-eigenvalues-in-gap} for long intervals above $\max K$ and below $\min K$, all eigenvalues are in $[\min K-m,\max K+m]$ on an event of probability at least $1-N^{-D-1}$. By \cref{lem:rigidity-inputs} with $\varepsilon=\gamma$ and $D+1$, \cref{lem:rigidity-right-edge-matrix,lem:rigidity-left-edge-matrix} apply on a second event of this kind and give $|\lambda_k-\tau|\le2C'^2m$. This is at most $N^{\varepsilon-2/3}$ for large $N$. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_sortedEigenvalues_sub_le_of_extreme_edge (C p Φ : ℝ) (L : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ε D : ℝ}, 0 < ε → 0 < D → ∀ μ : ℕ → ℝ,
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ →
      SolutionBoundedBy (varianceMatrix H P) Φ →
      N₀ ≤ Fintype.card n →
      P {ω | ∀ (τ : ℝ) (k : Fin (Fintype.card n)), (Fintype.card n : ℤ) - k =
            ⌈Fintype.card n * (densityOfStates (varianceMatrix H P)).real (Set.Iic τ)⌉ →
          (∀ e, IsGreatest (densityOfStates (varianceMatrix H P)).support e →
            e - δ ≤ τ → τ ≤ e →
            |(H ω).sortedEigenvalues k - τ| ≤ (Fintype.card n : ℝ) ^ (ε - 2 / 3)) ∧
          ∀ e, IsLeast (densityOfStates (varianceMatrix H P)).support e →
            e ≤ τ → τ ≤ e + δ →
            |(H ω).sortedEigenvalues k - τ| ≤ (Fintype.card n : ℝ) ^ (ε - 2 / 3)}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨δ, C', hδ, hC', h⟩ := exists_forall_isCounted.{u, v} C p Φ L
  refine ⟨δ / 2, half_pos hδ, fun {ε D} hε hD μ ↦ ?_⟩
  have hD' : 0 < D + 1 := by linarith
  set γ := min (ε / 2) (1 / 5)
  have hγ : 0 < γ := lt_min (half_pos hε) (by norm_num)
  obtain ⟨N₁, h1⟩ := h hγ hD' μ
  obtain ⟨N₂, h2⟩ := exists_forall_isLarge (C := C') hγ
    ((min_le_right _ _).trans_lt (by norm_num)) le_rfl hδ
  obtain ⟨N₃, h3⟩ := exists_forall_sortedEigenvalues_notMem_gap.{u, v} C p Φ L hγ hD' μ
  obtain ⟨N₄, h4⟩ := eventually_atTop.1 (((tendsto_rpow_atTop (half_pos hε)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * C' ^ 2))
  refine ⟨(N₁ ⊔ N₂) ⊔ ((N₃ ⊔ 2) ⊔ N₄), fun {n Ω _ _ _ _ _ P H} hH hb hN ↦ ?_⟩
  obtain ⟨hN1, hN2⟩ := sup_le_iff.1 hN
  obtain ⟨hN2, hN3⟩ := sup_le_iff.1 hN2
  obtain ⟨hne, ⟨σ, hdata⟩, F, hF⟩ := h1 hH hb (le_sup_left.trans hN1)
  obtain ⟨hL, hL'⟩ := h2 _ (le_sup_right.trans hN1)
  have hN0 : (0 : ℝ) < Fintype.card n := by linarith [hL.one_le]
  refine (measure_mono (Set.compl_subset_compl.2 ?_)).trans (measure_compl_inter_le_rpow
    (by exact_mod_cast le_sup_right.trans hN2) hF (h3 hH hb (le_sup_left.trans hN2)))
  rintro ω ⟨hω, hω'⟩ τ k hk
  have hm : (Fintype.card n : ℝ) ^ (γ - 2 / 3) =
      (Fintype.card n : ℝ) ^ γ * (Fintype.card n : ℝ) ^ (-(2 / 3) : ℝ) := by
    rw [sub_eq_add_neg, Real.rpow_add hN0]
  have hm0 : 0 < (Fintype.card n : ℝ) ^ (γ - 2 / 3) := by positivity
  have hle : 2 * C' ^ 2 * ((Fintype.card n : ℝ) ^ γ * (Fintype.card n : ℝ) ^ (-(2 / 3) : ℝ)) ≤
      (Fintype.card n : ℝ) ^ (ε - 2 / 3) := by
    rw [show ε - 2 / 3 = ε / 2 + ε / 2 + -(2 / 3) by ring, Real.rpow_add hN0, Real.rpow_add hN0,
      mul_assoc (_ ^ (ε / 2))]
    exact mul_le_mul (h4 _ hN3) (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hL.one_le (min_le_left _ _)) (by positivity))
      (by positivity) (by positivity)
  refine ⟨fun e he h5 h6 ↦ (hdata.abs_sub_le_of_isGreatest hω hL hγ.le le_rfl hL' hL.rpow_le he
    (fun j ↦ ?_) h5 h6 hk).trans hle, fun e he h5 h6 ↦
      (hdata.abs_sub_le_of_isLeast hω hL hγ.le le_rfl
    hL' hL.rpow_le he (fun j ↦ ?_) h5 h6 hk).trans hle⟩
  · rw [← hm]
    by_contra! hlt
    have h7 := hω' e ((H ω).sortedEigenvalues j + 1 + (Fintype.card n : ℝ) ^ (γ - 2 / 3))
      (by linarith) (fun t ht htK ↦ (he.2 htK).not_gt ht.1) j
    rw [min_eq_left (by linarith), Real.one_rpow, mul_one] at h7
    exact h7 ⟨hlt, by linarith⟩
  · rw [← hm]
    by_contra! hlt
    have h7 := hω' ((H ω).sortedEigenvalues j - 1 - (Fintype.card n : ℝ) ^ (γ - 2 / 3)) e
      (by linarith) (fun t ht htK ↦ (he.2 htK).not_gt ht.2) j
    rw [min_eq_left (by linarith), Real.one_rpow, mul_one] at h7
    exact h7 ⟨by linarith, hlt⟩

/-! ### The three regimes -/

/-- The three regimes for a finite union of intervals. -/
private theorem exists_regime_of_eq_biUnion {K : Set ℝ} {s : Finset (ℝ × ℝ)}
    (hK : K = ⋃ p ∈ s, Set.Icc p.1 p.2)
    (hs : ∀ p ∈ s, (∃ Δ, QVE.IsEdgeGap K p.1 1 Δ) ∧ ∃ Δ, QVE.IsEdgeGap K p.2 (-1) Δ)
    {m : ℝ → ℝ} (hm : ∀ ℓ, 0 < ℓ → 0 < m ℓ) {τ : ℝ} (hτ : τ ∈ K) :
    (∃ a α β b, a < α ∧ β < b ∧ Set.Icc α β ⊆ K ∧ (∀ t ∈ Set.Ioo a α, t ∉ K) ∧
      (∀ t ∈ Set.Ioo β b, t ∉ K) ∧ α + m (α - a) ≤ τ ∧ τ ≤ β - m (b - β)) ∨
    (∃ a b, a < b ∧ a ∈ K ∧ b ∈ K ∧ (∀ t ∈ Set.Ioo a b, t ∉ K) ∧ a - m (b - a) < τ ∧
      τ < b + m (b - a)) ∨
    (∃ e, IsLeast K e ∧ e ≤ τ ∧ τ < e + m 1) ∨ ∃ e, IsGreatest K e ∧ e - m 1 < τ ∧ τ ≤ e := by
  obtain ⟨p, hp, h1, h2⟩ := Set.mem_iUnion₂.1 (hK ▸ hτ)
  have hsub : Set.Icc p.1 p.2 ⊆ K :=
    hK ▸ Set.subset_biUnion_of_mem (u := fun p : ℝ × ℝ ↦ Set.Icc p.1 p.2) hp
  obtain ⟨⟨Δ, d1, d2, d3⟩, Δ', e1, e2, e3⟩ := hs p hp
  have g1 : ∀ r ∈ Set.Ioo (p.1 - Δ) p.1, r ∉ K := fun r hr ↦ by
    simpa using d2 (p.1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have g2 : ∀ r ∈ Set.Ioo p.2 (p.2 + Δ'), r ∉ K := fun r hr ↦ by
    simpa using e2 (r - p.2) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have m1 := hm Δ d1
  have m2 := hm Δ' e1
  rcases le_or_gt (p.1 + m Δ) τ with h3 | h3
  · rcases le_or_gt τ (p.2 - m Δ') with h4 | h4
    · exact .inl ⟨p.1 - Δ, p.1, p.2, p.2 + Δ', by linarith, by linarith, hsub, g1, g2,
        by simpa using h3, by simpa using h4⟩
    · rcases e3 with h5 | ⟨rfl, h5⟩
      · exact .inr (.inl ⟨p.2, p.2 + Δ', by linarith, hsub ⟨h1.trans h2, le_rfl⟩, by simpa using h5,
          g2, by simpa using h4, by rw [add_sub_cancel_left]; linarith⟩)
      · refine .inr (.inr (.inr ⟨p.2, ⟨hsub ⟨h1.trans h2, le_rfl⟩, fun r hr ↦ ?_⟩, h4, h2⟩))
        by_contra! h6
        exact h5 (r - p.2) (by linarith) (by simpa using hr)
  · rcases d3 with h5 | ⟨rfl, h5⟩
    · exact .inr (.inl ⟨p.1 - Δ, p.1, by linarith, by simpa using h5, hsub ⟨le_rfl, h1.trans h2⟩,
        g1, by rw [sub_sub_cancel]; linarith, by simpa using h3⟩)
    · refine .inr (.inr (.inl ⟨p.1, ⟨hsub ⟨le_rfl, h1.trans h2⟩, fun r hr ↦ ?_⟩, h1, h3⟩))
      by_contra! h6
      exact h5 (p.1 - r) (by linarith) (by simpa using hr)

/-- **The three regimes cover the support.** Let `K` be the support of the density of states of a
variance matrix with bounded solution, and let `m ℓ > 0` be a margin for gaps of length `ℓ > 0`,
such as `m = edgeMargin N γ`. Every `τ ∈ K` satisfies the assumptions of
`RandomMatrix.exists_forall_abs_sortedEigenvalues_sub_le_of_edgeMargin` or of
the geometric conditions near an internal gap, or it is at distance less than
`m 1` from the smallest or the largest point of `K`. If `m 1` is at most the constant `δ` of
`RandomMatrix.exists_forall_abs_sortedEigenvalues_sub_le_of_extreme_edge`, that theorem applies in
the extreme cases. The internal estimate also requires a
sufficiently small margin. For `m = edgeMargin N γ` with `γ < 3 / 5` all margins are small for large `N`,
uniformly in the length of the gap. -/
@[blueprint "thm:rigidity-regimes"
  (title := /-- The three regimes cover the support -/)
  (statement := /-- Let $s$ be a variance matrix as in \cref{def:matrix-bounded-solution}, let $K$ be the support of its density of states, \cref{def:matrix-density-of-states}, and let $m(\ell)>0$ for all $\ell>0$, for example $m=\varepsilon_N(\gamma,\cdot)$, \cref{def:edge-margin}. For every $\tau\in K$ one of the following holds. (1) There are $a<\alpha$ and $\beta<b$ such that $[\alpha,\beta]\subseteq K$, $(a,\alpha)$ and $(\beta,b)$ do not meet $K$, and $\alpha+m(\alpha-a)\le\tau\le\beta-m(b-\beta)$. (2) There are $a<b$ in $K$ such that $(a,b)$ does not meet $K$ and $a-m(b-a)<\tau<b+m(b-a)$. (3) $\min K\le\tau<\min K+m(1)$ or $\max K-m(1)<\tau\le\max K$. -/)
  (proof := /-- By \cref{thm:density-shape}, $K$ is a finite union of disjoint compact intervals, and at each end of each interval the gap has a length, \cref{def:edge-gap}. Let $\tau\in[\alpha,\beta]$ for one of these intervals. If $\tau$ has at least the distance $m$ of the length of the gap to both ends, then (1) holds. Otherwise $\tau$ is close to one end. If there are points of $K$ on the other side of the gap at this end, then (2) holds. If there are none, the length is $1$ by convention, the end is $\min K$ or $\max K$, and (3) holds. -/)
  (latexEnv := "theorem")]
theorem exists_regime_of_mem_support {n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace n]
    [DiscreteMeasurableSpace n] [Nonempty n] {s : Matrix n n ℝ} {C p Φ : ℝ} {L : ℕ}
    (hs : IsVarianceProfileWithBoundedSolution s C p L Φ) {m : ℝ → ℝ}
    (hm : ∀ ℓ, 0 < ℓ → 0 < m ℓ) {τ : ℝ} :
    let K := (densityOfStates s).support
    τ ∈ K →
    (∃ a α β b, a < α ∧ β < b ∧ Set.Icc α β ⊆ K ∧ (∀ t ∈ Set.Ioo a α, t ∉ K) ∧
      (∀ t ∈ Set.Ioo β b, t ∉ K) ∧ α + m (α - a) ≤ τ ∧ τ ≤ β - m (b - β)) ∨
    (∃ a b, a < b ∧ a ∈ K ∧ b ∈ K ∧ (∀ t ∈ Set.Ioo a b, t ∉ K) ∧ a - m (b - a) < τ ∧
      τ < b + m (b - a)) ∨
    (∃ e, IsLeast K e ∧ e ≤ τ ∧ τ < e + m 1) ∨ ∃ e, IsGreatest K e ∧ e - m 1 < τ ∧ τ ≤ e := by
  intro K hτ
  obtain ⟨C', -, h⟩ := QVE.exists_forall_density_shape C.toNNReal 0 Φ (ENNReal.ofReal p) L
  have h := h hs.hasBoundedSolution_profile
  simp only [QVE.profileKernel_uniformOn] at h
  obtain ⟨T, ⟨-, hK, -⟩, -, hT, -⟩ := h
  exact exists_regime_of_eq_biUnion hK
    (fun q hq ↦ ⟨(hT q hq).1.imp fun _ h ↦ h.1, (hT q hq).2.imp fun _ h ↦ h.1⟩) hm hτ

end RandomMatrix

end

end

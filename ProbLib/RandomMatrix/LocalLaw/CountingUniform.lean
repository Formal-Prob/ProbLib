/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import ProbLib.LinearAlgebra.EigenvalueCount
public import ProbLib.QVE.MatrixStability
public import ProbLib.QVE.Measure
public import ProbLib.QVE.Shape.Data
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType

import Architect
import ProbLib.Analysis.Stieltjes.Basic
import ProbLib.QVE.Finite
import ProbLib.RandomMatrix.LocalLaw.SpectrumCounting
import ProbLib.RandomMatrix.LocalLaw.WholeSpectrum

/-!
# The eigenvalue counting function on the whole line

Let `H` be a Wigner-type matrix of dimension `N` with a flat and uniformly primitive variance matrix
and bounded solution of the quadratic vector equation, and let `ρ` be its density of states. The
bound of `RandomMatrix.exists_forall_abs_eigenvalueCount_sub_le_of_gap` for the difference of the
number of eigenvalues in `(-∞, E]` and `N * ρ (-∞, E]` holds on one event of overwhelming
probability for all real `E` and for all intervals `(a, b)` outside the support that are close to
`E`.

## Main statements

* `RandomMatrix.exists_forall_forall_abs_eigenvalueCount_sub_le`: the counting function, for all `E`
  on one event.
* `RandomMatrix.exists_forall_isShapeData_averageIm`: the properties of the density of states of a
  variance matrix that are used here and for the rigidity of the eigenvalues.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Corollary 1.10

## Tags

random matrix, eigenvalue counting function, density of states, spectral gap
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory

namespace RandomMatrix

universe u v

/-- The average of the imaginary part for a variance matrix has the properties of `QVE.IsShapeData`,
with constants that depend only on the parameters of the matrix. -/
@[blueprint "lem:matrix-shape-data"
  (title := /-- Shape data of a variance matrix -/)
  (statement := /-- For all $C,p,\Phi\in\mathbb R$ and $L\in\mathbb N$ there are $\delta>0$ and $C'\ge1$ such that for every $N\times N$ matrix $s$, $N\ge1$, with bounded solution, \cref{def:matrix-bounded-solution}, the function $v$ of \cref{def:matrix-average-im}, the function $\sigma$ of \cref{def:shape-sigma} for the profile $Ns$, and the density of states, \cref{def:matrix-density-of-states}, are shape data with $\delta$ and $C'$, \cref{def:shape-data}. -/)
  (proof := /-- \cref{thm:shape-data-exists} for the profile of \cref{lem:matrix-global-profile,lem:profile-finite}. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = matrix form of the shape data
theorem exists_forall_isShapeData_averageIm (C p Φ : ℝ) (L : ℕ) : ∃ δ C' : ℝ, 0 < δ ∧ 1 ≤ C' ∧
    ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
      [Nonempty n] {s : Matrix n n ℝ}, IsVarianceProfileWithBoundedSolution s C p L Φ →
      QVE.IsShapeData (averageIm s)
        (QVE.shapeSigma (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0)
        (densityOfStates s) δ C' := by
  obtain ⟨δ, C', hδ, hC, h⟩ := QVE.exists_forall_isShapeData.{u} C.toNNReal 0 Φ (ENNReal.ofReal p) L
  refine ⟨δ, C', hδ, hC, fun {n _ _ _ _ _ s} hs ↦ ?_⟩
  have g := h hs.hasBoundedSolution_profile
  simp only [QVE.profileKernel_uniformOn] at g
  have e : averageIm s = fun z ↦
      ∫ x, (QVE.extendedSolution s.toKernel 0 z x).im ∂uniformOn Set.univ := by
    funext z
    rw [averageIm, QVE.averageIm, QVE.profileKernel_uniformOn]
  rwa [e]

/-- A bound at a single raised point controls the mass of an interval. -/
-- leanbrowse: supporting = interpolation between counting tests
@[blueprint "lem:counting-short-interval"
  (title := /-- Mass between tests -/)
  (statement := /-- If $E'\le E+h$, $h>0$ and \cref{def:matrix-average-im} at $E+ih$ is at most $C$, then $F(E')\le F(E)+2hC$ for the distribution of \cref{def:matrix-density-of-states}. -/)
  (proof := /-- Use \cref{prop:stieltjes-mass-interval,thm:density-of-states-transform,lem:matrix-average-im-integral}. -/)
  (latexEnv := "lemma")]
theorem measureReal_Iic_le_add_of_averageIm_le {n : Type u} [Fintype n] [MeasurableSpace n]
    [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {C : ℝ}
    {E E' h : ℝ} (hC : averageIm s (E + h * Complex.I) ≤ C)
    (hh : 0 < h) (hE : E' ≤ E + h) :
    (densityOfStates s).real (Set.Iic E') ≤ (densityOfStates s).real (Set.Iic E) + 2 * h * C := by
  set μ := densityOfStates s
  have hz : 0 < ((E : ℂ) + h * Complex.I).im := by simpa using hh
  have h1 := measureReal_closedBall_le_mul_im_resolventTransform (μ := μ) E hh
  have h2 : (resolventTransform μ (E + h * Complex.I)).im = averageIm s (E + h * Complex.I) := by
    rw [QVE.resolventTransform_densityOfStates measurable_zero _ hz, averageIm_eq_integral s hz]
    exact (integral_im (𝕜 := ℂ) .of_finite).symm
  rw [h2] at h1
  have h3 : Set.Iic E' ⊆ Set.Iic E ∪ Metric.closedBall E h := fun x hx ↦ by
    rcases le_or_gt x E with h | h
    · exact .inl h
    · refine .inr ?_
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [show x ≤ E' from hx]
  have h4 := (measureReal_mono (μ := μ) h3).trans (measureReal_union_le _ _)
  have h5 := mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ 2 * h)
  linarith

/-- Two increasing functions that are close at two points are close between these points. -/
private theorem abs_sub_le_of_grid {C B q x E E₁ E₂ : ℝ} {F G V : ℝ → ℝ}
    (hC : 1 ≤ C) (hB : 1 ≤ B) (hF : Monotone F) (hG : Monotone G) (h1 : E₁ ≤ E) (h2 : E ≤ E₂)
    (hG' : G E₂ ≤ G E₁ + 2 * C) (hx : 0 < x) (hq1 : q ≤ 1) (hx1 : x ≤ 1)
    (hV1 : V E ≤ C) (hV₁ : V E ≤ V E₁ + C * x) (hV₂ : V E ≤ V E₂ + C * x)
    (e1 : |F E₁ - G E₁| ≤ B * (max (q + V E₁) x)⁻¹)
    (e2 : |F E₂ - G E₂| ≤ B * (max (q + V E₂) x)⁻¹) :
    |F E - G E| ≤ 6 * C ^ 2 * B * (max (q + V E) x)⁻¹ := by
  have hm : 0 < max (q + V E) x := lt_max_of_lt_right hx
  have key {t : ℝ} (ht : V E ≤ t + C * x) :
      B * (max (q + t) x)⁻¹ ≤ 2 * C * B * (max (q + V E) x)⁻¹ := by
    have h : max (q + V E) x ≤ 2 * C * max (q + t) x := by
      have h3 := le_max_left (q + t) x
      have h4 := le_max_right (q + t) x
      have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ C)
      have h6 : max (q + t) x ≤ C * max (q + t) x := le_mul_of_one_le_left (hx.le.trans h4) hC
      exact max_le (by linarith) (by linarith)
    have hm' : 0 < max (q + t) x := lt_max_of_lt_right hx
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hm' hm]
    nlinarith
  have h3 : 1 ≤ 2 * C * (max (q + V E) x)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div hm]
    exact max_le (by linarith) (by linarith)
  have h4 : 2 * C ≤ 4 * C ^ 2 * B * (max (q + V E) x)⁻¹ := by
    calc 2 * C ≤ 2 * C * (2 * C * (max (q + V E) x)⁻¹) := le_mul_of_one_le_right (by linarith) h3
      _ = 4 * C ^ 2 * 1 * (max (q + V E) x)⁻¹ := by ring
      _ ≤ _ := by gcongr
  have h5 : 2 * C * B * (max (q + V E) x)⁻¹ ≤ 2 * C ^ 2 * B * (max (q + V E) x)⁻¹ := by
    gcongr
    exact le_self_pow₀ hC two_ne_zero
  have e1' := abs_le.1 (e1.trans (key hV₁))
  have e2' := abs_le.1 (e2.trans (key hV₂))
  have := hF h1
  have := hF h2
  have := hG h1
  have := hG h2
  rw [abs_le]
  constructor <;> linarith [e1'.1, e2'.2]

/-- Beyond the ends of an interval that contains the support. -/
private theorem abs_sub_le_outside {μ : Measure ℝ} [IsProbabilityMeasure μ] {F : ℝ → ℝ}
    {N C B E : ℝ}
    (hF : Monotone F) (h0 : ∀ x, 0 ≤ F x) (h1 : ∀ x, F x ≤ N) (hμ : μ.support ⊆ Set.Icc (-C) C)
    (hNC : C + 1 ≤ N) (e1 : |F N - N * μ.real (Set.Iic N)| ≤ B)
    (e2 : |F (-N) - N * μ.real (Set.Iic (-N))| ≤ B) (hE : N < |E|) :
    |F E - N * μ.real (Set.Iic E)| ≤ B := by
  have h2 {S : Set ℝ} (hS : Disjoint S (Set.Icc (-C) C)) : μ S = 0 := by
    refine measure_mono_null (t := μ.supportᶜ) ?_ Measure.measure_compl_support
    exact fun x hx hxK ↦ Set.disjoint_left.1 hS hx (hμ hxK)
  rcases lt_abs.1 hE with hE | hE
  · have h3 {x : ℝ} (hx : C ≤ x) : μ.real (Set.Iic x) = 1 := by
      rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Iic).1 (h2 ?_), ENNReal.toReal_one]
      exact Set.disjoint_left.2 fun y hy hy' ↦ hy (hy'.2.trans hx)
    rw [h3 (by linarith), mul_one] at e1
    rw [h3 (by linarith), mul_one]
    have h4 := hF hE.le
    rw [abs_le] at e1 ⊢
    constructor <;> linarith [h1 E, e1.1]
  · have h3 {x : ℝ} (hx : x < -C) : μ.real (Set.Iic x) = 0 := by
      rw [measureReal_def, h2, ENNReal.toReal_zero]
      exact Set.disjoint_left.2 fun y hy hy' ↦ by linarith [hy'.1, show y ≤ x from hy]
    rw [h3 (by linarith), mul_zero, sub_zero] at e2
    rw [h3 (by linarith), mul_zero, sub_zero, abs_of_nonneg (h0 E)]
    exact (hF (show E ≤ -N by linarith)).trans ((le_abs_self _).trans e2)

/-- A bounded set of non-negative numbers contains an element that is at least half of all others.
-/
private theorem exists_forall_le_two_mul {S : Set ℝ} (hS : S.Nonempty) (h0 : ∀ q ∈ S, 0 ≤ q)
    (hb : BddAbove S) : ∃ q ∈ S, ∀ q' ∈ S, q' ≤ 2 * q := by
  rcases (Real.sSup_nonneg h0).eq_or_lt with h | h
  · obtain ⟨q, hq⟩ := hS
    exact ⟨q, hq, fun q' hq' ↦ by linarith [le_csSup hb hq', h0 q hq]⟩
  · obtain ⟨q, hq, hlt⟩ := exists_lt_of_lt_csSup hS (half_lt_self h)
    exact ⟨q, hq, fun q' hq' ↦ by linarith [le_csSup hb hq']⟩

/-- The bound for the counting function at one point, for all intervals on one event. -/
private theorem exists_forall_forall_gap (C p Φ : ℝ) (L : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {ε D : ℝ}, 0 < ε → 0 < D → ∀ μ : ℕ → ℝ,
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ}
      (hH : IsPrimitiveWignerType H P C p L μ),
      SolutionBoundedBy (varianceMatrix H P) Φ →
      N₀ ≤ Fintype.card n → (∀ E : ℝ, 0 ≤ averageIm (varianceMatrix H P) E) → ∀ E : ℝ,
      P {ω | ∀ a b : ℝ, a ≤ b →
        (∀ t ∈ Set.Ioo a b, t ∉ (densityOfStates (varianceMatrix H P)).support) →
          a - δ ≤ E → E ≤ b + δ →
          |((hH.isWignerType.isHermitian ω).eigenvalueCount (Set.Iic E) : ℝ) -
            Fintype.card n * (densityOfStates (varianceMatrix H P)).real (Set.Iic E)| ≤
              2 * (Fintype.card n : ℝ) ^ ε *
            (max (min 1 (b - a) ^ (3⁻¹ : ℝ) + averageIm (varianceMatrix H P) E)
              ((Fintype.card n : ℝ) ^ (-5⁻¹ : ℝ)))⁻¹}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_abs_eigenvalueCount_sub_le_of_gap.{u, v} C p Φ L
  refine ⟨δ, hδ, fun {ε D} hε hD μ ↦ ?_⟩
  obtain ⟨N₀, h⟩ := h hε hD μ
  refine ⟨N₀ ⊔ 1, fun {n Ω _ _ _ _ _ P H} hH hb hN hV E ↦ ?_⟩
  have hN0 : (0 : ℝ) < Fintype.card n := by exact_mod_cast le_sup_right.trans hN
  let S : Set ℝ := {q | ∃ a b : ℝ, a ≤ b ∧
    (∀ t ∈ Set.Ioo a b, t ∉ (densityOfStates (varianceMatrix H P)).support) ∧
    a - δ ≤ E ∧ E ≤ b + δ ∧
    q = min 1 (b - a) ^ (3⁻¹ : ℝ)}
  have hS0 {a b : ℝ} (hab : a ≤ b) : 0 ≤ min 1 (b - a) := le_min zero_le_one (sub_nonneg.2 hab)
  obtain ⟨q, ⟨a, b, hab, hg, h1, h2, rfl⟩, hq⟩ := exists_forall_le_two_mul (S := S)
    ⟨_, E, E, le_rfl, by simp, by linarith, by linarith, rfl⟩
    (by rintro _ ⟨a, b, hab, -, -, -, rfl⟩; exact Real.rpow_nonneg (hS0 hab) _)
    ⟨1, by
      rintro _ ⟨a, b, hab, -, -, -, rfl⟩
      exact Real.rpow_le_one (hS0 hab) (min_le_left _ _) (by norm_num)⟩
  refine le_trans (measure_mono (Set.compl_subset_compl.2 ?_))
    (h hH hb (le_sup_left.trans hN) hab hg h1 h2)
  intro ω hω a' b' hab' hg' h1' h2'
  refine le_trans hω ?_
  have hx : 0 < (Fintype.card n : ℝ) ^ (-5⁻¹ : ℝ) := by positivity
  have h3 := hq _ ⟨a', b', hab', hg', h1', h2', rfl⟩
  rw [mul_comm (2 : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h4 := hV E
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (lt_max_of_lt_right hx) (lt_max_of_lt_right hx),
    one_mul,
    mul_max_of_nonneg _ _ zero_le_two]
  exact max_le_max (by linarith) (by linarith)

/-- Across one grid cell the Hölder error fits under the counting cutoff. -/
@[blueprint "lem:counting-grid-holder"
  (title := /-- Variation across a grid cell -/)
  (statement := /-- If $N\ge1$, $C\ge0$, $|x-y|\le N^{-3}$ and $|v-v'|\le C|x-y|^{1/3}$, then $v\le v'+CN^{-1/5}$. -/)
  (proof := /-- Use $N^{-1}\le N^{-1/5}$. -/)
  (latexEnv := "lemma")]
private theorem le_add_of_grid_dist {N C x y v v' : ℝ} (hN : 1 ≤ N) (hC : 0 ≤ C)
    (hv : |v - v'| ≤ C * |x - y| ^ (3⁻¹ : ℝ)) (hxy : |x - y| ≤ (N ^ 3)⁻¹) :
    v ≤ v' + C * N ^ (-5⁻¹ : ℝ) := by
  have hN0 := zero_le_one.trans hN
  rw [add_comm, ← sub_le_iff_le_add]
  refine (le_abs_self _).trans (hv.trans (mul_le_mul_of_nonneg_left ?_ hC))
  refine (Real.rpow_le_rpow (abs_nonneg _) hxy (by norm_num)).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_neg hN0, ← Real.rpow_mul hN0]
  exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)

/-- From the grid of width `N ^ (-3)` to the whole line, for functions on the line. -/
private theorem abs_sub_le_of_forall_grid {N : ℕ} {F V : ℝ → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {δ C B : ℝ} (hF : Monotone F) (hF0 : ∀ x, 0 ≤ F x) (hFN : ∀ x, F x ≤ N)
    (hC : 1 ≤ C) (hV0 : ∀ x, 0 ≤ V x) (hVC : ∀ x, V x ≤ C)
    (hV : ∀ x y, |V x - V y| ≤ C * |x - y| ^ (3⁻¹ : ℝ)) (hμ : μ.support ⊆ Set.Icc (-C) C)
    (hμC : ∀ x w : ℝ, 0 < w → μ.real (Set.Iic (x + w)) ≤ μ.real (Set.Iic x) + 2 * w * C)
    (hB : 1 ≤ B) (hNC : C + 1 ≤ N) (hNδ : ((N : ℝ) ^ 3)⁻¹ ≤ δ / 2)
    (hgrid : ∀ j : ℤ, |(j : ℝ)| ≤ (N : ℝ) ^ 4 + 1 → ∀ a b : ℝ, a ≤ b →
      (∀ t ∈ Set.Ioo a b, t ∉ μ.support) → a - δ ≤ j * ((N : ℝ) ^ 3)⁻¹ →
      j * ((N : ℝ) ^ 3)⁻¹ ≤ b + δ → |F (j * ((N : ℝ) ^ 3)⁻¹) - N *
        μ.real (Set.Iic (j * ((N : ℝ) ^ 3)⁻¹))| ≤ B * (max (min 1 (b - a) ^ (3⁻¹ : ℝ) +
          V (j * ((N : ℝ) ^ 3)⁻¹)) ((N : ℝ) ^ (-5⁻¹ : ℝ)))⁻¹) {a b E : ℝ} (hab : a ≤ b)
    (hg : ∀ t ∈ Set.Ioo a b, t ∉ μ.support) (h1 : a - δ / 2 ≤ E) (h2 : E ≤ b + δ / 2) :
    |F E - N * μ.real (Set.Iic E)| ≤ 6 * C ^ 2 * B *
      (max (min 1 (b - a) ^ (3⁻¹ : ℝ) + V E) ((N : ℝ) ^ (-5⁻¹ : ℝ)))⁻¹ := by
  have hN : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  set w : ℝ := ((N : ℝ) ^ 3)⁻¹ with hwdef
  have hw : 0 < w := by positivity
  have hN4 : (N : ℝ) ^ 4 * w = N := by rw [hwdef]; field_simp
  have hx : 0 < (N : ℝ) ^ (-5⁻¹ : ℝ) := by positivity
  have hx1 : (N : ℝ) ^ (-5⁻¹ : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
  have hq1 : min 1 (b - a) ^ (3⁻¹ : ℝ) ≤ 1 :=
    Real.rpow_le_one (le_min zero_le_one (sub_nonneg.2 hab)) (min_le_left _ _) (by norm_num)
  rcases lt_or_ge (N : ℝ) |E| with hE | hE
  · -- outside `[-N, N]` compare with the ends of this interval
    have hm : B ≤ 6 * C ^ 2 * B *
        (max (min 1 (b - a) ^ (3⁻¹ : ℝ) + V E) ((N : ℝ) ^ (-5⁻¹ : ℝ)))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (lt_max_of_lt_right hx)]
      have h3 : max (min 1 (b - a) ^ (3⁻¹ : ℝ) + V E) ((N : ℝ) ^ (-5⁻¹ : ℝ)) ≤ 6 * C ^ 2 :=
        (max_le (add_le_add hq1 (hVC E)) (by linarith)).trans (by nlinarith : 1 + C ≤ 6 * C ^ 2)
      rw [mul_comm]
      gcongr
    -- At either endpoint the adjacent gap has length at least one.
    have endpoint (j : ℤ) (hj : |(j : ℝ)| ≤ (N : ℝ) ^ 4 + 1) {x c d : ℝ}
        (hxj : j * w = x) (hcd : c + 1 ≤ d) (hcx : c ≤ x) (hxd : x ≤ d)
        (hgap : ∀ t ∈ Set.Ioo c d, t ∉ μ.support) : |F x - N * μ.real (Set.Iic x)| ≤ B := by
      have h := hgrid j hj c d (by linarith) hgap
      rw [hxj, min_eq_left (by linarith : 1 ≤ d - c), Real.one_rpow] at h
      refine (h (by linarith) (by linarith)).trans (mul_le_of_le_one_right (by linarith) ?_)
      exact inv_le_one_of_one_le₀ (le_max_of_le_left (le_add_of_nonneg_right (hV0 x)))
    refine (abs_sub_le_outside hF hF0 hFN hμ hNC ?_ ?_ hE).trans hm
    · exact endpoint (N ^ 4 : ℕ) (by push_cast; rw [abs_of_nonneg (by positivity)]; linarith)
        (by push_cast; exact hN4) hNC (by linarith) le_rfl fun t ht htK ↦ (hμ htK).2.not_gt ht.1
    · exact endpoint (-(N ^ 4 : ℕ)) (by
        push_cast
        rw [abs_neg, abs_of_nonneg (by positivity)]
        linarith)
        (by push_cast; rw [neg_mul, hN4]) (d := -C) (by linarith) le_rfl (by linarith)
        fun t ht htK ↦ (hμ htK).1.not_gt ht.2
  -- the two neighbours in the grid
  obtain ⟨hE1, hE2⟩ := abs_le.1 hE
  have g1 : ⌊E / w⌋ * w ≤ E := (le_div_iff₀ hw).1 (Int.floor_le _)
  have g2 : E < (⌊E / w⌋ + 1) * w := (div_lt_iff₀ hw).1 (Int.lt_floor_add_one _)
  have g4 : -((N : ℝ) ^ 4) - 1 ≤ ⌊E / w⌋ := le_of_mul_le_mul_right (by linarith) hw
  have g5 : (⌊E / w⌋ : ℝ) ≤ (N : ℝ) ^ 4 := le_of_mul_le_mul_right (by linarith) hw
  have hV' (y : ℝ) := le_add_of_grid_dist hN (by linarith : 0 ≤ C) (hV E y)
  have e1 := hgrid ⌊E / w⌋ (abs_le.2 ⟨by linarith, by linarith⟩) a b hab hg (by linarith)
    (by linarith)
  have e2 := hgrid (⌊E / w⌋ + 1) (by push_cast; exact abs_le.2 ⟨by linarith, by linarith⟩) a b hab
    hg (by push_cast; linarith) (by push_cast; linarith)
  push_cast at e2
  refine abs_sub_le_of_grid (V := V) hC hB hF (G := fun x ↦ N * μ.real (Set.Iic x))
    (fun x y hxy ↦ mul_le_mul_of_nonneg_left (measureReal_mono (Set.Iic_subset_Iic.2 hxy)) hN0.le)
    g1 g2.le ?_ hx hq1 hx1 (hVC E) (hV' _ ?_) (hV' _ ?_) e1 e2
  · have h3 := mul_le_mul_of_nonneg_left (hμC (⌊E / w⌋ * w) w hw) hN0.le
    have h5 : N * w ≤ 1 := by
      rw [hwdef, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact le_self_pow₀ hN (by norm_num)
    have h6 := mul_le_mul_of_nonneg_right h5 (by linarith : 0 ≤ C)
    rw [add_mul, one_mul]
    linarith
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The labels of the points of the grid. -/
private def gridLabels (N : ℕ) : Finset ℤ := Finset.Icc (-((N : ℤ) ^ 4 + 1)) ((N : ℤ) ^ 4 + 1)

private theorem card_gridLabels_le {N : ℕ} (hN : (5 : ℝ) ≤ N) :
    (Fintype.card (gridLabels N) : ℝ) ≤ (N : ℝ) ^ (5 : ℝ) := by
  have h : ((N : ℤ) ^ 4 + 1 + 1 - -((N : ℤ) ^ 4 + 1)).toNat = 2 * N ^ 4 + 3 := by
    have : (0 : ℤ) ≤ (N : ℤ) ^ 4 := by positivity
    zify
    rw [Int.toNat_of_nonneg (by linarith)]
    ring
  rw [Fintype.card_coe, gridLabels, Int.card_Icc, h, show (5 : ℝ) = (5 : ℕ) by norm_num,
    Real.rpow_natCast]
  push_cast
  have h3 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  nlinarith

private theorem mem_gridLabels {N : ℕ} {j : ℤ} (hj : |(j : ℝ)| ≤ (N : ℝ) ^ 4 + 1) :
    j ∈ gridLabels N := by
  rw [gridLabels, Finset.mem_Icc, ← abs_le]
  exact_mod_cast hj

/-- **The number of eigenvalues below a point, for all points on one event.** Let `H` be a
Wigner-type matrix of dimension `N ≥ N₀` with a flat and uniformly primitive variance matrix and
relative moment bounds, such that the solution of the quadratic vector equation is bounded by `Φ` on
the upper half-plane, and let `ρ` be the density of states. With probability at least `1 - N ^ (-D)`
the following holds for all intervals `(a, b)` that do not meet the support of `ρ` and all
`E ∈ [a - δ, b + δ]`: the number of eigenvalues in `(-∞, E]` differs from `N * ρ (-∞, E]` by at most
`N ^ ε * min {1 / w, N ^ (1 / 5)}`, where `w = min {1, b - a} ^ (1 / 3) + v(E)`. Every real `E` is
allowed, with `a = b = E`. -/
@[blueprint "thm:counting-gap-uniform"
  (title := /-- The counting function, uniformly on the line -/)
  (statement := /-- For all $C,p,\Phi\in\mathbb R$ and $L\in\mathbb N$ there is $\delta>0$, and for all $\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$, with the following property. Let $N\ge N_0$, and let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, such that the solution for the variance matrix is bounded by $\Phi$, \cref{def:matrix-solution-bounded}. Let $\rho$ be the density of states, \cref{def:matrix-density-of-states}. Then, with probability at least $1-N^{-D}$, for all $a\le b$ such that $(a,b)$ does not meet the support of $\rho$ and all $E\in[a-\delta,b+\delta]$, $\bigl|\#\{l:\lambda_l\le E\}-N\rho((-\infty,E])\bigr|\le N^\varepsilon\min\{\frac1w,N^{1/5}\}$, where $w=\min\{1,b-a\}^{1/3}+v(E)$ with $v$ from \cref{def:matrix-average-im}, and $\frac10=\infty$. -/)
  (proof := /-- For one point $E$ apply \cref{thm:counting-gap} to an interval for which $\min\{1,b-a\}$ is at least a constant multiple of the supremum over all intervals that are allowed for $E$. This gives the bound for all intervals. By \cref{lem:overwhelming-iInter} it holds on one event for all $E=jN^{-3}$ with $j\in\mathbb Z$ and $|j|\le N^4+1$. The function $v$ is bounded and Hölder continuous with exponent $\frac13$, \cref{lem:matrix-shape-data}, and by \cref{lem:counting-short-interval} the mass of an interval of length $N^{-3}$ is at most $CN^{-3}$. Both sides are increasing in $E$ apart from the error, so the bound follows for $|E|\le N$. For $E>N$ compare with $E=N$, where the interval $(C',N)$ outside the support gives $w\ge1$, and similarly for $E<-N$. -/)
  (latexEnv := "theorem")]
theorem exists_forall_forall_abs_eigenvalueCount_sub_le (C p Φ : ℝ) (L : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {ε D : ℝ}, 0 < ε → 0 < D → ∀ μ : ℕ → ℝ,
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ}
      (hH : IsPrimitiveWignerType H P C p L μ),
      SolutionBoundedBy (varianceMatrix H P) Φ →
      N₀ ≤ Fintype.card n →
      P {ω | ∀ a b E : ℝ, a ≤ b →
        (∀ t ∈ Set.Ioo a b, t ∉ (densityOfStates (varianceMatrix H P)).support) →
          a - δ ≤ E → E ≤ b + δ →
          |((hH.isWignerType.isHermitian ω).eigenvalueCount (Set.Iic E) : ℝ) -
            Fintype.card n * (densityOfStates (varianceMatrix H P)).real (Set.Iic E)| ≤
              (Fintype.card n : ℝ) ^ ε *
            (max (min 1 (b - a) ^ (3⁻¹ : ℝ) + averageIm (varianceMatrix H P) E)
              ((Fintype.card n : ℝ) ^ (-5⁻¹ : ℝ)))⁻¹}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨δ, hδ, hpt⟩ := exists_forall_forall_gap.{u, v} C p Φ L
  obtain ⟨δ', C', -, -, hshape⟩ := exists_forall_isShapeData_averageIm.{u} C p Φ L
  refine ⟨δ / 2, half_pos hδ, fun {ε D} hε hD μ ↦ ?_⟩
  let I := {d : PrimitiveWignerIndex.{u, v} C p L μ // Nonempty d.n ∧
    SolutionBoundedBy (varianceMatrix d.H d.P) Φ}
  have hne (i : I) : Nonempty i.val.n := i.property.1
  have hs (i : I) := hshape (i.val.prop.isVarianceProfileWithBoundedSolution i.property.2)
  let w (i : I) : ℝ := ((Fintype.card i.val.n : ℝ) ^ 3)⁻¹
  let J (i : I) := gridLabels (Fintype.card i.val.n)
  -- Use the same counting inequality on the grid and on the whole line.
  let bound (i : I) (ω : i.val.Ω) (r B a b E : ℝ) := a ≤ b → (∀ t ∈ Set.Ioo a b,
    t ∉ (densityOfStates (varianceMatrix i.val.H i.val.P)).support) → a - r ≤ E → E ≤ b + r →
    |((i.val.prop.isWignerType.isHermitian ω).eigenvalueCount (Set.Iic E) : ℝ) -
      Fintype.card i.val.n *
      (densityOfStates (varianceMatrix i.val.H i.val.P)).real (Set.Iic E)| ≤ B *
      (max (min 1 (b - a) ^ (3⁻¹ : ℝ) + averageIm (varianceMatrix i.val.H i.val.P) E)
        ((Fintype.card i.val.n : ℝ) ^ (-5⁻¹ : ℝ)))⁻¹
  have grid : OverwhelminglyLikely (fun i : I ↦ i.val.P) (fun i ↦ Fintype.card i.val.n) fun i ↦
      ⋂ j : J i, {ω | ∀ a b, bound i ω δ (2 * (Fintype.card i.val.n : ℝ) ^ (ε / 2))
        a b ((j : ℤ) * w i)} := by
    refine OverwhelminglyLikely.iInter (C := 5) ?_ fun D hD ↦ ?_
    · filter_upwards [eventually_le_size (fun i : I ↦ Fintype.card i.val.n) 5] with i hi
      exact card_gridLabels_le hi
    · obtain ⟨N₀, h⟩ := hpt (half_pos hε) hD μ
      exact ⟨N₀, fun q hq ↦ h q.1.val.prop q.1.property.2 hq
        (fun E ↦ (hs q.1).nonneg E (by simp)) _⟩
  -- Halve the radius so both neighboring grid points qualify.
  obtain ⟨N₀, h⟩ := (grid.mono_eventually (B := fun i : I ↦ {ω | ∀ a b E,
      bound i ω (δ / 2) ((Fintype.card i.val.n : ℝ) ^ ε) a b E}) (by
    filter_upwards [eventually_le_size (fun i : I ↦ Fintype.card i.val.n) (C' + 1),
      eventually_le_size (fun i : I ↦ Fintype.card i.val.n) (2 / δ),
      eventually_const_le_rpow (fun i : I ↦ Fintype.card i.val.n) (12 * C' ^ 2) (half_pos hε)]
      with i hN hNδ hK ω hω a b E hab hg g1 g2
    have hC' := (hs i).one_le
    have hN1 : (1 : ℝ) ≤ Fintype.card i.val.n := by linarith
    have hN0 : (0 : ℝ) < Fintype.card i.val.n := by linarith
    have hB : 1 ≤ (Fintype.card i.val.n : ℝ) ^ (ε / 2) := Real.one_le_rpow hN1 (by linarith)
    have hA := i.val.prop.isWignerType.isHermitian ω
    refine (abs_sub_le_of_forall_grid (δ := δ) (C := C')
      (F := fun E ↦ (hA.eigenvalueCount (Set.Iic E) : ℝ))
      (V := fun E ↦ averageIm (varianceMatrix i.val.H i.val.P) E)
      (B := 2 * (Fintype.card i.val.n : ℝ) ^ (ε / 2))
      (fun x y hxy ↦ Nat.cast_le.2 (hA.eigenvalueCount_mono (Set.Iic_subset_Iic.2 hxy)))
      (fun x ↦ Nat.cast_nonneg _) (fun x ↦ Nat.cast_le.2 ?_) hC' (fun x ↦ (hs i).nonneg _ (by simp))
      (fun x ↦ (hs i).le _ (by simp)) (fun x y ↦ ?_) (hs i).support_subset
      (fun x w hw ↦ measureReal_Iic_le_add_of_averageIm_le
        ((hs i).le _ (by simpa using hw.le)) hw le_rfl) (by linarith) hN ?_
      (fun j hj ↦ ?_) hab hg g1 g2).trans ?_
    · have := hA.eigenvalueCount_add_eigenvalueCount_compl (Set.Iic x)
      omega
    · have := (hs i).abs_sub_le x y (by simp) (by simp)
      rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
    · rw [show δ / 2 = (2 / δ)⁻¹ by rw [inv_div]]
      exact inv_anti₀ (by positivity) (hNδ.trans (le_self_pow₀ hN1 (by norm_num)))
    · exact Set.mem_iInter.1 hω ⟨j, mem_gridLabels hj⟩
    · refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (le_max_of_le_right (by positivity)))
      -- The second factor N^(ε/2) absorbs the loss from interpolation.
      conv_rhs => rw [← add_halves ε, Real.rpow_add hN0]
      nlinarith)) D hD
  exact ⟨N₀ ⊔ 1, fun {n Ω _ _ _ _ _ P H} hH hb hN ↦ h ⟨⟨n, Ω, P, H, hH⟩,
    Fintype.card_pos_iff.1 (le_sup_right.trans hN), hb⟩ (le_sup_left.trans hN)⟩

end RandomMatrix

end

end

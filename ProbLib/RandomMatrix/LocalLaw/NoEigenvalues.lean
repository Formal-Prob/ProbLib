/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import ProbLib.QVE.Measure
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType

import Architect
import ProbLib.LinearAlgebra.EigenvalueCount
import ProbLib.LinearAlgebra.OperatorNorm
import ProbLib.QVE.Shape.Gap
import ProbLib.RandomMatrix.LocalLaw.ConstantNorm
import ProbLib.RandomMatrix.LocalLaw.FullLaw
import ProbLib.RandomMatrix.LocalLaw.GapSize
import ProbLib.RandomMatrix.LocalLaw.WholeSpectrum

/-!
# No eigenvalues outside the spectrum

Let `H` be a Wigner-type matrix of dimension `N` with a flat and uniformly primitive variance matrix
and bounded solution of the quadratic vector equation. With overwhelming probability `H` has no
eigenvalue outside the support of the density of states, except at distances from the support that
are small compared with the typical distance of eigenvalues at an edge. More precisely, let `(a, b)`
be an interval that does not meet the support, and let
`d = N ^ (γ - 2 / 3) * min {1, b - a} ^ (-1 / 3)`. Then `H` has no eigenvalue in `(a + d, b - d)`.
This holds simultaneously for all intervals. In particular, there are no eigenvalues at distance
more than `N ^ (γ - 2 / 3)` to the left or to the right of the support.

## Main statements

* `RandomMatrix.exists_forall_eigenvalues_notMem_gap`: no eigenvalues in gaps and outside the
  support.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Corollary 1.10

## Tags

random matrix, extreme eigenvalues, spectral gap, density of states
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory

namespace RandomMatrix

universe u v

/-- The arithmetic of the proof, with `g = N ^ (γ / 4)`, `η = N ^ (-2 / 3)` and `x = N η`. -/
private theorem two_mul_add_lt_one {N γ η θ K v e : ℝ} (hN : 1 ≤ N) (hγ : 0 < γ)
    (hη : η = N ^ (-(2 / 3) : ℝ)) (hK : 0 ≤ K) (hθ : N ^ (γ - 2 / 3) ≤ θ) (hv : v ≤ K * (η / √θ))
    (he : e ≤ N ^ (γ / 4) * ((η / θ + (N * η * √θ)⁻¹) / (N * η)))
    (hN₀ : 2 * K + 5 ≤ N ^ (γ / 4)) : 2 * (N * η) * (v + e) < 1 := by
  have hN0 : 0 < N := by linarith
  have hη0 : 0 < η := hη ▸ by positivity
  have hθ0 : 0 < θ := (by positivity : 0 < N ^ (γ - 2 / 3)).trans_le hθ
  set g := N ^ (γ / 4) with hg
  have hg1 : 1 ≤ g := Real.one_le_rpow hN (by positivity)
  have hg0 : 0 < g := by linarith
  have hs : N ^ (-3⁻¹ : ℝ) * g ^ 2 ≤ √θ := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hθ)
    rw [hg, mul_pow, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le,
      ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
    congr 1
    push_cast
    ring
  have hx : N * η * η = N ^ (-3⁻¹ : ℝ) := by
    rw [hη]
    nth_rewrite 1 [← Real.rpow_one N]
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    norm_num
  set c := N ^ (-3⁻¹ : ℝ) with hc
  have hc0 : 0 < c := by positivity
  have hsθ : 0 < √θ := Real.sqrt_pos.2 hθ0
  have hcs : c / √θ ≤ (g ^ 2)⁻¹ := by
    rw [div_le_iff₀ hsθ, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact hs
  have h1 : N * η * v ≤ K * (g ^ 2)⁻¹ := by
    calc N * η * v ≤ N * η * (K * (η / √θ)) := by gcongr
      _ = K * (N * η * η / √θ) := by ring
      _ ≤ _ := by rw [hx]; gcongr
  have hηθ : η / θ ≤ (g ^ 2)⁻¹ := by
    have h2 : η = c ^ 2 := by
      rw [hη, hc, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      norm_num
    rw [← Real.sq_sqrt hθ0.le, h2, ← div_pow]
    refine (pow_le_pow_left₀ (by positivity) hcs 2).trans ?_
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hg1)) two_ne_zero
  have hxs : (N * η * √θ)⁻¹ ≤ (g ^ 2)⁻¹ := by
    have h2 : (N * η)⁻¹ = c := by
      rw [hη, hc]
      nth_rewrite 1 [← Real.rpow_one N]
      rw [← Real.rpow_add hN0, ← Real.rpow_neg hN0.le]
      norm_num
    rw [mul_inv, h2, ← div_eq_mul_inv]
    exact hcs
  have h2 : N * η * e ≤ g * ((g ^ 2)⁻¹ + (g ^ 2)⁻¹) := by
    calc N * η * e ≤ N * η * (g * ((η / θ + (N * η * √θ)⁻¹) / (N * η))) := by gcongr
      _ = g * (η / θ + (N * η * √θ)⁻¹) := by field_simp
      _ ≤ _ := by gcongr
  have h3 : g * ((g ^ 2)⁻¹ + (g ^ 2)⁻¹) = 2 * g⁻¹ := by field_simp; norm_num
  have h4 : K * (g ^ 2)⁻¹ ≤ K * g⁻¹ := by
    gcongr
    exact le_self_pow₀ hg1 two_ne_zero
  have h5 : (2 * K + 4) * g⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hg0]
    linarith
  linarith

/-- The distance of a point to the support. -/
private theorem le_infDist_image {S : Set ℝ} (hS : S.Nonempty) {a b d : ℝ} {z : ℂ}
    (hg : ∀ t ∈ Set.Ioo a b, t ∉ S) (ha : a + d ≤ z.re) (hb : z.re ≤ b - d) :
    d ≤ Metric.infDist z (Complex.ofReal '' S) := by
  refine (Metric.le_infDist (hS.image _)).2 ?_
  rintro _ ⟨t, ht, rfl⟩
  have h1 : |z.re - t| ≤ dist z t := by
    rw [dist_eq_norm]
    simpa using Complex.abs_re_le_norm (z - t)
  refine le_trans ?_ h1
  by_contra! h2
  obtain ⟨h3, h4⟩ := abs_lt.1 h2
  exact hg t ⟨by linarith, by linarith⟩ ht

/-- At height N^(-2/3) the squared factor (Nη)² restores the missing power N^(2/3). -/
@[blueprint "lem:gap-height-square"
  (title := /-- The height for testing a gap -/)
  (statement := /-- If $N>0$, $\eta=N^{-2/3}$ and $\theta\ge N^{\gamma-2/3}$, then $N^\gamma\le\theta(N\eta)^2$. -/)
  (proof := /-- Multiply the lower bound by $N^{2/3}$. -/)
  (latexEnv := "lemma")]
private theorem rpow_le_mul_height_sq {N γ θ η : ℝ} (hN : 0 < N) (hθ : N ^ (γ - 2 / 3) ≤ θ)
    (hη : η = N ^ (-(2 / 3) : ℝ)) : N ^ γ ≤ θ * (N * η) ^ 2 := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hθ (sq_nonneg _))
  rw [hη]
  nth_rewrite 3 [← Real.rpow_one N]
  rw [← Real.rpow_add hN, ← Real.rpow_mul_natCast hN.le, ← Real.rpow_add hN]
  congr 1
  push_cast
  ring

/-- The absence of eigenvalues close to one point `E` of an interval outside the support, at
distance `N ^ (γ - 2 / 3) * min {1, b - a} ^ (-1 / 3)` from the ends. -/
private theorem exists_forall_eigenvalueCount_closedBall_eq_zero (C p Φ : ℝ) (L : ℕ) {γ D : ℝ}
    (hγ : 0 < γ) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ}
      (hH : IsPrimitiveWignerType H P C p L μ),
      SolutionBoundedBy (varianceMatrix H P) Φ →
      N₀ ≤ Fintype.card n → ∀ {a b E d : ℝ}, (∀ t ∈ Set.Ioo a b, t ∉
        (densityOfStates (varianceMatrix H P)).support) →
      E ∈ Set.Ioo a b → a + d ≤ E → E ≤ b - d →
      (Fintype.card n : ℝ) ^ (γ - 2 / 3) ≤ min 1 (b - a) ^ (3⁻¹ : ℝ) * d →
      P {ω | (hH.isWignerType.isHermitian ω).eigenvalueCount
        (Metric.closedBall E ((Fintype.card n : ℝ) ^ (-(2 / 3) : ℝ))) = 0}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨K, hK, hgap⟩ :=
    QVE.exists_forall_integral_im_le_of_mem_gap.{u} C.toNNReal 0 Φ (ENNReal.ofReal p) L
  obtain ⟨N₁, h₁⟩ := exists_forall_localLaw_of_mem_gap.{u, v} C p Φ L
    (by norm_num : (0 : ℝ) < 1 / 3) hγ (by positivity : 0 < γ / 4) hD μ
  obtain ⟨N₂, h₂⟩ := eventually_atTop.1 (((tendsto_rpow_atTop (by positivity : 0 < γ / 4)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * K + 5))
  refine ⟨N₁ ⊔ N₂ ⊔ 1, fun {n Ω _ _ _ _ _ P H} hH hb hN {a b E d} hg hE ha hb' hd ↦ ?_⟩
  have hN1 : 1 ≤ Fintype.card n := le_sup_right.trans hN
  have hN1' : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < Fintype.card n := by linarith
  have : Nonempty n := Fintype.card_pos_iff.1 hN1
  set η := (Fintype.card n : ℝ) ^ (-(2 / 3) : ℝ) with hη
  have hη0 : 0 < η := by positivity
  set s := varianceMatrix H P
  set z : ℂ := E + η * Complex.I with hz
  have hzi : z.im = η := by simp [hz]
  have hzr : z.re = E := by simp [hz]
  have hz0 : 0 < z.im := hzi ▸ hη0
  have hv := averageIm_pos s hz0
  set S := (densityOfStates s).support with hS
  have hq : 0 < min 1 (b - a) := lt_min one_pos (by linarith [hE.1, hE.2])
  have hd0 : 0 < d := by
    have h := (by positivity : 0 < (Fintype.card n : ℝ) ^ (γ - 2 / 3)).trans_le hd
    exact pos_of_mul_pos_right h (by positivity)
  -- the distance of `z` to the support is at least `d`
  have hdist : d ≤ Metric.infDist z (Complex.ofReal '' S) :=
    le_infDist_image (Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)) hg
      (by rwa [hzr]) (by rwa [hzr])
  set θ := (min 1 (b - a) ^ (3⁻¹ : ℝ) + averageIm s z) *
    Metric.infDist z (Complex.ofReal '' S) with hθ
  -- At height N^(-2/3) the distance estimate gives exactly the local law threshold.
  have hθ1 : (Fintype.card n : ℝ) ^ (γ - 2 / 3) ≤ θ :=
    hd.trans (mul_le_mul (le_add_of_nonneg_right hv.le) hdist hd0.le (by positivity))
  have hθx := rpow_le_mul_height_sq hN0 hθ1 (hzi.trans hη)
  -- The deterministic gap estimate bounds the imaginary part of the reference solution.
  have hvK : averageIm s z ≤ K * (η / √θ) := by
    have hs : IsVarianceProfileWithBoundedSolution s C p L Φ :=
      hH.isVarianceProfileWithBoundedSolution hb
    have g := hgap hs.hasBoundedSolution_profile
    simp only [QVE.profileKernel_uniformOn] at g
    have g := g a b z hg hz0 (hzr ▸ hE)
    rwa [← averageIm_eq_integral s hz0, hzi] at g
  -- The local law now puts the integer count strictly below one.
  refine le_trans (measure_mono (Set.compl_subset_compl.2 fun ω hω ↦ ?_))
    (h₁ hH hb (le_sup_left.trans (le_sup_left.trans hN)) (z := z)
      (by rw [hzi, hη]; norm_num) hg (hzr ▸ hE) hθ hθx (y := fun _ ↦ 1) (by simp))
  have h2 := hω.2
  simp only [one_mul, hzi] at h2
  have h3 := eigenvalueCount_closedBall_le_average (hH.isWignerType.isHermitian ω)
    (QVE.solution s.toKernel 0 z) E hη0
  rw [← hz, ← averageIm_eq s hz0] at h3
  have h5 := two_mul_add_lt_one hN1' hγ hη (by linarith) hθ1 hvK
    (h2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)))
    (h₂ _ (le_sup_right.trans (le_sup_left.trans hN)))
  have h6 : ((hH.isWignerType.isHermitian ω).eigenvalueCount (Metric.closedBall E η) : ℝ) < 1 := by
    refine (h3.trans_eq ?_).trans_lt h5
    ring
  exact Nat.lt_one_iff.1 (by exact_mod_cast h6)

/-- The arithmetic of the distances to the ends of an interval. -/
private theorem gap_distance_bounds {N γ a b : ℝ} (hN : 1 ≤ N) (h2 : 2 ≤ N ^ (γ / 2))
    (hab : a < b) :
    2 * N ^ (-(2 / 3) : ℝ) ≤ N ^ (γ - 2 / 3) * min 1 (b - a) ^ (-3⁻¹ : ℝ) ∧
      N ^ (γ / 2 - 2 / 3) ≤ min 1 (b - a) ^ (3⁻¹ : ℝ) *
        (N ^ (γ - 2 / 3) * min 1 (b - a) ^ (-3⁻¹ : ℝ) / 2) ∧
      N ^ (1 / 3 : ℝ) = N * N ^ (-(2 / 3) : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hm : 0 < min 1 (b - a) := lt_min one_pos (sub_pos.2 hab)
  have hq : 0 < min 1 (b - a) ^ (3⁻¹ : ℝ) := by positivity
  have hq1 : min 1 (b - a) ^ (3⁻¹ : ℝ) ≤ 1 :=
    Real.rpow_le_one hm.le (min_le_left _ _) (by norm_num)
  have h3 : N ^ (γ - 2 / 3) = N ^ (γ / 2 - 2 / 3) * N ^ (γ / 2) := by
    rw [← Real.rpow_add hN0]
    ring_nf
  have h4 : N ^ (γ / 2 - 2 / 3) = N ^ (-(2 / 3) : ℝ) * N ^ (γ / 2) := by
    rw [← Real.rpow_add hN0]
    ring_nf
  have h5 : 0 < N ^ (-(2 / 3) : ℝ) := by positivity
  have h6 : 0 < N ^ (γ / 2 - 2 / 3) := by positivity
  rw [Real.rpow_neg hm.le]
  refine ⟨?_, ?_, ?_⟩
  · calc 2 * N ^ (-(2 / 3) : ℝ) ≤ N ^ (γ - 2 / 3) := by rw [h3, h4]; nlinarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) ((one_le_inv₀ hq).2 hq1)
  · refine le_of_le_of_eq (b := N ^ (γ - 2 / 3) / 2) (by rw [h3]; nlinarith) ?_
    field_simp
  · nth_rewrite 2 [← Real.rpow_one N]
    rw [← Real.rpow_add hN0]
    norm_num

/-- A point of an interval has a neighbour in the grid of width `η` that is still far from the ends.
-/
private theorem exists_int_mul_mem {N η d a b x : ℝ} (hη : 0 < η) (hB : |x| ≤ N * η - η)
    (hd : 2 * η ≤ d) (hx : x ∈ Set.Ioo (a + d) (b - d)) :
    ∃ j : ℤ, |(j : ℝ)| ≤ N ∧ x ∈ Metric.closedBall (j * η) η ∧ (j * η : ℝ) ∈ Set.Ioo a b ∧
      a + d / 2 ≤ j * η ∧ j * η ≤ b - d / 2 := by
  have h1 : ⌊x / η⌋ * η ≤ x := (le_div_iff₀ hη).1 (Int.floor_le _)
  have h2 : x < (⌊x / η⌋ + 1) * η := (div_lt_iff₀ hη).1 (Int.lt_floor_add_one _)
  obtain ⟨h3, h4⟩ := abs_le.1 hB
  obtain ⟨h5, h6⟩ := hx
  refine ⟨⌊x / η⌋, abs_le.2 ⟨?_, ?_⟩, ?_, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · exact le_of_mul_le_mul_right (by linarith) hη
  · exact le_of_mul_le_mul_right (by linarith) hη
  · rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith

/-- **No eigenvalues outside the spectrum.** Let `H` be a Wigner-type matrix of dimension `N ≥ N₀`
with a flat and uniformly primitive variance matrix and relative moment bounds, such that the
solution of the quadratic vector equation is bounded by `Φ` on the upper half-plane. Then with
probability at least `1 - N ^ (-D)` the following holds for all intervals `(a, b)`, `a < b`, that do
not meet the support of the density of states: no eigenvalue of `H` is in `(a + d, b - d)`, where
`d = N ^ (γ - 2 / 3) * min {1, b - a} ^ (-1 / 3)`. If the interval is so short that `b - a ≤ 2 d`,
then there is nothing to prove. With `b = a + M` and `M → ∞` this shows that there are no
eigenvalues above `a + N ^ (γ - 2 / 3)` if the support is in `(-∞, a]`, and similarly below the
support. -/
@[blueprint "thm:no-eigenvalues-in-gap"
  (title := /-- No eigenvalues outside the spectrum -/)
  (statement := /-- For all $C,p,\Phi\in\mathbb R$, $L\in\mathbb N$, $\gamma,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, and let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, such that the solution for the variance matrix is bounded by $\Phi$, \cref{def:matrix-solution-bounded}. Then, with probability at least $1-N^{-D}$, the following holds for all intervals $(a,b)$ that do not meet the support of the density of states, \cref{def:matrix-density-of-states}: $H$ has no eigenvalue in $(a+d,b-d)$, where $d=N^{\gamma-2/3}\min\{1,b-a\}^{-1/3}$. -/)
  (proof := /-- Let $\eta=N^{-2/3}$, let $q=\min\{1,b-a\}^{1/3}$, and let $E\in(a,b)$ have distance at least $d'=N^{\gamma/2-2/3}/q$ to $a$ and $b$. For $z=E+i\eta$ the number $\theta=(q+v)\operatorname{dist}(z,\operatorname{supp}\rho)$ is at least $qd'=N^{\gamma/2-2/3}$, so $\theta(N\eta)^2\ge N^{\gamma/2}$ and \cref{thm:local-law-in-gap} applies: the averaged error is at most $\frac{N^{\gamma/8}}{N\eta}\big(\frac\eta\theta+\frac1{N\eta\sqrt\theta}\big)$. By \cref{thm:solution-above-gap}, $v\le K\frac\eta{\sqrt\theta}$. By \cref{lem:eigenvalue-count-average} the number of eigenvalues in $[E-\eta,E+\eta]$ is at most $(2K+4)N^{-\gamma/8}<1$ for large $N$, so it is $0$. By \cref{lem:overwhelming-iInter} this holds simultaneously for all such points $E=j\eta$ with $j\in\mathbb Z$, $|j|\le N$. By \cref{thm:norm-constant,lem:eigenvalue-le-opnorm} all eigenvalues are in $[-2\sqrt C-1,2\sqrt C+1]$. An eigenvalue in $(a+d,b-d)$ is at distance at most $\eta$ from a point $j\eta$, which has distance at least $\frac d2\ge d'$ to $a$ and $b$, a contradiction. -/)
  (latexEnv := "theorem")]
theorem exists_forall_eigenvalues_notMem_gap (C p Φ : ℝ) (L : ℕ) {γ D : ℝ} (hγ : 0 < γ)
    (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ}
      (hH : IsPrimitiveWignerType H P C p L μ),
      SolutionBoundedBy (varianceMatrix H P) Φ →
      N₀ ≤ Fintype.card n →
      P {ω | ∀ a b : ℝ, a < b → (∀ t ∈ Set.Ioo a b, t ∉
          (densityOfStates (varianceMatrix H P)).support) →
          ∀ i, (hH.isWignerType.isHermitian ω).eigenvalues i ∉
            Set.Ioo (a + (Fintype.card n : ℝ) ^ (γ - 2 / 3) * min 1 (b - a) ^ (-3⁻¹ : ℝ))
              (b - (Fintype.card n : ℝ) ^ (γ - 2 / 3) * min 1 (b - a) ^ (-3⁻¹ : ℝ))}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  let I := {d : PrimitiveWignerIndex.{u, v} C p L μ // SolutionBoundedBy (varianceMatrix d.H d.P) Φ}
  have hW (i : I) := i.val.prop.isWignerType
  let η (i : I) : ℝ := (Fintype.card i.val.n : ℝ) ^ (-(2 / 3) : ℝ)
  -- the points of the grid that are far from the ends of an interval outside the support
  let good (i : I) (E : ℝ) : Prop :=
    ∃ a b d : ℝ,
      (∀ t ∈ Set.Ioo a b, t ∉ (densityOfStates (varianceMatrix i.val.H i.val.P)).support) ∧
      E ∈ Set.Ioo a b ∧
    a + d ≤ E ∧ E ≤ b - d ∧
    (Fintype.card i.val.n : ℝ) ^ (γ / 2 - 2 / 3) ≤ min 1 (b - a) ^ (3⁻¹ : ℝ) * d
  let J (i : I) := Finset.Icc (-(Fintype.card i.val.n : ℤ)) (Fintype.card i.val.n)
  have h1 : OverwhelminglyLikely (fun i : I ↦ i.val.P) (fun i ↦ Fintype.card i.val.n) fun i ↦
      ⋂ j : J i, {ω | good i ((j : ℤ) * η i) → ((hW i).isHermitian ω).eigenvalueCount
        (Metric.closedBall ((j : ℤ) * η i) (η i)) = 0} := by
    refine OverwhelminglyLikely.iInter (C := 2) ?_ fun D hD ↦ ?_
    · filter_upwards [eventually_le_size (fun i : I ↦ Fintype.card i.val.n) 3] with i hi
      rw [Fintype.card_coe, Int.card_Icc]
      have : ((Fintype.card i.val.n : ℤ) + 1 - -(Fintype.card i.val.n : ℤ)).toNat =
        2 * Fintype.card i.val.n + 1 := by omega
      rw [this, Real.rpow_two]
      push_cast
      nlinarith
    · obtain ⟨N₀, h⟩ := exists_forall_eigenvalueCount_closedBall_eq_zero.{u, v} C p Φ L
        (half_pos hγ) hD μ
      refine ⟨N₀, fun q hq ↦ ?_⟩
      by_cases hg : good q.1 ((q.2 : ℤ) * η q.1)
      · obtain ⟨a, b, d, g1, g2, g3, g4, g5⟩ := hg
        refine (measure_mono (Set.compl_subset_compl.2 ?_)).trans
          (h q.1.val.prop q.1.property hq g1 g2 g3 g4 g5)
        exact fun ω hω _ ↦ hω
      · simp [hg]
  have h2 := overwhelminglyLikely_norm_le_two_mul_sqrt_add (P := fun i : I ↦ i.val.P)
    (n := fun i ↦ i.val.n) (H := fun i ↦ i.val.H) hW (fun i ↦ i.val.prop.isFlat)
    (fun i ↦ i.val.prop.moments) one_pos
  have h3 := (h1.inter h2).mono_eventually (B := fun i ↦ {ω | ∀ a b : ℝ, a < b →
      (∀ t ∈ Set.Ioo a b, t ∉ (densityOfStates (varianceMatrix i.val.H i.val.P)).support) →
        ∀ k, ((hW i).isHermitian ω).eigenvalues k ∉
          Set.Ioo (a + (Fintype.card i.val.n : ℝ) ^ (γ - 2 / 3) * min 1 (b - a) ^ (-3⁻¹ : ℝ))
            (b - (Fintype.card i.val.n : ℝ) ^ (γ - 2 / 3) * min 1 (b - a) ^ (-3⁻¹ : ℝ))}) (by
    filter_upwards [eventually_le_size (fun i : I ↦ Fintype.card i.val.n) 1,
      eventually_const_le_rpow (fun i : I ↦ Fintype.card i.val.n) (2 * √C + 2)
        (by norm_num : (0 : ℝ) < 1 / 3),
      eventually_const_le_rpow (fun i : I ↦ Fintype.card i.val.n) 2 (half_pos hγ)]
      with i hN hB h2N ω ⟨ω1, ω2⟩ a b hab hg k hk
    obtain ⟨e1, e2, e3⟩ := gap_distance_bounds hN h2N hab
    have hη0 : 0 < η i := Real.rpow_pos_of_pos (by linarith) _
    have hη1 : η i ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
    have hB' : 2 * √C + 1 ≤ Fintype.card i.val.n * η i - η i := by
      have e3 : (Fintype.card i.val.n : ℝ) ^ (1 / 3 : ℝ) = Fintype.card i.val.n * η i := e3
      linarith
    obtain ⟨j, j1, j2, j3, j4, j5⟩ := exists_int_mul_mem hη0
      (((abs_le_l2_opNorm_of_mem_spectrum
          (((hW i).isHermitian ω).eigenvalues_mem_spectrum_real k)).trans ω2).trans hB') e1 hk
    have hj : j ∈ J i := by
      rw [Finset.mem_Icc]
      obtain ⟨j6, j7⟩ := abs_le.1 j1
      exact ⟨by exact_mod_cast j6, by exact_mod_cast j7⟩
    have h0 := Set.mem_iInter.1 ω1 ⟨j, hj⟩ ⟨a, b, _, hg, j3, j4, j5, e2⟩
    rw [IsHermitian.eigenvalueCount, Set.ncard_eq_zero (Set.toFinite _)] at h0
    exact Set.eq_empty_iff_forall_notMem.1 h0 k j2)
  obtain ⟨N₀, h⟩ := h3 D hD
  exact ⟨N₀, fun {n Ω _ _ _ _ _ P H} hH hb hN ↦ h ⟨⟨n, Ω, P, H, hH⟩, hb⟩ hN⟩

end RandomMatrix

end

end

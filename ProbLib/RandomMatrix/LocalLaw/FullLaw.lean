/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Measure
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.LocalLaw.GapSize
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.RandomMatrix.LocalLaw.LargeParameter
import ProbLib.RandomMatrix.LocalLaw.WholeSpectrum

/-!
# The local law for Wigner-type matrices with explicit errors

Let `H` be a Wigner-type matrix of dimension `N` with a flat and uniformly primitive variance matrix, such that
the solution `m` of the quadratic vector equation is bounded on the upper half-plane, and let `G` be the
Green function at `z`. The local law holds for all `z` with `Im z ≥ N ^ (-1 + γ)`, without an upper limit for `‖z‖`.
The errors are explicit in terms of the density of states. Let `x = N Im z`, let `v` be the average of `Im m`,
which is `π` times the smoothed density `ρ(z)`, and let `Δ` be the length of a gap in the support of the
density of states close to `Re z`, truncated at `1`.

* The entries of `G - diag m` are of size `√(v / x) + 1 / x + e`, and averages of `G k k - m k` are of size `e`, where
  `e = min {x ^ (-1 / 2), κ / x}` with `κ = 1 / (Δ ^ (1 / 3) + v)`.
* If `Re z` is in the gap and `θ = (Δ ^ (1 / 3) + v) dist(z, supp)` is at least `N ^ γ' / x ^ 2`, then this holds with
  `κ = Im z / θ + 1 / (x √θ)`.

The gap is given as an interval `(a, b)` that does not meet the support. It need not be a full component of
the complement, and it may be empty, `a = b`, in which case `κ = 1 / v`. Let `α` and `β` be the lowest and the highest
point of the support and `τ = Re z`. The printed statement of the reference follows from these choices:

* if `τ` is in an internal gap or at distance at most `δ` from it, then `(a, b)` is this gap;
* if `τ ≤ α + δ`, then `b = α` and `a = min {τ, α} - 1`, so that the length counts as `1`;
* if `τ ≥ β - δ`, then `a = β` and `b = max {τ, β} + 1`;
* otherwise `a = b = τ`.

## Main statements

* `RandomMatrix.exists_forall_localLaw_of_gap`: the first law.
* `RandomMatrix.exists_forall_localLaw_of_mem_gap`: the improved law outside the spectrum.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Theorem 1.7

## Tags

random matrix, local law, Wigner-type matrix, density of states, spectral gap
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open CubicEquation (errorSize linearErrorSize)

namespace RandomMatrix

universe u v

/-- Errors with a constant `K` are at most the errors for a larger power of `N`. -/
private theorem rpow_mul_le {N ε K V X t e e' : ℝ} (hN : 0 < N) (h : K * N ^ (ε / 2) ≤ N ^ ε)
    (hV : 0 ≤ V) (hX : 0 ≤ X) (ht : t ≤ K * (V + X + e')) (he : e ≤ K * e') (he' : 0 ≤ e') :
    N ^ (ε / 2) * t ≤ N ^ ε * (V + X + e') ∧ N ^ (ε / 2) * e ≤ N ^ ε * e' := by
  have h0 : 0 < N ^ (ε / 2) := by positivity
  have key {f g : ℝ} (hf : f ≤ K * g) (hg : 0 ≤ g) : N ^ (ε / 2) * f ≤ N ^ ε * g := by
    calc _ ≤ N ^ (ε / 2) * (K * g) := by gcongr
      _ = K * N ^ (ε / 2) * g := by ring
      _ ≤ _ := by gcongr
  exact ⟨key ht (by positivity), key he he'⟩

/-- The same for a bound of the entries that contains the bound `e` of the average. -/
private theorem rpow_mul_add_le {N ε K V X e e' : ℝ} (hN : 0 < N) (h : K * N ^ (ε / 2) ≤ N ^ ε)
    (hK : 1 ≤ K) (hV : 0 ≤ V) (hX : 0 ≤ X) (he : e ≤ K * e') (he' : 0 ≤ e') :
    N ^ (ε / 2) * (V + X + e) ≤ N ^ ε * (V + X + e') ∧ N ^ (ε / 2) * e ≤ N ^ ε * e' := by
  refine rpow_mul_le hN h hV hX ?_ he he'
  have : V + X ≤ K * (V + X) := le_mul_of_one_le_left (by positivity) hK
  linarith

/-- For large `N` a constant is absorbed by a power of `N`. -/
private theorem exists_nat_forall_const_mul_rpow_le (D : ℝ) {a b : ℝ} (hab : a < b) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → D * (N : ℝ) ^ a ≤ (N : ℝ) ^ b := by
  have h := eventually_const_mul_rpow_le (fun N : ℕ ↦ N) D hab
  rw [comap_id', eventually_atTop] at h
  obtain ⟨N₀, h⟩ := h
  exact ⟨N₀ ⊔ 1, le_sup_right, fun N hN ↦ h N (le_sup_left.trans hN)⟩

/-- The law for large parameters, for one matrix. -/
private theorem exists_forall_localLawEvent_of_le_norm (C p : ℝ) (L : ℕ) {ε D : ℝ} (hε : 0 < ε)
    (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ → N₀ ≤ Fintype.card n → ∀ {z : ℂ}, 0 < z.im →
      2 * √C + 2 ≤ ‖z‖ → ∀ {y : n → ℂ}, (∀ k, ‖y k‖ ≤ 1) →
      P (localLawEvent H (QVE.solution (varianceMatrix H P).toKernel 0 z) z y
        ((Fintype.card n : ℝ) ^ ε * (√(Fintype.card n) * ‖z‖)⁻¹)
        ((Fintype.card n : ℝ) ^ ε * (Fintype.card n * ‖z‖)⁻¹))ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  let I := Σ d : PrimitiveWignerIndex.{u, v} C p L μ, {x : ℂ × (d.n → ℂ) // Nonempty d.n ∧
      0 < x.1.im ∧ 2 * √C + 2 ≤ ‖x.1‖ ∧ ∀ k, ‖x.2 k‖ ≤ 1}
  have data := fun i : I ↦ i.2.property
  simp only [forall_and] at data
  obtain ⟨hne, him, hnorm, hweight⟩ := data
  obtain ⟨N₀, h⟩ := overwhelminglyLikely_localLaw_of_le_norm (ι := I) (Ω := fun i ↦ i.1.Ω)
    (P := fun i ↦ i.1.P) (n := fun i ↦ i.1.n) (H := fun i ↦ i.1.H) (z := fun i ↦ i.2.val.1)
    (w := fun i ↦ i.2.val.2) (fun i ↦ i.1.prop.isWignerType) (fun i ↦ i.1.prop.isFlat)
    (fun i ↦ i.1.prop.moments) hweight him hnorm hε D hD
  exact ⟨N₀ ⊔ 1, fun {n Ω _ _ _ _ _ P H} hH hN {z} hz hR {y} hy ↦
    h ⟨⟨n, Ω, P, H, hH⟩, (z, y), Fintype.card_pos_iff.1 (le_sup_right.trans hN), hz, hR, hy⟩
      (le_sup_left.trans hN)⟩

/-- **The local law for Wigner-type matrices.** Let `H` be a Wigner-type matrix of dimension `N ≥ N₀` with a
flat and uniformly primitive variance matrix and relative moment bounds, such that the solution `m` is
bounded by `Φ` on the upper half-plane. Let `Im z ≥ N ^ (-1 + γ)` and `x = N * Im z`, and let `(a, b)` be an
interval that does not meet the support of the density of states, with `Re z` in `[a - δ, b + δ]`. Then, with
probability at least `1 - N ^ (-D)`, the entries of `G - diag m` are at most
`N ^ ε * (√(v / x) + 1 / x + e)`, and the average of `G k k - m k` with weights bounded by `1` is at most `N ^ ε * e`,
where `e = min {x ^ (-1 / 2), κ / x}` and `1 / κ = min {1, b - a} ^ (1 / 3) + v`. The number `δ` depends only on `C`,
`p`, `L` and `Φ`. Every `z` is allowed, since `a = b = Re z` is allowed. -/
@[blueprint "thm:local-law-gap"
  (title := /-- The local law for Wigner-type matrices -/)
  (statement := /-- For all $C,p,\Phi\in\mathbb R$ and $L\in\mathbb N$ there is $\delta>0$, and for all $\gamma,\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$, with the following property. Let $N\ge N_0$, and let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, such that the solution $m$ of \cref{def:qve-the-solution} for the variance matrix is bounded by $\Phi$, \cref{def:matrix-solution-bounded}. Let $\operatorname{Im}z\ge N^{-1+\gamma}$, $x=N\operatorname{Im}z$ and $|y_k|\le1$. Let $a\le b$ be such that $(a,b)$ does not meet the support of the density of states, \cref{def:matrix-density-of-states}, and $a-\delta\le\operatorname{Re}z\le b+\delta$. Let $v$ be the average of $\operatorname{Im}m(z)$, \cref{def:matrix-average-im}, $\kappa=\big(\min\{1,b-a\}^{1/3}+v\big)^{-1}$ and $e=\min\{x^{-1/2},\frac\kappa x\}$, \cref{def:cubic-error-size}. Then, with probability at least $1-N^{-D}$, $|G_{kl}(z)-m_k(z)\delta_{kl}|\le N^\varepsilon\big(\sqrt{\frac vx}+\frac1x+e\big)$ for all $k,l$, and $|\frac1N\sum_ky_k(G_{kk}(z)-m_k(z))|\le N^\varepsilon e$. -/)
  (proof := /-- For $|z|\le2\sqrt C+2$ use \cref{thm:local-law-whole-spectrum} with $\frac\varepsilon2$. By \cref{prop:gap-critical-scale,lem:cubic-error-size-comparison} its error $\min\{x^{-1/2},\frac1{\omega x}\}$ is at most a constant times $e$, and the constant is at most $N^{\varepsilon/2}$ for large $N$. For $|z|\ge2\sqrt C+2$ use \cref{thm:local-law-large-parameter} and compare the errors by \cref{lem:gap-errors-large-parameter}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_localLaw_of_gap (C p Φ : ℝ) (L : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {γ ε D : ℝ}, 0 < γ → 0 < ε → 0 < D → ∀ μ : ℕ → ℝ,
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ →
      SolutionBoundedBy (varianceMatrix H P) Φ →
      N₀ ≤ Fintype.card n → ∀ {z : ℂ}, (Fintype.card n : ℝ) ^ (-1 + γ) ≤ z.im →
      ∀ {a b : ℝ}, a ≤ b → (∀ t ∈ Set.Ioo a b, t ∉ (densityOfStates (varianceMatrix H P)).support) →
      a - δ ≤ z.re → z.re ≤ b + δ → ∀ {y : n → ℂ}, (∀ k, ‖y k‖ ≤ 1) →
      P {ω | (∀ k l, ‖(greenFunction (H ω) z -
            diagonal (QVE.solution (varianceMatrix H P).toKernel 0 z)) k l‖ ≤
          (Fintype.card n : ℝ) ^ ε * (√(averageIm (varianceMatrix H P) z /
            (Fintype.card n * z.im)) + (Fintype.card n * z.im)⁻¹ +
              errorSize (Fintype.card n * z.im)
                (min 1 (b - a) ^ (3⁻¹ : ℝ) + averageIm (varianceMatrix H P) z))) ∧
        ‖(Fintype.card n : ℂ)⁻¹ * ∑ k, y k * (greenFunction (H ω) z k k -
            QVE.solution (varianceMatrix H P).toKernel 0 z k)‖ ≤
          (Fintype.card n : ℝ) ^ ε * errorSize (Fintype.card n * z.im)
            (min 1 (b - a) ^ (3⁻¹ : ℝ) + averageIm (varianceMatrix H P) z)}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨δ, K, hδ, hK, hgap⟩ := exists_forall_gap_add_averageIm_le.{u} C p Φ L
  refine ⟨δ, hδ, fun {γ ε D} hγ hε hD μ ↦ ?_⟩
  obtain ⟨N₁, h₁⟩ := exists_forall_localLaw.{u, v} C p Φ (2 * √C + 2) L hγ (half_pos hε) hD μ
  obtain ⟨N₂, h₂⟩ := exists_forall_localLawEvent_of_le_norm.{u, v} C p L (half_pos hε) hD μ
  obtain ⟨N₃, hN₃, h₃⟩ := exists_nat_forall_const_mul_rpow_le (max K 4) (half_lt_self hε)
  refine ⟨N₁ ⊔ N₂ ⊔ N₃, fun {n Ω _ _ _ _ _ P H} hH hb hN {z} hz {a b} hab hg ha hb' {y} hy ↦ ?_⟩
  have hN1 : 1 ≤ Fintype.card n := hN₃.trans (le_sup_right.trans hN)
  have hN0 : (0 : ℝ) < Fintype.card n := by exact_mod_cast hN1
  have : Nonempty n := Fintype.card_pos_iff.1 hN1
  have hz0 : 0 < z.im := (Real.rpow_pos_of_pos hN0 _).trans_le hz
  have hx1 := (Real.one_le_rpow (by exact_mod_cast hN1) hγ.le).trans
    (Real.rpow_le_mul_of_rpow_neg_one_add_le hN0 hz)
  have hs := hH.isVarianceProfileWithBoundedSolution hb
  have hv := averageIm_pos (varianceMatrix H P) hz0
  have hq : 0 ≤ min 1 (b - a) := le_min zero_le_one (sub_nonneg.2 hab)
  have hq0 : 0 ≤ min 1 (b - a) ^ (3⁻¹ : ℝ) := by positivity
  have hD' := h₃ _ (le_sup_right.trans hN)
  have hE : 0 ≤ errorSize (Fintype.card n * z.im)
      (min 1 (b - a) ^ (3⁻¹ : ℝ) + averageIm (varianceMatrix H P) z) := by
    unfold errorSize; positivity
  have hw : 0 < min 1 (b - a) ^ (3⁻¹ : ℝ) + averageIm (varianceMatrix H P) z := by positivity
  have hK' : 1 ≤ max K 4 := hK.trans (le_max_left _ _)
  have hV := Real.sqrt_nonneg (averageIm (varianceMatrix H P) z / (Fintype.card n * z.im))
  have hX : 0 ≤ (Fintype.card n * z.im)⁻¹ := by positivity
  rcases le_total ‖z‖ (2 * √C + 2) with hR | hR
  · refine le_trans ?_ (h₁ hH (le_sup_left.trans (le_sup_left.trans hN))
      (z := z) (fun x _ ↦ hb x) hz hR hy)
    have h5 := CubicEquation.errorSize_le_of_le_mul (x := Fintype.card n * z.im)
      (by linarith) le_rfl hw hK'
      ((hgap hs hab hg hz0 ha hb').trans (mul_le_mul_of_nonneg_right (le_max_left K 4)
        (scales_pos hz0 hv).2.2.le))
    obtain ⟨h6, h7⟩ := rpow_mul_add_le hN0 hD' (hK.trans (le_max_left _ _)) hV hX h5 hE
    exact measure_mono (Set.compl_subset_compl.2 (localLawEvent_mono h6 h7))
  · refine le_trans ?_ (h₂ hH (le_sup_right.trans (le_sup_left.trans hN)) hz0 hR hy)
    obtain ⟨h4, h5, -⟩ := inv_mul_norm_le_of_le_norm hs.nonneg hs.isFlat hs.symm hz0 hR hx1 hq0
      (Real.rpow_le_one hq (min_le_left _ _) (by norm_num))
    have hK4 : 2 ≤ max K 4 := le_trans (by norm_num) (le_max_right _ _)
    obtain ⟨h6, h7⟩ := rpow_mul_le hN0 hD' hV hX
      (h4.trans (mul_le_mul hK4 (by linarith) hV (by linarith)))
      (h5.trans (mul_le_mul_of_nonneg_right hK4 hE)) hE
    exact measure_mono (Set.compl_subset_compl.2 (localLawEvent_mono h6 h7))

/-- The distance to the spectrum is at most `2 ‖z‖` for `‖z‖ ≥ 2 √C + 2`. -/
private theorem infDist_support_le {n : Type u} [Fintype n] [Nonempty n] [MeasurableSpace n]
    [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {C : ℝ} {z : ℂ} (hs : ∀ a b, 0 ≤ s a b)
    (hC : IsFlat s C) (hR : 2 * √C + 2 ≤ ‖z‖) :
    Metric.infDist z (Complex.ofReal '' (densityOfStates s).support) ≤ 2 * ‖z‖ := by
  have h1 := densityOfStates_compl_Icc_of_sum_le hs hC.sum_le
  obtain ⟨t, ht⟩ := Measure.nonempty_support
    (IsProbabilityMeasure.ne_zero (densityOfStates s))
  have h2 : ‖(t : ℂ)‖ ≤ 2 * √C := by
    rw [Complex.norm_real]
    exact abs_le.2 (Measure.support_subset_of_isClosed isClosed_Icc (mem_ae_iff.2 h1) ht)
  refine (Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ ht)).trans ?_
  rw [dist_eq_norm]
  linarith [norm_sub_le z (t : ℂ)]

/-- **The local law outside the spectrum.** In the situation of `exists_forall_localLaw_of_gap` let `Re z` be in
the interval `(a, b)`, let `θ` be the product of `min {1, b - a} ^ (1 / 3) + v` and the distance of `z` to the support
of the density of states, and suppose that `N ^ γ' ≤ θ x ^ 2`. Then the law holds with
`e = min {x ^ (-1 / 2), κ / x}`, where `κ = Im z / θ + 1 / (x √θ)`. The case that `Re z` is in
the support is not needed: there the distance is `Im z`, and with the same interval this `κ` is larger than the
one of `exists_forall_localLaw_of_gap`. -/
@[blueprint "thm:local-law-in-gap"
  (title := /-- The local law outside the spectrum -/)
  (statement := /-- For all $C,p,\Phi\in\mathbb R$, $L\in\mathbb N$, $\gamma,\gamma',\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, let $H,z,x,v,y$ be as in \cref{thm:local-law-gap}, and let $(a,b)$ be an interval that does not meet the support $\mathcal S$ of the density of states, \cref{def:matrix-density-of-states}, with $\operatorname{Re}z\in(a,b)$. Let $\theta=\big(\min\{1,b-a\}^{1/3}+v\big)\operatorname{dist}(z,\mathcal S)$, with $v$ from \cref{def:matrix-average-im}, and suppose that $\theta x^2\ge N^{\gamma'}$. Then the conclusion of \cref{thm:local-law-gap} holds with $e=\min\{x^{-1/2},\frac\kappa x\}$, where $\kappa=\frac{\operatorname{Im}z}\theta+\frac1{x\sqrt\theta}$, \cref{def:gap-error-size}. -/)
  (proof := /-- For $|z|\ge2\sqrt C+2$ use \cref{thm:local-law-large-parameter} and \cref{lem:gap-errors-large-parameter}; the distance to $\mathcal S$ is at most $2|z|$ by \cref{cor:density-of-states-support}. Let $|z|\le2\sqrt C+2$. By \cref{prop:gap-linear-scale}, $\sqrt\theta\le KA$ for a constant $K$. Hence $Ax\ge\frac1KN^{\gamma'/2}\ge N^{\gamma'/4}$ for large $N$, and \cref{thm:local-law-linear} applies. Its error is at most a constant times $e$ by \cref{prop:gap-linear-scale}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_localLaw_of_mem_gap (C p Φ : ℝ) (L : ℕ) {γ γ' ε D : ℝ} (hγ : 0 < γ)
    (hγ' : 0 < γ') (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ →
      SolutionBoundedBy (varianceMatrix H P) Φ →
      N₀ ≤ Fintype.card n → ∀ {z : ℂ}, (Fintype.card n : ℝ) ^ (-1 + γ) ≤ z.im →
      ∀ {a b : ℝ}, (∀ t ∈ Set.Ioo a b, t ∉ (densityOfStates (varianceMatrix H P)).support) →
      z.re ∈ Set.Ioo a b → ∀ {θ : ℝ},
      θ = (min 1 (b - a) ^ (3⁻¹ : ℝ) + averageIm (varianceMatrix H P) z) *
        Metric.infDist z (Complex.ofReal '' (densityOfStates (varianceMatrix H P)).support) →
      (Fintype.card n : ℝ) ^ γ' ≤ θ * (Fintype.card n * z.im) ^ 2 →
      ∀ {y : n → ℂ}, (∀ k, ‖y k‖ ≤ 1) →
      P {ω | (∀ k l, ‖(greenFunction (H ω) z -
            diagonal (QVE.solution (varianceMatrix H P).toKernel 0 z)) k l‖ ≤
          (Fintype.card n : ℝ) ^ ε * (√(averageIm (varianceMatrix H P) z /
            (Fintype.card n * z.im)) + (Fintype.card n * z.im)⁻¹ +
              gapErrorSize (Fintype.card n * z.im) z.im θ)) ∧
        ‖(Fintype.card n : ℂ)⁻¹ * ∑ k, y k * (greenFunction (H ω) z k k -
            QVE.solution (varianceMatrix H P).toKernel 0 z k)‖ ≤
          (Fintype.card n : ℝ) ^ ε * gapErrorSize (Fintype.card n * z.im) z.im θ}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨K, hK, hgap⟩ := exists_forall_linearErrorSize_le.{u} C p Φ L
  obtain ⟨N₁, h₁⟩ := exists_forall_localLaw_linear.{u, v} C p Φ (2 * √C + 2) L hγ
    (by positivity : 0 < γ' / 4) (half_pos hε) hD μ
  obtain ⟨N₂, h₂⟩ := exists_forall_localLawEvent_of_le_norm.{u, v} C p L (half_pos hε) hD μ
  obtain ⟨N₃, hN₃, h₃⟩ := exists_nat_forall_const_mul_rpow_le (max K 4) (half_lt_self hε)
  obtain ⟨N₄, -, h₄⟩ := exists_nat_forall_const_mul_rpow_le K (by linarith : γ' / 4 < γ' / 2)
  refine ⟨N₁ ⊔ N₂ ⊔ (N₃ ⊔ N₄), fun {n Ω _ _ _ _ _ P H} hH hb hN {z} hz {a b} hg hzI {θ} hθ hθx {y}
    hy ↦ ?_⟩
  have hN1 : 1 ≤ Fintype.card n := hN₃.trans (le_sup_left.trans (le_sup_right.trans hN))
  have hN0 : (0 : ℝ) < Fintype.card n := by exact_mod_cast hN1
  have : Nonempty n := Fintype.card_pos_iff.1 hN1
  have hz0 : 0 < z.im := (Real.rpow_pos_of_pos hN0 _).trans_le hz
  have hx1 := (Real.one_le_rpow (by exact_mod_cast hN1) hγ.le).trans
    (Real.rpow_le_mul_of_rpow_neg_one_add_le hN0 hz)
  have hs := hH.isVarianceProfileWithBoundedSolution hb
  have hv := averageIm_pos (varianceMatrix H P) hz0
  obtain ⟨hθ0, hθA, he⟩ := hgap hs hg hz0 hzI hθ
  have hD' := h₃ _ (le_sup_left.trans (le_sup_right.trans hN))
  have hE : 0 ≤ gapErrorSize (Fintype.card n * z.im) z.im θ := by
    unfold gapErrorSize; positivity
  have hV := Real.sqrt_nonneg (averageIm (varianceMatrix H P) z / (Fintype.card n * z.im))
  have hX : 0 ≤ (Fintype.card n * z.im)⁻¹ := by positivity
  rcases le_total ‖z‖ (2 * √C + 2) with hR | hR
  · have hAx : (Fintype.card n : ℝ) ^ (γ' / 4) ≤
        linearScale (varianceMatrix H P) z * (Fintype.card n * z.im) := by
      refine le_of_mul_le_mul_left ?_ (by linarith : 0 < K)
      calc _ ≤ (Fintype.card n : ℝ) ^ (γ' / 2) := h₄ _ (le_sup_right.trans (le_sup_right.trans hN))
        _ = √((Fintype.card n : ℝ) ^ γ') := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le, mul_one_div]
        _ ≤ √(θ * (Fintype.card n * z.im) ^ 2) := Real.sqrt_le_sqrt hθx
        _ = √θ * (Fintype.card n * z.im) := by
          rw [Real.sqrt_mul hθ0.le, Real.sqrt_sq (by positivity)]
        _ ≤ K * linearScale (varianceMatrix H P) z * (Fintype.card n * z.im) := by gcongr
        _ = _ := by ring
    refine le_trans ?_ (h₁ hH (le_sup_left.trans (le_sup_left.trans hN))
      (z := z) (fun x _ ↦ hb x) hz hR hAx hy)
    have h5 := (he hx1 ((Real.one_le_rpow (by exact_mod_cast hN1) (by positivity)).trans hAx)).trans
      (mul_le_mul_of_nonneg_right (le_max_left K 4) hE)
    obtain ⟨h6, h7⟩ := rpow_mul_add_le hN0 hD' (hK.trans (le_max_left _ _)) hV hX h5 hE
    exact measure_mono (Set.compl_subset_compl.2 (localLawEvent_mono h6 h7))
  · refine le_trans ?_ (h₂ hH (le_sup_right.trans (le_sup_left.trans hN)) hz0 hR hy)
    have hq : 0 ≤ min 1 (b - a) := le_min zero_le_one (by linarith [hzI.1, hzI.2])
    have hq0 : 0 ≤ min 1 (b - a) ^ (3⁻¹ : ℝ) := by positivity
    obtain ⟨h4, -, h5⟩ := inv_mul_norm_le_of_le_norm hs.nonneg hs.isFlat hs.symm hz0 hR hx1 hq0
      (Real.rpow_le_one hq (min_le_left _ _) (by norm_num))
    have h5 := h5 (pos_of_mul_pos_right (hθ ▸ hθ0) (by positivity))
      (infDist_support_le hs.nonneg hs.isFlat hR)
    rw [← hθ] at h5
    have hK2 : 2 ≤ max K 4 := le_trans (by norm_num) (le_max_right _ _)
    obtain ⟨h6, h7⟩ := rpow_mul_le hN0 hD' hV hX
      (h4.trans (mul_le_mul hK2 (by linarith) hV (by linarith)))
      (h5.trans (mul_le_mul_of_nonneg_right (le_max_right K 4) hE)) hE
    exact measure_mono (Set.compl_subset_compl.2 (localLawEvent_mono h6 h7))

end RandomMatrix

end

end

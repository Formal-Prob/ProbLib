/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Stieltjes.RegularData
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.Probability.Gaussian.WignerMatrix
public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import ProbLib.RandomMatrix.Spectral.EmpiricalMeasure

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.Analysis.Stieltjes.IntervalMass
import ProbLib.LinearAlgebra.DiagonalPerturbation
import ProbLib.Probability.MomentInequality
import ProbLib.RandomMatrix.Spectral.Counting
import ProbLib.RandomMatrix.Universality.DeformedExpectation
import ProbLib.RandomMatrix.Universality.DeformedLaw
import ProbLib.RandomMatrix.Universality.DeformedStability

/-!
# Spacing of the eigenvalues of a deformed Gaussian matrix

Let `H = diagonal V + X` with a Gaussian Hermitian matrix `X` of small variance and `V` regular near
`E₀`. The local law bounds the imaginary part of the normalized trace of the Green function from
below at the height `η` and from above at the height `R η`. So every interval of radius `R η` with
centre near `E₀` contains at least a constant times `N η` eigenvalues, and eigenvalues with close
labels are close.

## Main statements

* `RandomMatrix.exists_card_sortedEigenvalues_ge`: counting and spacing with free scales.
* `RandomMatrix.exists_abs_sortedEigenvalues_sub_le_rpow`: the same for powers of `N`.

## Tags

random matrix, eigenvalue, spacing, local law
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Finset

namespace RandomMatrix

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The number of eigenvalues near `E` in terms of the Green function at two heights. -/
@[blueprint "lem:eigenvalue-count-two-heights"
  (title := /-- Eigenvalues in an interval from two heights -/)
  (statement := /-- Let $H$ be Hermitian of size $n$, $\eta>0$ and $R\ge1$, and let $g=\frac1n\operatorname{Tr}(H-z)^{-1}$, \cref{def:green-trace}. If $\operatorname{Im}g(E+i\eta)\ge c$ and $\operatorname{Im}g(E+iR\eta)\le C$, then $\#\{k:|\lambda_k(H)-E|\le R\eta\}\ge(c-2C/R)n\eta$. -/)
  (proof := /-- Apply \cref{prop:stieltjes-mass-interval-lower} to the empirical spectral measure, \cref{lem:green-trace-stieltjes,lem:eigenvalue-count-measure,lem:eigenvalue-count-ordered}. -/)
  (latexEnv := "lemma")]
private theorem mul_le_card_sortedEigenvalues [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian)
    {E η R c C : ℝ} (hη : 0 < η) (hR : 1 ≤ R) (h₁ : c ≤ (greenTrace H ⟨E, η⟩).im)
    (h₂ : (greenTrace H ⟨E, R * η⟩).im ≤ C) :
    (c - 2 / R * C) * (Fintype.card n * η) ≤ #{k | |H.sortedEigenvalues k - E| ≤ R * η} := by
  have hR0 : 0 < R := by linarith
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have h := MeasureTheory.im_resolventTransform_le_measureReal_closedBall_add
    (μ := hH.empiricalSpectralMeasure) E hη hR
  rw [← greenTrace_eq_resolventTransform hH hη.ne',
    ← greenTrace_eq_resolventTransform hH (by positivity : R * η ≠ 0)] at h
  have h₃ := hH.eigenvalueCount_eq_card_mul_measureReal (Metric.closedBall E (R * η))
  classical
  rw [hH.eigenvalueCount_eq_card_filter₀] at h₃
  have h₄ : c - 2 / R * C ≤ hH.empiricalSpectralMeasure.real (Metric.closedBall E (R * η)) / η := by
    have : 2 / R * (greenTrace H ⟨E, R * η⟩).im ≤ 2 / R * C := by gcongr
    linarith
  rw [le_div_iff₀ hη] at h₄
  have e : (#{k | |H.sortedEigenvalues k - E| ≤ R * η} : ℝ) =
      #{k | hH.eigenvalues₀ k ∈ Metric.closedBall E (R * η)} := by
    simp only [hH.sortedEigenvalues_eq, Metric.mem_closedBall, Real.dist_eq]
  rw [e, h₃]
  calc _ = Fintype.card n * ((c - 2 / R * C) * η) := by ring
    _ ≤ _ := by gcongr

/-- If two terms of a decreasing sequence are far apart, few terms are near a point between them. -/
@[blueprint "lem:decreasing-gap-count"
  (title := /-- Few terms inside a gap -/)
  (statement := /-- Let $f_0\ge f_1\ge\dots$ be a finite sequence with $f_{k^\prime}<E-\rho$ and $E+\rho<f_k$, where $\rho\ge0$. Then $\#\{l:|f_l-E|\le\rho\}<|k-k^\prime|$. -/)
  (proof := /-- Such $l$ satisfy $k<l<k^\prime$. -/)
  (latexEnv := "lemma")]
private theorem card_abs_sub_le_lt {m : ℕ} {f : Fin m → ℝ} (hf : Antitone f) {k k' : Fin m}
    {E ρ : ℝ} (h : f k' < E - ρ) (h' : E + ρ < f k) (hρ : 0 ≤ ρ) :
    (#{l | |f l - E| ≤ ρ} : ℝ) < |(k : ℝ) - k'| := by
  have hkk : k < k' := by
    by_contra! hk
    linarith [hf hk]
  have hs : ({l | |f l - E| ≤ ρ} : Finset (Fin m)) ⊆ Ioo k k' := fun l hl ↦ by
    have hl := abs_le.1 (mem_filter.1 hl).2
    rw [mem_Ioo]
    constructor
    · by_contra! hk
      linarith [hf hk]
    · by_contra! hk
      linarith [hf hk]
  have hc := card_le_card hs
  rw [Fin.card_Ioo] at hc
  have hk : (k : ℕ) < k' := hkk
  have h₁ : (#{l | |f l - E| ≤ ρ} : ℝ) + 1 ≤ k' - k := by
    have : #{l | |f l - E| ≤ ρ} + 1 + (k : ℕ) ≤ k' := by omega
    have : ((#{l | |f l - E| ≤ ρ} + 1 + (k : ℕ) : ℕ) : ℝ) ≤ (k' : ℕ) := by exact_mod_cast this
    push_cast at this
    linarith
  rw [abs_sub_comm]
  exact (by linarith : _ < (k' : ℝ) - k).trans_le (le_abs_self _)

/-- Terms of a decreasing sequence with close labels are close, if there are many terms near every
point of a window. -/
@[blueprint "lem:spacing-from-counting"
  (title := /-- Spacing from counting -/)
  (statement := /-- Let $f_0\ge f_1\ge\dots$ be a finite sequence, $0<6\rho\le d$, and let $\#\{l:|f_l-E|\le\rho\}\ge M$ whenever $|E-E_0|\le d/2$. If $|f_k-E_0|\le d/4$ and $|k-k^\prime|\le M$, then $|f_k-f_{k^\prime}|\le3\rho$. -/)
  (proof := /-- Otherwise apply \cref{lem:decreasing-gap-count} at the point at distance $\frac32\rho$ from $f_k$ in the direction of $f_{k^\prime}$. -/)
  (latexEnv := "lemma")]
private theorem abs_sub_le_of_card {m : ℕ} {f : Fin m → ℝ} (hf : Antitone f) {E₀ d ρ M : ℝ}
    (hρ : 0 < ρ) (hd : 6 * ρ ≤ d) (h : ∀ E, |E - E₀| ≤ d / 2 → M ≤ #{l | |f l - E| ≤ ρ})
    {k k' : Fin m} (hk : |f k - E₀| ≤ d / 4) (hkk : |(k : ℝ) - k'| ≤ M) : |f k - f k'| ≤ 3 * ρ := by
  by_contra! hlt
  rcases le_total (f k') (f k) with h₁ | h₁
  · rw [abs_of_nonneg (sub_nonneg.2 h₁)] at hlt
    have h₂ := card_abs_sub_le_lt hf (k := k) (k' := k') (E := f k - 3 / 2 * ρ) (ρ := ρ)
      (by linarith) (by linarith) hρ.le
    refine ((h _ ?_).trans_lt h₂).not_ge hkk
    rw [abs_le] at hk ⊢
    constructor <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.2 h₁)] at hlt
    have h₂ := card_abs_sub_le_lt hf (k := k') (k' := k) (E := f k + 3 / 2 * ρ) (ρ := ρ)
      (by linarith) (by linarith) hρ.le
    rw [abs_sub_comm] at h₂
    refine ((h _ ?_).trans_lt h₂).not_ge hkk
    rw [abs_le] at hk ⊢
    constructor <;> linarith

/-- The normalized trace is close to its deterministic approximation with high probability. -/
@[blueprint "lem:deformed-trace-probability"
  (title := /-- The trace is of order one with high probability -/)
  (statement := /-- Let $c_0,c>0$ and $C\ge0$. There are $c_1,C_1>0$ and for all integers $r,p\ge1$ a constant $K$ such that the following holds. Let $X$ be a Gaussian Hermitian matrix of size $n$, \cref{def:gaussian-hermitian}, with parameters $s_{ab}=t/n$ and $|t_{ab}|\le t/n$. Let $V$ be regular near $E_0$ above the scale $\ell$ with constants $c_0,c,C$, \cref{def:regular-near}. Let $0\le t\le c_1$, $t^2\le c_1\eta$, $t\le n^3\eta^4$, $n\le(n\eta)^r$, $0<\eta$, $\ell\le\eta\le c_1$ and $|E-E_0|\le c_1$. Then $\frac c2\le\operatorname{Im}\frac1n\operatorname{Tr}(\operatorname{diag}(V)+X-E-i\eta)^{-1}\le C_1$ with probability at least $1-K(n\eta)^{-2p}$. -/)
  (proof := /-- \cref{thm:deformed-law} with all weights equal to one and Markov’s inequality for the power $2p$ bound the distance to the deterministic value, \cref{def:deformed-transform,thm:deformed-solution-exists}, which is between $c$ and a constant by \cref{thm:deformed-stability}. -/)
  (latexEnv := "lemma")]
private theorem exists_measureReal_lt_norm_greenTrace_sub_le.{u, v} {c₀ c C : ℝ} (hc₀ : 0 < c₀)
    (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ c₁ > 0, ∃ C₁ > 0, ∀ r p : ℕ, r ≠ 0 → p ≠ 0 → ∃ K > 0, ∀ {n : Type u} [Fintype n]
      [DecidableEq n] [Nonempty n] {Ω : Type v} {_ : MeasurableSpace Ω} {P : Measure Ω}
      {X : Ω → Matrix n n ℂ} {τ : Matrix n n ℂ} {V : n → ℝ} {E₀ ℓ t E η : ℝ},
      IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ →
      (∀ a b, ‖τ a b‖ ≤ t / Fintype.card n) → IsRegularNear V E₀ c₀ c C ℓ →
      0 ≤ t → t ≤ c₁ → t ^ 2 ≤ c₁ * η → t ≤ Fintype.card n ^ 3 * η ^ 4 →
      Fintype.card n ≤ (Fintype.card n * η) ^ r → 0 < η → ℓ ≤ η → η ≤ c₁ → |E - E₀| ≤ c₁ →
      P.real {ω | ¬(c / 2 ≤ (greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) ⟨E, η⟩).im ∧
        (greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) ⟨E, η⟩).im ≤ C₁)} ≤
          K * (Fintype.card n * η)⁻¹ ^ (2 * p) := by
  obtain ⟨d₁, hd₁, hlaw⟩ := exists_integral_norm_average_sub_pow_le.{u, v} hc₀ hc hC
  obtain ⟨d₂, hd₂, _, _, C₁, hC₁, hst⟩ := exists_deformed_stability.{u} hc₀ hc hC
  refine ⟨min d₁ d₂, by positivity, C₁ + c / 2, by positivity, fun r p hr hp ↦ ?_⟩
  obtain ⟨K, hK, hlaw⟩ := hlaw r p hr hp
  refine ⟨(K / (c / 2)) ^ (2 * p), by positivity, ?_⟩
  intro n _ _ _ Ω _ P X τ V E₀ ℓ t E η hX hτ hV ht ht₁ ht₂ htη hNr hη hℓ hη₁ hE
  have := hX.isProbabilityMeasure
  obtain ⟨m₁, m₂⟩ := And.intro (min_le_left d₁ d₂) (min_le_right d₁ d₂)
  obtain ⟨hm, hm'⟩ := deformedTransform_spec V ht (z := ⟨E, η⟩) hη
  obtain ⟨hi, hb⟩ := hlaw (z := ⟨E, η⟩) (B := 1) hX hτ hV ht (ht₁.trans m₁)
    (ht₂.trans (by gcongr)) htη hNr hη hℓ (hη₁.trans m₁) (hE.trans m₁) fun a ↦ by simp
  obtain ⟨g₁, g₂, -⟩ := (hst V E₀ ℓ t ⟨E, η⟩ hV ht (ht₁.trans m₂) (ht₂.trans (by gcongr)) hη hℓ
    (hη₁.trans m₂) (hE.trans m₂)).2 _ hm hm'
  set m := deformedTransform V t ⟨E, η⟩
  have e (ω : Ω) : (Fintype.card n : ℂ)⁻¹ * ∑ a, (1 : n → ℂ) a *
      (deformedDiag V t ⟨E, η⟩ m a -
        greenFunction (diagonal (fun a ↦ (V a : ℂ)) + X ω) ⟨E, η⟩ a a) =
      m - greenTrace (diagonal (fun a ↦ (V a : ℂ)) + X ω) ⟨E, η⟩ := by
    simp only [Pi.one_apply, one_mul, Finset.sum_sub_distrib, mul_sub, hm']
    rfl
  simp only [e] at hi hb
  have hM := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦ by positivity) hi
    ((c / 2) ^ (2 * p))
  rw [mul_comm, ← le_div_iff₀ (by positivity)] at hM
  refine (measureReal_mono fun ω hω ↦ ?_).trans (hM.trans ?_)
  · by_contra h
    simp only [Set.mem_ofPred_eq, not_le] at h
    have h' := lt_of_pow_lt_pow_left₀ _ (by positivity) h
    have h₁ := abs_le.1 ((Complex.abs_im_le_norm _).trans h'.le)
    rw [Complex.sub_im] at h₁
    exact hω ⟨by linarith, by linarith⟩
  · refine (div_le_div_of_nonneg_right hb (by positivity)).trans_eq ?_
    rw [← div_pow, ← mul_pow]; congr 1; ring

/-- **Counting and spacing of eigenvalues of a deformed Gaussian matrix.** With high probability
every interval of radius `R η` with centre near `E₀` contains at least `c₂ N η` eigenvalues, so
eigenvalues near `E₀` whose labels differ by at most `c₂ N η` have distance at most `3 R η`. The
matrix `X` is Gaussian Hermitian with parameters `s a b = t / N` and `|τ a b| ≤ t / N`, for instance
`√t` times a GUE or GOE matrix, and `t = 0` is allowed. The bound for the probability is larger than
one, and the statement empty, unless `N η` is a power of `N`. -/
@[blueprint "thm:deformed-eigenvalue-spacing"
  (title := /-- Counting and spacing of eigenvalues -/)
  (statement := /-- Let $c_0,c>0$ and $C\ge0$. There are $c_1,R,c_2>0$ and for all integers $r,p\ge1$ a constant $K$ such that the following holds. Let $X$ be a Gaussian Hermitian matrix of size $n$, \cref{def:gaussian-hermitian}, with parameters $s_{ab}=t/n$ and $|t_{ab}|\le t/n$. Let $V$ be regular near $E_0$ above the scale $\ell$ with constants $c_0,c,C$, \cref{def:regular-near}. Let $0\le t\le c_1$, $t^2\le c_1\eta$, $t\le n^3\eta^4$, $n\le(n\eta)^r$, $0<\eta$, $\ell\le\eta$ and $6R\eta\le c_1$. Let $\lambda_k$ be the ordered eigenvalues of $\operatorname{diag}(V)+X$, \cref{def:sorted-eigenvalues}. With probability at least $1-K\eta^{-1}(n\eta)^{-2p}$ the following holds. (1) $\#\{k:|\lambda_k-E|\le R\eta\}\ge c_2n\eta$ whenever $|E-E_0|\le c_1/2$. (2) $|\lambda_k-\lambda_{k^\prime}|\le3R\eta$ whenever $|\lambda_k-E_0|\le c_1/4$ and $|k-k^\prime|\le c_2n\eta$. -/)
  (proof := /-- Use \cref{lem:deformed-trace-probability} at the heights $\eta$ and $R_0\eta$ and at the energies of a grid of mesh $\eta$, \cref{lem:energy-grid-point,lem:energy-grid-size,lem:measurable-good-set}. For $R_0$ large \cref{lem:eigenvalue-count-two-heights} gives (1), and (2) follows by \cref{lem:spacing-from-counting,lem:sorted-eigenvalues-antitone}. The matrix is Hermitian by \cref{lem:real-diagonal-adjoint}. -/)
  (latexEnv := "theorem")]
theorem exists_card_sortedEigenvalues_ge.{u, v} {c₀ c C : ℝ} (hc₀ : 0 < c₀) (hc : 0 < c)
    (hC : 0 ≤ C) :
    ∃ c₁ > 0, ∃ R > 0, ∃ c₂ > 0, ∀ r p : ℕ, r ≠ 0 → p ≠ 0 → ∃ K > 0, ∀ {n : Type u} [Fintype n]
      [DecidableEq n] [Nonempty n] {Ω : Type v} {_ : MeasurableSpace Ω} {P : Measure Ω}
      {X : Ω → Matrix n n ℂ} {τ : Matrix n n ℂ} {V : n → ℝ} {E₀ ℓ t η : ℝ},
      IsGaussianHermitian X P (fun _ _ ↦ t / Fintype.card n) τ →
      (∀ a b, ‖τ a b‖ ≤ t / Fintype.card n) → IsRegularNear V E₀ c₀ c C ℓ →
      0 ≤ t → t ≤ c₁ → t ^ 2 ≤ c₁ * η → t ≤ Fintype.card n ^ 3 * η ^ 4 →
      Fintype.card n ≤ (Fintype.card n * η) ^ r → 0 < η → ℓ ≤ η → 6 * (R * η) ≤ c₁ →
      let H := fun ω ↦ diagonal (fun a ↦ (V a : ℂ)) + X ω
      ∃ A, MeasurableSet A ∧ P.real Aᶜ ≤ K / η * (Fintype.card n * η)⁻¹ ^ (2 * p) ∧ ∀ ω ∈ A,
        (∀ E, |E - E₀| ≤ c₁ / 2 →
          c₂ * (Fintype.card n * η) ≤ #{k | |(H ω).sortedEigenvalues k - E| ≤ R * η}) ∧
        ∀ k k' : Fin (Fintype.card n), |(H ω).sortedEigenvalues k - E₀| ≤ c₁ / 4 →
          |(k : ℝ) - k'| ≤ c₂ * (Fintype.card n * η) →
          |(H ω).sortedEigenvalues k - (H ω).sortedEigenvalues k'| ≤ 3 * (R * η) := by
  obtain ⟨c₁, hc₁, C₁, hC₁, h⟩ := exists_measureReal_lt_norm_greenTrace_sub_le.{u, v} hc₀ hc hC
  set R₀ := 8 * C₁ / c + 1 with hR₀
  have hR₀' : 1 ≤ R₀ := by rw [hR₀]; linarith [(by positivity : 0 ≤ 8 * C₁ / c)]
  have hRC : 2 / R₀ * C₁ ≤ c / 4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), hR₀]
    have : c / 4 * (8 * C₁ / c + 1) = 2 * C₁ + c / 4 := by field_simp; ring
    linarith
  refine ⟨c₁, hc₁, R₀ + 1, by positivity, c / 4, by positivity, fun r p hr hp ↦ ?_⟩
  obtain ⟨K, hK, h⟩ := h r p hr hp
  refine ⟨6 * c₁ * K, by positivity, ?_⟩
  intro n _ _ _ Ω _ P X τ V E₀ ℓ t η hX hτ hV ht ht₁ ht₂ htη hNr hη hℓ hR H
  have := hX.isProbabilityMeasure
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hR' : 6 * (R₀ * η) + 6 * η ≤ c₁ := by linarith
  have hηR : η ≤ R₀ * η := le_mul_of_one_le_left hη.le hR₀'
  have hH (ω : Ω) : (H ω).IsHermitian := (isHermitian_diagonal_ofReal V).add (hX.isHermitian ω)
  set J := Icc (-⌈c₁ / 2 / η⌉) ⌈c₁ / 2 / η⌉
  obtain ⟨hJ, hJc⟩ := Real.grid_bounds hη (by positivity : 0 ≤ c₁ / 2)
  set q := K * (Fintype.card n * η)⁻¹ ^ (2 * p)
  have hq : 0 ≤ q := by positivity
  let G : ℝ → ℝ → Ω → Prop := fun E u ω ↦
    c / 2 ≤ (greenTrace (H ω) ⟨E, u⟩).im ∧ (greenTrace (H ω) ⟨E, u⟩).im ≤ C₁
  have hE {j : ℤ} (hj : j ∈ J) : |E₀ + j * η - E₀| ≤ c₁ := by
    rw [add_sub_cancel_left]; linarith [hJ j hj]
  have h₁ {j : ℤ} (hj : j ∈ J) : P.real {ω | ¬G (E₀ + j * η) η ω} ≤ q :=
    h hX hτ hV ht ht₁ ht₂ htη hNr hη hℓ (by linarith) (hE hj)
  have h₂ {j : ℤ} (hj : j ∈ J) : P.real {ω | ¬G (E₀ + j * η) (R₀ * η) ω} ≤ q :=
    (h hX hτ hV ht ht₁ (ht₂.trans (by gcongr)) (htη.trans (by gcongr)) (hNr.trans (by gcongr))
      (by positivity) (hℓ.trans (le_mul_of_one_le_left hη.le hR₀')) (by linarith) (hE hj)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (inv_anti₀ (by positivity) (by gcongr)) _) hK.le)
  have hs : {ω | ¬∀ j ∈ J, G (E₀ + j * η) η ω ∧ G (E₀ + j * η) (R₀ * η) ω} ⊆
      ⋃ j ∈ J, ({ω | ¬G (E₀ + j * η) η ω} ∪ {ω | ¬G (E₀ + j * η) (R₀ * η) ω}) := fun ω hω ↦ by
    by_contra h'
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_not] at h'
    exact hω h'
  obtain ⟨A, hA, hPA, hAG⟩ := exists_measurableSet_of_measureReal_not_le (P := P)
    (p := fun ω ↦ ∀ j ∈ J, G (E₀ + j * η) η ω ∧ G (E₀ + j * η) (R₀ * η) ω)
    (ε := 6 * c₁ * K / η * (Fintype.card n * η)⁻¹ ^ (2 * p)) (by
      refine (measureReal_mono hs (measure_ne_top P _)).trans <|
        (measureReal_biUnion_finset_le _ _).trans (((Finset.sum_le_card_nsmul _ _ (q + q) fun j hj ↦
          (measureReal_union_le _ _).trans (add_le_add (h₁ hj) (h₂ hj))).trans ?_))
      rw [nsmul_eq_mul]
      calc _ ≤ 3 * (c₁ / 2 + η) / η * (q + q) := by gcongr
        _ ≤ 3 * c₁ / η * (q + q) := by gcongr; linarith
        _ = _ := by simp only [q]; ring)
  have hcard (ω : Ω) (hω : ω ∈ A) (E : ℝ) (hE : |E - E₀| ≤ c₁ / 2) :
      c / 4 * (Fintype.card n * η) ≤ #{k | |(H ω).sortedEigenvalues k - E| ≤ (R₀ + 1) * η} := by
    obtain ⟨j, hj, hj'⟩ := Real.exists_abs_sub_grid_le hη hE
    obtain ⟨g₁, g₂⟩ := hAG ω hω j hj
    have h₃ := mul_le_card_sortedEigenvalues (hH ω) hη hR₀' g₁.1 g₂.2
    have h₄ : c / 4 ≤ c / 2 - 2 / R₀ * C₁ := by linarith
    refine (mul_le_mul_of_nonneg_right h₄ (by positivity)).trans (h₃.trans ?_)
    refine Nat.cast_le.2 (card_le_card fun k hk ↦ ?_)
    rw [mem_filter] at hk ⊢
    refine ⟨hk.1, (abs_sub_le _ (E₀ + j * η) _).trans ?_⟩
    rw [abs_sub_comm _ E]
    linarith [hk.2]
  refine ⟨A, hA, hPA, fun ω hω ↦ ⟨hcard ω hω, fun k k' hk hkk ↦ ?_⟩⟩
  exact abs_sub_le_of_card (sortedEigenvalues_antitone _) (by positivity) hR (hcard ω hω) hk hkk

/-- The powers of `N` satisfy the conditions on the scales. -/
@[blueprint "lem:spacing-scales"
  (title := /-- Scales for the spacing -/)
  (statement := /-- Let $c_1,c_2>0$, $0<\delta\le\frac12$, $\frac14<a\le1$ and $\kappa,R,D,m\in\mathbb R$. There are integers $r,p\ge1$ such that for every $K>0$ and all large $x$ the numbers $\eta=x^{-1+a\delta}$ and $0\le t\le\kappa x^{-1+\delta}$ satisfy $t\le c_1$, $t^2\le c_1\eta$, $t\le x^3\eta^4$, $x\le(x\eta)^r$, $6R\eta\le c_1$, $K\eta^{-1}(x\eta)^{-2p}\le x^{-D}$ and $m\le c_2x\eta$. -/)
  (proof := /-- Compare exponents, \cref{lem:smaller-power-negligible}. The condition $a>\frac14$ is needed for $t\le x^3\eta^4$. -/)
  (latexEnv := "lemma")]
private theorem eventually_spacing_scales {κ δ a D c₁ c₂ R m : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (ha : 1 / 4 < a) (ha' : a ≤ 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ r p : ℕ, r ≠ 0 ∧ p ≠ 0 ∧ ∀ K > 0, ∀ᶠ x : ℝ in atTop, ∀ t, 0 ≤ t → t ≤ κ * x ^ (-1 + δ) →
      let η := x ^ (-1 + a * δ)
      t ≤ c₁ ∧ t ^ 2 ≤ c₁ * η ∧ t ≤ x ^ 3 * η ^ 4 ∧ x ≤ (x * η) ^ r ∧ 6 * (R * η) ≤ c₁ ∧
        K / η * (x * η)⁻¹ ^ (2 * p) ≤ x ^ (-D) ∧ m ≤ c₂ * (x * η) := by
  have haδ : 0 < a * δ := by positivity
  have haδ' : a * δ ≤ 1 / 2 := by nlinarith
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / (a * δ))
  obtain ⟨p, hp⟩ := exists_nat_gt ((1 + |D|) / (a * δ))
  have hr0 : 0 < r := by exact_mod_cast (by positivity : 0 < 1 / (a * δ)).trans hr
  have hp0 : 0 < p := by exact_mod_cast (by positivity : 0 < (1 + |D|) / (a * δ)).trans hp
  rw [div_lt_iff₀ haδ] at hr hp
  refine ⟨r, p, hr0.ne', hp0.ne', fun K hK ↦ ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    Real.eventually_mul_rpow_le (by linarith : -1 + δ < 0) (κ / c₁),
    Real.eventually_mul_rpow_le (by linarith : (-1 + δ) * 2 < -1 + a * δ) (κ ^ 2 / c₁),
    Real.eventually_mul_rpow_le (by nlinarith : -1 + δ < 3 + (-1 + a * δ) * 4) κ,
    Real.eventually_mul_rpow_le (by linarith : 1 < a * δ * r) 1,
    Real.eventually_mul_rpow_le (by linarith : -1 + a * δ < 0) (6 * R / c₁),
    Real.eventually_mul_rpow_le (by push_cast; nlinarith [abs_nonneg D, le_abs_self D] :
      -(-1 + a * δ) + -(a * δ) * (2 * p : ℕ) < -D) K,
    Real.eventually_mul_rpow_le haδ (m / c₂)] with x h0 h₁ h₂ h₃ h₄ h₅ h₆ h₇ t ht htx
  have e : x * x ^ (-1 + a * δ) = x ^ (a * δ) := by
    rw [mul_comm, ← Real.rpow_add_one h0.ne']; congr 1; ring
  rw [Real.rpow_zero, div_mul_eq_mul_div, div_le_one hc₁] at h₁ h₅
  rw [Real.rpow_mul h0.le, Real.rpow_two, div_mul_eq_mul_div, div_le_iff₀ hc₁] at h₂
  rw [Real.rpow_add h0 3, Real.rpow_mul h0.le, show (3 : ℝ) = (3 : ℕ) by norm_num,
    show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast] at h₃
  rw [Real.rpow_one, Real.rpow_mul h0.le, Real.rpow_natCast, one_mul] at h₄
  rw [Real.rpow_add h0, Real.rpow_mul h0.le, Real.rpow_natCast, Real.rpow_neg h0.le,
    Real.rpow_neg h0.le (a * δ)] at h₆
  rw [Real.rpow_zero, mul_one, div_le_iff₀ hc₂] at h₇
  refine ⟨htx.trans h₁, ?_, htx.trans h₃, by rwa [e], by linarith, ?_, by rw [e]; linarith⟩
  · calc t ^ 2 ≤ (κ * x ^ (-1 + δ)) ^ 2 := by gcongr
      _ ≤ _ := by rw [mul_pow]; linarith
  · rw [e, div_eq_mul_inv, mul_assoc]; exact h₆

/-- **Spacing of eigenvalues, powers of the dimension.** For `√t U` with `U` a GUE or a GOE matrix
and `t` at most of order `N ^ (-1 + δ)`, eigenvalues near `E₀` whose labels differ by at most `m`
have distance at most `R N ^ (-1 + a δ)`, up to an event of probability `N ^ (-D)`. The constants
`c₁`, `R` and `c₂` do not depend on `κ`, `δ`, `a`, `D` and `m`. The restriction `1 / 4 < a` comes
from the hypothesis `t ≤ N³ η⁴` of the local law. -/
@[blueprint "cor:deformed-eigenvalue-spacing-powers"
  (title := /-- Spacing of eigenvalues, powers of the dimension -/)
  (statement := /-- Let $c_0,c>0$ and $C\ge0$. There are $c_1,R,c_2>0$ such that for all $\kappa>0$, $0<\delta\le\frac12$, $\frac14<a\le1$ and $D,m\in\mathbb R$ there is $N_0$ with the following property for $N\ge N_0$. Let $U$ be a GUE or a GOE matrix, \cref{def:gaussian-ensemble-beta}, let $V$ be regular near $E_0$ above the scale $\ell\le N^{-1+a\delta}$ with constants $c_0,c,C$, \cref{def:regular-near}, and let $0\le t\le\kappa N^{-1+\delta}$. Let $\lambda_k$ be the ordered eigenvalues of $\operatorname{diag}(V)+\sqrt tU$, \cref{def:sorted-eigenvalues}. With probability at least $1-N^{-D}$ the following holds. (1) $\#\{k:|\lambda_k-E|\le RN^{-1+a\delta}\}\ge c_2N^{a\delta}$ whenever $|E-E_0|\le c_1$. (2) $|\lambda_k-\lambda_{k^\prime}|\le RN^{-1+a\delta}$ whenever $|\lambda_k-E_0|\le c_1$ and $|k-k^\prime|\le m$. -/)
  (proof := /-- \cref{thm:deformed-eigenvalue-spacing} with $\eta=N^{-1+a\delta}$ and the integers of \cref{lem:spacing-scales}; $\sqrt tU$ satisfies the moment conditions by \cref{lem:gaussian-ensemble-sqrt-smul}. -/)
  (latexEnv := "corollary")]
theorem exists_abs_sortedEigenvalues_sub_le_rpow.{u, v} {c₀ c C : ℝ} (hc₀ : 0 < c₀) (hc : 0 < c)
    (hC : 0 ≤ C) :
    ∃ c₁ > 0, ∃ R > 0, ∃ c₂ > 0, ∀ {κ δ a : ℝ} (D m : ℝ), 0 < κ → 0 < δ → δ ≤ 1 / 2 → 1 / 4 < a →
      a ≤ 1 → ∃ N₀ : ℕ, ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n] {Ω : Type v}
      {_ : MeasurableSpace Ω} {P : Measure Ω} {U : Ω → Matrix n n ℂ} {V : n → ℝ} {E₀ ℓ t β : ℝ},
      let N : ℝ := Fintype.card n
      N₀ ≤ Fintype.card n → IsGaussianEnsemble U P β → IsRegularNear V E₀ c₀ c C ℓ →
      ℓ ≤ N ^ (-1 + a * δ) → 0 ≤ t → t ≤ κ * N ^ (-1 + δ) →
      let H := fun ω ↦ diagonal (fun a ↦ (V a : ℂ)) + √t • U ω
      ∃ A, MeasurableSet A ∧ P.real Aᶜ ≤ N ^ (-D) ∧ ∀ ω ∈ A,
        (∀ E, |E - E₀| ≤ c₁ →
          c₂ * N ^ (a * δ) ≤ #{k | |(H ω).sortedEigenvalues k - E| ≤ R * N ^ (-1 + a * δ)}) ∧
        ∀ k k' : Fin (Fintype.card n), |(H ω).sortedEigenvalues k - E₀| ≤ c₁ →
          |(k : ℝ) - k'| ≤ m →
          |(H ω).sortedEigenvalues k - (H ω).sortedEigenvalues k'| ≤ R * N ^ (-1 + a * δ) := by
  obtain ⟨c₁, hc₁, R, hR, c₂, hc₂, h⟩ := exists_card_sortedEigenvalues_ge.{u, v} hc₀ hc hC
  refine ⟨c₁ / 4, by positivity, 3 * R, by positivity, c₂, hc₂, ?_⟩
  intro κ δ a D m hκ hδ hδ' ha ha'
  obtain ⟨r, p, hr, hp, hs⟩ := eventually_spacing_scales (D := D) (m := m) hδ hδ' ha ha' hc₁ hc₂
  obtain ⟨K, hK, h⟩ := h r p hr hp
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually (hs K hK))
  refine ⟨N₀, ?_⟩
  intro n _ _ _ Ω _ P U V E₀ ℓ t _ N hn hU hV hℓ ht htN H
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇⟩ := hN₀ _ hn t ht htN
  obtain ⟨τ, hX, hτ, -⟩ := exists_isGaussianHermitian_sqrt_smul hU ht
  have hη : 0 < N ^ (-1 + a * δ) := Real.rpow_pos_of_pos hN _
  obtain ⟨A, hA, hPA, hAω⟩ := h hX hτ hV ht s₁ s₂ s₃ s₄ hη hℓ s₅
  refine ⟨A, hA, hPA.trans s₆, fun ω hω ↦ ⟨fun E hE ↦ ?_, fun k k' hk hkk ↦ ?_⟩⟩
  · have e : N ^ (a * δ) = N * N ^ (-1 + a * δ) := by
      rw [mul_comm N, ← Real.rpow_add_one hN.ne']; congr 1; ring
    rw [e]
    refine ((hAω ω hω).1 E (hE.trans (by linarith))).trans
      (Nat.cast_le.2 (card_le_card fun k hk ↦ ?_))
    rw [mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.trans (by linarith [mul_pos hR hη])⟩
  · exact ((hAω ω hω).2 k k' hk (hkk.trans s₇)).trans_eq (mul_assoc _ _ _).symm

end RandomMatrix

end

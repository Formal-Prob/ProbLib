/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Diffusion.BrownianMotion
public import ProbLib.RandomMatrix.DysonBrownian.Path
public import ProbLib.RandomMatrix.DysonBrownian.Regularization

import Architect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import ProbLib.Probability.Diffusion.AdditiveNoise
import ProbLib.Probability.Diffusion.Telescoping
import ProbLib.RandomMatrix.DysonBrownian.Energy

/-!
# Existence of Dyson Brownian motion

Let `W` be an `N`-dimensional Brownian motion for a filtration, `x` a strictly decreasing vector and
`β ≥ 1`. Then there is an adapted process `X` that almost surely solves the integral equation

  `X_i(t) = x_i + √(2 / (β N)) W_i(t) + ∫₀ᵗ N⁻¹ ∑_{j ≠ i} (X_i(s) - X_j(s))⁻¹ ds`

for all times, with `X_1(t) > ⋯ > X_N(t)`. This is the strong solution of the stochastic differential
equation `dX_i = √(2 / (β N)) dW_i + N⁻¹ ∑_{j ≠ i} (X_i - X_j)⁻¹ dt`. Since the noise is additive, no
stochastic integral occurs in the statement. In the proof the drift is regularised, and the
logarithmic energy shows that the regularised particles do not come close to each other.

## Main statements

* `RandomMatrix.exists_isAdaptedBrownian_isDysonPath`: a filtered probability space with both
  the driving Brownian motion and a global adapted solution.
* `RandomMatrix.exists_isDysonPath`: existence for noise of strength `c` with `c² / 2 ≤ 1 / N`.
* `RandomMatrix.exists_isDysonPath_of_isBrownianReal`: the same for independent real Brownian motions.
* `RandomMatrix.IsDysonPath.exists_forall_eq_regularized`: a Dyson path agrees on bounded time
  intervals with the solutions of the regularised equation.

Uniqueness holds for every path of the noise, see `RandomMatrix.IsDysonPath.eq`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Section 4.3.

## Tags

Dyson Brownian motion, strong solution, non-collision
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal

namespace RandomMatrix

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-! ### Paths -/

section Path

variable {x : ι → ℝ} {w X Y Z : ℝ≥0 → ι → ℝ} {ε δ : ℝ}

/-- Two regularised paths agree as long as the first one has large gaps. -/
@[blueprint "lem:regularized-consistent"
  (title := /-- Consistency of the regularisations -/)
  (statement := /-- Let $0<\delta\le\varepsilon$, and let $Y,Z$ be continuous solutions of the equations with the drifts $b^\varepsilon$ and $b^\delta$, \cref{def:regularized-drift}, and the same noise. If the gaps of $Y$ are at least $\varepsilon$ on $[0,T]$, then $Y=Z$ on $[0,T]$. -/)
  (proof := /-- By \cref{lem:regularized-drift-agrees} $b^\varepsilon(Y_s)=b^\delta(Y_s)$ for $s\le T$. Use \cref{lem:additive-noise-unique,lem:regularized-drift-lipschitz}. -/)
  (latexEnv := "lemma")]
private theorem regularized_eq (hδ : 0 < δ) (hδε : δ ≤ ε) (hYc : Continuous Y) (hZc : Continuous Z)
    (hY : ∀ t, Y t = x + w t + ∫ s in (0 : ℝ)..t, regularizedDrift ε (Y s.toNNReal))
    (hZ : ∀ t, Z t = x + w t + ∫ s in (0 : ℝ)..t, regularizedDrift δ (Z s.toNNReal))
    {T : ℝ≥0} (hgap : ∀ s ≤ T, ∀ i j, i < j → ε ≤ Y s i - Y s j) {t : ℝ≥0} (ht : t ≤ T) :
    Y t = Z t := by
  obtain ⟨L, hL⟩ := exists_lipschitzWith_regularizedDrift hδ
  refine eq_of_eq_add_integral (w := fun t ↦ x + w t) (hL (ι := ι)) hYc hZc (fun t ht ↦ ?_)
    (fun t _ ↦ hZ t) ht
  rw [hY t]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le t.coe_nonneg] at hs
  have hs' : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht
  rw [regularizedDrift_eq_dysonDrift (hδ.trans_le hδε) (hgap _ hs'),
    regularizedDrift_eq_dysonDrift hδ fun i j hij ↦ hδε.trans (hgap _ hs' i j hij)]

/-- A path that is locally given by regularised paths with large gaps is a Dyson path. -/
@[blueprint "lem:dyson-path-of-regularized"
  (title := /-- Dyson paths from regularised paths -/)
  (statement := /-- Suppose that for every $T$ there are $\varepsilon>0$ and a continuous solution $Y$ of the equation with the drift $b^\varepsilon$, \cref{def:regularized-drift}, whose gaps are at least $\varepsilon$ on $[0,T]$, such that $X=Y$ on $[0,T]$. Then $X$ is a Dyson path, \cref{def:dyson-path}. -/)
  (proof := /-- On $[0,T]$ the drifts agree by \cref{lem:regularized-drift-agrees}. The drift $b^\varepsilon$ is continuous by \cref{lem:regularized-drift-lipschitz}. -/)
  (latexEnv := "lemma")]
private theorem isDysonPath_of_forall_exists
    (h : ∀ T : ℝ≥0, ∃ ε > 0, ∃ Y : ℝ≥0 → ι → ℝ, Continuous Y ∧
      (∀ t, Y t = x + w t + ∫ s in (0 : ℝ)..t, regularizedDrift ε (Y s.toNNReal)) ∧
      ∀ s ≤ T, X s = Y s ∧ ∀ i j, i < j → ε ≤ Y s i - Y s j) : IsDysonPath x w X := by
  have hdrift (T : ℝ≥0) : ∃ b : ℝ → ι → ℝ, Continuous b ∧ (X T = x + w T + ∫ s in (0 : ℝ)..T, b s) ∧
      ∀ s ∈ uIcc (0 : ℝ) T, dysonDrift (X s.toNNReal) = b s := by
    obtain ⟨ε, hε, Y, hYc, hY, hXY⟩ := h T
    obtain ⟨L, hL⟩ := exists_lipschitzWith_regularizedDrift hε
    refine ⟨fun s ↦ regularizedDrift ε (Y s.toNNReal),
      (hL (ι := ι)).continuous.comp (hYc.comp continuous_real_toNNReal),
      by rw [(hXY T le_rfl).1, hY T], fun s hs ↦ ?_⟩
    rw [uIcc_of_le T.coe_nonneg] at hs
    obtain ⟨h₁, h₂⟩ := hXY s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2)
    rw [h₁]
    exact (regularizedDrift_eq_dysonDrift hε h₂).symm
  refine ⟨continuous_iff_continuousAt.2 fun t ↦ ?_, fun t _ i j hij ↦ ?_, fun t i ↦ ?_,
    fun t i ↦ ?_⟩
  · obtain ⟨ε, -, Y, hYc, -, hXY⟩ := h (t + 1)
    refine hYc.continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds (lt_add_one t)] with s hs using (hXY s (le_of_lt hs)).1.symm
  · obtain ⟨ε, hε, Y, -, -, hXY⟩ := h t
    obtain ⟨h₁, h₂⟩ := hXY t le_rfl
    rw [h₁]
    linarith [h₂ i j hij]
  · obtain ⟨b, hb, -, hb'⟩ := hdrift t
    refine (((continuous_apply i).comp hb).intervalIntegrable 0 t).congr fun s hs ↦ ?_
    exact (congrFun (hb' s (uIoc_subset_uIcc hs)) i).symm
  · obtain ⟨b, hb, e, hb'⟩ := hdrift t
    have h₁ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).intervalIntegral_comp_comm
      (hb.intervalIntegrable (μ := volume) 0 t)
    simp only [ContinuousLinearMap.proj_apply] at h₁
    rw [e, Pi.add_apply, Pi.add_apply, ← h₁]
    congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ (congrFun (hb' s hs) i).symm

/-- **A Dyson path agrees with the regularised paths** on every bounded time interval, if the
regularisation is fine enough. -/
@[blueprint "lem:dyson-path-regularized"
  (title := /-- Dyson paths and regularised paths -/)
  (statement := /-- Let $X$ be a Dyson path, \cref{def:dyson-path}, whose initial value $X(0)=x$ has distinct coordinates, and $T<\infty$. There is $\delta>0$ such that for $0<\varepsilon\le\delta$ the gaps of $X$ on $[0,T]$ are at least $\varepsilon$, and every continuous solution of the equation with the drift $b^\varepsilon$, \cref{def:regularized-drift}, and the same noise agrees with $X$ on $[0,T]$. -/)
  (proof := /-- The gaps are continuous, and positive by \cref{lem:dyson-path-strictly-decreasing}, so they have a positive lower bound on $[0,T]$. For smaller $\varepsilon$ the path $X$ solves the regularised equation by \cref{lem:regularized-drift-agrees}. Use \cref{lem:additive-noise-unique,lem:regularized-drift-lipschitz}. -/)
  (latexEnv := "lemma")]
theorem IsDysonPath.exists_forall_eq_regularized (hX : IsDysonPath x w X) (hx : StrictAnti x)
    (hw : w 0 = 0) (T : ℝ≥0) :
    ∃ δ > 0, ∀ ε, 0 < ε → ε ≤ δ → (∀ t ≤ T, ∀ i j, i < j → ε ≤ X t i - X t j) ∧
      ∀ Y : ℝ≥0 → ι → ℝ, Continuous Y →
        (∀ t, Y t = x + w t + ∫ s in (0 : ℝ)..t, regularizedDrift ε (Y s.toNNReal)) →
          ∀ t ≤ T, X t = Y t := by
  have hp (p : ι × ι) : ∃ δ : ℝ, 0 < δ ∧ (p.1 < p.2 → ∀ t ≤ T, δ ≤ X t p.1 - X t p.2) := by
    by_cases hp : p.1 < p.2
    · have hc : Continuous fun t ↦ X t p.1 - X t p.2 :=
        ((continuous_apply _).comp hX.continuous).sub ((continuous_apply _).comp hX.continuous)
      obtain ⟨t, -, ht⟩ := (isCompact_Icc (a := 0) (b := T)).exists_isMinOn
        ⟨0, by simp⟩ hc.continuousOn
      exact ⟨_, sub_pos.2 (hX.strictAnti_apply hx hw t hp), fun _ s hs ↦ ht ⟨zero_le, hs⟩⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hp⟩
  choose g hg0 hg using hp
  have hδ : ∃ δ > 0, ∀ p, δ ≤ g p := by
    rcases isEmpty_or_nonempty (ι × ι) with h | h
    · exact ⟨1, one_pos, fun p ↦ h.elim p⟩
    · obtain ⟨p, hp⟩ := Finite.exists_min g
      exact ⟨g p, hg0 p, hp⟩
  obtain ⟨δ, hδ0, hδ⟩ := hδ
  refine ⟨δ, hδ0, fun ε hε hεδ ↦ ?_⟩
  have hgap (t : ℝ≥0) (ht : t ≤ T) (i j : ι) (hij : i < j) : ε ≤ X t i - X t j :=
    (hεδ.trans (hδ (i, j))).trans (hg (i, j) hij t ht)
  refine ⟨hgap, fun Y hYc hY t ht ↦ ?_⟩
  obtain ⟨L, hL⟩ := exists_lipschitzWith_regularizedDrift hε
  refine eq_of_eq_add_integral (w := fun t ↦ x + w t) (hL (ι := ι)) hX.continuous hYc
    (fun t ht ↦ ?_) (fun t _ ↦ hY t) ht
  have hc : Continuous fun s : ℝ ↦ regularizedDrift ε (X s.toNNReal) :=
    (hL (ι := ι)).continuous.comp (hX.continuous.comp continuous_real_toNNReal)
  ext i
  have h₁ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) 0 t)
  simp only [ContinuousLinearMap.proj_apply] at h₁
  rw [Pi.add_apply, Pi.add_apply, ← h₁, hX.eq_integral t i]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le t.coe_nonneg] at hs
  rw [regularizedDrift_eq_dysonDrift hε
    (hgap _ ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht))]

end Path

/-! ### Non-collision -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ι → ℝ} {x : ι → ℝ} {c : ℝ}

/-- The probability that the gaps of the regularised system become small. -/
@[blueprint "lem:regularized-non-collision"
  (title := /-- The regularised particles do not come close -/)
  (statement := /-- Let $x_1>\dots>x_N$, let $W$ be a Brownian motion, \cref{def:adapted-brownian}, and $\frac{c^2}2\le\frac1N$. There is $v$, depending on $x$, such that for all $\varepsilon>0$ with $-\log\varepsilon>1$ and $\varepsilon\le\min_{i<j}(x_i-x_j)$, for all adapted continuous solutions $Y$ of $Y_t=x+cW_t+\int_0^tb^\varepsilon(Y_s)\,ds$, \cref{def:regularized-drift}, and for all $T$, $\mathbb P(\exists s\le T,\ i<j:Y_s^i-Y_s^j<\varepsilon)\le\frac{v+(N^2+2N)T}{-\log\varepsilon-1}$. -/)
  (proof := /-- Apply \cref{thm:diffusion-maximal} to the energy of \cref{thm:energy-lyapunov}, whose value at $x$ does not depend on $\varepsilon$. The drift is bounded and Lipschitz by \cref{lem:regularized-drift-bounded,lem:regularized-drift-lipschitz}. -/)
  (latexEnv := "lemma")]
theorem exists_measureReal_gap_lt_le [IsProbabilityMeasure P]
    (hW : IsAdaptedBrownian W ℱ P) (x : ι → ℝ) (hc : c ^ 2 / 2 ≤ (Fintype.card ι : ℝ)⁻¹) :
    ∃ v : ℝ, ∀ ε : ℝ, 0 < ε → 1 < -Real.log ε → (∀ i j, i < j → ε ≤ x i - x j) →
      ∀ Y : ℝ≥0 → Ω → ι → ℝ, (∀ ω, Continuous (Y · ω)) → (∀ t, Measurable[ℱ t] (Y t)) →
      (∀ ω t, Y t ω = x + c • W t ω + ∫ s in (0 : ℝ)..t, regularizedDrift ε (Y s.toNNReal ω)) →
      ∀ T : ℝ≥0, P.real {ω | ∃ s ≤ T, ∃ i j, i < j ∧ Y s ω i - Y s ω j < ε} ≤
        (v + ((Fintype.card ι : ℝ) ^ 2 + 2 * Fintype.card ι) * T) / (-Real.log ε - 1) := by
  refine ⟨∑ p : ι × ι with p.1 < p.2, -Real.log (x p.1 - x p.2) +
    ∑ i, 2 * (Fintype.card ι : ℝ) * √(1 + x i ^ 2), fun ε hε hlog hxε Y hYc hYm hY T ↦ ?_⟩
  have hε1 : ε ≤ 1 := by
    by_contra h
    linarith [Real.log_pos (not_le.1 h)]
  obtain ⟨V, V₁, V₂, C, hV, hV0, hgen, hsmall, hval⟩ := exists_energy (ι := ι) hε hε1 hc
  obtain ⟨L, hL⟩ := exists_lipschitzWith_regularizedDrift hε
  have h0 (ω : Ω) : Y 0 ω = x := by simp [hY ω 0, hW.apply_zero ω]
  have h := measureReal_exists_lt_le_of_generator_le (hL (ι := ι)) (norm_regularizedDrift_le hε)
    hW hYc hYm (fun ω t ↦ by rw [h0]; exact hY ω t) hV hV0
      (by simp only [h0]; exact integrable_const (V x)) (by positivity) hgen (sub_pos.2 hlog) T
  simp only [h0, integral_const, probReal_univ, one_smul, hval x hxε] at h
  refine (measureReal_mono ?_).trans h
  rintro ω ⟨s, hs, i, j, hij, hlt⟩
  exact ⟨s, hs, by linarith [hsmall _ i j hij hlt.le]⟩

/-- **The regularised approximations of Dyson Brownian motion.** The probability that a gap of the
`n`-th approximation is smaller than its parameter `ε n` before a fixed time tends to zero. Supporting
lemma. -/
@[blueprint "lem:regularized-sequence"
  (title := /-- A sequence of regularised approximations -/)
  (statement := /-- Let $x_1>\dots>x_N$, let $W$ be a Brownian motion, \cref{def:adapted-brownian}, and $\frac{c^2}2\le\frac1N$. There are a decreasing sequence $\varepsilon_n>0$ with $\varepsilon_n\to0$ and adapted processes $Y^{(n)}$ with continuous paths and $Y^{(n)}_t=x+cW_t+\int_0^tb^{\varepsilon_n}(Y^{(n)}_s)\,ds$, \cref{def:regularized-drift}, such that $\mathbb P(\exists s\le T,\ i<j:Y^{(n),i}_s-Y^{(n),j}_s<\varepsilon_n)\to0$ for all $T$. -/)
  (proof := /-- Let $\varepsilon_n=e^{-(n+2)}$. The solutions exist by \cref{thm:additive-noise-solution}, since the drift is Lipschitz, \cref{lem:regularized-drift-lipschitz}. Use \cref{lem:regularized-non-collision}. -/)
  (latexEnv := "lemma")]
theorem exists_regularized_sequence [IsProbabilityMeasure P] (hW : IsAdaptedBrownian W ℱ P)
    (hx : StrictAnti x) (hc : c ^ 2 / 2 ≤ (Fintype.card ι : ℝ)⁻¹) :
    ∃ (ε : ℕ → ℝ) (Y : ℕ → ℝ≥0 → Ω → ι → ℝ), (∀ n, 0 < ε n) ∧ Antitone ε ∧
      Tendsto ε atTop (𝓝 0) ∧ (∀ n ω, Continuous (Y n · ω)) ∧ (∀ n t, Measurable[ℱ t] (Y n t)) ∧
      (∀ n ω t, Y n t ω = x + c • W t ω +
        ∫ s in (0 : ℝ)..t, regularizedDrift (ε n) (Y n s.toNNReal ω)) ∧
      ∀ T : ℝ≥0, Tendsto (fun n ↦
        P.real {ω | ∃ s ≤ T, ∃ i j, i < j ∧ Y n s ω i - Y n s ω j < ε n}) atTop (𝓝 0) := by
  set ε : ℕ → ℝ := fun n ↦ Real.exp (-(n + 2))
  have hε (n : ℕ) : 0 < ε n := Real.exp_pos _
  have hεlim : Tendsto ε atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsol (n : ℕ) : ∃ Y : ℝ≥0 → Ω → ι → ℝ, (∀ ω, Continuous (Y · ω)) ∧
      (∀ t, Measurable[ℱ t] (Y t)) ∧ ∀ ω t, Y t ω = x + c • W t ω +
        ∫ s in (0 : ℝ)..t, regularizedDrift (ε n) (Y s.toNNReal ω) := by
    obtain ⟨L, hL⟩ := exists_lipschitzWith_regularizedDrift (hε n)
    exact exists_adapted_eq_add_integral (W := fun t ω ↦ x + c • W t ω) (hL (ι := ι))
      (fun ω ↦ continuous_const.add ((hW.continuous ω).const_smul c))
      fun t ↦ ((hW.measurable t).const_smul c).const_add x
  choose Y hYc hYm hY using hsol
  refine ⟨ε, Y, hε, fun m n h ↦ by simp only [ε]; gcongr, hεlim, hYc, hYm, hY, fun T ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_measureReal_gap_lt_le hW x hc
  have hgap : ∀ᶠ n in atTop, ∀ i j, i < j → ε n ≤ x i - x j :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ by
      by_cases hij : i < j
      · filter_upwards [hεlim.eventually_le_const (sub_pos.2 (hx hij))] with n hn _ using hn
      · exact .of_forall fun n h ↦ absurd h hij
  have hlim : Tendsto (fun n : ℕ ↦ (v + ((Fintype.card ι : ℝ) ^ 2 + 2 * Fintype.card ι) * T) /
      ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine squeeze_zero' (.of_forall fun n ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [hgap] with n hn
  have hlog : -Real.log (ε n) = n + 2 := by simp only [ε, Real.log_exp, neg_neg]
  have h := hv (ε n) (hε n) (by rw [hlog]; linarith [n.cast_nonneg (α := ℝ)]) hn (Y n) (hYc n)
    (hYm n) (hY n) T
  rwa [hlog, show (n : ℝ) + 2 - 1 = n + 1 by ring] at h

/-- The coordinatewise upper limit of a sequence of random vectors is measurable. The sigma-algebra
is explicit, because the lemma is used for the sigma-algebras of a filtration. -/
@[blueprint "lem:limsup-adapted"
  (title := /-- Measurability of upper limits -/)
  (statement := /-- Let $\mathcal G$ be a $\sigma$-algebra and let $f_n$, $n\in\mathbb N$, be $\mathcal G$-measurable random vectors. Then the vector with the coordinates $\limsup_nf_{n,i}$ is $\mathcal G$-measurable. -/)
  (proof := /-- This is known for each coordinate. -/)
  (latexEnv := "lemma")]
private theorem measurable_limsup_pi {ι' Ω' : Type*} {m : MeasurableSpace Ω'}
    {f : ℕ → Ω' → ι' → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable fun ω i ↦ limsup (fun n ↦ f n ω i) atTop :=
  measurable_pi_iff.2 fun i ↦ .limsup fun n ↦ (measurable_pi_apply i).comp (hf n)

/-- **Existence of Dyson Brownian motion.** Let `W` be a Brownian motion for the filtration `ℱ`, let
`x` be strictly decreasing, and let the strength `c` of the noise satisfy `c² / 2 ≤ 1 / N`. Then there
is an adapted process that almost surely solves the equation of Dyson Brownian motion for all times. In
particular the particles never collide. -/
@[blueprint "thm:dyson-brownian-motion-exists"
  (title := /-- Existence of Dyson Brownian motion -/)
  (statement := /-- Let $W$ be an $N$-dimensional Brownian motion for $(\mathcal F_t)$, \cref{def:adapted-brownian}, let $x_1>\dots>x_N$ and $\frac{c^2}2\le\frac1N$. There is an adapted process $X$ such that almost surely $t\mapsto X_t$ is a Dyson path, \cref{def:dyson-path}, with initial value $x$ and noise $cW$: for all $t$ and $i$, $X^i_t=x_i+cW^i_t+\int_0^t\frac1N\sum_{j\ne i}\frac{ds}{X^i_s-X^j_s}$ and $X^1_t>\dots>X^N_t$. -/)
  (proof := /-- Let $\varepsilon_n$ and $X^{(n)}$ be as in \cref{lem:regularized-sequence}, and let $G_{n,T}$ be the event that the gaps of $X^{(n)}$ are at least $\varepsilon_n$ on $[0,T]$. By \cref{lem:regularized-consistent}, $X^{(m)}=X^{(n)}$ on $[0,T]$ for $m\ge n$ on $G_{n,T}$. Since $\mathbb P(G_{n,T})\to1$, almost surely one of the events $G_{n,T}$, $n\in\mathbb N$, occurs for every $T\in\mathbb N$. Hence $X=\limsup_nX^{(n)}$, which is adapted by \cref{lem:limsup-adapted}, is a Dyson path by \cref{lem:dyson-path-of-regularized}. -/)
  (latexEnv := "theorem")]
theorem exists_isDysonPath [IsProbabilityMeasure P] (hW : IsAdaptedBrownian W ℱ P)
    (hx : StrictAnti x) (hc : c ^ 2 / 2 ≤ (Fintype.card ι : ℝ)⁻¹) :
    ∃ X : ℝ≥0 → Ω → ι → ℝ, (∀ t, Measurable[ℱ t] (X t)) ∧
      ∀ᵐ ω ∂P, IsDysonPath x (fun t ↦ c • W t ω) (X · ω) := by
  obtain ⟨ε, Y, hε, hεanti, -, hYc, hYm, hY, hsmall⟩ := exists_regularized_sequence hW hx hc
  -- almost surely the gaps of one of the approximations are large
  have hG (T : ℝ≥0) : ∀ᵐ ω ∂P, ∃ n, ∀ s ≤ T, ∀ i j, i < j → ε n ≤ Y n s ω i - Y n s ω j := by
    refine ae_iff.2 ((measureReal_eq_zero_iff).1 (le_antisymm ?_ measureReal_nonneg))
    refine ge_of_tendsto' (hsmall T) fun n ↦ measureReal_mono fun ω hω ↦ ?_
    have := not_exists.1 hω n
    simpa only [mem_ofPred_eq, not_forall, not_le, exists_prop] using this
  -- pasting
  refine ⟨fun t ω i ↦ limsup (fun n ↦ Y n t ω i) atTop, fun t ↦
    measurable_limsup_pi (m := ℱ t) fun n ↦ hYm n t, ?_⟩
  filter_upwards [ae_all_iff.2 fun T : ℕ ↦ hG T] with ω hω
  refine isDysonPath_of_forall_exists fun T ↦ ?_
  obtain ⟨n, hn⟩ := hω ⌈T⌉₊
  refine ⟨ε n, hε n, (Y n · ω), hYc n ω, hY n ω, fun s hs ↦ ?_⟩
  have hs' : s ≤ (⌈T⌉₊ : ℝ≥0) := hs.trans (Nat.le_ceil T)
  refine ⟨?_, hn s hs'⟩
  ext i
  refine (tendsto_const_nhds.congr' ?_).limsup_eq
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [regularized_eq (hε m) (hεanti hm) (hYc n ω) (hYc m ω) (hY n ω) (hY m ω) hn hs']

/-- **Dyson Brownian motion driven by independent real Brownian motions.** For independent Brownian
motions `B i`, `β ≥ 1` and strictly decreasing `x` the equation
`dX_i = √(2 / (β N)) dB_i + N⁻¹ ∑_{j ≠ i} (X_i - X_j)⁻¹ dt` with `X 0 = x` has a solution. It is adapted
to a filtration for which a version `W` of `(B i)_i` is a Brownian motion, and it also solves the
equation with `W` in place of `(B i)_i`. -/
@[blueprint "cor:dyson-independent-brownian"
  (title := /-- Dyson Brownian motion driven by independent Brownian motions -/)
  (statement := /-- Let $B^1,\dots,B^N$ be independent real Brownian motions, $\beta\ge1$ and $x_1>\dots>x_N$. There are a filtration $(\mathcal F_t)$, a Brownian motion $W$ for it, \cref{def:adapted-brownian}, with $W=(B^1,\dots,B^N)$ almost surely, and an adapted process $X$ whose paths are almost surely Dyson paths, \cref{def:dyson-path}, with initial value $x$, both for the noise $\sqrt{2/(\beta N)}\,W$ and for the noise $\sqrt{2/(\beta N)}\,(B^1,\dots,B^N)$. -/)
  (proof := /-- \cref{thm:independent-brownian-motions,thm:dyson-brownian-motion-exists}. -/)
  (latexEnv := "corollary")]
theorem exists_isDysonPath_of_isBrownianReal [IsProbabilityMeasure P] {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : ∀ i, IsBrownianReal (B i) P) (hind : iIndepFun (fun i ω t ↦ B i t ω) P)
    (hx : StrictAnti x) {β : ℝ} (hβ : 1 ≤ β) :
    ∃ (ℱ : Filtration ℝ≥0 mΩ) (W X : ℝ≥0 → Ω → ι → ℝ), IsAdaptedBrownian W ℱ P ∧
      (∀ᵐ ω ∂P, ∀ t i, W t ω i = B i t ω) ∧ (∀ t, Measurable[ℱ t] (X t)) ∧
      (∀ᵐ ω ∂P, IsDysonPath x (fun t ↦ √(2 / (β * Fintype.card ι)) • W t ω) (X · ω)) ∧
      ∀ᵐ ω ∂P, IsDysonPath x (fun t i ↦ √(2 / (β * Fintype.card ι)) * B i t ω) (X · ω) := by
  obtain ⟨ℱ, W, hW, hWB⟩ := exists_isAdaptedBrownian hB hind
  have hnoise : √(2 / (β * Fintype.card ι)) ^ 2 / 2 ≤ (Fintype.card ι : ℝ)⁻¹ := by
    have hN : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
    rw [Real.sq_sqrt (by positivity), show 2 / (β * (Fintype.card ι : ℝ)) / 2 =
      β⁻¹ * (Fintype.card ι : ℝ)⁻¹ by field_simp]
    exact mul_le_of_le_one_left hN (inv_le_one_of_one_le₀ hβ)
  obtain ⟨X, hXm, hX⟩ := exists_isDysonPath hW hx hnoise
  refine ⟨ℱ, W, X, hW, hWB, hXm, hX, ?_⟩
  filter_upwards [hWB, hX] with ω h₁ h₂
  convert h₂ using 2 with t
  ext i
  simp [h₁]

/-- **Existence of Dyson Brownian motion** from strictly decreasing initial positions, including
the probability space, filtration and driving noise. -/
@[blueprint "cor:dyson-exists"
  (title := /-- Existence of the driving motion and the Dyson solution -/)
  (statement := /-- Let $x_1>\dots>x_N$ and $c^2/2\le 1/N$. There is a filtered probability space carrying a Brownian motion $W$ as in \cref{def:adapted-brownian} and an adapted process $X$ whose paths are almost surely Dyson paths from $x$ with noise $cW$, as in \cref{def:dyson-path}. -/)
  (proof := /-- Apply \cref{thm:dyson-brownian-motion-exists} on the space of \cref{cor:adapted-brownian-exists}. -/)
  (latexEnv := "corollary")]
theorem exists_isAdaptedBrownian_isDysonPath.{u} {ι : Type u} [LinearOrder ι] [Fintype ι]
    {x : ι → ℝ} (hx : StrictAnti x) (hc : c ^ 2 / 2 ≤ (Fintype.card ι : ℝ)⁻¹) :
    ∃ Ω : Type u, ∃ m : MeasurableSpace Ω, ∃ P : Measure Ω, IsProbabilityMeasure P ∧
      ∃ (ℱ : Filtration ℝ≥0 m) (W X : ℝ≥0 → Ω → ι → ℝ), IsAdaptedBrownian W ℱ P ∧
        (∀ t, Measurable[ℱ t] (X t)) ∧
        ∀ᵐ ω ∂P, IsDysonPath x (fun t ↦ c • W t ω) (X · ω) := by
  obtain ⟨Ω, m, P, hP, ℱ, W, hW⟩ := exists_filtration_isAdaptedBrownian ι
  obtain ⟨X, hm, hX⟩ := exists_isDysonPath hW hx hc
  exact ⟨Ω, m, P, hP, ℱ, W, X, hW, hm, hX⟩

end RandomMatrix

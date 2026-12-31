/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Process.Filtration

import Architect
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Differential equations with additive noise

For a globally Lipschitz drift `b` and a continuous path `w` the equation

  `X t = w t + ∫₀ᵗ b (X s) ds`

has a unique global solution. If `w` is a process adapted to a filtration, so is the solution. For
`w = x + c W` with a Brownian motion `W` this is the strong solution of `dX = b(X) dt + c dW`. No
stochastic integral is needed, because the noise is additive.

## Main statements

* `ProbabilityTheory.exists_adapted_eq_add_integral`: the adapted solution.
* `ProbabilityTheory.eq_of_eq_add_integral`: uniqueness.

## Tags

stochastic differential equation, additive noise, Picard iteration
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace ProbabilityTheory

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : E → E} {K : ℝ≥0}

/-- The integral over a time interval of a process with continuous paths is measurable. -/
@[blueprint "lem:measurable-time-integral"
  (title := /-- Integrals over time are measurable -/)
  (statement := /-- Let $Z_s(\omega)$, $s\in\mathbb R$, be continuous in $s$ and measurable in $\omega$, with values in a separable Banach space. Then $\omega\mapsto\int_a^bZ_s(\omega)\,ds$ is measurable. -/)
  (proof := /-- $Z$ is jointly measurable, and the claim is part of Fubini's theorem. -/)
  (latexEnv := "lemma")]
theorem measurable_intervalIntegral [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Z : ℝ → Ω → E} (hc : ∀ ω, Continuous (Z · ω))
    (hm : ∀ s, Measurable (Z s)) (a b : ℝ) : Measurable fun ω ↦ ∫ s in a..b, Z s ω := by
  have hj : StronglyMeasurable (Function.uncurry Z) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hc fun s ↦
      (hm s).stronglyMeasurable
  simp only [intervalIntegral]
  exact (hj.integral_prod_left' (μ := volume.restrict (Ioc a b))).measurable.sub
    (hj.integral_prod_left' (μ := volume.restrict (Ioc b a))).measurable

/-- The iterates of Picard: `Y₀ = w` and `Y_{m+1} t = w t + ∫₀ᵗ b (Y_m s) ds`. -/
@[blueprint "def:picard-iterates"
  (title := /-- Picard iterates -/)
  (statement := /-- For a path $w$ and a drift $b$ let $Y_0=w$ and $Y_{m+1}(t)=w(t)+\int_0^tb(Y_m(s))\,ds$. -/)]
private noncomputable def picard (b : E → E) (w : ℝ≥0 → E) : ℕ → ℝ≥0 → E
  | 0 => w
  | m + 1 => fun t ↦ w t + ∫ s in (0 : ℝ)..t, b (picard b w m s.toNNReal)

/-- The iterates are continuous. -/
@[blueprint "lem:picard-continuous"
  (title := /-- Continuity of the iterates -/)
  (statement := /-- If $b$ and $w$ are continuous, so are the iterates of \cref{def:picard-iterates}. -/)
  (proof := /-- Induction; an integral is continuous in its upper limit. -/)
  (latexEnv := "lemma")]
private theorem continuous_picard (hb : Continuous b) {w : ℝ≥0 → E} (hw : Continuous w) (m : ℕ) :
    Continuous (picard b w m) := by
  induction m with
  | zero => exact hw
  | succ m ih =>
    have h : Continuous fun s : ℝ ↦ b (picard b w m s.toNNReal) :=
      hb.comp (ih.comp continuous_real_toNNReal)
    exact hw.add ((intervalIntegral.continuous_primitive
      (fun a c ↦ h.intervalIntegrable a c) 0).comp NNReal.continuous_coe)

/-- The factorial bound for successive iterates. -/
@[blueprint "lem:picard-bound"
  (title := /-- Convergence of the Picard iterates -/)
  (statement := /-- Let $b$ be $K$-Lipschitz and $w$ continuous. For every $T$ there is $A$ such that the iterates of \cref{def:picard-iterates} satisfy $|Y_{m+1}(t)-Y_m(t)|\le A(Kt)^m/m!$ for all $t\le T$ and $m$. -/)
  (proof := /-- For $m=0$ take $A=T\sup_{[0,T]}|b(w)|$. Then use induction and $\int_0^ts^m\,ds=t^{m+1}/(m+1)$. -/)
  (latexEnv := "lemma")]
private theorem exists_norm_picard_sub_le (hb : LipschitzWith K b) {w : ℝ≥0 → E}
    (hw : Continuous w) (T : ℝ≥0) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (m : ℕ) (t : ℝ≥0), t ≤ T →
      ‖picard b w (m + 1) t - picard b w m t‖ ≤ A * ((K * t) ^ m / m.factorial) := by
  obtain ⟨A₀, hA₀⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    (hb.continuous.comp hw).continuousOn
  have hA (s : ℝ≥0) (hs : s ≤ T) : ‖b (w s)‖ ≤ |A₀| :=
    (hA₀ s ⟨zero_le, hs⟩).trans (le_abs_self _)
  have hcp (m : ℕ) : Continuous fun s : ℝ ↦ b (picard b w m s.toNNReal) :=
    hb.continuous.comp ((continuous_picard hb.continuous hw m).comp continuous_real_toNNReal)
  refine ⟨|A₀| * T, by positivity, fun m ↦ ?_⟩
  induction m with
  | zero =>
    intro t ht
    have h : ‖∫ s in (0 : ℝ)..t, b (w s.toNNReal)‖ ≤ |A₀| * |(t : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [uIoc_of_le t.coe_nonneg] at hs
        exact hA _ ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht)
    simp only [picard, add_sub_cancel_left, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one]
    refine h.trans ?_
    rw [sub_zero, abs_of_nonneg t.coe_nonneg]
    gcongr
  | succ m ih =>
    intro t ht
    have e : picard b w (m + 1 + 1) t - picard b w (m + 1) t = ∫ s in (0 : ℝ)..t,
        (b (picard b w (m + 1) s.toNNReal) - b (picard b w m s.toNNReal)) := by
      rw [intervalIntegral.integral_sub ((hcp _).intervalIntegrable _ _)
        ((hcp _).intervalIntegrable _ _)]
      simp only [picard]
      abel
    have hint : IntervalIntegrable
        (fun s : ℝ ↦ K * (|A₀| * T * ((K * s) ^ m / m.factorial))) volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [e]
    refine (intervalIntegral.norm_integral_le_of_norm_le t.coe_nonneg
      (ae_of_all _ fun s hs ↦ ?_) hint).trans (le_of_eq ?_)
    · have h := ih s.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht)
      rw [Real.coe_toNNReal s hs.1.le] at h
      exact (hb.norm_sub_le _ _).trans (by gcongr)
    · have e' (s : ℝ) : K * (|A₀| * T * ((K * s) ^ m / m.factorial)) =
          K * (|A₀| * T) * K ^ m / m.factorial * s ^ m := by rw [mul_pow]; ring
      simp only [e', intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
      have : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring

variable [CompleteSpace E]

/-- The limit of the iterates solves the equation. -/
@[blueprint "lem:picard-limit"
  (title := /-- The limit of the iterates -/)
  (statement := /-- Let $b$ be Lipschitz and $w$ continuous. The iterates of \cref{def:picard-iterates} converge pointwise to a continuous function $X$ with $X(t)=w(t)+\int_0^tb(X(s))\,ds$. -/)
  (proof := /-- By \cref{lem:picard-bound} the convergence is uniform on compact sets. Hence $X$ is continuous by \cref{lem:picard-continuous}, and the integrals converge. -/)
  (latexEnv := "lemma")]
private theorem exists_tendsto_picard (hb : LipschitzWith K b) {w : ℝ≥0 → E} (hw : Continuous w) :
    ∃ X : ℝ≥0 → E, Continuous X ∧ (∀ t, Tendsto (picard b w · t) atTop (𝓝 (X t))) ∧
      ∀ t, X t = w t + ∫ s in (0 : ℝ)..t, b (X s.toNNReal) := by
  have hcp := continuous_picard hb.continuous hw
  have key (T : ℝ≥0) : ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧ ∃ X : ℝ≥0 → E, ∀ m, ∀ t ≤ T,
      ‖picard b w m t - X t‖ ≤ u m := by
    obtain ⟨A, hA, h⟩ := exists_norm_picard_sub_le hb hw T
    have hs : Summable fun m : ℕ ↦ A * ((K * T : ℝ) ^ m / m.factorial) :=
      (Real.summable_pow_div_factorial _).mul_left A
    have hd (t : ℝ≥0) (ht : t ≤ T) (m : ℕ) : dist (picard b w m t) (picard b w (m + 1) t) ≤
        A * ((K * T : ℝ) ^ m / m.factorial) := by
      rw [dist_comm, dist_eq_norm]
      refine (h m t ht).trans ?_
      have : (t : ℝ) ≤ T := ht
      gcongr
    have hl (t : ℝ≥0) (ht : t ≤ T) : ∃ x, Tendsto (picard b w · t) atTop (𝓝 x) :=
      cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ (hd t ht) hs)
    choose! X hX using hl
    refine ⟨_, tendsto_sum_nat_add fun m ↦ A * ((K * T : ℝ) ^ m / m.factorial), X,
      fun m t ht ↦ ?_⟩
    rw [← dist_eq_norm]
    refine (dist_le_tsum_of_dist_le_of_tendsto _ (hd t ht) hs (hX t ht) m).trans (le_of_eq ?_)
    exact tsum_congr fun k ↦ by rw [add_comm]
  have hl (t : ℝ≥0) : ∃ x, Tendsto (picard b w · t) atTop (𝓝 x) := by
    obtain ⟨u, hu, X, hX⟩ := key t
    exact ⟨X t, tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ hX m t le_rfl) hu⟩
  choose X hX using hl
  have hunif (T : ℝ≥0) : TendstoUniformlyOn (fun m t ↦ picard b w m t) X atTop (Iic T) := by
    obtain ⟨u, hu, X', hX'⟩ := key T
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    filter_upwards [hu.eventually_lt_const hε] with m hm t ht
    have : X t = X' t := tendsto_nhds_unique (hX t) <| tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ hX' m t ht) hu
    rw [dist_comm, dist_eq_norm, this]
    exact (hX' m t ht).trans_lt hm
  have hXc : Continuous X := continuous_iff_continuousAt.2 fun t ↦
    ((hunif (t + 1)).continuousOn (.of_forall fun m ↦ (hcp m).continuousOn)).continuousAt
      (Iic_mem_nhds (lt_add_one t))
  refine ⟨X, hXc, hX, fun t ↦ tendsto_nhds_unique ((hX t).comp (tendsto_add_atTop_nat 1)) ?_⟩
  refine tendsto_const_nhds.add ?_
  have hu : TendstoUniformlyOn (fun m (s : ℝ) ↦ b (picard b w m s.toNNReal))
      (fun s : ℝ ↦ b (X s.toNNReal)) atTop (Icc 0 t) := by
    refine hb.uniformContinuous.comp_tendstoUniformlyOn ?_
    exact ((hunif t).comp Real.toNNReal).mono fun s hs ↦ Real.toNNReal_le_iff_le_coe.2 hs.2
  rw [← uIcc_of_le t.coe_nonneg] at hu
  exact TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    (.of_forall fun m ↦ (hb.continuous.comp ((hcp m).comp continuous_real_toNNReal)).continuousOn)
    hu

/-- **Uniqueness for additive noise**, on a bounded time interval. The two paths only have to
satisfy the equation up to time `T`. -/
@[blueprint "lem:additive-noise-unique"
  (title := /-- Uniqueness for additive noise -/)
  (statement := /-- Let $b:E\to E$ be Lipschitz and let $x,y:[0,\infty)\to E$ be continuous with $x(t)-\int_0^tb(x(s))\,ds=y(t)-\int_0^tb(y(s))\,ds$ for $t\le T$. Then $x=y$ on $[0,T]$. -/)
  (proof := /-- $d=x-y$ satisfies $d(0)=0$ and $\|d'\|\le K\|d\|$. Use Gronwall's inequality. -/)
  (latexEnv := "lemma")]
theorem eq_of_eq_add_integral (hb : LipschitzWith K b) {w x y : ℝ≥0 → E}
    (hx : Continuous x) (hy : Continuous y) {T : ℝ≥0}
    (hx' : ∀ t ≤ T, x t = w t + ∫ s in (0 : ℝ)..t, b (x s.toNNReal))
    (hy' : ∀ t ≤ T, y t = w t + ∫ s in (0 : ℝ)..t, b (y s.toNNReal)) {t : ℝ≥0} (ht : t ≤ T) :
    x t = y t := by
  have cx : Continuous fun s : ℝ ↦ b (x s.toNNReal) :=
    hb.continuous.comp (hx.comp continuous_real_toNNReal)
  have cy : Continuous fun s : ℝ ↦ b (y s.toNNReal) :=
    hb.continuous.comp (hy.comp continuous_real_toNNReal)
  set d : ℝ → E := fun t ↦ ∫ s in (0 : ℝ)..t, (b (x s.toNNReal) - b (y s.toNNReal))
  have hd (s : ℝ) : HasDerivAt d (b (x s.toNNReal) - b (y s.toNNReal)) s :=
    intervalIntegral.integral_hasDerivAt_right ((cx.sub cy).intervalIntegrable _ _)
      ((cx.sub cy).stronglyMeasurableAtFilter _ _) (cx.sub cy).continuousAt
  have he (s : ℝ≥0) (hs : s ≤ T) : x s - y s = d s := by
    rw [hx' s hs, hy' s hs, add_sub_add_left_eq_sub]
    exact (intervalIntegral.integral_sub (cx.intervalIntegrable _ _)
      (cy.intervalIntegrable _ _)).symm
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := d) (δ := 0) (K := K) (ε := 0)
    (a := 0) (b := T) (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hd s).hasDerivWithinAt) (by simp [d]) (fun s hs ↦ by
      have h₁ := he s.toNNReal (Real.toNNReal_le_iff_le_coe.2 hs.2.le)
      rw [Real.coe_toNNReal s hs.1] at h₁
      rw [add_zero, ← h₁]
      exact hb.norm_sub_le _ _) t ⟨t.coe_nonneg, ht⟩
  rw [gronwallBound_ε0_δ0, ← he t ht] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- **Global adapted solutions for additive noise.** Let `b` be Lipschitz and `W` an adapted process
with continuous paths. There is an adapted process with continuous paths such that
`X t = W t + ∫₀ᵗ b (X s) ds` for all times and all sample points. The initial value is `X 0 = W 0`.
-/
@[blueprint "thm:additive-noise-solution"
  (title := /-- Equations with additive noise -/)
  (statement := /-- Let $b:E\to E$ be Lipschitz on a separable Banach space and let $(W_t)_{t\ge0}$ be adapted to $(\mathcal F_t)$ with continuous paths. Then there is an adapted process $X$ with continuous paths such that $X_t=W_t+\int_0^tb(X_s)\,ds$ for all $t$ and $\omega$. -/)
  (proof := /-- Take the limit of \cref{lem:picard-limit} for every $\omega$. The iterates of \cref{def:picard-iterates} are adapted by \cref{lem:measurable-time-integral}, and limits of measurable functions are measurable. -/)
  (latexEnv := "theorem")]
theorem exists_adapted_eq_add_integral {mΩ : MeasurableSpace Ω} [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {ℱ : Filtration ℝ≥0 mΩ} (hb : LipschitzWith K b)
    {W : ℝ≥0 → Ω → E} (hWc : ∀ ω, Continuous (W · ω)) (hWm : ∀ t, Measurable[ℱ t] (W t)) :
    ∃ X : ℝ≥0 → Ω → E, (∀ ω, Continuous (X · ω)) ∧ (∀ t, Measurable[ℱ t] (X t)) ∧
      ∀ ω t, X t ω = W t ω + ∫ s in (0 : ℝ)..t, b (X s.toNNReal ω) := by
  choose X hXc hXl hX using fun ω ↦ exists_tendsto_picard hb (hWc ω)
  refine ⟨fun t ω ↦ X ω t, hXc, fun t ↦ ?_, hX⟩
  have hm (m : ℕ) : ∀ t, Measurable[ℱ t] fun ω ↦ picard b (W · ω) m t := by
    induction m with
    | zero => exact hWm
    | succ m ih =>
      intro t
      have e (ω : Ω) : ∫ s in (0 : ℝ)..t, b (picard b (W · ω) m s.toNNReal) =
          ∫ s in (0 : ℝ)..t, b (picard b (W · ω) m (min s.toNNReal t)) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le t.coe_nonneg] at hs
          simp only [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs.2)]
      simp only [picard, e]
      refine Measurable.add (hWm t) (@measurable_intervalIntegral Ω E _ _ (ℱ t) _ _ _
        (fun s ω ↦ b (picard b (W · ω) m (min s.toNNReal t))) (fun ω ↦ ?_) (fun s ↦ ?_) 0 t)
      · exact hb.continuous.comp ((continuous_picard hb.continuous (hWc ω) m).comp
          (continuous_real_toNNReal.min continuous_const))
      · exact hb.continuous.measurable.comp ((ih _).mono (ℱ.mono (min_le_right _ _)) le_rfl)
  exact @measurable_of_tendsto_metrizable Ω E (ℱ t) _ _ _ _ _ _ (hm · t)
    (tendsto_pi_nhds.2 fun ω ↦ hXl ω t)

end ProbabilityTheory

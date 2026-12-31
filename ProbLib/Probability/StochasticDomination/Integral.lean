/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import ProbLib.Probability.StochasticDomination.Basic

import Architect
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Stochastic domination of integrals over a parameter

If `X i t ≺ Y i t` uniformly in the parameter `t`, then `∫ X i t dν(t) ≺ ∫ Y i t dν(t)`, provided
that all quantities are polynomially bounded. No regularity in `t` is needed besides measurability,
in contrast to a net argument.

## Main statements

* `ProbabilityTheory.StochDominated.setIntegral`: domination of integrals.

## Tags

stochastic domination, high probability, Fubini
-/

public section

open Filter MeasureTheory Set

namespace ProbabilityTheory.StochDominated

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {size : ι → ℕ} {T : ι → Type*} [∀ i, MeasurableSpace (T i)] {ν : ∀ i, Measure (T i)}
  {S : ∀ i, Set (T i)} {X : ∀ i, T i → Ω i → ℝ} {Y : ∀ i, T i → ℝ}

/-- For one measure: with large probability the set of parameters at which a bad event occurs is
small. -/
private theorem measure_le_measure_le {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} {ν : Measure T} [SFinite P] [SFinite ν] {A : Set (T × Ω)} (hA : MeasurableSet A)
    {a b M : ENNReal} (h : ∀ᵐ t ∂ν, P (Prod.mk t ⁻¹' A) ≤ a) (hν : ν univ ≤ M) (hb : b ≠ 0)
    (hb' : b ≠ ⊤) : P {ω | b ≤ ν ((fun t ↦ (t, ω)) ⁻¹' A)} ≤ a * M / b := by
  refine (meas_ge_le_lintegral_div (measurable_measure_prodMk_right hA).aemeasurable hb
    hb').trans ?_
  gcongr
  rw [← Measure.prod_apply_symm hA, Measure.prod_apply hA]
  refine (lintegral_mono_ae h).trans ?_
  rw [lintegral_const]
  gcongr

/-- For one sample: the integral of `X` if the set where `X` is large is small. -/
private theorem setIntegral_le_of_measure_lt {T : Type*} [MeasurableSpace T] {ν : Measure T}
    {S : Set T} [IsFiniteMeasure (ν.restrict S)] {X Y : T → ℝ} {N ε c C : ℝ} (hN : 1 ≤ N)
    (hX : Measurable X) (hX0 : ∀ t, 0 ≤ X t) (hY0 : ∀ t, 0 ≤ Y t) (hY : IntegrableOn Y S ν)
    (hYm : Measurable Y) (hS : MeasurableSet S) (hXC : ∀ t ∈ S, X t ≤ N ^ C)
    (hYc : N ^ (-c) ≤ ∫ t in S, Y t ∂ν) (h2 : 2 ≤ N ^ (ε / 2))
    (h : ν.restrict S {t | N ^ (ε / 2) * Y t < X t} < ENNReal.ofReal (N ^ (-(c + C)))) :
    ∫ t in S, X t ∂ν ≤ N ^ ε * ∫ t in S, Y t ∂ν := by
  have hN' : 0 < N := by linarith
  set B : Set T := {t | N ^ (ε / 2) * Y t < X t}
  have hB : MeasurableSet B := measurableSet_lt (hYm.const_mul _) hX
  have h3 : (ν.restrict S).real B ≤ N ^ (-(c + C)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) h.le
  have hi : Integrable (B.indicator fun _ ↦ N ^ C) (ν.restrict S) :=
    (integrable_const _).indicator hB
  calc ∫ t in S, X t ∂ν ≤ ∫ t in S, (N ^ (ε / 2) * Y t + B.indicator (fun _ ↦ N ^ C) t) ∂ν := by
        refine integral_mono_of_nonneg (.of_forall hX0) ((hY.const_mul _).add hi) ?_
        filter_upwards [ae_restrict_mem hS] with t ht
        by_cases htB : t ∈ B
        · rw [indicator_of_mem htB]
          have := mul_nonneg (by positivity : 0 ≤ N ^ (ε / 2)) (hY0 t)
          linarith [hXC t ht]
        · rw [indicator_of_notMem htB, add_zero]
          exact not_lt.1 htB
    _ = N ^ (ε / 2) * ∫ t in S, Y t ∂ν + (ν.restrict S).real B * N ^ C := by
        rw [integral_add (hY.const_mul _) hi, integral_const_mul, integral_indicator_const _ hB,
          smul_eq_mul]
    _ ≤ N ^ (ε / 2) * ∫ t in S, Y t ∂ν + N ^ (-c) := by
        gcongr
        refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq ?_
        rw [← Real.rpow_add hN']
        ring_nf
    _ ≤ N ^ (ε / 2) * (N ^ (ε / 2) * ∫ t in S, Y t ∂ν) := by
        have h4 : 0 ≤ ∫ t in S, Y t ∂ν := (by positivity : 0 ≤ N ^ (-c)).trans hYc
        nlinarith [mul_nonneg (by linarith : 0 ≤ N ^ (ε / 2) - 2) h4,
          mul_nonneg (mul_nonneg (by linarith : 0 ≤ N ^ (ε / 2) - 2) h4)
            (by linarith : 0 ≤ N ^ (ε / 2))]
    _ = N ^ ε * ∫ t in S, Y t ∂ν := by rw [← mul_assoc, ← Real.rpow_add hN', add_halves]

/-- **Domination of integrals over a parameter.** Let `X i t ≺ Y i t`, uniformly in `i` and in
`t ∈ S i`, with `0 ≤ X ≤ N ^ C` on `S i`, `ν i (S i) ≤ N ^ C` and `∫ Y ≥ N ^ (-c)` over `S i` for
all indices of large size. Then the integrals over `S i` satisfy the same domination. -/
@[blueprint "lem:stoch-dominated-parameter-integral"
  (title := /-- Integrals over a parameter -/)
  (statement := /-- For $i\in I$ let $\nu_i$ be a measure on a measurable space $T_i$ and $S_i\subseteq T_i$ measurable. Let $X_{i,t}\ge0$ be random variables, jointly measurable in $(t,\omega)$, and let $Y_i\ge0$ be integrable on $S_i$. Suppose that $X_{i,t}\prec Y_i(t)$ uniformly in $i$ and $t\in S_i$, \cref{def:stoch-dominated}, and that for all indices of large size $\nu_i(S_i)\le N_i^C$, $X_{i,t}\le N_i^C$ for $t\in S_i$ and $\int_{S_i}Y_i\,d\nu_i\ge N_i^{-c}$. Then $\int_{S_i}X_{i,t}\,\nu_i(dt)\prec\int_{S_i}Y_i\,d\nu_i$. -/)
  (proof := /-- For $\varepsilon,D>0$ let $B$ be the set of $(t,\omega)$ with $X_{i,t}>N^{\varepsilon/2}Y_i(t)$. By Fubini's theorem the expectation of $\nu_i\{t\in S_i:(t,\omega)\in B\}$ is at most $N^{C-D'}$ for every $D'$, so by Markov's inequality this measure is at most $N^{-c-C}$ with probability at least $1-N^{-D}$. Then $\int X\le N^{\varepsilon/2}\int Y+N^{-c}\le2N^{\varepsilon/2}\int Y$. -/)
  (latexEnv := "lemma")]
theorem setIntegral [∀ i, SFinite (P i)] {C c : ℝ} (hS : ∀ i, MeasurableSet (S i))
    (hX : ∀ i, Measurable (Function.uncurry (X i))) (hYm : ∀ i, Measurable (Y i))
    (hX0 : ∀ i t ω, 0 ≤ X i t ω) (hY0 : ∀ i t, 0 ≤ Y i t)
    (hYi : ∀ i, IntegrableOn (Y i) (S i) (ν i))
    (hν : ∀ᶠ i in comap size atTop, ν i (S i) ≤ ENNReal.ofReal ((size i : ℝ) ^ C))
    (hXC : ∀ᶠ i in comap size atTop, ∀ t ∈ S i, ∀ ω, X i t ω ≤ (size i : ℝ) ^ C)
    (hYc : ∀ᶠ i in comap size atTop, (size i : ℝ) ^ (-c) ≤ ∫ t in S i, Y i t ∂ν i)
    (h : StochDominated (fun q : Σ i, S i ↦ P q.1) (fun q ↦ size q.1) (fun q ↦ X q.1 q.2)
      fun q _ ↦ Y q.1 q.2) :
    StochDominated P size (fun i ω ↦ ∫ t in S i, X i t ω ∂ν i)
      fun i _ ↦ ∫ t in S i, Y i t ∂ν i := by
  intro ε hε
  rw [overwhelminglyLikely_iff_eventually]
  intro D hD
  set D' := D + |c| + 2 * |C|
  obtain ⟨N₀, hN₀⟩ := h _ (half_pos hε) D' (by positivity)
  filter_upwards [hν, hXC, hYc, eventually_le_size size 1, eventually_le_size size N₀,
    eventually_const_le_rpow size 2 (half_pos hε)] with i hν hXC hYc hN hN0 h2
  have hN' : (0 : ℝ) < size i := by linarith
  set N : ℝ := (size i : ℝ)
  have : IsFiniteMeasure ((ν i).restrict (S i)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hν.trans_lt ENNReal.ofReal_lt_top⟩
  let A : Set (T i × Ω i) := {p | N ^ (ε / 2) * Y i p.1 < X i p.1 p.2}
  have hA : MeasurableSet A :=
    measurableSet_lt (((hYm i).comp measurable_fst).const_mul _) (hX i)
  have h1 := measure_le_measure_le (P := P i) (ν := (ν i).restrict (S i)) hA
    (a := ENNReal.ofReal (N ^ (-D'))) (M := ENNReal.ofReal (N ^ C))
    (b := ENNReal.ofReal (N ^ (-(c + C)))) (by
      filter_upwards [ae_restrict_mem (hS i)] with t ht
      refine (measure_mono fun ω hω ↦ ?_).trans (hN₀ ⟨i, t, ht⟩ (Nat.cast_le.1 hN0))
      simpa [A] using hω) (by rwa [Measure.restrict_apply_univ])
    (by simpa using Real.rpow_pos_of_pos hN' _) ENNReal.ofReal_ne_top
  refine (measure_mono fun ω hω ↦ ?_).trans (h1.trans ?_)
  · by_contra hlt
    simp only [mem_ofPred_eq, not_le] at hlt
    exact hω (setIntegral_le_of_measure_lt hN ((hX i).comp measurable_prodMk_right)
      (fun t ↦ hX0 i t ω) (hY0 i) (hYi i) (hYm i) (hS i) (fun t ht ↦ hXC t ht ω) hYc h2 hlt)
  · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_add hN', ← Real.rpow_sub hN']
    refine Real.rpow_le_rpow_of_exponent_le hN ?_
    simp only [D']
    linarith [le_abs_self c, le_abs_self C]

end ProbabilityTheory.StochDominated

end

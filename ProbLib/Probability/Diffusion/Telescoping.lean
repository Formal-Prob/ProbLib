/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Diffusion.OneStep

import Architect
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Adding up small time steps

Two elementary statements about sums of increments up to the first time at which a condition fails,
and their consequence for diffusions with additive noise: if a non-negative function `V` has
generator at most `B`, then `V (X t)` exceeds a level `u` before time `T` with probability at most
`(𝔼 V (X 0) + B T) / u`.

## Main statements

* `MeasureTheory.mul_measureReal_exists_lt_le`: a maximal inequality for sequences.
* `MeasureTheory.abs_setIntegral_sub_le_of_steps`: sums of increments on a decreasing sequence of
  events.
* `ProbabilityTheory.measureReal_exists_lt_le_of_generator_le`: the maximal inequality for
  diffusions.

## Tags

maximal inequality, Lyapunov function, supermartingale
-/

public section

open Filter Set Topology
open scoped NNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {Z : ℕ → Ω → ℝ}

/-- Splitting an event according to the size of a function. -/
@[blueprint "lem:markov-split"
  (title := /-- Splitting an event at a level -/)
  (statement := /-- For an integrable $Z$, an event $A$ and $u\in\mathbb R$, $u\,\mathbb P(A,Z>u)+\mathbb E[Z;A,Z\le u]\le\mathbb E[Z;A]$. -/)
  (proof := /-- On $\{Z>u\}$ replace $Z$ by $u$. -/)
  (latexEnv := "lemma")]
private theorem mul_measureReal_add_setIntegral_le {Y : Ω → ℝ} (hY : Integrable Y P)
    (hm : Measurable Y) {A : Set Ω} (hA : MeasurableSet A) (u : ℝ) :
    u * P.real (A ∩ {ω | u < Y ω}) + ∫ ω in A \ {ω | u < Y ω}, Y ω ∂P ≤ ∫ ω in A, Y ω ∂P := by
  have hS : MeasurableSet {ω | u < Y ω} := measurableSet_lt measurable_const hm
  rw [← integral_inter_add_sdiff hS (hY.integrableOn (s := A))]
  refine add_le_add ?_ le_rfl
  have h : ∫ _ω in A ∩ {ω | u < Y ω}, u ∂P ≤ ∫ ω in A ∩ {ω | u < Y ω}, Y ω ∂P :=
    setIntegral_mono_on integrableOn_const hY.integrableOn (hA.inter hS) fun ω hω ↦ hω.2.le
  rwa [setIntegral_const, smul_eq_mul, mul_comm] at h

/-- **A maximal inequality for sequences.** The increments only have to be controlled as long as the
level `u` has not been exceeded. -/
@[blueprint "lem:discrete-maximal"
  (title := /-- A maximal inequality for sequences -/)
  (statement := /-- Let $Z_0,\dots,Z_m\ge0$ be integrable, $u\ge0$, and suppose that $\mathbb E[Z_{k+1}-Z_k;\,Z_0,\dots,Z_k\le u]\le\rho$ for $k<m$. Then $u\,\mathbb P(\max_{k\le m}Z_k>u)\le\mathbb EZ_0+m\rho$. -/)
  (proof := /-- Let $A_k=\{Z_0,\dots,Z_k\le u\}$. By induction on $k$ and \cref{lem:markov-split}, $u\,\mathbb P(A_k^c)+\mathbb E[Z_k;A_k]\le\mathbb EZ_0+k\rho$. -/)
  (latexEnv := "lemma")]
theorem mul_measureReal_exists_lt_le (hm : ∀ k, Measurable (Z k)) (hi : ∀ k, Integrable (Z k) P)
    (h0 : ∀ k ω, 0 ≤ Z k ω) {u ρ : ℝ} (m : ℕ)
    (h : ∀ k < m, ∫ ω in {ω | ∀ j ≤ k, Z j ω ≤ u}, (Z (k + 1) ω - Z k ω) ∂P ≤ ρ) :
    u * P.real {ω | ∃ k ≤ m, u < Z k ω} ≤ ∫ ω, Z 0 ω ∂P + m * ρ := by
  set A : ℕ → Set Ω := fun k ↦ {ω | ∀ j ≤ k, Z j ω ≤ u}
  have hA (k : ℕ) : MeasurableSet (A k) := by
    simp only [A, ofPred_forall]
    exact .iInter fun j ↦ .iInter fun _ ↦ measurableSet_le (hm j) measurable_const
  have key : ∀ k ≤ m, u * P.real (A k)ᶜ + ∫ ω in A k, Z k ω ∂P ≤ ∫ ω, Z 0 ω ∂P + k * ρ := by
    intro k
    induction k with
    | zero =>
      intro _
      have h := mul_measureReal_add_setIntegral_le (hi 0) (hm 0) MeasurableSet.univ u
      have e : A 0 = univ \ {ω | u < Z 0 ω} := by ext ω; simp [A]
      have e' : (A 0)ᶜ = univ ∩ {ω | u < Z 0 ω} := by ext ω; simp [A]
      rw [e', e]
      simpa using h
    | succ k ih =>
      intro hk
      have h₁ := ih (by omega)
      have h₂ := h k (by omega)
      rw [integral_sub (hi _).integrableOn (hi _).integrableOn] at h₂
      have h₃ := mul_measureReal_add_setIntegral_le (hi (k + 1)) (hm (k + 1)) (hA k) u
      have e : A (k + 1) = A k \ {ω | u < Z (k + 1) ω} := by
        ext ω
        simp only [A, mem_ofPred_eq, Set.mem_sdiff, not_lt]
        exact ⟨fun h ↦ ⟨fun j hj ↦ h j (by omega), h _ le_rfl⟩, fun h j hj ↦ by
          rcases Nat.le_succ_iff.1 hj with hj | rfl
          exacts [h.1 j hj, h.2]⟩
      have e' : (A (k + 1))ᶜ = (A k)ᶜ ∪ (A k ∩ {ω | u < Z (k + 1) ω}) := by
        rw [e]; ext ω; simp only [mem_compl_iff, Set.mem_sdiff, mem_union, mem_inter_iff]; tauto
      have e'' : P.real (A (k + 1))ᶜ = P.real (A k)ᶜ + P.real (A k ∩ {ω | u < Z (k + 1) ω}) := by
        rw [e']
        exact measureReal_union (disjoint_compl_left.mono_right inter_subset_left)
          ((hA k).inter (measurableSet_lt measurable_const (hm _)))
      rw [e'', e]
      push_cast
      linarith
  have h₁ := key m le_rfl
  have h₂ : 0 ≤ ∫ ω in A m, Z m ω ∂P := integral_nonneg (h0 m)
  have e : {ω | ∃ k ≤ m, u < Z k ω} = (A m)ᶜ := by ext ω; simp [A]
  rw [e]
  linarith

/-- **Sums of increments on a decreasing sequence of events.** -/
@[blueprint "lem:stopped-telescoping"
  (title := /-- Adding up increments until a condition fails -/)
  (statement := /-- Let $|Z_k|\le B$, let $A_0\supseteq A_1\supseteq\cdots$ be events and suppose $|\mathbb E[Z_{k+1}-Z_k;A_k]|\le\rho$ for $k<m$. Then $|\mathbb E[Z_m;A_0]-\mathbb E[Z_0;A_0]|\le m\rho+2B\,\mathbb P(A_0\setminus A_m)$. -/)
  (proof := /-- By induction, $|\mathbb E[Z_k;A_k]-\mathbb E[Z_0;A_0]|\le k\rho+B\,\mathbb P(A_0\setminus A_k)$. Finally replace $A_m$ by $A_0$. -/)
  (latexEnv := "lemma")]
theorem abs_setIntegral_sub_le_of_steps (hm : ∀ k, Measurable (Z k)) {B : ℝ}
    (hB : ∀ k ω, |Z k ω| ≤ B) {A : ℕ → Set Ω} (hA : ∀ k, MeasurableSet (A k)) (hA' : Antitone A)
    {ρ : ℝ} (m : ℕ) (h : ∀ k < m, |∫ ω in A k, (Z (k + 1) ω - Z k ω) ∂P| ≤ ρ) :
    |∫ ω in A 0, Z m ω ∂P - ∫ ω in A 0, Z 0 ω ∂P| ≤ m * ρ + 2 * B * P.real (A 0 \ A m) := by
  have hi (k : ℕ) : Integrable (Z k) P :=
    .of_bound (hm k).aestronglyMeasurable B (ae_of_all _ (hB k))
  -- replacing an event by a smaller one
  have hr (k : ℕ) {S T : Set Ω} (hS : MeasurableSet S) (hST : S ⊆ T) :
      |∫ ω in T, Z k ω ∂P - ∫ ω in S, Z k ω ∂P| ≤ B * P.real (T \ S) := by
    rw [← setIntegral_sdiff hS (hi k).integrableOn hST, ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (f := Z k) (C := B) (measure_lt_top _ _)
      fun ω _ ↦ hB k ω
  have hd {S T : Set Ω} (hS : MeasurableSet S) (hST : S ⊆ T) :
      P.real (T \ S) = P.real T - P.real S := measureReal_sdiff hST hS
  have key : ∀ k ≤ m, |∫ ω in A k, Z k ω ∂P - ∫ ω in A 0, Z 0 ω ∂P| ≤
      k * ρ + B * P.real (A 0 \ A k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h₁ := ih (by omega)
      have h₂ := h k (by omega)
      rw [integral_sub (hi _).integrableOn (hi _).integrableOn] at h₂
      have h₃ := hr (k + 1) (hA (k + 1)) (hA' k.le_succ)
      rw [hd (hA _) (hA' (Nat.zero_le _))] at h₁ ⊢
      rw [hd (hA _) (hA' k.le_succ)] at h₃
      push_cast
      rw [abs_le] at *
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
  have h₁ := key m le_rfl
  have h₂ := hr m (hA m) (hA' (Nat.zero_le m))
  rw [abs_le] at *
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {W X : ℝ≥0 → Ω → ι → ℝ}
  {b : (ι → ℝ) → ι → ℝ} {K : ℝ≥0} {M c C B : ℝ} {V : (ι → ℝ) → ℝ}
  {V₁ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] ℝ} {V₂ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ}

/-- The maximal inequality along the grid of mesh `T / 2 ^ m`. -/
@[blueprint "lem:grid-maximal"
  (title := /-- The maximal inequality on a grid -/)
  (statement := /-- Let $X_t=X_0+cW_t+\int_0^tb(X_s)\,ds$ be adapted with continuous paths, where $b$ is bounded and Lipschitz and $W$ is a Brownian motion, \cref{def:adapted-brownian}. Let $V\ge0$ have a uniform Taylor expansion, \cref{def:taylor-bound}, $\mathbb EV(X_0)<\infty$, and let its generator, \cref{def:additive-generator}, be at most $B$, where $B\ge0$. For every $T$ there is $D$ such that $u\,\mathbb P(\exists k\le2^m:V(X_{kT2^{-m}})>u)\le\mathbb EV(X_0)+BT+DT\sqrt{T2^{-m}}$ whenever $T2^{-m}\le1$. -/)
  (proof := /-- \cref{lem:discrete-maximal}, where the increments are bounded by \cref{thm:additive-noise-one-step}. -/)
  (latexEnv := "lemma")]
private theorem exists_mul_measureReal_grid_le (hb : LipschitzWith K b) (hM : ∀ x, ‖b x‖ ≤ M)
    (hW : IsAdaptedBrownian W ℱ P) (hXc : ∀ ω, Continuous (X · ω))
    (hXm : ∀ t, Measurable[ℱ t] (X t))
    (hX : ∀ ω t, X t ω = X 0 ω + c • W t ω + ∫ s in (0 : ℝ)..t, b (X s.toNNReal ω))
    (hV : HasTaylorBound V V₁ V₂ C) (h0 : ∀ x, 0 ≤ V x) (hi : Integrable (fun ω ↦ V (X 0 ω)) P)
    (hB0 : 0 ≤ B) (hB : ∀ x, additiveGenerator b c V₁ V₂ x ≤ B) (u : ℝ) (T : ℝ≥0) :
    ∃ D : ℝ, ∀ m : ℕ, T / 2 ^ m ≤ 1 →
      u * P.real {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧ u < V (X (k * (T / 2 ^ m)) ω)} ≤
        ∫ ω, V (X 0 ω) ∂P + B * T + D * T * √(T / 2 ^ m) := by
  obtain ⟨D, -, hD⟩ := exists_abs_setIntegral_sub_le hb hM c C
  refine ⟨D, fun m hm ↦ ?_⟩
  set h : ℝ≥0 := T / 2 ^ m
  have hh : ((2 ^ m : ℕ) : ℝ) * h = T := by
    have : ((2 : ℝ) ^ m) ≠ 0 := by positivity
    simp only [h, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  have hs (k : ℕ) : ((k + 1 : ℕ) : ℝ≥0) * h = k * h + h := by push_cast; ring
  have hZm (s : ℝ≥0) : Measurable[ℱ s] fun ω ↦ V (X s ω) := hV.continuous.measurable.comp (hXm s)
  have hstep (k : ℕ) := hD hW hXc hXm hX hV (k * h) h hm
  have hZi (k : ℕ) : Integrable (fun ω ↦ V (X (k * h) ω)) P := by
    induction k with
    | zero => simpa using hi
    | succ k ih =>
      refine ((hstep k).1.add ih).congr (ae_of_all _ fun ω ↦ ?_)
      simp only [Pi.add_apply, sub_add_cancel, hs]
  have hmain := mul_measureReal_exists_lt_le (P := P) (Z := fun k ω ↦ V (X (k * h) ω)) (u := u)
    (ρ := h * B + D * (h * √h)) (fun k ↦ (hZm _).mono (ℱ.le _) le_rfl) hZi (fun k ω ↦ h0 _) (2 ^ m)
    fun k _ ↦ ?_
  · refine hmain.trans (le_of_eq ?_)
    have e : ((2 ^ m : ℕ) : ℝ) * (h * B + D * (h * √h)) = B * (((2 ^ m : ℕ) : ℝ) * h) +
        D * (((2 ^ m : ℕ) : ℝ) * h) * √h := by ring
    simp only [Nat.cast_zero, zero_mul]
    rw [e, hh, ← add_assoc]
    simp [h]
  · set A : Set Ω := {ω | ∀ j ≤ k, V (X (j * h) ω) ≤ u}
    have hA : MeasurableSet[ℱ (k * h)] A := by
      simp only [A, ofPred_forall]
      refine .iInter fun j ↦ .iInter fun hj ↦ ?_
      have hj' : (j : ℝ≥0) * h ≤ k * h := by gcongr
      have hjm : Measurable[ℱ (k * h)] fun ω ↦ V (X (j * h) ω) := (hZm _).mono (ℱ.mono hj') le_rfl
      exact hjm measurableSet_Iic
    have h₁ := (hstep k).2 A hA
    have h₂ : ∫ ω in A, additiveGenerator b c V₁ V₂ (X (k * h) ω) ∂P ≤ B := by
      by_cases hint : IntegrableOn (fun ω ↦ additiveGenerator b c V₁ V₂ (X (k * h) ω)) A P
      · refine (integral_mono hint (integrable_const B) fun ω ↦ hB _).trans ?_
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_of_le_one_left hB0 measureReal_le_one
      · rw [integral_undef hint]; exact hB0
    have h₃ := mul_le_mul_of_nonneg_left h₂ h.coe_nonneg
    simp only [hs]
    linarith [(abs_le.1 h₁).2]

/-- **The maximal inequality for diffusions with additive noise.** Let `V ≥ 0` be a function with a
uniform Taylor expansion whose generator is at most `B`. Then `V (X t)` exceeds the level `u` before
time `T` with probability at most `(𝔼 V (X 0) + B T) / u`. -/
@[blueprint "thm:diffusion-maximal"
  (title := /-- The maximal inequality for diffusions with additive noise -/)
  (statement := /-- Let $b$ be bounded and Lipschitz, $W$ a Brownian motion for $(\mathcal F_t)$, \cref{def:adapted-brownian}, and $X$ adapted with continuous paths and $X_t=X_0+cW_t+\int_0^tb(X_s)\,ds$. Let $V\ge0$ have a uniform Taylor expansion, \cref{def:taylor-bound}, with $\mathbb EV(X_0)<\infty$, and let its generator, \cref{def:additive-generator}, be at most $B$ everywhere, where $B\ge0$. Then $\mathbb P(\exists t\le T:V(X_t)>u)\le(\mathbb EV(X_0)+BT)/u$ for $u>0$. -/)
  (proof := /-- The events of \cref{lem:grid-maximal} increase with $m$. If $V(X_t)>u$ for some $t\le T$, then by continuity one of them occurs. Let $m\to\infty$. -/)
  (latexEnv := "theorem")]
theorem measureReal_exists_lt_le_of_generator_le (hb : LipschitzWith K b) (hM : ∀ x, ‖b x‖ ≤ M)
    (hW : IsAdaptedBrownian W ℱ P) (hXc : ∀ ω, Continuous (X · ω))
    (hXm : ∀ t, Measurable[ℱ t] (X t))
    (hX : ∀ ω t, X t ω = X 0 ω + c • W t ω + ∫ s in (0 : ℝ)..t, b (X s.toNNReal ω))
    (hV : HasTaylorBound V V₁ V₂ C) (h0 : ∀ x, 0 ≤ V x) (hi : Integrable (fun ω ↦ V (X 0 ω)) P)
    (hB0 : 0 ≤ B) (hB : ∀ x, additiveGenerator b c V₁ V₂ x ≤ B) {u : ℝ} (hu : 0 < u) (T : ℝ≥0) :
    P.real {ω | ∃ t ≤ T, u < V (X t ω)} ≤ (∫ ω, V (X 0 ω) ∂P + B * T) / u := by
  obtain ⟨D, hD⟩ := exists_mul_measureReal_grid_le hb hM hW hXc hXm hX hV h0 hi hB0 hB u T
  set E : ℕ → Set Ω := fun m ↦ {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧ u < V (X (k * (T / 2 ^ m)) ω)}
  have hlim : Tendsto (fun m : ℕ ↦ T / 2 ^ m) atTop (𝓝 0) := by
    have h : (2⁻¹ : ℝ≥0) < 1 := by rw [← NNReal.coe_lt_coe]; norm_num
    simpa [div_eq_mul_inv] using (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h).const_mul T
  have hE : Monotone E := by
    refine monotone_nat_of_le_succ fun m ↦ ?_
    rintro ω ⟨k, hk, h⟩
    refine ⟨2 * k, by rw [pow_succ]; omega, ?_⟩
    have e : ((2 * k : ℕ) : ℝ≥0) * (T / 2 ^ (m + 1)) = k * (T / 2 ^ m) := by
      push_cast; rw [pow_succ]; field_simp
    rwa [e]
  have hsub : {ω | ∃ t ≤ T, u < V (X t ω)} ⊆ ⋃ m, E m := by
    rintro ω ⟨t, ht, h⟩
    have hc : Continuous fun s ↦ V (X s ω) := hV.continuous.comp (hXc ω)
    set k : ℕ → ℕ := fun m ↦ ⌊t / (T / 2 ^ m)⌋₊
    rcases eq_or_ne T 0 with rfl | hT
    · obtain rfl : t = 0 := le_antisymm ht zero_le
      exact mem_iUnion.2 ⟨0, 0, by simp, by simpa using h⟩
    have hp (m : ℕ) : 0 < T / 2 ^ m := by have := pos_iff_ne_zero.2 hT; positivity
    have hk (m : ℕ) : k m * (T / 2 ^ m) ≤ t := by
      have := Nat.floor_le (zero_le (a := t / (T / 2 ^ m)))
      exact (le_div_iff₀ (hp m)).1 this
    have hk' (m : ℕ) : t ≤ k m * (T / 2 ^ m) + T / 2 ^ m := by
      have := (Nat.lt_floor_add_one (t / (T / 2 ^ m))).le
      rw [div_le_iff₀ (hp m)] at this
      simpa [add_mul] using this
    have ht' : Tendsto (fun m ↦ k m * (T / 2 ^ m)) atTop (𝓝 t) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_)
        (NNReal.tendsto_coe.2 hlim))
      have h₁ := NNReal.coe_le_coe.2 (hk m)
      have h₂ := NNReal.coe_le_coe.2 (hk' m)
      rw [NNReal.dist_eq, abs_le]
      rw [NNReal.coe_add] at h₂
      constructor <;> linarith [(T / 2 ^ m).coe_nonneg]
    obtain ⟨m, hm⟩ := (((hc.tendsto t).comp ht').eventually_const_lt h).exists
    refine mem_iUnion.2 ⟨m, k m, ?_, hm⟩
    have : (k m : ℝ≥0) ≤ (2 ^ m : ℕ) := by
      refine le_of_mul_le_mul_right ((hk m).trans (ht.trans (le_of_eq ?_))) (hp m)
      push_cast
      field_simp
    exact_mod_cast this
  have h₁ : Tendsto (fun m ↦ P.real (E m)) atTop (𝓝 (P.real (⋃ m, E m))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hE)
  have h₂ : Tendsto (fun m : ℕ ↦ (∫ ω, V (X 0 ω) ∂P + B * T + D * T * √((T / 2 ^ m : ℝ≥0) : ℝ)) / u)
      atTop (𝓝 ((∫ ω, V (X 0 ω) ∂P + B * T + D * T * √((0 : ℝ≥0) : ℝ)) / u)) :=
    ((((NNReal.continuous_coe.sqrt).tendsto 0).comp hlim).const_mul _ |>.const_add _).div_const u
  have h₃ := le_of_tendsto_of_tendsto h₁ h₂ (by
    filter_upwards [hlim.eventually_le_const one_pos] with m hm
    rw [le_div_iff₀ hu, mul_comm]
    simpa using hD m hm)
  simp only [NNReal.coe_zero, Real.sqrt_zero, mul_zero, add_zero] at h₃
  exact (measureReal_mono hsub).trans h₃

end ProbabilityTheory

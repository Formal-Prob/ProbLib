/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.OuterMeasure.AE
public import ProbLib.Probability.StochasticDomination.Basic

import Architect

/-!
# Stochastic domination on an event

A bound that holds only on an event is stated for the variable multiplied by the indicator of the
event. If the event has overwhelming probability, the indicator can be removed.

## Main statements

* `ProbabilityTheory.StochDominated.indicator`: restriction of a bound to an event.
* `ProbabilityTheory.StochDominated.of_indicator`: removal of the indicator.
* `ProbabilityTheory.StochDominated.congr_ae`: domination depends only on classes modulo null sets.
* `ProbabilityTheory.StochDominated.of_subtype`: splitting the family into two parts.
* `ProbabilityTheory.StochDominated.mono_const`: constants on the right are absorbed.
* `ProbabilityTheory.StochDominated.min_of_const_mul`: domination by a minimum.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.StochDominated

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {size : ι → ℕ} {X X' Y Y' : ∀ i, Ω i → ℝ} {E : ∀ i, Set (Ω i)}

/-- A bound can be restricted to an event. -/
@[blueprint "lem:stoch-dominated-indicator"
  (title := /-- Restriction to an event -/)
  (statement := /-- If $X\prec Y$, \cref{def:stoch-dominated}, then $X\mathbf 1_E\prec Y\mathbf 1_E$ for all events $E_i$. -/)
  (proof := /-- Where $X\le N^\varepsilon Y$ holds, the restricted inequality holds as well. -/)
  (latexEnv := "lemma")]
theorem indicator (h : StochDominated P size X Y) (E : ∀ i, Set (Ω i)) :
    StochDominated P size (fun i ↦ (E i).indicator (X i)) fun i ↦ (E i).indicator (Y i) :=
  fun ε hε ↦ (h ε hε).mono fun i ω hω ↦ by
    by_cases hE : ω ∈ E i
    · simpa [hE] using hω
    · simp [hE]

/-- The indicator of an event of overwhelming probability can be removed. -/
@[blueprint "lem:stoch-dominated-of-indicator"
  (title := /-- Removing an indicator -/)
  (statement := /-- If $X\mathbf 1_E\prec Y$, \cref{def:stoch-dominated}, and the events $E_i$ hold with overwhelming probability, \cref{def:overwhelming}, then $X\prec Y$. -/)
  (proof := /-- $X\le X\mathbf 1_E$ on $E$. Use \cref{lem:stoch-dominated-mono-likely}. -/)
  (latexEnv := "lemma")]
theorem of_indicator (h : StochDominated P size (fun i ↦ (E i).indicator (X i)) Y)
    (hE : OverwhelminglyLikely P size E) : StochDominated P size X Y :=
  h.mono_of_overwhelminglyLikely (hE.mono fun i ω hω ↦ by simp [hω])
    (.of_forall (.of_forall fun i ω ↦ le_refl (Y i ω)))

/-- Domination depends on the variables only up to null sets. -/
@[blueprint "lem:stoch-dominated-ae"
  (title := /-- Almost sure equality -/)
  (statement := /-- If $X\prec Y$, \cref{def:stoch-dominated}, and $X'_i=X_i$ almost surely for every $i$, then $X'\prec Y$. -/)
  (proof := /-- An event of probability one holds with overwhelming probability. -/)
  (latexEnv := "lemma")]
theorem congr_ae (h : StochDominated P size X Y) (hX : ∀ i, X' i =ᵐ[P i] X i) :
    StochDominated P size X' Y := by
  refine h.mono_of_overwhelminglyLikely (fun D _ ↦ ⟨0, fun i _ ↦ ?_⟩)
    (.of_forall (.of_forall fun i ω ↦ le_refl (Y i ω)))
  have h0 : ∀ᵐ ω ∂P i, X' i ω ≤ X i ω := (hX i).mono fun ω hω ↦ hω.le
  exact (ae_iff.1 h0).le.trans zero_le

/-- Constants on the right-hand side are absorbed. -/
@[blueprint "lem:stoch-dominated-mono-const"
  (title := /-- Constants on the right -/)
  (statement := /-- If $X\prec Y$, \cref{def:stoch-dominated}, and $Y\le cY'$ with $c\ge0$ and $Y'\ge0$, then $X\prec Y'$. -/)
  (proof := /-- $cY'\prec Y'$ by \cref{lem:stoch-dominated-const-mul}. Use transitivity. -/)
  (latexEnv := "lemma")]
theorem mono_const (h : StochDominated P size X Y) {c : ℝ} (hc : 0 ≤ c)
    (hY' : ∀ i ω, 0 ≤ Y' i ω) (hY : ∀ i ω, Y i ω ≤ c * Y' i ω) : StochDominated P size X Y' :=
  (h.mono (fun _ _ ↦ le_rfl) hY).trans ((refl hY').const_mul hY' hc)

/-- Two bounds give the bound by their minimum, also if the second one has a constant. -/
@[blueprint "lem:stoch-dominated-min"
  (title := /-- Domination by a minimum -/)
  (statement := /-- Let $c\ge0$ and $Z\ge0$. If $X\prec Y$ and $X\prec cZ$, \cref{def:stoch-dominated}, then $X\prec\min\{Y,Z\}$. -/)
  (proof := /-- Absorb the constant, \cref{lem:stoch-dominated-mono-const}, and intersect the two events, \cref{lem:overwhelming-inter}. -/)
  (latexEnv := "lemma")]
theorem min_of_const_mul (h : StochDominated P size X Y) {c : ℝ}
    (h' : StochDominated P size X fun i ω ↦ c * Y' i ω) (hc : 0 ≤ c) (hY' : ∀ i ω, 0 ≤ Y' i ω) :
    StochDominated P size X fun i ω ↦ min (Y i ω) (Y' i ω) := by
  have h3 := h'.mono_const hc hY' fun i ω ↦ le_rfl
  refine fun ε hε ↦ ((h ε hε).inter (h3 ε hε)).mono fun i ω ⟨h4, h5⟩ ↦ ?_
  simp only [Set.mem_ofPred_eq] at h4 h5 ⊢
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min h4 h5

/-- An event is overwhelmingly likely over a family if it is over two complementary parts of the family. -/
@[blueprint "lem:overwhelming-split"
  (title := /-- Splitting the family for events -/)
  (statement := /-- Let $I=I_1\sqcup I_2$. If the events $A_i$ hold with overwhelming probability, \cref{def:overwhelming}, over $I_1$ and over $I_2$, then they do over $I$. -/)
  (proof := /-- Take the larger of the two thresholds. -/)
  (latexEnv := "lemma")]
theorem _root_.ProbabilityTheory.OverwhelminglyLikely.of_subtype {A : ∀ i, Set (Ω i)} (p : ι → Prop)
    (h₁ : OverwhelminglyLikely (fun i : {i // p i} ↦ P i) (fun i ↦ size i) fun i ↦ A i)
    (h₂ : OverwhelminglyLikely (fun i : {i // ¬p i} ↦ P i) (fun i ↦ size i) fun i ↦ A i) :
    OverwhelminglyLikely P size A := by
  intro D hD
  obtain ⟨N₁, h₁⟩ := h₁ D hD
  obtain ⟨N₂, h₂⟩ := h₂ D hD
  refine ⟨N₁ ⊔ N₂, fun i hi ↦ ?_⟩
  by_cases hp : p i
  · exact h₁ ⟨i, hp⟩ (le_sup_left.trans hi)
  · exact h₂ ⟨i, hp⟩ (le_sup_right.trans hi)

/-- Domination over a family can be proved separately on two complementary parts of the family. -/
@[blueprint "lem:stoch-dominated-split"
  (title := /-- Splitting the family -/)
  (statement := /-- Let $I=I_1\sqcup I_2$. If $X\prec Y$, \cref{def:stoch-dominated}, holds over $I_1$ and over $I_2$, then it holds over $I$. -/)
  (proof := /-- Apply \cref{lem:overwhelming-split} to the events $X_i\le N_i^\varepsilon Y_i$. -/)
  (latexEnv := "lemma")]
theorem of_subtype (p : ι → Prop)
    (h₁ : StochDominated (fun i : {i // p i} ↦ P i) (fun i ↦ size i) (fun i ↦ X i) fun i ↦ Y i)
    (h₂ : StochDominated (fun i : {i // ¬p i} ↦ P i) (fun i ↦ size i) (fun i ↦ X i) fun i ↦ Y i) :
    StochDominated P size X Y :=
  fun ε hε ↦ .of_subtype p (h₁ ε hε) (h₂ ε hε)

end ProbabilityTheory.StochDominated

end

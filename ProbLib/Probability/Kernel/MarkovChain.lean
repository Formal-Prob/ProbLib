/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import Architect

/-!
# The joint law of a Markov chain at finitely many times

Let `X 0, …, X k` be adapted to a filtration `ℱ` and let `κ j` be Markov kernels. The Markov
property in the form that is used here says that for every event `A` of the past of `j` the law of
`X (j + 1)` on `A` is the law of `X j` on `A` followed by the kernel `κ j`,

  `(P.restrict A).map (X (j + 1)) = ((P.restrict A).map (X j)).bind (κ j)`.

The initial law and the kernels determine the joint law of `X 0, …, X k`. The state space may depend
on the time.

## Main statements

* `ProbabilityTheory.hasCondDistrib_of_forall_restrict_map_eq_bind`: the conditional distribution of
  the next value given a variable of the past.
* `ProbabilityTheory.map_eq_of_forall_restrict_map_eq_bind`: two Markov chains with the same initial
  law and the same kernels have the same joint law, also if they are defined on different spaces.
* `ProbabilityTheory.Indep.map_restrict_prodMk`: the joint law of a variable of the past and an
  independent variable on an event of the past.

## Tags

Markov chain, transition kernel, finite-dimensional distributions
-/

public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {Ω Ω' E F G : Type*} {𝒢 mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  [MeasurableSpace E] [MeasurableSpace F] [MeasurableSpace G] {P : Measure Ω} {P' : Measure Ω'}
  [IsFiniteMeasure P] [IsFiniteMeasure P']

/-- **The conditional distribution of the next value given the past.** If the law of `Z` on every
event of the past is given by the kernel `κ` at the variable `g V` of the past, then the conditional
distribution of `Z` given `V` is `κ (g ·)`. In other words the pair `(V, Z)` has the law
`P.map V ⊗ₘ κ (g ·)`. -/
@[blueprint "lem:markov-past-next"
  (title := /-- The conditional distribution of the next value -/)
  (statement := /-- Let $V$ be measurable for a $\sigma$-algebra $\mathcal G$, and let $\kappa$ be a Markov kernel such that $\mathbb P(Z\in\cdot,A)=\mathbb E[\kappa(g(V),\cdot);A]$ for all $A\in\mathcal G$. Then $\kappa(g(\cdot),\cdot)$ is the conditional distribution of $Z$ given $V$: the pair $(V,Z)$ has the law $\mathbb P(V\in dv)\,\kappa(g(v),dz)$. -/)
  (proof := /-- Compare the measures of products of sets. -/)
  (latexEnv := "lemma")]
theorem hasCondDistrib_of_forall_restrict_map_eq_bind (h𝒢 : 𝒢 ≤ mΩ) {V : Ω → F}
    (hV : Measurable[𝒢] V) {Z : Ω → E} (hZ : Measurable Z) {g : F → G} (hg : Measurable g)
    {κ : Kernel G E} [IsMarkovKernel κ]
    (h : ∀ A, MeasurableSet[𝒢] A →
      (P.restrict A).map Z = ((P.restrict A).map fun ω ↦ g (V ω)).bind κ) :
    HasCondDistrib Z V (κ.comap g hg) P := by
  have hV' : Measurable V := hV.mono h𝒢 le_rfl
  refine ⟨(hV'.prodMk hZ).aemeasurable, Measure.ext_prod fun {s t} hs ht ↦ ?_⟩
  have h₁ := congrArg (fun μ : Measure E ↦ μ t) (h (V ⁻¹' s) (hV hs))
  rw [Measure.map_apply hZ ht, Measure.restrict_apply (hZ ht),
    Measure.bind_apply ht κ.aemeasurable,
    lintegral_map (g := fun ω ↦ g (V ω)) (κ.measurable_coe ht) (hg.comp hV')] at h₁
  rw [Measure.map_apply (hV'.prodMk hZ) (hs.prod ht), Measure.compProd_apply_prod hs ht,
    setLIntegral_map hs ((κ.comap g hg).measurable_coe ht) hV']
  simp only [Kernel.comap_apply]
  rw [← h₁, inter_comm]
  rfl

/-- One step of the recursion for the joint law. -/
@[blueprint "lem:markov-chain-step"
  (title := /-- One step of the recursion -/)
  (statement := /-- Let $X_0,\dots,X_{k+1}$ be adapted to $(\mathcal F_i)$, and let $\mathbb P(X_{k+1}\in\cdot,A)=\mathbb E[\kappa(X_k,\cdot);A]$ for $A\in\mathcal F_k$. The law of $(X_0,\dots,X_{k+1})$ is $\mu(dx_0,\dots,dx_k)\,\kappa(x_k,dx_{k+1})$, where $\mu$ is the law of $(X_0,\dots,X_k)$. -/)
  (proof := /-- \cref{lem:markov-past-next} for $V=(X_0,\dots,X_k)$. -/)
  (latexEnv := "lemma")]
private theorem map_eq_map_snoc {k : ℕ} {E : Fin (k + 2) → Type*} [∀ i, MeasurableSpace (E i)]
    {ℱ : Filtration (Fin (k + 2)) mΩ} {X : ∀ i, Ω → E i} (hX : ∀ i, Measurable[ℱ i] (X i))
    {κ : Kernel (E (Fin.last k).castSucc) (E (Fin.last k).succ)} [IsMarkovKernel κ]
    (h : ∀ A, MeasurableSet[ℱ (Fin.last k).castSucc] A → (P.restrict A).map (X (Fin.last k).succ) =
      ((P.restrict A).map (X (Fin.last k).castSucc)).bind κ) :
    P.map (fun ω i ↦ X i ω) = ((P.map fun ω (i : Fin (k + 1)) ↦ X i.castSucc ω) ⊗ₘ
      κ.comap (fun v ↦ v (Fin.last k)) (measurable_pi_apply _)).map
        fun p ↦ Fin.snoc (α := E) p.1 p.2 := by
  have hV : Measurable[ℱ (Fin.last k).castSucc] fun ω (i : Fin (k + 1)) ↦ X i.castSucc ω :=
    @measurable_pi_iff _ _ _ (ℱ _) _ _ |>.2 fun i ↦
      (hX _).mono (ℱ.mono (Fin.castSucc_le_castSucc_iff.2 i.le_last)) le_rfl
  have hZ : Measurable (X (Fin.last k).succ) := (hX _).mono (ℱ.le _) le_rfl
  have hs : Measurable fun p : (∀ i : Fin (k + 1), E i.castSucc) × E (Fin.last k).succ ↦
      Fin.snoc (α := E) p.1 p.2 := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact measurable_snd
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply i).comp measurable_fst
  rw [← (hasCondDistrib_of_forall_restrict_map_eq_bind (ℱ.le _) hV hZ
    (measurable_pi_apply (Fin.last k)) h).map_eq,
    Measure.map_map hs ((hV.mono (ℱ.le _) le_rfl).prodMk hZ)]
  congr 1
  ext ω i
  induction i using Fin.lastCases with
  | last => simp only [Function.comp_apply, Fin.snoc_last]; rfl
  | cast i => simp only [Function.comp_apply, Fin.snoc_castSucc]

/-- **The initial law and the transition kernels determine the joint law of a Markov chain.** The
two chains may be defined on different spaces. The state spaces and the kernels may depend on the
time. -/
@[blueprint "thm:markov-chain-law"
  (title := /-- The joint law of a Markov chain -/)
  (statement := /-- Let $E_0,\dots,E_k$ be measurable spaces and $\kappa_j$, $j<k$, Markov kernels from $E_j$ to $E_{j+1}$. Let $X_i$, $0\le i\le k$, be random variables in $E_i$, adapted to $(\mathcal F_i)$, with $\mathbb P(X_{j+1}\in\cdot,A)=\mathbb E[\kappa_j(X_j,\cdot);A]$ for all $j<k$ and $A\in\mathcal F_j$, and let $Y_0,\dots,Y_k$ have the same property for a filtration $(\mathcal G_i)$. If $X_0$ and $Y_0$ have the same law, then $(X_0,\dots,X_k)$ and $(Y_0,\dots,Y_k)$ have the same law. -/)
  (proof := /-- Induction on $k$ with \cref{lem:markov-chain-step}. -/)
  (latexEnv := "theorem")]
theorem map_eq_of_forall_restrict_map_eq_bind {k : ℕ} {E : Fin (k + 1) → Type*}
    [∀ i, MeasurableSpace (E i)] {κ : ∀ j : Fin k, Kernel (E j.castSucc) (E j.succ)}
    [∀ j, IsMarkovKernel (κ j)] {ℱ : Filtration (Fin (k + 1)) mΩ}
    {ℋ : Filtration (Fin (k + 1)) mΩ'} {X : ∀ i, Ω → E i} {Y : ∀ i, Ω' → E i}
    (hX : ∀ i, Measurable[ℱ i] (X i)) (hY : ∀ i, Measurable[ℋ i] (Y i))
    (h0 : P.map (X 0) = P'.map (Y 0))
    (hXκ : ∀ (j : Fin k) (A : Set Ω), MeasurableSet[ℱ j.castSucc] A →
      (P.restrict A).map (X j.succ) = ((P.restrict A).map (X j.castSucc)).bind (κ j))
    (hYκ : ∀ (j : Fin k) (A : Set Ω'), MeasurableSet[ℋ j.castSucc] A →
      (P'.restrict A).map (Y j.succ) = ((P'.restrict A).map (Y j.castSucc)).bind (κ j)) :
    P.map (fun ω i ↦ X i ω) = P'.map fun ω i ↦ Y i ω := by
  induction k with
  | zero =>
    have hX' : Measurable fun ω i ↦ X i ω := measurable_pi_iff.2 fun i ↦ (hX i).mono (ℱ.le i) le_rfl
    have hY' : Measurable fun ω i ↦ Y i ω := measurable_pi_iff.2 fun i ↦ (hY i).mono (ℋ.le i) le_rfl
    let _ : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    refine (MeasurableEquiv.piUnique E).map_measurableEquiv_injective ?_
    rw [Measure.map_map (MeasurableEquiv.measurable _) hX',
      Measure.map_map (MeasurableEquiv.measurable _) hY']
    exact h0
  | succ k ih =>
    let ℱ' : Filtration (Fin (k + 1)) mΩ := ⟨fun i ↦ ℱ i.castSucc,
      fun i j hij ↦ ℱ.mono (Fin.castSucc_le_castSucc_iff.2 hij), fun i ↦ ℱ.le _⟩
    let ℋ' : Filtration (Fin (k + 1)) mΩ' := ⟨fun i ↦ ℋ i.castSucc,
      fun i j hij ↦ ℋ.mono (Fin.castSucc_le_castSucc_iff.2 hij), fun i ↦ ℋ.le _⟩
    let κ' (j : Fin k) : Kernel (E j.castSucc.castSucc) (E j.succ.castSucc) := κ j.castSucc
    have hκ' (j : Fin k) : IsMarkovKernel (κ' j) :=
      inferInstanceAs (IsMarkovKernel (κ j.castSucc))
    have h := ih (E := fun i ↦ E i.castSucc) (κ := κ') (ℱ := ℱ') (ℋ := ℋ')
      (X := fun i ↦ X i.castSucc) (Y := fun i ↦ Y i.castSucc) (fun i ↦ hX _) (fun i ↦ hY _) h0
      (fun j ↦ hXκ j.castSucc) fun j ↦ hYκ j.castSucc
    rw [map_eq_map_snoc hX (hXκ (Fin.last k)), map_eq_map_snoc hY (hYκ (Fin.last k)), h]

/-- The joint law of a variable of the past and an independent variable on an event of the past. -/
@[blueprint "lem:independent-of-past"
  (title := /-- Independence of the past on an event -/)
  (statement := /-- Let $H$ be measurable for a $\sigma$-algebra $\mathcal G$, let $Z$ be independent of $\mathcal G$, and $A\in\mathcal G$. Then $\mathbb P((H,Z)\in\cdot,A)$ is the product of $\mathbb P(H\in\cdot,A)$ and the law of $Z$. -/)
  (proof := /-- Compare the measures of products of sets. -/)
  (latexEnv := "lemma")]
theorem Indep.map_restrict_prodMk (h𝒢 : 𝒢 ≤ mΩ) {H : Ω → F}
    (hH : Measurable[𝒢] H) {Z : Ω → E} (hZ : Measurable Z)
    (hind : Indep 𝒢 (MeasurableSpace.comap Z inferInstance) P) {A : Set Ω}
    (hA : MeasurableSet[𝒢] A) :
    (P.restrict A).map (fun ω ↦ (H ω, Z ω)) = ((P.restrict A).map H).prod (P.map Z) := by
  have hH' : Measurable H := hH.mono h𝒢 le_rfl
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply (hH'.prodMk hZ) (hs.prod ht),
    Measure.restrict_apply ((hH'.prodMk hZ) (hs.prod ht)), Measure.map_apply hH' hs,
    Measure.restrict_apply (hH' hs), Measure.map_apply hZ ht]
  refine Eq.trans ?_ ((Indep_iff _ _ _).1 hind _ _ ((hH hs).inter hA) ⟨t, ht, rfl⟩)
  congr 1
  ext ω
  simp only [mem_inter_iff, mem_preimage, mem_prod]
  tauto

end ProbabilityTheory

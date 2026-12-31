/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic

import Architect
import Mathlib.Probability.Independence.InfinitePi

/-!
# Grouping independent random variables

If a family of independent random variables is split into groups, the groups are independent of each
other. Mathlib's `ProbabilityTheory.iIndepFun_uncurry` is a converse.

## Main statements

* `ProbabilityTheory.iIndepFun.curry` groups independent variables.
* `ProbabilityTheory.indepFun_of_forall_indepFun` separates the two components of independent pairs.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- If the random variables `X i j`, indexed by all pairs, are independent, then so are the groups
`(X i j)_j`. -/
@[blueprint "lem:independent-groups"
  (title := /-- Independent groups -/)
  (statement := /-- Let $(X_{ij})_{i\in I,\,j\in J_i}$ be an independent family of random variables. Then the random variables $(X_{ij})_{j\in J_i}$, $i\in I$, are independent. -/)
  (proof := /-- The law of the whole family is a product measure, and it stays a product when the factors are grouped. -/)
  (latexEnv := "lemma")]
theorem iIndepFun.curry {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {κ : ι → Type*}
    {𝓧 : (i : ι) → κ i → Type*} [∀ i j, MeasurableSpace (𝓧 i j)]
    {X : (i : ι) → (j : κ i) → Ω → 𝓧 i j}
    (hm : ∀ i j, Measurable (X i j)) (h : iIndepFun (fun (p : (i : ι) × κ i) ω ↦ X p.1 p.2 ω) P) :
    iIndepFun (fun i ω ↦ (X i · ω)) P := by
  have := h.isProbabilityMeasure
  have hp (i j) : IsProbabilityMeasure (P.map (X i j)) :=
    (Measure.isProbabilityMeasure_map_iff (hm i j).aemeasurable).2 this
  have h2 (i : ι) : iIndepFun (X i) P := h.precomp (g := fun j ↦ ⟨i, j⟩) sigma_mk_injective
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun i ↦ measurable_pi_iff.2 (hm i)]
  simp_rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (hm _)).1 (h2 _)]
  rw [← Measure.infinitePi_map_piCurry fun i j ↦ P.map (X i j),
    ← (iIndepFun_iff_map_fun_eq_infinitePi_map fun p : (i : ι) × κ i ↦ hm p.1 p.2).1 h,
    Measure.map_map (MeasurableEquiv.measurable _) (measurable_pi_iff.2 fun p ↦ hm p.1 p.2)]
  rfl

/-- Independence of two families from independence in every coordinate. -/
@[blueprint "lem:independent-pairs"
  (title := /-- Independence of two families -/)
  (statement := /-- Let $(U_i,V_i)$, $i\in I$, be independent pairs of measurable random variables, $I$ finite, such that $U_i$ and $V_i$ are independent for every $i$. Then $(U_i)_i$ and $(V_i)_i$ are independent. -/)
  (proof := /-- Factor each pair law and regroup the factors in the product of the pair laws. -/)
  (latexEnv := "lemma")]
theorem indepFun_of_forall_indepFun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Finite ι] [IsProbabilityMeasure P] {α γ : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] {U : ι → Ω → α} {V : ι → Ω → γ}
    (hU : ∀ i, Measurable (U i)) (hV : ∀ i, Measurable (V i))
    (h : iIndepFun (fun i ω ↦ (U i ω, V i ω)) P) (h' : ∀ i, IndepFun (U i) (V i) P) :
    IndepFun (fun ω i ↦ U i ω) (fun ω i ↦ V i ω) P := by
  have := Fintype.ofFinite ι
  have hUm : Measurable fun ω i ↦ U i ω := measurable_pi_iff.2 hU
  have hVm : Measurable fun ω i ↦ V i ω := measurable_pi_iff.2 hV
  rw [indepFun_iff_map_prod_eq_prod_map_map hUm.aemeasurable hVm.aemeasurable]
  have h₁ := h.map_fun_eq_pi_map fun i ↦ ((hU i).prodMk (hV i)).aemeasurable
  have hUi := (h.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst).map_fun_eq_pi_map
    fun i ↦ (hU i).aemeasurable
  have hVi := (h.comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd).map_fun_eq_pi_map
    fun i ↦ (hV i).aemeasurable
  have hpair (i : ι) : P.map (fun ω ↦ (U i ω, V i ω)) = (P.map (U i)).prod (P.map (V i)) :=
    (indepFun_iff_map_prod_eq_prod_map_map (hU i).aemeasurable (hV i).aemeasurable).1 (h' i)
  simp only [hpair] at h₁
  have hm := (measurePreserving_arrowProdEquivProdArrow α γ ι (fun i ↦ P.map (U i))
    fun i ↦ P.map (V i)).map_eq
  change P.map (fun ω i ↦ U i ω) = _ at hUi
  change P.map (fun ω i ↦ V i ω) = _ at hVi
  rw [hUi, hVi, ← hm, ← h₁, Measure.map_map (MeasurableEquiv.measurable _)
    (measurable_pi_iff.2 fun i ↦ (hU i).prodMk (hV i))]
  rfl

/-- Enumerate an independent family by `Fin`. The inverse reindexing preserves changes in one slot. -/
-- leanbrowse: supporting = finite products
@[blueprint "lem:independent-fin-product"
  (title := /-- Enumerating a finite independent family -/)
  (statement := /-- If $(X_i)_{i\in I}$ are independent measurable random variables and $I$ is finite, there is an enumeration $e$ for which $(X_{e(k)})_k$ has product law. The measurable inverse reindexing $F$ sends this vector to $X$ and changes in coordinate $k$ to changes in coordinate $e(k)$. -/)
  (proof := /-- Apply the product law to the reindexed family. Evaluate $F$ at $e(k)$ to recover coordinate $k$. -/)
  (latexEnv := "lemma")]
theorem iIndepFun.exists_fin_product {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] {𝓧 : ι → Type*} [∀ i, MeasurableSpace (𝓧 i)] {X : ∀ i, Ω → 𝓧 i}
    (hX : iIndepFun X P) (hm : ∀ i, Measurable (X i)) :
    ∃ (e : Fin (Fintype.card ι) ≃ ι) (μ : ∀ k, Measure (𝓧 (e k)))
      (F : (∀ k, 𝓧 (e k)) ≃ᵐ (∀ i, 𝓧 i)), (∀ k, IsProbabilityMeasure (μ k)) ∧
      MeasurePreserving (fun ω k ↦ X (e k) ω) P (Measure.pi μ) ∧
      (∀ ω, F (fun k ↦ X (e k) ω) = (X · ω)) ∧
      ∀ k x y, (∀ l, l ≠ k → x l = y l) → ∀ j, j ≠ e k → F x j = F y j := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨e, fun k ↦ P.map (X (e k)), MeasurableEquiv.piCongrLeft 𝓧 e,
    fun k ↦ (Measure.isProbabilityMeasure_map_iff (hm _).aemeasurable).2 hX.isProbabilityMeasure,
    ⟨measurable_pi_iff.2 fun k ↦ hm _, (hX.precomp e.injective).map_fun_eq_pi_map
      fun k ↦ (hm _).aemeasurable⟩, fun ω ↦ funext fun i ↦ ?_, fun k x y hxy j hj ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := e.surjective i
    exact MeasurableEquiv.piCongrLeft_apply_apply e _ k
  · obtain ⟨l, rfl⟩ := e.surjective j
    simpa only [MeasurableEquiv.piCongrLeft_apply_apply] using hxy l (mt (congrArg e) hj)

end ProbabilityTheory

end

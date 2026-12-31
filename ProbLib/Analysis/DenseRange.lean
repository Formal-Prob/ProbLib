/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Topology.Separation.Regular

import Architect

/-!
# Limits along a dense range

`tendsto_comap_denseRange_iff` tests a boundary limit of a continuous function on a dense range.
-/

public section

open Filter Topology

/-- For a function that is continuous on an open set, limits from this set can be taken along a dense range. -/
@[blueprint "lem:tendsto-dense-sequence"
  (title := /-- Limits along a dense range -/)
  (statement := /-- Let $A$ be an open subset of a topological space, $f$ continuous on $A$ with values in a regular space, and $(u_k)_{k\in I}$ a dense family. Then $f(w)\to c$ as $w\to z$ in $A$ if and only if $f(u_k)\to c$ as $u_k\to z$ in $A$. -/)
  (proof := /-- If $f(u_k)$ lies in a closed neighbourhood $V$ of $c$ for all $u_k$ in $A\cap O$, $O$ open, then $f(w)\in V$ for all $w\in A\cap O$ by continuity, since these $u_k$ are dense in $A\cap O$. -/)
  (latexEnv := "lemma")]
theorem tendsto_comap_denseRange_iff {ι Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [RegularSpace Z] {A : Set Y} (hA : IsOpen A) {f : Y → Z} (hf : ContinuousOn f A) {u : ι → Y}
    (hu : DenseRange u) (z : Y) (c : Z) :
    Tendsto (f ∘ u) (comap u (𝓝[A] z)) (𝓝 c) ↔ Tendsto f (𝓝[A] z) (𝓝 c) := by
  refine ⟨fun h ↦ (closed_nhds_basis c).tendsto_right_iff.2 fun V ⟨hV, hVc⟩ ↦ ?_,
    fun h ↦ h.comp tendsto_comap⟩
  obtain ⟨O, ⟨hzO, hO⟩, hOV⟩ :=
    ((nhdsWithin_basis_open z A).comap u).eventually_iff.1 (h.eventually hV)
  refine eventually_iff_exists_mem.2
    ⟨O ∩ A, (nhdsWithin_basis_open z A).mem_of_mem ⟨hzO, hO⟩, fun w hw ↦ ?_⟩
  have hw' : w ∈ closure (O ∩ A ∩ Set.range u) :=
    hu.open_subset_closure_inter (hO.inter hA) hw
  refine hVc.closure_subset
    (((hf w hw.2).mono fun y (hy : y ∈ O ∩ A ∩ _) ↦ hy.1.2).mem_closure hw' ?_)
  rintro _ ⟨hy, k, rfl⟩
  exact hOV hy

end

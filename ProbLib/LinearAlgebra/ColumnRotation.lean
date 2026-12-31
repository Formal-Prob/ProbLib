/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup

import Architect

/-!
# Rotation of a vector to a coordinate axis

A real or complex column can be rotated to any coordinate axis with nonnegative amplitude.
We extend the normalized column to an orthonormal basis and take coordinates in that basis.
A real rotation also acts unitarily on complex columns.

## Tags

unitary group, orthonormal basis
-/

public section

noncomputable section

open scoped Matrix

namespace Matrix

/-- Rotate a fixed column onto a specified coordinate with nonnegative amplitude. -/
@[blueprint "lem:tw-rotate"
  (title := /-- Rotation of a column -/)
  (statement := /-- For any $i,v$ some unitary sends $v$ to $\|v\|e_i$. -/)
  (proof := /-- Extend to an orthonormal basis. For zero use the identity. -/)
  (latexEnv := "lemma")]
theorem exists_unitary_mulVec_eq_single {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] (i : n) (v : EuclideanSpace 𝕜 n) :
    ∃ U : Matrix n n 𝕜, U ∈ Matrix.unitaryGroup n 𝕜 ∧
      U *ᵥ ⇑v = Pi.single i (‖v‖ : 𝕜) := by
  by_cases hv : v = 0
  · exact ⟨1, (unitaryGroup _ _).one_mem, by simp [hv]⟩
  let w := (‖v‖ : 𝕜)⁻¹ • v
  have hw : ‖w‖ = 1 := by
    simp [w, norm_smul, norm_ne_zero_iff.mpr hv]
  have h : Orthonormal 𝕜 (({i} : Set n).domRestrict fun _ ↦ w) :=
    ⟨fun _ ↦ hw, fun _ _ hne ↦ (hne (Subsingleton.elim _ _)).elim⟩
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq
    finrank_euclideanSpace
  let a := EuclideanSpace.basisFun n 𝕜
  refine ⟨_, b.toMatrix_orthonormalBasis_mem_unitary a, ?_⟩
  have hrepr : b.toBasis.toMatrix a *ᵥ ⇑v = ⇑(b.repr v) :=
    a.toBasis.toMatrix_mulVec_repr b.toBasis v
  have he : (‖v‖ : 𝕜) • b i = v := by
    rw [hb i (Set.mem_singleton i)]
    exact smul_inv_smul₀ (by simp [hv]) v
  rw [hrepr]
  conv_lhs => rw [← he, map_smul, b.repr_self]
  funext j
  simp [Pi.single_apply, RCLike.real_smul_eq_coe_mul]

/-- A real orthogonal matrix is unitary on complex vectors. -/
-- leanbrowse: supporting = extension of scalars
@[blueprint "lem:tw-orthogonal"
  (title := /-- Complexification -/)
  (statement := /-- A real orthogonal matrix is complex unitary. -/)
  (proof := /-- Map the product with its transpose into $\mathbb C$. -/)
  (latexEnv := "lemma")]
theorem mem_unitaryGroup_map_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    {O : Matrix n n ℝ}
    (hO : O ∈ orthogonalGroup _ _) : O.map Complex.ofReal ∈ unitaryGroup _ _ := by
  have h : (O.map Complex.ofReal)ᴴ = Oᵀ.map Complex.ofReal := by ext; simp
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, h]
  change O.map Complex.ofRealHom * Oᵀ.map Complex.ofRealHom = _
  rw [← Matrix.map_mul (f := Complex.ofRealHom),
    (mem_orthogonalGroup_iff _ _).mp hO]
  exact Matrix.map_one _ (by simp) (by simp)

end Matrix

end

end

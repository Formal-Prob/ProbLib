/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

import Architect

/-!
# Hermitian perturbations in one entry

To change one entry of a Hermitian matrix one has to change the transposed entry as well. The map
`Matrix.hermitianSingle a b` sends `x` to the Hermitian matrix with `x` in the entry `(a, b)` and
`conj x` in the entry `(b, a)`.

## Main definitions

* `Matrix.hermitianSingle`: the matrix `x E_ab + conj x E_ba`, as a real linear map of `x`.

## Tags

Hermitian matrix, matrix unit
-/

@[expose] public section

open scoped ComplexConjugate

namespace Matrix

variable {n : Type*} [DecidableEq n]

/-- The Hermitian matrix `x E_ab + conj x E_ba`, as a continuous linear map over `ℝ` in `x`. For
`a = b` it is the diagonal matrix with entry `2 * re x`. -/
@[blueprint "def:hermitian-single"
  (title := /-- Hermitian matrix units -/)
  (statement := /-- For indices $a,b$ let $\Delta_{ab}\colon\mathbb C\to\mathbb C^{n\times n}$ be the real linear map $\Delta_{ab}(x)=xE_{ab}+\bar xE_{ba}$. For $a=b$ this is $2(\operatorname{Re}x)E_{aa}$. -/)]
noncomputable def hermitianSingle (a b : n) : ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun x := single a b x + single b a (conj x)
      map_add' x y := by simp only [map_add, single_add]; abel
      map_smul' c x := by
        simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, RingHom.id_apply, smul_add,
          smul_single] }

/-- The value of `hermitianSingle`. -/
-- leanbrowse: supporting = evaluation
@[blueprint "lem:hermitian-single-apply"
  (title := /-- Evaluating a Hermitian matrix unit -/)
  (statement := /-- The map in \cref{def:hermitian-single} sends $x$ to $xE_{ab}+\bar xE_{ba}$. -/)
  (proof := /-- By definition. -/)
  (latexEnv := "lemma"), simp]
theorem hermitianSingle_apply (a b : n) (x : ℂ) :
    hermitianSingle a b x = single a b x + single b a (conj x) := rfl

/-- The values of `hermitianSingle` are Hermitian. -/
@[blueprint "lem:hermitian-single-hermitian"
  (title := /-- Hermitian matrix units are Hermitian -/)
  (statement := /-- The matrix $\Delta_{ab}(x)$ of \cref{def:hermitian-single} is Hermitian. -/)
  (proof := /-- Taking adjoints exchanges the two terms in \cref{lem:hermitian-single-apply}. -/)
  (latexEnv := "lemma")]
theorem isHermitian_hermitianSingle (a b : n) (x : ℂ) : (hermitianSingle a b x).IsHermitian := by
  rw [IsHermitian, hermitianSingle_apply, conjTranspose_add, conjTranspose_single,
    conjTranspose_single, add_comm, starRingEnd_apply, star_star]

end Matrix

end

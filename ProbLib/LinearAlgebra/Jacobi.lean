/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import ProbLib.LinearAlgebra.CourantFischer

import Architect

/-!
# Jacobi matrices

The quadratic form of a real Jacobi matrix is a sum over vertices and interior edges.
Exchanging the two indices identifies the contributions on opposite sides of the diagonal.

## Tags

Tracy–Widom law, stochastic Airy operator, soft edge
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Matrix

/-- Each row stores the diagonal and right edge. At size zero there are no rows. -/
@[blueprint "def:tw-row"
  (title := /-- Jacobi coefficients -/)
  (statement := /-- Store the diagonal and right edge at each site, ignoring the last edge. -/)]
abbrev JacobiRow (N : ℕ) := Fin N → ℝ × ℝ

/-- Real symmetric Jacobi matrix, empty when N = 0. -/
@[blueprint "def:tw-jacobi"
  (title := /-- Jacobi matrix -/)
  (statement := /-- Form the symmetric tridiagonal with these entries from \cref{def:tw-row}. -/)]
def jacobi {N : ℕ} (r : JacobiRow N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then (r i).1 else if i.val + 1 = j.val then (r i).2
    else if j.val + 1 = i.val then (r j).2 else 0

/-- The Jacobi matrix depends measurably on the rows. -/
@[blueprint "lem:tw-jacobi-meas"
  (title := /-- Measurability -/)
  (statement := /-- The map from \cref{def:tw-row} to \cref{def:tw-jacobi} is measurable. -/)
  (proof := /-- Each entry is a coordinate or zero. -/)
  (latexEnv := "lemma")]
theorem measurable_jacobi {N : ℕ} :
    Measurable (jacobi (N := N)) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp only [jacobi, of_apply]
  split_ifs <;> fun_prop

/-- A real Jacobi matrix is Hermitian. -/
-- leanbrowse: supporting = Jacobi symmetry
@[blueprint "lem:tw-hermitian-jacobi"
  (title := /-- Jacobi symmetry -/)
  (statement := /-- The matrix in \cref{def:tw-jacobi} is Hermitian (\cref{def:tw-row}). -/)
  (proof := /-- Entries on opposite sides of the diagonal use the same edge. -/)
  (latexEnv := "lemma")]
theorem isHermitian_jacobi {N : ℕ} (r : JacobiRow N) : (jacobi r).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, jacobi, of_apply]
  split_ifs <;> first | omega | subst_vars; rfl

/-- Expansion of the real Jacobi quadratic form, with no exterior bonds. -/
@[blueprint "lem:tw-quadratic"
  (title := /-- Jacobi quadratic form -/)
  (statement := /-- For \cref{def:tw-jacobi}, $u^TJu=\sum_i d_i u_i^2+2\sum_{i+1<N}a_i u_i u_{i+1}$ (\cref{def:tw-row}). -/)
  (proof := /-- Exchange indices below the diagonal and sum over right neighbors. -/)
  (latexEnv := "lemma")]
theorem dotProduct_jacobi_mulVec {N : ℕ} (r : JacobiRow N) (u : Fin N → ℝ) :
    dotProduct u (jacobi r *ᵥ u) =
      (∑ i, (r i).1 * u i ^ 2) + 2 * ∑ i : Fin N,
        if h : i.val + 1 < N then (r i).2 * u i * u ⟨i.val + 1, h⟩ else 0 := by
  let edge (i j : Fin N) := if i.val + 1 = j.val then (r i).2 * u i * u j else 0
  have split (i j : Fin N) : u i * (jacobi r i j * u j) =
      (if i = j then (r i).1 * u i ^ 2 else 0) + edge i j + edge j i := by
    simp only [jacobi, of_apply, edge]
    split_ifs <;> first | omega | subst_vars; ring
  have right (i : Fin N) : (∑ j, edge i j) =
      if h : i.val + 1 < N then (r i).2 * u i * u ⟨i.val + 1, h⟩ else 0 := by
    split
    next h =>
      let j : Fin N := ⟨i.val + 1, h⟩
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp [edge, j]
      · intro k _ hk
        exact ite_eq_right (fun he ↦ hk (Fin.ext he.symm))
    next h =>
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
  simp only [mulVec, dotProduct, Finset.mul_sum, split, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm (f := fun i j ↦ edge j i)]
  simp_rw [right]
  rw [← Finset.mul_sum]
  ring

end Matrix

end

end

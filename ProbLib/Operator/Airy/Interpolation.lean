/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Airy.Grid

import Architect
/-!
# Linear interpolation with Dirichlet endpoints

A vector of length N gives a polygon on N + 1 cells, with zero exterior values.
The uniform grid interpolant joins the padded samples, so its cell formulas give both
the values and slopes needed to integrate the Jacobi form.

## Tags

Tracy–Widom law, stochastic Airy operator, soft edge
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Airy

variable {N : ℕ} {h : ℝ}

/-- Extend the vector by zero at both ends. The empty vector extends to zero. -/
-- leanbrowse: supporting = Padded nodes
@[blueprint "def:tw-node"
  (title := /-- Padded nodes -/)
  (statement := /-- Set $u_{i+1}$ to entry $i$ for $i<N$, and zero elsewhere. -/)]
def node (u : Fin N → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => if hi : i < N then u ⟨i, hi⟩ else 0

/-- Join the padded nodes by chords. At zero spacing the formula gives zero. -/
-- leanbrowse: supporting = Dirichlet interpolation
@[blueprint "def:tw-chord"
  (title := /-- Dirichlet interpolation -/)
  (statement := /-- Apply \cref{def:tw-grid} to \cref{def:tw-node} extended by zero. -/)]
def chord (h : ℝ) (u : Fin N → ℝ) : ℝ → ℝ :=
  grid h (fun y ↦ node u ⌈y / h⌉₊)

/-- Interpolating data supported through a given node adds at most one cell of support. -/
@[blueprint "lem:tw-chord-support"
  (title := /-- Support of the interpolant -/)
  (statement := /-- For $h>0$ and \cref{def:tw-node} zero when $ih>S$, \cref{def:tw-chord} is a \cref{def:tw-test} vanishing from $S+h$ onward. -/)
  (proof := /-- Apply \cref{lem:tw-grid-test} to the samples extended by the ceiling function. -/)
  (latexEnv := "lemma")]
theorem chord_support (hh : 0 < h) {u : Fin N → ℝ} {S : ℝ}
    (hu : ∀ i : ℕ, S < i * h → node u i = 0) :
    IsTest (chord h u) ∧ ∀ x ≥ S + h, chord h u x = 0 := by
  apply grid_isTest hh (fun y ↦ node u ⌈y / h⌉₊)
  · intro x hx
    rw [Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hx hh.le)]
    rfl
  · exact fun x hx ↦ hu _ (hx.trans_le ((div_le_iff₀ hh).mp (Nat.le_ceil _)))

/-- The padded interpolant is a test supported through the last cell. -/
@[blueprint "lem:tw-chord-test"
  (title := /-- Dirichlet polygon -/)
  (statement := /-- For $h>0$, \cref{def:tw-chord} is a \cref{def:tw-test} vanishing from $(N+1)h$ onward. -/)
  (proof := /-- Apply \cref{lem:tw-chord-support} to the zero padding in \cref{def:tw-node}. -/)
  (latexEnv := "lemma")]
theorem chord_test (hh : 0 < h) (u : Fin N → ℝ) :
    IsTest (chord h u) ∧ ∀ x ≥ (↑(N + 1 : ℕ) : ℝ) * h, chord h u x = 0 := by
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  apply chord_support hh
  intro i hi
  have : N < i := Nat.cast_lt.mp (lt_of_mul_lt_mul_right hi hh.le)
  cases i with
  | zero => rfl
  | succ i => simp [node, show ¬i < N by omega]

/-- On a closed cell the polygon is the line through the endpoints. -/
-- leanbrowse: supporting = Chord formula
@[blueprint "lem:tw-chord-cell"
  (title := /-- Chord formula -/)
  (statement := /-- For $h>0$ \cref{def:tw-chord} joins \cref{def:tw-node} affinely on each cell. -/)
  (proof := /-- Evaluate \cref{lem:tw-grid-eq} at the two padded samples (\cref{def:tw-grid}). -/)
  (latexEnv := "lemma")]
theorem chord_cell (hh : 0 < h) (u : Fin N → ℝ) (i : ℕ)
    {x : ℝ} (hx : x ∈ Icc (i * h) (i * h + h)) :
    chord h u x = node u i + (node u (i + 1) - node u i) / h * (x - i * h) := by
  have e := grid_eq hh (fun y ↦ node u ⌈y / h⌉₊) (i : ℤ) (x := x) (by simpa using hx)
  have hs : (i : ℝ) * h + h = (↑(i + 1 : ℕ) : ℝ) * h := by push_cast; ring
  simpa only [chord, Int.cast_natCast, hs, mul_div_cancel_right₀ _ hh.ne', Nat.ceil_natCast,
    mul_comm (x - i * h)] using e

/-- The derivative inside a cell is its difference quotient. -/
-- leanbrowse: supporting = Cell slope
@[blueprint "lem:tw-chord-deriv"
  (title := /-- Cell slope -/)
  (statement := /-- Inside each cell for $h>0$ the slope of \cref{def:tw-chord} is the increment of \cref{def:tw-node} divided by $h$. -/)
  (proof := /-- Use the difference quotient in \cref{lem:tw-grid-deriv} (\cref{def:tw-grid}). -/)
  (latexEnv := "lemma")]
theorem chord_deriv (hh : 0 < h) (u : Fin N → ℝ) (i : ℕ)
    {x : ℝ} (hx : x ∈ Ioo (i * h) (i * h + h)) :
    deriv (chord h u) x = (node u (i + 1) - node u i) / h := by
  have e := grid_deriv hh (fun y ↦ node u ⌈y / h⌉₊) (i : ℤ) (x := x) (by simpa using hx)
  have hs : (i : ℝ) * h + h = (↑(i + 1 : ℕ) : ℝ) * h := by push_cast; ring
  simpa only [chord, Int.cast_natCast, hs, mul_div_cancel_right₀ _ hh.ne',
    Nat.ceil_natCast] using e

/-- Interpolation commutes with trial combinations. -/
-- leanbrowse: supporting = Linearity of interpolation
@[blueprint "lem:tw-chord-linear"
  (title := /-- Linearity of interpolation -/)
  (statement := /-- The interpolant \cref{def:tw-chord} of a linear combination is \cref{def:tw-combine} of the interpolants. -/)
  (proof := /-- Apply \cref{lem:tw-grid-combine} using zero padding from \cref{def:tw-node} (\cref{def:tw-grid}). -/)
  (latexEnv := "lemma")]
theorem chord_linear {d : ℕ} (h : ℝ) (v : Fin d → Fin N → ℝ) (c : Fin d → ℝ) :
    chord h (fun i ↦ ∑ j, c j * v j i) = combine (fun j ↦ chord h (v j)) c := by
  have hn (i : ℕ) : node (fun k ↦ ∑ j, c j * v j k) i = ∑ j, c j * node (v j) i := by
    cases i with
    | zero => simp [node]
    | succ i => by_cases hi : i < N <;> simp [node, hi]
  change grid h (fun x ↦ node (fun k ↦ ∑ j, c j * v j k) ⌈x / h⌉₊) = _
  simp_rw [hn]
  exact grid_combine h (fun j y ↦ node (v j) ⌈y / h⌉₊) c

end Airy

end

end

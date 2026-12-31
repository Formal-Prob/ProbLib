/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import ProbLib.Analysis.Airy.Defs
public import ProbLib.LinearAlgebra.Jacobi
public import ProbLib.LinearAlgebra.Weyl

import Architect
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Jacobi matrices as discretisations of the Airy form

To study the largest eigenvalues of a Jacobi matrix of size `N` we center at two and
scale by `N^(2/3)`. On the mesh `h = N^(−1/3)` the noise path sums the diagonal and the two
adjacent bond errors relative to the square-root profile, with weight `−1/h`.
The deterministic limit requires local uniform convergence of these noise paths to a continuous
path, one growth bound on their oscillations and bond errors of magnitude at most `√h`.

## Tags

Tracy–Widom law, stochastic Airy operator, soft edge
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory
open scoped Topology

namespace Airy

/-- Center at two and scale by the size to power `2/3`. Missing entries are zero. -/
@[blueprint "def:tw-top"
  (title := /-- Scaled top eigenvalues -/)
  (statement := /-- Scale the first $m$ of \cref{def:sorted-eigenvalues} by $s\mapsto N^{2/3}(s-2)$, padding missing entries with zero. -/)]
def scaledLeadingEigenvalues {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
    (m : ℕ) (M : Matrix n n 𝕜) (j : Fin m) : ℝ :=
  if h : j.val < Fintype.card n then
    (Fintype.card n : ℝ) ^ (2 / 3 : ℝ) * (M.sortedEigenvalues ⟨j.val, h⟩ - 2)
  else 0

/-- Mesh width, zero at size zero. -/
@[blueprint "def:tw-mesh"
  (title := /-- Edge mesh -/)
  (statement := /-- Set $h=N^{-1/3}$. -/)]
def mesh (N : ℕ) : ℝ := (N : ℝ) ^ (-1 / 3 : ℝ)

/-- Error on one edge relative to the square-root profile. Zero on exterior edges. -/
@[blueprint "def:tw-deviation"
  (title := /-- Edge deviations -/)
  (statement := /-- Interior bonds of \cref{def:tw-row} minus $\sqrt{1-i/N}$, else zero. -/)]
def deviation {N : ℕ} (r : JacobiRow N) (i : ℕ) : ℝ :=
  if h : 0 < i ∧ i < N then
    (r ⟨i - 1, by omega⟩).2 - √(1 - (i : ℝ) / N)
  else 0

/-- Accumulate the residual at each node. The empty sum is zero. -/
@[blueprint "def:tw-noise-path"
  (title := /-- Noise path -/)
  (statement := /-- Number sites from one and sum $-(d_i+\delta_{i-1}+\delta_i)/h$ over $ih\le x$ (\cref{def:tw-mesh,def:tw-deviation,def:tw-row}). -/)]
def noisePath {N : ℕ} (r : JacobiRow N) (x : ℝ) : ℝ :=
  ∑ i : Fin N, if ((i.val : ℝ) + 1) * mesh N ≤ x then
    -((r i).1 + deviation r i.val + deviation r (i.val + 1)) / mesh N else 0

/-- Bound noise path oscillations and edge errors. The empty row has no edge bounds. -/
@[blueprint "def:tw-controlled"
  (title := /-- Uniform control -/)
  (statement := /-- Require \cref{def:tw-growth} for the noise path and $|\delta_i|\le\sqrt h$ (\cref{def:tw-mesh,def:tw-deviation,def:tw-noise-path,def:tw-row}). -/)]
def Controlled {N : ℕ} (A : ℝ) (r : JacobiRow N) : Prop :=
  Growth A (noisePath r) ∧ ∀ i : Fin N, |deviation r i.val| ≤ √(mesh N)

variable {N : ℕ}

/-! ## The edge scale -/

/-- Positive sizes have positive spacing. -/
-- leanbrowse: supporting = Positive spacing
@[blueprint "lem:tw-mesh-pos"
  (title := /-- Positive spacing -/)
  (statement := /-- For $N>0$ the spacing in \cref{def:tw-mesh} is positive. -/)
  (proof := /-- Use positivity of real powers. -/)
  (latexEnv := "lemma")]
theorem mesh_pos (hn : 0 < N) : 0 < mesh N := by
  unfold mesh
  positivity

/-- The spectral scale is the inverse squared spacing. -/
-- leanbrowse: supporting = Edge scale
@[blueprint "lem:tw-mesh-scale"
  (title := /-- Edge scale -/)
  (statement := /-- For $N>0$, $N^{2/3}h^2=1$ with \cref{def:tw-mesh}. -/)
  (proof := /-- Add the exponents. -/)
  (latexEnv := "lemma")]
theorem mesh_scale (hn : 0 < N) : (N : ℝ) ^ (2 / 3 : ℝ) * mesh N ^ 2 = 1 := by
  unfold mesh
  rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add (by positivity)]
  norm_num

/-- The cube of the spacing is the reciprocal size. -/
-- leanbrowse: supporting = Grid normalization
@[blueprint "lem:tw-mesh-cube"
  (title := /-- Grid normalization -/)
  (statement := /-- For \cref{def:tw-mesh}, $h^3=N^{-1}$. -/)
  (proof := /-- Multiply the exponents. -/)
  (latexEnv := "lemma")]
theorem mesh_cube (N : ℕ) : mesh N ^ 3 = (N : ℝ)⁻¹ := by
  unfold mesh
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num [Real.rpow_neg_one]

/-- The spacing tends to zero. -/
-- leanbrowse: supporting = Refinement
@[blueprint "lem:tw-mesh-limit"
  (title := /-- Refinement -/)
  (statement := /-- The mesh \cref{def:tw-mesh} tends to zero at infinity. -/)
  (proof := /-- Use a negative power. -/)
  (latexEnv := "lemma")]
theorem tendsto_mesh : Tendsto mesh atTop (𝓝 0) := by
  unfold mesh
  simpa [neg_div, Function.comp_def] using
    (tendsto_rpow_neg_atTop (y := (1 / 3 : ℝ)) (by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

/-- The last interior node escapes to infinity. -/
-- leanbrowse: supporting = Expanding grid
@[blueprint "lem:tw-grid-limit"
  (title := /-- Expanding grid -/)
  (statement := /-- For \cref{def:tw-mesh}, $Nh\to\infty$ as $N\to\infty$. -/)
  (proof := /-- Combine the powers of the size. -/)
  (latexEnv := "lemma")]
theorem tendsto_mul_mesh_atTop : Tendsto (fun N : ℕ ↦ (N : ℝ) * mesh N) atTop atTop := by
  refine ((tendsto_rpow_atTop (y := (2 / 3 : ℝ)) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (n : ℝ) ^ (2 / 3 : ℝ) = _
  rw [show (2 / 3 : ℝ) = 1 + -1 / 3 by norm_num, Real.rpow_add (by positivity), Real.rpow_one]
  rfl

/-- The mesh cubed is the reciprocal size. -/
-- leanbrowse: supporting = mesh normalization
@[blueprint "lem:tw-mesh-unit"
  (title := /-- Mesh identity -/)
  (statement := /-- For $N>0$, $h$ of \cref{def:tw-mesh} satisfies $Nh^3=1$. -/)
  (proof := /-- Cancel the size using \cref{lem:tw-mesh-cube}. -/)
  (latexEnv := "lemma")]
lemma mul_mesh_cube (hN : 0 < N) : (N : ℝ) * mesh N ^ 3 = 1 := by
  rw [mesh_cube, mul_inv_cancel₀ (by positivity)]

end Airy

end

end

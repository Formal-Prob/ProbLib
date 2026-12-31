/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Operator.Airy.CellIntegrals
public import ProbLib.Operator.Airy.Defs

import Architect

/-!
# The Jacobi form as a sum over cells

The integrated residual supplies the diagonal and both adjacent edge errors by summation
by parts. This gives the exact form on the padded grid, including the cell at either end.
Writing the smooth bond as a function of position exposes its small mesh expansion.

## Tags

Tracy–Widom law, stochastic Airy operator, soft edge
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Airy

variable {N : ℕ}

/-! ## Jumps and summation by parts -/

/-- The noise path is constant inside each cell. -/
-- leanbrowse: supporting = Noise path on a cell
@[blueprint "lem:tw-noise-path-cell"
  (title := /-- Noise path on a cell -/)
  (statement := /-- At positive spacing \cref{def:tw-noise-path} has its left value inside every cell (\cref{def:tw-mesh,def:tw-row}). -/)
  (proof := /-- Compare integer indices in the sum (\cref{def:tw-deviation}). -/)
  (latexEnv := "lemma")]
theorem noisePath_eq_of_mem_Ioo (r : JacobiRow N) (hh : 0 < mesh N) (i : ℕ)
    {t : ℝ} (ht : t ∈ Ioo (i * mesh N) (i * mesh N + mesh N)) :
    noisePath r t = noisePath r (i * mesh N) := by
  apply Finset.sum_congr rfl
  intro j _
  have he : ((j.val : ℝ) + 1) * mesh N ≤ t ↔
      ((j.val : ℝ) + 1) * mesh N ≤ i * mesh N := by
    refine ⟨fun hj ↦ ?_, fun hj ↦ hj.trans ht.1.le⟩
    have hj' : (j.val : ℝ) < i := by
      apply lt_of_mul_lt_mul_right _ hh.le
      linarith [ht.2]
    apply mul_le_mul_of_nonneg_right _ hh.le
    exact_mod_cast (show j.val + 1 ≤ i by exact_mod_cast hj')
  simp only [he]

/-- The jump at an interior node includes both adjacent deviations. -/
@[blueprint "lem:tw-jump"
  (title := /-- Jumps of the noise path -/)
  (statement := /-- At positive spacing each jump of \cref{def:tw-noise-path} is minus the diagonal and both \cref{def:tw-deviation} terms divided by \cref{def:tw-mesh} (\cref{def:tw-row}). -/)
  (proof := /-- Only the summand at the node changes. -/)
  (latexEnv := "lemma")]
private theorem jump (r : JacobiRow N) (hh : 0 < mesh N) (i : Fin N) :
    noisePath r ((↑(i.val + 1) : ℝ) * mesh N) - noisePath r (i.val * mesh N) =
      -((r i).1 + deviation r i.val + deviation r (i.val + 1)) / mesh N := by
  let p (j : Fin N) := -((r j).1 + deviation r j.val + deviation r (j.val + 1)) / mesh N
  unfold noisePath
  rw [← Finset.sum_sub_distrib]
  refine Eq.trans (b := ∑ j, if j = i then p j else 0) (Finset.sum_congr rfl ?_) (by simp [p])
  intro j _
  simp only [mul_le_mul_iff_left₀ hh, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.cast_le]
  split_ifs <;> first | omega | simp [p]

/-- Collect two endpoint contributions at each interior node. -/
@[blueprint "lem:tw-collect"
  (title := /-- Collecting node terms -/)
  (statement := /-- Sums on \cref{def:tw-node} of $L_i(u_i)+R_i(u_{i+1})$ with $L_0(0)=R_N(0)=0$ collect to $L_{i+1}+R_i$ at entry $i$. -/)
  (proof := /-- Drop the first and last terms respectively and reindex. -/)
  (latexEnv := "lemma")]
private theorem sum_cell_endpoints (u : Fin N → ℝ) (L R : ℕ → ℝ → ℝ)
    (hl : L 0 0 = 0) (hr : R N 0 = 0) :
    (∑ i ∈ Finset.range (N + 1), (L i (node u i) + R i (node u (i + 1)))) =
      ∑ i : Fin N, (L (i.val + 1) (u i) + R i.val (u i)) := by
  rw [Finset.sum_add_distrib, Finset.sum_range_succ', Finset.sum_range_succ,
    show node u 0 = 0 from rfl, show node u (N + 1) = 0 by simp [node], hl, hr,
    add_zero, add_zero, ← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [node]

/-- The trapezoidal masses sum to the scaled squared norm. -/
-- leanbrowse: supporting = Lattice mass
@[blueprint "lem:tw-trapezoid-sum"
  (title := /-- Lattice mass -/)
  (statement := /-- Summing \cref{def:tw-trapezoid} by \cref{def:tw-cells} gives $h\sum u_i^2$. -/)
  (proof := /-- Collect equal half weights by \cref{lem:tw-collect} (\cref{def:tw-node}). -/)
  (latexEnv := "lemma")]
theorem cells_trapezoidSq (h : ℝ) (u : Fin N → ℝ) :
    cells h u (fun _ ↦ trapezoidSq h) = h * ∑ i, u i ^ 2 := by
  let L (_ : ℕ) (a : ℝ) := h * a ^ 2 / 2
  refine Eq.trans ?_ ((sum_cell_endpoints u L L (by simp [L]) (by simp [L])).trans ?_)
  · exact Finset.sum_congr rfl fun i _ ↦ by unfold trapezoidSq L; ring
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by unfold L; ring

/-! ## Exact form -/

/-- Add the bond and step potential. At zero width only the potential remains. -/
-- leanbrowse: supporting = Discrete energy per cell
@[blueprint "def:tw-bond"
  (title := /-- Discrete energy per cell -/)
  (statement := /-- Use \cref{def:tw-cell-kinetic} to set $B=(u^2+v^2-2\sqrt{1-h^2x}uv)/h+\delta K-z(v^2-u^2)$. -/)]
def bond (h x δ z u v : ℝ) : ℝ :=
  (u ^ 2 + v ^ 2 - 2 * √(1 - h ^ 2 * x) * u * v) / h + δ * cellKinetic h u v -
    z * (v ^ 2 - u ^ 2)

/-- Evaluate the bond at the left endpoint. The exterior deviations are zero. -/
-- leanbrowse: supporting = Energy on the grid
@[blueprint "def:tw-row-bond"
  (title := /-- Energy on the grid -/)
  (statement := /-- Evaluate \cref{def:tw-bond} with \cref{def:tw-mesh,def:tw-deviation,def:tw-noise-path} (\cref{def:tw-row}). -/)]
def rowBond (r : JacobiRow N) (i : ℕ) : ℝ → ℝ → ℝ :=
  bond (mesh N) (i * mesh N) (deviation r i) (noisePath r (i * mesh N))

/-- Sum over every cell, including the two boundary bonds. The empty vector has zero energy. -/
-- leanbrowse: supporting = Discrete form
@[blueprint "def:tw-lattice-form"
  (title := /-- Discrete form -/)
  (statement := /-- Sum \cref{def:tw-row-bond} over \cref{def:tw-node} (\cref{def:tw-row}). -/)]
def latticeForm (r : JacobiRow N) (u : Fin N → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), rowBond r i (node u i) (node u (i + 1))

/-- The squared mesh times position is the relative bond index. -/
-- leanbrowse: supporting = Position and index
@[blueprint "lem:tw-ratio"
  (title := /-- Position and index -/)
  (statement := /-- With \cref{def:tw-mesh}, $h^2(ih)=i/N$. -/)
  (proof := /-- Use \cref{lem:tw-mesh-cube}. -/)
  (latexEnv := "lemma")]
theorem mesh_ratio (N i : ℕ) : mesh N ^ 2 * (i * mesh N) = (i : ℝ) / N := by
  rw [div_eq_mul_inv, ← mesh_cube]
  ring

/-- The mixed terms are exactly the interior Jacobi products. -/
@[blueprint "lem:tw-edge-sum"
  (title := /-- Interior products -/)
  (statement := /-- On \cref{def:tw-node} the mixed terms with profile plus \cref{def:tw-deviation} sum to twice the interior products over \cref{def:tw-mesh} (\cref{def:tw-row}). -/)
  (proof := /-- Drop the left endpoint, then distinguish the last node. -/)
  (latexEnv := "lemma")]
private theorem edge_sum (r : JacobiRow N) (u : Fin N → ℝ) :
    (∑ i ∈ Finset.range (N + 1), 2 * (√(1 - (i : ℝ) / N) + deviation r i) *
      node u i * node u (i + 1) / mesh N) =
    2 * (∑ i : Fin N, if h : i.val + 1 < N then
      (r i).2 * u i * u ⟨i.val + 1, h⟩ else 0) / mesh N := by
  rw [Finset.sum_range_succ', show node u 0 = 0 from rfl, mul_zero, zero_mul, zero_div,
    add_zero, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.val + 1 < N
  · simp [node, deviation, hi]
    ring
  · simp [node, hi]

/-- The lattice form is the quadratic form of the centered Jacobi matrix divided by the mesh. -/
-- leanbrowse: supporting = Discrete form identity
@[blueprint "lem:tw-lattice-form-eq"
  (title := /-- Discrete form identity -/)
  (statement := /-- For positive size \cref{def:tw-lattice-form} equals $u^T(2I-J)u/h$ with \cref{def:tw-jacobi,def:tw-mesh} (\cref{def:tw-row}). -/)
  (proof := /-- Expand \cref{def:tw-row-bond,def:tw-bond,def:tw-cell-kinetic} using \cref{lem:tw-ratio}. Use \cref{lem:tw-collect,lem:tw-jump,lem:tw-edge-sum,lem:tw-quadratic} (\cref{def:tw-deviation,def:tw-noise-path,def:tw-node,lem:tw-mesh-pos}). -/)
  (latexEnv := "lemma")]
theorem latticeForm_eq (hn : 0 < N) (r : JacobiRow N) (u : Fin N → ℝ) :
    latticeForm r u = (2 * (∑ i, u i ^ 2) - dotProduct u (jacobi r *ᵥ u)) / mesh N := by
  let L (i : ℕ) (a : ℝ) := ((1 + deviation r i) / mesh N + noisePath r (i * mesh N)) * a ^ 2
  let R (i : ℕ) (a : ℝ) := ((1 + deviation r i) / mesh N - noisePath r (i * mesh N)) * a ^ 2
  have split (i : ℕ) (a b : ℝ) : rowBond r i a b = L i a + R i b -
      2 * (√(1 - (i : ℝ) / N) + deviation r i) * a * b / mesh N := by
    unfold rowBond bond L R cellKinetic
    rw [mesh_ratio]
    ring
  have diag (i : Fin N) : L (i.val + 1) (u i) + R i.val (u i) =
      (2 * u i ^ 2 - (r i).1 * u i ^ 2) / mesh N := by
    unfold L R
    rw [sub_eq_iff_eq_add.mp (jump r (mesh_pos hn) i)]
    ring
  unfold latticeForm
  simp_rw [split]
  rw [Finset.sum_sub_distrib, edge_sum, sum_cell_endpoints u L R (by simp [L]) (by simp [R]),
    dotProduct_jacobi_mulVec]
  simp_rw [diag]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end Airy

end

end

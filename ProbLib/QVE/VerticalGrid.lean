/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.QVE.Existence

import Architect
import ProbLib.LinearAlgebra.Resolvent.Perturbation
import ProbLib.QVE.Measure

/-!
# Grids on vertical segments

The proofs of the local laws move the spectral parameter `z` down from height `1` in small steps. This file
defines the grid of `M + 1` points on the vertical segment above `z`, and bounds the change of `G - diag m`
from one spectral parameter to another. Here `G` is the Green function of a Hermitian matrix, and `m` is the
solution of the quadratic vector equation for some matrix and some shift; they need not be related.

## Main definitions

* `QVE.gridPoint`: the points of the grid.

## Main statements

* `QVE.gridPoint_im_mem`, `QVE.norm_gridPoint_succ_sub_le`: the heights of the points and
  the step of the grid.
* `QVE.norm_greenFunction_sub_solution_sub_le`: `G - diag m` is Lipschitz away from the real axis.

## Tags

continuity argument, vertical line, Green function, quadratic vector equation
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory

namespace QVE

/-- The point number `j` of a grid with `M` steps from height `1` down to the height of `z`. For `M = 0`
all points have height `1`; the lemmas below that need a grid assume `M ≠ 0` or `j ≤ M`. -/
@[blueprint "def:vertical-grid"
  (title := /-- A grid on a vertical segment -/)
  (statement := /-- For $z\in\mathbb C$, $M\ge1$ and $0\le j\le M$ let $z_j$ be the point with real part $\operatorname{Re}z$ and imaginary part $\operatorname{Im}z+(1-\operatorname{Im}z)(1-\frac jM)$. -/)]
noncomputable def gridPoint (z : ℂ) (M j : ℕ) : ℂ :=
  z.re + ((z.im + (1 - z.im) * (1 - j / M) : ℝ) : ℂ) * Complex.I

@[blueprint "lem:vertical-grid-re"
  (title := /-- The real part on the grid -/)
  (statement := /-- The points of \cref{def:vertical-grid} have the real part of $z$. -/)
  (proof := /-- By definition. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = routine property of the grid
theorem gridPoint_re (z : ℂ) (M j : ℕ) : (gridPoint z M j).re = z.re := by
  simp [gridPoint]

@[blueprint "lem:vertical-grid-im"
  (title := /-- The imaginary part on the grid -/)
  (statement := /-- The points of \cref{def:vertical-grid} have imaginary part $\operatorname{Im}z+(1-\operatorname{Im}z)(1-\frac jM)$. -/)
  (proof := /-- By definition. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = routine property of the grid
theorem gridPoint_im (z : ℂ) (M j : ℕ) :
    (gridPoint z M j).im = z.im + (1 - z.im) * (1 - j / M) := by
  simp [gridPoint]

@[blueprint "lem:vertical-grid-im-mem"
  (title := /-- The heights on the grid -/)
  (statement := /-- If $\operatorname{Im}z\le1$ and $j\le M$, then the point $z_j$ of \cref{def:vertical-grid} satisfies $\operatorname{Im}z\le\operatorname{Im}z_j\le1$. -/)
  (proof := /-- $0\le\frac jM\le1$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = routine property of the grid
theorem gridPoint_im_mem {z : ℂ} (hz : z.im ≤ 1) {M j : ℕ} (hj : j ≤ M) :
    z.im ≤ (gridPoint z M j).im ∧ (gridPoint z M j).im ≤ 1 := by
  rw [gridPoint_im]
  have h1 : (j : ℝ) / M ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity)
  have h2 : (0 : ℝ) ≤ j / M := by positivity
  constructor <;> nlinarith

/-- The heights decrease along the grid. -/
@[blueprint "lem:vertical-grid-antitone"
  (title := /-- The heights decrease along the grid -/)
  (statement := /-- If $\operatorname{Im}z\le1$ and $i\le j$, then $\operatorname{Im}z_j\le\operatorname{Im}z_i$ for the points of \cref{def:vertical-grid}. -/)
  (proof := /-- By definition. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = routine property of the grid
theorem gridPoint_im_anti {z : ℂ} (hz : z.im ≤ 1) (M : ℕ) {i j : ℕ} (hij : i ≤ j) :
    (gridPoint z M j).im ≤ (gridPoint z M i).im := by
  rw [gridPoint_im, gridPoint_im]
  have : 0 ≤ 1 - z.im := by linarith
  gcongr

@[blueprint "lem:vertical-grid-end"
  (title := /-- The last point of the grid -/)
  (statement := /-- If $M\ne0$, then $z_M=z$ for the grid of \cref{def:vertical-grid}. -/)
  (proof := /-- By definition. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = routine property of the grid
theorem gridPoint_self (z : ℂ) {M : ℕ} (hM : M ≠ 0) : gridPoint z M M = z := by
  have : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  refine Complex.ext (gridPoint_re z M M) ?_
  rw [gridPoint_im, div_self this, sub_self, mul_zero, add_zero]

@[blueprint "lem:vertical-grid-step"
  (title := /-- The step of the grid -/)
  (statement := /-- If $0<\operatorname{Im}z\le1$, then $|z_{j+1}-z_j|\le\frac1M$ for the grid of \cref{def:vertical-grid}. -/)
  (proof := /-- The difference is $-\frac{1-\operatorname{Im}z}Mi$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = routine property of the grid
theorem norm_gridPoint_succ_sub_le {z : ℂ} (hz : 0 < z.im) (hz1 : z.im ≤ 1) (M j : ℕ) :
    ‖gridPoint z M (j + 1) - gridPoint z M j‖ ≤ (M : ℝ)⁻¹ := by
  have h : gridPoint z M (j + 1) - gridPoint z M j =
      ((-((1 - z.im) * (M : ℝ)⁻¹) : ℝ) : ℂ) * Complex.I := by
    unfold gridPoint
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_neg, norm_mul,
    Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity) (by linarith)

@[blueprint "lem:vertical-grid-norm"
  (title := /-- The size of the points of the grid -/)
  (statement := /-- If $0<\operatorname{Im}z\le1$ and $j\le M$, then $|z_j|\le|z|+1$ for the grid of \cref{def:vertical-grid}. -/)
  (proof := /-- $|\operatorname{Re}z_j|\le|z|$ and $0<\operatorname{Im}z_j\le1$, \cref{lem:vertical-grid-im-mem}. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = routine property of the grid
theorem norm_gridPoint_le {z : ℂ} {M j : ℕ} (hz : 0 < z.im) (hz1 : z.im ≤ 1) (hj : j ≤ M) :
    ‖gridPoint z M j‖ ≤ ‖z‖ + 1 := by
  obtain ⟨h1, h2⟩ := gridPoint_im_mem hz1 hj
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [gridPoint_re, abs_of_pos (hz.trans_le h1)]
  exact add_le_add (Complex.abs_re_le_norm z) h2

open scoped Matrix.Norms.L2Operator in
/-- The difference of `G` and `diag m` is Lipschitz in the spectral parameter, with a constant that
depends on the heights. -/
@[blueprint "lem:green-sub-solution-lipschitz"
  (title := /-- $G-\operatorname{diag}m$ is Lipschitz away from the real axis -/)
  (statement := /-- Let $A$ be Hermitian with Green function $G$, let $m$ be the solution of \cref{def:qve-the-solution} for the kernel of a matrix $s$ and a real shift $a$, and set $\Delta(z)=G(z)-\operatorname{diag}m(z)$. If $\operatorname{Im}z,\operatorname{Im}z'>0$, then $|\Delta_{kl}(z)-\Delta_{kl}(z')|\le\frac{2|z-z'|}{\operatorname{Im}z\operatorname{Im}z'}$. -/)
  (proof := /-- Add the bounds of \cref{lem:green-lipschitz-z,lem:qve-solution-lipschitz-height}. -/)
  (latexEnv := "lemma")]
theorem norm_greenFunction_sub_solution_sub_le {m : Type*} [Fintype m] [DecidableEq m]
    [MeasurableSpace m] [DiscreteMeasurableSpace m] (s : Matrix m m ℝ) (a : m → ℝ)
    {A : Matrix m m ℂ} (hA : A.IsHermitian) {z z' : ℂ} (hz : 0 < z.im) (hz' : 0 < z'.im) (k l : m) :
    ‖(greenFunction A z - diagonal (solution s.toKernel a z)) k l -
      (greenFunction A z' - diagonal (solution s.toKernel a z')) k l‖ ≤
      2 * (‖z - z'‖ / (z.im * z'.im)) := by
  have h1 : ‖greenFunction A z k l - greenFunction A z' k l‖ ≤ ‖z - z'‖ / (z.im * z'.im) := by
    have := (norm_apply_le_l2_opNorm (greenFunction A z - greenFunction A z') k l).trans
      (hA.norm_greenFunction_sub_greenFunction_le hz.ne' hz'.ne')
    rwa [abs_of_pos hz, abs_of_pos hz'] at this
  have h2 : ‖diagonal (solution s.toKernel a z) k l -
      diagonal (solution s.toKernel a z') k l‖ ≤ ‖z - z'‖ / (z.im * z'.im) := by
    rcases eq_or_ne k l with rfl | h
    · simpa using norm_solution_sub_solution_le (κ := s.toKernel) .of_discrete hz hz' k
    · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ h, sub_zero, norm_zero]
      positivity
  rw [Matrix.sub_apply, Matrix.sub_apply, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (by linarith)

end QVE

end

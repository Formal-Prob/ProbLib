/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.QVE.Measure

import Architect

/-!
# The quadratic vector equation of a variance matrix

A variance matrix gives a quadratic vector equation with zero shift.
We average its spectral measures to obtain the density of states.
Lower bounds on the diagonal control the solution, and upper bounds on the row sums
confine the density of states to a bounded interval.

## Main definitions

* `RandomMatrix.densityOfStates`: the density of states of a variance matrix.
* `RandomMatrix.SolutionBoundedBy`: the solution for a variance matrix is bounded on the upper half-plane.
* `RandomMatrix.SolutionBoundedOn`: the solution is bounded above a set of energies.

## Main statements

* `RandomMatrix.solutionBoundedBy_of_le_diagonal` uses a lower bound on the diagonal.
* `RandomMatrix.densityOfStates_compl_Icc_of_sum_le`: a row sum bound controls the support.

## Tags

quadratic vector equation, variance matrix, density of states
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace RandomMatrix

variable {n : Type*} [Fintype n] [MeasurableSpace n] [DiscreteMeasurableSpace n]

/-- The density of states is the average of the spectral measures for `s.toKernel`.
The kernel replaces negative entries by zero. The average is a probability measure
in positive dimension and the zero measure in dimension zero. -/
@[blueprint "def:matrix-density-of-states"
  (title := /-- The density of states of a variance matrix -/)
  (statement := /-- The density of states of an $N\times N$ matrix $s$ with non-negative entries is the measure of \cref{def:density-of-states} for the kernel of $s$, the shift $0$ and the uniform probability measure on the indices, or the zero measure if $N=0$. For $N>0$ it is $\frac1N\sum_i\rho_i$, where $\rho_i$ is the measure with Stieltjes transform $m_i$ and $m$ solves $-\frac1{m_i(z)}=z+\sum_js_{ij}m_j(z)$. -/)]
noncomputable abbrev densityOfStates (s : Matrix n n ℝ) : Measure ℝ :=
  QVE.densityOfStates s.toKernel 0 (uniformOn Set.univ)

/-- Every component of the solution for `s.toKernel` has modulus at most `Φ` throughout
the upper half-plane. This forces `Φ > 0` in positive dimension. In dimension zero every
bound holds, even a negative one. The kernel replaces negative entries by zero. -/
@[blueprint "def:matrix-solution-bounded"
  (title := /-- A bound for the solution for a variance matrix -/)
  (statement := /-- The solution for an $N\times N$ matrix $s$ with non-negative entries is bounded by $\Phi$ if the solution $m$ of \cref{def:qve-the-solution} for the kernel of $s$ and the shift $0$ satisfies $|m_i(z)|\le\Phi$ for all $i$ and all $z$ with $\operatorname{Im}z>0$. -/)]
abbrev SolutionBoundedBy (s : Matrix n n ℝ) (Φ : ℝ) : Prop :=
  ∀ z : ℂ, 0 < z.im → ∀ i, ‖QVE.solution s.toKernel 0 z i‖ ≤ Φ

/-- The solution for `s.toKernel` has modulus at most `Φ` above the energies in `J`.
Every bound holds if `J` is empty or the dimension is zero. Otherwise `Φ` must be positive.
The kernel replaces negative entries by zero. -/
@[blueprint "def:matrix-solution-bounded-on"
  (title := /-- A bound for the solution above a set of energies -/)
  (statement := /-- The solution for an $N\times N$ matrix $s$ with non-negative entries is bounded by $\Phi$ above $J\subseteq\mathbb R$ if the solution $m$ of \cref{def:qve-the-solution} for the kernel of $s$ and the shift $0$ satisfies $|m_i(z)|\le\Phi$ for all $i$ and all $z$ with $\operatorname{Re}z\in J$ and $\operatorname{Im}z>0$. -/)]
def SolutionBoundedOn (s : Matrix n n ℝ) (J : Set ℝ) (Φ : ℝ) : Prop :=
  ∀ z : ℂ, z.re ∈ J → 0 < z.im → ∀ i, ‖QVE.solution s.toKernel 0 z i‖ ≤ Φ

/-! ### A bound from the diagonal -/

/-- A positive lower bound on the diagonal bounds the solution at every height. -/
@[blueprint "lem:solution-bound-diagonal"
  (title := /-- Solution bound from the diagonal -/)
  (statement := /-- If $s$ is nonnegative and $s_{ii}\ge 1/M$ for $M>0$, its solution is bounded by $\sqrt M$ in the sense of \cref{def:matrix-solution-bounded}. -/)
  (proof := /-- Keep the diagonal term in \cref{lem:qve-im-eq} for \cref{thm:qve-solution-spec}, using \cref{lem:matrix-kernel-integral}. Cancel the positive imaginary part. -/)
  (latexEnv := "lemma")]
theorem solutionBoundedBy_of_le_diagonal {n : Type*} [Fintype n] [MeasurableSpace n]
    [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {M : ℝ} (hM : 0 < M)
    (hs : ∀ i j, 0 ≤ s i j) (hd : ∀ i, 1 / M ≤ s i i) : SolutionBoundedBy s √M := by
  intro z hz i
  let m := QVE.solution s.toKernel 0 z
  have hm := QVE.isSolution_solution s.toKernel (a := 0) measurable_zero hz
  have hi : 0 < (m i).im := hm.im_pos i
  have hsum : s i i * (m i).im ≤ ∑ j, s i j * (m j).im :=
    Finset.single_le_sum (f := fun j ↦ s i j * (m j).im)
      (fun j _ ↦ mul_nonneg (hs i j) (hm.im_pos j).le) (Finset.mem_univ i)
  apply Real.le_sqrt_of_sq_le
  apply (div_le_one hM).mp
  apply le_of_mul_le_mul_right _ hi
  calc
    ‖m i‖ ^ 2 / M * (m i).im = ‖m i‖ ^ 2 * (1 / M * (m i).im) := by ring
    _ ≤ ‖m i‖ ^ 2 * (z.im + ∑ j, s i j * (m j).im) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (hd i) hi.le).trans
        (hsum.trans (le_add_of_nonneg_left hz.le))) (sq_nonneg _)
    _ = 1 * (m i).im := by
      simpa only [Matrix.integral_toKernel hs, smul_eq_mul, one_mul] using (hm.im_eq i).symm

/-! ### Support of the density of states -/

/-- A row sum bound confines the density of states to the interval of radius twice its square root. -/
-- leanbrowse: supporting = support bound for a variance matrix
@[blueprint "lem:matrix-density-of-states-support"
  (title := /-- Support from row sums -/)
  (statement := /-- If $s$ has nonnegative entries and row sums at most $C$, the measure in \cref{def:matrix-density-of-states} vanishes outside $[-2\sqrt C,2\sqrt C]$. -/)
  (proof := /-- Apply \cref{cor:density-of-states-support} using the row masses in \cref{lem:matrix-kernel-mass}. -/)
  (latexEnv := "lemma")]
theorem densityOfStates_compl_Icc_of_sum_le {s : Matrix n n ℝ} {C : ℝ} (hs : ∀ i j, 0 ≤ s i j)
    (hC : ∀ i, ∑ j, s i j ≤ C) : densityOfStates s (Set.Icc (-(2 * √C)) (2 * √C))ᶜ = 0 := by
  simpa only [zero_add] using QVE.densityOfStates_compl_Icc (κ := s.toKernel) (a := 0)
    (A := 0) (M := C) measurable_zero (by simp)
    (fun i ↦ by rw [Matrix.measureReal_toKernel_univ hs]; exact hC i) (uniformOn Set.univ)

end RandomMatrix

end

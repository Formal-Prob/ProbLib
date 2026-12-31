/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Existence
public import ProbLib.QVE.Profile

import Architect

/-!
# Profiles with a bounded solution

`QVE.HasBoundedSolution` collects the assumptions on the profile and shift used in the
regularity, stability and shape theorems. It is the case of `QVE.HasBoundedSolutionOn`
that covers all energies. `QVE.IsBoundedSolution` concerns one function at one parameter.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace QVE

/-- Profile and shift bounds with a solution bound on the open rays above `J`.
For an empty energy set the solution bound is vacuous. On an empty space only positivity of
`ρ` and `L` remains. -/
@[blueprint "def:qve-bounded-lines"
  (title := /-- Bounded solutions above a set of energies -/)
  (statement := /-- Let $\pi$ be a measure on $X$, usually a probability measure. We say that $(\pi,S,a)$ has a bounded solution above $J\subseteq\mathbb R$ with constants $M,A,\rho,L,\Phi$ if $S$ is a profile with bound $M$, \cref{def:qve-profile}, the kernel $\kappa_x(dy)=S_{xy}\,\pi(dy)$ is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, the shift $a$ is measurable with $|a_x|\le A$ for every $x$, and the solution $m$ of \cref{def:qve-the-solution} satisfies $|m_x(z)|\le\Phi$ for every $x$ and every $z$ with $\operatorname{Re}z\in J$ and $\operatorname{Im}z>0$. -/)]
structure HasBoundedSolutionOn {X : Type*} [MeasurableSpace X] (π : Measure X) [SFinite π]
    (S : X → X → ℝ) (a : X → ℝ) (M : ℝ≥0) (A : ℝ) (ρ : ℝ≥0∞) (L : ℕ) (Φ : ℝ)
    (J : Set ℝ) : Prop where
  /-- The profile is symmetric and nonnegative with row norms at most `M`. -/
  isProfile : IsProfile π S M
  /-- After `L` steps the kernel dominates `ρ • π`. -/
  isUniformlyPrimitive : (profileKernel π S).IsUniformlyPrimitive π ρ L
  /-- The shift is measurable. -/
  measurable : Measurable a
  /-- The shift is bounded at every point. -/
  abs_le : ∀ x, |a x| ≤ A
  /-- Common bound on the specified rays. -/
  norm_solution_le : ∀ z : ℂ, z.re ∈ J → 0 < z.im → ∀ x, ‖solution (profileKernel π S) a z x‖ ≤ Φ

/-- The canonical solution is bounded throughout the open upper half-plane.
On an empty space only positivity of `ρ` and `L` remains. -/
@[blueprint "def:qve-bounded-model"
  (title := /-- Profiles with a bounded solution -/)
  (statement := /-- $(\pi,S,a)$ has a bounded solution with constants $M,A,\rho,L,\Phi$ if it has one above $\mathbb R$ with these constants, \cref{def:qve-bounded-lines}. -/)]
abbrev HasBoundedSolution {X : Type*} [MeasurableSpace X] (π : Measure X) [SFinite π]
    (S : X → X → ℝ) (a : X → ℝ) (M : ℝ≥0) (A : ℝ) (ρ : ℝ≥0∞) (L : ℕ) (Φ : ℝ) : Prop :=
  HasBoundedSolutionOn π S a M A ρ L Φ Set.univ

end QVE

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Architect

/-!
# The Airy form with a rough potential

For the Dirichlet problem on the half-line with potential `x + Y′`, integration by parts
writes the rough term as `−2 ∫ Y f f′`, so we can use continuous paths without derivatives.
A threshold for level `k` must strictly bound the energy divided by the mass on a space
of `k + 1` polygons vanishing at zero. Testing every nonzero coefficient vector rules out
dependent families, so this min–max convention counts multiplicities from the bottom.

For continuous `Y`, `Airy.below_eq_smooth` proves that smooth interior tests give the same cuts.
Under `Growth` the noise estimate also explains why completing the core in the norm with
square `∫ (f′² + (1+x)f²)` preserves strict trial inequalities by approximation.
This last observation is the mathematical link to the completed form in Ramírez, Rider and
Virág, *Beta ensembles, stochastic Airy spectrum, and a diffusion* (2011).

## Tags

Tracy–Widom law, stochastic Airy operator, soft edge
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Airy

/-- A compactly supported polygon vanishing on `(-∞, 0]`. The zero function qualifies. -/
@[blueprint "def:tw-test"
  (title := /-- Dirichlet polygons -/)
  (statement := /-- Use continuous compact polygons with finitely many knots, zero for $x\le0$. -/)]
def IsTest (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ HasCompactSupport f ∧ (∀ x ≤ 0, f x = 0) ∧
    ∃ s : Finset ℝ, ∀ a b : ℝ, a < b → (∀ x ∈ Set.Ioo a b, x ∉ s) →
      ∃ p q : ℝ, ∀ x ∈ Set.Icc a b, f x = p * x + q

/-- A finite linear combination. The empty family gives the zero function. -/
@[blueprint "def:tw-combine"
  (title := /-- Trial functions -/)
  (statement := /-- For a finite family $f$ put $f_c=\sum_i c_i f_i$. -/)]
def combine {d : ℕ} (f : Fin d → ℝ → ℝ) (c : Fin d → ℝ) (x : ℝ) : ℝ :=
  ∑ i, c i * f i x

/-- Squared mass on the positive half-line. A nonintegrable square gives zero. -/
@[blueprint "def:tw-mass"
  (title := /-- Squared mass -/)
  (statement := /-- Set $M(f)=\int_0^\infty f^2$. -/)]
def mass (f : ℝ → ℝ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), f x ^ 2

/-- Energy for the integrated noise Y. The integral is zero if undefined. -/
@[blueprint "def:tw-energy"
  (title := /-- Airy form -/)
  (statement := /-- Set $Q_Y(f)=\int_0^\infty (f'^2+xf^2-2Yff')$. -/)]
def energy (Y : ℝ → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), deriv f x ^ 2 + x * f x ^ 2 - 2 * Y x * f x * deriv f x

/-- Thresholds admitting a strict upper bound on a trial space of dimension `k + 1`.
A dependent family cannot witness membership since some nonzero vector gives zero. -/
@[blueprint "def:tw-below"
  (title := /-- Strict variational cut -/)
  (statement := /-- At threshold $t$, some $k+1$ tests of \cref{def:tw-test} must satisfy $Q_Y(f_c)<tM(f_c)$ for every $c\ne0$, using \cref{def:tw-combine,def:tw-energy,def:tw-mass}. -/)]
def below (Y : ℝ → ℝ) (k : ℕ) : Set ℝ :=
  {t | ∃ f : Fin (k + 1) → ℝ → ℝ, (∀ i, IsTest (f i)) ∧
    ∀ c : Fin (k + 1) → ℝ, c ≠ 0 → energy Y (combine f c) < t * mass (combine f c)}

/-- Variational levels counted from the bottom. Empty or unbounded-below cuts give zero. -/
@[blueprint "def:tw-level"
  (title := /-- Airy levels -/)
  (statement := /-- Use the real infimum in \cref{def:tw-below}, zero for an empty or unbounded-below cut. -/)]
def level (Y : ℝ → ℝ) (k : ℕ) : ℝ := sInf (below Y k)

/-- Local oscillation grows at most like the cube root. Negative bounds are impossible. -/
@[blueprint "def:tw-growth"
  (title := /-- Oscillation bound -/)
  (statement := /-- For $x,y\ge0$, $|x-y|<2$ implies $|Y(x)-Y(y)|^3\le A(1+x)$. -/)]
def Growth (A : ℝ) (Y : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → |x - y| < 2 → |Y x - Y y| ^ 3 ≤ A * (1 + x)

end Airy

end

end

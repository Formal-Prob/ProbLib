/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Architect

/-!
# Spectra with a regular right edge

This file fixes the language for the proof of universality at the right edge. All objects are
deterministic sequences `V 0 ≥ V 1 ≥ …` of `N` real numbers, which will be the eigenvalues of a
random matrix.

For `t > 0` let `E` be the minimum of `x ↦ x + t / N * ∑ k, 1 / (x - V k)` over `x > V 0`, and `ξ`
the minimiser. If a Gaussian matrix of variance `t` is added to the diagonal matrix of `V`, the
largest eigenvalues of the sum are expected near `E`, and the proof measures all eigenvalues from
there. The times `t` are of size `N ^ (-3 / 10)`, a little larger than `N ^ (-1 / 3)`. If `V` is
rigid at an edge, `ξ` has distance of order `t ^ 2` from `V 0`. This is larger than the distance
`N ^ (-2 / 3)` between neighbouring eigenvalues at the edge.

## Main definitions

* `RandomMatrix.IsEdgeRigid`: scale bounds and quantile errors for a decreasing sequence.
* `RandomMatrix.edgeVector`: the first m entries for m ≤ N, centred and scaled.
* `RandomMatrix.IsEdgeSaddle`: the critical point `ξ` and the critical value `E`.
* `RandomMatrix.IsRegularSaddle`: the gap and third moment bounds at a saddle.
* `RandomMatrix.edgeDrift`: the weighted sum used for the derivative along an affine path.
* `RandomMatrix.IsEdgeTime`, `RandomMatrix.edgeTolerance`, `RandomMatrix.edgeHeight`: the scales
  of the proof as powers of `N`.

## Tags

random matrix, edge, rigidity, free convolution, universality
-/

@[expose] public section

namespace RandomMatrix

variable {N : ℕ}

/-! ### Sequences near an edge -/

/-- The decreasing sequence `V` follows a density with right edge `e` and scale `γ`: the number
`V k` is where the density `γ ^ (3 / 2) √x / π` at depth `x` puts the quantile `k / N`, up to
`C * (k / N + R)`. The term `C * k / N` allows for the next order of the density at the edge, and
for `k` of order `N` the condition only bounds `V`. The tolerance `R` is an energy. The number `e`
need not be equal to `V 0`. The definition is meant for `C ≥ 1` and `R ≥ 0`; then `γ > 0`. -/
@[blueprint "def:edge-rigid"
  (title := /-- Rigid sequence at an edge -/)
  (statement := /-- Real numbers $V_0\ge\dots\ge V_{N-1}$ are rigid at the right edge $e$ with scale $\gamma\in[C^{-1},C]$ and tolerance $R$ if $\bigl|e-V_k-\frac1\gamma\bigl(\frac{3\pi k}{2N}\bigr)^{2/3}\bigr|\le C\bigl(\frac kN+R\bigr)$ for all $k$. The usual domain is $N>0,C\ge1,R\ge0$. Division by zero gives zero. -/)]
structure IsEdgeRigid (V : Fin N → ℝ) (e γ C R : ℝ) : Prop where
  /-- The sequence is decreasing. -/
  antitone : Antitone V
  /-- The scale is bounded below. -/
  le_scale : 1 / C ≤ γ
  /-- The scale is bounded above. -/
  scale_le : γ ≤ C
  /-- The expansion at the edge. -/
  abs_sub_le : ∀ k : Fin N,
    |e - V k - (3 * Real.pi / 2 * (k / N)) ^ (2 / 3 : ℝ) / γ| ≤ C * (k / N + R)

/-- The first `m` numbers of the sequence `v`, centred at `e` and multiplied by `γ * N ^ (2 / 3)`.
-/
@[blueprint "def:edge-vector"
  (title := /-- Rescaled numbers at an edge -/)
  (statement := /-- For numbers $v_0,\dots,v_{N-1}$ and $m\le N$ this is the vector $\bigl(\gamma N^{2/3}(v_j-e)\bigr)_{j<m}$. -/)]
noncomputable def edgeVector {m : ℕ} (hm : m ≤ N) (e γ : ℝ) (v : Fin N → ℝ) (j : Fin m) : ℝ :=
  γ * (N : ℝ) ^ (2 / 3 : ℝ) * (v (Fin.castLE hm j) - e)

/-! ### The deterministic centre -/

/-- `ξ` is the critical point of `x ↦ x + t / N * ∑ k, 1 / (x - V k)` to the right of all numbers
`V k`, and `E` is the critical value. For `t > 0` and `N > 0` there is exactly one such pair, and
`E` is the minimum. It is the right edge of the free convolution of the empirical measure of `V`
with the semicircle law of variance `t`. For `t ≤ 0` or `N = 0` there is no such pair. -/
@[blueprint "def:edge-saddle"
  (title := /-- Critical point and critical value -/)
  (statement := /-- For $N>0$, numbers $V_0,\dots,V_{N-1}$ and $t>0$ these are the point $\xi>\max_kV_k$ with $\frac tN\sum_k(\xi-V_k)^{-2}=1$ and the value $E=\xi+\frac tN\sum_k(\xi-V_k)^{-1}$. -/)]
structure IsEdgeSaddle (V : Fin N → ℝ) (t ξ E : ℝ) : Prop where
  /-- The critical point is to the right of the sequence. -/
  lt : ∀ k, V k < ξ
  /-- The equation for the critical point. -/
  critical : t / N * ∑ k, 1 / (ξ - V k) ^ 2 = 1
  /-- The critical value. -/
  value : E = ξ + t / N * ∑ k, 1 / (ξ - V k)

/-- A critical point with distance at least `t ^ 2 / A` from the sequence, such that a fixed
fraction of the sum in the critical equation comes from the numbers `V k` with distance of order
`t ^ 2`. The second condition is a lower bound for the second derivative at the critical point. The
definition is meant for `A > 1`: for `A = 1` it forces `t = 1`, and for `A = 0` both bounds hold
trivially, because division by zero gives zero. -/
@[blueprint "def:regular-saddle"
  (title := /-- Regular critical point -/)
  (statement := /-- A critical point $\xi$, \cref{def:edge-saddle}, is regular with constant $A$ if $\xi-V_k\ge t^2/A$ for all $k$ and $\frac{t^3}N\sum_k(\xi-V_k)^{-3}\ge1/A$. These bounds are intended for $A>0$ and are automatic for $A=0$. -/)]
structure IsRegularSaddle (V : Fin N → ℝ) (t ξ E A : ℝ) : Prop extends IsEdgeSaddle V t ξ E where
  /-- The distance from the sequence. -/
  gap : ∀ k, t ^ 2 / A ≤ ξ - V k
  /-- The third inverse moment bound. -/
  third : 1 / A ≤ t ^ 3 / N * ∑ k, 1 / (ξ - V k) ^ 3

/-- The derivative of the critical value at the critical point `ξ` if the sequence `V` moves with
velocity `D`, see `RandomMatrix.hasDerivAt_saddleValue`. It is zero for `N = 0`. -/
@[blueprint "def:edge-drift"
  (title := /-- Velocity of the critical value -/)
  (statement := /-- For real $t,\xi$ and sequences $V,D$ this is $\frac tN\sum_kD_k(\xi-V_k)^{-2}$. -/)]
noncomputable def edgeDrift (V D : Fin N → ℝ) (t ξ : ℝ) : ℝ :=
  t / N * ∑ k, D k / (ξ - V k) ^ 2

/-! ### Scales -/

/-- The time `t` is of order `N ^ (-3 / 10)`, with constant `κ`. The definition is meant for `N > 0`
and `κ ≥ 1`; then `t > 0`. -/
@[blueprint "def:edge-time"
  (title := /-- Times at the edge -/)
  (statement := /-- This says $N^{-3/10}\le\kappa t$ and $t\le\kappa N^{-3/10}$. The time interpretation assumes $N,\kappa>0$. -/)]
def IsEdgeTime (N : ℕ) (κ t : ℝ) : Prop :=
  (N : ℝ) ^ (-3 / 10 : ℝ) ≤ κ * t ∧ t ≤ κ * (N : ℝ) ^ (-3 / 10 : ℝ)

/-- The tolerance `N ^ (-2 / 3 + 1 / 3000)` for the positions of the eigenvalues. -/
@[blueprint "def:edge-tolerance"
  (title := /-- Tolerance at the edge -/)
  (statement := /-- This is $N^{-2/3+1/3000}$. -/)]
noncomputable def edgeTolerance (N : ℕ) : ℝ := (N : ℝ) ^ (-1999 / 3000 : ℝ)

/-- The distance `N ^ (-2 / 3 + 1 / 50)` from the real line at which resolvents are studied. -/
@[blueprint "def:edge-height"
  (title := /-- Height at the edge -/)
  (statement := /-- This is $N^{-2/3+1/50}$. -/)]
noncomputable def edgeHeight (N : ℕ) : ℝ := (N : ℝ) ^ (-97 / 150 : ℝ)

end RandomMatrix

end

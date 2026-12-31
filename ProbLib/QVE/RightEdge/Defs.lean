/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Regularity.Extension
public import ProbLib.QVE.VarianceMatrix

import Architect

/-!
# The right edge of the density of states

The right edge is the largest point of the support of the density of states.
The leading square root term of the density determines the scale `γ`.
For a nonempty symmetric matrix with a positive lower bound on its entries, two positive
vectors certify the edge and give the solution there. The semicircle law of variance one
has edge two and scale one.

## Main definitions

* `RandomMatrix.IsRightEdge`: `e` is the right edge and `γ` is its scale.
* `RandomMatrix.EdgeCertificate`: the real equation and a null vector.
* `RandomMatrix.EdgeBound`: a bound for the solution at the right edge only.

## Tags

quadratic vector equation, density of states, edge, square root singularity
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology

namespace RandomMatrix

/-- The support ends at `e` and `π ρ(e - x) / √x` tends to `γ ^ (3 / 2)` from positive
depths, with `γ > 0`. The support is empty in dimension zero, so there is no right edge. -/
@[blueprint "def:right-edge"
  (title := /-- Right edge and its scale -/)
  (statement := /-- Let $\mu$ be the density of states of a variance matrix, \cref{def:matrix-density-of-states}, and $\rho$ its density on the real line, \cref{def:qve-density-at}. The number $e$ is its right edge with scale $\gamma>0$ if $e$ is the largest point of the support of $\mu$ and $\pi\rho(e-x)/\sqrt x\to\gamma^{3/2}$ as $x\downarrow0$. -/)]
structure IsRightEdge {n : Type*} [Fintype n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
    (s : Matrix n n ℝ) (e γ : ℝ) : Prop where
  /-- `e` is the largest point of the support. -/
  isGreatest : IsGreatest (densityOfStates s).support e
  /-- The scale is positive. -/
  pos : 0 < γ
  /-- The coefficient of the square root. -/
  tendsto_densityAt : Tendsto (fun x : ℝ ↦ Real.pi *
    QVE.densityAt s.toKernel 0 (uniformOn Set.univ) (e - x) / √x) (𝓝[>] 0) (𝓝 (γ ^ (3 / 2 : ℝ)))

/-- A positive solution of the real equation and a positive null vector of its linearisation.
For a nonempty symmetric matrix with a positive entry floor they identify the right edge.
The equations use the original entries, while `toKernel` replaces negative entries by zero.
In dimension zero a certificate exists at every `e`. -/
@[blueprint "def:right-edge-certificate"
  (title := /-- Positive certificate -/)
  (statement := /-- For a finite real square matrix $S$, a certificate at $e$ consists of vectors $u,h>0$ satisfying $1/u+Su=e$ and $Sh=h/u^2$ componentwise. -/)]
structure EdgeCertificate {ι : Type*} [Fintype ι] (S : Matrix ι ι ℝ) (e : ℝ) where
  /-- The positive solution vector. -/
  u : ι → ℝ
  /-- The positive null vector of the linearisation. -/
  h : ι → ℝ
  /-- Positivity of the solution. -/
  pos : ∀ i, 0 < u i
  /-- Positivity of the weights. -/
  weight_pos : ∀ i, 0 < h i
  /-- The real equation. -/
  equation : ∀ i, 1 / u i + ∑ j, S i j * u j = e
  /-- The linearised equation. -/
  linear : ∀ i, ∑ j, S i j * h j = h i / (u i) ^ 2

/-- Some certificate at `e` has solution vector bounded by `Φ`. For a nonempty symmetric
matrix with a positive entry floor this bounds the solution at the right edge.
In positive dimension `Φ` must be positive. In dimension zero every `e` and `Φ` work. -/
@[blueprint "def:edge-bound"
  (title := /-- Bound at the right edge -/)
  (statement := /-- A finite real square matrix $S$ satisfies the edge bound $\Phi$ at $e$ if there is a certificate $(u,h)$ at $e$, \cref{def:right-edge-certificate}, with $u_i\le\Phi$ for all $i$. -/)]
def EdgeBound {ι : Type*} [Fintype ι] (S : Matrix ι ι ℝ) (e Φ : ℝ) : Prop :=
  ∃ c : EdgeCertificate S e, ∀ i, c.u i ≤ Φ

end RandomMatrix

end

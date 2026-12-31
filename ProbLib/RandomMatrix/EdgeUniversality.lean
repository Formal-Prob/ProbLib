/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.EdgeUniversality.Comparison
public import ProbLib.RandomMatrix.EdgeUniversality.Coupling
public import ProbLib.RandomMatrix.EdgeUniversality.Defs
public import ProbLib.RandomMatrix.EdgeUniversality.DiagonalLaw
public import ProbLib.RandomMatrix.EdgeUniversality.EdgeSpacing
public import ProbLib.RandomMatrix.EdgeUniversality.EigenvalueDerivatives
public import ProbLib.RandomMatrix.EdgeUniversality.EigenvalueRegularization
public import ProbLib.RandomMatrix.EdgeUniversality.Energy
public import ProbLib.RandomMatrix.EdgeUniversality.EnergyBounds
public import ProbLib.RandomMatrix.EdgeUniversality.EnergyIdentity
public import ProbLib.RandomMatrix.EdgeUniversality.ExteriorLaw
public import ProbLib.RandomMatrix.EdgeUniversality.ExteriorTrace
public import ProbLib.RandomMatrix.EdgeUniversality.GaussianComparison
public import ProbLib.RandomMatrix.EdgeUniversality.GaussianDivisible
public import ProbLib.RandomMatrix.EdgeUniversality.GaussianReference
public import ProbLib.RandomMatrix.EdgeUniversality.Matching
public import ProbLib.RandomMatrix.EdgeUniversality.Outlier
public import ProbLib.RandomMatrix.EdgeUniversality.Regularity
public import ProbLib.RandomMatrix.EdgeUniversality.ResolventDifference
public import ProbLib.RandomMatrix.EdgeUniversality.Rigidity
public import ProbLib.RandomMatrix.EdgeUniversality.Saddle
public import ProbLib.RandomMatrix.EdgeUniversality.SaddleDerivative
public import ProbLib.RandomMatrix.EdgeUniversality.ScalarStability
public import ProbLib.RandomMatrix.EdgeUniversality.Schur
public import ProbLib.RandomMatrix.EdgeUniversality.Segment
public import ProbLib.RandomMatrix.EdgeUniversality.TopLabels
public import ProbLib.RandomMatrix.EdgeUniversality.Unclip
public import ProbLib.RandomMatrix.EdgeUniversality.Velocity

/-!
# Universality of the largest eigenvalues

Let `e` be the right edge of the density of states of a Wigner-type matrix `H` and `γ` its scale.
For fixed `m`, the numbers `γ * N ^ (2 / 3) * (λ_j(H) - e)`, `j < m`, have asymptotically the same
joint law as `N ^ (2 / 3) * (λ_j(G) - 2)` for a GOE or GUE matrix `G` of the same size and symmetry
class. The main theorem is `RandomMatrix.exists_forall_abs_integral_edge_sub_le` in
`GaussianComparison`.

First part, a matrix with a small Gaussian part, `GaussianDivisible`:

* `Defs`, `Saddle`, `SaddleDerivative`, `Segment`: the critical point that gives the position of the
  edge.
* `ScalarStability`, `Schur`, `DiagonalLaw`: the Green function there.
* `EnergyIdentity`, `EnergyBounds`, `Energy`, `Velocity`, `Coupling`: the coupling of two spectra
  with the same Gaussian part.
* `ExteriorLaw`, `EdgeSpacing`, `Rigidity`: the largest eigenvalues are close to their predicted
  positions.
* `ExteriorTrace`, `Matching`, `GaussianReference`, `Unclip`: the hypotheses of the coupling, and
  the reference matrix.

Second part, removal of the Gaussian part, `Comparison`:

* `TopLabels`, `Regularity`: the probabilistic input.
* `EigenvalueRegularization`, `ResolventDifference`, `EigenvalueDerivatives`: the deterministic
  estimates.

`Outlier` shows that the bound at the edge cannot be omitted: one exceptional row of the variance
matrix can move the edge far above the second eigenvalue.
-/

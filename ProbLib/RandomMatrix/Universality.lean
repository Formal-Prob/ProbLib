/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.Universality.BulkRigidity
public import ProbLib.RandomMatrix.Universality.BulkUniversality
public import ProbLib.RandomMatrix.Universality.CouplingPath
public import ProbLib.RandomMatrix.Universality.CouplingVelocity
public import ProbLib.RandomMatrix.Universality.DeformedEquation
public import ProbLib.RandomMatrix.Universality.DeformedExpectation
public import ProbLib.RandomMatrix.Universality.DeformedLaw
public import ProbLib.RandomMatrix.Universality.DeformedMoment
public import ProbLib.RandomMatrix.Universality.DeformedStability
public import ProbLib.RandomMatrix.Universality.EigenvalueRegularization
public import ProbLib.RandomMatrix.Universality.EigenvalueSpacing
public import ProbLib.RandomMatrix.Universality.EigenvectorConcentration
public import ProbLib.RandomMatrix.Universality.FarField
public import ProbLib.RandomMatrix.Universality.GapComparison
public import ProbLib.RandomMatrix.Universality.GaussianDivisible
public import ProbLib.RandomMatrix.Universality.GaussianPartRemoval
public import ProbLib.RandomMatrix.Universality.GaussianRigidity
public import ProbLib.RandomMatrix.Universality.InterpolationGaps
public import ProbLib.RandomMatrix.Universality.LabelComparison
public import ProbLib.RandomMatrix.Universality.LabelPadding
public import ProbLib.RandomMatrix.Universality.LocalDensity
public import ProbLib.RandomMatrix.Universality.ResolventPair
public import ProbLib.RandomMatrix.Universality.ResolventPairBound
public import ProbLib.RandomMatrix.Universality.StaticCoupling
public import ProbLib.RandomMatrix.Universality.WeakQUE

/-!
# Universality in the bulk

The gaps between neighbouring eigenvalues in the bulk, scaled by the density, are distributed as for
the Gaussian ensemble of the same symmetry class, up to an error that vanishes as a power of `N`.
The theorems compare expectations of bounded Lipschitz functions of the gaps at finite `N`. The
existence of a limit for the Gaussian ensembles is not proved here. The main theorems are
`RandomMatrix.exists_forall_abs_integral_gap_sub_le` and
`RandomMatrix.exists_forall_abs_integral_gap_label_sub_le` in `BulkUniversality`.

The proof has three steps.

1. `BulkRigidity`: the eigenvalues are close to their predicted positions, from the local law.
2. `StaticCoupling`, `GapComparison`, `GaussianDivisible`: universality for matrices with a small
   Gaussian part, by a coupling at one time. The files `Deformed*`, `ResolventPair*`, `WeakQUE` and
   `FarField` serve this step.
3. `LabelComparison`, `GaussianPartRemoval`: the Gaussian part is removed by a comparison along an
   interpolation.
-/

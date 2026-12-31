/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.DeterministicEquivalent.Basic
public import ProbLib.RandomMatrix.DeterministicEquivalent.Calculus
public import ProbLib.RandomMatrix.DeterministicEquivalent.EffectiveRidge
public import ProbLib.RandomMatrix.DeterministicEquivalent.LeaveOneOut
public import ProbLib.RandomMatrix.DeterministicEquivalent.RealData
public import ProbLib.RandomMatrix.DeterministicEquivalent.ResolventSquare
public import ProbLib.RandomMatrix.DeterministicEquivalent.Ridge
public import ProbLib.RandomMatrix.DeterministicEquivalent.RidgeScale
public import ProbLib.RandomMatrix.DeterministicEquivalent.SampleCovariance
public import ProbLib.RandomMatrix.DeterministicEquivalent.SpectralDistribution
public import ProbLib.RandomMatrix.DeterministicEquivalent.TwoResolvent

/-!
# Deterministic equivalents

A deterministic matrix that replaces a random resolvent in the limit, in traces against
deterministic matrices of bounded trace norm. This includes bilinear forms in deterministic vectors
of bounded length, `RandomMatrix.AsymptoticallyEquivalentInProb.bilinear`, and normalised traces,
`RandomMatrix.AsymptoticallyEquivalentInProb.normalizedTrace`.

* `Basic`, `Calculus`: the relation `RandomMatrix.AsymptoticallyEquivalentInProb` and its rules.
* `SampleCovariance`: the resolvent of a sample covariance matrix, with a rate.
* `TwoResolvent`, `ResolventSquare`: products of two resolvents.
* `SpectralDistribution`: the Marchenko–Pastur law.
* `EffectiveRidge`, `Ridge`: the risk of ridge regression.
* `RealData`: the same for real matrices.
-/

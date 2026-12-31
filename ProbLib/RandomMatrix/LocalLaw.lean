/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.LocalLaw.Bulk
public import ProbLib.RandomMatrix.LocalLaw.CentredInverse
public import ProbLib.RandomMatrix.LocalLaw.ConstantNorm
public import ProbLib.RandomMatrix.LocalLaw.Continuity
public import ProbLib.RandomMatrix.LocalLaw.Counting
public import ProbLib.RandomMatrix.LocalLaw.CountingUniform
public import ProbLib.RandomMatrix.LocalLaw.CubicBootstrap
public import ProbLib.RandomMatrix.LocalLaw.CubicContinuity
public import ProbLib.RandomMatrix.LocalLaw.Delocalization
public import ProbLib.RandomMatrix.LocalLaw.ErrorBounds
public import ProbLib.RandomMatrix.LocalLaw.Examples
public import ProbLib.RandomMatrix.LocalLaw.FluctuationAveraging
public import ProbLib.RandomMatrix.LocalLaw.FullLaw
public import ProbLib.RandomMatrix.LocalLaw.GapSize
public import ProbLib.RandomMatrix.LocalLaw.GeneralizedWigner
public import ProbLib.RandomMatrix.LocalLaw.IsotropicBootstrap
public import ProbLib.RandomMatrix.LocalLaw.IsotropicDelocalization
public import ProbLib.RandomMatrix.LocalLaw.IsotropicDerivBound
public import ProbLib.RandomMatrix.LocalLaw.IsotropicDerivative
public import ProbLib.RandomMatrix.LocalLaw.IsotropicGoodEvent
public import ProbLib.RandomMatrix.LocalLaw.IsotropicLargeParameter
public import ProbLib.RandomMatrix.LocalLaw.IsotropicLaw
public import ProbLib.RandomMatrix.LocalLaw.IsotropicMoment
public import ProbLib.RandomMatrix.LocalLaw.IsotropicMomentBound
public import ProbLib.RandomMatrix.LocalLaw.IsotropicOfDiagonal
public import ProbLib.RandomMatrix.LocalLaw.LargeDeviation
public import ProbLib.RandomMatrix.LocalLaw.LargeHeight
public import ProbLib.RandomMatrix.LocalLaw.LargeParameter
public import ProbLib.RandomMatrix.LocalLaw.LinearStability
public import ProbLib.RandomMatrix.LocalLaw.NoEigenvalues
public import ProbLib.RandomMatrix.LocalLaw.OutsideLaw
public import ProbLib.RandomMatrix.LocalLaw.Rigidity
public import ProbLib.RandomMatrix.LocalLaw.RigidityEdge
public import ProbLib.RandomMatrix.LocalLaw.RigidityError
public import ProbLib.RandomMatrix.LocalLaw.RigidityOneMatrix
public import ProbLib.RandomMatrix.LocalLaw.SelfConsistent
public import ProbLib.RandomMatrix.LocalLaw.SpectrumCounting
public import ProbLib.RandomMatrix.LocalLaw.Uniform
public import ProbLib.RandomMatrix.LocalLaw.WholeSpectrum

/-!
# Local laws

The Green function of a Wigner-type matrix is close to the solution of the quadratic vector equation
down to the scale of single eigenvalues. The assumptions are those of
`RandomMatrix.IsPrimitiveWignerType`.

Start with `Examples`, which applies the theorems to concrete matrices.

In the bulk: `Bulk` for the law, `Uniform` for all spectral parameters with
`N ^ (-1 + γ) ≤ Im z ≤ T` at once, `Rigidity` and `Delocalization` for eigenvalues and eigenvectors.
If all variances are at least `c / N`, then `RandomMatrix.IsPrimitiveWignerType.of_div_card_le`
gives the assumptions.

On the whole spectrum, for a bounded solution: `FullLaw`, `NoEigenvalues`, `CountingUniform`,
`RigidityEdge`, `IsotropicLaw` and `IsotropicDelocalization`.

`GeneralizedWigner`: variances with equal row sums, where nothing is assumed on the solution.

`LinearStability`: the local law from linear stability of the quadratic vector equation on a
vertical line. This route needs no primitivity and applies to models that the other theorems do not
cover.

The other files are steps of the proofs. `SelfConsistent`, `FluctuationAveraging` and `Continuity`
are the three main ones.
-/

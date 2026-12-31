/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Gaussian.Chi
public import ProbLib.Probability.Gaussian.ChiTransport
public import ProbLib.Probability.Gaussian.Comparison
public import ProbLib.Probability.Gaussian.CovarianceFormula
public import ProbLib.Probability.Gaussian.EigenvalueConcentration
public import ProbLib.Probability.Gaussian.EntryDeriv
public import ProbLib.Probability.Gaussian.Generator
public import ProbLib.Probability.Gaussian.Gordon
public import ProbLib.Probability.Gaussian.HermitianExistence
public import ProbLib.Probability.Gaussian.HermitianMatrix
public import ProbLib.Probability.Gaussian.HermitianNorm
public import ProbLib.Probability.Gaussian.HermitianOrnsteinUhlenbeck
public import ProbLib.Probability.Gaussian.HermitianPoincare
public import ProbLib.Probability.Gaussian.IntegrationByParts
public import ProbLib.Probability.Gaussian.LinearProcess
public import ProbLib.Probability.Gaussian.NormMean
public import ProbLib.Probability.Gaussian.OrnsteinUhlenbeck
public import ProbLib.Probability.Gaussian.Poincare
public import ProbLib.Probability.Gaussian.QuadraticForm
public import ProbLib.Probability.Gaussian.ResolventEntryDeriv
public import ProbLib.Probability.Gaussian.SudakovFernique
public import ProbLib.Probability.Gaussian.WignerMatrix

/-!
# Gaussian vectors and Gaussian Hermitian matrices

* `IntegrationByParts`, `CovarianceFormula`, `Poincare`: calculus of Gaussian measures, and
  concentration of Lipschitz functions.
* `Comparison`, `SudakovFernique`, `Gordon`: comparison of Gaussian vectors with different
  covariances. The case of one row in Gordon's inequality is Slepian's inequality.
* `HermitianMatrix`, `HermitianExistence`: Gaussian Hermitian matrices with given covariances. The
  Gaussian unitary and orthogonal ensembles are special cases, see `ProbLib.RandomMatrix.Model`.
* `OrnsteinUhlenbeck`, `HermitianOrnsteinUhlenbeck`, `Generator`: heat and Ornstein–Uhlenbeck
  semigroups.
* `Chi`, `ChiTransport`: the chi distribution, and a coupling with a normal variable.
-/

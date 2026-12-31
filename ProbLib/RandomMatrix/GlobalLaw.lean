/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.GlobalLaw.ApproximateEquation
public import ProbLib.RandomMatrix.GlobalLaw.EmpiricalLaw
public import ProbLib.RandomMatrix.GlobalLaw.ProfileLaw
public import ProbLib.RandomMatrix.GlobalLaw.Semicircle
public import ProbLib.RandomMatrix.GlobalLaw.TraceComparison
public import ProbLib.RandomMatrix.GlobalLaw.TraceConcentration

/-!
# Global laws

* `EmpiricalLaw`: the empirical spectral measure is asymptotic to the density of states of the
  variance matrix, `RandomMatrix.weaklyAsymptoticInProb_empiricalSpectralMeasure`. The variances
  need no limit.
* `Semicircle`: the semicircle law.
* `ProfileLaw`: variances sampled from a fixed profile.
* `ApproximateEquation`, `TraceConcentration`, `TraceComparison`: the steps of the proof.
-/

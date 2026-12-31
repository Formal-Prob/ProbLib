/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis
public import ProbLib.LinearAlgebra
public import ProbLib.Operator
public import ProbLib.Probability
public import ProbLib.QVE
public import ProbLib.RandomMatrix

/-!
# ProbLib

Probability theory that is not, or not yet, in Mathlib. Version 0.1.0 covers random matrix theory and
what it needs. Every folder has a module of the same name that imports the folder and says what it
contains and where to start. Import the smallest one that you need, or a single file.

* `ProbLib.Analysis`, `ProbLib.LinearAlgebra`, `ProbLib.Operator`, `ProbLib.Probability`: general results.
  The only random matrices there are Gaussian Hermitian matrices, as examples of Gaussian vectors.
* `ProbLib.QVE`: the quadratic vector equation.
* `ProbLib.RandomMatrix`: models, global and local laws, deterministic equivalents, Dyson Brownian
  motion and universality.
-/

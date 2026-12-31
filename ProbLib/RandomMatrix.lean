/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.DeterministicEquivalent
public import ProbLib.RandomMatrix.DysonBrownian
public import ProbLib.RandomMatrix.EdgeUniversality
public import ProbLib.RandomMatrix.GlobalLaw
public import ProbLib.RandomMatrix.LocalLaw
public import ProbLib.RandomMatrix.Model
public import ProbLib.RandomMatrix.MomentMethod
public import ProbLib.RandomMatrix.Spectral
public import ProbLib.RandomMatrix.TracyWidom
public import ProbLib.RandomMatrix.Tridiagonal
public import ProbLib.RandomMatrix.Universality

/-!
# Random matrices

Hermitian matrices with independent entries of different variances, sample covariance matrices, and
Dyson Brownian motion.

* `ProbLib.RandomMatrix.Model`: the definitions of the models. Start here.
* `ProbLib.RandomMatrix.Spectral`: the empirical spectral measure and counting of eigenvalues.
* `ProbLib.RandomMatrix.GlobalLaw`: convergence of the spectral measure, by the resolvent method.
* `ProbLib.RandomMatrix.MomentMethod`: moments of the spectral measure, and the norm.
* `ProbLib.RandomMatrix.DeterministicEquivalent`: sample covariance matrices and ridge regression.
* `ProbLib.RandomMatrix.LocalLaw`: the Green function down to the scale of single eigenvalues.
* `ProbLib.RandomMatrix.DysonBrownian`: the eigenvalues of a matrix-valued Brownian motion.
* `ProbLib.RandomMatrix.Universality`: universality of the gaps in the bulk.
* `ProbLib.RandomMatrix.EdgeUniversality`: comparison of the largest eigenvalues.
* `ProbLib.RandomMatrix.Tridiagonal`: tridiagonal models of the GOE and the GUE.
* `ProbLib.RandomMatrix.TracyWidom`: the limit law of the largest eigenvalues.

`ProbLib.RandomMatrix.LocalLaw.Examples` shows how to apply the main theorems.
-/

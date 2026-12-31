/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.MomentMethod.EntrywiseLaw
public import ProbLib.RandomMatrix.MomentMethod.NormBound
public import ProbLib.RandomMatrix.MomentMethod.RowBound
public import ProbLib.RandomMatrix.MomentMethod.TraceMoments

/-!
# The method of moments

Moments of the spectral measure as sums over walks. The Green function is not used.

* `RowBound`, `EntrywiseLaw`: entries of powers of the matrix.
* `TraceMoments`: moments of the spectral measure.
* `NormBound`: the norm is at most `N ^ ε`.
-/

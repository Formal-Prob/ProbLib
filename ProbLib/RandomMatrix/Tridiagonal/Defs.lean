/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Jacobi
public import ProbLib.Probability.Gaussian.Chi

import Architect

/-!
# The tridiagonal model of Dumitriu and Edelman

For positive integer β these are the normalized Hermite coefficients of Dumitriu and Edelman.
At site `i` counting from one, the diagonal has variance `2/(βN)` and the independent radius
is a chi variable with `β(N−i)` degrees of freedom divided by `√(βN)`.
For other positive β only the degrees use the truncated integer part `⌊β⌋₊`.
In particular every radius vanishes at β = 1/2, so this construction does not give the
general β-Hermite model.

## References

* [I. Dumitriu, A. Edelman, *Matrix models for beta ensembles*]

## Tags

Tracy–Widom law, stochastic Airy operator, soft edge
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory

namespace RandomMatrix

/-- Law of the diagonal and radius with `r` sites to the right. At `r = 0` the radius is zero.
If the variance scale has nonpositive denominator both entries are zero. -/
@[blueprint "def:tw-pair"
  (title := /-- One row -/)
  (statement := /-- For $r$ remaining sites use independent $N(0,2/(\beta N))$ and $\chi_{\lfloor\beta\rfloor_+ r}/\sqrt{\beta N}$ from \cref{def:tw-chi}, with both coordinates zero if $\beta N\le0$. -/)]
def Tridiagonal.pairLaw (β : ℝ) (N r : ℕ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 (2 / (β * N)).toNNReal).prod
    ((chiLaw (⌊β⌋₊ * r)).map fun x ↦ x / √(β * N))

/-- Independent Gaussian diagonals and scaled chi radii with a zero last radius.
Size zero gives the empty product. For nonpositive beta both coordinates vanish. -/
@[blueprint "def:tw-rows"
  (title := /-- Hermite tridiagonal law -/)
  (statement := /-- Use independent pairs in \cref{def:tw-row}. At site $i$ counting from one, take the law of \cref{def:tw-pair} with $N-i$ remaining sites. -/)]
def hermiteRows (β : ℝ) (N : ℕ) : Measure (JacobiRow N) :=
  Measure.pi fun i : Fin N ↦ Tridiagonal.pairLaw β N (N - (i.val + 1))

end RandomMatrix

end

end

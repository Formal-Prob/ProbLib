/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed

import Architect

/-!
# The Borel structure of a normed space of matrices

Mathlib shows that the product sigma-algebra on matrices is the Borel sigma-algebra of the product
topology. The topology that comes from the entrywise supremum norm is the same one, but this is not
visible for instance search. The instances in this file are active under
`open scoped Matrix.Norms.Elementwise`, together with the norm. They make the theory of Gaussian
measures on separable Banach spaces available for matrices.

## Main statements

* `Matrix.Norms.Elementwise.borelSpace`, `Matrix.Norms.Elementwise.secondCountableTopology`.

## Tags

matrix, Borel sigma-algebra, second countable
-/

@[expose] public section

namespace Matrix

/-- Spaces of matrices are second countable for the product topology. -/
@[blueprint "lem:matrix-second-countable"
  (title := /-- Matrices form a second countable space -/)
  (statement := /-- Matrices with entries in a second countable space form a second countable space for the product topology. -/)
  (proof := /-- This holds for countable products. -/)
  (latexEnv := "lemma")]
instance instSecondCountableTopology {m n α : Type*} [Countable m] [Countable n]
    [TopologicalSpace α] [SecondCountableTopology α] : SecondCountableTopology (Matrix m n α) :=
  inferInstanceAs <| SecondCountableTopology (m → n → α)

namespace Norms.Elementwise

variable {m n α : Type*} [Fintype m] [Fintype n] [NormedAddCommGroup α] [SecondCountableTopology α]

/-- Spaces of matrices are second countable for the entrywise supremum norm. -/
@[blueprint "lem:matrix-norm-second-countable"
  (title := /-- Second countability for the norm -/)
  (statement := /-- Matrices with entries in a separable normed space form a second countable space for the entrywise supremum norm. -/)
  (proof := /-- The norm induces the product topology. -/)
  (latexEnv := "lemma")]
theorem secondCountableTopology : @SecondCountableTopology (Matrix m n α)
    (PseudoMetricSpace.toUniformSpace (α := Matrix m n α)).toTopologicalSpace :=
  inferInstanceAs <| SecondCountableTopology (m → n → α)

/-- The product sigma-algebra on matrices is the Borel sigma-algebra of the entrywise supremum
norm. -/
@[blueprint "lem:matrix-norm-borel"
  (title := /-- The Borel sets for the norm -/)
  (statement := /-- For matrices with entries in a separable normed space the product $\sigma$-algebra is the Borel $\sigma$-algebra of the entrywise supremum norm. -/)
  (proof := /-- The norm induces the product topology, and the statement is known for countable products. -/)
  (latexEnv := "lemma")]
theorem borelSpace [MeasurableSpace α] [BorelSpace α] : @BorelSpace (Matrix m n α)
    (PseudoMetricSpace.toUniformSpace (α := Matrix m n α)).toTopologicalSpace _ :=
  inferInstanceAs <| BorelSpace (m → n → α)

attribute [scoped instance] secondCountableTopology borelSpace

end Norms.Elementwise

end Matrix

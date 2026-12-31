/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Kernel.UniformlyPrimitive
public import ProbLib.RandomMatrix.Model.WignerType

import Architect

/-!
# Wigner-type matrices with a primitive variance matrix

The local laws in the bulk are proved for Hermitian random matrices with centred entries independent up to symmetry,
variances at most `C / N`, moments bounded relative to the variances, and a variance matrix with a power
whose entries are at least `p / N`. We collect these assumptions in one predicate.

The laws have constants and thresholds that are chosen before the matrix. To get them from statements
about families, we use the type of all matrices with given constants as an index.

## Main definitions

* `RandomMatrix.IsPrimitiveWignerType`: the assumptions.
* `RandomMatrix.PrimitiveWignerIndex`: the type of all such matrices with given constants.

## Main statements

* `RandomMatrix.IsPrimitiveWignerType.of_div_card_le`: variances between `p / N` and `C / N`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017]

## Tags

random matrix, Wigner-type matrix, uniform primitivity
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open Matrix (IsFlat)

namespace RandomMatrix

universe u v

/-- The random matrix `H` is of Wigner type, its variances are at most `C / N`, the entries of the
`L`-th power of its variance matrix are at least `p / N`, where `p > 0` and `L ≥ 1`, and its moments are
bounded by `μ` relative to the variances. In dimension `0` this says that `p > 0`, that `L ≥ 1` and that
`P` is a probability measure. -/
@[blueprint "def:primitive-wigner-type"
  (title := /-- Wigner-type matrix with a primitive variance matrix -/)
  (statement := /-- Let $C\in\mathbb R$, $p>0$, $L\ge1$ and $\mu=(\mu_k)_{k\in\mathbb N}$. A random $N\times N$ matrix $H$ is a primitive Wigner-type matrix with constants $C,p,L,\mu$ if it is of Wigner type, \cref{def:wigner-type}, its variance matrix $s$, \cref{def:variance-matrix}, satisfies $s_{ij}\le C/N$, \cref{def:flat}, and $(s^L)_{ij}\ge p/N$, \cref{def:matrix-uniformly-primitive}, for all $i,j$, and its moments are bounded by $\mu$ relative to the variances, \cref{def:relative-moment-bounds}. -/)]
structure IsPrimitiveWignerType {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] (H : Ω → Matrix n n ℂ) (P : Measure Ω) (C p : ℝ) (L : ℕ) (μ : ℕ → ℝ) :
    Prop where
  /-- The matrix is Hermitian, with centred entries independent up to symmetry. -/
  isWignerType : IsWignerType H P
  /-- The variances are at most `C / N`. -/
  isFlat : IsFlat (varianceMatrix H P) C
  /-- The entries of the `L`-th power of the variance matrix are at least `p / N`. -/
  isUniformlyPrimitive : (varianceMatrix H P).IsUniformlyPrimitive p L
  /-- The moments are bounded relative to the variances. -/
  moments : HasRelativeMomentBounds H P μ

/-- Wigner-type matrices whose variances lie between `p / N` and `C / N` satisfy the assumptions with
`L = 1`. -/
@[blueprint "lem:primitive-wigner-type-lower-bound"
  (title := /-- Variances of the same order -/)
  (statement := /-- Let $H$ be of Wigner type with $\frac pN\le s_{ij}\le\frac CN$ for all $i,j$, where $p>0$, and with moments bounded by $\mu$ relative to the variances. Then $H$ satisfies \cref{def:primitive-wigner-type} with constants $C,p,1,\mu$. -/)
  (proof := /-- The first power of $s$ is $s$. -/)
  (latexEnv := "lemma")]
theorem IsPrimitiveWignerType.of_div_card_le {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {H : Ω → Matrix n n ℂ} {P : Measure Ω} {C p : ℝ} {μ : ℕ → ℝ} (hp : 0 < p)
    (hW : IsWignerType H P) (hC : IsFlat (varianceMatrix H P) C)
    (h : ∀ i j, p / Fintype.card n ≤ varianceMatrix H P i j)
    (hμ : HasRelativeMomentBounds H P μ) : IsPrimitiveWignerType H P C p 1 μ :=
  ⟨hW, hC, ⟨hp, one_ne_zero, by simpa using h⟩, hμ⟩

/-- The type of all primitive Wigner-type matrices with given constants. A theorem about families,
applied to the family indexed by this type, is a theorem about one matrix with a threshold that is chosen
before the matrix. It only serves as an index in such proofs. -/
-- leanbrowse: supporting = index type
@[blueprint "def:primitive-wigner-type-bundled"
  (title := /-- The type of all primitive Wigner-type matrices -/)
  (statement := /-- For given constants, the type of all random matrices, on any finite index set and any probability space, that satisfy \cref{def:primitive-wigner-type}. -/)]
structure PrimitiveWignerIndex (C p : ℝ) (L : ℕ) (μ : ℕ → ℝ) where
  /-- The index type of the matrix. -/
  n : Type u
  /-- The sample space. -/
  Ω : Type v
  [fintype : Fintype n]
  [decidableEq : DecidableEq n]
  [measurableSpace : MeasurableSpace n]
  [discreteMeasurableSpace : DiscreteMeasurableSpace n]
  [measurableSpaceΩ : MeasurableSpace Ω]
  /-- The probability measure. -/
  P : Measure Ω
  /-- The random matrix. -/
  H : Ω → Matrix n n ℂ
  /-- The assumptions hold. -/
  prop : IsPrimitiveWignerType H P C p L μ

attribute [instance] PrimitiveWignerIndex.fintype PrimitiveWignerIndex.decidableEq
  PrimitiveWignerIndex.measurableSpace PrimitiveWignerIndex.discreteMeasurableSpace
  PrimitiveWignerIndex.measurableSpaceΩ

end RandomMatrix

end

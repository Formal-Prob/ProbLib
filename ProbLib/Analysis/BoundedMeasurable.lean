/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Architect
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# The algebra of bounded measurable functions

The bounded measurable functions `X → ℂ` with the supremum norm form a commutative Banach algebra.
This file defines it as a closed subalgebra of `ℓ^∞(X)`.

## Main definitions

* `MeasureTheory.BoundedMeasurable`: the algebra.
* `MeasureTheory.toBounded`: the element given by a function.
-/

@[expose] public section

noncomputable section

open Filter
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {π : Measure X}

/-- The bounded measurable functions as a subalgebra of `ℓ^∞(X)`. -/
@[blueprint "def:bounded-measurable-subalgebra"
  (title := /-- Bounded measurable functions as a subalgebra -/)
  (statement := /-- For a measurable space $X$ the measurable functions form a subalgebra of $\ell^\infty(X;\mathbb C)$. -/)]
def boundedMeasurable (X : Type*) [MeasurableSpace X] : Subalgebra ℂ (lp (fun _ : X ↦ ℂ) ∞) where
  carrier := {u | Measurable (u : X → ℂ)}
  mul_mem' := fun hu hv ↦ Measurable.mul hu hv
  add_mem' := fun hu hv ↦ Measurable.add hu hv
  algebraMap_mem' := fun c ↦ (measurable_const : Measurable fun _ : X ↦ c)

/-- The algebra of bounded measurable complex functions with the supremum norm. -/
@[blueprint "def:bounded-measurable"
  (title := /-- Bounded measurable functions -/)
  (statement := /-- For a measurable space $X$ let $\mathcal B(X)$ be the algebra of bounded measurable functions $X\to\mathbb C$ with the supremum norm, \cref{def:bounded-measurable-subalgebra}. -/)]
def BoundedMeasurable (X : Type*) [MeasurableSpace X] : Type _ := boundedMeasurable X

namespace BoundedMeasurable

/-- The algebra is a commutative normed ring. -/
@[blueprint "lem:bounded-measurable-ring"
  (title := /-- Normed ring -/)
  (statement := /-- The algebra $\mathcal B(X)$ of \cref{def:bounded-measurable} is a commutative normed ring. -/)
  (proof := /-- It is a subring of $\ell^\infty(X)$. -/)
  (latexEnv := "lemma")]
instance : NormedCommRing (BoundedMeasurable X) :=
  SubringClass.toNormedCommRing (boundedMeasurable X)

/-- The algebra is a normed algebra. -/
@[blueprint "lem:bounded-measurable-algebra"
  (title := /-- Normed algebra -/)
  (statement := /-- The algebra $\mathcal B(X)$ of \cref{def:bounded-measurable} is a normed algebra over $\mathbb C$. -/)
  (proof := /-- It is a subalgebra of $\ell^\infty(X)$. -/)
  (latexEnv := "lemma")]
instance : NormedAlgebra ℂ (BoundedMeasurable X) :=
  Subalgebra.toNormedAlgebra (boundedMeasurable X)

/-- The algebra of bounded measurable functions is complete. -/
@[blueprint "lem:bounded-measurable-complete"
  (title := /-- Completeness -/)
  (statement := /-- The algebra $\mathcal B(X)$ of \cref{def:bounded-measurable} is a Banach space. -/)
  (proof := /-- Uniform limits of sequences of measurable functions are measurable, so it is a closed subspace of $\ell^\infty(X)$. -/)
  (latexEnv := "lemma")]
instance : CompleteSpace (BoundedMeasurable X) := by
  have hc : IsClosed (boundedMeasurable X : Set (lp (fun _ : X ↦ ℂ) ∞)) := by
    refine isClosed_of_closure_subset fun u hu ↦ ?_
    obtain ⟨s, hs, hsu⟩ := mem_closure_iff_seq_limit.1 hu
    refine measurable_of_tendsto_metrizable (f := fun i ↦ (s i : X → ℂ)) hs
      (tendsto_pi_nhds.2 fun x ↦ ?_)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 hsu))
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (s i - u) x
  exact hc.completeSpace_coe

/-- The function underlying an element of the algebra. -/
@[blueprint "def:bounded-measurable-coe"
  (title := /-- Underlying function -/)
  (statement := /-- An element of $\mathcal B(X)$, \cref{def:bounded-measurable}, is a function on $X$. -/)]
instance : CoeFun (BoundedMeasurable X) fun _ ↦ X → ℂ := ⟨fun u ↦ ⇑u.val⟩

/-- Elements of the algebra with the same values are equal. -/
@[blueprint "lem:bounded-measurable-ext"
  (title := /-- Extensionality -/)
  (statement := /-- Elements of $\mathcal B(X)$, \cref{def:bounded-measurable}, with the same values are equal. -/)
  (proof := /-- They are functions. -/)
  (latexEnv := "lemma"), ext]
theorem ext {u v : BoundedMeasurable X} (h : ∀ x, u x = v x) : u = v :=
  Subtype.ext (lp.ext (funext h))

/-- Elements of the algebra are measurable. -/
@[blueprint "lem:bounded-measurable-measurable"
  (title := /-- Elements of $\mathcal B(X)$ are measurable -/)
  (statement := /-- Elements of $\mathcal B(X)$, \cref{def:bounded-measurable}, are measurable. -/)
  (proof := /-- This is the definition. -/)
  (latexEnv := "lemma")]
theorem measurable (u : BoundedMeasurable X) : Measurable (u : X → ℂ) := u.property

-- leanbrowse: supporting = pointwise operations
@[blueprint "lem:bounded-measurable-values"
  (title := /-- Products in the function algebra -/)
  (statement := /-- In $\mathcal B(X)$, \cref{def:bounded-measurable}, $(uv)(x)=u(x)v(x)$. -/)
  (proof := /-- By definition. -/)
  (latexEnv := "lemma"), simp]
theorem mul_apply (u v : BoundedMeasurable X) (x : X) : (u * v) x = u x * v x := rfl

-- leanbrowse: supporting = pointwise operations
@[blueprint "lem:bounded-measurable-add"
  (title := /-- Sums in the function algebra -/)
  (statement := /-- In $\mathcal B(X)$, \cref{def:bounded-measurable}, $(u+v)(x)=u(x)+v(x)$. -/)
  (proof := /-- By definition. -/)
  (latexEnv := "lemma"), simp]
theorem add_apply (u v : BoundedMeasurable X) (x : X) : (u + v) x = u x + v x := rfl

-- leanbrowse: supporting = pointwise operations
@[blueprint "lem:bounded-measurable-sub"
  (title := /-- Differences in the function algebra -/)
  (statement := /-- In $\mathcal B(X)$, \cref{def:bounded-measurable}, $(u-v)(x)=u(x)-v(x)$. -/)
  (proof := /-- By definition. -/)
  (latexEnv := "lemma"), simp]
theorem sub_apply (u v : BoundedMeasurable X) (x : X) : (u - v) x = u x - v x := rfl

-- leanbrowse: supporting = pointwise operations
@[blueprint "lem:bounded-measurable-smul"
  (title := /-- Scalar multiples in the function algebra -/)
  (statement := /-- In $\mathcal B(X)$, \cref{def:bounded-measurable}, $(cu)(x)=cu(x)$. -/)
  (proof := /-- By definition. -/)
  (latexEnv := "lemma"), simp]
theorem smul_apply (c : ℂ) (u : BoundedMeasurable X) (x : X) : (c • u) x = c * u x := rfl

-- leanbrowse: supporting = pointwise operations
@[blueprint "lem:bounded-measurable-one"
  (title := /-- The unit in the function algebra -/)
  (statement := /-- In $\mathcal B(X)$, \cref{def:bounded-measurable}, $1(x)=1$. -/)
  (proof := /-- By definition. -/)
  (latexEnv := "lemma"), simp]
theorem one_apply (x : X) : (1 : BoundedMeasurable X) x = 1 := rfl

-- leanbrowse: supporting = pointwise operations
@[blueprint "lem:bounded-measurable-pow"
  (title := /-- Powers in the function algebra -/)
  (statement := /-- In $\mathcal B(X)$, \cref{def:bounded-measurable}, $(u^n)(x)=u(x)^n$. -/)
  (proof := /-- Induct on $n$ using \cref{lem:bounded-measurable-one,lem:bounded-measurable-values}. -/)
  (latexEnv := "lemma"), simp]
theorem pow_apply (u : BoundedMeasurable X) (n : ℕ) (x : X) : (u ^ n) x = u x ^ n := by
  induction n <;> simp [pow_succ, *]

/-- The element given by a bounded measurable function. -/
@[blueprint "def:bounded-measurable-mk"
  (title := /-- Elements of the algebra -/)
  (statement := /-- A bounded measurable function $X\to\mathbb C$ is an element of $\mathcal B(X)$, \cref{def:bounded-measurable}. -/)]
def ofFunction (u : X → ℂ) (hu : Measurable u) (hb : ∃ B : ℝ, ∀ x, ‖u x‖ ≤ B) :
    BoundedMeasurable X :=
  ⟨⟨u, memℓp_infty (hb.imp fun _ hB ↦ by rintro _ ⟨x, rfl⟩; exact hB x)⟩, hu⟩

-- leanbrowse: supporting = supremum norm
@[blueprint "lem:bounded-measurable-norm"
  (title := /-- Pointwise bound by the norm -/)
  (statement := /-- For $u\in\mathcal B(X)$, \cref{def:bounded-measurable}, $|u(x)|\le\|u\|$. -/)
  (proof := /-- This holds in $\ell^\infty(X)$. -/)
  (latexEnv := "lemma")]
theorem norm_apply_le (u : BoundedMeasurable X) (x : X) : ‖u x‖ ≤ ‖u‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero u.val x

-- leanbrowse: supporting = supremum norm
@[blueprint "lem:bounded-measurable-norm-le"
  (title := /-- Norm bound from pointwise bounds -/)
  (statement := /-- For $u\in\mathcal B(X)$, \cref{def:bounded-measurable}, if $|u(x)|\le B$ everywhere and $B\ge0$, then $\|u\|\le B$. -/)
  (proof := /-- This holds in $\ell^\infty(X)$, including for empty $X$. -/)
  (latexEnv := "lemma")]
theorem norm_le_of_forall_le {u : BoundedMeasurable X} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x, ‖u x‖ ≤ B) : ‖u‖ ≤ B := lp.norm_le_of_forall_le hB h

end BoundedMeasurable

open Classical in
/-- The element of the algebra given by a function. It is `0` unless the function is bounded and
measurable. -/
@[blueprint "def:to-bounded"
  (title := /-- The class of a bounded function -/)
  (statement := /-- A bounded measurable function $u\colon X\to\mathbb C$ is regarded as an element of $\mathcal B(X)$, \cref{def:bounded-measurable}. Other functions give $0$. -/)]
def toBounded (u : X → ℂ) : BoundedMeasurable X :=
  if h : Measurable u ∧ ∃ B : ℝ, ∀ x, ‖u x‖ ≤ B then
    .ofFunction u h.1 h.2
  else 0

/-- The values and the norm of the element given by a function. -/
@[blueprint "lem:to-bounded-apply"
  (title := /-- Values and norm -/)
  (statement := /-- If $u$ is measurable and $|u|\le B$, then the element of $\mathcal B(X)$ from \cref{def:to-bounded} has the values of $u$, and its norm is at most $B$ if $B\ge0$. -/)
  (proof := /-- Use \cref{lem:bounded-measurable-norm-le}. -/)
  (latexEnv := "lemma")]
theorem toBounded_apply {u : X → ℂ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, ‖u x‖ ≤ B) :
    (∀ x, toBounded u x = u x) ∧ (0 ≤ B → ‖toBounded u‖ ≤ B) := by
  have h (x) : toBounded u x = u x := by
    rw [toBounded, dite_eq_left ⟨hu, B, hB⟩]; rfl
  exact ⟨h, fun hB0 ↦ BoundedMeasurable.norm_le_of_forall_le hB0 fun x ↦ by rw [h]; exact hB x⟩

/-- Evaluation and norm bound for a real function viewed in the complex algebra. -/
-- leanbrowse: supporting = real functions
@[blueprint "lem:to-bounded-real"
  (title := /-- Real functions in the algebra -/)
  (statement := /-- If $u\colon X\to\mathbb R$ is measurable with $|u|\le B$, then \cref{def:to-bounded} preserves its values and its norm is at most $B$ if $B\ge0$. -/)
  (proof := /-- Apply \cref{lem:to-bounded-apply} to the complex inclusion. -/)
  (latexEnv := "lemma")]
theorem toBounded_real {u : X → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, |u x| ≤ B) :
    (∀ x, toBounded (fun x ↦ (u x : ℂ)) x = u x) ∧
      (0 ≤ B → ‖toBounded (fun x ↦ (u x : ℂ))‖ ≤ B) :=
  toBounded_apply (Complex.continuous_ofReal.measurable.comp hu) fun x ↦ by simpa using hB x

/-- For a finite measure, every element belongs to every `Lᵖ`, including `p = ∞`. -/
@[blueprint "lem:bounded-measurable-memlp"
  (title := /-- Bounded measurable functions are in $L^p$ -/)
  (statement := /-- Every $u\in\mathcal B(X)$, \cref{def:bounded-measurable}, lies in $L^p(\pi)$ for every finite measure $\pi$ and every $p$. -/)
  (proof := /-- It is measurable and bounded, \cref{lem:bounded-measurable-norm}. -/)
  (latexEnv := "lemma")]
theorem BoundedMeasurable.memLp [IsFiniteMeasure π] (u : BoundedMeasurable X) (p : ℝ≥0∞) :
    MemLp u p π :=
  .of_bound u.measurable.aestronglyMeasurable ‖u‖ (.of_forall u.norm_apply_le)

end MeasureTheory

end

end

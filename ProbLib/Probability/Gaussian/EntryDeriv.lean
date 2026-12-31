/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Gaussian.WignerMatrix

import Architect
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Matrix.Normed

/-!
# Calculus of entry derivatives, and integration by parts for bounded functions

`Matrix.entryDeriv f A i j` is the derivative of a function `f` of a Hermitian matrix in the entry
`(i, j)`. We prove its sum, product and chain rules. Functions such as the entries of a resolvent
are differentiable only near the Hermitian matrices, are bounded there, and have bounded entry
derivatives. We collect these properties in one predicate, which is stable under the algebraic
operations, and prove Gaussian integration by parts for such functions without further
integrability hypotheses.

## Main definitions

* `Matrix.HasBoundedEntryDeriv`: a function that is bounded on the Hermitian matrices, with bounded
  entry derivatives.

## Main statements

* `Matrix.entryDeriv_mul`, `Matrix.entryDeriv_comp`: product rule and chain rule.
* `ProbabilityTheory.IsGaussianHermitian.integral_apply_mul_of_hasBoundedEntryDeriv`: integration by
  parts.

## Tags

Gaussian measure, Hermitian matrix, integration by parts, random matrix
-/

@[expose] public section

open MeasureTheory Complex
open scoped ComplexConjugate

namespace Matrix

section Scalar

variable {n : Type*} [Finite n] [DecidableEq n] {f g : Matrix n n ℂ → ℂ} {A : Matrix n n ℂ}

/-! ### Rules for the entry derivative -/

/-- The entry derivatives of a constant are zero. -/
-- leanbrowse: supporting = entry derivative of a constant
@[blueprint "lem:entry-derivative-const"
  (title := /-- Entry derivative of a constant -/)
  (statement := /-- The entry derivatives of \cref{def:entry-derivative} of a constant function vanish. -/)
  (proof := /-- The derivative is zero. -/)
  (latexEnv := "lemma")]
theorem entryDeriv_const (c : ℂ) (A : Matrix n n ℂ) (i j : n) :
    entryDeriv (fun _ ↦ c) A i j = 0 := by
  let _ := Fintype.ofFinite n
  let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
  let : NormedSpace ℝ (Matrix n n ℂ) := Matrix.normedSpace
  have h : fderiv ℝ (fun _ : Matrix n n ℂ ↦ c) A = 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) (E := Matrix n n ℂ) c A).fderiv
  simp [entryDeriv, h]

/-- The sum rule for entry derivatives. -/
-- leanbrowse: supporting = entry derivative of a sum
@[blueprint "lem:entry-derivative-add"
  (title := /-- Entry derivative of a sum -/)
  (statement := /-- If $f,g$ are differentiable at $A$, then $\partial_{ij}(f+g)=\partial_{ij}f+\partial_{ij}g$ at $A$, with $\partial_{ij}$ from \cref{def:entry-derivative}. -/)
  (proof := /-- The derivative is additive. -/)
  (latexEnv := "lemma")]
theorem entryDeriv_add (hf : DifferentiableAt ℝ f A) (hg : DifferentiableAt ℝ g A) (i j : n) :
    entryDeriv (fun B ↦ f B + g B) A i j = entryDeriv f A i j + entryDeriv g A i j := by
  let _ := Fintype.ofFinite n
  let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
  let : NormedSpace ℝ (Matrix n n ℂ) := Matrix.normedSpace
  have h : fderiv ℝ (fun B ↦ f B + g B) A = fderiv ℝ f A + fderiv ℝ g A :=
    (HasFDerivAt.add (E := Matrix n n ℂ) hf.hasFDerivAt hg.hasFDerivAt).fderiv
  simp only [entryDeriv, h, _root_.add_apply, smul_eq_mul]
  ring

/-- The product rule for entry derivatives. -/
-- leanbrowse: supporting = product rule
@[blueprint "lem:entry-derivative-mul"
  (title := /-- Product rule for entry derivatives -/)
  (statement := /-- If $f,g$ are complex valued and differentiable at $A$, then $\partial_{ij}(fg)=(\partial_{ij}f)g+f\,\partial_{ij}g$ at $A$, with $\partial_{ij}$ from \cref{def:entry-derivative}. -/)
  (proof := /-- The product rule for the derivative. -/)
  (latexEnv := "lemma")]
theorem entryDeriv_mul (hf : DifferentiableAt ℝ f A) (hg : DifferentiableAt ℝ g A) (i j : n) :
    entryDeriv (fun B ↦ f B * g B) A i j =
      entryDeriv f A i j * g A + f A * entryDeriv g A i j := by
  let _ := Fintype.ofFinite n
  let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
  let : NormedSpace ℝ (Matrix n n ℂ) := Matrix.normedSpace
  have h : fderiv ℝ (fun B ↦ f B * g B) A = f A • fderiv ℝ g A + g A • fderiv ℝ f A :=
    (HasFDerivAt.mul (E := Matrix n n ℂ) hf.hasFDerivAt hg.hasFDerivAt).fderiv
  simp only [entryDeriv, h, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- Constants can be taken out of entry derivatives. -/
-- leanbrowse: supporting = entry derivative of a multiple
@[blueprint "lem:entry-derivative-const-mul"
  (title := /-- Entry derivative of a multiple -/)
  (statement := /-- If $f$ is differentiable at $A$ and $c\in\mathbb C$, then $\partial_{ij}(cf)=c\,\partial_{ij}f$ at $A$, with $\partial_{ij}$ from \cref{def:entry-derivative}. -/)
  (proof := /-- \cref{lem:entry-derivative-mul,lem:entry-derivative-const}. -/)
  (latexEnv := "lemma")]
theorem entryDeriv_const_mul (hf : DifferentiableAt ℝ f A) (c : ℂ) (i j : n) :
    entryDeriv (fun B ↦ c * f B) A i j = c * entryDeriv f A i j := by
  let _ := Fintype.ofFinite n
  let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
  let : NormedSpace ℝ (Matrix n n ℂ) := Matrix.normedSpace
  rw [entryDeriv_mul (differentiableAt_const (E := Matrix n n ℂ) c) hf, entryDeriv_const, zero_mul,
    zero_add]

/-- The rule for differences for entry derivatives. -/
-- leanbrowse: supporting = entry derivative of a difference
@[blueprint "lem:entry-derivative-sub"
  (title := /-- Entry derivative of a difference -/)
  (statement := /-- If $f,g$ are differentiable at $A$, then $\partial_{ij}(f-g)=\partial_{ij}f-\partial_{ij}g$ at $A$, with $\partial_{ij}$ from \cref{def:entry-derivative}. -/)
  (proof := /-- The derivative is additive. -/)
  (latexEnv := "lemma")]
theorem entryDeriv_sub (hf : DifferentiableAt ℝ f A) (hg : DifferentiableAt ℝ g A) (i j : n) :
    entryDeriv (fun B ↦ f B - g B) A i j = entryDeriv f A i j - entryDeriv g A i j := by
  let _ := Fintype.ofFinite n
  let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
  let : NormedSpace ℝ (Matrix n n ℂ) := Matrix.normedSpace
  have h : fderiv ℝ (fun B ↦ f B - g B) A = fderiv ℝ f A - fderiv ℝ g A :=
    (HasFDerivAt.sub (E := Matrix n n ℂ) hf.hasFDerivAt hg.hasFDerivAt).fderiv
  simp only [entryDeriv, h, _root_.sub_apply, smul_eq_mul]
  ring

/-- The rule for finite sums for entry derivatives. -/
-- leanbrowse: supporting = entry derivative of a finite sum
@[blueprint "lem:entry-derivative-sum"
  (title := /-- Entry derivative of a finite sum -/)
  (statement := /-- If the $f_k$ are differentiable at $A$, then $\partial_{ij}\sum_kf_k=\sum_k\partial_{ij}f_k$ at $A$, with $\partial_{ij}$ from \cref{def:entry-derivative}. -/)
  (proof := /-- The derivative is additive. -/)
  (latexEnv := "lemma")]
theorem entryDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → Matrix n n ℂ → ℂ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) A) (i j : n) :
    entryDeriv (fun B ↦ ∑ k ∈ s, f k B) A i j = ∑ k ∈ s, entryDeriv (f k) A i j := by
  let _ := Fintype.ofFinite n
  let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
  let : NormedSpace ℝ (Matrix n n ℂ) := Matrix.normedSpace
  have h : fderiv ℝ (fun B ↦ ∑ k ∈ s, f k B) A = ∑ k ∈ s, fderiv ℝ (f k) A :=
    (HasFDerivAt.fun_sum (E := Matrix n n ℂ) fun k hk ↦ (hf k hk).hasFDerivAt).fderiv
  simp only [entryDeriv, h, _root_.sum_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]

/-- The chain rule for entry derivatives, with a holomorphic outer function. -/
-- leanbrowse: supporting = chain rule
@[blueprint "lem:entry-derivative-comp"
  (title := /-- Chain rule -/)
  (statement := /-- If $f$ is differentiable at $A$ and $\varphi\colon\mathbb C\to\mathbb C$ is holomorphic at $f(A)$, then $\partial_{ij}(\varphi\circ f)(A)=\varphi^\prime(f(A))\,\partial_{ij}f(A)$, with $\partial_{ij}$ from \cref{def:entry-derivative}. -/)
  (proof := /-- The chain rule for the derivative. -/)
  (latexEnv := "lemma")]
theorem entryDeriv_comp {φ : ℂ → ℂ} {φ' : ℂ} (hφ : HasDerivAt φ φ' (f A))
    (hf : DifferentiableAt ℝ f A) (i j : n) :
    entryDeriv (fun B ↦ φ (f B)) A i j = φ' * entryDeriv f A i j := by
  let _ := Fintype.ofFinite n
  let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
  let : NormedSpace ℝ (Matrix n n ℂ) := Matrix.normedSpace
  have h : fderiv ℝ (fun B ↦ φ (f B)) A = φ' • fderiv ℝ f A :=
    (HasDerivAt.comp_hasFDerivAt (E := Matrix n n ℂ) A hφ hf.hasFDerivAt).fderiv
  simp only [entryDeriv, h, _root_.smul_apply, smul_eq_mul]
  ring

/-! ### Bounded functions with bounded entry derivatives -/

/-- `f.HasBoundedEntryDeriv` means that the function `f` is differentiable over `ℝ` at every
Hermitian matrix, and that `f` and all its entry derivatives are bounded on the set of Hermitian
matrices. Nothing is said about `f` away from the Hermitian matrices. -/
@[blueprint "def:bounded-entry-derivatives"
  (title := /-- Functions with bounded entry derivatives -/)
  (statement := /-- A complex function $f$ on complex $n\times n$ matrices has bounded entry derivatives if it is real-differentiable at every Hermitian matrix, and $f$ and all $\partial_{ij}f$, \cref{def:entry-derivative}, are bounded on the set of Hermitian matrices. -/)]
structure HasBoundedEntryDeriv (f : Matrix n n ℂ → ℂ) : Prop where
  /-- The function is differentiable at Hermitian matrices. -/
  differentiableAt : ∀ A : Matrix n n ℂ, A.IsHermitian → DifferentiableAt ℝ f A
  /-- The function is bounded on Hermitian matrices. -/
  exists_norm_le : ∃ C, ∀ A : Matrix n n ℂ, A.IsHermitian → ‖f A‖ ≤ C
  /-- The entry derivatives are bounded on Hermitian matrices. -/
  exists_norm_entryDeriv_le :
    ∃ C, ∀ A : Matrix n n ℂ, A.IsHermitian → ∀ i j, ‖entryDeriv f A i j‖ ≤ C

namespace HasBoundedEntryDeriv

/-- Constants have bounded entry derivatives. -/
-- leanbrowse: supporting = constants
@[blueprint "lem:bounded-deriv-const"
  (title := /-- Constants have bounded entry derivatives -/)
  (statement := /-- Constants belong to the class of \cref{def:bounded-entry-derivatives}. -/)
  (proof := /-- \cref{lem:entry-derivative-const}. -/)
  (latexEnv := "lemma")]
theorem const (c : ℂ) : HasBoundedEntryDeriv fun _ : Matrix n n ℂ ↦ c where
  differentiableAt A _ := by
    let _ := Fintype.ofFinite n
    let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
    let : NormedSpace ℝ (Matrix n n ℂ) := Matrix.normedSpace
    exact differentiableAt_const (E := Matrix n n ℂ) c
  exists_norm_le := ⟨‖c‖, fun _ _ ↦ le_rfl⟩
  exists_norm_entryDeriv_le := ⟨0, fun A _ i j ↦ by rw [entryDeriv_const, norm_zero]⟩

/-- The class is closed under sums. -/
-- leanbrowse: supporting = sums
@[blueprint "lem:bounded-deriv-add"
  (title := /-- Sums of functions with bounded entry derivatives -/)
  (statement := /-- The class of \cref{def:bounded-entry-derivatives} is closed under sums. -/)
  (proof := /-- \cref{lem:entry-derivative-add}. -/)
  (latexEnv := "lemma")]
theorem add (hf : HasBoundedEntryDeriv f) (hg : HasBoundedEntryDeriv g) :
    HasBoundedEntryDeriv fun A ↦ f A + g A where
  differentiableAt A hA := by
    let _ := Fintype.ofFinite n
    let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
    let : NormedSpace ℝ (Matrix n n ℂ) := Matrix.normedSpace
    exact DifferentiableAt.add (E := Matrix n n ℂ) (hf.differentiableAt A hA)
      (hg.differentiableAt A hA)
  exists_norm_le := by
    obtain ⟨⟨C, hC⟩, ⟨D, hD⟩⟩ := And.intro hf.exists_norm_le hg.exists_norm_le
    exact ⟨C + D, fun A hA ↦ norm_add_le_of_le (hC A hA) (hD A hA)⟩
  exists_norm_entryDeriv_le := by
    obtain ⟨⟨C, hC⟩, ⟨D, hD⟩⟩ := And.intro hf.exists_norm_entryDeriv_le hg.exists_norm_entryDeriv_le
    refine ⟨C + D, fun A hA i j ↦ ?_⟩
    rw [entryDeriv_add (hf.differentiableAt A hA) (hg.differentiableAt A hA)]
    exact norm_add_le_of_le (hC A hA i j) (hD A hA i j)

/-- The class is closed under products. -/
-- leanbrowse: supporting = products
@[blueprint "lem:bounded-deriv-mul"
  (title := /-- Products of functions with bounded entry derivatives -/)
  (statement := /-- The class of \cref{def:bounded-entry-derivatives} is closed under products. -/)
  (proof := /-- \cref{lem:entry-derivative-mul}. -/)
  (latexEnv := "lemma")]
theorem mul (hf : HasBoundedEntryDeriv f) (hg : HasBoundedEntryDeriv g) :
    HasBoundedEntryDeriv fun A ↦ f A * g A where
  differentiableAt A hA := by
    let _ := Fintype.ofFinite n
    let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
    let : NormedSpace ℝ (Matrix n n ℂ) := Matrix.normedSpace
    exact DifferentiableAt.mul (E := Matrix n n ℂ) (hf.differentiableAt A hA)
      (hg.differentiableAt A hA)
  exists_norm_le := by
    obtain ⟨⟨C, hC⟩, ⟨D, hD⟩⟩ := And.intro hf.exists_norm_le hg.exists_norm_le
    exact ⟨C * D, fun A hA ↦ norm_mul_le_of_le (hC A hA) (hD A hA)⟩
  exists_norm_entryDeriv_le := by
    obtain ⟨⟨C, hC⟩, ⟨D, hD⟩, ⟨C', hC'⟩, ⟨D', hD'⟩⟩ :=
      And.intro hf.exists_norm_le (And.intro hg.exists_norm_le
        (And.intro hf.exists_norm_entryDeriv_le hg.exists_norm_entryDeriv_le))
    refine ⟨C' * D + C * D', fun A hA i j ↦ ?_⟩
    rw [entryDeriv_mul (hf.differentiableAt A hA) (hg.differentiableAt A hA)]
    exact norm_add_le_of_le (norm_mul_le_of_le (hC' A hA i j) (hD A hA))
      (norm_mul_le_of_le (hC A hA) (hD' A hA i j))

/-- The class is closed under multiplication by constants. -/
-- leanbrowse: supporting = multiples
@[blueprint "lem:bounded-deriv-const-mul"
  (title := /-- Multiples -/)
  (statement := /-- The class of \cref{def:bounded-entry-derivatives} is closed under multiplication by constants. -/)
  (proof := /-- \cref{lem:bounded-deriv-mul,lem:bounded-deriv-const}. -/)
  (latexEnv := "lemma")]
theorem const_mul (hf : HasBoundedEntryDeriv f) (c : ℂ) :
    HasBoundedEntryDeriv fun A ↦ c * f A :=
  (const c).mul hf

/-- The class is closed under differences. -/
-- leanbrowse: supporting = differences
@[blueprint "lem:bounded-deriv-sub"
  (title := /-- Differences -/)
  (statement := /-- The class of \cref{def:bounded-entry-derivatives} is closed under differences. -/)
  (proof := /-- \cref{lem:bounded-deriv-add,lem:bounded-deriv-const-mul}. -/)
  (latexEnv := "lemma")]
theorem sub (hf : HasBoundedEntryDeriv f) (hg : HasBoundedEntryDeriv g) :
    HasBoundedEntryDeriv fun A ↦ f A - g A := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using hf.add (hg.const_mul (-1))

/-- The class is closed under finite sums. -/
-- leanbrowse: supporting = finite sums
@[blueprint "lem:bounded-deriv-sum"
  (title := /-- Finite sums -/)
  (statement := /-- The class of \cref{def:bounded-entry-derivatives} is closed under finite sums. -/)
  (proof := /-- Induction with \cref{lem:bounded-deriv-add,lem:bounded-deriv-const}. -/)
  (latexEnv := "lemma")]
theorem sum {ι : Type*} (s : Finset ι) {f : ι → Matrix n n ℂ → ℂ}
    (hf : ∀ k ∈ s, HasBoundedEntryDeriv (f k)) :
    HasBoundedEntryDeriv fun A ↦ ∑ k ∈ s, f k A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (s.mem_insert_self a)).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- The class is closed under powers. -/
-- leanbrowse: supporting = powers
@[blueprint "lem:bounded-deriv-pow"
  (title := /-- Powers of functions with bounded entry derivatives -/)
  (statement := /-- The class of \cref{def:bounded-entry-derivatives} is closed under powers. -/)
  (proof := /-- Induction with \cref{lem:bounded-deriv-mul,lem:bounded-deriv-const}. -/)
  (latexEnv := "lemma")]
theorem pow (hf : HasBoundedEntryDeriv f) (k : ℕ) : HasBoundedEntryDeriv fun A ↦ f A ^ k := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

/-- The class is closed under complex conjugation. -/
-- leanbrowse: supporting = complex conjugates
@[blueprint "lem:bounded-deriv-conj"
  (title := /-- Complex conjugates -/)
  (statement := /-- The class of \cref{def:bounded-entry-derivatives} is closed under complex conjugation. -/)
  (proof := /-- \cref{lem:entry-derivative-conj}. -/)
  (latexEnv := "lemma")]
protected theorem star (hf : HasBoundedEntryDeriv f) : HasBoundedEntryDeriv fun A ↦ conj (f A) where
  differentiableAt A hA := by
    let _ := Fintype.ofFinite n
    let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
    let : NormedSpace ℝ (Matrix n n ℂ) := Matrix.normedSpace
    exact DifferentiableAt.star (E := Matrix n n ℂ) (hf.differentiableAt A hA)
  exists_norm_le := by simpa only [RCLike.norm_conj] using hf.exists_norm_le
  exists_norm_entryDeriv_le := by
    obtain ⟨C, hC⟩ := hf.exists_norm_entryDeriv_le
    refine ⟨C, fun A hA i j ↦ ?_⟩
    rw [entryDeriv_star (hf.differentiableAt A hA), RCLike.norm_conj]
    exact hC A hA j i

/-- The inverse of a function that is bounded away from zero on the Hermitian matrices. -/
-- leanbrowse: supporting = inverses
@[blueprint "lem:bounded-deriv-inv"
  (title := /-- Inverses of functions with bounded entry derivatives -/)
  (statement := /-- If $f$ has bounded entry derivatives, \cref{def:bounded-entry-derivatives}, and $|f|\ge c>0$ on Hermitian matrices, then $1/f$ has bounded entry derivatives. -/)
  (proof := /-- \cref{lem:entry-derivative-comp} with $\varphi(w)=1/w$. -/)
  (latexEnv := "lemma")]
theorem inv (hf : HasBoundedEntryDeriv f) {c : ℝ} (hc : 0 < c)
    (h : ∀ A : Matrix n n ℂ, A.IsHermitian → c ≤ ‖f A‖) :
    HasBoundedEntryDeriv fun A ↦ (f A)⁻¹ where
  differentiableAt A hA := by
    let _ := Fintype.ofFinite n
    let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
    let : NormedSpace ℝ (Matrix n n ℂ) := Matrix.normedSpace
    exact DifferentiableAt.inv (E := Matrix n n ℂ) (hf.differentiableAt A hA)
      (norm_pos_iff.mp (hc.trans_le (h A hA)))
  exists_norm_le := ⟨c⁻¹, fun A hA ↦ by rw [norm_inv]; exact inv_anti₀ hc (h A hA)⟩
  exists_norm_entryDeriv_le := by
    obtain ⟨C, hC⟩ := hf.exists_norm_entryDeriv_le
    refine ⟨(c ^ 2)⁻¹ * C, fun A hA i j ↦ ?_⟩
    have h0 := norm_pos_iff.mp (hc.trans_le (h A hA))
    rw [entryDeriv_comp (hasDerivAt_inv h0) (hf.differentiableAt A hA), norm_mul, norm_neg,
      norm_inv, norm_pow]
    gcongr
    exacts [h A hA, hC A hA i j]

end HasBoundedEntryDeriv

/-- The function `conj f * |f| ^ (2 * q)`, whose product with `f` is `|f| ^ (2 * q + 2)`. It is the
test function for the even moments of `f`. -/
-- leanbrowse: supporting = derivative of the test function for moments
@[blueprint "lem:entry-derivative-moment-test"
  (title := /-- Derivative of the test function for moments -/)
  (statement := /-- If $f$ is differentiable at $A$, then $|\partial_{ij}(\bar f\,|f|^{2q})|\le|f|^{2q}\big((q+1)|\partial_{ji}f|+q|\partial_{ij}f|\big)$ at $A$, with $\partial_{ij}$ from \cref{def:entry-derivative}. -/)
  (proof := /-- \cref{lem:entry-derivative-mul,lem:entry-derivative-comp,lem:entry-derivative-conj}. -/)
  (latexEnv := "lemma")]
theorem norm_entryDeriv_conj_mul_pow_le (hf : DifferentiableAt ℝ f A) (q : ℕ) (i j : n) :
    ‖entryDeriv (fun B ↦ conj (f B) * (f B * conj (f B)) ^ q) A i j‖ ≤
      ‖f A‖ ^ (2 * q) * ((q + 1) * ‖entryDeriv f A j i‖ + q * ‖entryDeriv f A i j‖) := by
  let _ := Fintype.ofFinite n
  let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
  let : NormedSpace ℝ (Matrix n n ℂ) := Matrix.normedSpace
  have h₁ : DifferentiableAt ℝ (fun B ↦ conj (f B)) A :=
    DifferentiableAt.star (E := Matrix n n ℂ) hf
  have h₂ : DifferentiableAt ℝ (fun B ↦ f B * conj (f B)) A :=
    DifferentiableAt.mul (E := Matrix n n ℂ) hf h₁
  have h₃ : DifferentiableAt ℝ (fun B ↦ (f B * conj (f B)) ^ q) A :=
    DifferentiableAt.pow (E := Matrix n n ℂ) h₂ q
  rw [entryDeriv_mul h₁ h₃, entryDeriv_comp (hasDerivAt_pow q _) h₂, entryDeriv_mul hf h₁,
    entryDeriv_star hf]
  set d := entryDeriv f A i j
  set d' := entryDeriv f A j i
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_pow, RCLike.norm_conj, Complex.norm_natCast]
  have h₄ : ‖d * conj (f A) + f A * conj d'‖ ≤ ‖f A‖ * (‖d‖ + ‖d'‖) :=
    (norm_add_le _ _).trans_eq (by simp only [norm_mul, RCLike.norm_conj]; ring)
  have h₅ : ‖f A‖ * (q * (‖f A‖ * ‖f A‖) ^ (q - 1) * (‖f A‖ * (‖d‖ + ‖d'‖))) =
      ‖f A‖ ^ (2 * q) * (q * (‖d‖ + ‖d'‖)) := by
    rcases q with _ | q
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  calc _ ≤ ‖d'‖ * (‖f A‖ * ‖f A‖) ^ q +
        ‖f A‖ * (q * (‖f A‖ * ‖f A‖) ^ (q - 1) * (‖f A‖ * (‖d‖ + ‖d'‖))) := by gcongr
    _ = _ := by rw [h₅]; ring

end Scalar

/-! ### Products of matrix-valued functions -/

section MatrixMul

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
  {K L : Matrix n n ℂ → Matrix n n ℂ}

/-- The product of two matrices whose entries have bounded entry derivatives. -/
-- leanbrowse: supporting = matrix products
@[blueprint "lem:bounded-deriv-matrix-mul"
  (title := /-- Matrix products -/)
  (statement := /-- If all entries of the matrix-valued functions $K,L$ belong to the class of \cref{def:bounded-entry-derivatives}, then so do the entries of $KL$. -/)
  (proof := /-- \cref{lem:bounded-deriv-sum,lem:bounded-deriv-mul}. -/)
  (latexEnv := "lemma")]
theorem HasBoundedEntryDeriv.matrix_mul (hK : ∀ i j, HasBoundedEntryDeriv fun A ↦ K A i j)
    (hL : ∀ i j, HasBoundedEntryDeriv fun A ↦ L A i j) (i j : n) :
    HasBoundedEntryDeriv fun A ↦ (K A * L A) i j := by
  simp only [Matrix.mul_apply]
  exact .sum _ fun k _ ↦ (hK i k).mul (hL k j)

/-- The trace of a matrix whose entries have bounded entry derivatives. -/
-- leanbrowse: supporting = trace
@[blueprint "lem:bounded-deriv-trace"
  (title := /-- Traces -/)
  (statement := /-- If all entries of the matrix-valued function $K$ belong to the class of \cref{def:bounded-entry-derivatives}, then so does $\operatorname{tr}K$. -/)
  (proof := /-- \cref{lem:bounded-deriv-sum}. -/)
  (latexEnv := "lemma")]
theorem HasBoundedEntryDeriv.trace (hK : ∀ i j, HasBoundedEntryDeriv fun A ↦ K A i j) :
    HasBoundedEntryDeriv fun A ↦ Matrix.trace (K A) :=
  .sum _ fun k _ ↦ hK k k

/-- The product rule for matrix-valued functions. -/
-- leanbrowse: supporting = product rule for matrices
@[blueprint "lem:entry-derivative-matrix-mul"
  (title := /-- Product rule for matrices -/)
  (statement := /-- If the entries of $K,L$ are differentiable at $A$, then $\partial_{kl}(KL)_{ij}=\sum_c\big((\partial_{kl}K_{ic})L_{cj}+K_{ic}\,\partial_{kl}L_{cj}\big)$ at $A$, with $\partial_{kl}$ from \cref{def:entry-derivative}. -/)
  (proof := /-- \cref{lem:entry-derivative-sum,lem:entry-derivative-mul}. -/)
  (latexEnv := "lemma")]
theorem entryDeriv_matrix_mul (hK : ∀ i j, DifferentiableAt ℝ (fun A ↦ K A i j) A)
    (hL : ∀ i j, DifferentiableAt ℝ (fun A ↦ L A i j) A) (i j k l : n) :
    entryDeriv (fun B ↦ (K B * L B) i j) A k l =
      ∑ c, (entryDeriv (fun B ↦ K B i c) A k l * L A c j +
        K A i c * entryDeriv (fun B ↦ L B c j) A k l) := by
  have h (c : n) : DifferentiableAt ℝ (fun B ↦ K B i c * L B c j) A := by
    let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
    let : NormedSpace ℝ (Matrix n n ℂ) := Matrix.normedSpace
    exact DifferentiableAt.mul (E := Matrix n n ℂ) (hK i c) (hL c j)
  simp only [Matrix.mul_apply]
  rw [entryDeriv_sum _ fun c _ ↦ h c]
  exact Finset.sum_congr rfl fun c _ ↦ entryDeriv_mul (hK i c) (hL c j) k l

end MatrixMul

end Matrix

/-! ### Integration by parts -/

namespace ProbabilityTheory.IsGaussianHermitian

open Matrix

variable {n Ω : Type*} [DecidableEq n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {H : Ω → Matrix n n ℂ} {s : Matrix n n ℝ} {t : Matrix n n ℂ}

section Scalar

variable [Finite n] {f : Matrix n n ℂ → ℂ}

/-- A function with bounded entry derivatives and its entry derivatives are integrable. -/
-- leanbrowse: supporting = integrability
@[blueprint "lem:bounded-deriv-integrable"
  (title := /-- Functions with bounded entry derivatives are integrable -/)
  (statement := /-- Let $H$ be a Gaussian Hermitian matrix as in \cref{def:gaussian-hermitian} and let $f$ have bounded entry derivatives, \cref{def:bounded-entry-derivatives}. Then $f(H)$ and all $\partial_{kl}f(H)$ are integrable. -/)
  (proof := /-- They are bounded, and measurable by \cref{lem:entry-derivative-hermitian-part}. -/)
  (latexEnv := "lemma")]
theorem integrable_of_hasBoundedEntryDeriv (h : IsGaussianHermitian H P s t)
    (hf : HasBoundedEntryDeriv f) :
    Integrable (fun ω ↦ f (H ω)) P ∧ ∀ k l, Integrable (fun ω ↦ entryDeriv f (H ω) k l) P := by
  let _ := Fintype.ofFinite n
  have := h.isProbabilityMeasure
  obtain ⟨F, hF, hFf⟩ := exists_differentiable_eqOn_isHermitian hf.differentiableAt
  have hH : Measurable H := Measurable.of_eval_matrix _ h.measurable
  have hm (B : Matrix n n ℂ) : Measurable fun A ↦ fderiv ℝ F A B := by
    have hm := measurable_fderiv_apply_const (E := n → n → ℂ) ℝ F B
    exact hm
  have hc : Continuous F := by
    let : NormedAddCommGroup (Matrix n n ℂ) := Matrix.normedAddCommGroup
    let : NormedSpace ℝ (Matrix n n ℂ) := Matrix.normedSpace
    exact Differentiable.continuous (𝕜 := ℝ) (E := Matrix n n ℂ) hF
  obtain ⟨C, hC⟩ := hf.exists_norm_le
  obtain ⟨D, hD⟩ := hf.exists_norm_entryDeriv_le
  constructor
  · simp only [← (hFf _ (h.isHermitian _)).1]
    refine Integrable.of_bound (hc.measurable.comp hH).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ ?_)
    simpa only [Function.comp_apply, (hFf _ (h.isHermitian _)).1] using hC _ (h.isHermitian ω)
  · intro k l
    simp only [← (hFf _ (h.isHermitian _)).2]
    refine Integrable.of_bound (((hm _).add ((hm _).const_mul I)).comp hH).aestronglyMeasurable D
      (ae_of_all _ fun ω ↦ ?_)
    simpa only [(hFf _ (h.isHermitian _)).2] using hD _ (h.isHermitian ω) k l

/-- A function with bounded entry derivatives is in every `L^p`. -/
-- leanbrowse: supporting = integrability of powers
@[blueprint "lem:bounded-deriv-memlp"
  (title := /-- Integrability of powers -/)
  (statement := /-- Let $H$ be a Gaussian Hermitian matrix as in \cref{def:gaussian-hermitian} and let $f$ have bounded entry derivatives, \cref{def:bounded-entry-derivatives}. Then $f(H)\in L^p$ for all $p\in[0,\infty]$. -/)
  (proof := /-- It is bounded, and measurable by \cref{lem:bounded-deriv-integrable}. -/)
  (latexEnv := "lemma")]
theorem memLp_of_hasBoundedEntryDeriv (h : IsGaussianHermitian H P s t)
    (hf : HasBoundedEntryDeriv f) (p : ENNReal) : MemLp (fun ω ↦ f (H ω)) p P := by
  have := h.isProbabilityMeasure
  obtain ⟨C, hC⟩ := hf.exists_norm_le
  exact .of_bound (h.integrable_of_hasBoundedEntryDeriv hf).1.1 C
    (ae_of_all _ fun ω ↦ hC _ (h.isHermitian ω))

/-- The integrand of the integration by parts for a function with bounded entry derivatives. -/
@[blueprint "lem:gaussian-ibp-bounded-integrable"
  (title := /-- Integrability for bounded functions -/)
  (statement := /-- Let $H$ have parameters $(s,t)$ as in \cref{def:gaussian-hermitian} and let $f$ have bounded entry derivatives, \cref{def:bounded-entry-derivatives}. Then $H_{ab}f(H)$ is integrable. -/)
  (proof := /-- \cref{thm:gaussian-matrix-ibp,lem:bounded-deriv-integrable}. -/)
  (latexEnv := "lemma")]
theorem integrable_apply_mul_of_hasBoundedEntryDeriv (h : IsGaussianHermitian H P s t)
    (hf : HasBoundedEntryDeriv f) (a b : n) : Integrable (fun ω ↦ H ω a b * f (H ω)) P := by
  let _ := Fintype.ofFinite n
  obtain ⟨hi, hdi⟩ := h.integrable_of_hasBoundedEntryDeriv hf
  exact (h.hasGaussianLaw.integral_apply_smul_matrix h.isHermitian h.integral_eq_zero a b
    hf.differentiableAt hi
    hdi).1

/-- **Integration by parts** for a function that is bounded on the Hermitian matrices and has
bounded entry derivatives there. -/
@[blueprint "thm:gaussian-ibp-bounded"
  (title := /-- Integration by parts for bounded functions -/)
  (statement := /-- Let $H$ have parameters $(s,t)$ as in \cref{def:gaussian-hermitian} and let $f$ have bounded entry derivatives, \cref{def:bounded-entry-derivatives}. Then $\mathbb E[H_{ab}f(H)]=s_{ab}\mathbb E[\partial_{ba}f(H)]+t_{ab}\mathbb E[\partial_{ab}f(H)]$. -/)
  (proof := /-- \cref{thm:gaussian-hermitian-ibp}; the integrability is \cref{lem:bounded-deriv-integrable}. -/)
  (latexEnv := "theorem")]
theorem integral_apply_mul_of_hasBoundedEntryDeriv (h : IsGaussianHermitian H P s t)
    (hf : HasBoundedEntryDeriv f) (a b : n) :
    ∫ ω, H ω a b * f (H ω) ∂P = s a b * ∫ ω, entryDeriv f (H ω) b a ∂P +
      t a b * ∫ ω, entryDeriv f (H ω) a b ∂P := by
  let _ := Fintype.ofFinite n
  obtain ⟨hi, hdi⟩ := h.integrable_of_hasBoundedEntryDeriv hf
  exact h.integral_apply_smul a b hf.differentiableAt hi hdi

end Scalar

/-- Integration by parts for the pairing of `H` with a matrix of functions of `H`. -/
@[blueprint "thm:gaussian-ibp-matrix"
  (title := /-- Integration by parts for a matrix of functions -/)
  (statement := /-- Let $H$ have parameters $(s,t)$ as in \cref{def:gaussian-hermitian} and let the functions $F_{ab}$ have bounded entry derivatives, \cref{def:bounded-entry-derivatives}. Then $\mathbb E\sum_{ab}H_{ab}F_{ab}(H)=\mathbb E\sum_{ab}\big(s_{ab}\,\partial_{ba}F_{ab}(H)+t_{ab}\,\partial_{ab}F_{ab}(H)\big)$, and both sums are integrable. -/)
  (proof := /-- Sum \cref{thm:gaussian-ibp-bounded}, with \cref{lem:gaussian-ibp-bounded-integrable,lem:bounded-deriv-integrable}. -/)
  (latexEnv := "theorem")]
theorem integral_sum_apply_mul [Fintype n] (h : IsGaussianHermitian H P s t)
    {F : n → n → Matrix n n ℂ → ℂ}
    (hF : ∀ a b, HasBoundedEntryDeriv (F a b)) :
    Integrable (fun ω ↦ ∑ a, ∑ b, H ω a b * F a b (H ω)) P ∧
    Integrable (fun ω ↦ ∑ a, ∑ b, (s a b * entryDeriv (F a b) (H ω) b a +
      t a b * entryDeriv (F a b) (H ω) a b)) P ∧
    ∫ ω, ∑ a, ∑ b, H ω a b * F a b (H ω) ∂P =
      ∫ ω, ∑ a, ∑ b, (s a b * entryDeriv (F a b) (H ω) b a +
        t a b * entryDeriv (F a b) (H ω) a b) ∂P := by
  have h₁ (a b : n) := h.integrable_apply_mul_of_hasBoundedEntryDeriv (hF a b) a b
  have h₂ (a b k l : n) (c : ℂ) :=
    ((h.integrable_of_hasBoundedEntryDeriv (hF a b)).2 k l).const_mul c
  have h₃ (a b : n) : Integrable (fun ω ↦ s a b * entryDeriv (F a b) (H ω) b a +
      t a b * entryDeriv (F a b) (H ω) a b) P := (h₂ a b b a (s a b)).add (h₂ a b a b (t a b))
  refine ⟨integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ h₁ a b,
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ h₃ a b, ?_⟩
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ h₁ a b,
    integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ h₃ a b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ h₁ a b, integral_finsetSum _ fun b _ ↦ h₃ a b]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [h.integral_apply_mul_of_hasBoundedEntryDeriv (hF a b) a b, ← integral_const_mul,
    ← integral_const_mul]
  exact (integral_add (h₂ a b b a (s a b)) (h₂ a b a b (t a b))).symm

end ProbabilityTheory.IsGaussianHermitian

end

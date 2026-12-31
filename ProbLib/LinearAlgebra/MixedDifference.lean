/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset

import Architect
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Mixed differences of functions of a finite set

Let `f` be a function of a finite set. The difference in the direction `j` is
`f V - f (insert j V)`. Differences in several directions commute, and their product over the
elements of `A` is the alternating sum `Finset.mixedDiff A f V` over the subsets of `A`.

In random matrix theory `V` is a set of removed rows, and mixed differences measure how strongly a
quantity depends on several rows at once.

## Main definitions

* `Finset.mixedDiff`: the mixed difference.

## Main statements

* `Finset.mixedDiff_insert`: the recursion.
* `Finset.mixedDiff_mul`: the product rule.
* `Finset.sum_powerset_mixedDiff`: a value of `f` is a sum of mixed differences at larger sets.

## Tags

finite difference, inclusion-exclusion
-/

@[expose] public section

namespace Finset

variable {α M R : Type*} [DecidableEq α] [AddCommGroup M]

/-- The mixed difference `∑ T ⊆ A, (-1) ^ |T| • f (T ∪ V)` of a function of a finite set. It is
`f V` if `A` is empty, and `0` if `A` and `V` have a common element. -/
@[blueprint "def:mixed-difference"
  (title := /-- Mixed difference -/)
  (statement := /-- Let $f$ be a function of a finite set with values in an additive commutative group. For finite sets $A,V$ put $\Delta_Af(V)=\sum_{T\subseteq A}(-1)^{|T|}f(T\cup V)$. -/)]
def mixedDiff (A : Finset α) (f : Finset α → M) (V : Finset α) : M :=
  ∑ T ∈ A.powerset, (-1 : ℤ) ^ T.card • f (T ∪ V)

variable (f g : Finset α → M) (A V S : Finset α) {j : α}

/-- The mixed difference without directions. -/
-- leanbrowse: supporting = first properties
@[blueprint "lem:mixed-difference-empty"
  (title := /-- No direction -/)
  (statement := /-- $\Delta_\emptyset f=f$ in \cref{def:mixed-difference}. -/)
  (proof := /-- The sum has one term. -/)
  (latexEnv := "lemma"), simp]
theorem mixedDiff_empty : mixedDiff ∅ f V = f V := by
  simp [mixedDiff]

/-- Mixed differences are additive. -/
-- leanbrowse: supporting = first properties
@[blueprint "lem:mixed-difference-add"
  (title := /-- Mixed differences of a sum -/)
  (statement := /-- $\Delta_A(f+g)=\Delta_Af+\Delta_Ag$ in \cref{def:mixed-difference}. -/)
  (proof := /-- Term by term. -/)
  (latexEnv := "lemma")]
theorem mixedDiff_add : mixedDiff A (fun T ↦ f T + g T) V = mixedDiff A f V + mixedDiff A g V := by
  simp [mixedDiff, smul_add, sum_add_distrib]

/-- Mixed differences commute with the sign. -/
-- leanbrowse: supporting = first properties
@[blueprint "lem:mixed-difference-neg"
  (title := /-- Mixed differences of the negative -/)
  (statement := /-- $\Delta_A(-f)=-\Delta_Af$ in \cref{def:mixed-difference}. -/)
  (proof := /-- Term by term. -/)
  (latexEnv := "lemma")]
theorem mixedDiff_neg : mixedDiff A (fun T ↦ -f T) V = -mixedDiff A f V := by
  simp [mixedDiff]

/-- Mixed differences commute with weighted sums. -/
-- leanbrowse: supporting = first properties
@[blueprint "lem:mixed-difference-sum"
  (title := /-- Weighted sums -/)
  (statement := /-- For functions with values in a ring, $\Delta_A\bigl(\sum_ic_if_i\bigr)=\sum_ic_i\,\Delta_Af_i$ in \cref{def:mixed-difference}. -/)
  (proof := /-- Exchange the sums. -/)
  (latexEnv := "lemma")]
theorem mixedDiff_sum_mul [NonUnitalNonAssocRing R] {ι : Type*} (s : Finset ι) (c : ι → R)
    (f : ι → Finset α → R) :
    mixedDiff A (fun T ↦ ∑ i ∈ s, c i * f i T) V = ∑ i ∈ s, c i * mixedDiff A (f i) V := by
  simp only [mixedDiff, mul_sum, smul_sum, mul_smul_comm]
  exact sum_comm

/-- Mixed differences commute with adding fixed elements to the argument. -/
-- leanbrowse: supporting = first properties
@[blueprint "lem:mixed-difference-shift"
  (title := /-- Shifts -/)
  (statement := /-- If $g(T)=f(T\cup S)$, then $\Delta_Ag(V)=\Delta_Af(V\cup S)$ in \cref{def:mixed-difference}. -/)
  (proof := /-- Term by term. -/)
  (latexEnv := "lemma")]
theorem mixedDiff_union : mixedDiff A (fun T ↦ f (T ∪ S)) V = mixedDiff A f (V ∪ S) := by
  simp [mixedDiff, union_assoc]

variable {A}

/-- The recursion for mixed differences: the last direction is applied from the outside. -/
@[blueprint "lem:mixed-difference-insert"
  (title := /-- Recursion -/)
  (statement := /-- If $j\notin A$, then $\Delta_{A\cup\{j\}}f(V)=\Delta_Af(V)-\Delta_Af(V\cup\{j\})$ in \cref{def:mixed-difference}. -/)
  (proof := /-- Split the subsets of $A\cup\{j\}$ according to whether they contain $j$. -/)
  (latexEnv := "lemma")]
theorem mixedDiff_insert (hj : j ∉ A) :
    mixedDiff (insert j A) f V = mixedDiff A f V - mixedDiff A f (insert j V) := by
  simp only [mixedDiff, sum_powerset_insert hj, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun T hT ↦ ?_
  rw [card_insert_of_notMem (notMem_mono (mem_powerset.1 hT) hj), pow_succ, insert_union,
    union_insert, mul_neg_one, neg_smul]

/-- The recursion for mixed differences: the first direction is applied to the function. -/
@[blueprint "lem:mixed-difference-insert-inside"
  (title := /-- Recursion inside -/)
  (statement := /-- If $j\notin A$ and $g(T)=f(T)-f(T\cup\{j\})$, then $\Delta_{A\cup\{j\}}f=\Delta_Ag$ in \cref{def:mixed-difference}. -/)
  (proof := /-- \cref{lem:mixed-difference-insert} and linearity. -/)
  (latexEnv := "lemma")]
theorem mixedDiff_insert_eq_mixedDiff_sub (hj : j ∉ A) :
    mixedDiff (insert j A) f V = mixedDiff A (fun T ↦ f T - f (insert j T)) V := by
  rw [mixedDiff_insert f V hj]
  simp [mixedDiff, smul_sub, sum_sub_distrib, union_insert]

/-- A mixed difference vanishes at sets that contain one of the directions. -/
@[blueprint "lem:mixed-difference-overlap"
  (title := /-- Overlapping sets -/)
  (statement := /-- If $A\cap V\ne\emptyset$, then $\Delta_Af(V)=0$ in \cref{def:mixed-difference}. -/)
  (proof := /-- \cref{lem:mixed-difference-insert} for a common element. -/)
  (latexEnv := "lemma")]
theorem mixedDiff_eq_zero_of_mem (hA : j ∈ A) (hV : j ∈ V) : mixedDiff A f V = 0 := by
  rw [← insert_erase hA, mixedDiff_insert f V (notMem_erase j A), insert_eq_of_mem hV, sub_self]

/-- The mixed differences of a constant vanish. -/
-- leanbrowse: supporting = first properties
@[blueprint "lem:mixed-difference-const"
  (title := /-- Mixed differences of a constant -/)
  (statement := /-- If $A\ne\emptyset$, then $\Delta_Ac=0$ for every constant $c$, in \cref{def:mixed-difference}. -/)
  (proof := /-- \cref{lem:mixed-difference-insert-inside}. -/)
  (latexEnv := "lemma")]
theorem mixedDiff_const (hA : A.Nonempty) (c : M) : mixedDiff A (fun _ ↦ c) V = 0 := by
  obtain ⟨j, hj⟩ := hA
  rw [← insert_erase hj, mixedDiff_insert_eq_mixedDiff_sub _ V (notMem_erase j A)]
  simp [mixedDiff]

/-- **Product rule** for mixed differences. -/
@[blueprint "prop:mixed-difference-mul"
  (title := /-- Product rule for mixed differences -/)
  (statement := /-- For functions with values in a commutative ring, $\Delta_A(fg)(V)=\sum_{T\subseteq A}\Delta_Tf\bigl((A\setminus T)\cup V\bigr)\,\Delta_{A\setminus T}g(V)$ in \cref{def:mixed-difference}. -/)
  (proof := /-- Induction on $A$. The difference of a product in one direction is $(\Delta_jf)\,g+f(\cdot\cup\{j\})\,\Delta_jg$. Use \cref{lem:mixed-difference-insert-inside}. -/)
  (latexEnv := "proposition")]
theorem mixedDiff_mul [CommRing R] (f g : Finset α → R) (A : Finset α) :
    mixedDiff A (fun T ↦ f T * g T) V =
      ∑ T ∈ A.powerset, mixedDiff T f ((A \ T) ∪ V) * mixedDiff (A \ T) g V := by
  induction A using Finset.induction_on generalizing f g with
  | empty => simp
  | @insert i A hi ih =>
    have h : (fun T ↦ f T * g T - f (insert i T) * g (insert i T)) = fun T ↦
        (f T - f (insert i T)) * g T + f (insert i T) * (g T - g (insert i T)) := by
      ext T; ring
    rw [mixedDiff_insert_eq_mixedDiff_sub _ V hi, h, mixedDiff_add, ih, ih, sum_powerset_insert hi,
      add_comm, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun T hT ↦ ?_
    have hit := notMem_mono (mem_powerset.1 hT) hi
    have h1 : insert i A \ T = insert i (A \ T) := insert_sdiff_of_notMem _ hit
    have h2 : insert i A \ insert i T = A \ T := by
      rw [insert_sdiff_insert, sdiff_insert_of_notMem hi]
    have h3 : mixedDiff T (fun T ↦ f (insert i T)) ((A \ T) ∪ V) =
        mixedDiff T f (insert i ((A \ T) ∪ V)) := by
      simp [mixedDiff, union_insert]
    rw [h1, h2, insert_union, h3, mixedDiff_insert_eq_mixedDiff_sub f _ hit,
      mixedDiff_insert_eq_mixedDiff_sub g V (fun h ↦ hi (mem_sdiff.1 h).1)]

/-- A value of a function of a finite set is the sum of its mixed differences in the directions
`A ⊆ B`, taken at the remaining elements of `B`. -/
@[blueprint "prop:mixed-difference-expansion"
  (title := /-- Expansion in mixed differences -/)
  (statement := /-- For every finite set $B$, $f(\emptyset)=\sum_{A\subseteq B}\Delta_Af(B\setminus A)$ in \cref{def:mixed-difference}. -/)
  (proof := /-- Induction on $B$ with \cref{lem:mixed-difference-insert}. -/)
  (latexEnv := "proposition")]
theorem sum_powerset_mixedDiff (B : Finset α) :
    ∑ A ∈ B.powerset, mixedDiff A f (B \ A) = f ∅ := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    rw [sum_powerset_insert hi, ← sum_add_distrib, ← ih]
    refine sum_congr rfl fun T hT ↦ ?_
    have hit := notMem_mono (mem_powerset.1 hT) hi
    rw [insert_sdiff_of_notMem _ hit, insert_sdiff_insert, sdiff_insert_of_notMem hi,
      mixedDiff_insert f _ hit]
    abel

end Finset

end

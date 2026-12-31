/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import ProbLib.QVE.Moments

import Architect
import Mathlib.Probability.Kernel.MeasurableIntegral
import ProbLib.Probability.Kernel.Bound

/-!
# The moments of the quadratic vector equation as sums over trees

Without shift, the moment function of order `2 k` is a sum over the trees with `k` nodes. We use
Mathlib's binary trees, which correspond to rooted plane trees with `k` edges: the right subtree of
a node is the tree above the last edge at the root, and the left subtree is the rest. In the weight
of a tree every edge contributes one integration against the kernel. For a variance matrix `s` the
weight is the sum of `∏ s (v e) (v e')` over all labellings of the vertices of the plane tree with
indices, where the product runs over the edges and the label of the root is given. This is the
leading term in the classical expansion of the moments of a random matrix over closed walks.

## Main definitions

* `BinaryTree.weight`: the weight of a tree.

## Main statements

* `BinaryTree.integrable_weight`: weights are integrable for a finite kernel.
* `QVE.moment_two_mul_eq_sum_trees`: the moment functions as sums over trees.

## Tags

quadratic vector equation, moments, plane tree, Catalan numbers
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace BinaryTree

variable {X : Type*} [MeasurableSpace X]

/-- The weight of a binary tree with respect to a kernel: `1` for the empty tree, and for a node with
subtrees `l` and `r` the weight of `l` times the integral of the weight of `r`. If a weight is not
integrable, its integral has the junk value `0`. This does not happen for finite kernels, see
`BinaryTree.integrable_weight`. -/
@[blueprint "def:tree-weight"
  (title := /-- Weight of a tree -/)
  (statement := /-- For a kernel $\kappa$ on $X$ define functions $w_t\colon X\to\mathbb R$ for binary trees $t$ by $w_\varnothing=1$ and $w_t(x)=w_l(x)\int w_r\,d\kappa_x$ for the tree $t$ with the subtrees $l$ and $r$ at its root. -/)]
noncomputable def weight (κ : Kernel X X) : BinaryTree Unit → X → ℝ
  | nil => fun _ ↦ 1
  | node _ l r => fun x ↦ l.weight κ x * ∫ y, r.weight κ y ∂κ x

variable {κ : Kernel X X}

/-- Weights are non-negative. -/
@[blueprint "lem:tree-weight-nonneg"
  (title := /-- Weights are non-negative -/)
  (statement := /-- The functions of \cref{def:tree-weight} satisfy $w_t\ge0$. -/)
  (proof := /-- Induction on the tree. -/)
  (latexEnv := "lemma")]
theorem weight_nonneg (t : BinaryTree Unit) (x : X) : 0 ≤ t.weight κ x := by
  induction t generalizing x with
  | nil => exact zero_le_one
  | node _ l r hl hr => exact mul_nonneg (hl x) (integral_nonneg hr)

/-- Weights are measurable. -/
-- leanbrowse: supporting = measurability of weights
@[blueprint "lem:tree-weight-measurable"
  (title := /-- Weights are measurable -/)
  (statement := /-- The functions of \cref{def:tree-weight} are measurable. -/)
  (proof := /-- Induction on the tree. Integration against a kernel preserves measurability. -/)
  (latexEnv := "lemma")]
theorem stronglyMeasurable_weight (t : BinaryTree Unit) :
    StronglyMeasurable (t.weight κ) := by
  induction t with
  | nil => exact stronglyMeasurable_const
  | node _ l r hl hr => exact hl.mul hr.integral_kernel

/-- The weight of a tree with `k` nodes is at most the `k`-th power of the total mass. -/
@[blueprint "lem:tree-weight-bound"
  (title := /-- Bound for the weights -/)
  (statement := /-- Let $\kappa$ be a finite kernel with $\kappa_x(X)\le M$ for all $x$. The functions of \cref{def:tree-weight} satisfy $w_t\le M^k$ if $t$ has $k$ nodes. -/)
  (proof := /-- Induction on the tree. Weights are non-negative by \cref{lem:tree-weight-nonneg}. -/)
  (latexEnv := "lemma")]
theorem weight_le [IsFiniteKernel κ] {M : ℝ} (hM : ∀ x, (κ x).real Set.univ ≤ M)
    (t : BinaryTree Unit) (x : X) : t.weight κ x ≤ M ^ t.numNodes := by
  have hM0 : 0 ≤ M := measureReal_nonneg.trans (hM x)
  induction t generalizing x with
  | nil => exact le_rfl
  | node _ l r hl hr =>
    have h1 : ∫ y, r.weight κ y ∂κ x ≤ M ^ r.numNodes * M := by
      refine (le_abs_self _).trans ((norm_integral_le_of_norm_le_const (μ := κ x)
        (f := r.weight κ) (C := M ^ r.numNodes) (.of_forall fun y ↦ ?_)).trans
          (mul_le_mul_of_nonneg_left (hM x) (by positivity)))
      rw [Real.norm_of_nonneg (weight_nonneg r y)]
      exact hr y
    calc l.weight κ x * ∫ y, r.weight κ y ∂κ x
        ≤ M ^ l.numNodes * (M ^ r.numNodes * M) :=
          mul_le_mul (hl x) h1 (integral_nonneg (weight_nonneg r)) (by positivity)
      _ = M ^ (l.numNodes + r.numNodes + 1) := by ring

/-- Weights are integrable with respect to every finite measure if the kernel is finite. -/
@[blueprint "lem:tree-weight-integrable"
  (title := /-- Weights are integrable -/)
  (statement := /-- If $\kappa$ is a finite kernel, then the functions of \cref{def:tree-weight} are integrable with respect to every finite measure. -/)
  (proof := /-- They are measurable by \cref{lem:tree-weight-measurable} and bounded by \cref{lem:tree-weight-nonneg,lem:tree-weight-bound}. -/)
  (latexEnv := "lemma")]
theorem integrable_weight [IsFiniteKernel κ] (t : BinaryTree Unit) (ν : Measure X)
    [IsFiniteMeasure ν] : Integrable (t.weight κ) ν := by
  refine .of_bound (stronglyMeasurable_weight t).aestronglyMeasurable
    (κ.bound.toReal ^ t.numNodes) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (weight_nonneg t x)]
  exact weight_le κ.measureReal_univ_le_bound t x

end BinaryTree

namespace QVE

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X}

/-- **Tree formula for the moments.** For a finite kernel without shift the moment function of order
`2 k` is the sum of the weights of the trees with `k` nodes. For a Markov kernel all weights are `1`,
and the sum is the number of trees, a Catalan number, see `QVE.moment_two_mul_eq_catalan`. -/
@[blueprint "thm:qve-moment-trees"
  (title := /-- Moments as sums over trees -/)
  (statement := /-- Let $\kappa$ be a finite kernel and $a=0$. The functions of \cref{def:qve-moment} satisfy $\mu_{2k}(x)=\sum_tw_t(x)$, where $t$ runs through the binary trees with $k$ nodes and $w_t$ is the weight of \cref{def:tree-weight}. -/)
  (proof := /-- Induction on $k$ with \cref{lem:qve-moment-even-recursion}. A tree with $k+1$ nodes consists of two subtrees with $p$ and $q$ nodes, $p+q=k$. The integral and the sum over the right subtrees can be exchanged by \cref{lem:tree-weight-integrable}. -/)
  (latexEnv := "theorem")]
theorem moment_two_mul_eq_sum_trees [IsFiniteKernel κ] (k : ℕ) (x : X) :
    moment κ 0 (2 * k) x = ∑ t ∈ BinaryTree.treesOfNumNodesEq k, t.weight κ x := by
  induction k using Nat.strong_induction_on generalizing x with
  | _ k ih =>
  match k with
  | 0 => simp [BinaryTree.weight]
  | k + 1 =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, moment_two_mul_add_two,
      BinaryTree.treesOfNumNodesEq_succ, sum_biUnion]
    · refine sum_congr rfl fun p hp ↦ ?_
      have hpq := mem_antidiagonal.1 hp
      rw [sum_map, sum_product, ih _ (by lia), sum_mul]
      refine sum_congr rfl fun l _ ↦ ?_
      simp_rw [fun y ↦ ih p.2 (by lia) y]
      rw [integral_finsetSum _ fun t _ ↦ t.integrable_weight (κ x), mul_sum]
      rfl
    · intro p hp q hq hpq
      rw [Function.onFun, disjoint_left]
      intro t ht ht'
      simp only [mem_map, mem_product, BinaryTree.mem_treesOfNumNodesEq] at ht ht'
      obtain ⟨⟨a, b⟩, ⟨h1, h2⟩, rfl⟩ := ht
      obtain ⟨⟨c, d⟩, ⟨h3, h4⟩, h5⟩ := ht'
      obtain ⟨-, rfl, rfl⟩ := BinaryTree.node.inj h5
      exact hpq (Prod.ext (h1.symm.trans h3) (h2.symm.trans h4))

end QVE

end

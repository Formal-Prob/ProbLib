/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhe Zhang, Jason D. Lee, Fanghui Liu, The ProbLib contributors
-/
module

public import Mathlib.Analysis.Convex.Integral

import Architect

/-!
# Jensen's inequality on a convex set that need not be closed

Mathlib proves Jensen's inequality for a function that is convex and continuous on a closed convex
set (`ConvexOn.map_integral_le`). Here the set may be open, for example a nonempty open interval.
Continuity is needed only at the mean, within the set.

## Main statements

* `ConcaveOn.le_map_integral_of_continuousWithinAt`,
  `ConvexOn.map_integral_le_of_continuousWithinAt`: **Jensen's inequality**.

## Sources

Adapted from StatsMLlib (https://github.com/Lean-MoDS/StatsMLlib), commit
edcd3104f1eaf6b2eba9d2fc7ecb0f09aa7f606f, file `StatsMLlib/Probability/RandomMatrix/Lieb.lean`,
result `RMT.concaveOn_integral_le_of_continuousWithinAt`. Changes: a shorter end of the proof with
filters, and the version for convex functions.

## Tags

Jensen's inequality, convex function, concave function
-/

public section

open MeasureTheory Filter
open scoped Topology

variable {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {s : Set E} {g : E → ℝ} {f : α → E}

/-- **Jensen's inequality** for a concave function on a convex set `s` that need not be closed. The
function has to be continuous within `s` at the mean `∫ f`. The mean lies in the closure of `s`. If
it is not in `s`, the assumption says that `g (∫ f)` is the limit of `g` along `s`. -/
@[blueprint "thm:jensen-concave"
  (title := /-- Jensen's inequality for concave functions on a possibly nonclosed set -/)
  (statement := /-- Let $E$ be a real Banach space, $s\subseteq E$ a convex set, $g:E\to\mathbb R$ concave on $s$, and $X$ an integrable random variable with values in $s$ almost surely such that $g(X)$ is integrable. If $g$ is continuous at $\mathbb EX$ within $s$, then $\mathbb E g(X)\le g(\mathbb EX)$. -/)
  (proof := /-- The set $H=\{(x,y):x\in s,\ y\le g(x)\}$ is convex, so $(\mathbb EX,\mathbb Eg(X))$ lies in its closure. If $g(\mathbb EX)<m<\mathbb Eg(X)$, then by continuity points of $H$ near $(\mathbb EX,\mathbb Eg(X))$ satisfy $y>m>g(x)$, a contradiction. -/)
  (latexEnv := "theorem")]
theorem ConcaveOn.le_map_integral_of_continuousWithinAt (hg : ConcaveOn ℝ s g)
    (hgc : ContinuousWithinAt g s (∫ x, f x ∂μ)) (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ)
    (hgi : Integrable (g ∘ f) μ) : ∫ x, g (f x) ∂μ ≤ g (∫ x, f x ∂μ) := by
  have h : (∫ x, f x ∂μ, ∫ x, g (f x) ∂μ) ∈ closure {p : E × ℝ | p.1 ∈ s ∧ p.2 ≤ g p.1} := by
    rw [← integral_pair (g := fun x ↦ g (f x)) hfi hgi]
    exact hg.convex_hypograph.closure.integral_mem isClosed_closure
      (hfs.mono fun x hx ↦ subset_closure ⟨hx, le_rfl⟩) (hfi.prodMk hgi)
  by_contra! hlt
  obtain ⟨m, hm₁, hm₂⟩ := exists_between hlt
  have h₁ : ∀ᶠ z in 𝓝 (∫ x, f x ∂μ), z ∈ s → g z < m :=
    eventually_nhdsWithin_iff.1 (hgc.eventually_lt_const hm₁)
  have h₂ := (h₁.prod_nhds (lt_mem_nhds hm₂)).and_frequently (mem_closure_iff_frequently.1 h)
  obtain ⟨p, ⟨hp₁, hp₂⟩, hps, hp⟩ := h₂.exists
  exact ((hp₁ hps).trans hp₂).not_ge hp

/-- **Jensen's inequality** for a convex function on a convex set `s` that need not be closed. The
function has to be continuous within `s` at the mean `∫ f`. The mean lies in the closure of `s`. If
it is not in `s`, the assumption says that `g (∫ f)` is the limit of `g` along `s`. -/
@[blueprint "thm:jensen-convex"
  (title := /-- Jensen's inequality for convex functions on a possibly nonclosed set -/)
  (statement := /-- Let $E$ be a real Banach space, $s\subseteq E$ a convex set, $g:E\to\mathbb R$ convex on $s$, and $X$ an integrable random variable with values in $s$ almost surely such that $g(X)$ is integrable. If $g$ is continuous at $\mathbb EX$ within $s$, then $g(\mathbb EX)\le\mathbb E g(X)$. -/)
  (proof := /-- Apply \cref{thm:jensen-concave} to $-g$. -/)
  (latexEnv := "theorem")]
theorem ConvexOn.map_integral_le_of_continuousWithinAt (hg : ConvexOn ℝ s g)
    (hgc : ContinuousWithinAt g s (∫ x, f x ∂μ)) (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ)
    (hgi : Integrable (g ∘ f) μ) : g (∫ x, f x ∂μ) ≤ ∫ x, g (f x) ∂μ := by
  have h := hg.neg.le_map_integral_of_continuousWithinAt hgc.neg hfs hfi hgi.neg
  simpa only [Pi.neg_apply, integral_neg, neg_le_neg_iff] using h

end

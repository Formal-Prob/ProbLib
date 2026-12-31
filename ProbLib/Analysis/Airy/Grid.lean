/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Airy.Polygon

import Architect

/-!
# Linear interpolation on a uniform grid

The same interpolant rounds smooth functions to polygons and separates the slowly varying
part of a rough potential. We work on closed cells for values and open cells for slopes.
Only finitely many cells meet any bounded interval.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace Airy

/-- Linear interpolation at multiples of a positive spacing. At spacing zero it returns
the constant value at zero. -/
@[blueprint "def:tw-grid"
  (title := /-- Uniform grid -/)
  (statement := /-- Join the samples $f(jh)$ by straight lines for $j\in\mathbb Z$, $h>0$. -/)]
def grid (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let a := (⌊x / h⌋ : ℝ) * h
  f a + (x - a) * ((f (a + h) - f a) / h)

variable {h x : ℝ} (hh : 0 < h) (f : ℝ → ℝ)

include hh

/-- The floor locates the half-open cell of a point. -/
@[blueprint "lem:tw-cell"
  (title := /-- Cell bounds -/)
  (statement := /-- For $a=h\lfloor x/h\rfloor$ and $h>0$, $a\le x<a+h$. -/)
  (proof := /-- Multiply the floor inequalities by $h$. -/)
  (latexEnv := "lemma")]
private lemma grid_cell (x : ℝ) :
    x ∈ Ico ((⌊x / h⌋ : ℝ) * h) ((⌊x / h⌋ : ℝ) * h + h) := by
  refine ⟨(le_div_iff₀ hh).mp (Int.floor_le _), ?_⟩
  simpa [add_mul] using (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x / h))

/-- The interpolant takes the prescribed nodal values. -/
-- leanbrowse: supporting = linear interpolation
@[blueprint "lem:tw-grid-node"
  (title := /-- Grid samples -/)
  (statement := /-- At a grid point \cref{def:tw-grid} gives the sample. -/)
  (proof := /-- The fractional part vanishes. -/)
  (latexEnv := "lemma")]
lemma grid_node (j : ℤ) : grid h f (j * h) = f (j * h) := by
  simp [grid, mul_div_cancel_right₀ _ hh.ne']

/-- Either adjacent cell gives the same value at a shared node. -/
-- leanbrowse: supporting = linear interpolation
@[blueprint "lem:tw-grid-eq"
  (title := /-- Closed cells -/)
  (statement := /-- \cref{def:tw-grid} is given by its chord on every closed cell. -/)
  (proof := /-- At the right endpoint use \cref{lem:tw-grid-node}. -/)
  (latexEnv := "lemma")]
lemma grid_eq (j : ℤ) (hx : x ∈ Icc (j * h) (j * h + h)) :
    grid h f x = f (j * h) + (x - j * h) * ((f (j * h + h) - f (j * h)) / h) := by
  rcases hx.2.eq_or_lt with rfl | ht
  · have hn := grid_node hh f (j + 1)
    push_cast at hn
    rw [add_mul, one_mul] at hn
    rw [hn, add_sub_cancel_left, mul_div_cancel₀ _ hh.ne', add_sub_cancel]
  · have hj : ⌊x / h⌋ = j := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ hh).mpr hx.1, (div_lt_iff₀ hh).mpr (by simpa [add_mul] using ht)⟩
    simp only [grid, hj]

/-- Inside a grid cell the derivative is the difference quotient of its samples. -/
@[blueprint "lem:tw-grid-deriv"
  (title := /-- Interior derivative -/)
  (statement := /-- On $(jh,jh+h)$ with $h>0$, the derivative of \cref{def:tw-grid} is $(f(jh+h)-f(jh))/h$. -/)
  (proof := /-- Differentiate \cref{lem:tw-grid-eq} locally. -/)
  (latexEnv := "lemma")]
lemma grid_deriv (j : ℤ) (hi : x ∈ Ioo (j * h) (j * h + h)) :
    deriv (grid h f) x = (f (j * h + h) - f (j * h)) / h := by
  have hd := (((hasDerivAt_id' x).sub_const (j * h)).mul_const
    ((f (j * h + h) - f (j * h)) / h)).const_add (f (j * h))
  rw [one_mul] at hd
  exact (hd.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem hi).mono fun _ hy ↦
    grid_eq hh f j (Ioo_subset_Icc_self hy))).deriv

/-- Almost every point lies in the interior of a cell with the indicated slope. -/
-- leanbrowse: supporting = linear interpolation
@[blueprint "lem:tw-grid-slope"
  (title := /-- Grid derivative -/)
  (statement := /-- For $h>0$ almost every point lies in an open cell of \cref{def:tw-grid} with derivative equal to its chord slope. -/)
  (proof := /-- Use \cref{lem:tw-grid-deriv,lem:tw-cell} outside the countable grid. -/)
  (latexEnv := "lemma")]
lemma grid_deriv_ae :
    ∀ᵐ x : ℝ, ∃ j : ℤ, x ∈ Ioo (j * h) (j * h + h) ∧
      deriv (grid h f) x = (f (j * h + h) - f (j * h)) / h := by
  have hn : ∀ᵐ x : ℝ, x ∉ range (fun j : ℤ ↦ (j : ℝ) * h) :=
    ae_iff.mpr (by
      simpa only [not_not, ofPred_mem_eq] using
        (countable_range (fun j : ℤ ↦ (j : ℝ) * h)).measure_zero volume)
  filter_upwards [hn] with x hx
  let j := ⌊x / h⌋
  have hc := grid_cell hh x
  have hi : x ∈ Ioo (j * h) (j * h + h) :=
    ⟨hc.1.lt_of_ne (fun he ↦ hx ⟨j, he⟩), hc.2⟩
  exact ⟨j, hi, grid_deriv hh f j hi⟩

/-- Only the grid nodes in the interval are needed as knots. -/
@[blueprint "lem:tw-grid-knots"
  (title := /-- Local knots -/)
  (statement := /-- At positive spacing \cref{def:tw-grid} has a finite affine subdivision on each bounded interval. -/)
  (proof := /-- Use \cref{lem:tw-cell,lem:tw-grid-eq} and exclude the next node. -/)
  (latexEnv := "lemma")]
private lemma grid_knots (u v : ℝ) :
    ∃ s : Finset ℝ, ∀ a b, u ≤ a → b ≤ v → a < b → (∀ x ∈ Ioo a b, x ∉ s) →
      ∃ p q : ℝ, ∀ x ∈ Icc a b, grid h f x = p * x + q := by
  classical
  refine ⟨(Finset.Icc ⌊u / h⌋ ⌊v / h⌋).image (fun j : ℤ ↦ (j : ℝ) * h), ?_⟩
  intro a b ha hb _ hs
  let j := ⌊a / h⌋
  have hc := grid_cell hh a
  have hend : b ≤ j * h + h := by
    by_contra! ht
    apply hs _ ⟨hc.2, ht⟩
    have he : (↑(j + 1 : ℤ) : ℝ) * h = j * h + h := by push_cast; ring
    refine Finset.mem_image.mpr ⟨j + 1, Finset.mem_Icc.mpr ⟨?_, ?_⟩, he⟩
    · exact (Int.floor_mono (div_le_div_of_nonneg_right ha hh.le)).trans
        (show ⌊a / h⌋ ≤ j + 1 by unfold j; omega)
    · exact Int.le_floor.mpr ((le_div_iff₀ hh).mpr (he.trans_le (ht.le.trans hb)))
  let p := (f (j * h + h) - f (j * h)) / h
  refine ⟨p, f (j * h) - (j * h) * p, fun y hy ↦ ?_⟩
  rw [grid_eq hh f j ⟨hc.1.trans hy.1, hy.2.trans hend⟩]
  dsimp [p]
  ring

/-- Grid interpolation is Lipschitz on compact intervals even for arbitrary samples. -/
-- leanbrowse: supporting = linear interpolation
@[blueprint "lem:tw-glip"
  (title := /-- Local grid bounds -/)
  (statement := /-- At positive spacing \cref{def:tw-grid} is Lipschitz on each $[u,v]$. -/)
  (proof := /-- Apply \cref{lem:tw-pieces} to \cref{lem:tw-grid-knots}. -/)
  (latexEnv := "lemma")]
lemma grid_lipschitzOn (u v : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (grid h f) (Icc u v) := by
  obtain ⟨s, hs⟩ := grid_knots hh f u v
  exact exists_lipschitzOnWith_of_affine s hs

/-- Interpolation is continuous for any sample values. -/
-- leanbrowse: supporting = linear interpolation
@[blueprint "lem:tw-cont"
  (title := /-- Continuous interpolation -/)
  (statement := /-- At positive spacing \cref{def:tw-grid} is continuous. -/)
  (proof := /-- Apply \cref{lem:tw-glip} around each point. -/)
  (latexEnv := "lemma")]
lemma continuous_grid : Continuous (grid h f) := by
  refine continuous_iff_continuousAt.mpr fun y ↦ ?_
  obtain ⟨_, hl⟩ := grid_lipschitzOn hh f (y - 1) (y + 1)
  exact hl.continuousOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Interpolation preserves the left boundary and enlarges the right support by at most one cell. -/
-- leanbrowse: supporting = linear interpolation
@[blueprint "lem:tw-grid-test"
  (title := /-- Interpolated tests -/)
  (statement := /-- For $h>0$, samples zero on $x\le0$ and $x>R$ give a test of \cref{def:tw-test} by \cref{def:tw-grid}, zero from $R+h$ onward. -/)
  (proof := /-- Use \cref{lem:tw-cell,lem:tw-grid-node,lem:tw-grid-knots,lem:tw-cont} and add the endpoints. -/)
  (latexEnv := "lemma")]
lemma grid_isTest {R : ℝ} (hl : ∀ x ≤ 0, f x = 0) (hr : ∀ x > R, f x = 0) :
    IsTest (grid h f) ∧ ∀ x ≥ R + h, grid h f x = 0 := by
  have left (y : ℝ) (hy : y ≤ 0) : grid h f y = 0 := by
    rcases hy.eq_or_lt with rfl | ht
    · simpa [hl 0 le_rfl] using grid_node hh f 0
    have hj : ⌊y / h⌋ < 0 := Int.floor_lt.mpr (by simpa using div_neg_of_neg_of_pos ht hh)
    have hn : (⌊y / h⌋ : ℝ) ≤ -1 := by exact_mod_cast (show ⌊y / h⌋ ≤ -1 by omega)
    simp [grid, hl _ ((grid_cell hh y).1.trans ht.le),
      hl ((⌊y / h⌋ : ℝ) * h + h) (by nlinarith)]
  have right (y : ℝ) (hy : R + h ≤ y) : grid h f y = 0 := by
    have ht : R < (⌊y / h⌋ : ℝ) * h := by linarith [(grid_cell hh y).2]
    simp [grid, hr _ ht, hr ((⌊y / h⌋ : ℝ) * h + h) (by linarith)]
  refine ⟨⟨continuous_grid hh f, ?_, left, ?_⟩, right⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := R + h))
    exact fun y hy ↦ ⟨le_of_not_ge fun h ↦ hy (left y h), le_of_not_ge fun h ↦ hy (right y h)⟩
  · obtain ⟨s, hs⟩ := grid_knots hh f 0 (R + h)
    refine ⟨insert 0 (insert (R + h) s), fun a b hab hn ↦ ?_⟩
    rcases le_or_gt b 0 with hb | hb
    · exact ⟨0, 0, fun y hy ↦ by simp [left y (hy.2.trans hb)]⟩
    rcases le_or_gt (R + h) a with ha | ha
    · exact ⟨0, 0, fun y hy ↦ by simp [right y (ha.trans hy.1)]⟩
    exact hs a b (le_of_not_gt fun h ↦ hn 0 ⟨h, hb⟩ (by simp))
      (le_of_not_gt fun h' ↦ hn (R + h) ⟨ha, h'⟩ (by simp)) hab
      fun y hy h' ↦ hn y hy (by simp [h'])

omit hh in
/-- Interpolating a linear combination is the same as combining the interpolants. -/
@[blueprint "lem:tw-grid-combine"
  (title := /-- Linearity of interpolation -/)
  (statement := /-- The map \cref{def:tw-grid} commutes with \cref{def:tw-combine}. -/)
  (proof := /-- Distribute both endpoint evaluations through the sum. -/)
  (latexEnv := "lemma")]
lemma grid_combine {d : ℕ} (h : ℝ) (v : Fin d → ℝ → ℝ) (c : Fin d → ℝ) :
    grid h (combine v c) = combine (fun j ↦ grid h (v j)) c := by
  funext x
  simp only [grid, combine, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Airy

end

end

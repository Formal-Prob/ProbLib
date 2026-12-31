/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Operator.Airy.Comparison

import Architect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Localization by complementary cutoffs

A sine and cosine of the same clipped angle split mass exactly.
On each bond the extra cost is quadratic in the angle increment.
Confinement then lets us discard the outer part with a uniform loss in the threshold.

## Tags

Tracy–Widom law, stochastic Airy operator, soft edge
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Airy

variable {N : ℕ}

/-- Multiply by a function sampled at the nodes. Empty vectors are unchanged. -/
-- leanbrowse: supporting = Node multiplier
@[blueprint "def:tw-sample-mul"
  (title := /-- Node multiplier -/)
  (statement := /-- Multiply entry $i$ by $w((i+1)h)$ using \cref{def:tw-mesh}. -/)]
def sampleMul (w : ℝ → ℝ) (u : Fin N → ℝ) (i : Fin N) : ℝ :=
  w ((↑(i.val + 1 : ℕ) : ℝ) * mesh N) * u i

/-- Node multiplication commutes with zero extension. -/
@[blueprint "lem:tw-node-sample-mul"
  (title := /-- Padded multiplication -/)
  (statement := /-- Apply \cref{def:tw-sample-mul} before or after \cref{def:tw-node} with the same result (\cref{def:tw-mesh}). -/)
  (proof := /-- Both exterior values remain zero. -/)
  (latexEnv := "lemma")]
private theorem node_sampleMul (w : ℝ → ℝ) (u : Fin N → ℝ) (i : ℕ) :
    node (sampleMul w u) i = w (i * mesh N) * node u i := by
  cases i with
  | zero => simp [node]
  | succ i => by_cases hi : i < N <;> simp [node, sampleMul, hi]

/-- Complementary trigonometric multipliers preserve total mass. -/
@[blueprint "lem:tw-split-mass"
  (title := /-- Mass splitting -/)
  (statement := /-- The sum of \cref{def:tw-mass-grid} after the cosine and sine \cref{def:tw-sample-mul} equals the original mass. -/)
  (proof := /-- Use \cref{lem:tw-trapezoid-sum} and the Pythagorean identity (\cref{def:tw-mesh}). -/)
  (latexEnv := "lemma")]
private theorem split_mass (α : ℝ → ℝ) (u : Fin N → ℝ) :
    gridMass (sampleMul (Real.cos ∘ α) u) + gridMass (sampleMul (Real.sin ∘ α) u) = gridMass u := by
  simp only [gridMass, cells_trapezoidSq, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [sampleMul, Function.comp_apply, mul_pow, ← add_mul, Real.cos_sq_add_sin_sq, one_mul]

/-- Only the mixed product changes under complementary cutoffs. -/
@[blueprint "lem:tw-split-bond-eq"
  (title := /-- Bond identity -/)
  (statement := /-- The change in \cref{def:tw-bond} is the bond coefficient times $uv/h$ times the squared chord length on the circle. -/)
  (proof := /-- Expand \cref{def:tw-cell-kinetic} and use the two unit length identities. -/)
  (latexEnv := "lemma")]
private theorem split_bond_eq (h x δ z u v a b : ℝ) :
    bond h x δ z (Real.cos a * u) (Real.cos b * v) +
      bond h x δ z (Real.sin a * u) (Real.sin b * v) - bond h x δ z u v =
      (√(1 - h ^ 2 * x) + δ) * u * v *
        ((Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2) / h := by
  unfold bond cellKinetic
  simp only [div_eq_mul_inv]
  linear_combination
    ((1 + δ) * u ^ 2 * h⁻¹ + z * u ^ 2 - (√(1 - h ^ 2 * x) + δ) * u * v * h⁻¹) *
      Real.cos_sq_add_sin_sq a +
    ((1 + δ) * v ^ 2 * h⁻¹ - z * v ^ 2 - (√(1 - h ^ 2 * x) + δ) * u * v * h⁻¹) *
      Real.cos_sq_add_sin_sq b

/-- The extra cost is at most four times the squared slope bound times the mass. -/
@[blueprint "lem:tw-split-bond"
  (title := /-- Cost on a bond -/)
  (statement := /-- For $h>0$, $x\ge0$, $|\delta|\le1$ and angle increment at most $ch$, splitting \cref{def:tw-bond} costs at most $4c^2$ times \cref{def:tw-trapezoid}. -/)
  (proof := /-- Bound the chord components in \cref{lem:tw-split-bond-eq} by the angle increment and use $2|uv|\le u^2+v^2$. -/)
  (latexEnv := "lemma")]
private theorem split_bond {h x δ a b c : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (hd : |δ| ≤ 1)
    (hab : |a - b| ≤ c * h) (z u v : ℝ) :
    bond h x δ z (Real.cos a * u) (Real.cos b * v) +
      bond h x δ z (Real.sin a * u) (Real.sin b * v) - bond h x δ z u v ≤
      4 * c ^ 2 * trapezoidSq h u v := by
  have ht : |√(1 - h ^ 2 * x) + δ| ≤ 2 := by
    have he : √(1 - h ^ 2 * x) ≤ 1 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by norm_num, by linarith [mul_nonneg (sq_nonneg h) hx]⟩
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith)
  have hp : |u * v| ≤ (u ^ 2 + v ^ 2) / 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (u + v), sq_nonneg (u - v)]
  have hs := pow_le_pow_left₀ (abs_nonneg _) ((Real.abs_sin_sub_sin_le a b).trans hab) 2
  have hc := pow_le_pow_left₀ (abs_nonneg _) ((Real.abs_cos_sub_cos_le a b).trans hab) 2
  rw [sq_abs] at hs hc
  rw [split_bond_eq, mul_assoc (√_ + δ) u v, div_le_iff₀ hh]
  refine (mul_le_mul ((le_abs_self _).trans ?_) (add_le_add hc hs) (by positivity)
    (show 0 ≤ 2 * ((u ^ 2 + v ^ 2) / 2) by positivity)).trans ?_
  · rw [abs_mul]
    exact mul_le_mul ht hp (abs_nonneg _) (by norm_num)
  · unfold trapezoidSq
    exact le_of_eq (by ring)

/-- Complementary cutoffs increase the total form by at most a fixed multiple of the mass. -/
@[blueprint "lem:tw-split-form"
  (title := /-- Localization identity -/)
  (statement := /-- Under \cref{def:tw-controlled} for $0<\sqrt h\le1$, splitting \cref{def:tw-lattice-form} by an angle varying by at most $ch$ over each step $h$ costs at most $4c^2$ times \cref{def:tw-mass-grid} (\cref{def:tw-mesh,def:tw-row,def:tw-sample-mul}). -/)
  (proof := /-- Sum \cref{lem:tw-split-bond} using \cref{lem:tw-node-sample-mul,lem:tw-all-deviations} (\cref{def:tw-cells,def:tw-row-bond,def:tw-trapezoid,def:tw-deviation,def:tw-noise-path,def:tw-node,def:tw-bond}). -/)
  (latexEnv := "lemma")]
private theorem split_form {A c : ℝ} {r : JacobiRow N} (hr : Controlled A r)
    (hh : 0 < mesh N) (hs : √(mesh N) ≤ 1) (α : ℝ → ℝ)
    (ha : ∀ x, |α x - α (x + mesh N)| ≤ c * mesh N) (u : Fin N → ℝ) :
    latticeForm r (sampleMul (Real.cos ∘ α) u) + latticeForm r (sampleMul (Real.sin ∘ α) u) -
        latticeForm r u ≤
      4 * c ^ 2 * gridMass u := by
  unfold latticeForm gridMass cells rowBond
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, node_sampleMul,
    Function.comp_apply]
  refine Finset.sum_le_sum fun i _ ↦ split_bond hh (by positivity)
    ((hr.abs_deviation_le i).trans hs) ?_ _ _ _
  simpa [add_mul] using ha (i * mesh N)

/-! ## Discarding the outer part -/

/-- If a vector vanishes through radius plus one, every active cell starts beyond the radius. -/
@[blueprint "lem:tw-outer"
  (title := /-- Outer support -/)
  (statement := /-- For $0<h\le1$, vanishing of \cref{def:tw-node} through $R+1$ implies \cref{def:tw-free-grid} dominates $R$ times \cref{def:tw-mass-grid} (\cref{def:tw-mesh}). -/)
  (proof := /-- Use \cref{lem:tw-weights} outside and zero endpoint values inside (\cref{def:tw-cells,def:tw-trapezoid,def:tw-cell-mass,def:tw-cell-kinetic}). -/)
  (latexEnv := "lemma")]
private theorem outer (hh : 0 < mesh N) (h1 : mesh N ≤ 1) (R : ℝ) (u : Fin N → ℝ)
    (hu : ∀ i : ℕ, i * mesh N ≤ R + 1 → node u i = 0) :
    R * gridMass u ≤ gridFree u := by
  unfold gridMass gridFree cells
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : R ≤ i * mesh N
  · obtain ⟨hk, hm, hm'⟩ := cellKinetic_nonneg_and_cellMass_bounds hh (node u i) (node u (i + 1))
    exact (mul_le_mul_of_nonneg_right hi (hm.trans hm')).trans (le_add_of_nonneg_left hk)
  · rw [hu i (by linarith), hu (i + 1) (by push_cast; linarith)]
    simp [cellKinetic, trapezoidSq]

/-- A clipped ramp gives an angle with small increments and constant ends. -/
@[blueprint "lem:tw-angle"
  (title := /-- Clipped angle -/)
  (statement := /-- For $R,c>0$ an angle is zero through $R$, equals $\pi/2$ beyond some $S>0$, and varies by at most $ch$ over distance $h>0$. -/)
  (proof := /-- Clip $c(x-R)$ between zero and $\pi/2$. -/)
  (latexEnv := "lemma")]
private theorem angle {R c : ℝ} (hr : 0 < R) (hc : 0 < c) :
    ∃ S : ℝ, 0 < S ∧ ∃ α : ℝ → ℝ, (∀ x ≤ R, α x = 0) ∧
      (∀ x > S, α x = Real.pi / 2) ∧ ∀ x h : ℝ, 0 < h → |α x - α (x + h)| ≤ c * h := by
  refine ⟨R + Real.pi / 2 / c, by positivity,
    fun x ↦ min (Real.pi / 2) (max 0 ((x - R) * c)), ?_, ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hc.le),
      min_eq_right (by positivity)]
  · intro x hx
    exact min_eq_left (le_max_of_le_right
      ((div_le_iff₀ hc).mp (by linarith)))
  · intro x h hh
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le
      (by simp only [sub_self, abs_zero]; positivity) ?_)
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le
      (by simp only [sub_self, abs_zero]; positivity) ?_)
    rw [show (x - R) * c - (x + h - R) * c = -(c * h) by ring, abs_neg,
      abs_of_pos (by positivity)]

/-- One multiplier sends every sufficiently low vector to a strict trial on bounded support. -/
-- leanbrowse: supporting = Localization of a plane
@[blueprint "lem:tw-localize"
  (title := /-- Localization of a plane -/)
  (statement := /-- For $a<b$ and fixed control there is a fixed positive radius and multiplier sending every nonzero vector below or at $a$ to a vector strictly below $b$ supported within that radius for $0<\sqrt h\le1/16$ (\cref{def:tw-mesh,def:tw-supported-below,def:tw-lattice-form,def:tw-controlled,def:tw-row,def:tw-sample-mul,def:tw-mass-grid}). -/)
  (proof := /-- Choose the angular slope with $4c^2<b-a$ and bound the outer form below by $b$ times its mass using \cref{lem:tw-coercive,lem:tw-outer,lem:tw-angle,lem:tw-split-form,lem:tw-split-mass,lem:tw-node-sample-mul,lem:tw-mass-nonneg} (\cref{def:tw-cells,def:tw-trapezoid,def:tw-free-grid,def:tw-node,lem:tw-trapezoid-sum}). -/)
  (latexEnv := "lemma")]
theorem exists_cutoff_of_lt (A : ℝ) {a b : ℝ} (hab : a < b) :
    ∃ S : ℝ, 0 < S ∧ ∃ w : ℝ → ℝ, ∀ {N : ℕ} {r : JacobiRow N}, Controlled A r →
      0 < mesh N → √(mesh N) ≤ 1 / 16 → ∀ u : Fin N → ℝ,
      IsSupportedBelow S (sampleMul w u) ∧ (u ≠ 0 → latticeForm r u ≤ a * gridMass u →
        latticeForm r (sampleMul w u) < b * gridMass (sampleMul w u)) := by
  obtain ⟨C, hc, hfree⟩ := gridFree_le_latticeForm_add A
  let R := 8 * (|b| + C)
  let c := √(b - a) / 4
  have hg : 0 < b - a := sub_pos.mpr hab
  have hcost : a + 4 * c ^ 2 < b := by
    unfold c
    nlinarith [Real.sq_sqrt hg.le]
  obtain ⟨S, hs, α, hl, hr, hd⟩ := angle (R := R + 1) (c := c)
    (by unfold R; positivity) (by unfold c; positivity)
  refine ⟨S, hs, Real.cos ∘ α, fun {n r} ht hh hsmall u ↦ ⟨?_, ?_⟩⟩
  · intro i hi
    rw [node_sampleMul, Function.comp_apply, hr _ hi, Real.cos_pi_div_two, zero_mul]
  intro hu hq
  let v := sampleMul (Real.sin ∘ α) u
  have h1 : mesh n ≤ 1 := by nlinarith [Real.sq_sqrt hh.le, Real.sqrt_nonneg (mesh n)]
  have hout := outer hh h1 R v (by
    intro i hi
    unfold v
    rw [node_sampleMul, Function.comp_apply, hl _ hi, Real.sin_zero, zero_mul])
  have hm : 0 ≤ gridMass v := by
    rw [gridMass, cells_trapezoidSq]
    exact mul_nonneg hh.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hv : b * gridMass v ≤ latticeForm r v := by
    unfold R at hout
    linarith only [hout, hfree ht hh hsmall v, mul_le_mul_of_nonneg_right (le_abs_self b) hm]
  have hsplit := split_form ht hh (by linarith) α (fun x ↦ hd x _ hh) u
  unfold v at hv
  linarith only [hv, hq, hsplit, mul_lt_mul_of_pos_right hcost (gridMass_pos hh hu),
    congrArg (b * ·) (split_mass α u)]

end Airy

end

end

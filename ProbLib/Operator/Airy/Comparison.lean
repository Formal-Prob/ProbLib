/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Operator.Airy.Form

import Architect
import ProbLib.Analysis.Airy.Noise

/-!
# Global and local estimates for a bond

A common growth bound on the noise path and bond errors of size at most `√h` give a uniform
lower bound on the Jacobi form for small mesh width `h`. The potential controls the gradient
near the last site, where the smooth bond vanishes. On bounded intervals a first-order
expansion of the profile and uniform convergence of the noise path let us transfer strict
trial inequalities in both directions between the lattice and its interpolant.

## Tags

Tracy–Widom law, stochastic Airy operator, soft edge
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Airy

variable {h x u v t δ : ℝ} {N : ℕ}

/-! ## Scalar estimates -/

/-- Kinetic energy and mass are nonnegative, and the trapezoidal mass dominates the true mass. -/
-- leanbrowse: supporting = Positive cell weights
@[blueprint "lem:tw-weights"
  (title := /-- Positive cell weights -/)
  (statement := /-- For $h>0$, $K\ge0$ and $0\le M\le T$ with \cref{def:tw-cell-kinetic,def:tw-trapezoid,def:tw-cell-mass}. -/)
  (proof := /-- Expand the mass and use $(v-u)^2\le2(u^2+v^2)$. -/)
  (latexEnv := "lemma")]
theorem cellKinetic_nonneg_and_cellMass_bounds (hh : 0 < h) (u v : ℝ) :
    0 ≤ cellKinetic h u v ∧ 0 ≤ cellMass h u v ∧ cellMass h u v ≤ trapezoidSq h u v := by
  have hk : 0 ≤ cellKinetic h u v := by unfold cellKinetic; positivity
  refine ⟨hk, ?_, sub_le_self _ (by positivity)⟩
  unfold cellMass trapezoidSq cellKinetic
  field_simp
  nlinarith [sq_nonneg (v + u), sq_nonneg u, sq_nonneg v]

/-- The mass lies within the cell when computing its first moment. -/
@[blueprint "lem:tw-moment-bounds"
  (title := /-- Moment bounds -/)
  (statement := /-- For $h>0$, $xM\le X\le(x+h)M$ by \cref{def:tw-moment,def:tw-cell-mass}. -/)
  (proof := /-- Substitute \cref{def:tw-cell-kinetic,def:tw-trapezoid} and complete squares. -/)
  (latexEnv := "lemma")]
private theorem moment_bounds (hh : 0 < h) (x u v : ℝ) :
    x * cellMass h u v ≤ moment h x u v ∧
      moment h x u v ≤ (x + h) * cellMass h u v := by
  have hm : cellMass h u v = h * (u ^ 2 + u * v + v ^ 2) / 3 := by
    unfold cellMass trapezoidSq cellKinetic
    field_simp
    ring
  unfold moment
  rw [hm]
  constructor <;> linarith only [mul_nonneg (sq_nonneg h) (sq_nonneg (u + v)),
    mul_nonneg (sq_nonneg h) (sq_nonneg u), mul_nonneg (sq_nonneg h) (sq_nonneg v)]

/-- The missing bond weight controls position up to the last cell. -/
@[blueprint "lem:tw-profile"
  (title := /-- Confining weight -/)
  (statement := /-- For $x\ge0$ and $h^2x\le1$, put $t=\sqrt{1-h^2x}$. Then $t\ge0$, $0\le1-t\le h^2x$ and $2(1-t)=h^2x+(1-t)^2$. -/)
  (proof := /-- Square the profile. -/)
  (latexEnv := "lemma")]
private theorem profile (hx : 0 ≤ x) (hl : h ^ 2 * x ≤ 1) :
    let t := √(1 - h ^ 2 * x)
    0 ≤ t ∧ 0 ≤ 1 - t ∧ 1 - t ≤ h ^ 2 * x ∧
      2 * (1 - t) = h ^ 2 * x + (1 - t) ^ 2 := by
  intro t
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hs : t ^ 2 = 1 - h ^ 2 * x := Real.sq_sqrt (sub_nonneg.mpr hl)
  have ht' : 0 ≤ 1 - t := by nlinarith [mul_nonneg (sq_nonneg h) hx]
  exact ⟨ht, ht', by nlinarith, by linarith⟩

/-- The smooth gradient and the missing weight sum to the smooth bond energy. -/
@[blueprint "lem:tw-bond-split"
  (title := /-- Weighted differences -/)
  (statement := /-- For $h>0$, \cref{def:tw-bond} without noise equals $(t+\delta)K+2(1-t)T/h^2$ using \cref{def:tw-cell-kinetic,def:tw-trapezoid}. -/)
  (proof := /-- Expand the square. -/)
  (latexEnv := "lemma")]
private theorem bond_split (hh : 0 < h) (x δ z u v : ℝ) :
    let t := √(1 - h ^ 2 * x)
    bond h x δ z u v + z * (v ^ 2 - u ^ 2) =
      (t + δ) * cellKinetic h u v + 2 * (1 - t) / h ^ 2 * trapezoidSq h u v := by
  intro t
  unfold t bond cellKinetic trapezoidSq
  field_simp
  ring

/-- The missing bond controls the gradient loss even when the profile vanishes. -/
@[blueprint "lem:tw-bond-lower"
  (title := /-- Global control on a cell -/)
  (statement := /-- For $0<h\le1$, $0\le h^2x\le1$, $|\delta|\le1/16$, the noiseless \cref{def:tw-bond} dominates $(K+xT)/8+(K+X)/16-T$ using \cref{def:tw-cell-kinetic,def:tw-trapezoid,def:tw-moment}. -/)
  (proof := /-- Use \cref{lem:tw-profile,lem:tw-weights,lem:tw-moment-bounds,lem:tw-bond-split} and bound squared differences by twice the sum of squares (\cref{def:tw-cell-mass}). -/)
  (latexEnv := "lemma")]
private theorem bond_lower (hh : 0 < h) (hs : h ≤ 1) (hx : 0 ≤ x) (hl : h ^ 2 * x ≤ 1)
    (hd : |δ| ≤ 1 / 16) (z u v : ℝ) :
    (cellKinetic h u v + x * trapezoidSq h u v) / 8 +
        (cellKinetic h u v + moment h x u v) / 16 - trapezoidSq h u v ≤
      bond h x δ z u v + z * (v ^ 2 - u ^ 2) := by
  let t := √(1 - h ^ 2 * x)
  let W := 2 * (1 - t) / h ^ 2 * trapezoidSq h u v
  obtain ⟨ht, ht', _, he⟩ := profile hx hl
  obtain ⟨hk, hm, hm'⟩ := cellKinetic_nonneg_and_cellMass_bounds hh u v
  have hp := hm.trans hm'
  have hW : x * trapezoidSq h u v ≤ W := by
    apply mul_le_mul_of_nonneg_right _ hp
    rw [le_div_iff₀ (by positivity)]
    linarith [sq_nonneg (1 - t)]
  have hK : (1 - t) * cellKinetic h u v ≤ 2 * W := by
    unfold W cellKinetic trapezoidSq
    field_simp
    nlinarith only [mul_nonneg ht' (sq_nonneg (u + v))]
  have hX := (moment_bounds hh x u v).2.trans (mul_le_mul_of_nonneg_left hm'
    (add_nonneg hx hh.le))
  rw [bond_split hh]
  change _ ≤ (t + δ) * cellKinetic h u v + W
  linarith only [hK, hW, hX, hp, mul_le_mul_of_nonneg_right hs hp,
    mul_nonneg hx hp, mul_nonneg ht hk, mul_le_mul_of_nonneg_right (abs_le.mp hd).1 hk]

/-! ## Coercivity -/

/-- The lattice mass is the scaled squared norm. It vanishes on the empty vector. -/
-- leanbrowse: supporting = Discrete mass
@[blueprint "def:tw-mass-grid"
  (title := /-- Discrete mass -/)
  (statement := /-- Sum \cref{def:tw-trapezoid} by \cref{def:tw-cells} at \cref{def:tw-mesh}. -/)]
def gridMass (u : Fin N → ℝ) : ℝ := cells (mesh N) u (fun _ ↦ trapezoidSq (mesh N))

/-- Sum kinetic energy and mass weighted at the left endpoint. The empty vector has zero energy. -/
-- leanbrowse: supporting = Discrete free energy
@[blueprint "def:tw-free-grid"
  (title := /-- Discrete free energy -/)
  (statement := /-- Use \cref{def:tw-cells,def:tw-mesh,def:tw-cell-kinetic,def:tw-trapezoid} to sum $K+xT$. -/)]
def gridFree (u : Fin N → ℝ) : ℝ :=
  cells (mesh N) u fun x a b ↦ cellKinetic (mesh N) a b + x * trapezoidSq (mesh N) a b

/-- The polygon noise bound applies to the discrete noise path. -/
@[blueprint "lem:tw-noise-path-bound"
  (title := /-- Step noise bound -/)
  (statement := /-- For some $C$ depending only on $A$, the pairing $\sum_i F_i(u_{i+1}^2-u_i^2)$ for \cref{def:tw-controlled} at positive size is bounded above by $\sum(K+X)/16+C\sum T$ (\cref{def:tw-cells,def:tw-mesh,def:tw-noise-path,def:tw-moment,def:tw-row,def:tw-cell-kinetic,def:tw-mass-grid}). -/)
  (proof := /-- Apply the polygon noise bound to the step noise path and sum the exact cell identities by \cref{lem:tw-noise,lem:tw-chord-test,lem:tw-form-cells,lem:tw-noise-path-cell,lem:tw-mass-cells,lem:tw-weights} (\cref{def:tw-mass,def:tw-cell-mass,def:tw-chord,def:tw-energy,def:tw-trapezoid,def:tw-deviation,def:tw-growth,def:tw-test,def:tw-node}). -/)
  (latexEnv := "lemma")]
private theorem exists_forall_cells_noisePath_mul_le (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} {r : JacobiRow N}, Controlled A r → 0 < mesh N →
      ∀ u : Fin N → ℝ,
      cells (mesh N) u (fun x a b ↦ noisePath r x * (b ^ 2 - a ^ 2)) ≤
        cells (mesh N) u (fun x a b ↦ cellKinetic (mesh N) a b + moment (mesh N) x a b) / 16 +
        C * gridMass u := by
  obtain ⟨C, hc, hnoise⟩ := exists_noise_bound A (1 / 16) (by norm_num)
  refine ⟨C, hc, fun {n r} hr hh u ↦ ?_⟩
  have hm : Measurable (noisePath r) := by
    exact Finset.measurable_fun_sum _ fun _ _ ↦
      Measurable.ite measurableSet_Ici measurable_const measurable_const
  have ht := hnoise hm hr.1 (chord_test hh u).1
  have hn := integral_chord_eq_cells hh u 0 0 0 (noisePath r)
    (fun i _ _ ↦ noisePath_eq_of_mem_Ioo r hh i)
  simp only [zero_mul, add_zero, zero_sub, integral_neg, cells, Finset.sum_neg_distrib,
    neg_inj] at hn
  have he : energy (fun _ ↦ 0) (chord (mesh n) u) =
      cells (mesh n) u (fun x a b ↦ cellKinetic (mesh n) a b + moment (mesh n) x a b) := by
    simpa [energy] using integral_chord_eq_cells hh u 1 1 0 (fun _ ↦ 0) (by simp)
  have hmass : mass (chord (mesh n) u) ≤ gridMass u := by
    rw [mass_cells hh]
    exact Finset.sum_le_sum fun i _ ↦ (cellKinetic_nonneg_and_cellMass_bounds hh _ _).2.2
  rw [hn, he, one_div, inv_mul_eq_div] at ht
  exact (le_abs_self _).trans (ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass hc)))

/-- The relative position of every cell is at most one. -/
@[blueprint "lem:tw-position-range"
  (title := /-- Position range -/)
  (statement := /-- For $i\le N$ we have $h^2(ih)\le1$ with \cref{def:tw-mesh}. -/)
  (proof := /-- Use \cref{lem:tw-ratio} and split off zero size. -/)
  (latexEnv := "lemma")]
private theorem mesh_sq_mul_position_le_one {i : ℕ} (hi : i ≤ N) :
    mesh N ^ 2 * (i * mesh N) ≤ 1 := by
  rw [mesh_ratio]
  exact div_le_one_of_le₀ (by exact_mod_cast hi) (by positivity)

/-- The same bound holds at the final bond. -/
-- leanbrowse: supporting = Boundary deviations
@[blueprint "lem:tw-all-deviations"
  (title := /-- Boundary deviations -/)
  (statement := /-- Under \cref{def:tw-controlled} all \cref{def:tw-deviation} terms are bounded by the square root of \cref{def:tw-mesh} (\cref{def:tw-row}). -/)
  (proof := /-- Deviations after the interior edges vanish (\cref{def:tw-noise-path,def:tw-growth}). -/)
  (latexEnv := "lemma")]
theorem Controlled.abs_deviation_le {A : ℝ} {r : JacobiRow N} (hr : Controlled A r) (i : ℕ) :
    |deviation r i| ≤ √(mesh N) := by
  by_cases hi : i < N
  · exact hr.2 ⟨i, hi⟩
  simp [deviation, hi]

/-- The centered form controls the gradient and spatial moment up to a mass shift. -/
-- leanbrowse: supporting = Uniform confinement
@[blueprint "lem:tw-coercive"
  (title := /-- Uniform confinement -/)
  (statement := /-- For each $A$ there is $C\ge0$ such that \cref{def:tw-controlled} and $0<\sqrt h\le1/16$ give \cref{def:tw-free-grid} at most eight times \cref{def:tw-lattice-form} shifted by $C$ times \cref{def:tw-mass-grid} (\cref{def:tw-mesh,def:tw-row}). -/)
  (proof := /-- Sum \cref{lem:tw-bond-lower} using \cref{lem:tw-all-deviations,lem:tw-position-range}, then apply \cref{lem:tw-noise-path-bound} (\cref{def:tw-row-bond,def:tw-cell-kinetic,def:tw-bond,def:tw-cells,def:tw-trapezoid,def:tw-deviation,def:tw-noise-path,def:tw-moment,def:tw-node}). -/)
  (latexEnv := "lemma")]
theorem gridFree_le_latticeForm_add (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} {r : JacobiRow N}, Controlled A r → 0 < mesh N →
      √(mesh N) ≤ 1 / 16 → ∀ u : Fin N → ℝ,
      gridFree u ≤ 8 * (latticeForm r u + C * gridMass u) := by
  obtain ⟨C, hc, hnoise⟩ := exists_forall_cells_noisePath_mul_le A
  refine ⟨C + 1, by positivity, fun {n r} hr hh hs u ↦ ?_⟩
  have h1 : mesh n ≤ 1 := by nlinarith [Real.sq_sqrt hh.le, Real.sqrt_nonneg (mesh n)]
  have hl := Finset.sum_le_sum (s := Finset.range (n + 1)) fun i hi ↦
    bond_lower hh h1 (show 0 ≤ i * mesh n by positivity)
      (mesh_sq_mul_position_le_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      ((hr.abs_deviation_le i).trans hs) (noisePath r (i * mesh n)) (node u i) (node u (i + 1))
  have h := hnoise hr hh u
  unfold gridFree latticeForm gridMass rowBond cells
  unfold gridMass cells at h
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div] at hl h ⊢
  linarith only [hl, h]

/-! ## Local errors -/

/-- On a bounded interval the effective potential differs from position by a quadratic error. -/
@[blueprint "lem:tw-profile-error"
  (title := /-- Local potential -/)
  (statement := /-- For $0<h$, $0\le x\le S$, $h^2x\le1$, $0\le2(1-t)/h^2-x\le h^2S^2$ for the square root profile. -/)
  (proof := /-- Apply the exact identity in \cref{lem:tw-profile}. -/)
  (latexEnv := "lemma")]
private theorem profile_error (hh : 0 < h) (hx : 0 ≤ x) (hl : h ^ 2 * x ≤ 1)
    {S : ℝ} (hs : x ≤ S) :
    let t := √(1 - h ^ 2 * x)
    |2 * (1 - t) / h ^ 2 - x| ≤ h ^ 2 * S ^ 2 := by
  intro t
  obtain ⟨_, ht, htx, he⟩ := profile hx hl
  have htS := htx.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg h))
  rw [div_sub' (by positivity : h ^ 2 ≠ 0), abs_div, abs_of_pos (sq_pos_of_pos hh),
    div_le_iff₀ (sq_pos_of_pos hh)]
  have eq : 2 * (1 - t) - h ^ 2 * x = (1 - t) ^ 2 := by linarith
  rw [eq, abs_of_nonneg (sq_nonneg _)]
  convert pow_le_pow_left₀ ht htS 2 using 1
  ring

/-- Replacing the position and mass terms by their left endpoint approximation costs little. -/
@[blueprint "lem:tw-moment-error"
  (title := /-- Local quadrature error -/)
  (statement := /-- For $h>0$, $0\le x\le S$ the error in $X-bM$ versus $(x-b)T$ is at most $hT+(S+|b|)h^2K/6$ using \cref{def:tw-moment,def:tw-cell-mass,def:tw-trapezoid,def:tw-cell-kinetic}. -/)
  (proof := /-- Use \cref{lem:tw-moment-bounds,lem:tw-weights} and the mass identity. -/)
  (latexEnv := "lemma")]
private theorem moment_error (hh : 0 < h) (hx : 0 ≤ x) {S : ℝ} (hs : x ≤ S) (b u v : ℝ) :
    |moment h x u v - b * cellMass h u v - (x - b) * trapezoidSq h u v| ≤
      h * trapezoidSq h u v + (S + |b|) * h ^ 2 / 6 * cellKinetic h u v := by
  obtain ⟨hk, _, hm⟩ := cellKinetic_nonneg_and_cellMass_bounds hh u v
  obtain ⟨hl, hu⟩ := moment_bounds hh x u v
  have hw : |x - b| ≤ S + |b| := (abs_sub _ _).trans
    (add_le_add (by rwa [abs_of_nonneg hx]) le_rfl)
  have ha := mul_le_mul_of_nonneg_right (abs_le.mp hw).1
    (show 0 ≤ trapezoidSq h u v - cellMass h u v from sub_nonneg.mpr hm)
  have hb := mul_le_mul_of_nonneg_right (abs_le.mp hw).2 (sub_nonneg.mpr hm)
  have hc := mul_le_mul_of_nonneg_left hm hh.le
  unfold cellMass at *
  have hp : 0 ≤ h * trapezoidSq h u v := by unfold trapezoidSq; positivity
  apply abs_le.mpr
  constructor <;> linarith only [hl, hu, ha, hb, hc, hp]

/-- The shifted energy error is controlled by kinetic energy and mass. -/
@[blueprint "lem:tw-local-bond"
  (title := /-- Local comparison on a cell -/)
  (statement := /-- For $h>0$, $0\le x\le S$, $h^2x\le1$, $|\delta|\le\sqrt h$, continuous $Y$ within $e$ of $z$ on the cell, the absolute difference between \cref{def:tw-cell-energy,def:tw-bond} after subtracting $b$ times each mass is at most $(e+\sqrt h+h^2S+(S+|b|)h^2/6)K+(e+h+h^2S^2)T$ (\cref{def:tw-trapezoid,def:tw-cell-mass,def:tw-cell-kinetic}). -/)
  (proof := /-- Combine \cref{lem:tw-cell-energy-error,lem:tw-profile,lem:tw-profile-error,lem:tw-moment-error,lem:tw-weights,lem:tw-bond-split} (\cref{def:tw-moment}). -/)
  (latexEnv := "lemma")]
private theorem local_bond {Y : ℝ → ℝ} (hY : Continuous Y) (hh : 0 < h)
    (hx : 0 ≤ x) (hl : h ^ 2 * x ≤ 1) {S : ℝ} (hs : x ≤ S) (hd : |δ| ≤ √h)
    {z e : ℝ} (he : 0 ≤ e) (hy : ∀ a ∈ Ioo x (x + h), |Y a - z| ≤ e) (b u v : ℝ) :
    |(cellEnergy Y h x u v - b * cellMass h u v) - (bond h x δ z u v - b * trapezoidSq h u v)| ≤
      (e + √h + h ^ 2 * S + (S + |b|) * h ^ 2 / 6) * cellKinetic h u v +
      (e + h + h ^ 2 * S ^ 2) * trapezoidSq h u v := by
  obtain ⟨hk, hm, hm'⟩ := cellKinetic_nonneg_and_cellMass_bounds hh u v
  obtain ⟨_, ht, ht', _⟩ := profile hx hl
  have htk := mul_le_mul_of_nonneg_right
    (ht'.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg h))) hk
  have hd' := abs_le.mp hd
  have hp := abs_le.mp (profile_error hh hx hl hs)
  have ha := abs_le.mp (abs_cellEnergy_sub_le hY hh he hy u v)
  have hw := abs_le.mp (moment_error hh hx hs b u v)
  have hb := bond_split hh x δ z u v
  have hu := hm.trans hm'
  apply abs_le.mpr
  constructor <;> linarith only [hb, ha, hw, mul_le_mul_of_nonneg_left hm' he,
    mul_le_mul_of_nonneg_right hd'.1 hk, mul_le_mul_of_nonneg_right hd'.2 hk,
    mul_le_mul_of_nonneg_right hp.1 hu, mul_le_mul_of_nonneg_right hp.2 hu,
    htk, mul_nonneg ht hk]

/-- A vector vanishes beyond a prescribed position. The empty vector always qualifies. -/
-- leanbrowse: supporting = Grid support
@[blueprint "def:tw-supported-below"
  (title := /-- Grid support -/)
  (statement := /-- All \cref{def:tw-node} values with $ih>S$ at \cref{def:tw-mesh} are zero. -/)]
def IsSupportedBelow (S : ℝ) (u : Fin N → ℝ) : Prop :=
  ∀ i : ℕ, S < i * mesh N → node u i = 0

/-- Local cell errors sum uniformly on all vectors supported in the interval. -/
@[blueprint "lem:tw-grid-compare"
  (title := /-- Summed error -/)
  (statement := /-- With \cref{def:tw-controlled,def:tw-supported-below}, continuous $Y$, positive mesh at most one, noise path error less than $e$ through $S+1$ and both cell coefficients at most $p$, the shifted form error is at most $p$ times the sum of free energy and mass (\cref{def:tw-mesh,def:tw-energy,def:tw-lattice-form,def:tw-mass,def:tw-noise-path,def:tw-free-grid,def:tw-row,def:tw-chord,def:tw-mass-grid}). -/)
  (proof := /-- Use \cref{lem:tw-local-bond,lem:tw-noise-path-cell,lem:tw-weights,lem:tw-energy-cells,lem:tw-mass-cells,lem:tw-all-deviations,lem:tw-position-range}. Cells beyond support vanish (\cref{def:tw-row-bond,def:tw-cell-energy,def:tw-cell-mass,def:tw-cell-kinetic,def:tw-bond,def:tw-cells,def:tw-trapezoid,def:tw-deviation,def:tw-node}). -/)
  (latexEnv := "lemma")]
private theorem grid_compare {Y : ℝ → ℝ} (hY : Continuous Y) {r : JacobiRow N}
    {A S e p b : ℝ} (hr : Controlled A r) (hh : 0 < mesh N) (h1 : mesh N ≤ 1)
    (he : 0 ≤ e) (hp : 0 ≤ p)
    (hy : ∀ t ∈ Icc 0 (S + 1), |noisePath r t - Y t| < e)
    (hk : e + √(mesh N) + mesh N ^ 2 * S + (S + |b|) * mesh N ^ 2 / 6 ≤ p)
    (hm : e + mesh N + mesh N ^ 2 * S ^ 2 ≤ p)
    (u : Fin N → ℝ) (hu : IsSupportedBelow S u) :
    |(energy Y (chord (mesh N) u) - b * mass (chord (mesh N) u)) -
      (latticeForm r u - b * gridMass u)| ≤ p * (gridFree u + gridMass u) := by
  rw [energy_cells hY hh, mass_cells hh]
  unfold gridFree gridMass latticeForm rowBond cells
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have hx : 0 ≤ i * mesh N := by positivity
  by_cases hs : i * mesh N ≤ S
  · have hy' (a : ℝ) (ha : a ∈ Ioo (i * mesh N) (i * mesh N + mesh N)) :
        |Y a - noisePath r (i * mesh N)| ≤ e := by
      rw [← noisePath_eq_of_mem_Ioo r hh i ha, abs_sub_comm]
      exact (hy a ⟨hx.trans ha.1.le, ha.2.le.trans (add_le_add hs h1)⟩).le
    refine (local_bond hY hh hx
      (mesh_sq_mul_position_le_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      hs (hr.abs_deviation_le i) he hy' b _ _).trans ?_
    obtain ⟨hd, ha, hc⟩ := cellKinetic_nonneg_and_cellMass_bounds hh (node u i) (node u (i + 1))
    have ht := ha.trans hc
    linarith only [mul_le_mul_of_nonneg_right hk hd, mul_le_mul_of_nonneg_right hm ht,
      mul_nonneg hp (mul_nonneg hx ht)]
  · have hs' : S < (↑(i + 1 : ℕ) : ℝ) * mesh N := by push_cast; linarith
    simp [hu i (not_le.mp hs), hu _ hs', bond, cellEnergy, cellMass, cellKinetic, trapezoidSq]

/-! ## Transferring strict inequalities -/

/-- A nonzero vector at positive spacing has positive lattice mass. -/
-- leanbrowse: supporting = Mass positivity
@[blueprint "lem:tw-mass-nonneg"
  (title := /-- Mass positivity -/)
  (statement := /-- For $h>0$, \cref{def:tw-mass-grid} is positive on nonzero vectors (\cref{def:tw-mesh}). -/)
  (proof := /-- Use \cref{lem:tw-trapezoid-sum} (\cref{def:tw-cells,def:tw-trapezoid}). -/)
  (latexEnv := "lemma")]
theorem gridMass_pos (hh : 0 < mesh N) {u : Fin N → ℝ} (hu : u ≠ 0) : 0 < gridMass u := by
  rw [gridMass, cells_trapezoidSq]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  exact mul_pos hh (Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩)

/-- A sufficiently small form error preserves strict inequalities with a fixed gap. -/
@[blueprint "lem:tw-absorb"
  (title := /-- Absorption -/)
  (statement := /-- Given $a<b$ and shift $C$ choose $p>0$. If $m\ge0$, $F\le8(Q+Cm)$ and $E-tM$ is within $p(F+m)$ of $Q-tm$ at both thresholds, either strict bound at $a$ implies the other at $b$. -/)
  (proof := /-- In the unfavorable direction absorb $8pQ$ on the left. -/)
  (latexEnv := "lemma")]
private theorem absorb {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∃ p : ℝ, 0 < p ∧ ∀ Q E m M F : ℝ, 0 ≤ m → F ≤ 8 * (Q + C * m) →
      |(E - a * M) - (Q - a * m)| ≤ p * (F + m) →
      |(E - b * M) - (Q - b * m)| ≤ p * (F + m) →
      (E < a * M → Q < b * m) ∧ (Q < a * m → E < b * M) := by
  have hid : Tendsto (fun p : ℝ ↦ p) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun p : ℝ ↦ p * (8 * (b + C) + 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul_const (8 * (b + C) + 1)
  have pos : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p := self_mem_nhdsWithin
  have small := hid.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))
  obtain ⟨p, hp, hp', hgap⟩ :=
    (pos.and (small.and (ht.eventually (gt_mem_nhds (sub_pos.mpr hab))))).exists
  change p < 1 / 8 at hp'
  change p * (8 * (b + C) + 1) < b - a at hgap
  refine ⟨p, hp, fun Q E m M F hm hf ha hb ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hf hp.le
  have h2 := mul_le_mul_of_nonneg_right hgap.le hm
  constructor
  · intro he
    by_contra! hq
    linarith only [h1, h2, he, (abs_le.mp ha).1,
      mul_nonneg (show 0 ≤ 1 - 8 * p by linarith) (sub_nonneg.mpr hq)]
  · intro hq
    have h3 := mul_le_mul_of_nonneg_right hab.le hm
    linarith only [h1, h2, hq, (abs_le.mp hb).2,
      mul_le_mul_of_nonneg_left (hq.le.trans h3) hp.le]

/-- On fixed support the error is eventually arbitrarily small relative to free energy plus mass. -/
@[blueprint "lem:tw-eventual-error"
  (title := /-- Uniform comparison -/)
  (statement := /-- Along diverging controlled sizes whose noise paths converge uniformly on compact intervals to a continuous limit, the shifted form error is eventually bounded by any positive multiple of free energy plus mass on \cref{def:tw-supported-below} vectors (\cref{def:tw-mesh,def:tw-energy,def:tw-lattice-form,def:tw-mass,def:tw-noise-path,def:tw-controlled,def:tw-free-grid,def:tw-row,def:tw-chord,def:tw-mass-grid}). -/)
  (proof := /-- Apply \cref{lem:tw-grid-compare} using \cref{lem:tw-mesh-limit,lem:tw-mesh-pos}. -/)
  (latexEnv := "lemma")]
private theorem eventual_error {N : ℕ → ℕ} {r : ∀ l, JacobiRow (N l)} {Y : ℝ → ℝ} {A : ℝ}
    (hN : Tendsto N atTop atTop) (hY : Continuous Y)
    (hloc : ∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun l ↦ noisePath (r l)) Y atTop (Set.Icc 0 R))
    (hctl : ∀ l, Controlled A (r l)) {S p : ℝ} (hs : 0 < S) (hp : 0 < p) (b : ℝ) :
    ∀ᶠ l in atTop, ∀ u : Fin (N l) → ℝ, IsSupportedBelow S u →
      |(energy Y (chord (mesh (N l)) u) - b * mass (chord (mesh (N l)) u)) -
        (latticeForm (r l) u - b * gridMass u)| ≤ p * (gridFree u + gridMass u) := by
  have ht : Tendsto (fun l ↦ mesh (N l)) atTop (𝓝 0) := tendsto_mesh.comp hN
  have hk := (((ht.sqrt.const_add (p / 2)).add ((ht.pow 2).mul_const S)).add
    (((ht.pow 2).const_mul (S + |b|)).div_const 6))
  have hm := (ht.const_add (p / 2)).add ((ht.pow 2).mul_const (S ^ 2))
  simp only [Real.sqrt_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, zero_div,
    add_zero] at hk hm
  have hg := half_lt_self hp
  filter_upwards [hN.eventually (eventually_gt_atTop 0), ht.eventually (gt_mem_nhds zero_lt_one),
    Metric.tendstoUniformlyOn_iff.mp (hloc (S + 1) (by positivity)) _ (half_pos hp),
    hk.eventually (gt_mem_nhds hg),
    hm.eventually (gt_mem_nhds hg)] with l hn h1 hy hkl hml
  simp only [Real.dist_eq, abs_sub_comm (Y _)] at hy
  exact grid_compare hY (hctl l) (mesh_pos hn) h1.le (half_pos hp).le hp.le hy hkl.le hml.le

/-- Strict shifted form inequalities transfer in either direction with a fixed gap. -/
-- leanbrowse: supporting = Transfer on bounded support
@[blueprint "lem:tw-transfer"
  (title := /-- Transfer on bounded support -/)
  (statement := /-- For diverging sizes under \cref{def:tw-controlled}, locally uniform convergence of the noise paths to a continuous limit and $a<b$, eventually on vectors with \cref{def:tw-supported-below} at fixed positive radius a strict bound at $a$ implies the other strict form bound at $b$ (\cref{def:tw-mesh,def:tw-energy,def:tw-lattice-form,def:tw-mass,def:tw-noise-path,def:tw-row,def:tw-chord,def:tw-mass-grid}). -/)
  (proof := /-- Absorb the errors at both thresholds using \cref{lem:tw-coercive,lem:tw-absorb,lem:tw-eventual-error,lem:tw-mesh-limit,lem:tw-mesh-pos,lem:tw-trapezoid-sum} (\cref{def:tw-cells,def:tw-trapezoid,def:tw-free-grid}). -/)
  (latexEnv := "lemma")]
theorem eventually_strict_form_bounds {N : ℕ → ℕ} {r : ∀ l, JacobiRow (N l)} {Y : ℝ → ℝ} {A : ℝ}
    (hN : Tendsto N atTop atTop) (hY : Continuous Y)
    (hloc : ∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun l ↦ noisePath (r l)) Y atTop (Set.Icc 0 R))
    (hctl : ∀ l, Controlled A (r l)) {S a b : ℝ} (hs : 0 < S) (hab : a < b) :
    ∀ᶠ l in atTop, ∀ u : Fin (N l) → ℝ, IsSupportedBelow S u →
      let f := chord (mesh (N l)) u
      (energy Y f < a * mass f → latticeForm (r l) u < b * gridMass u) ∧
      (latticeForm (r l) u < a * gridMass u → energy Y f < b * mass f) := by
  obtain ⟨C, _, hc⟩ := gridFree_le_latticeForm_add A
  obtain ⟨p, hp, h⟩ := absorb hab C
  have ht : Tendsto (fun l ↦ √(mesh (N l))) atTop (𝓝 0) := by
    simpa using (tendsto_mesh.comp hN).sqrt
  filter_upwards [eventual_error hN hY hloc hctl hs hp a, eventual_error hN hY hloc hctl hs hp b,
    hN.eventually (eventually_gt_atTop 0), ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) <
      1 / 16))] with l ha hb hn hh
  intro u hu
  have hm : 0 ≤ gridMass u := by
    rw [gridMass, cells_trapezoidSq]
    exact mul_nonneg (mesh_pos hn).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact h _ _ _ _ _ hm (hc (hctl l) (mesh_pos hn) hh.le u) (ha u hu) (hb u hu)

end Airy

end

end

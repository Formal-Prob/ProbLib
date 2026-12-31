/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import ProbLib.Operator.Airy.Interpolation

import Architect
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrating the interpolant

The derivative, mass, first moment and noise pairing are integrals of cubics
when the noise path is constant on a cell. Summing includes the cell after the last
interior node. This keeps the last jump of the noise path in the form.

## Tags

Tracy–Widom law, stochastic Airy operator, soft edge
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Airy

variable {N : ℕ} {h : ℝ}

/-- The trapezoidal mass of a cell. It vanishes at zero width. -/
-- leanbrowse: supporting = Trapezoidal mass
@[blueprint "def:tw-trapezoid"
  (title := /-- Trapezoidal mass -/)
  (statement := /-- Put $T=h(u^2+v^2)/2$. -/)]
def trapezoidSq (h u v : ℝ) : ℝ := h * (u ^ 2 + v ^ 2) / 2

/-- The squared slope integrated over a cell. It is zero at zero width. -/
-- leanbrowse: supporting = Kinetic energy
@[blueprint "def:tw-cell-kinetic"
  (title := /-- Kinetic energy -/)
  (statement := /-- Put $K=(v-u)^2/h$. -/)]
def cellKinetic (h u v : ℝ) : ℝ := (v - u) ^ 2 / h

/-- Mass of the chord on one cell. It is zero at zero width. -/
-- leanbrowse: supporting = Cell mass
@[blueprint "def:tw-cell-mass"
  (title := /-- Cell mass -/)
  (statement := /-- From \cref{def:tw-trapezoid,def:tw-cell-kinetic} put $M=T-h^2 K/6$. -/)]
def cellMass (h u v : ℝ) : ℝ := trapezoidSq h u v - h ^ 2 * cellKinetic h u v / 6

/-- First moment of the squared chord. It is zero at zero width. -/
-- leanbrowse: supporting = Cell moment
@[blueprint "def:tw-moment"
  (title := /-- Cell moment -/)
  (statement := /-- With \cref{def:tw-cell-mass} put $X=(x+h/2)M+h^2(v^2-u^2)/12$. -/)]
def moment (h x u v : ℝ) : ℝ := (x + h / 2) * cellMass h u v + h ^ 2 * (v ^ 2 - u ^ 2) / 12

/-- Integrate a cubic from zero to the cell width. -/
@[blueprint "lem:tw-cell-cubic"
  (title := /-- Cubic quadrature -/)
  (statement := /-- The integral over $[0,h]$ of $a+bt+ct^2+dt^3$ is $ah+bh^2/2+ch^3/3+dh^4/4$. -/)
  (proof := /-- Integrate the four monomials. -/)
  (latexEnv := "lemma")]
private theorem integral_cubic (a b c d h : ℝ) :
    (∫ t in (0 : ℝ)..h, a + b * t ^ 1 + c * t ^ 2 + d * t ^ 3) =
      a * h + b * h ^ 2 / 2 + c * h ^ 3 / 3 + d * h ^ 4 / 4 := by
  have split {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :=
    intervalIntegral.integral_add (hf.intervalIntegrable 0 h (μ := volume))
      (hg.intervalIntegrable 0 h)
  rw [split (by fun_prop) (by fun_prop), split (by fun_prop) (by fun_prop),
    split (by fun_prop) (by fun_prop), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow, integral_pow]
  norm_num
  ring

/-- Integrate a weighted form on an affine segment with constant noise path. -/
@[blueprint "lem:tw-affine-integral"
  (title := /-- Chord quadrature -/)
  (statement := /-- For $h>0$ the form with coefficients $k,w,b,z$ gives $kK+wX+bM-z(v^2-u^2)$ using \cref{def:tw-cell-kinetic,def:tw-moment,def:tw-cell-mass}. -/)
  (proof := /-- Translate the cell and apply \cref{lem:tw-cell-cubic} using \cref{def:tw-trapezoid}. -/)
  (latexEnv := "lemma")]
private theorem integral_affine (hh : 0 < h) (x u v k w b z : ℝ) :
    let d := (v - u) / h
    (∫ t in x..x + h, k * d ^ 2 + (w * t + b) * (u + d * (t - x)) ^ 2 -
      2 * z * (u + d * (t - x)) * d) =
      k * cellKinetic h u v + w * moment h x u v + b * cellMass h u v - z * (v ^ 2 - u ^ 2) := by
  intro d
  let F (t : ℝ) := k * d ^ 2 + (w * t + b) * (u + d * (t - x)) ^ 2 -
    2 * z * (u + d * (t - x)) * d
  have shift := intervalIntegral.integral_comp_add_left (a := 0) (b := h) F x
  rw [add_zero] at shift
  rw [← shift]
  let a := w * x + b
  refine Eq.trans ?_ ((integral_cubic (k * d ^ 2 + a * u ^ 2 - 2 * z * u * d)
    (2 * a * u * d + w * u ^ 2 - 2 * z * d ^ 2)
    (a * d ^ 2 + 2 * w * u * d) (w * d ^ 2) h).trans ?_)
  · apply intervalIntegral.integral_congr
    intro t _
    unfold F a
    ring
  · unfold a d moment cellMass trapezoidSq cellKinetic
    field_simp
    ring

/-! ## From cells to the half-line -/

/-- Sum a function of position and endpoint data. The empty vector has one zero cell. -/
-- leanbrowse: supporting = Sum over cells
@[blueprint "def:tw-cells"
  (title := /-- Sum over cells -/)
  (statement := /-- Sum $G(ih,u_i,u_{i+1})$ for $0\le i\le N$ with \cref{def:tw-node}. -/)]
def cells (h : ℝ) (u : Fin N → ℝ) (G : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), G (i * h) (node u i) (node u (i + 1))

/-- Sum cell integrals when the integrand vanishes beyond the grid. -/
@[blueprint "lem:tw-join-cells"
  (title := /-- Joining the cells -/)
  (statement := /-- For positive spacing, a function equal on each open cell to a continuous function and zero past the grid integrates to the sum of the cell integrals. -/)
  (proof := /-- Use interval additivity and restrict to the grid. -/)
  (latexEnv := "lemma")]
private theorem join_cells (hh : 0 < h) (F : ℝ → ℝ) (G : ℕ → ℝ → ℝ)
    (hend : ∀ t, (↑(N + 1 : ℕ) : ℝ) * h < t → F t = 0)
    (hc : ∀ i, Continuous (G i))
    (he : ∀ i ≤ N, EqOn F (G i) (Ioo (i * h) (i * h + h))) :
    (∫ t in Ioi (0 : ℝ), F t) =
      ∑ i ∈ Finset.range (N + 1), ∫ t in i * h..i * h + h, G i t := by
  let a (i : ℕ) := i * h
  have hint (i : ℕ) (hi : i < N + 1) : IntervalIntegrable F volume (a i) (a (i + 1)) := by
    apply ((hc i).intervalIntegrable _ _).congr_uIoo
    simp only [a, Nat.cast_add, Nat.cast_one, add_mul, one_mul, uIoo_of_le (le_add_of_nonneg_right
      hh.le)]
    exact (he i (by omega)).symm
  have hs := intervalIntegral.sum_integral_adjacent_intervals hint
  have h0 : a 0 = 0 := by simp [a]
  rw [h0, intervalIntegral.integral_of_le (by unfold a; positivity)] at hs
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume.restrict (Ioi 0))
    (s := Iic (a (N + 1))) (fun t ht ↦ hend t (not_le.mp ht)),
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic, ← hs]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [a, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact intervalIntegral.integral_congr_Ioo_of_le (le_add_of_nonneg_right hh.le)
    (he i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- The interpolant and its derivative vanish strictly after the grid. -/
@[blueprint "lem:tw-chord-tail"
  (title := /-- Exterior derivative -/)
  (statement := /-- Beyond the last cell at positive spacing both \cref{def:tw-chord} and its derivative vanish. -/)
  (proof := /-- Apply \cref{lem:tw-chord-test,def:tw-test} on a neighborhood. -/)
  (latexEnv := "lemma")]
private theorem chord_tail (hh : 0 < h) (u : Fin N → ℝ) {t : ℝ}
    (ht : (↑(N + 1 : ℕ) : ℝ) * h < t) :
    chord h u t = 0 ∧ deriv (chord h u) t = 0 := by
  have he : chord h u =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [Ioi_mem_nhds ht] with x hx using (chord_test hh u).2 x (le_of_lt hx)
  exact ⟨he.eq_of_nhds, by rw [he.deriv_eq]; simp⟩

/-- Integrate the mass, kinetic, position and step potential terms together. -/
-- leanbrowse: supporting = Exact cell identities
@[blueprint "lem:tw-form-cells"
  (title := /-- Exact cell identities -/)
  (statement := /-- For $h>0$ and $Z$ equal to its left endpoint value inside each cell, the form on \cref{def:tw-chord} sums $kK+wX+bM-Z_i(v^2-u^2)$ by \cref{def:tw-cells,def:tw-cell-kinetic,def:tw-moment,def:tw-cell-mass}. -/)
  (proof := /-- Sum the cell quadratures through the right boundary by \cref{lem:tw-join-cells,lem:tw-chord-tail,lem:tw-chord-cell,lem:tw-chord-deriv,lem:tw-affine-integral} (\cref{def:tw-node}). -/)
  (latexEnv := "lemma")]
theorem integral_chord_eq_cells (hh : 0 < h) (u : Fin N → ℝ) (k w b : ℝ) (Z : ℝ → ℝ)
    (hz : ∀ i ≤ N, ∀ t ∈ Ioo (i * h) (i * h + h), Z t = Z (i * h)) :
    let f := chord h u
    (∫ t in Ioi (0 : ℝ), k * deriv f t ^ 2 + (w * t + b) * f t ^ 2 -
      2 * Z t * f t * deriv f t) =
      cells h u (fun x a c ↦ k * cellKinetic h a c + w * moment h x a c + b * cellMass h a c -
        Z x * (c ^ 2 - a ^ 2)) := by
  intro f
  let d (i : ℕ) := (node u (i + 1) - node u i) / h
  let g (i : ℕ) (t : ℝ) := node u i + d i * (t - i * h)
  rw [join_cells (N := N) hh _ (fun i t ↦ k * d i ^ 2 + (w * t + b) * g i t ^ 2 -
    2 * Z (i * h) * g i t * d i)]
  · exact Finset.sum_congr rfl fun i _ ↦ integral_affine hh _ _ _ _ _ _ _
  · intro t ht
    obtain ⟨hf, hd⟩ := chord_tail hh u ht
    simp [f, hf, hd]
  · intro i
    unfold g
    fun_prop
  · intro i hi t ht
    dsimp only [f]
    rw [chord_deriv hh u i ht, chord_cell hh u i (Ioo_subset_Icc_self ht), hz i hi t ht]

/-! ## Changing the noise path -/

/-- Energy of a chord against a varying path. A zero width gives zero. -/
-- leanbrowse: supporting = Cell energy
@[blueprint "def:tw-cell-energy"
  (title := /-- Cell energy -/)
  (statement := /-- For the chord $f$ on $[x,x+h]$ integrate $(f')^2+t f^2-2Y f f'$ in $t$. -/)]
def cellEnergy (Y : ℝ → ℝ) (h x u v : ℝ) : ℝ :=
  let d := (v - u) / h
  let f := fun t ↦ u + d * (t - x)
  ∫ t in x..x + h, d ^ 2 + t * f t ^ 2 - 2 * Y t * f t * d

/-- Continuous paths give a sum of ordinary cell energies. -/
-- leanbrowse: supporting = Additivity of energy
@[blueprint "lem:tw-energy-cells"
  (title := /-- Additivity of energy -/)
  (statement := /-- For continuous $Y$ and $h>0$, \cref{def:tw-energy} of \cref{def:tw-chord} sums \cref{def:tw-cell-energy} by \cref{def:tw-cells}. -/)
  (proof := /-- Use \cref{lem:tw-join-cells,lem:tw-chord-cell,lem:tw-chord-deriv,lem:tw-chord-tail} (\cref{def:tw-node}). -/)
  (latexEnv := "lemma")]
theorem energy_cells {Y : ℝ → ℝ} (hY : Continuous Y) (hh : 0 < h) (u : Fin N → ℝ) :
    energy Y (chord h u) = cells h u (cellEnergy Y h) := by
  unfold energy cells cellEnergy
  apply join_cells hh
  · intro t ht
    obtain ⟨hf, hd⟩ := chord_tail hh u ht
    simp [hf, hd]
  · intro i
    fun_prop
  · intro i hi t ht
    dsimp only
    rw [chord_deriv hh u i ht, chord_cell hh u i (Ioo_subset_Icc_self ht)]

/-- The squared mass is the sum of the cell masses. -/
-- leanbrowse: supporting = Additivity of mass
@[blueprint "lem:tw-mass-cells"
  (title := /-- Additivity of mass -/)
  (statement := /-- For $h>0$, \cref{def:tw-mass} of \cref{def:tw-chord} sums \cref{def:tw-cell-mass} by \cref{def:tw-cells}. -/)
  (proof := /-- Retain only the mass in \cref{lem:tw-form-cells} (\cref{def:tw-moment,def:tw-cell-kinetic}). -/)
  (latexEnv := "lemma")]
theorem mass_cells (hh : 0 < h) (u : Fin N → ℝ) :
    mass (chord h u) = cells h u (fun _ ↦ cellMass h) := by
  simpa [mass] using integral_chord_eq_cells hh u 0 0 1 (fun _ ↦ 0) (by simp)

/-- The energy error costs at most the path error times mass plus kinetic energy. -/
-- leanbrowse: supporting = Changing the path
@[blueprint "lem:tw-cell-energy-error"
  (title := /-- Changing the path -/)
  (statement := /-- For continuous $Y$ within $e$ of $z$ inside the cell and $h>0$, \cref{def:tw-cell-energy} differs from $K+X-z(v^2-u^2)$ by at most $e(K+M)$ with \cref{def:tw-cell-kinetic,def:tw-moment,def:tw-cell-mass}. -/)
  (proof := /-- Integrate the two Young inequalities by \cref{lem:tw-affine-integral}. -/)
  (latexEnv := "lemma")]
theorem abs_cellEnergy_sub_le {Y : ℝ → ℝ} (hY : Continuous Y) (hh : 0 < h)
    {x z e : ℝ} (he : 0 ≤ e) (hy : ∀ t ∈ Ioo x (x + h), |Y t - z| ≤ e) (u v : ℝ) :
    |cellEnergy Y h x u v - (cellKinetic h u v + moment h x u v - z * (v ^ 2 - u ^ 2))| ≤
      e * (cellKinetic h u v + cellMass h u v) := by
  let d := (v - u) / h
  let f (t : ℝ) := u + d * (t - x)
  let F (a t : ℝ) := (1 + a) * d ^ 2 + (1 * t + a) * f t ^ 2 - 2 * z * f t * d
  let G (t : ℝ) := d ^ 2 + t * f t ^ 2 - 2 * Y t * f t * d
  have hf (a : ℝ) : IntervalIntegrable (F a) volume x (x + h) :=
    (show Continuous (F a) by unfold F f; fun_prop).intervalIntegrable _ _
  have hg : IntervalIntegrable G volume x (x + h) :=
    (show Continuous G by unfold G f; fun_prop).intervalIntegrable _ _
  have bound (t : ℝ) (ht : t ∈ Ioo x (x + h)) : F (-e) t ≤ G t ∧ G t ≤ F e t := by
    have hb : |(Y t - z) * (2 * f t * d)| ≤ e * (d ^ 2 + f t ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul (hy t ht) (abs_le.mpr (by
        constructor <;> nlinarith [sq_nonneg (d - f t), sq_nonneg (d + f t)]))
        (abs_nonneg _) he
    unfold F G
    constructor <;> linarith only [abs_le.mp hb]
  have hl := intervalIntegral.integral_mono_on_of_le_Ioo (le_add_of_nonneg_right hh.le)
    (hf (-e)) hg fun t ht ↦ (bound t ht).1
  have hu := intervalIntegral.integral_mono_on_of_le_Ioo (le_add_of_nonneg_right hh.le)
    hg (hf e) fun t ht ↦ (bound t ht).2
  have eq (a : ℝ) : (∫ t in x..x + h, F a t) =
      (1 + a) * cellKinetic h u v + 1 * moment h x u v + a * cellMass h u v - z * (v ^ 2 - u ^ 2) :=
    integral_affine hh x u v _ _ _ _
  rw [eq] at hl hu
  change |(∫ t in x..x + h, G t) - _| ≤ _
  exact abs_le.mpr (by constructor <;> linarith)

end Airy

end

end

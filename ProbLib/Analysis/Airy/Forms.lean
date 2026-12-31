/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Airy.Polygon

import Architect
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Trial matrices for the Airy form

Mass and energy on a finite family are quadratic in its coefficients. We integrate the
entries separately, using compact support and Lipschitz bounds for both cores. Strict
comparison of the resulting forms is open by compactness of the coefficient sphere.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace Airy

variable {d : ℕ} {Y : ℝ → ℝ} {f : Fin d → ℝ → ℝ}

/-- The quadratic polynomial of a coefficient array. The empty sum is zero. -/
@[blueprint "def:tw-quad"
  (title := /-- Quadratic polynomial -/)
  (statement := /-- Put $q(A,c)=\sum_{ij}c_i c_j A_{ij}$. -/)]
def quad (A : Fin d → Fin d → ℝ) (c : Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * c j * A i j

/-- The mass matrix of a family. An undefined integral gives a zero entry. -/
@[blueprint "def:tw-mass-array"
  (title := /-- Mass matrix -/)
  (statement := /-- Set $M_{ij}=\int_0^\infty f_i f_j$. -/)]
def massMatrix (g : Fin d → ℝ → ℝ) (i j : Fin d) : ℝ :=
  ∫ x in Ioi (0 : ℝ), g i x * g j x

/-- An array representing the energy, with the derivative in the noise term on the right.
An undefined integral gives a zero entry. -/
@[blueprint "def:tw-energy-array"
  (title := /-- Energy array -/)
  (statement := /-- Set $E_{ij}=\int_0^\infty(f_i'f_j'+xf_if_j-2Yf_if_j')$. -/)]
def energyMatrix (V : ℝ → ℝ) (g : Fin d → ℝ → ℝ) (i j : Fin d) : ℝ :=
  ∫ x in Ioi (0 : ℝ), deriv (g i) x * deriv (g j) x + x * g i x * g j x -
    2 * V x * g i x * deriv (g j) x

/-! ## Integration of quadratic polynomials -/

/-- Integration commutes with forming the quadratic polynomial of an integrable array. -/
@[blueprint "lem:tw-quad-int"
  (title := /-- Integration of arrays -/)
  (statement := /-- Integrating an integrable array commutes with \cref{def:tw-quad}. -/)
  (proof := /-- Integrate the finite sums term by term. -/)
  (latexEnv := "lemma")]
private lemma integral_quad {A : ℝ → Fin d → Fin d → ℝ}
    (h : ∀ i j, IntegrableOn (fun x ↦ A x i j) (Ioi 0)) (c : Fin d → ℝ) :
    (∫ x in Ioi (0 : ℝ), quad (A x) c) =
      quad (fun i j ↦ ∫ x in Ioi (0 : ℝ), A x i j) c := by
  have hi (i j) := (h i j).integrable.const_mul (c i * c j)
  unfold quad
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ hi i j)]
  simp only [integral_const_mul]

/-- The mass of a finite trial sum is the quadratic polynomial of its Gram matrix. -/
-- leanbrowse: supporting = trial matrices
@[blueprint "lem:tw-M"
  (title := /-- Mass polynomial -/)
  (statement := /-- For $f_i\in C_c$, $M(f_c)=q(M,c)$ with \cref{def:tw-mass-array} (\cref{def:tw-combine,def:tw-mass,def:tw-quad}). -/)
  (proof := /-- Expand the square and use \cref{lem:tw-quad-int}. -/)
  (latexEnv := "lemma")]
lemma mass_combine (hc : ∀ i, Continuous (f i)) (hs : ∀ i, HasCompactSupport (f i))
    (c : Fin d → ℝ) : mass (combine f c) = quad (massMatrix f) c := by
  have hi (i j) : IntegrableOn (fun x ↦ f i x * f j x) (Ioi 0) :=
    ((hc i).mul (hc j) |>.integrable_of_hasCompactSupport
      ((hs i).mul_right (f' := f j))).integrableOn
  unfold mass massMatrix
  rw [← integral_quad (A := fun x i j ↦ f i x * f j x) hi c]
  apply integral_congr_ae
  refine ae_of_all _ fun x ↦ ?_
  simp only [combine, sq, quad, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- All energy entries are integrable for compact Lipschitz inputs. -/
-- leanbrowse: supporting = trial matrices
@[blueprint "lem:tw-entry-int"
  (title := /-- Energy integrability -/)
  (statement := /-- Local $L^1$ paths give integrable entries for compact Lipschitz data. -/)
  (proof := /-- Bound derivatives and apply \cref{lem:tw-weighted}. -/)
  (latexEnv := "lemma")]
lemma integrable_energy_entry {u v : ℝ → ℝ} {K L : ℝ≥0}
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] (hY : LocallyIntegrable Y μ)
    (hu : HasCompactSupport u) (hl : LipschitzWith K u)
    (hv : LipschitzWith L v) :
    Integrable (fun x ↦ deriv u x * deriv v x + x * u x * v x -
      2 * Y x * u x * deriv v x) μ := by
  have hi : Integrable (deriv u) μ :=
    (Measure.integrableOn_of_bounded hu.deriv.isCompact.measure_lt_top.ne
      (measurable_deriv u).aestronglyMeasurable (M := K)
      (ae_of_all _ fun _ ↦ norm_deriv_le_of_lipschitz hl)).integrable_of_forall_notMem_eq_zero
        fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hp : Integrable (fun x ↦ x * u x * v x) μ :=
    ((continuous_id.mul hl.continuous).mul hv.continuous).integrable_of_hasCompactSupport
      ((hu.mul_left (f := id)).mul_right (f' := v))
  have hn := integrable_mul_deriv (hY.continuous_mul (continuous_const (y := (2 : ℝ))))
    hl.continuous hu hv
  have hd := hi.mul_bdd (measurable_deriv v).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ norm_deriv_le_of_lipschitz hv)
  exact (hd.add hp).sub hn

/-- The energy of a finite trial sum is quadratic even across knots. -/
-- leanbrowse: supporting = trial matrices
@[blueprint "lem:tw-Q"
  (title := /-- Energy polynomial -/)
  (statement := /-- For compactly supported Lipschitz tests and a locally integrable path, $Q_Y(f_c)=q(E,c)$ (\cref{def:tw-combine,def:tw-energy,def:tw-energy-array,def:tw-quad}). -/)
  (proof := /-- Use \cref{lem:tw-sum-deriv,lem:tw-entry-int,lem:tw-quad-int} and expand. -/)
  (latexEnv := "lemma")]
lemma energy_combine (hY : LocallyIntegrable Y (volume.restrict (Ioi 0)))
    (hs : ∀ i, HasCompactSupport (f i))
    (hl : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i)) (c : Fin d → ℝ) :
    energy Y (combine f c) = quad (energyMatrix Y f) c := by
  choose K hk using hl
  let A (x : ℝ) (i j : Fin d) := deriv (f i) x * deriv (f j) x + x * f i x * f j x -
    2 * Y x * f i x * deriv (f j) x
  have hi (i j) : IntegrableOn (fun x ↦ A x i j) (Ioi 0) :=
    integrable_energy_entry hY (hs i) (hk i) (hk j)
  unfold energy energyMatrix
  rw [← integral_quad (A := A) hi c]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (deriv_combine_ae
    (fun i ↦ (hk i).ae_differentiableAt_real) c)] with x hx
  rw [hx, mul_comm (2 * Y x * combine f c x)]
  simp only [combine, sq, quad, A, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ## Stability of strict inequalities -/

/-- It suffices to compare two quadratic polynomials on the coefficient sphere. -/
-- leanbrowse: supporting = trial matrices
@[blueprint "lem:tw-unit"
  (title := /-- Normalization -/)
  (statement := /-- For \cref{def:tw-quad}, $q(A,c)<tq(B,c)$ extends from unit to nonzero $c$. -/)
  (proof := /-- Divide by the norm, then cancel its inverse square. -/)
  (latexEnv := "lemma")]
lemma quad_lt_of_sphere {A B : Fin d → Fin d → ℝ} {t : ℝ}
    (h : ∀ c ∈ sphere (0 : Fin d → ℝ) 1, quad A c < t * quad B c)
    (c : Fin d → ℝ) (hc : c ≠ 0) : quad A c < t * quad B c := by
  have he (M : Fin d → Fin d → ℝ) (r : ℝ) : quad M (r • c) = r ^ 2 * quad M c := by
    simp only [quad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hi := h (‖c‖⁻¹ • c) (by simp [norm_smul, norm_ne_zero_iff.mpr hc])
  rw [he, he, mul_left_comm t] at hi
  exact lt_of_mul_lt_mul_left hi (sq_nonneg _)

/-- Strict comparison of quadratic forms is an open condition on both arrays and the threshold. -/
-- leanbrowse: supporting = trial matrices
@[blueprint "lem:tw-open"
  (title := /-- Strict comparison -/)
  (statement := /-- For continuous arrays and thresholds, strict comparison off zero is open (\cref{def:tw-quad}). -/)
  (proof := /-- Use the tube lemma on the sphere and \cref{lem:tw-unit}. -/)
  (latexEnv := "lemma")]
lemma isOpen_quad_lt {X : Type*} [TopologicalSpace X] {A B : X → Fin d → Fin d → ℝ}
    {t : X → ℝ} (ha : Continuous A) (hb : Continuous B) (ht : Continuous t) :
    IsOpen {x | ∀ c : Fin d → ℝ, c ≠ 0 → quad (A x) c < t x * quad (B x) c} := by
  let U := {p : X × (Fin d → ℝ) | quad (A p.1) p.2 < t p.1 * quad (B p.1) p.2}
  have ho : IsOpen U := by
    unfold U quad
    exact isOpen_lt (by fun_prop) (by fun_prop)
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hs : {x} ×ˢ sphere (0 : Fin d → ℝ) 1 ⊆ U := by
    rintro ⟨y, c⟩ ⟨(rfl : y = x), hc⟩
    exact hx c (by rintro rfl; simp at hc)
  obtain ⟨u, v, hu, _, hxu, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) ho hs
  exact ⟨u, fun y hy ↦ quad_lt_of_sphere fun c hc ↦ huv (a := (y, c)) ⟨hy, hv hc⟩, hu, hxu rfl⟩

end Airy

end

end

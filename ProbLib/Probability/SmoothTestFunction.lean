/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Architect
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import ProbLib.LinearAlgebra.PowerSum

/-!
# Laws that are determined by smooth functions

* Finite measures on a finite-dimensional space are determined by the integrals of smooth functions
  with compact support.
* The law of a random decreasing vector is determined by the law of its power sums.

The second statement is used for the law of the ordered eigenvalues of a random matrix.

## Main statements

* `MeasureTheory.Measure.ext_of_forall_integral_contDiff`.
* `MeasureTheory.Measure.ext_of_map_sum_pow_eq`.

## Tags

test function, power sum, determining class
-/

public section

open MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff

namespace MeasureTheory.Measure

/-- **Smooth functions with compact support determine a finite measure**, if the total mass is
known. -/
@[blueprint "lem:smooth-functions-determine"
  (title := /-- Smooth functions determine a measure -/)
  (statement := /-- Let $\mu,\nu$ be finite measures on a finite-dimensional normed space with the same total mass and $\int\varphi\,d\mu=\int\varphi\,d\nu$ for all $\varphi\in C_c^\infty$. Then $\mu=\nu$. -/)
  (proof := /-- The functions $c+\varphi$ with $c\in\mathbb R$ and $\varphi\in C_c^\infty$ form an algebra that separates points. Such algebras determine finite measures on Polish spaces. -/)
  (latexEnv := "lemma")]
theorem ext_of_forall_integral_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h0 : μ univ = ν univ)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, φ x ∂μ = ∫ x, φ x ∂ν) :
    μ = ν := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ProperSpace E := FiniteDimensional.proper_real E
  let A : StarSubalgebra ℝ (E →ᵇ ℝ) :=
    { carrier := {f | ∃ (c : ℝ) (φ : E → ℝ), ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        ∀ x, f x = c + φ x}
      mul_mem' := by
        rintro f g ⟨c, φ, h₁, h₂, h₃⟩ ⟨d, χ, k₁, k₂, k₃⟩
        refine ⟨c * d, fun x ↦ c * χ x + d * φ x + φ x * χ x,
          ((contDiff_const.mul k₁).add (contDiff_const.mul h₁)).add (h₁.mul k₁),
          ((k₂.mul_left).add h₂.mul_left).add h₂.mul_right, fun x ↦ ?_⟩
        rw [mul_apply, h₃, k₃]; ring
      add_mem' := by
        rintro f g ⟨c, φ, h₁, h₂, h₃⟩ ⟨d, χ, k₁, k₂, k₃⟩
        refine ⟨c + d, fun x ↦ φ x + χ x, h₁.add k₁, h₂.add k₂, fun x ↦ ?_⟩
        rw [add_apply, h₃, k₃]; ring
      algebraMap_mem' := fun c ↦ ⟨c, 0, contDiff_const, .zero, fun x ↦ by
        simp [algebraMap_apply]⟩
      star_mem' := by
        rintro f ⟨c, φ, h₁, h₂, h₃⟩
        exact ⟨c, φ, h₁, h₂, fun x ↦ by rw [BoundedContinuousFunction.star_apply, h₃]; simp⟩ }
  refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (𝕜 := ℝ) (A := A) ?_ ?_
  · intro x y hxy
    obtain ⟨φ, h₁, h₂, h₃, -, h₅⟩ := exists_contDiff_tsupport_subset (n := ⊤)
      (isOpen_compl_singleton.mem_nhds (show x ∈ ({y} : Set E)ᶜ from hxy))
    obtain ⟨B, hB⟩ := h₂.exists_bound_of_continuous h₃.continuous
    let f : E →ᵇ ℝ := .ofNormedAddCommGroup φ h₃.continuous B hB
    refine ⟨φ, ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℝ f,
      ⟨f, ⟨0, φ, h₃, h₂, fun x ↦ (zero_add _).symm⟩, rfl⟩, rfl⟩, ?_⟩
    have hy : φ y = 0 := image_eq_zero_of_notMem_tsupport fun hy ↦ h₁ hy rfl
    rw [h₅, hy]
    exact one_ne_zero
  · rintro g ⟨c, φ, h₁, h₂, h₃⟩
    have hi (μ : Measure E) [IsFiniteMeasure μ] : Integrable φ μ :=
      h₁.continuous.integrable_of_hasCompactSupport h₂
    simp only [h₃]
    rw [integral_add (integrable_const c) (hi μ), integral_add (integrable_const c) (hi ν),
      h φ h₁ h₂, integral_const, integral_const, measureReal_def, measureReal_def, h0]

/-- The law of a random decreasing vector is determined by the joint law of the power sums. -/
@[blueprint "lem:law-of-power-sums"
  (title := /-- The law of the power sums -/)
  (statement := /-- Let $\mu,\nu$ be measures on $\mathbb R^N$ for which almost all vectors are decreasing. If the images under $v\mapsto(\sum_iv_i^k)_{k\le2N}$ agree, then $\mu=\nu$. -/)
  (proof := /-- The map is continuous and, by \cref{lem:power-sums-determine}, injective on the closed set $S$ of decreasing vectors. By the theorem of Lusin and Souslin the image of $B\cap S$ is measurable for every Borel set $B$. -/)
  (latexEnv := "lemma")]
theorem ext_of_map_sum_pow_eq {N : ℕ} {μ ν : Measure (Fin N → ℝ)} (hμ : ∀ᵐ v ∂μ, Antitone v)
    (hν : ∀ᵐ v ∂ν, Antitone v)
    (h : μ.map (fun v (k : Fin (2 * N + 1)) ↦ ∑ i, v i ^ (k : ℕ)) =
      ν.map fun v (k : Fin (2 * N + 1)) ↦ ∑ i, v i ^ (k : ℕ)) : μ = ν := by
  set θ : (Fin N → ℝ) → Fin (2 * N + 1) → ℝ := fun v k ↦ ∑ i, v i ^ (k : ℕ)
  have hθ : Measurable θ := by fun_prop
  set S : Set (Fin N → ℝ) := {v | Antitone v}
  have hS : MeasurableSet S := isClosed_antitone.measurableSet
  have hinj : InjOn θ S := fun v hv w hw hvw ↦ hv.eq_of_forall_sum_pow_eq hw fun k hk ↦
    congrFun hvw ⟨k, by omega⟩
  ext B hB
  have hm : MeasurableSet (θ '' (B ∩ S)) := (hB.inter hS).image_of_measurable_injOn hθ
    (hinj.mono inter_subset_right)
  have key {ρ : Measure (Fin N → ℝ)} (hρ : ∀ᵐ v ∂ρ, Antitone v) : ρ B = ρ.map θ (θ '' (B ∩ S)) := by
    rw [Measure.map_apply hθ hm]
    refine measure_congr ?_
    filter_upwards [hρ] with v hv
    refine ⟨fun h ↦ ⟨v, ⟨h, hv⟩, rfl⟩, ?_⟩
    rintro ⟨w, ⟨hw, hw'⟩, hvw⟩
    rwa [← hinj hw' hv hvw]
  rw [key hμ, key hν, h]

end MeasureTheory.Measure

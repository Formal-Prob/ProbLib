/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Defs

import Architect
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp

/-!
# The quadratic vector equation

Let `κ` be a finite kernel on a measurable space `X` and `a : X → ℝ` a function. The
quadratic vector equation (QVE, also called the vector Dyson equation) at the spectral parameter
`z` in the upper half-plane is

`-1 / m x = z + a x + ∫ y, m y ∂(κ x)`, for every `x`,

for a bounded measurable function `m : X → ℂ` with positive imaginary part.

The kernel plays the role of the positivity-preserving operator `S` of Ajanki, Erdős and Krüger.
Symmetry of `S` with respect to a probability measure `π` is Mathlib's `Kernel.IsReversible`. A
finite variance matrix (`Matrix.toKernel`) and an integral operator with a density
(`QVE.profileKernel`) are the two main examples.

On the real axis outside the support of the associated measure, the boundary values of the solution
are real. They satisfy `QVE.IsPerturbedSolution` with error zero, but not `QVE.IsSolution`.

## Main definitions

* `QVE.IsSolution`: the equation.
* `QVE.IsPerturbedSolution`: the equation with an additional error term.
* `QVE.IsBoundedSolution`: solutions on the closed upper half-plane with a given bound.

## Main statements

* `QVE.IsPerturbedSolution.im_eq`: the imaginary part of the perturbed equation.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace QVE

variable {X : Type*} [MeasurableSpace X]

/-- `m` solves the quadratic vector equation `-1 / m = z + a + κ m`: it is bounded, measurable, has
positive imaginary part, and satisfies the equation at every point. The definition is meant for finite
kernels; if `κ x` is infinite the integral may have the junk value `0`. -/
@[blueprint "def:qve-solution"
  (title := /-- Quadratic vector equation -/)
  (statement := /-- Let $\kappa$ be a kernel on $X$, $a\colon X\to\mathbb R$ and $z\in\mathbb C$. A bounded measurable $m\colon X\to\mathbb C$ with $\operatorname{Im}m_x>0$ for all $x$ solves the quadratic vector equation if $-1/m_x=z+a_x+\int m_y\,\kappa_x(dy)$ for every $x\in X$. -/)]
structure IsSolution (κ : Kernel X X) (a : X → ℝ) (z : ℂ) (m : X → ℂ) : Prop where
  /-- The solution is measurable. -/
  measurable : Measurable m
  /-- The solution is bounded. -/
  bounded : ∃ C, ∀ x, ‖m x‖ ≤ C
  /-- The solution takes values in the upper half-plane. -/
  im_pos : ∀ x, 0 < (m x).im
  /-- The equation holds at every point. -/
  neg_inv_eq : ∀ x, -(m x)⁻¹ = z + a x + ∫ y, m y ∂κ x

/-- `g` solves the quadratic vector equation up to the error `d`, that is
`-1 / g = z + a + κ g + d`. No sign of the imaginary part is assumed. -/
@[blueprint "def:qve-perturbed"
  (title := /-- Perturbed quadratic vector equation -/)
  (statement := /-- A bounded measurable $g\colon X\to\mathbb C$ without zeros solves the perturbed equation with error $d\colon X\to\mathbb C$ if $-1/g_x=z+a_x+\int g_y\,\kappa_x(dy)+d_x$ for every $x\in X$. -/)]
structure IsPerturbedSolution (κ : Kernel X X) (a : X → ℝ) (z : ℂ) (d g : X → ℂ) : Prop where
  /-- The perturbed solution is measurable. -/
  measurable : Measurable g
  /-- The perturbed solution is bounded. -/
  bounded : ∃ C, ∀ x, ‖g x‖ ≤ C
  /-- The perturbed solution has no zeros. -/
  ne_zero : ∀ x, g x ≠ 0
  /-- The perturbed equation holds at every point. -/
  neg_inv_eq : ∀ x, -(g x)⁻¹ = z + a x + ∫ y, g y ∂κ x + d x

/-- `m` solves the quadratic vector equation at the point `z` of the closed upper half-plane, has
non-negative imaginary part, and is bounded by `Φ`. In the open upper half-plane this is
`QVE.IsSolution` together with the bound. At a real point there can be several bounded solutions with
vanishing imaginary part. -/
@[blueprint "def:qve-bounded-solution"
  (title := /-- Bounded solution on the closed half-plane -/)
  (statement := /-- Let $\operatorname{Im}z\ge0$ and $\Phi\in\mathbb R$. A function $m\colon X\to\mathbb C$ is a bounded solution at $z$ with bound $\Phi$ if it satisfies \cref{def:qve-perturbed} with error $0$, and $\operatorname{Im}m_x\ge0$ and $|m_x|\le\Phi$ for every $x$. -/)]
structure IsBoundedSolution (κ : Kernel X X) (a : X → ℝ) (Φ : ℝ) (z : ℂ) (m : X → ℂ) : Prop
    extends IsPerturbedSolution κ a z 0 m where
  /-- The spectral parameter is in the closed upper half-plane. -/
  im_param_nonneg : 0 ≤ z.im
  /-- The solution has non-negative imaginary part. -/
  im_nonneg : ∀ x, 0 ≤ (m x).im
  /-- The solution is bounded by `Φ`. -/
  norm_le : ∀ x, ‖m x‖ ≤ Φ

/-- A solution of the quadratic vector equation solves the perturbed equation with error zero. -/
@[blueprint "lem:qve-solution-perturbed"
  (title := /-- Solutions are perturbed solutions -/)
  (statement := /-- A solution in the sense of \cref{def:qve-solution} satisfies \cref{def:qve-perturbed} with $d=0$. -/)
  (proof := /-- A number with positive imaginary part is not zero. -/)
  (latexEnv := "lemma")]
theorem IsSolution.isPerturbedSolution {κ : Kernel X X} {a : X → ℝ} {z : ℂ} {m : X → ℂ}
    (h : IsSolution κ a z m) : IsPerturbedSolution κ a z 0 m :=
  ⟨h.measurable, h.bounded, fun x hx ↦ by simpa [hx] using h.im_pos x,
    fun x ↦ by simpa using h.neg_inv_eq x⟩

/-- The solution at a shifted spectral parameter as a perturbed solution. -/
@[blueprint "lem:qve-shifted-parameter"
  (title := /-- Shift of the spectral parameter -/)
  (statement := /-- If $g$ solves the equation at $z+w$ with error $0$, \cref{def:qve-perturbed}, then it solves the equation at $z$ with the constant error $w$. -/)
  (proof := /-- This is the equation. -/)
  (latexEnv := "lemma")]
theorem IsPerturbedSolution.of_add {κ : Kernel X X} {a : X → ℝ} {z w : ℂ} {g : X → ℂ}
    (h : IsPerturbedSolution κ a (z + w) 0 g) : IsPerturbedSolution κ a z (fun _ ↦ w) g where
  measurable := h.measurable
  bounded := h.bounded
  ne_zero := h.ne_zero
  neg_inv_eq x := by rw [h.neg_inv_eq x, Pi.zero_apply]; ring

/-- A perturbed solution is integrable against finite measures. -/
-- leanbrowse: supporting = integrability
@[blueprint "lem:qve-perturbed-integrable"
  (title := /-- Perturbed solutions are integrable -/)
  (statement := /-- A perturbed solution, \cref{def:qve-perturbed}, is integrable with respect to every finite measure on $X$. -/)
  (proof := /-- It is bounded and measurable. -/)
  (latexEnv := "lemma")]
theorem IsPerturbedSolution.integrable {κ : Kernel X X} {a : X → ℝ} {z : ℂ} {d g : X → ℂ}
    (hg : IsPerturbedSolution κ a z d g) (μ : Measure X) [IsFiniteMeasure μ] : Integrable g μ :=
  have ⟨C, hC⟩ := hg.bounded
  .of_bound hg.measurable.aestronglyMeasurable C (.of_forall hC)

/-- The imaginary part of the perturbed equation. -/
@[blueprint "lem:qve-perturbed-im"
  (title := /-- Imaginary part of the perturbed equation -/)
  (statement := /-- For a finite kernel $\kappa$ and a solution $g$ of the perturbed equation with error $d$, \cref{def:qve-perturbed}, $\operatorname{Im}g_x=|g_x|^2\bigl(\operatorname{Im}z+\int\operatorname{Im}g\,d\kappa_x+\operatorname{Im}d_x\bigr)$ for every $x$. -/)
  (proof := /-- Take imaginary parts, using $\operatorname{Im}(-1/\zeta)=\operatorname{Im}\zeta/|\zeta|^2$. The integral is finite by \cref{lem:qve-perturbed-integrable}. -/)
  (latexEnv := "lemma")]
theorem IsPerturbedSolution.im_eq {κ : Kernel X X} [IsFiniteKernel κ] {a : X → ℝ} {z : ℂ}
    {d g : X → ℂ} (hg : IsPerturbedSolution κ a z d g) (x : X) :
    (g x).im = ‖g x‖ ^ 2 * (z.im + ∫ y, (g y).im ∂κ x + (d x).im) := by
  have h := congrArg Complex.im (hg.neg_inv_eq x)
  have hi : (∫ y, g y ∂κ x).im = ∫ y, (g y).im ∂κ x :=
    (integral_im (𝕜 := ℂ) (hg.integrable (κ x))).symm
  have h0 : ‖g x‖ ≠ 0 := norm_ne_zero_iff.2 (hg.ne_zero x)
  rw [Complex.add_im, Complex.add_im, Complex.add_im, Complex.ofReal_im, add_zero, hi,
    Complex.neg_im, Complex.inv_im, neg_div, neg_neg, Complex.normSq_eq_norm_sq] at h
  rw [← h]
  field_simp

end QVE

end

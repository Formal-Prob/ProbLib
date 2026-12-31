/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Boundedness.L2
public import ProbLib.QVE.Boundedness.RowConcentration
public import ProbLib.QVE.Profile

import Architect
import ProbLib.Operator.Basic
import ProbLib.QVE.Basic

/-!
# From bounds in the mean square to uniform bounds

Let `m` solve the quadratic vector equation for a profile `S` and a shift `a`. Subtracting the
equations at two points gives

`|1 / m y| ≤ 1 / |m x| + |a x - a y| + ‖S x - S y‖₂ ‖m‖₂`.

If `|m x|` is large and many pairs `(a y, S y)` are close to `(a x, S x)`, then `|m y|` is large for
many `y`, which contradicts a bound for `‖m‖₂`. The function `QVE.rowConcentration` makes this
quantitative.

The statements avoid the inverse of `Γ`: instead of `‖m‖ ≤ Γ⁻¹(Λ²) / Λ` they say that `‖m‖ ≤ t / Λ`
for every `t` with `Γ(t) > Λ²`.

## Main statements

* `QVE.IsSolution.norm_le_div_of_lt_rowConcentration`: from `L²` to a uniform bound.
* `QVE.norm_solution_le_of_lt_rowConcentration`: the bound away from `z = 0` without shift.
* `QVE.HasStrongDiagonal.norm_solution_le`: the bound for all `z` and any shift, if the profile has
  a strong diagonal.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Proposition 6.6 and Theorems 6.1(ii) and 6.4

## Tags

quadratic vector equation, uniform bound
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace QVE

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ}
  {M : ℝ≥0} {a : X → ℝ} {z : ℂ} {m : X → ℂ}

/-- The inverses of two components of a solution differ by at most the distance of the shifts plus
the distance of the rows times the norm of the solution. -/
@[blueprint "lem:qve-inverse-difference"
  (title := /-- Two components of a solution -/)
  (statement := /-- Let $S$ be a profile over the probability space $(X,\pi)$, \cref{def:qve-profile}, let $\operatorname{Im}z>0$ and let $m$ solve the equation of \cref{def:qve-solution} for its kernel. Then $\left|\frac1{m_y}\right|\le\left|\frac1{m_x}\right|+|a_x-a_y|+\|S_x-S_y\|_{L^2(\pi)}\|m\|_{L^2(\pi)}$ for all $x,y\in X$. -/)
  (proof := /-- Subtract the equations at $x$ and $y$, written with \cref{lem:profile-kernel-integral}, and use the Cauchy–Schwarz inequality for $\int(S_{xw}-S_{yw})m_w\,\pi(dw)$. -/)
  (latexEnv := "lemma")]
theorem IsSolution.inv_eNorm_le (h : IsProfile π S M)
    (hm : IsSolution (profileKernel π S) a z m) (x y : X) :
    ‖m y‖ₑ⁻¹ ≤ ‖m x‖ₑ⁻¹ + ‖a x - a y‖ₑ + eLpNorm (S x - S y) 2 π * eLpNorm m 2 π := by
  have hne : ∀ x, m x ≠ 0 := fun x h0 ↦ by simpa [h0] using hm.im_pos x
  obtain ⟨C, hC⟩ := hm.bounded
  have hL : MemLp m 2 π := .of_bound hm.measurable.aestronglyMeasurable C (.of_forall hC)
  have hi : ∀ x, Integrable (fun w ↦ S x w • m w) π := fun x ↦ h.toHasL2Rows.integrable_smul hL x
  have hsub : (m y)⁻¹ = (m x)⁻¹ + ((a x - a y : ℝ) : ℂ) + ∫ w, (S x - S y) w • m w ∂π := by
    have h1 := hm.neg_inv_eq x
    have h2 := hm.neg_inv_eq y
    rw [h.integral_profileKernel] at h1 h2
    simp only [Pi.sub_apply, sub_smul]
    rw [integral_sub (hi x) (hi y)]
    push_cast
    linear_combination h1 - h2
  have hCS : ‖∫ w, (S x - S y) w • m w ∂π‖ₑ ≤ eLpNorm (S x - S y) 2 π * eLpNorm m 2 π :=
    eNorm_integralTransform_le (k := fun _ ↦ S x - S y) (x := x)
      ((h.measurable_row x).sub (h.measurable_row y)).aestronglyMeasurable
      hm.measurable.aestronglyMeasurable
  have ha : ‖((a x - a y : ℝ) : ℂ)‖ₑ = ‖a x - a y‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  rw [← eNorm_inv (hne y), ← eNorm_inv (hne x), hsub, ← ha]
  exact (eNorm_add_le _ _).trans (add_le_add (eNorm_add_le _ _) hCS)

/-- **From `L²` to a uniform bound.** Let `m` solve the equation for a profile and let its norm in
`L²(π)` be at most `Λ`. If `a = 0` or `Λ ≥ 1`, then `|m x| ≤ t / Λ` for every `x` and every `t` with
`Γ²(t) > Λ⁴`. -/
@[blueprint "prop:qve-l2-to-sup"
  (title := /-- From the mean square to a uniform bound -/)
  (statement := /-- Let $S$ be a profile over the probability space $(X,\pi)$, \cref{def:qve-profile}, and let $m$ solve the equation of \cref{def:qve-solution} for its kernel, with $\|m\|_{L^2(\pi)}\le\Lambda$, $\Lambda>0$. Suppose $a=0$ or $\Lambda\ge1$. If $\Gamma^2(t)>\Lambda^4$ for the function of \cref{def:qve-row-concentration}, then $|m_x|\le t/\Lambda$ for all $x\in X$. -/)
  (proof := /-- Suppose $|m_x|>t/\Lambda$. Then \cref{lem:qve-inverse-difference} gives $|m_y|^{-1}\le\Lambda\left(\frac1t+|a_x-a_y|+\|S_x-S_y\|\right)$ for all $y$. Take the power $-2$ and integrate over $y$: $\Lambda^2\ge\|m\|_2^2\ge\Lambda^{-2}\Gamma^2(t)$, using \cref{lem:operator-elpnorm-two-sq}. -/)
  (latexEnv := "proposition")]
theorem IsSolution.norm_le_div_of_lt_rowConcentration (h : IsProfile π S M)
    (hm : IsSolution (profileKernel π S) a z m) {Λ t : ℝ≥0} (hΛ : 0 < Λ)
    (hL : eLpNorm m 2 π ≤ Λ) (hΛa : a = 0 ∨ 1 ≤ Λ) (ht : (Λ : ℝ≥0∞) ^ 4 < rowConcentration π a S t)
    (x : X) : ‖m x‖ ≤ t / Λ := by
  by_contra! hx
  refine ht.not_ge ((iInf_le _ x).trans ?_)
  have hΛ0 : (Λ : ℝ≥0∞) ≠ 0 := by simpa using hΛ.ne'
  have hΛt : (Λ : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hmx : ‖m x‖ₑ⁻¹ ≤ Λ * (t : ℝ≥0∞)⁻¹ := by
    have h1 : (t : ℝ≥0∞) / Λ ≤ ‖m x‖ₑ := by
      rw [← ENNReal.coe_div hΛ.ne']
      exact ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (by simpa using hx.le))
    calc ‖m x‖ₑ⁻¹ ≤ ((t : ℝ≥0∞) / Λ)⁻¹ := ENNReal.inv_le_inv.2 h1
      _ = Λ * (t : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.inv_div (.inl hΛt) (.inl hΛ0), div_eq_mul_inv]
  have ha : ∀ y, ‖a x - a y‖ₑ ≤ Λ * ‖a x - a y‖ₑ := fun y ↦ by
    rcases hΛa with rfl | h1
    · simp
    · exact le_mul_of_one_le_left' (by exact_mod_cast h1)
  have hpt : ∀ y, ((t : ℝ≥0∞)⁻¹ + ‖a x - a y‖ₑ + eLpNorm (S x - S y) 2 π)⁻¹ ^ 2 ≤
      Λ ^ 2 * ‖m y‖ₑ ^ 2 := fun y ↦ by
    rw [← mul_pow]
    gcongr
    have h1 : ‖m y‖ₑ⁻¹ ≤ Λ * ((t : ℝ≥0∞)⁻¹ + ‖a x - a y‖ₑ + eLpNorm (S x - S y) 2 π) := by
      refine (hm.inv_eNorm_le h x y).trans ?_
      rw [mul_add, mul_add]
      exact add_le_add (add_le_add hmx (ha y))
        ((mul_le_mul' le_rfl hL).trans_eq (mul_comm _ _))
    rw [ENNReal.inv_le_iff_inv_le]
    rw [ENNReal.mul_inv (.inl hΛ0) (.inl hΛt), ← ENNReal.div_eq_inv_mul]
    exact ENNReal.div_le_of_le_mul' h1
  calc _ ≤ ∫⁻ y, Λ ^ 2 * ‖m y‖ₑ ^ 2 ∂π := lintegral_mono hpt
    _ = Λ ^ 2 * eLpNorm m 2 π ^ 2 := by
      rw [lintegral_const_mul' _ _ (by finiteness),
        eLpNorm_two_sq hm.measurable.aestronglyMeasurable]
    _ ≤ Λ ^ 2 * Λ ^ 2 := by gcongr
    _ = Λ ^ 4 := by ring

/-- **Uniform bound away from zero.** Without shift, `|m x| ≤ |z| t / 2` for every `x` and every `t`
with `Γ(t) > 4 / |z|²`. For `Im z ≤ 0` the left side is `0`. -/
@[blueprint "thm:qve-sup-away-from-zero"
  (title := /-- Uniform bound away from zero -/)
  (statement := /-- Let $S$ be a profile over the probability space $(X,\pi)$, \cref{def:qve-profile}, let $a=0$, $z\ne0$ and let $t\ge0$ with $\Gamma^2(t)>(2/|z|)^4$ for the function of \cref{def:qve-row-concentration}. Then $|m_x(z)|\le\frac{|z|}2t$ for all $x\in X$, where $m$ is the function of \cref{def:qve-the-solution} for the kernel of $S$. -/)
  (proof := /-- Apply \cref{prop:qve-l2-to-sup} with $\Lambda=2/|z|$. The norm in $L^2$ is bounded by \cref{cor:qve-l2-centered}, since the kernel is reversible, \cref{lem:profile-kernel-reversible}. For $\operatorname{Im}z\le0$ use \cref{lem:qve-solution-junk}. -/)
  (latexEnv := "theorem")]
theorem norm_solution_le_of_lt_rowConcentration (h : IsProfile π S M) (hz : z ≠ 0) {t : ℝ≥0}
    (ht : ENNReal.ofReal (2 / ‖z‖) ^ 4 < rowConcentration π 0 S t) (x : X) :
    ‖solution (profileKernel π S) 0 z x‖ ≤ ‖z‖ / 2 * t := by
  rcases le_or_gt z.im 0 with hz' | hz'
  · rw [solution_of_im_nonpos hz']
    simpa using by positivity
  have := h.isFiniteKernel
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  refine ((isSolution_solution _ measurable_const hz').norm_le_div_of_lt_rowConcentration h
    (Λ := (2 / ‖z‖).toNNReal) (by simpa using by positivity)
    (eLpNorm_solution_zero_le h.isReversible z) (.inl rfl) ht x).trans_eq ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  field_simp

/-- **Uniform bound for a strong diagonal.** Let the kernel of the profile satisfy assumption B2
with constant `ψ > 0` and let `Ω = max 1 ψ⁻¹`. For every measurable shift `a`, every `z` and every
`x`, `|m x| ≤ t / √Ω` for every `t` with `Γ(t) > Ω`. -/
@[blueprint "thm:qve-sup-strong-diagonal"
  (title := /-- Uniform bound for a strong diagonal -/)
  (statement := /-- Let $S$ be a profile over the probability space $(X,\pi)$, \cref{def:qve-profile}, whose kernel has a strong diagonal with constant $\psi>0$, \cref{def:qve-strong-diagonal}, and let $a$ be measurable. Let $\Omega=\max(1,\psi^{-1})$ and let $t\ge0$ with $\Gamma^2(t)>\Omega^2$ for the function of \cref{def:qve-row-concentration}. Then $|m_x(z)|\le t/\sqrt\Omega$ for all $z\in\mathbb C$ and $x\in X$, where $m$ is the function of \cref{def:qve-the-solution} for the kernel of $S$. -/)
  (proof := /-- Apply \cref{prop:qve-l2-to-sup} with $\Lambda=\sqrt\Omega\ge1$. The norm in $L^2$ is at most $\psi^{-1/2}\le\Lambda$ by \cref{thm:qve-l2-strong-diagonal}, since the kernel is reversible, \cref{lem:profile-kernel-reversible}. For $\operatorname{Im}z\le0$ use \cref{lem:qve-solution-junk}. -/)
  (latexEnv := "theorem")]
theorem HasStrongDiagonal.norm_solution_le (h : IsProfile π S M) {ψ : ℝ}
    (hS : HasStrongDiagonal (profileKernel π S) π ψ) (hψ : 0 < ψ) (ha : Measurable a) {t : ℝ≥0}
    (ht : ENNReal.ofReal (max 1 ψ⁻¹) ^ 2 < rowConcentration π a S t) (z : ℂ) (x : X) :
    ‖solution (profileKernel π S) a z x‖ ≤ t / √(max 1 ψ⁻¹) := by
  rcases le_or_gt z.im 0 with hz' | hz'
  · rw [solution_of_im_nonpos hz']
    simpa using by positivity
  have := h.isFiniteKernel
  have h1 : 1 ≤ √(max 1 ψ⁻¹) := Real.one_le_sqrt.2 (le_max_left _ _)
  refine ((isSolution_solution _ ha hz').norm_le_div_of_lt_rowConcentration h
    (Λ := (√(max 1 ψ⁻¹)).toNNReal) (t := t) (by simp)
    ((hS.eLpNorm_solution_le h.isReversible hψ ha z).trans ?_) (.inr ?_) ?_ x).trans_eq ?_
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt (le_max_right _ _)
  · rwa [Real.one_le_toNNReal]
  · refine lt_of_eq_of_lt ?_ ht
    change ENNReal.ofReal _ ^ 4 = _
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
  · rw [Real.coe_toNNReal _ (by positivity)]

end QVE

end

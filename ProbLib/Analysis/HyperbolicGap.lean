/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Architect
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import ProbLib.Analysis.CauchySchwarz

/-!
# The hyperbolic gap

For two points `z`, `w` of the upper half-plane the number `‖z - w‖² / (Im z * Im w)` is a monotone
function of their hyperbolic distance: it equals `2 (cosh (dist z w) - 1)`. Unlike the distance it
is an algebraic expression in the coordinates, so it can be used for functions with values in `ℂ`
and passes easily through integrals.

The maps that occur in fixed point equations for Stieltjes transforms do not increase it: it is
invariant under `z ↦ -z⁻¹`, it decreases by an explicit factor under a shift by a point of the upper
half-plane, and it does not increase when functions are integrated against a positive measure.

## Main definitions

* `Complex.hyperbolicGap`: the number `‖z - w‖² / (Im z * Im w)`.

## Main statements

* `UpperHalfPlane.hyperbolicGap_eq_cosh_dist`: the relation with the hyperbolic distance.
* `Complex.hyperbolicGap_neg_inv`: invariance under `z ↦ -z⁻¹`.
* `Complex.hyperbolicGap_add_le`: contraction under a shift.
* `MeasureTheory.hyperbolicGap_integral_le`: convexity.
* `MeasureTheory.hyperbolicGap_add_integral_le`: integration followed by a shift is a strict
  contraction.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019]

## Tags

hyperbolic distance, upper half-plane, contraction
-/

@[expose] public section

open MeasureTheory

namespace Complex

/-- The hyperbolic gap `‖z - w‖² / (Im z * Im w)`. It is meant for points of the upper half-plane.
If one of the imaginary parts vanishes, the value is `0` by the convention for division. -/
@[blueprint "def:hyperbolic-gap"
  (title := /-- Hyperbolic gap -/)
  (statement := /-- For $z,w\in\mathbb C$ let $D(z,w)=\dfrac{|z-w|^2}{\operatorname{Im}z\,\operatorname{Im}w}$, with the value $0$ if the denominator vanishes. -/)]
noncomputable def hyperbolicGap (z w : ℂ) : ℝ := ‖z - w‖ ^ 2 / (z.im * w.im)

variable {z w s : ℂ} {d B : ℝ}

/-- The hyperbolic gap is symmetric. -/
-- leanbrowse: supporting = symmetry
@[blueprint "lem:hyperbolic-gap-comm"
  (title := /-- Symmetry of the gap -/)
  (statement := /-- $D(z,w)=D(w,z)$ for the gap of \cref{def:hyperbolic-gap}. -/)
  (proof := /-- Both $|z-w|$ and the product of the imaginary parts are symmetric. -/)
  (latexEnv := "lemma")]
theorem hyperbolicGap_comm (z w : ℂ) : hyperbolicGap z w = hyperbolicGap w z := by
  rw [hyperbolicGap, hyperbolicGap, norm_sub_rev, mul_comm]

/-- In the closed upper half-plane the hyperbolic gap is non-negative. -/
-- leanbrowse: supporting = sign
@[blueprint "lem:hyperbolic-gap-nonneg"
  (title := /-- The gap is non-negative -/)
  (statement := /-- If $\operatorname{Im}z,\operatorname{Im}w\ge0$ then $D(z,w)\ge0$, see \cref{def:hyperbolic-gap}. -/)
  (proof := /-- Numerator and denominator are non-negative. -/)
  (latexEnv := "lemma")]
theorem hyperbolicGap_nonneg (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) : 0 ≤ hyperbolicGap z w := by
  unfold hyperbolicGap
  positivity

/-- A bound on the hyperbolic gap is a bound on the squared Euclidean distance. -/
-- leanbrowse: supporting = clearing the denominator
@[blueprint "lem:hyperbolic-gap-le-iff"
  (title := /-- Clearing the denominator -/)
  (statement := /-- If $\operatorname{Im}z,\operatorname{Im}w>0$, then $D(z,w)\le d$ if and only if $|z-w|^2\le d\,\operatorname{Im}z\,\operatorname{Im}w$. Here $D$ is the gap of \cref{def:hyperbolic-gap}. -/)
  (proof := /-- Multiply by the positive denominator. -/)
  (latexEnv := "lemma")]
theorem hyperbolicGap_le_iff (hz : 0 < z.im) (hw : 0 < w.im) :
    hyperbolicGap z w ≤ d ↔ ‖z - w‖ ^ 2 ≤ d * (z.im * w.im) :=
  div_le_iff₀ (mul_pos hz hw)

/-- The hyperbolic gap is invariant under `z ↦ -z⁻¹`. No sign of the imaginary parts is needed. -/
@[blueprint "lem:hyperbolic-gap-neg-inv"
  (title := /-- Invariance under negative inversion -/)
  (statement := /-- If $z,w\ne0$ then $D(-1/z,-1/w)=D(z,w)$ for the gap of \cref{def:hyperbolic-gap}. -/)
  (proof := /-- One has $|1/w-1/z|=|z-w|/(|z||w|)$ and $\operatorname{Im}(-1/z)=\operatorname{Im}z/|z|^2$, and the factors cancel. -/)
  (latexEnv := "lemma")]
theorem hyperbolicGap_neg_inv (hz : z ≠ 0) (hw : w ≠ 0) :
    hyperbolicGap (-z⁻¹) (-w⁻¹) = hyperbolicGap z w := by
  have e : -z⁻¹ - -w⁻¹ = (z - w) / (z * w) := by field_simp; ring
  have pz := norm_pos_iff.mpr hz
  have pw := norm_pos_iff.mpr hw
  rw [hyperbolicGap, hyperbolicGap, e, norm_div, norm_mul, neg_im, neg_im, inv_im, inv_im,
    normSq_eq_norm_sq, normSq_eq_norm_sq]
  field_simp

/-- A shift by a point `s` of the closed upper half-plane contracts the hyperbolic gap. The factor
`B / (B + Im s)` only uses an upper bound `B` for one of the two imaginary parts. -/
@[blueprint "lem:hyperbolic-gap-add"
  (title := /-- Contraction under a shift -/)
  (statement := /-- Let $0<\operatorname{Im}z\le B$, $\operatorname{Im}w>0$ and $\operatorname{Im}s\ge0$. Then $D(z+s,w+s)\le\frac{B}{B+\operatorname{Im}s}D(z,w)$ for the gap of \cref{def:hyperbolic-gap}. -/)
  (proof := /-- The numerator does not change, and the two denominators grow by the factors $1+\operatorname{Im}s/\operatorname{Im}z\ge1+\operatorname{Im}s/B$ and $1+\operatorname{Im}s/\operatorname{Im}w\ge1$. -/)
  (latexEnv := "lemma")]
theorem hyperbolicGap_add_le (hz : 0 < z.im) (hw : 0 < w.im) (hs : 0 ≤ s.im) (hB : z.im ≤ B) :
    hyperbolicGap (z + s) (w + s) ≤ B / (B + s.im) * hyperbolicGap z w := by
  have hB0 : 0 < B := hz.trans_le hB
  rw [hyperbolicGap, hyperbolicGap, add_sub_add_right_eq_sub, add_im, add_im, div_mul_div_comm]
  refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
  have h : (B + s.im) * z.im * w.im ≤ B * (z.im + s.im) * (w.im + s.im) := by
    have h₁ : (B + s.im) * z.im ≤ B * (z.im + s.im) := by nlinarith
    exact mul_le_mul h₁ (le_add_of_nonneg_right hs) hw.le (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg ‖z - w‖)]

end Complex

/-- The hyperbolic gap is `2 (cosh r - 1)`, where `r` is the hyperbolic distance. -/
@[blueprint "lem:hyperbolic-gap-dist"
  (title := /-- Gap and hyperbolic distance -/)
  (statement := /-- For $z,w$ in the upper half-plane, $D(z,w)=2(\cosh d_{\mathbb H}(z,w)-1)$, where $D$ is the gap of \cref{def:hyperbolic-gap} and $d_{\mathbb H}$ the hyperbolic distance. -/)
  (proof := /-- This is the formula $\cosh d_{\mathbb H}(z,w)=1+\frac{|z-w|^2}{2\operatorname{Im}z\operatorname{Im}w}$. -/)
  (latexEnv := "lemma")]
theorem UpperHalfPlane.hyperbolicGap_eq_cosh_dist (z w : UpperHalfPlane) :
    Complex.hyperbolicGap z w = 2 * (Real.cosh (dist z w) - 1) := by
  rw [UpperHalfPlane.cosh_dist, Complex.hyperbolicGap, dist_eq_norm, UpperHalfPlane.coe_im,
    UpperHalfPlane.coe_im]
  have := z.im_pos
  have := w.im_pos
  field_simp
  ring

namespace MeasureTheory

open Complex

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {u v : X → ℂ} {s : ℂ} {d B : ℝ}

/-- Convexity of the hyperbolic gap, with cleared denominators. The measure is not assumed to be
finite, and the imaginary parts may vanish. -/
@[blueprint "lem:hyperbolic-gap-integral-sq"
  (title := /-- Convexity with cleared denominators -/)
  (statement := /-- Let $u,v$ be integrable complex functions with non-negative imaginary parts and $|u-v|^2\le d\operatorname{Im}u\operatorname{Im}v$ almost everywhere, where $d\ge0$. Then $\left|\int u\,d\mu-\int v\,d\mu\right|^2\le d\int\operatorname{Im}u\,d\mu\int\operatorname{Im}v\,d\mu$. -/)
  (proof := /-- Apply \cref{lem:integral-sq-le-mul} to $f=u-v$, $p=d\operatorname{Im}u$ and $q=\operatorname{Im}v$. -/)
  (latexEnv := "lemma")]
theorem norm_integral_sub_integral_sq_le (hu : Integrable u μ) (hv : Integrable v μ) (hd : 0 ≤ d)
    (hu0 : ∀ᵐ x ∂μ, 0 ≤ (u x).im) (hv0 : ∀ᵐ x ∂μ, 0 ≤ (v x).im)
    (h : ∀ᵐ x ∂μ, ‖u x - v x‖ ^ 2 ≤ d * ((u x).im * (v x).im)) :
    ‖∫ x, u x ∂μ - ∫ x, v x ∂μ‖ ^ 2 ≤ d * ((∫ x, (u x).im ∂μ) * ∫ x, (v x).im ∂μ) := by
  rw [← integral_sub hu hv, ← mul_assoc, ← integral_const_mul d]
  exact norm_integral_sq_le_of_sq_le_mul (hu.im.const_mul d) hv.im
    (hu0.mono fun x hx ↦ mul_nonneg hd hx) hv0
    (h.mono fun x hx ↦ hx.trans_eq (mul_assoc _ _ _).symm)

/-- **Convexity of the hyperbolic gap.** If two functions with values in the upper half-plane have
gap at most `d` almost everywhere, so do their integrals against any positive measure. If the
measure is zero, both integrals vanish and the gap is `0`. -/
@[blueprint "prop:hyperbolic-gap-integral"
  (title := /-- Convexity of the hyperbolic gap -/)
  (statement := /-- Let $\mu$ be a positive measure, $d\ge0$, and $u,v$ integrable functions with values in the upper half-plane and $D(u_x,v_x)\le d$ for almost every $x$. Then $D(\int u\,d\mu,\int v\,d\mu)\le d$ for the gap of \cref{def:hyperbolic-gap}. -/)
  (proof := /-- Clear the denominators by \cref{lem:hyperbolic-gap-le-iff} and apply \cref{lem:hyperbolic-gap-integral-sq}. -/)
  (latexEnv := "proposition")]
theorem hyperbolicGap_integral_le (hu : Integrable u μ) (hv : Integrable v μ) (hd : 0 ≤ d)
    (hu0 : ∀ᵐ x ∂μ, 0 < (u x).im) (hv0 : ∀ᵐ x ∂μ, 0 < (v x).im)
    (h : ∀ᵐ x ∂μ, hyperbolicGap (u x) (v x) ≤ d) :
    hyperbolicGap (∫ x, u x ∂μ) (∫ x, v x ∂μ) ≤ d := by
  have hsq := norm_integral_sub_integral_sq_le hu hv hd (hu0.mono fun _ h ↦ h.le)
    (hv0.mono fun _ h ↦ h.le) (by
      filter_upwards [hu0, hv0, h] with x h₁ h₂ h₃ using (hyperbolicGap_le_iff h₁ h₂).mp h₃)
  have hiu : (∫ x, u x ∂μ).im = ∫ x, (u x).im ∂μ := (integral_im hu).symm
  have hiv : (∫ x, v x ∂μ).im = ∫ x, (v x).im ∂μ := (integral_im hv).symm
  rw [hyperbolicGap, hiu, hiv]
  exact div_le_of_le_mul₀ (mul_nonneg (integral_nonneg_of_ae (hu0.mono fun _ h ↦ h.le))
    (integral_nonneg_of_ae (hv0.mono fun _ h ↦ h.le))) hd hsq

/-- Integration against a positive measure followed by a shift by a point `s` of the upper
half-plane contracts the hyperbolic gap by the factor `B / (B + Im s)`, where `B` bounds the
integral of one of the imaginary parts. The zero measure is allowed. -/
@[blueprint "prop:hyperbolic-gap-add-integral"
  (title := /-- Strict contraction of the hyperbolic gap -/)
  (statement := /-- Let $\operatorname{Im}s>0$, $d\ge0$, and let $u,v$ be integrable functions with values in the upper half-plane, $D(u_x,v_x)\le d$ for almost every $x$ and $\int\operatorname{Im}u\,d\mu\le B$. Then $D(s+\int u\,d\mu,\,s+\int v\,d\mu)\le\frac{B}{B+\operatorname{Im}s}\,d$ for the gap of \cref{def:hyperbolic-gap}. -/)
  (proof := /-- If $\mu=0$ the left side is zero. Otherwise both integrals lie in the open upper half-plane. Their gap is at most $d$ by \cref{prop:hyperbolic-gap-integral}, and the shift by $s$ contracts it by \cref{lem:hyperbolic-gap-add}. -/)
  (latexEnv := "proposition")]
theorem hyperbolicGap_add_integral_le (hu : Integrable u μ) (hv : Integrable v μ) (hd : 0 ≤ d)
    (hs : 0 < s.im) (hu0 : ∀ᵐ x ∂μ, 0 < (u x).im) (hv0 : ∀ᵐ x ∂μ, 0 < (v x).im)
    (h : ∀ᵐ x ∂μ, hyperbolicGap (u x) (v x) ≤ d) (hB : ∫ x, (u x).im ∂μ ≤ B) :
    hyperbolicGap (s + ∫ x, u x ∂μ) (s + ∫ x, v x ∂μ) ≤ B / (B + s.im) * d := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · have hB0 : 0 ≤ B := by simpa using hB
    simp only [integral_zero_measure, hyperbolicGap, sub_self]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    positivity
  have hpos : ∀ {w : X → ℂ}, Integrable w μ → (∀ᵐ x ∂μ, 0 < (w x).im) → 0 < (∫ x, w x ∂μ).im := by
    intro w hw hw0
    refine lt_of_lt_of_eq ?_ (integral_im hw)
    refine (integral_pos_iff_support_of_nonneg_ae (hw0.mono fun _ h ↦ h.le) hw.im).mpr ?_
    refine pos_iff_ne_zero.mpr fun h0 ↦ hμ (ae_eq_bot.mp (Filter.eventually_false_iff_eq_bot.mp ?_))
    filter_upwards [hw0, measure_eq_zero_iff_ae_notMem.mp h0] with x h₁ h₂ using h₂ h₁.ne'
  have hB' : (∫ x, u x ∂μ).im ≤ B := (integral_im hu).symm.trans_le hB
  have hB0 : 0 ≤ B := (hpos hu hu0).le.trans hB'
  rw [add_comm s, add_comm s]
  exact (hyperbolicGap_add_le (hpos hu hu0) (hpos hv hv0) hs.le hB').trans
    (mul_le_mul_of_nonneg_left (hyperbolicGap_integral_le hu hv hd hu0 hv0 h) (by positivity))

end MeasureTheory

end

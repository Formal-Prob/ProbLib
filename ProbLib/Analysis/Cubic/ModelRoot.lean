/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import ProbLib.Analysis.Cubic.Shape

import Architect
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Tactic.LinearCombination
import ProbLib.Analysis.Cubic.CubeRoot
import ProbLib.Analysis.Cubic.ShapeAsymptotics

/-!
# Explicit roots of the model cubics and comparison with approximate roots

The equation `θ² (σ + τ θ) = -c ω` describes a density near an edge of its support that faces a small
gap, and `τ T (T² + α²) = -c ω` describes it near a small minimum. We write down the root in the closed
upper half-plane. Its imaginary part is a multiple of `CubicEquation.shapeEdge` or
`CubicEquation.shapeMin`.

A model cubic has real coefficients, so its roots are `Z`, `conj Z` and a real number `r`. If `θ` solves
the equation up to an error `e` and `Im θ > 0`, then `θ - Z = e / (τ (θ - conj Z) (θ - r))`, and
`‖θ - conj Z‖ ≥ Im θ`. Hence `θ` is close to `Z` as soon as `Im θ` is comparable to `‖θ‖`. It is not
necessary to select the right root by continuity.

## Main definitions

* `CubicEquation.modelGap`: the distance of the two critical values of the model cubic of an edge.
* `CubicEquation.scaledShapeMin`: the shape function of a minimum of size `r ≥ 0`, including a cusp.

## Main statements

* `CubicEquation.abs_im_sub_shapeEdge_le`: approximate roots near an edge that faces a small gap.
* `CubicEquation.abs_im_sub_sqrt_le`: approximate roots near an edge without a small gap.
* `CubicEquation.abs_im_sub_scaledShapeMin_le`: approximate roots near a small minimum or at a cusp.
* `CubicEquation.abs_shapeEdge_sub_of_gap_le`: the shape function of an edge for two gap lengths that
  are close to each other.
* `CubicEquation.abs_sqrt_sub_shapeEdge_le`: the shape function of an edge and the square root.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Chapter 9. The explicit roots replace the choice of a branch of the
  Cardano formula there.

## Tags

cubic equation, shape function, spectral edge, cusp
-/

@[expose] public section

open Complex
open scoped ComplexConjugate

namespace CubicEquation

variable {σ τ c ω α κ ε : ℝ} {θ : ℂ}

/-! ### Approximate roots -/

/-- Division by the two other roots. The roots of the cubic are `a + b i`, `a - b i` and `r`. -/
@[blueprint "lem:cubic-root-quotient"
  (title := /-- Division by the two other roots -/)
  (statement := /-- Let $\tau,a,b,r\in\mathbb R$, $b\ge0$, $Z=a+ib$ and $\operatorname{Im}\theta\ge0$. Then $|\theta-Z|\,|\tau|\operatorname{Im}\theta\,|\theta-r|\le|\tau(\theta-Z)(\theta-\bar Z)(\theta-r)|$. -/)
  (proof := /-- $|\theta-\bar Z|\ge\operatorname{Im}\theta+b\ge\operatorname{Im}\theta$. -/)
  (latexEnv := "lemma")]
private theorem norm_sub_mul_le {a b : ℝ} (r : ℝ) (hb : 0 ≤ b) :
    ‖θ - (a + b * I)‖ * (|τ| * (θ.im * ‖θ - r‖)) ≤
      ‖τ * ((θ - (a + b * I)) * (θ - (a - b * I)) * (θ - r))‖ := by
  have h : θ.im ≤ ‖θ - (a - b * I)‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _))
    simp [hb]
  rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
  calc _ ≤ ‖θ - (a + b * I)‖ * (|τ| * (‖θ - (a - b * I)‖ * ‖θ - r‖)) := by gcongr
    _ = _ := by ring

/-- The coefficients of a cubic with two conjugate roots and a real root. -/
@[blueprint "lem:cubic-conjugate-roots"
  (title := /-- Coefficients and roots -/)
  (statement := /-- Let $a,b,r,\tau,\sigma,p,q$ be real with $\tau(2a+r)=-\sigma$, $a^2+b^2+2ar=p$ and $\tau(a^2+b^2)r=-q$. Then $\tau(\theta-a-ib)(\theta-a+ib)(\theta-r)=\tau\theta^3+\sigma\theta^2+\tau p\theta+q$. -/)
  (proof := /-- Expand. -/)
  (latexEnv := "lemma")]
private theorem mul_roots_eq {a b r p q : ℝ} (h₁ : τ * (2 * a + r) = -σ)
    (h₂ : a ^ 2 + b ^ 2 + 2 * a * r = p) (h₃ : τ * (a ^ 2 + b ^ 2) * r = -q) (θ : ℂ) :
    τ * ((θ - (a + b * I)) * (θ - (a - b * I)) * (θ - r)) =
      τ * θ ^ 3 + σ * θ ^ 2 + τ * p * θ + q := by
  have h₁' : (τ : ℂ) * (2 * a + r) = -σ := by exact_mod_cast h₁
  have h₂' : (a : ℂ) ^ 2 + b ^ 2 + 2 * a * r = p := by exact_mod_cast h₂
  have h₃' : (τ : ℂ) * (a ^ 2 + b ^ 2) * r = -q := by exact_mod_cast h₃
  linear_combination -θ ^ 2 * h₁' + τ * θ * h₂' - h₃' - τ * b ^ 2 * (θ - r) * I_sq

/-- A point of a cone around the imaginary axis is far from the real points. -/
@[blueprint "lem:cone-distance-real"
  (title := /-- Distance of a cone from real points -/)
  (statement := /-- If $\theta\ne0$, $\kappa|\theta|\le\operatorname{Im}\theta$ and $r\in\mathbb R$, then $\kappa(|r|+|\theta|)\le2|\theta-r|$. -/)
  (proof := /-- $|\theta-r|\ge\operatorname{Im}\theta$ and $|r|\operatorname{Im}\theta\le|\operatorname{Im}((\theta-r)\bar\theta)|\le|\theta-r||\theta|$. -/)
  (latexEnv := "lemma")]
private theorem mul_add_norm_le (h0 : θ ≠ 0) (hθ : κ * ‖θ‖ ≤ θ.im) (r : ℝ) :
    κ * (|r| + ‖θ‖) ≤ 2 * ‖θ - r‖ := by
  have h₁ : θ.im ≤ ‖θ - r‖ := by
    simpa using (le_abs_self _).trans (abs_im_le_norm (θ - r))
  have h₂ : |r| * θ.im ≤ ‖θ - r‖ * ‖θ‖ := by
    have h := abs_im_le_norm ((θ - r) * conj θ)
    rw [norm_mul, norm_conj] at h
    refine le_trans ?_ h
    have e : ((θ - r) * conj θ).im = r * θ.im := by simp; ring
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg r)
  have h₃ : κ * |r| ≤ ‖θ - r‖ := by
    refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 h0)
    linarith [mul_le_mul_of_nonneg_left hθ (abs_nonneg r)]
  linarith

/-! ### Edges -/

/-- The distance of the two critical values of the model cubic `ω = -θ² (σ + τ θ) / c` of an edge. To
leading order it is the length of the gap next to the edge. It is `0` if `σ = 0`, and it is meant for
`τ ≠ 0` and `c ≠ 0`. -/
@[blueprint "def:model-gap"
  (title := /-- The gap of the model cubic -/)
  (statement := /-- $\hat\Delta=\dfrac{4|\sigma|^3}{27\tau^2c}$. -/)]
noncomputable def modelGap (σ τ c : ℝ) : ℝ := 4 * |σ| ^ 3 / (27 * τ ^ 2 * c)

/-- The roots of the model cubic of an edge. -/
@[blueprint "lem:model-roots-edge"
  (title := /-- The roots of the model cubic of an edge -/)
  (statement := /-- Let $\sigma,\tau,c>0$, $\omega\ge0$, and let $\hat\Delta$ be as in \cref{def:model-gap}. There are $a\in\mathbb R$ and $r\le-\frac\sigma\tau$ such that $\theta^2(\sigma+\tau\theta)+c\omega=\tau(\theta-a-ib)(\theta-a+ib)(\theta-r)$ with $b=\frac2{\sqrt3}\frac\sigma\tau\Psi_{\mathrm{edge}}(\omega/\hat\Delta)$, \cref{def:shape-edge}. -/)
  (proof := /-- Let $\omega/\hat\Delta=\sinh^2(t/2)$, \cref{lem:shape-param-edge}, $S=\sinh(t/3)$ and $C=\cosh(t/3)$. Then $b=\frac\sigma\tau\frac S{\sqrt3}$ by \cref{prop:shape-edge-sinh}. Take $a=\frac\sigma\tau\frac{C-1}3$ and $r=-\frac\sigma\tau\frac{2C+1}3$, use $2\sinh^2(t/2)=\cosh t-1=(C-1)(2C+1)^2$, \cref{lem:shape-cosh}, and compare the coefficients by \cref{lem:cubic-conjugate-roots}. -/)
  (latexEnv := "lemma")]
private theorem exists_edge_roots (hσ : 0 < σ) (hτ : 0 < τ) (hc : 0 < c) (hω : 0 ≤ ω) :
    ∃ a r : ℝ, r ≤ -(σ / τ) ∧ ∀ θ : ℂ, θ ^ 2 * (σ + τ * θ) + c * ω =
      τ * ((θ - (a + (2 / √3 * (σ / τ) * shapeEdge (ω / modelGap σ τ c) : ℝ) * I)) *
        (θ - (a - (2 / √3 * (σ / τ) * shapeEdge (ω / modelGap σ τ c) : ℝ) * I)) * (θ - r)) := by
  have hD : 0 < modelGap σ τ c := by rw [modelGap, abs_of_pos hσ]; positivity
  obtain ⟨t, ht, hx⟩ := exists_eq_sinh_sq (div_nonneg hω hD.le)
  have h₁ := one_add_two_mul_sinh_sq t
  have h₂ := Real.cosh_three_mul (t / 3)
  rw [show 3 * (t / 3) = t by ring] at h₂
  have h₃ := Real.cosh_sq (t / 3)
  have hC := Real.one_le_cosh (t / 3)
  rw [hx, shapeEdge_sinh_sq ht]
  rw [← hx] at h₁
  set S := Real.sinh (t / 3)
  set C := Real.cosh (t / 3)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb : (2 / √3 * (σ / τ) * (S / 2)) ^ 2 = (σ / τ) ^ 2 * (C ^ 2 - 1) / 3 := by
    rw [h₃]
    field_simp
    rw [h3]
    ring
  have hω' : c * ω = 2 * σ ^ 3 / (27 * τ ^ 2) * ((C - 1) * (2 * C + 1) ^ 2) := by
    have : ω / modelGap σ τ c = (C - 1) * (2 * C + 1) ^ 2 / 2 := by linear_combination (h₁ + h₂) / 2
    rw [div_eq_iff hD.ne'] at this
    rw [this, modelGap, abs_of_pos hσ]
    field_simp
    ring
  refine ⟨σ / τ * ((C - 1) / 3), -(σ / τ * ((2 * C + 1) / 3)), ?_, fun θ ↦ ?_⟩
  · exact neg_le_neg (le_mul_of_one_le_right (by positivity) (by linarith))
  · rw [mul_roots_eq (σ := σ) (p := 0) (q := c * ω) ?_ ?_ ?_]
    · push_cast; ring
    · field_simp; ring
    · rw [hb]; ring
    · rw [hb, hω']; field_simp; ring

/-- The amplitude of the model at an edge. -/
@[blueprint "lem:model-amplitude-edge"
  (title := /-- The amplitude at an edge in terms of the model gap -/)
  (statement := /-- For $\tau,c>0$, $\frac2{\sqrt3}\frac{|\sigma|}\tau=\bigl(6\sqrt3\,\frac c\tau\bigr)^{1/3}\hat\Delta^{1/3}$, \cref{def:model-gap}. -/)
  (proof := /-- Take cubes, \cref{lem:cubic-real-cbrt}. -/)
  (latexEnv := "lemma")]
private theorem amplitude_mul_modelGap (σ : ℝ) (hτ : 0 < τ) (hc : 0 < c) :
    (6 * √3 * (c / τ)) ^ (1 / 3 : ℝ) * modelGap σ τ c ^ (1 / 3 : ℝ) = 2 / √3 * (|σ| / τ) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hD : 0 ≤ modelGap σ τ c := by rw [modelGap]; positivity
  refine (pow_left_inj₀ (by positivity) (by positivity) three_ne_zero).1 ?_
  rw [mul_pow, rpow_third_pow (by positivity), rpow_third_pow hD, modelGap]
  field_simp
  rw [show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, h3]
  ring

/-- Reflection of the equation at the imaginary axis. -/
@[blueprint "lem:model-reflection"
  (title := /-- Reflection of the model equation -/)
  (statement := /-- For real coefficients and $\theta'=-\bar\theta$, $|\theta'^2(-\sigma+\tau\theta')-c\omega|=|\theta^2(\sigma+\tau\theta)+c\omega|$. -/)
  (proof := /-- The left side is the absolute value of $-\overline{(\theta^2(\sigma+\tau\theta)+c\omega)}$. -/)
  (latexEnv := "lemma")]
private theorem norm_reflect (σ τ c ω : ℝ) (θ : ℂ) :
    ‖(-conj θ) ^ 2 * ((-σ : ℝ) + τ * -conj θ) + c * (-ω : ℝ)‖ =
      ‖θ ^ 2 * (σ + τ * θ) + c * ω‖ := by
  rw [← norm_conj (θ ^ 2 * _ + _), ← norm_neg (conj _)]
  congr 1
  simp only [map_add, map_mul, map_pow, conj_ofReal, ofReal_neg]
  ring

/-- The case `σ > 0` of `abs_im_sub_shapeEdge_le`. -/
@[blueprint "lem:model-comparison-edge-pos"
  (title := /-- Approximate roots near a left edge -/)
  (statement := /-- Let $\sigma,\tau,c,\kappa>0$, $\omega\ge0$, $\theta\ne0$, $\operatorname{Im}\theta\ge\kappa|\theta|$ and $|\theta^2(\sigma+\tau\theta)+c\omega|\le\varepsilon|\theta|^2(\sigma+|\theta|)$. With $\hat\Delta$ as in \cref{def:model-gap} and $\Psi_{\mathrm{edge}}$ as in \cref{def:shape-edge}, $\bigl|\operatorname{Im}\theta-\frac2{\sqrt3}\frac\sigma\tau\Psi_{\mathrm{edge}}(\omega/\hat\Delta)\bigr|\le\frac{2\varepsilon}{\kappa^2\min(1,\tau)}|\theta|$. -/)
  (proof := /-- Let $Z$ and $r$ be the roots of \cref{lem:model-roots-edge}. The function $\Psi_{\mathrm{edge}}$ is nonnegative, \cref{lem:shape-edge-nonneg}. Since $|r|\ge\frac\sigma\tau$, \cref{lem:cone-distance-real} gives $2\tau|\theta-r|\ge\kappa(\sigma+\tau|\theta|)\ge\kappa\min(1,\tau)(\sigma+|\theta|)$. Use \cref{lem:cubic-root-quotient}. -/)
  (latexEnv := "lemma")]
private theorem abs_im_sub_shapeEdge_le_of_pos (hσ : 0 < σ) (hτ : 0 < τ) (hc : 0 < c) (hω : 0 ≤ ω)
    (hκ : 0 < κ) (h0 : θ ≠ 0) (hθ : κ * ‖θ‖ ≤ θ.im)
    (h : ‖θ ^ 2 * (σ + τ * θ) + c * ω‖ ≤ ε * (‖θ‖ ^ 2 * (σ + ‖θ‖))) :
    |θ.im - 2 / √3 * (σ / τ) * shapeEdge (ω / modelGap σ τ c)| ≤
      2 * ε / (κ ^ 2 * min 1 τ) * ‖θ‖ := by
  obtain ⟨a, r, hr, hP⟩ := exists_edge_roots hσ hτ hc hω
  have hD : 0 < modelGap σ τ c := by rw [modelGap, abs_of_pos hσ]; positivity
  have hb : 0 ≤ 2 / √3 * (σ / τ) * shapeEdge (ω / modelGap σ τ c) :=
    mul_nonneg (by positivity) (shapeEdge_nonneg (by positivity))
  set b := 2 / √3 * (σ / τ) * shapeEdge (ω / modelGap σ τ c)
  have hn : 0 < ‖θ‖ := norm_pos_iff.2 h0
  have him : |θ.im - b| ≤ ‖θ - (a + b * I)‖ := by
    simpa using abs_im_le_norm (θ - (a + b * I))
  have hm : 0 < min 1 τ := lt_min one_pos hτ
  have hr' : κ * (min 1 τ * (σ + ‖θ‖)) ≤ 2 * (τ * ‖θ - r‖) := by
    have h₁ := mul_le_mul_of_nonneg_left (mul_add_norm_le h0 hθ r) hτ.le
    have h₂ : σ ≤ τ * |r| := by
      rw [mul_comm, ← div_le_iff₀ hτ]
      exact (le_neg.1 hr).trans (neg_le_abs r)
    have h₃ : min 1 τ * (σ + ‖θ‖) ≤ τ * |r| + τ * ‖θ‖ := by
      rw [mul_add]
      exact add_le_add ((mul_le_of_le_one_left hσ.le (min_le_left _ _)).trans h₂)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le)
    linarith [mul_le_mul_of_nonneg_left h₃ hκ.le]
  have hq := norm_sub_mul_le (θ := θ) (τ := τ) (a := a) r hb
  rw [← hP, abs_of_pos hτ] at hq
  have hq' := hq.trans h
  refine him.trans ?_
  have hpos : 0 < κ * ‖θ‖ * (κ * (min 1 τ * (σ + ‖θ‖))) := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  calc ‖θ - (a + b * I)‖ * (κ * ‖θ‖ * (κ * (min 1 τ * (σ + ‖θ‖))))
      ≤ ‖θ - (a + b * I)‖ * (θ.im * (2 * (τ * ‖θ - r‖))) := by
        gcongr
        exact (by positivity : 0 ≤ κ * ‖θ‖).trans hθ
    _ = 2 * (‖θ - (a + b * I)‖ * (τ * (θ.im * ‖θ - r‖))) := by ring
    _ ≤ 2 * (ε * (‖θ‖ ^ 2 * (σ + ‖θ‖))) := by gcongr
    _ = _ := by field_simp

/-- **Approximate roots near an edge that faces a small gap.** Let `θ` solve the model equation
`θ² (σ + τ θ) = -c ω` up to a relative error `ε`, let `ω` have the sign of `σ`, and let `θ` be in the cone
`Im θ ≥ κ ‖θ‖`. Then `Im θ` is given by the shape function of an edge up to an error of order `ε ‖θ‖`. -/
@[blueprint "thm:model-comparison-edge"
  (title := /-- Approximate roots near an edge -/)
  (statement := /-- Let $\sigma\ne0$, $\tau,c,\kappa>0$, $\sigma\omega\ge0$, $\operatorname{Im}\theta\ge\kappa|\theta|$ and $|\theta^2(\sigma+\tau\theta)+c\omega|\le\varepsilon|\theta|^2(|\sigma|+|\theta|)$. With $\hat\Delta$ as in \cref{def:model-gap} and $\Psi_{\mathrm{edge}}$ as in \cref{def:shape-edge}, \[\Bigl|\operatorname{Im}\theta-\bigl(6\sqrt3\,\tfrac c\tau\bigr)^{1/3}\hat\Delta^{1/3}\Psi_{\mathrm{edge}}\bigl(|\omega|/\hat\Delta\bigr)\Bigr|\le\frac{2\varepsilon}{\kappa^2\min(1,\tau)}|\theta|.\] -/)
  (proof := /-- For $\theta=0$ one has $\omega=0$. For $\sigma>0$ this is \cref{lem:model-comparison-edge-pos} with \cref{lem:model-amplitude-edge}, and the case $\sigma<0$ follows by \cref{lem:model-reflection}. -/)
  (latexEnv := "theorem")]
theorem abs_im_sub_shapeEdge_le (hσ : σ ≠ 0) (hτ : 0 < τ) (hc : 0 < c) (hω : 0 ≤ σ * ω)
    (hκ : 0 < κ) (hθ : κ * ‖θ‖ ≤ θ.im)
    (h : ‖θ ^ 2 * (σ + τ * θ) + c * ω‖ ≤ ε * (‖θ‖ ^ 2 * (|σ| + ‖θ‖))) :
    |θ.im - (6 * √3 * (c / τ)) ^ (1 / 3 : ℝ) *
      (modelGap σ τ c ^ (1 / 3 : ℝ) * shapeEdge (|ω| / modelGap σ τ c))| ≤
        2 * ε / (κ ^ 2 * min 1 τ) * ‖θ‖ := by
  rw [← mul_assoc, amplitude_mul_modelGap σ hτ hc]
  rcases eq_or_ne θ 0 with rfl | h0
  · have hω0 : ω = 0 := by
      have h' : ‖(c : ℂ) * ω‖ ≤ 0 := by simpa using h
      simpa [hc.ne'] using norm_le_zero_iff.1 h'
    have : shapeEdge 0 = 0 := by simpa using shapeEdge_sinh_sq le_rfl
    simp [hω0, this]
  rcases hσ.lt_or_gt with hneg | hpos
  · have hω' : 0 ≤ -ω := neg_nonneg.2 (nonpos_of_mul_nonneg_right hω hneg)
    have := abs_im_sub_shapeEdge_le_of_pos (σ := -σ) (θ := -conj θ) (κ := κ) (ε := ε)
      (neg_pos.2 hneg) hτ hc hω' hκ (by simpa using h0) (by simpa using hθ)
      (by rw [norm_reflect]; simpa [abs_of_neg hneg] using h)
    rw [abs_of_neg hneg, abs_of_nonpos (neg_nonneg.1 hω')]
    simpa [modelGap] using this
  · have hω' : 0 ≤ ω := nonneg_of_mul_nonneg_right hω hpos
    rw [abs_of_pos hpos] at h ⊢
    rw [abs_of_nonneg hω']
    exact abs_im_sub_shapeEdge_le_of_pos hpos hτ hc hω' hκ h0 hθ h

/-- **Approximate roots near an edge without a small gap.** If `σ` is not small, the cubic term of the
model equation is an error term, and `Im θ` is close to `√(c |ω| / |σ|)`. The sign of `τ` is arbitrary. -/
@[blueprint "thm:model-comparison-sqrt"
  (title := /-- Approximate roots near an edge without a small gap -/)
  (statement := /-- Let $\sigma\ne0$, $\tau\in\mathbb R$, $c,\kappa>0$, $\sigma\omega\ge0$, $\operatorname{Im}\theta\ge\kappa|\theta|$ and $|\theta^2(\sigma+\tau\theta)+c\omega|\le\varepsilon|\theta|^2(|\sigma|+|\theta|)$. Then \[\bigl|\operatorname{Im}\theta-\sqrt{c|\omega|/|\sigma|}\bigr|\le\frac{\varepsilon(|\sigma|+|\theta|)+|\tau||\theta|}{\kappa|\sigma|}|\theta|.\] -/)
  (proof := /-- With $b=\sqrt{c\omega/\sigma}$, $|\sigma||\theta-ib||\theta+ib|=|\sigma\theta^2+c\omega|\le\varepsilon|\theta|^2(|\sigma|+|\theta|)+|\tau||\theta|^3$ and $|\theta+ib|\ge\operatorname{Im}\theta\ge\kappa|\theta|$. -/)
  (latexEnv := "theorem")]
theorem abs_im_sub_sqrt_le (hσ : σ ≠ 0) (hc : 0 < c) (hω : 0 ≤ σ * ω) (hκ : 0 < κ)
    (hθ : κ * ‖θ‖ ≤ θ.im)
    (h : ‖θ ^ 2 * (σ + τ * θ) + c * ω‖ ≤ ε * (‖θ‖ ^ 2 * (|σ| + ‖θ‖))) :
    |θ.im - √(c * |ω| / |σ|)| ≤ (ε * (|σ| + ‖θ‖) + |τ| * ‖θ‖) / (κ * |σ|) * ‖θ‖ := by
  rcases eq_or_ne θ 0 with rfl | h0
  · have hω0 : ω = 0 := by
      have h' : ‖(c : ℂ) * ω‖ ≤ 0 := by simpa using h
      simpa [hc.ne'] using norm_le_zero_iff.1 h'
    simp [hω0]
  have hn : 0 < ‖θ‖ := norm_pos_iff.2 h0
  have hσ' := abs_pos.2 hσ
  have hb : σ * √(c * |ω| / |σ|) ^ 2 = c * ω := by
    have h₀ : 0 ≤ ω / σ := by
      rw [← mul_div_mul_left ω σ hσ]
      exact div_nonneg hω (mul_self_nonneg σ)
    rw [Real.sq_sqrt (by positivity), mul_div_assoc, ← abs_div, abs_of_nonneg h₀]
    field_simp
  set b := √(c * |ω| / |σ|)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have h₁ : |θ.im - b| ≤ ‖θ - b * I‖ := by simpa using abs_im_le_norm (θ - b * I)
  have h₂ : κ * ‖θ‖ ≤ ‖θ + b * I‖ := by
    refine hθ.trans (le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _)))
    simp [hb0]
  have h₃ : |σ| * (‖θ - b * I‖ * ‖θ + b * I‖) ≤
      ε * (‖θ‖ ^ 2 * (|σ| + ‖θ‖)) + |τ| * ‖θ‖ ^ 3 := by
    have hb' : (σ : ℂ) * b ^ 2 = c * ω := by exact_mod_cast hb
    have e : (σ : ℂ) * ((θ - b * I) * (θ + b * I)) =
        (θ ^ 2 * (σ + τ * θ) + c * ω) - τ * θ ^ 3 := by
      linear_combination hb' - (σ : ℂ) * b ^ 2 * I_sq
    have e' : |σ| * (‖θ - b * I‖ * ‖θ + b * I‖) = ‖(σ : ℂ) * ((θ - b * I) * (θ + b * I))‖ := by
      rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
    rw [e', e]
    refine (norm_sub_le _ _).trans (add_le_add h (le_of_eq ?_))
    rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
  refine h₁.trans (le_of_mul_le_mul_right ?_ (show 0 < |σ| * (κ * ‖θ‖) by positivity))
  calc ‖θ - b * I‖ * (|σ| * (κ * ‖θ‖)) = |σ| * (‖θ - b * I‖ * (κ * ‖θ‖)) := by ring
    _ ≤ |σ| * (‖θ - b * I‖ * ‖θ + b * I‖) := by gcongr
    _ ≤ _ := h₃
    _ = _ := by field_simp

/-! ### Minima and cusps -/

/-- Comparison of an approximate root with a root of a cubic without quadratic term. -/
@[blueprint "lem:model-comparison-minimum"
  (title := /-- Approximate roots of a cubic without quadratic term -/)
  (statement := /-- Let $\tau,\kappa,R>0$ and $b\ge0$, and let $\tau T^3+\tau pT+q=\tau(T-a-ib)(T-a+ib)(T-r)$ with real $a,p,q,r$. If $\operatorname{Im}T\ge\kappa R$ and $|\tau T^3+\tau pT+q|\le\varepsilon R^3$, then $|\operatorname{Im}T-b|\le\frac\varepsilon{\kappa^2\tau}R$. -/)
  (proof := /-- \cref{lem:cubic-root-quotient} and $|T-r|\ge\operatorname{Im}T\ge\kappa R$. -/)
  (latexEnv := "lemma")]
private theorem abs_im_sub_le_of_roots {T P : ℂ} {a b r R : ℝ} (hτ : 0 < τ) (hκ : 0 < κ)
    (hR : 0 < R) (hb : 0 ≤ b) (hP : τ * ((T - (a + b * I)) * (T - (a - b * I)) * (T - r)) = P)
    (hT : κ * R ≤ T.im) (h : ‖P‖ ≤ ε * R ^ 3) : |T.im - b| ≤ ε / (κ ^ 2 * τ) * R := by
  have h₁ : |T.im - b| ≤ ‖T - (a + b * I)‖ := by simpa using abs_im_le_norm (T - (a + b * I))
  have h₂ : κ * R ≤ ‖T - r‖ :=
    hT.trans ((le_abs_self _).trans (by simpa using abs_im_le_norm (T - r)))
  have hq := norm_sub_mul_le (θ := T) (τ := τ) (a := a) r hb
  rw [hP, abs_of_pos hτ] at hq
  refine h₁.trans (le_of_mul_le_mul_right ?_ (show 0 < τ * (κ * R * (κ * R)) by positivity))
  calc _ ≤ ‖T - (a + b * I)‖ * (τ * (T.im * ‖T - r‖)) := by
        gcongr
        exact (by positivity : 0 ≤ κ * R).trans hT
    _ ≤ ε * R ^ 3 := hq.trans h
    _ = _ := by field_simp

/-- **Approximate roots near a small minimum.** Let `T` solve the model equation
`τ T (T² + α²) = -c ω` up to an error `ε R³`, and let `Im T ≥ κ R`. Then `Im T - α` is given by the shape
function of a minimum up to an error of order `ε R`. The number `r = α / h` is the width parameter in
the statement of the shape theorem, and `h` is the amplitude. -/
@[blueprint "thm:model-comparison-minimum"
  (title := /-- Approximate roots near a small minimum -/)
  (statement := /-- Let $\alpha,\tau,c,\kappa,R>0$, $\omega\in\mathbb R$, $\operatorname{Im}T\ge\kappa R$ and $|\tau T(T^2+\alpha^2)+c\omega|\le\varepsilon R^3$. Put $h=\bigl(\frac{3\sqrt3}2\frac c\tau\bigr)^{1/3}$ and $r=\alpha/h$. With $\Psi_{\min}$ as in \cref{def:shape-min}, \[\bigl|\operatorname{Im}T-\alpha-h\,r\Psi_{\min}(\omega/r^3)\bigr|\le\frac\varepsilon{\kappa^2\tau}R.\] -/)
  (proof := /-- Let $\omega/r^3=\sinh t$, $S=\sinh(t/3)$ and $C=\cosh(t/3)$. The roots of the model equation are $\alpha\bigl(\frac S{\sqrt3}\pm iC\bigr)$ and $-\frac{2\alpha S}{\sqrt3}$, as one sees with \cref{lem:cubic-conjugate-roots}, $C^2=1+S^2$, $\sinh t=4S^3+3S$ and $h^3=\frac{3\sqrt3}2\frac c\tau$, \cref{lem:cubic-real-cbrt}. By \cref{prop:shape-min-sinh}, $\alpha C=\alpha+\alpha\Psi_{\min}(\omega/r^3)$. Use \cref{lem:model-comparison-minimum}. -/)
  (latexEnv := "theorem")]
private theorem abs_im_sub_shapeMin_le {T : ℂ} {R : ℝ} (hα : 0 < α) (hτ : 0 < τ) (hc : 0 < c)
    (hκ : 0 < κ) (hR : 0 < R) (hT : κ * R ≤ T.im)
    (h : ‖τ * T * (T ^ 2 + α ^ 2) + c * ω‖ ≤ ε * R ^ 3) :
    |T.im - α - (3 * √3 / 2 * (c / τ)) ^ (1 / 3 : ℝ) * (α / (3 * √3 / 2 * (c / τ)) ^ (1 / 3 : ℝ) *
      shapeMin (ω / (α / (3 * √3 / 2 * (c / τ)) ^ (1 / 3 : ℝ)) ^ 3))| ≤ ε / (κ ^ 2 * τ) * R := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hh : 0 < (3 * √3 / 2 * (c / τ)) ^ (1 / 3 : ℝ) := by positivity
  have hh3 : ((3 * √3 / 2 * (c / τ)) ^ (1 / 3 : ℝ)) ^ 3 = 3 * √3 / 2 * (c / τ) :=
    rpow_third_pow (by positivity)
  set k := (3 * √3 / 2 * (c / τ)) ^ (1 / 3 : ℝ)
  obtain ⟨t, ht⟩ : ∃ t, ω / (α / k) ^ 3 = Real.sinh t := ⟨_, (Real.sinh_arsinh _).symm⟩
  have hω : c * ω = 2 * √3 / 9 * τ * α ^ 3 * Real.sinh t := by
    rw [div_eq_iff (by positivity), div_pow, hh3] at ht
    rw [ht]
    field_simp
    linear_combination -3 * Real.sinh t * h3
  have h₂ := Real.sinh_three_mul (t / 3)
  rw [show 3 * (t / 3) = t by ring] at h₂
  have h₃ := Real.cosh_sq (t / 3)
  rw [ht, shapeMin_sinh, ← mul_assoc, mul_div_cancel₀ _ hh.ne', sub_sub,
    show α + α * (Real.cosh (t / 3) - 1) = α * Real.cosh (t / 3) by ring]
  have hC := Real.cosh_pos (t / 3)
  set S := Real.sinh (t / 3)
  set C := Real.cosh (t / 3)
  refine abs_im_sub_le_of_roots (a := α * (√3 / 3 * S)) (r := -(2 * (α * (√3 / 3 * S)))) hτ hκ hR
    (by positivity) (mul_roots_eq (σ := 0) (p := α ^ 2) (q := c * ω) (by ring) ?_ ?_ T) hT ?_
  · linear_combination α ^ 2 * h₃ - α ^ 2 * S ^ 2 / 3 * h3
  · rw [hω, h₂]
    linear_combination -2 * τ * α ^ 3 * √3 / 3 * S * h₃ - 2 * τ * α ^ 3 * √3 / 27 * S ^ 3 * h3
  · refine le_of_eq_of_le (congrArg _ ?_) h
    push_cast
    ring

/-- **Approximate roots at a cusp.** This is the limit `α → 0` of `abs_im_sub_shapeMin_le`. Let `T` solve
`τ T³ = -c ω` up to an error `ε R³`, and let `Im T ≥ κ R`. Then `Im T` is a multiple of `|ω| ^ (1 / 3)` up
to an error of order `ε R`. -/
@[blueprint "thm:model-comparison-cusp"
  (title := /-- Approximate roots at a cusp -/)
  (statement := /-- Let $\tau,c,\kappa,R>0$, $\omega\in\mathbb R$, $\operatorname{Im}T\ge\kappa R$ and $|\tau T^3+c\omega|\le\varepsilon R^3$. With $h=\bigl(\frac{3\sqrt3}2\frac c\tau\bigr)^{1/3}$, $\bigl|\operatorname{Im}T-h\,2^{-2/3}|\omega|^{1/3}\bigr|\le\frac\varepsilon{\kappa^2\tau}R$. -/)
  (proof := /-- Let $u\in\mathbb R$ with $u^3=\frac{c\omega}\tau$. The roots of $\tau T^3+c\omega$ are $u\,\frac{1\pm i\sqrt3}2$ and $-u$, \cref{lem:cubic-conjugate-roots}, and $\frac{\sqrt3}2|u|=h\,2^{-2/3}|\omega|^{1/3}$, as one sees by taking cubes, \cref{lem:cubic-real-cbrt}. Use \cref{lem:model-comparison-minimum}. -/)
  (latexEnv := "theorem")]
private theorem abs_im_sub_cusp_le {T : ℂ} {R : ℝ} (hτ : 0 < τ) (hc : 0 < c) (hκ : 0 < κ)
    (hR : 0 < R) (hT : κ * R ≤ T.im) (h : ‖τ * T ^ 3 + c * ω‖ ≤ ε * R ^ 3) :
    |T.im - (3 * √3 / 2 * (c / τ)) ^ (1 / 3 : ℝ) *
      (2 ^ (-(2 / 3) : ℝ) * |ω| ^ (1 / 3 : ℝ))| ≤ ε / (κ ^ 2 * τ) * R := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb0 : 0 ≤ (3 * √3 / 2 * (c / τ)) ^ (1 / 3 : ℝ) *
    (2 ^ (-(2 / 3) : ℝ) * |ω| ^ (1 / 3 : ℝ)) := by positivity
  have hb3 : ((3 * √3 / 2 * (c / τ)) ^ (1 / 3 : ℝ) *
      (2 ^ (-(2 / 3) : ℝ) * |ω| ^ (1 / 3 : ℝ))) ^ 3 = 3 * √3 / 8 * (c / τ) * |ω| := by
    have h2 : ((2 : ℝ) ^ (-(2 / 3) : ℝ)) ^ 3 = 1 / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num [Real.rpow_neg]
    rw [mul_pow, mul_pow, h2, rpow_third_pow (by positivity), rpow_third_pow (abs_nonneg ω)]
    ring
  set b := (3 * √3 / 2 * (c / τ)) ^ (1 / 3 : ℝ) * (2 ^ (-(2 / 3) : ℝ) * |ω| ^ (1 / 3 : ℝ))
  -- `s` is the sign of `ω`, and `a` is the real part of the root
  obtain ⟨s, hs, hsω⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ s * |ω| = ω := by
    rcases le_total 0 ω with h | h
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩
  have hω : c * ω = 8 * √3 / 9 * τ * (s * b ^ 3) := by
    rw [hb3]
    nth_rw 1 [← hsω]
    field_simp
    linear_combination -3 * s * |ω| * h3
  refine abs_im_sub_le_of_roots (a := √3 / 3 * (s * b)) (r := -(2 * (√3 / 3 * (s * b)))) hτ hκ hR
    hb0 (mul_roots_eq (σ := 0) (p := 0) (q := c * ω) (by ring) ?_ ?_ T) hT ?_
  · linear_combination -s ^ 2 * b ^ 2 / 3 * h3 - b ^ 2 * hs
  · rw [hω]
    linear_combination -2 * τ * √3 / 27 * s ^ 3 * b ^ 3 * h3 - 2 * τ * √3 / 9 * s * b ^ 3 * hs
  · refine le_of_eq_of_le (congrArg _ ?_) h
    push_cast
    ring

/-- The shape function of a small minimum of size `r`. For `r > 0` it is `r * shapeMin (ω / r ^ 3)`, and
for `r = 0` it is the limit `2 ^ (-2 / 3) |ω| ^ (1 / 3)`, the shape of a cusp. It is meant for `0 ≤ r`. -/
@[blueprint "def:scaled-shape-min"
  (title := /-- The shape function of a minimum of a given size -/)
  (statement := /-- For $r>0$ let $\Psi_r(\omega)=r\Psi_{\min}(\omega/r^3)$, \cref{def:shape-min}, and let $\Psi_0(\omega)=2^{-2/3}|\omega|^{1/3}$. -/)]
noncomputable def scaledShapeMin (r ω : ℝ) : ℝ :=
  if r = 0 then 2 ^ (-(2 / 3) : ℝ) * |ω| ^ (1 / 3 : ℝ) else r * shapeMin (ω / r ^ 3)

/-- The shape function of a minimum of size `r` is non-negative and at least of the order of
`|ω| ^ (1 / 3)` for `|ω| ≥ r ^ 3`. -/
@[blueprint "lem:scaled-shape-min-lower"
  (title := /-- Size of the shape function of a minimum -/)
  (statement := /-- For $r\ge0$ and $\omega\in\mathbb R$, $\Psi_r(\omega)\ge0$ and $|\omega|^{1/3}\le r+675\,\Psi_r(\omega)$, \cref{def:scaled-shape-min}. -/)
  (proof := /-- Let $r>0$ and $y=\omega/r^3$. For $|y|\le1$ the left side is at most $r$. For $|y|\ge1$ it is $r|y|^{1/3}\le675\,r\Psi_{\min}(y)$ by \cref{lem:shape-min-lower,lem:cubic-real-cbrt}. -/)
  (latexEnv := "lemma")]
theorem scaledShapeMin_nonneg_and_le {r : ℝ} (hr : 0 ≤ r) (ω : ℝ) :
    0 ≤ scaledShapeMin r ω ∧ |ω| ^ (1 / 3 : ℝ) ≤ r + 675 * scaledShapeMin r ω := by
  rw [scaledShapeMin]
  split_ifs with h0
  · have h₁ : (1 : ℝ) / 2 ≤ 2 ^ (-(2 / 3) : ℝ) := by
      rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℝ) by norm_num [Real.rpow_neg]]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h₂ : 0 ≤ |ω| ^ (1 / 3 : ℝ) := by positivity
    exact ⟨by positivity, by nlinarith⟩
  have hr0 : 0 < r := lt_of_le_of_ne hr (Ne.symm h0)
  have hM := shapeMin_nonneg (ω / r ^ 3)
  refine ⟨by positivity, ?_⟩
  have e : |ω| ^ (1 / 3 : ℝ) = r * |ω / r ^ 3| ^ (1 / 3 : ℝ) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) three_ne_zero).1 ?_
    rw [mul_pow, rpow_third_pow (abs_nonneg _), rpow_third_pow (abs_nonneg _), abs_div,
      abs_of_pos (show 0 < r ^ 3 by positivity)]
    field_simp
  rw [e]
  rcases le_total |ω / r ^ 3| 1 with h | h
  · have := Real.rpow_le_one (abs_nonneg _) h (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have : 0 ≤ r * shapeMin (ω / r ^ 3) := by positivity
    nlinarith
  · have h₁ : |ω / r ^ 3| ^ (1 / 3 : ℝ) ≤ (ω / r ^ 3) ^ 2 := by
      calc _ ≤ |ω / r ^ 3| ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
        _ ≤ |ω / r ^ 3| ^ 2 := by rw [Real.rpow_one]; exact le_self_pow₀ h two_ne_zero
        _ = _ := sq_abs _
    have h₂ := le_shapeMin (ω / r ^ 3)
    rw [min_eq_right h₁] at h₂
    linarith [mul_le_mul_of_nonneg_left h₂ hr]

/-- **Approximate roots near a small minimum or at a cusp.** This combines `abs_im_sub_shapeMin_le`
and `abs_im_sub_cusp_le`. -/
@[blueprint "cor:model-comparison-scaled-minimum"
  (title := /-- Approximate roots near a small minimum or a cusp -/)
  (statement := /-- Let $\alpha\ge0$, $\tau,c,\kappa,R>0$, $\omega\in\mathbb R$, $\operatorname{Im}T\ge\kappa R$ and $|\tau T(T^2+\alpha^2)+c\omega|\le\varepsilon R^3$. With $h=\bigl(\frac{3\sqrt3}2\frac c\tau\bigr)^{1/3}$ and the function of \cref{def:scaled-shape-min}, $|\operatorname{Im}T-\alpha-h\Psi_{\alpha/h}(\omega)|\le\frac\varepsilon{\kappa^2\tau}R$. -/)
  (proof := /-- \cref{thm:model-comparison-minimum} for $\alpha>0$ and \cref{thm:model-comparison-cusp} for $\alpha=0$. -/)
  (latexEnv := "corollary")]
theorem abs_im_sub_scaledShapeMin_le {T : ℂ} {R : ℝ} (hα : 0 ≤ α) (hτ : 0 < τ) (hc : 0 < c)
    (hκ : 0 < κ) (hR : 0 < R) (hT : κ * R ≤ T.im)
    (h : ‖τ * T * (T ^ 2 + α ^ 2) + c * ω‖ ≤ ε * R ^ 3) :
    |T.im - α - (3 * √3 / 2 * (c / τ)) ^ (1 / 3 : ℝ) *
      scaledShapeMin (α / (3 * √3 / 2 * (c / τ)) ^ (1 / 3 : ℝ)) ω| ≤ ε / (κ ^ 2 * τ) * R := by
  rcases hα.eq_or_lt with rfl | hα
  · rw [zero_div, sub_zero, scaledShapeMin, ite_eq_left rfl]
    refine abs_im_sub_cusp_le hτ hc hκ hR hT (le_of_eq_of_le (congrArg _ ?_) h)
    push_cast
    ring
  · rw [scaledShapeMin, ite_eq_right (by positivity)]
    exact abs_im_sub_shapeMin_le hα hτ hc hκ hR hT h

/-! ### Change of the gap length -/

/-- The two error terms of `ShapeAsymptotics` in terms of the square of the shape function. -/
@[blueprint "lem:shape-edge-error-square"
  (title := /-- Error terms and the square of the shape function -/)
  (statement := /-- For $x\ge0$, $\min(x^{3/2},x^{1/3})\le361\,\Psi_{\mathrm{edge}}(x)^2$ and $|\Psi_{\mathrm{edge}}(x)-\frac13x^{1/2}|\le2166\,\Psi_{\mathrm{edge}}(x)^2$, \cref{def:shape-edge}. -/)
  (proof := /-- By \cref{lem:shape-edge-lower,lem:shape-edge-nonneg}, $361\Psi_{\mathrm{edge}}(x)^2\ge\min(x,x^{2/3})$. This is at least $\min(x^{3/2},x^{1/3})$. For $x\le1$ the second bound is \cref{prop:shape-edge-origin}, and for $x\ge1$ the difference is at most $x^{1/2}\le x^{2/3}$ by \cref{lem:shape-edge-upper}. -/)
  (latexEnv := "lemma")]
private theorem error_le_shapeEdge_sq {x : ℝ} (hx : 0 ≤ x) :
    min (x ^ (3 / 2 : ℝ)) (x ^ (1 / 3 : ℝ)) ≤ 361 * shapeEdge x ^ 2 ∧
      |shapeEdge x - x ^ (1 / 2 : ℝ) / 3| ≤ 2166 * shapeEdge x ^ 2 := by
  have hE := shapeEdge_nonneg hx
  have hl := le_shapeEdge hx
  have hu := shapeEdge_le hx
  have h₀ : (min (x ^ (1 / 2 : ℝ)) (x ^ (1 / 3 : ℝ))) ^ 2 ≤ 361 * shapeEdge x ^ 2 := by
    calc _ ≤ (19 * shapeEdge x) ^ 2 := by gcongr
      _ = _ := by ring
  rcases le_total x 1 with hx1 | hx1
  · have h₁ : min (x ^ (1 / 2 : ℝ)) (x ^ (1 / 3 : ℝ)) = x ^ (1 / 2 : ℝ) :=
      min_eq_left (Real.rpow_le_rpow_of_exponent_ge' hx hx1 (by norm_num) (by norm_num))
    rw [h₁, rpow_half_pow hx] at h₀
    have h₂ : x ^ (3 / 2 : ℝ) ≤ x := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' hx hx1 zero_le_one
        (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    exact ⟨(min_le_left _ _).trans (h₂.trans h₀),
      (abs_shapeEdge_sub_sqrt_le hx).trans (by linarith)⟩
  · have h₁ : min (x ^ (1 / 2 : ℝ)) (x ^ (1 / 3 : ℝ)) = x ^ (1 / 3 : ℝ) :=
      min_eq_right (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
    have h₂ : x ^ (1 / 2 : ℝ) ≤ (x ^ (1 / 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_mul_natCast hx]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have h₃ : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
    rw [h₁] at h₀
    refine ⟨(min_le_right _ _).trans (le_trans ?_ h₀),
      le_trans (abs_le.2 ⟨by linarith, ?_⟩) (h₂.trans (by linarith [sq_nonneg (shapeEdge x)]))⟩
    · exact le_self_pow₀ (Real.one_le_rpow hx1 (by norm_num)) two_ne_zero
    · linarith [hu.trans (min_le_left _ _)]

/-- **Change of the gap length.** If `d` is close to `Δ`, then the shape functions of an edge for the gap
lengths `d` and `Δ` are proportional up to an error of the size of their square. The factor
`(Δ / d) ^ (1 / 6)` is close to `1`. -/
@[blueprint "thm:shape-edge-change-gap"
  (title := /-- Change of the gap length -/)
  (statement := /-- Let $\Delta>0$, $\omega\ge0$, $|d-\Delta|\le D\Delta^{4/3}$ and $D\Delta^{1/3}\le\frac14$. Put $\Psi_\Delta=\Delta^{1/3}\Psi_{\mathrm{edge}}(\omega/\Delta)$, \cref{def:shape-edge}. Then $d>0$, $\frac12\le(\Delta/d)^{1/6}\le2$ and $|\Psi_d-(\Delta/d)^{1/6}\Psi_\Delta|\le10^6D\Psi_\Delta^2$. -/)
  (proof := /-- Let $\Delta/d=1+\varepsilon$, so that $|\varepsilon|\le\frac43D\Delta^{1/3}\le\frac12$. By \cref{prop:shape-edge-dilation}, $\Psi_{\mathrm{edge}}(\omega/d)$ differs from $\sqrt{1+\varepsilon}\,\Psi_{\mathrm{edge}}(\omega/\Delta)$ by at most $1000|\varepsilon|\min(x^{3/2},x^{1/3})$ with $x=\omega/\Delta$. Use \cref{lem:shape-edge-error-square} and $d^{1/3}\sqrt{\Delta/d}=(\Delta/d)^{1/6}\Delta^{1/3}$, which follows from \cref{lem:cubic-real-cbrt}. -/)
  (latexEnv := "theorem")]
theorem abs_shapeEdge_sub_of_gap_le {d Δ D : ℝ} (hΔ : 0 < Δ) (hω : 0 ≤ ω)
    (hd : |d - Δ| ≤ D * Δ ^ (4 / 3 : ℝ)) (hD : D * Δ ^ (1 / 3 : ℝ) ≤ 1 / 4) :
    0 < d ∧ (1 / 2 ≤ (Δ / d) ^ (1 / 6 : ℝ) ∧ (Δ / d) ^ (1 / 6 : ℝ) ≤ 2) ∧
      |d ^ (1 / 3 : ℝ) * shapeEdge (ω / d) -
          (Δ / d) ^ (1 / 6 : ℝ) * (Δ ^ (1 / 3 : ℝ) * shapeEdge (ω / Δ))| ≤
        10 ^ 6 * D * (Δ ^ (1 / 3 : ℝ) * shapeEdge (ω / Δ)) ^ 2 := by
  have h43 : Δ ^ (4 / 3 : ℝ) = Δ * Δ ^ (1 / 3 : ℝ) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add hΔ, Real.rpow_one]
  rw [h43] at hd
  have hu : 0 < Δ ^ (1 / 3 : ℝ) := by positivity
  set u := Δ ^ (1 / 3 : ℝ) with hu_def
  have hDu : D * (Δ * u) ≤ Δ / 4 := by nlinarith
  obtain ⟨h₁, h₂⟩ := abs_le.1 hd
  have hd0 : 0 < d := by linarith
  have hq1 : 1 / 2 ≤ Δ / d := by rw [le_div_iff₀ hd0]; linarith
  have hq2 : Δ / d ≤ 2 := by rw [div_le_iff₀ hd0]; linarith
  have hε : |Δ / d - 1| ≤ 4 / 3 * (D * u) := by
    rw [show Δ / d - 1 = -(d - Δ) / d by field_simp; ring, abs_div, abs_neg, abs_of_pos hd0,
      div_le_iff₀ hd0]
    have : 0 ≤ D * u := by
      by_contra! h
      nlinarith [abs_nonneg (d - Δ)]
    nlinarith
  refine ⟨hd0, ⟨?_, ?_⟩, ?_⟩
  · calc (1 / 2 : ℝ) = (1 / 2) ^ (1 : ℝ) := by simp
      _ ≤ (1 / 2) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ ≤ _ := by gcongr
  · calc (Δ / d) ^ (1 / 6 : ℝ) ≤ 2 ^ (1 / 6 : ℝ) := by gcongr
      _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := by simp
  have hx : 0 ≤ ω / Δ := by positivity
  have hdil := abs_shapeEdge_dilation_sub_le hx (hε.trans (by linarith))
  rw [add_sub_cancel, show Δ / d * (ω / Δ) = ω / d by field_simp] at hdil
  have hfac : d ^ (1 / 3 : ℝ) * √(Δ / d) = (Δ / d) ^ (1 / 6 : ℝ) * u := by
    have : u = d ^ (1 / 3 : ℝ) * (Δ / d) ^ (1 / 3 : ℝ) := by
      rw [← Real.mul_rpow hd0.le (by positivity), mul_div_cancel₀ _ hd0.ne']
    rw [this, Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 1 / 6 + 1 / 3 by norm_num,
      Real.rpow_add (by positivity)]
    ring
  have hd2 : d ^ (1 / 3 : ℝ) ≤ 2 * u := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    rw [mul_pow, rpow_third_pow hd0.le, rpow_third_pow hΔ.le]
    linarith
  have hD0 : 0 ≤ D * u := by linarith [(abs_nonneg _).trans hε]
  calc _ = d ^ (1 / 3 : ℝ) * |shapeEdge (ω / d) - √(Δ / d) * shapeEdge (ω / Δ)| := by
        rw [← mul_assoc, ← hfac, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    _ ≤ 2 * u * (1000 * (4 / 3 * (D * u)) * (361 * shapeEdge (ω / Δ) ^ 2)) := by
        gcongr
        refine hdil.trans ?_
        gcongr
        exact (error_le_shapeEdge_sq hx).1
    _ ≤ _ := by
        have : 0 ≤ D * u * (u * shapeEdge (ω / Δ) ^ 2) := by positivity
        linarith

/-- **The square root and the shape function of an edge.** For a gap length `Δ` that is not small, the
shape function of an edge describes a square root behaviour with an error of the size of its square, for
all `ω ≥ 0`. -/
@[blueprint "thm:shape-edge-sqrt"
  (title := /-- The square root and the shape function of an edge -/)
  (statement := /-- Let $\Delta>0$, $k,\omega\ge0$ and $\Psi=\Delta^{1/3}\Psi_{\mathrm{edge}}(\omega/\Delta)$, \cref{def:shape-edge}. Then $|\sqrt{k\omega}-3\sqrt k\,\Delta^{1/6}\Psi|\le7000\sqrt k\,\Delta^{-1/6}\Psi^2$. -/)
  (proof := /-- With $x=\omega/\Delta$ the left side is $3\sqrt{k\Delta}\,|\frac13x^{1/2}-\Psi_{\mathrm{edge}}(x)|$. Use \cref{lem:shape-edge-error-square}. -/)
  (latexEnv := "theorem")]
theorem abs_sqrt_sub_shapeEdge_le {k Δ : ℝ} (hΔ : 0 < Δ) (hk : 0 ≤ k) (hω : 0 ≤ ω) :
    |√(k * ω) - 3 * √k * Δ ^ (1 / 6 : ℝ) * (Δ ^ (1 / 3 : ℝ) * shapeEdge (ω / Δ))| ≤
      7000 * √k * (Δ ^ (1 / 6 : ℝ))⁻¹ * (Δ ^ (1 / 3 : ℝ) * shapeEdge (ω / Δ)) ^ 2 := by
  have hx : 0 ≤ ω / Δ := by positivity
  have h₁ : Δ ^ (1 / 3 : ℝ) = Δ ^ (1 / 6 : ℝ) * Δ ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hΔ]; norm_num
  have h₂ : √(k * ω) = √k * ((Δ ^ (1 / 6 : ℝ)) ^ 3 * (ω / Δ) ^ (1 / 2 : ℝ)) := by
    rw [Real.sqrt_mul hk, ← Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hΔ.le,
      show (1 / 6 : ℝ) * (3 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hΔ.le,
      mul_div_cancel₀ _ hΔ.ne']
  have hv : 0 < Δ ^ (1 / 6 : ℝ) := by positivity
  rw [h₁, h₂]
  set v := Δ ^ (1 / 6 : ℝ)
  set E := shapeEdge (ω / Δ)
  calc _ = 3 * √k * v ^ 3 * |E - (ω / Δ) ^ (1 / 2 : ℝ) / 3| := by
        rw [← abs_of_nonneg (show 0 ≤ 3 * √k * v ^ 3 by positivity), ← abs_mul, abs_sub_comm]
        congr 1
        ring
    _ ≤ 3 * √k * v ^ 3 * (2166 * E ^ 2) := by gcongr; exact (error_le_shapeEdge_sq hx).2
    _ ≤ 7000 * √k * v ^ 3 * E ^ 2 := by
        have : 0 ≤ √k * v ^ 3 * E ^ 2 := by positivity
        linarith
    _ = _ := by field_simp

end CubicEquation

end

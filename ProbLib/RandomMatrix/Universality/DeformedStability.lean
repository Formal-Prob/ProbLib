/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Stieltjes.RegularData
public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.QVE.Existence
public import ProbLib.RandomMatrix.Universality.DeformedEquation

import Architect
import Mathlib.Algebra.Order.Chebyshev
import ProbLib.QVE.Profile

/-!
# Stability of the deformed semicircle equation

For regular data `V` we study the equation `m = ⟨(V - z - t m)⁻¹⟩`, where `⟨·⟩` is the average over the
index. Two solutions up to a small error differ by a multiple of the error. No a priori bound for the
difference is needed, because the factor `1 - t ⟨M M_g⟩` is bounded below for all arguments in the upper
half-plane, by the identity `1 - Re ⟨a b⟩ = (1 - ⟨|a|²⟩) / 2 + (1 - ⟨|b|²⟩) / 2 + ⟨|a - conj b|²⟩ / 2`.

## Main definitions

* `RandomMatrix.deformedTransform`: the solution `m`, as a function of `z`.

## Main statements

* `RandomMatrix.deformedTransform_spec`, `RandomMatrix.eq_deformedTransform`: it is the only solution.
* `RandomMatrix.exists_deformed_stability`: stability, with constants depending only on the regularity
  of `V`, and a lower bound for the stability factor at the solution.

## Tags

deformed semicircle law, stability, quadratic vector equation
-/

@[expose] public section

open Matrix
open scoped ComplexConjugate

namespace RandomMatrix

variable {n : Type*} [Fintype n] {V : n → ℝ} {t : ℝ} {z m g : ℂ}

/-- A solution of the scalar equation solves a quadratic vector equation with a constant kernel. -/
@[blueprint "lem:deformed-qve"
  (title := /-- The scalar equation as a quadratic vector equation -/)
  (statement := /-- Let $t\ge0$, $\operatorname{Im}z>0$, $\operatorname{Im}m>0$ and $m=\frac1N\sum_aM_a(m)$, with $M$ from \cref{def:deformed-diagonal}. Then $M(m)$ solves the quadratic vector equation, \cref{def:qve-solution}, with variance matrix $s_{ab}=t/N$ and shift $-V$. -/)
  (proof := /-- This is \cref{prop:qve-finite}. The imaginary part is positive by \cref{lem:deformed-diagonal-im}. -/)
  (latexEnv := "lemma")]
private theorem isSolution_deformedDiag [Nonempty n] [MeasurableSpace n]
    [DiscreteMeasurableSpace n] (ht : 0 ≤ t) (hz : 0 < z.im) (hm : 0 < m.im)
    (h : (Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z m a = m) :
    QVE.IsSolution (Matrix.toKernel fun _ _ : n ↦ t / Fintype.card n) (fun a ↦ -V a) z
      (deformedDiag V t z m) := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have hb : 0 < z.im + t * m.im := by positivity
  refine (QVE.isSolution_toKernel_iff fun _ _ ↦ by positivity).2 ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [im_deformedDiag]
    refine mul_pos hb (pow_pos (norm_pos_iff.2 (inv_ne_zero fun h0 ↦ ?_)) 2)
    have := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.zero_im] at this
    linarith
  · rw [← Finset.mul_sum]
    nth_rw 1 [deformedDiag]
    rw [inv_inv]
    push_cast
    linear_combination (-(t : ℂ)) * h

/-- The Stieltjes transform of the deformed semicircle law, as a function of the spectral parameter: the
solution `m` of `m = ⟨(V - z - t m)⁻¹⟩` in the upper half-plane. It is the average of the solution of a
quadratic vector equation with a constant kernel. It is `0` if `z.im ≤ 0`. For `t < 0` the kernel is
zero. -/
@[blueprint "def:deformed-transform"
  (title := /-- Stieltjes transform of the deformed law -/)
  (statement := /-- For $V\in\mathbb R^N$, $t\ge0$ and $\operatorname{Im}z>0$ let $m(z)=\frac1N\sum_aM_a$, where $M$ is the solution, \cref{def:qve-the-solution}, of the quadratic vector equation with variance matrix $s_{ab}=t/N$, \cref{def:matrix-kernel}, and shift $-V$. -/)]
noncomputable def deformedTransform (V : n → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  let _ : MeasurableSpace n := ⊤
  (Fintype.card n : ℂ)⁻¹ *
    ∑ a, QVE.solution (Matrix.toKernel fun _ _ : n ↦ t / Fintype.card n) (fun a ↦ -V a) z a

/-- The transform of the deformed law solves the scalar equation. -/
@[blueprint "thm:deformed-solution-exists"
  (title := /-- Existence of the deformed law -/)
  (statement := /-- Let $V\in\mathbb R^N$, $N\ge1$, $t\ge0$ and $\operatorname{Im}z>0$. Then $m=m(z)$ from \cref{def:deformed-transform} satisfies $\operatorname{Im}m>0$ and $m=\frac1N\sum_aM_a(m)$, with $M$ from \cref{def:deformed-diagonal}. -/)
  (proof := /-- By \cref{thm:qve-solution-spec,prop:qve-finite} the quadratic vector equation $-1/M_a=z-V_a+\frac tN\sum_bM_b$ holds for the solution. Take the average. -/)
  (latexEnv := "theorem")]
theorem deformedTransform_spec [Nonempty n] (V : n → ℝ) (ht : 0 ≤ t) (hz : 0 < z.im) :
    0 < (deformedTransform V t z).im ∧ (Fintype.card n : ℂ)⁻¹ *
      ∑ a, deformedDiag V t z (deformedTransform V t z) a = deformedTransform V t z := by
  let : MeasurableSpace n := ⊤
  have : DiscreteMeasurableSpace n := ⟨fun _ ↦ trivial⟩
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have : ProbabilityTheory.IsFiniteKernel (Matrix.toKernel fun _ _ : n ↦ t / Fintype.card n) :=
    Matrix.isFiniteKernel_toKernel _
  have hM := QVE.isSolution_solution (Matrix.toKernel fun _ _ : n ↦ t / Fintype.card n)
    (Measurable.of_discrete (f := fun a ↦ -V a)) hz
  obtain ⟨h₁, h₂⟩ := (QVE.isSolution_toKernel_iff fun _ _ ↦ by positivity).1 hM
  set M := QVE.solution (Matrix.toKernel fun _ _ : n ↦ t / Fintype.card n) (fun a ↦ -V a) z
  have hm : deformedTransform V t z = (Fintype.card n : ℂ)⁻¹ * ∑ a, M a := rfl
  have h (a : n) : deformedDiag V t z (deformedTransform V t z) a = M a := by
    have := h₂ a
    rw [← Finset.mul_sum] at this
    rw [deformedDiag, inv_eq_iff_eq_inv, ← neg_inj, this, hm]
    push_cast
    ring
  refine ⟨?_, by simp only [h]; exact hm.symm⟩
  rw [hm, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum]
  have := Finset.sum_pos (fun a (_ : a ∈ Finset.univ) ↦ h₁ a) Finset.univ_nonempty
  positivity

/-- The scalar equation has only one solution in the upper half-plane. -/
@[blueprint "thm:deformed-solution-unique"
  (title := /-- Uniqueness of the deformed law -/)
  (statement := /-- Let $t\ge0$, $\operatorname{Im}z>0$, $\operatorname{Im}m>0$ and $m=\frac1N\sum_aM_a(m)$, with $M$ from \cref{def:deformed-diagonal}. Then $m=m(z)$ from \cref{def:deformed-transform}. -/)
  (proof := /-- By \cref{lem:deformed-qve}, $M(m)$ solves the quadratic vector equation. Solutions are unique, \cref{lem:qve-solution-eq}. -/)
  (latexEnv := "theorem")]
theorem eq_deformedTransform [Nonempty n] (ht : 0 ≤ t) (hz : 0 < z.im) (hm : 0 < m.im)
    (h : (Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z m a = m) :
    m = deformedTransform V t z := by
  let : MeasurableSpace n := ⊤
  have : DiscreteMeasurableSpace n := ⟨fun _ ↦ trivial⟩
  have : ProbabilityTheory.IsFiniteKernel (Matrix.toKernel fun _ _ : n ↦ t / Fintype.card n) :=
    Matrix.isFiniteKernel_toKernel _
  nth_rw 1 [← h]
  rw [(isSolution_deformedDiag ht hz hm h).eq_solution hz]
  rfl

/-- The equation is stable up to the factor `1 - t ⟨M M_g⟩`. -/
-- leanbrowse: supporting = difference of two approximate solutions
@[blueprint "lem:deformed-difference"
  (title := /-- Difference of two approximate solutions -/)
  (statement := /-- Let $M_a(\cdot)$ be as in \cref{def:deformed-diagonal} and let $\operatorname{Im}z+t\operatorname{Im}m$ and $\operatorname{Im}z+t\operatorname{Im}g$ be positive. With $p(w)=\frac1N\sum_aM_a(w)-w$, $\Big(1-\frac tN\sum_aM_a(m)M_a(g)\Big)(g-m)=p(m)-p(g)$. -/)
  (proof := /-- $M_a(g)-M_a(m)=t(g-m)M_a(m)M_a(g)$. -/)
  (latexEnv := "lemma")]
theorem one_sub_mul_sub_eq (hm : 0 < z.im + t * m.im) (hg : 0 < z.im + t * g.im) :
    (1 - t * ((Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z m a * deformedDiag V t z g a)) *
        (g - m) =
      ((Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z m a - m) -
        ((Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z g a - g) := by
  have h (a : n) : deformedDiag V t z g a = deformedDiag V t z m a +
      t * (g - m) * (deformedDiag V t z m a * deformedDiag V t z g a) := by
    linear_combination deformedDiag_sub_deformedDiag (V := V) hm hg a
  have h' : ∑ a, deformedDiag V t z g a = ∑ a, deformedDiag V t z m a +
      t * (g - m) * ∑ a, deformedDiag V t z m a * deformedDiag V t z g a := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ h a
  rw [h']
  ring

/-- Lower bound for the stability factor. -/
-- leanbrowse: supporting = lower bound for the stability factor
@[blueprint "lem:deformed-stability-factor"
  (title := /-- Lower bound for the stability factor -/)
  (statement := /-- Let $t\ge0$ and let $f,h\in\mathbb C^N$ have nonnegative imaginary parts. With $\langle\cdot\rangle$ the average over the index, $\operatorname{Re}(1-t\langle fh\rangle)\ge\frac12(1-t\langle|f|^2\rangle)+\frac12(1-t\langle|h|^2\rangle)+\frac t2\langle(\operatorname{Im}f)^2\rangle$. -/)
  (proof := /-- $|f-\bar h|^2=|f|^2+|h|^2-2\operatorname{Re}(fh)$ and $|f-\bar h|\ge\operatorname{Im}f+\operatorname{Im}h$. -/)
  (latexEnv := "lemma")]
theorem le_re_one_sub (ht : 0 ≤ t) [Nonempty n] {f h : n → ℂ} (hf : ∀ a, 0 ≤ (f a).im)
    (hh : ∀ a, 0 ≤ (h a).im) :
    (1 - t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖f a‖ ^ 2)) / 2 +
      (1 - t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖h a‖ ^ 2)) / 2 +
        t / 2 * ((Fintype.card n : ℝ)⁻¹ * ∑ a, (f a).im ^ 2) ≤
      (1 - t * ((Fintype.card n : ℂ)⁻¹ * ∑ a, f a * h a)).re := by
  have key (a : n) : (f a).im ^ 2 ≤ ‖f a‖ ^ 2 + ‖h a‖ ^ 2 - 2 * (f a * h a).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply, Complex.mul_re]
    nlinarith [sq_nonneg ((f a).re - (h a).re), mul_nonneg (hf a) (hh a), sq_nonneg (h a).im]
  have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ key a
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have he : (1 - t * ((Fintype.card n : ℂ)⁻¹ * ∑ a, f a * h a)).re =
      1 - t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, (f a * h a).re) := by
    rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
  rw [he]
  have := mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ t * (Fintype.card n : ℝ)⁻¹)
  linarith

/-- The spectral parameter `z + t g` of an approximate solution stays close to `z`. -/
@[blueprint "lem:deformed-shift"
  (title := /-- Size of the shift -/)
  (statement := /-- Let $0<\varepsilon\le1$, $\operatorname{Im}z>0$, $0\le t\le\varepsilon^2$, $t^2\le\varepsilon^2\operatorname{Im}z$ and $\operatorname{Im}g>0$. If $|\frac1N\sum_aM_a(g)-g|\le1$, then $t|g|\le3\varepsilon$. -/)
  (proof := /-- By \cref{lem:deformed-average-sq} and the Cauchy--Schwarz inequality, $t|\frac1N\sum_aM_a(g)|^2\le1+t/\operatorname{Im}z$. -/)
  (latexEnv := "lemma")]
private theorem norm_mul_le_of_error [Nonempty n] {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hz : 0 < z.im) (ht : 0 ≤ t) (ht₁ : t ≤ ε ^ 2) (ht₂ : t ^ 2 ≤ ε ^ 2 * z.im) (hg : 0 < g.im)
    (hp : ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z g a - g‖ ≤ 1) : t * ‖g‖ ≤ 3 * ε := by
  set S := (Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z g a
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have h₁ : ‖S‖ ^ 2 ≤ (Fintype.card n : ℝ)⁻¹ * ∑ a, ‖deformedDiag V t z g a‖ ^ 2 := by
    have h₂ := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sum_le Finset.univ (deformedDiag V t z g)) 2
    have h₃ := h₂.trans (sq_sum_le_card_mul_sum_sq (s := Finset.univ))
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    calc _ ≤ (Fintype.card n : ℝ)⁻¹ ^ 2 * (Fintype.card n * ∑ a, ‖deformedDiag V t z g a‖ ^ 2) := by
          gcongr
          simpa using h₃
      _ = _ := by field_simp
  have hb : 0 < z.im + t * g.im := by positivity
  have h₄ : t * ‖S‖ ^ 2 ≤ 1 + t / z.im := by
    refine (mul_le_mul_of_nonneg_left h₁ ht).trans
      ((mul_average_norm_sq_le hz ht hg).trans (add_le_add ?_ ?_))
    · rw [div_le_one hb]; linarith
    · exact div_le_div₀ ht (mul_le_of_le_one_right ht hp) hz (by linarith [mul_nonneg ht hg.le])
  have h₅ : (t * ‖S‖) ^ 2 ≤ (2 * ε) ^ 2 := by
    calc (t * ‖S‖) ^ 2 = t * (t * ‖S‖ ^ 2) := by ring
      _ ≤ t * (1 + t / z.im) := by gcongr
      _ = t + t ^ 2 / z.im := by ring
      _ ≤ ε ^ 2 + ε ^ 2 := add_le_add ht₁ ((div_le_iff₀ hz).2 ht₂)
      _ ≤ _ := by nlinarith
  have h₆ := (sq_le_sq₀ (by positivity) (by positivity)).1 h₅
  have h₇ : ‖g‖ ≤ ‖S‖ + 1 := by
    calc ‖g‖ = ‖S - (S - g)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (by gcongr)
  calc t * ‖g‖ ≤ t * ‖S‖ + t := by nlinarith
    _ ≤ _ := by nlinarith

/-- For an approximate solution `g`, the point `z + t g` lies in the window of regularity. -/
@[blueprint "lem:deformed-window"
  (title := /-- The shifted point stays in the window -/)
  (statement := /-- In the situation of \cref{lem:deformed-shift} let $16\varepsilon\le c_0$, $\operatorname{Im}z\le\varepsilon^2$ and $|\operatorname{Re}z-E_0|\le\varepsilon^2$. Then $|\operatorname{Re}(z+tg)-E_0|\le c_0/4$ and $\operatorname{Im}(z+tg)\le c_0/4$. -/)
  (proof := /-- \cref{lem:deformed-shift}. -/)
  (latexEnv := "lemma")]
private theorem window_of_error [Nonempty n] {ε c₀ E₀ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hε₀ : 16 * ε ≤ c₀) (hz : 0 < z.im) (hz' : z.im ≤ ε ^ 2) (hE : |z.re - E₀| ≤ ε ^ 2)
    (ht : 0 ≤ t) (ht₁ : t ≤ ε ^ 2) (ht₂ : t ^ 2 ≤ ε ^ 2 * z.im) (hg : 0 < g.im)
    (hp : ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z g a - g‖ ≤ 1) :
    |z.re + t * g.re - E₀| ≤ c₀ / 4 ∧ z.im + t * g.im ≤ c₀ / 4 := by
  have h := norm_mul_le_of_error hε hε₁ hz ht ht₁ ht₂ hg hp
  have h₁ : t * |g.re| ≤ 3 * ε := (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm g) ht).trans h
  have h₂ : t * g.im ≤ 3 * ε :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_im_le_norm g)) ht).trans h
  have h₃ : ε ^ 2 ≤ ε := by nlinarith
  refine ⟨?_, by linarith⟩
  calc |z.re + t * g.re - E₀| = |(z.re - E₀) + t * g.re| := by ring_nf
    _ ≤ |z.re - E₀| + t * |g.re| := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg ht])
    _ ≤ _ := by linarith

/-- The lower bound for the stability factor at the solution of the equation. -/
@[blueprint "lem:deformed-factor-regular"
  (title := /-- The stability factor for regular data -/)
  (statement := /-- Let $V$ be regular, \cref{def:regular-near}, let $m$ solve $m=\frac1N\sum_aM_a(m)$ with $0<\operatorname{Im}m\le C_0$, and let $z+tm$ lie in the window as in \cref{lem:deformed-window}. Then $\frac12\big(1-\frac tN\sum_a|M_a(m)|^2\big)+\frac t{2N}\sum_a(\operatorname{Im}M_a(m))^2\ge\frac{\min(1,c/2)}{2(1+C_0)}$. -/)
  (proof := /-- With $y=\operatorname{Im}(z+tm)$ the first term is $\frac{\operatorname{Im}z}{2y}$ by \cref{lem:deformed-average-im}, and the second is at least $\frac{ct}{4y}$ by \cref{lem:regular-poisson-sq,lem:deformed-poisson}. Finally $y\le(1+C_0)(\operatorname{Im}z+t)$. -/)
  (latexEnv := "lemma")]
private theorem le_stability_factor {c c₀ C₀ C ℓ E₀ : ℝ} (hc : 0 < c) (hC₀ : 0 ≤ C₀)
    (hV : IsRegularNear V E₀ c₀ c C ℓ) (hz : 0 < z.im) (hℓ : ℓ ≤ z.im) (ht : 0 ≤ t)
    (hm : 0 < m.im) (hm' : (Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z m a = m)
    (hmC : m.im ≤ C₀) (hx : |z.re + t * m.re - E₀| ≤ c₀ / 4) (hy : z.im + t * m.im ≤ c₀ / 4) :
    min 1 (c / 2) / (2 * (1 + C₀)) ≤
      (1 - t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖deformedDiag V t z m a‖ ^ 2)) / 2 +
        t / 2 * ((Fintype.card n : ℝ)⁻¹ * ∑ a, (deformedDiag V t z m a).im ^ 2) := by
  have hy0 : 0 < z.im + t * m.im := by positivity
  have h₁ := hV.le_average_poisson_sq hy0 (by linarith [mul_nonneg ht hm.le])
    (by linarith : |z.re + t * m.re - E₀| + (z.im + t * m.im) ≤ c₀)
  simp only [← im_deformedDiag_eq_poisson] at h₁
  have h₂ := im_average_deformedDiag V t z m
  rw [hm'] at h₂
  have h₃ : 1 - t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖deformedDiag V t z m a‖ ^ 2) =
      z.im / (z.im + t * m.im) := by
    rw [eq_div_iff hy0.ne']
    linear_combination t * h₂
  rw [h₃]
  set y := z.im + t * m.im with hy
  have h₄ : y ≤ (1 + C₀) * (z.im + t) := by
    have := mul_le_mul_of_nonneg_left hmC ht
    nlinarith [mul_nonneg hC₀ hz.le]
  have h₅ : min 1 (c / 2) * (z.im + t) ≤ z.im + c / 2 * t := by
    have := mul_le_mul_of_nonneg_right (min_le_left 1 (c / 2)) hz.le
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (c / 2)) ht
    linarith
  calc _ ≤ (z.im + c / 2 * t) / (2 * y) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ min 1 (c / 2) := by positivity
        calc min 1 (c / 2) * (2 * y) ≤ min 1 (c / 2) * (2 * ((1 + C₀) * (z.im + t))) := by gcongr
          _ = min 1 (c / 2) * (z.im + t) * (2 * (1 + C₀)) := by ring
          _ ≤ _ := by gcongr
    _ = z.im / y / 2 + t / 2 * (c / (2 * y)) := by field_simp
    _ ≤ _ := by gcongr

/-- The three estimates for `g - m`, from a lower bound for the stability factor at `m`. -/
@[blueprint "lem:deformed-stability-bounds"
  (title := /-- Consequences of a lower bound for the stability factor -/)
  (statement := /-- Let $\operatorname{Im}z>0$, $t\ge0$, let $m$ solve $m=\frac1N\sum_aM_a(m)$ with $\operatorname{Im}m>0$, and suppose that $\frac12\big(1-\frac tN\sum_a|M_a(m)|^2\big)+\frac t{2N}\sum_a(\operatorname{Im}M_a(m))^2\ge s>0$. Let $\operatorname{Im}g\ge\frac c2>0$ and $p=\frac1N\sum_aM_a(g)-g$ with $|p|\le\frac c2\min(1,s)$. Then for every $C_0\ge0$ and $C_1=C_0+2/s$: $\big|1-\frac tN\sum_aM_a(m)M_a(g)\big|\ge C_1^{-1}$, $|g-m|\le C_1|p|$ and $\frac tN\sum_a|M_a(m)M_a(g)|\le2$. Here $M$ is as in \cref{def:deformed-diagonal}. -/)
  (proof := /-- By \cref{lem:deformed-average-sq}, $\frac tN\sum_a|M_a(g)|^2\le1+2|p|/c$ and $\frac tN\sum_a|M_a(m)|^2\le1$. Insert this in \cref{lem:deformed-stability-factor}, whose sign condition is \cref{lem:deformed-diagonal-im}, and use \cref{lem:deformed-difference}. -/)
  (latexEnv := "lemma")]
private theorem bounds_of_stability_factor [Nonempty n] {c C₀ s : ℝ} (hc : 0 < c) (hC₀ : 0 ≤ C₀)
    (hs : 0 < s) (hz : 0 < z.im) (ht : 0 ≤ t) (hm : 0 < m.im)
    (hm' : (Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z m a = m) (hg : 0 < g.im)
    (hgc : c / 2 ≤ g.im)
    (hp₂ : ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z g a - g‖ ≤ c / 2)
    (hp₃ : ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z g a - g‖ ≤ s * c / 2)
    (h₃ : s ≤ (1 - t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖deformedDiag V t z m a‖ ^ 2)) / 2 +
      t / 2 * ((Fintype.card n : ℝ)⁻¹ * ∑ a, (deformedDiag V t z m a).im ^ 2)) :
    (C₀ + 2 / s)⁻¹ ≤ ‖1 - t * ((Fintype.card n : ℂ)⁻¹ *
        ∑ a, deformedDiag V t z m a * deformedDiag V t z g a)‖ ∧
      ‖g - m‖ ≤ (C₀ + 2 / s) * ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z g a - g‖ ∧
      t * ((Fintype.card n : ℝ)⁻¹ *
        ∑ a, ‖deformedDiag V t z m a‖ * ‖deformedDiag V t z g a‖) ≤ 2 := by
  set p := (Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z g a - g with hpdef
  have hy0 : 0 < z.im + t * g.im := by positivity
  have hy1 : 0 < z.im + t * m.im := by positivity
  -- The second moment of `M_g`.
  have h₁ : t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖deformedDiag V t z g a‖ ^ 2) ≤
      1 + ‖p‖ / (c / 2) := by
    refine (mul_average_norm_sq_le hz ht hg).trans (add_le_add ?_ ?_)
    · rw [div_le_one hy0]; linarith
    · rw [div_le_div_iff₀ hy0 (by positivity)]
      have := mul_le_mul_of_nonneg_left hgc ht
      nlinarith [mul_le_mul_of_nonneg_left this (norm_nonneg p), mul_nonneg (norm_nonneg p) hz.le]
  have h₂ : t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖deformedDiag V t z m a‖ ^ 2) ≤ 1 := by
    refine (mul_average_norm_sq_le hz ht hm).trans ?_
    rw [hm', sub_self, norm_zero, mul_zero, zero_div, add_zero, div_le_one hy1]
    linarith
  have hpos {w : ℂ} (hw : 0 < w.im) (a : n) : 0 ≤ (deformedDiag V t z w a).im := by
    rw [im_deformedDiag]; positivity
  have hfac : s / 2 ≤ ‖1 - t * ((Fintype.card n : ℂ)⁻¹ *
      ∑ a, deformedDiag V t z m a * deformedDiag V t z g a)‖ := by
    have h₄ := le_re_one_sub ht (hpos hm) (hpos hg)
    have h₅ : ‖p‖ / (c / 2) ≤ s := by rw [div_le_iff₀ (by positivity)]; linarith
    refine le_trans ?_ (Complex.re_le_norm _)
    linarith
  have hfac₀ := (half_pos hs).trans_le hfac
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ hfac
    rw [show s / 2 = (2 / s)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by positivity) (le_add_of_nonneg_left hC₀)
  · have h := congrArg norm (one_sub_mul_sub_eq (V := V) hy1 hy0)
    rw [hm', sub_self, zero_sub, norm_neg, norm_mul] at h
    have h₃ : s / 2 * ‖g - m‖ ≤ ‖p‖ := h ▸ by gcongr
    calc ‖g - m‖ = 2 / s * (s / 2 * ‖g - m‖) := by field_simp
      _ ≤ 2 / s * ‖p‖ := by gcongr
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hC₀
  · have h₃ : ‖p‖ / (c / 2) ≤ 1 := by rw [div_le_one (by positivity)]; exact hp₂
    have h₄ : ∑ a, ‖deformedDiag V t z m a‖ * ‖deformedDiag V t z g a‖ ≤
        (∑ a, ‖deformedDiag V t z m a‖ ^ 2 + ∑ a, ‖deformedDiag V t z g a‖ ^ 2) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      nlinarith [sq_nonneg (‖deformedDiag V t z m a‖ - ‖deformedDiag V t z g a‖)]
    have h₅ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ t * (Fintype.card n : ℝ)⁻¹)
    linarith

/-- **Stability of the deformed semicircle equation**, with constants that depend only on the
regularity of `V`. Let `m` solve `m = ⟨(V - z - t m)⁻¹⟩` with `0 < m.im`. Every `g` with `0 < g.im`
that solves the equation up to a small error is close to `m`; no a priori bound for `g - m` is
needed. The lower bound for the stability factor at `m` allows a comparison of solutions at different
spectral parameters. -/
@[blueprint "thm:deformed-stability"
  (title := /-- Stability of the deformed semicircle equation -/)
  (statement := /-- For $c_0,c>0$ and $C\ge0$ there are $c_1,c_2,C_1>0$ such that the following holds for all $N$, $z$, $t$ and all $V$ that are regular near $E_0$ down to the scale $\ell$, \cref{def:regular-near}, if $0\le t\le c_1$, $t^2\le c_1\eta$, $\ell\le\eta\le c_1$ and $|\operatorname{Re}z-E_0|\le c_1$, with $\eta=\operatorname{Im}z>0$. Let $p(g)=\frac1N\sum_aM_a(g)-g$ with $M$ from \cref{def:deformed-diagonal}. Every $g$ with $\operatorname{Im}g>0$ and $|p(g)|\le c_2$ has $\operatorname{Im}g\ge c/2$. If $p(m)=0$ and $\operatorname{Im}m>0$, then $c\le\operatorname{Im}m\le C_1$, $\frac12\big(1-\frac tN\sum_a|M_a(m)|^2\big)+\frac t{2N}\sum_a(\operatorname{Im}M_a(m))^2\ge C_1^{-1}$, and for every such $g$: $\big|1-\frac tN\sum_aM_a(m)M_a(g)\big|\ge C_1^{-1}$, $|g-m|\le C_1|p(g)|$ and $\frac tN\sum_a|M_a(m)M_a(g)|\le2$. -/)
  (proof := /-- By \cref{lem:deformed-window} the averages of $\operatorname{Im}M$ are averages of a Poisson kernel in the window, \cref{lem:deformed-poisson}, so \cref{lem:regular-poisson-lower,lem:regular-poisson-upper} give the bounds on the imaginary parts. The stability factor is bounded by \cref{lem:deformed-factor-regular}; then use \cref{lem:deformed-stability-bounds}. -/)
  (latexEnv := "theorem")]
theorem exists_deformed_stability.{u} {c₀ c C : ℝ} (hc₀ : 0 < c₀) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ C₁ > 0, ∀ {n : Type u} [Fintype n] [Nonempty n] (V : n → ℝ)
      (E₀ ℓ t : ℝ) (z : ℂ), IsRegularNear V E₀ c₀ c C ℓ → 0 ≤ t → t ≤ c₁ → t ^ 2 ≤ c₁ * z.im →
      0 < z.im → ℓ ≤ z.im → z.im ≤ c₁ → |z.re - E₀| ≤ c₁ →
      (∀ g : ℂ, 0 < g.im → ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z g a - g‖ ≤ c₂ →
        c / 2 ≤ g.im) ∧
      ∀ m : ℂ, 0 < m.im → (Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z m a = m →
      c ≤ m.im ∧ m.im ≤ C₁ ∧
      C₁⁻¹ ≤ (1 - t * ((Fintype.card n : ℝ)⁻¹ * ∑ a, ‖deformedDiag V t z m a‖ ^ 2)) / 2 +
        t / 2 * ((Fintype.card n : ℝ)⁻¹ * ∑ a, (deformedDiag V t z m a).im ^ 2) ∧
      ∀ g : ℂ, 0 < g.im →
        ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z g a - g‖ ≤ c₂ →
        C₁⁻¹ ≤ ‖1 - t * ((Fintype.card n : ℂ)⁻¹ *
          ∑ a, deformedDiag V t z m a * deformedDiag V t z g a)‖ ∧
        ‖g - m‖ ≤ C₁ * ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z g a - g‖ ∧
        t * ((Fintype.card n : ℝ)⁻¹ *
          ∑ a, ‖deformedDiag V t z m a‖ * ‖deformedDiag V t z g a‖) ≤ 2 := by
  set ε := min 1 (c₀ / 16)
  set C₀ := 16 * C + 8 / c₀
  set s := min 1 (c / 2) / (2 * (1 + C₀))
  have hε : 0 < ε := by positivity
  have hC₀ : 0 ≤ C₀ := by positivity
  have hs : 0 < s := by positivity
  refine ⟨ε ^ 2, by positivity, min 1 (min (c / 2) (s * c / 2)), by positivity, C₀ + 2 / s,
    by positivity, ?_⟩
  intro n _ _ V E₀ ℓ t z hV ht ht₁ ht₂ hz hℓ hz' hE
  have win {g : ℂ} (hg : 0 < g.im)
      (hp : ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z g a - g‖ ≤ 1) :=
    window_of_error (c₀ := c₀) hε (min_le_left _ _) (by linarith [min_le_right 1 (c₀ / 16)])
      hz hz' hE ht ht₁ ht₂ hg hp
  have low {g : ℂ} (hg : 0 < g.im)
      (hp : ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z g a - g‖ ≤ 1) :
      c ≤ ((Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z g a).im := by
    obtain ⟨h₁, h₂⟩ := win hg hp
    have := hV.le_average_poisson (by positivity : 0 < z.im + t * g.im)
      (by linarith [mul_nonneg ht hg.le]) (by linarith : |z.re + t * g.re - E₀| + _ ≤ c₀)
    rwa [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum,
      Finset.sum_congr rfl fun a _ ↦ im_deformedDiag_eq_poisson V t z g a]
  have low' {g : ℂ} (hg : 0 < g.im)
      (hp : ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z g a - g‖ ≤
        min 1 (min (c / 2) (s * c / 2))) : c / 2 ≤ g.im := by
    have h₁ := low hg (hp.trans (min_le_left _ _))
    have h₂ := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
      (hp.trans ((min_le_right _ _).trans (min_le_left _ _))))
    rw [Complex.sub_im] at h₂
    linarith
  refine ⟨fun g hg hp ↦ low' hg hp, fun m hm hm' ↦ ?_⟩
  have hm₀ : ‖(Fintype.card n : ℂ)⁻¹ * ∑ a, deformedDiag V t z m a - m‖ ≤ 1 := by simp [hm']
  obtain ⟨hx, hy⟩ := win hm hm₀
  have hmc : c ≤ m.im := by simpa only [hm'] using low hm hm₀
  have hmC : m.im ≤ C₀ := by
    have h := hV.average_poisson_le hC (by positivity : 0 < z.im + t * m.im)
      (by linarith [mul_nonneg ht hm.le]) (hx.trans (by linarith)) (by linarith)
    rw [← Finset.sum_congr rfl fun a _ ↦ im_deformedDiag_eq_poisson V t z m a] at h
    rw [← hm', ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul,
      Complex.im_sum]
    exact h
  have hfac := le_stability_factor hc hC₀ hV hz hℓ ht hm hm' hmC hx hy
  refine ⟨hmc, hmC.trans (le_add_of_nonneg_right (by positivity)), le_trans ?_ hfac,
    fun g hg hp ↦ ?_⟩
  · rw [inv_le_comm₀ (by positivity) hs]
    calc s⁻¹ ≤ 2 / s := by rw [div_eq_mul_inv]; linarith [inv_pos.2 hs]
      _ ≤ _ := le_add_of_nonneg_left hC₀
  obtain ⟨-, hp₂, hp₃⟩ := (by simpa only [le_min_iff] using hp : _ ≤ (1 : ℝ) ∧ _ ≤ c / 2 ∧
    _ ≤ s * c / 2)
  exact bounds_of_stability_factor hc hC₀ hs hz ht hm hm' hg (low' hg hp) hp₂ hp₃ hfac

end RandomMatrix

end

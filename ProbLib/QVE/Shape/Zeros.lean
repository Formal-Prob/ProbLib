/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Cubic.Regularity
public import ProbLib.QVE.Shape.Data

import Architect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import ProbLib.Analysis.Cubic.CubeRoot

/-!
# Zeros of the density

Let `V` be the average of the imaginary part of the extended solution on the line and `σ` the coefficient
of the quadratic term. If `V(t)` is positive and small and `|σ(t)|` is at least a large multiple of `V(t)`,
then `V` has a zero `e` near `t` on the side opposite to the sign of `σ(t)`, at a distance of at most a
multiple of `V(t)² |σ(t)|`. This fails for small multiples: for the cubic
`(T² + α²) (σ + T) = -w` there is no zero if `|σ| < √3 α`.

It follows that `σ` cannot have the wrong sign at a zero of `V`: if `V(e) = 0` and the support of the
density of states contains an interval next to `e`, then `σ(e)` is zero or has the sign of the side of this
interval. So `σ(e) = 0` at the zeros in the interior of the support.

The first statement follows from the bound for the slope of `V`. The function `V² + r / a` of the distance
`r` to `t` has a minimum on a short interval, and by the bound for the slope `V` vanishes at the minimum.

## Main statements

* `QVE.exists_forall_exists_zero`: a zero of the density near `t`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Chapter 9. The proof is different from the one in the paper.
-/

public section

open CubicEquation MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal

namespace QVE

universe u

namespace IsShapeData

variable {V σ : ℂ → ℝ} {μ : Measure ℝ} {δ C : ℝ}

/-- The square of the function decreases with a definite slope in the direction against `σ`. -/
@[blueprint "lem:shape-data-square-slope"
  (title := /-- The slope of the square -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $i\in\{1,-1\}$, $m>0$, $0<V(q)\le\delta$, $2CV(q)\le m$ and $\frac m2\le i\sigma(q)\le\frac{3m}2$. Then $V(q-i\omega)^2+\frac{\omega}{36Cm}<V(q)^2$ for all small $\omega>0$. -/)
  (proof := /-- Let $u=V(q)$ and $u^\prime=V(q-i\omega)$. The bound for the slope gives $\frac m2\omega\le C(u-u^\prime)u(\frac{5m}2)^2$, and $u^2-u^{\prime2}\ge(u-u^\prime)u$. -/)
  (latexEnv := "lemma")]
private theorem exists_sq_add_lt (h : IsShapeData V σ μ δ C) {q m i : ℝ} (hi : i = 1 ∨ i = -1)
    (hm : 0 < m) (hq : 0 < V q) (hqδ : V q ≤ δ) (hqm : 2 * C * V q ≤ m) (h1 : m / 2 ≤ i * σ q)
    (h2 : i * σ q ≤ 3 / 2 * m) : ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ ω : ℝ, 0 < ω → ω < ω₀ →
      V (q - i * ω : ℝ) ^ 2 + ω / (36 * C * m) < V q ^ 2 := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hi1 : |i| = 1 := by rcases hi with rfl | rfl <;> norm_num
  have hσ : |σ q| = i * σ q := by
    rw [← one_mul |σ q|, ← hi1, ← abs_mul, abs_of_nonneg (by linarith)]
  have hV1 : V q ≤ 1 := hqδ.trans h.delta_le_one
  have h3 : C * V q ^ 2 ≤ |σ q| := by
    calc C * V q ^ 2 ≤ C * V q := by gcongr; exact pow_le_of_le_one hq.le hV1 two_ne_zero
      _ ≤ |σ q| := by linarith
  obtain ⟨ω₀, hω₀, h4⟩ := h.slope q hq hqδ h3
  refine ⟨ω₀, hω₀, fun ω hω hωω ↦ ?_⟩
  have h5 := h4 (-(i * ω)) (-1) (by rw [abs_neg, abs_mul, hi1, one_mul, abs_of_pos hω]; exact hωω)
    (.inr rfl) (by
      rw [show -1 * (σ q * -(i * ω)) = i * σ q * ω by ring]
      exact mul_nonneg (by linarith) hω.le)
  rw [abs_neg, abs_mul, hi1, one_mul, abs_of_pos hω,
    show (q : ℂ) + (-(i * ω) : ℝ) = (q - i * ω : ℝ) by push_cast; ring] at h5
  have hu' : 0 ≤ V (q - i * ω : ℝ) := h.nonneg _ (by simp)
  set u := V q
  set u' := V (q - i * ω : ℝ)
  have hum : u ≤ m / 2 := by linarith [le_mul_of_one_le_left hq.le hC]
  have h6 : 0 < -1 * (u' - u) * (u * (|σ q| + u) ^ 2) :=
    (mul_pos_iff_of_pos_left hC0).1 ((mul_pos (by linarith) hω).trans_le h5)
  have h7 : 0 < u - u' := by
    have := (mul_pos_iff_of_pos_right (by positivity)).1 h6
    linarith
  have h8 : m / 2 * ω ≤ C * ((u - u') * (u * (2 * m) ^ 2)) := by
    calc m / 2 * ω ≤ |σ q| * ω := by gcongr; linarith
      _ ≤ C * ((u - u') * (u * (|σ q| + u) ^ 2)) := by linarith
      _ ≤ _ := by gcongr; linarith
  have h9 : ω / (36 * C * m) < (u - u') * u := by
    rw [div_lt_iff₀ (by positivity)]
    have h10 : m * ω ≤ m * (8 * C * m * ((u - u') * u)) := by linarith
    have h11 := le_of_mul_le_mul_left h10 hm
    have : 0 < C * m * ((u - u') * u) := by positivity
    linarith
  have : 0 ≤ (u - u') * u' := mul_nonneg h7.le hu'
  linarith

/-- The coefficient does not change much on the interval in which a zero is found. -/
@[blueprint "lem:shape-data-zero-interval"
  (title := /-- The coefficient on a short interval -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $i\in\{1,-1\}$, $v=V(t)>0$, $36C^2v\le\delta$ and $17C^2v\le i\sigma(t)=m$. Then $\frac m2\le i\sigma(t-ir)\le\frac{3m}2$ for $0\le r\le36Cv^2m$. -/)
  (proof := /-- The length of the interval is at most $1$ and at most $(\frac m{2C})^3$. Use the Hölder bound and \cref{lem:cube-root-le}. The point $t$ is in the support by \cref{lem:shape-data-mem-support}. -/)
  (latexEnv := "lemma")]
private theorem sigma_bounds (h : IsShapeData V σ μ δ C) {t i m : ℝ} (hi : i = 1 ∨ i = -1)
    (hm : i * σ t = m) (hv : 0 < V t) (hvδ : 36 * C ^ 2 * V t ≤ δ) (hvm : 17 * C ^ 2 * V t ≤ m)
    {r : ℝ} (hr : r ∈ Icc 0 (36 * C * (V t ^ 2 * m))) :
    m / 2 ≤ i * σ (t - i * r : ℝ) ∧ i * σ (t - i * r : ℝ) ≤ 3 / 2 * m := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hC2 := one_le_pow₀ hC (n := 2)
  have hi1 : |i| = 1 := by rcases hi with rfl | rfl <;> norm_num
  set v := V t
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hvm
  have hts := h.mem_of_ne_zero hv.ne'
  have hmC : m ≤ C := hm ▸ (le_abs_self _).trans (by
    rw [abs_mul, hi1, one_mul]; exact h.abs_sigma_le t hts)
  have hvδ' : v ≤ δ := by nlinarith
  have hv1 : v ≤ 1 := hvδ'.trans h.delta_le_one
  set R := 36 * C * (v ^ 2 * m) with hR
  have hR1 : R ≤ 1 := by
    calc R ≤ 36 * C * (v * C) := by
          rw [hR]; gcongr; exact pow_le_of_le_one hv.le hv1 two_ne_zero
      _ = 36 * C ^ 2 * v := by ring
      _ ≤ 1 := hvδ.trans h.delta_le_one
  have hRC : R ≤ (m / 2 / C) ^ 3 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h1 : (17 * C ^ 2 * v) ^ 2 ≤ m ^ 2 := by gcongr
    have h2 := mul_le_mul_of_nonneg_right h1 hm0.le
    have h3 : 0 ≤ C ^ 4 * v ^ 2 * m := by positivity
    calc R * C ^ 3 = 36 * (C ^ 4 * v ^ 2 * m) := by rw [hR]; ring
      _ ≤ _ := by linarith
  have hn : ‖((t - i * r : ℝ) : ℂ) - t‖ = r := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, sub_sub_cancel_left, abs_neg, abs_mul, hi1,
      one_mul, abs_of_nonneg hr.1]
  have h1 := h.abs_sigma_sub_le t hts (t - i * r : ℝ) (by simp) (hn.trans_le (hr.2.trans hR1))
  rw [hn] at h1
  have h2 := h1.trans (mul_rpow_le_of_le_pow hC0 (by positivity) hr.1 (hr.2.trans hRC))
  rw [← one_mul |_ - _|, ← hi1, ← abs_mul, mul_sub, hm] at h2
  constructor <;> linarith [(abs_le.1 h2).1, (abs_le.1 h2).2]

/-- A zero of the function on the side opposite to the sign of `σ`. -/
@[blueprint "lem:shape-data-zero-exists"
  (title := /-- A zero near a point with large coefficient -/)
  (statement := /-- In the setting of \cref{lem:shape-data-zero-interval} there is $r\in[0,36Cv^2m]$ with $V(t-ir)=0$. -/)
  (proof := /-- Let $r_0$ be a minimum of $G(r)=V(t-ir)^2+\frac r{36Cm}$ on the interval, and $q=t-ir_0$. If $V(q)>0$, then $V(q)^2+\frac{r_0}{36Cm}\le G(0)=v^2$. So $V(q)\le v$ and $r_0$ is not the right end. By \cref{lem:shape-data-zero-interval,lem:shape-data-square-slope}, $G$ has smaller values on the right of $r_0$, a contradiction. The function $V$ is continuous by \cref{lem:shape-data-continuous}. -/)
  (latexEnv := "lemma")]
private theorem exists_eq_zero (h : IsShapeData V σ μ δ C) {t i m : ℝ} (hi : i = 1 ∨ i = -1)
    (hm : i * σ t = m) (hv : 0 < V t) (hvδ : 36 * C ^ 2 * V t ≤ δ) (hvm : 17 * C ^ 2 * V t ≤ m) :
    ∃ r ∈ Icc 0 (36 * C * (V t ^ 2 * m)), V (t - i * r : ℝ) = 0 := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hC2 : C ≤ C ^ 2 := le_self_pow₀ hC two_ne_zero
  have hσ {r : ℝ} := h.sigma_bounds hi hm hv hvδ hvm (r := r)
  set v := V t
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hvm
  have hvδ' : v ≤ δ := by nlinarith
  set R := 36 * C * (v ^ 2 * m) with hR
  have hR0 : 0 ≤ R := by positivity
  have hc : Continuous fun r : ℝ ↦ V (t - i * r : ℝ) := h.continuous.comp (by fun_prop)
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hR0)
    ((hc.pow 2).add (continuous_id.div_const (36 * C * m))).continuousOn
  refine ⟨r₀, hr₀, by_contra fun hne ↦ ?_⟩
  have hu : 0 < V (t - i * r₀ : ℝ) := (h.nonneg _ (by simp)).lt_of_ne' hne
  have h1 : V (t - i * r₀ : ℝ) ^ 2 + r₀ / (36 * C * m) ≤ v ^ 2 := by
    simpa using hmin (left_mem_Icc.2 hR0)
  have hrd : 0 ≤ r₀ / (36 * C * m) := div_nonneg hr₀.1 (by positivity)
  have hrR : r₀ < R := by
    have h2 : r₀ / (36 * C * m) < v ^ 2 := by linarith [pow_pos hu 2]
    rw [div_lt_iff₀ (by positivity)] at h2
    linarith
  have huv : V (t - i * r₀ : ℝ) ≤ v := le_of_pow_le_pow_left₀ two_ne_zero hv.le (by linarith)
  obtain ⟨ω₀, hω₀, h2⟩ := h.exists_sq_add_lt hi hm0 hu (huv.trans hvδ') (by nlinarith)
    (hσ hr₀).1 (hσ hr₀).2
  have hω : 0 < min (ω₀ / 2) (R - r₀) := lt_min (by linarith) (by linarith)
  have h3 := h2 _ hω ((min_le_left _ _).trans_lt (by linarith))
  have h4 : V (t - i * r₀ : ℝ) ^ 2 + r₀ / (36 * C * m) ≤
      V (t - i * (r₀ + min (ω₀ / 2) (R - r₀)) : ℝ) ^ 2 +
        (r₀ + min (ω₀ / 2) (R - r₀)) / (36 * C * m) :=
    isMinOn_iff.1 hmin _ ⟨by linarith [hr₀.1], by linarith [min_le_right (ω₀ / 2) (R - r₀)]⟩
  rw [add_div, show t - i * (r₀ + min (ω₀ / 2) (R - r₀)) =
    t - i * r₀ - i * min (ω₀ / 2) (R - r₀) by ring] at h4
  linarith

/-- The zero of the function closest to `t` on the side opposite to the sign of `σ`. -/
-- leanbrowse: supporting = shape data
@[blueprint "lem:shape-data-nearest-zero"
  (title := /-- The nearest zero -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $0<V(t)$, $36C^2V(t)\le\delta$ and $17C^2V(t)\le|\sigma(t)|$. There is $e\in\operatorname{supp}\mu$ with $V(e)=0$, $\sigma(e)(t-e)>0$, $\sigma(t)(t-e)>0$, $|t-e|\le36CV(t)^2|\sigma(t)|$, and $V>0$ between $e$ and $t$. -/)
  (proof := /-- The set of zeros $r$ in \cref{lem:shape-data-zero-exists} is closed by \cref{lem:shape-data-continuous}. Take the smallest $r$ and $e=t-ir$. Then $e$ is a limit of points at which $V>0$, and these are in the support by \cref{lem:shape-data-mem-support}. The sign of $\sigma(e)$ follows from \cref{lem:shape-data-zero-interval}. -/)
  (latexEnv := "lemma")]
theorem exists_nearest_zero (h : IsShapeData V σ μ δ C) {t : ℝ} (hv : 0 < V t)
    (hvδ : 36 * C ^ 2 * V t ≤ δ) (hvσ : 17 * C ^ 2 * V t ≤ |σ t|) :
    ∃ e ∈ μ.support, V e = 0 ∧ 0 < σ e * (t - e) ∧ 0 < σ t * (t - e) ∧
      |t - e| ≤ 36 * C * (V t ^ 2 * |σ t|) ∧ ∀ r ∈ uIcc e t, r ≠ e → 0 < V r := by
  have hC0 : 0 < C := by linarith [h.one_le]
  have hm0 : 0 < |σ t| := lt_of_lt_of_le (by positivity) hvσ
  obtain ⟨i, hi, hiσ⟩ : ∃ i : ℝ, (i = 1 ∨ i = -1) ∧ i * σ t = |σ t| := by
    rcases le_total 0 (σ t) with h1 | h1
    · exact ⟨1, .inl rfl, by rw [abs_of_nonneg h1, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [abs_of_nonpos h1]; ring⟩
  have hi1 : |i| = 1 := by rcases hi with rfl | rfl <;> norm_num
  have hii : i * i = 1 := by rcases hi with rfl | rfl <;> norm_num
  obtain ⟨r', hr', hr'0⟩ := h.exists_eq_zero hi hiσ hv hvδ hvσ
  have hc : Continuous fun r : ℝ ↦ V (t - i * r : ℝ) := h.continuous.comp (by fun_prop)
  obtain ⟨r₁, ⟨hz, hr₁⟩, hleast⟩ := (isCompact_Icc.inter_left
    (isClosed_eq hc continuous_const)).exists_isLeast ⟨r', hr'0, hr'⟩
  have hr0 : 0 < r₁ := hr₁.1.lt_of_ne fun h0 ↦ by
    rw [mem_ofPred_eq, ← h0, mul_zero, sub_zero] at hz
    exact hv.ne' hz
  have hpos (r : ℝ) (hr : r ∈ Ico 0 r₁) : 0 < V (t - i * r : ℝ) :=
    (h.nonneg _ (by simp)).lt_of_ne' fun h0 ↦
      absurd (hleast ⟨h0, hr.1, hr.2.le.trans hr₁.2⟩) (not_le.2 hr.2)
  have hes : t - i * r₁ ∈ μ.support := by
    have h1 : closure (Ico 0 r₁) ⊆ (fun r ↦ t - i * r) ⁻¹' μ.support :=
      closure_minimal (fun r hr ↦ h.mem_of_ne_zero (hpos r hr).ne')
        (μ.isClosed_support.preimage (by fun_prop))
    rw [closure_Ico hr0.ne] at h1
    exact h1 (right_mem_Icc.2 hr0.le)
  refine ⟨t - i * r₁, hes, hz, ?_, ?_, ?_, fun r hr hne ↦ ?_⟩
  · rw [show σ (t - i * r₁ : ℝ) * (t - (t - i * r₁)) = i * σ (t - i * r₁ : ℝ) * r₁ by ring]
    exact mul_pos (lt_of_lt_of_le (by linarith) (h.sigma_bounds hi hiσ hv hvδ hvσ hr₁).1) hr0
  · rw [show σ t * (t - (t - i * r₁)) = i * σ t * r₁ by ring, hiσ]
    positivity
  · rw [sub_sub_cancel, abs_mul, hi1, one_mul, abs_of_pos hr0]
    exact hr₁.2
  · have e1 : t - i * (i * (t - r)) = r := by linear_combination (r - t) * hii
    have h1 := hpos (i * (t - r))
    rw [e1] at h1
    refine h1 ?_
    rcases hi with rfl | rfl
    · rw [uIcc_of_le (by linarith)] at hr
      have := hr.1.lt_of_ne' hne
      exact ⟨by linarith [hr.2], by linarith⟩
    · rw [uIcc_of_ge (by linarith)] at hr
      have := hr.2.lt_of_ne hne
      exact ⟨by linarith [hr.1], by linarith⟩

/-- Points of the support close to a zero of the function at which `σ` is not zero. -/
@[blueprint "lem:shape-data-near-zero"
  (title := /-- Points close to a zero -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $V(e)=0$, $\sigma(e)s<0$, and let the interval between $e$ and $e+s$ be contained in $\operatorname{supp}\mu$. There are $r\in(0,1]$ and $t=e+rs$ with $r|s|\le\frac\delta2$, $36C^2V(t)\le\frac\delta2$, $17C^2V(t)\le|\sigma(t)|$ and $\sigma(t)s<0$. -/)
  (proof := /-- Let $r$ be small, and use the Hölder bounds for $V$ and $\sigma$ and \cref{lem:cube-root-le}. -/)
  (latexEnv := "lemma")]
private theorem exists_near_zero (h : IsShapeData V σ μ δ C) {e s : ℝ} (hv : V e = 0)
    (hK : uIcc e (e + s) ⊆ μ.support) (hσs : σ e * s < 0) :
    ∃ r : ℝ, 0 < r ∧ r * |s| ≤ δ / 2 ∧ e + r * s ∈ μ.support ∧
      36 * C ^ 2 * V (e + r * s : ℝ) ≤ δ / 2 ∧
      17 * C ^ 2 * V (e + r * s : ℝ) ≤ |σ (e + r * s : ℝ)| ∧ σ (e + r * s : ℝ) * s < 0 := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hC2 := one_le_pow₀ hC (n := 2)
  have hδ := h.delta_pos
  have hσ0 : 0 < |σ e| := abs_pos.2 fun h0 ↦ by simp [h0] at hσs
  have hs0 : 0 < |s| := abs_pos.2 fun h0 ↦ by simp [h0] at hσs
  set η := min (|σ e| / (34 * C ^ 2)) (δ / (72 * C ^ 2))
  have hη : 0 < η := by positivity
  have hη1 : 34 * C ^ 2 * η ≤ |σ e| := by
    calc _ ≤ 34 * C ^ 2 * (|σ e| / (34 * C ^ 2)) := by gcongr; exact min_le_left _ _
      _ = _ := by field_simp
  have hη2 : 72 * C ^ 2 * η ≤ δ := by
    calc _ ≤ 72 * C ^ 2 * (δ / (72 * C ^ 2)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  have hη3 : η ≤ δ / 2 := by nlinarith
  have hη4 : η ≤ 1 := by linarith [h.delta_le_one]
  obtain ⟨r, hr0, hr1, hrη⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r * |s| ≤ (η / C) ^ 3 :=
    ⟨min 1 ((η / C) ^ 3 / |s|), by positivity, min_le_left _ _, by
      calc _ ≤ (η / C) ^ 3 / |s| * |s| := by gcongr; exact min_le_right _ _
        _ = _ := by field_simp⟩
  have hηC : η / C ≤ 1 := (div_le_one hC0).2 (hη4.trans hC)
  have hrη' : r * |s| ≤ η := hrη.trans
    ((pow_le_of_le_one (by positivity) hηC three_ne_zero).trans (div_le_self hη.le hC))
  set t := e + r * s with ht
  have hts : t ∈ μ.support := hK (by
    rw [← segment_eq_uIcc]
    exact ⟨1 - r, r, by linarith, hr0.le, by ring, by simp only [smul_eq_mul, ht]; ring⟩)
  have hes : e ∈ μ.support := hK left_mem_uIcc
  have hn : ‖(t : ℂ) - e‖ = r * |s| := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, ht, add_sub_cancel_left, abs_mul, abs_of_pos hr0]
  have hh := mul_rpow_le_of_le_pow hC0 hη.le (by positivity) hrη
  have h1 : V t ≤ η := by
    have := h.abs_sub_le t e (by simp) (by simp)
    rw [hv, sub_zero, hn] at this
    exact (le_abs_self _).trans (this.trans hh)
  have h2 : |σ t - σ e| ≤ η := by
    have := h.abs_sigma_sub_le e hes t (by simp) (by rw [hn]; linarith)
    rw [hn] at this
    exact this.trans hh
  have h3 : |σ e| / 2 ≤ |σ t| := by
    have := abs_sub_abs_le_abs_sub (σ e) (σ t)
    rw [abs_sub_comm] at this
    nlinarith
  have h4 : σ t * s < 0 := by
    have h5 : |(σ t - σ e) * s| < |σ e * s| := by
      rw [abs_mul, abs_mul]
      gcongr
      nlinarith
    rw [abs_of_neg hσs] at h5
    linarith [(abs_lt.1 h5).2]
  exact ⟨r, hr0, hrη'.trans hη3, hts, by nlinarith, by nlinarith, h4⟩

/-- At a zero of the function `σ` cannot have the sign opposite to the side on which the support
continues. -/
-- leanbrowse: supporting = shape data
@[blueprint "lem:shape-data-zero-sign"
  (title := /-- Shape data at a zero -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $V(e)=0$ and let the interval between $e$ and $e+s$ be contained in $\operatorname{supp}\mu$. Then $\sigma(e)s\ge0$. -/)
  (proof := /-- Suppose that $\sigma(e)s<0$, and let $t$ be the point of \cref{lem:shape-data-near-zero}. If $V(t)=0$, apply \cref{lem:shape-data-short-gap} at $t$ to the zero $e$, which gives $\sigma(t)(e-t)<0$, a contradiction. If $V(t)>0$, then \cref{lem:shape-data-nearest-zero} gives a zero $e^\prime$ such that $t$ is between $e$ and $e^\prime$, and \cref{lem:shape-data-short-gap} at $e^\prime$ for the zero $e$ gives a contradiction. -/)
  (latexEnv := "lemma")]
theorem sigma_mul_nonneg (h : IsShapeData V σ μ δ C) {e s : ℝ} (hv : V e = 0)
    (hK : uIcc e (e + s) ⊆ μ.support) : 0 ≤ σ e * s := by
  by_contra! hσs
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hC2 := one_le_pow₀ hC (n := 2)
  have hδ0 := h.delta_pos
  have hδ1 := h.delta_le_one
  have hs0 : 0 < |s| := abs_pos.2 fun h0 ↦ by simp [h0] at hσs
  obtain ⟨r, hr0, hrs, hts, hVδ, hVσ, h4⟩ := h.exists_near_zero hv hK hσs
  set t := e + r * s with ht
  have hσt : σ t ≠ 0 := fun h0 ↦ by simp [h0] at h4
  rcases (h.nonneg t (by simp)).eq_or_lt with h5 | h5
  · have h6 := (h.sigma_mul_neg_and_abs_lt hts h5.symm (s := -(r * s))
      (neg_ne_zero.2 (mul_ne_zero hr0.ne' (abs_pos.1 hs0)))
      (by rw [abs_neg, abs_mul, abs_of_pos hr0]; linarith)
      (by rw [← ofReal_add, ht, add_neg_cancel_right]; exact hv)).1
    nlinarith
  · obtain ⟨e', he', hv', h6, h7, h8, -⟩ := h.exists_nearest_zero h5 (by linarith) hVσ
    have h9 : |t - e'| ≤ δ / 2 := by
      calc _ ≤ 36 * C * (V t * C) := h8.trans (by
            gcongr
            · exact pow_le_of_le_one h5.le (by nlinarith) two_ne_zero
            · exact h.abs_sigma_le t hts)
        _ = 36 * C ^ 2 * V t := by ring
        _ ≤ _ := hVδ
    have h10 : 0 < -(r * s) * (t - e') := by
      have h11 : 0 < σ t * s * (σ t * -(t - e')) := mul_pos_of_neg_of_neg h4 (by linarith)
      have h12 : 0 < (-s * (t - e')) := (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hσt)).1
        (by linarith : 0 < σ t ^ 2 * _)
      nlinarith
    have h11 := (h.sigma_mul_neg_and_abs_lt he' hv' (s := e - e')
      (fun h0 ↦ by
        rw [show t - e' = r * s by rw [ht]; linarith] at h10
        nlinarith [sq_nonneg (r * s)])
      (by
        rw [show e - e' = -(r * s) + (t - e') by rw [ht]; ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_mul, abs_of_pos hr0]
        linarith)
      (by rw [← ofReal_add, add_sub_cancel]; exact hv)).1
    have h12 : σ e' * (e - e') = σ e' * (t - e') + σ e' * -(r * s) := by rw [ht]; ring
    have h13 : 0 < σ e' * -(r * s) := by
      have h14 : 0 < (t - e') ^ 2 * (σ e' * -(r * s)) := by nlinarith [mul_pos h6 h10]
      exact (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero fun h0 ↦ by simp [h0] at h6)).1 h14
    linarith

/-- The coefficient vanishes at the zeros in the interior of the support. -/
-- leanbrowse: supporting = shape data
@[blueprint "lem:shape-data-interior-zero"
  (title := /-- Shape data at a zero in the interior of the support -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $e$ be in the interior of $\operatorname{supp}\mu$ and $V(e)=0$. Then $\sigma(e)=0$. -/)
  (proof := /-- Apply \cref{lem:shape-data-zero-sign} on both sides of $e$. -/)
  (latexEnv := "lemma")]
theorem sigma_eq_zero_of_mem_interior (h : IsShapeData V σ μ δ C) {e : ℝ}
    (he : e ∈ interior μ.support) (hv : V e = 0) : σ e = 0 := by
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 isOpen_interior e he
  have h1 (s : ℝ) (hs : |s| < d) := h.sigma_mul_nonneg (s := s) hv
    fun r hr ↦ interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq]
      have := abs_sub_left_of_mem_uIcc hr
      rw [add_sub_cancel_left] at this
      exact this.trans_lt hs))
  have h2 := h1 (d / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  have h3 := h1 (-(d / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  nlinarith

end IsShapeData

/-- **A zero of the density near a point with a large coefficient.** Let the average `V` of the imaginary
part be positive and small at `t` and let `|σ(t)| ≥ K V(t)`. Then there is a zero `e` of `V` on the side
opposite to the sign of `σ(t)`, at a distance of at most a multiple of `V(t)² |σ(t)|`, and `V` is positive
between `e` and `t`. -/
@[blueprint "thm:zero-near-point"
  (title := /-- A zero of the density near a point -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there are $\varepsilon>0$ and $K,D\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. For $\operatorname{Im}z\ge0$ let $V(z)=\int\operatorname{Im}\hat m(z)\,d\pi$, \cref{def:qve-extended-solution}, let $\sigma$ be the function of \cref{def:shape-sigma}, and let $\bar\rho$ be the density of states, \cref{def:density-of-states}. Let $t\in\mathbb R$, $0<V(t)\le\varepsilon$ and $|\sigma(t)|\ge KV(t)$. There is $e\in\operatorname{supp}\bar\rho$ with $V(e)=0$, $\sigma(e)(t-e)>0$, $\sigma(t)(t-e)>0$, $|t-e|\le DV(t)^2|\sigma(t)|$, and $V>0$ on the interval between $e$ and $t$ without $e$. -/)
  (proof := /-- This is \cref{lem:shape-data-nearest-zero} with \cref{thm:shape-data-exists}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_exists_zero (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ ε K D : ℝ, 0 < ε ∧ 1 ≤ K ∧ 1 ≤ D ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ t : ℝ, 0 < ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π →
        ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π ≤ ε →
        K * ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π ≤ |shapeSigma π S a t| →
        ∃ e ∈ (densityOfStates (profileKernel π S) a π).support,
          ∫ x, (extendedSolution (profileKernel π S) a e x).im ∂π = 0 ∧
          0 < shapeSigma π S a e * (t - e) ∧ 0 < shapeSigma π S a t * (t - e) ∧
          |t - e| ≤ D * ((∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π) ^ 2 *
            |shapeSigma π S a t|) ∧
          ∀ r ∈ uIcc e t, r ≠ e → 0 < ∫ x, (extendedSolution (profileKernel π S) a r x).im ∂π := by
  obtain ⟨δ, C, hδ, hC, hd⟩ := exists_forall_isShapeData.{u} M A Φ ρ L
  have hC2 := one_le_pow₀ hC (n := 2)
  refine ⟨δ / (36 * C ^ 2), 17 * C ^ 2, 36 * C, by positivity, by linarith, by linarith, ?_⟩
  intro X _ π _ S a hQ t ht htε hσ
  refine (hd hQ).exists_nearest_zero ht ?_ hσ
  rw [le_div_iff₀ (by positivity)] at htε
  linarith

end QVE

end

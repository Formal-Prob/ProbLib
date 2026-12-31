/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.MatrixStability
public import ProbLib.QVE.RightEdge.Defs

import Architect
import ProbLib.Analysis.Stieltjes.ExteriorComparison
import ProbLib.Probability.Kernel.MatrixReversible
import ProbLib.QVE.RightEdge.Comparison
import ProbLib.QVE.RightEdge.Estimates
import ProbLib.QVE.RightEdge.Quantiles

/-!
# The deterministic centre after constant addition

Adding a small constant `t / N` to the entries gives an exterior minimisation problem.
Its unique minimiser lies at a distance of order `t²` from the old edge.
Differentiating the component equations gives a certificate at the minimum value.
Comparing certificates bounds the distance from this value to a nearby target edge.

## Main statements

* `RandomMatrix.exists_forall_rightEdge_constantAddition` gives the critical equation,
  minimum, distance bounds and comparison with a target edge.

## Tags

quadratic vector equation, density of states, right edge
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix Topology

namespace RandomMatrix

open Set

/-! ### Bounds for the exterior second moment -/

variable {n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace n]
  [DiscreteMeasurableSpace n] [Nonempty n] {s : Matrix n n ℝ} {C p Φ e γ : ℝ}

/-- All the mass within one depth of the edge contributes to the lower bound. -/
@[blueprint "lem:constant-addition-lower"
  (title := /-- Lower bound by the tail mass -/)
  (statement := /-- For a probability measure carried by $(-\infty,e]$ and $a>0$, $1-F(e-a)\le4a^2 I_2(e+a)$. -/)
  (proof := /-- On the upper tail, the denominator is at most $4a^2$. Integrate using \cref{lem:exterior-deriv}. -/)
  (latexEnv := "lemma")]
private theorem tail_le_secondMoment {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (he : ∀ᵐ y ∂μ, y ≤ e) {a : ℝ} (ha : 0 < a) :
    1 - μ.real (Iic (e - a)) ≤ 4 * a ^ 2 * ∫ y, 1 / (e + a - y) ^ 2 ∂μ := by
  have hm := probReal_add_probReal_compl (μ := μ) (measurableSet_Iic (a := e - a))
  rw [sub_eq_of_eq_add' hm.symm, compl_Iic, ← integral_indicator_one measurableSet_Ioi,
    ← integral_const_mul]
  refine integral_mono_ae ((integrable_const _).indicator measurableSet_Ioi)
    ((hasDerivAt_integral_one_div_sub he (lt_add_of_pos_right e ha)).1.const_mul _) ?_
  filter_upwards [he] with y hy
  by_cases h : y ∈ Ioi (e - a)
  · rw [indicator_of_mem h, Pi.one_apply, ← mul_div_assoc, mul_one, one_le_div (by
      exact pow_pos (by linarith : 0 < e + a - y) 2)]
    have h₁ : e - a < y := h
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ e + a - y)
      (by linarith : e + a - y ≤ 2 * a) 2]
  · rw [indicator_of_notMem h]
    positivity

/-- The two bounds bracket the critical point between explicit multiples of the squared time. -/
@[blueprint "lem:constant-addition-bracket"
  (title := /-- Bracketing the critical point -/)
  (statement := /-- For fixed $C,p,\Phi$ with $p>0$, there are $0<l\le M$ and $t_0>0$ such that in positive dimension under \cref{def:variance-profile,def:edge-bound,def:right-edge} with primitivity exponent one and $0<t\le t_0$ one has $tI_2(e+(lt)^2)\ge1\ge tI_2(e+(Mt)^2)$. -/)
  (proof := /-- Use \cref{lem:right-edge-tail,lem:constant-addition-lower} at the smaller depth and \cref{thm:edge-estimates} at the larger one. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_critical_bracket.{u} (C p Φ : ℝ) (hp : 0 < p) :
    ∃ l L t₀ : ℝ, 0 < l ∧ l ≤ L ∧ 0 < t₀ ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [Nonempty n] {s : Matrix n n ℝ}
      {e γ t : ℝ}, IsVarianceProfile s C p 1 → EdgeBound s e Φ → IsRightEdge s e γ →
      0 < t → t ≤ t₀ →
      1 ≤ t * (∫ y, 1 / (e + (l * t) ^ 2 - y) ^ 2 ∂densityOfStates s) ∧
      t * (∫ y, 1 / (e + (L * t) ^ 2 - y) ^ 2 ∂densityOfStates s) ≤ 1 := by
  obtain ⟨_, c, d, -, hc, hd, htail⟩ := exists_forall_rightEdge_tail.{u} C p Φ hp
  obtain ⟨D, _, hD, _, hupp⟩ := exists_forall_estimates_of_edgeBound.{u} C p Φ hp
  let B := 3 * Real.pi / 2
  have hB : 0 < B := by unfold B; positivity
  let l := min 1 (c / (4 * B))
  have hl : 0 < l := lt_min one_pos (by positivity)
  refine ⟨l, 2 * D, √d, hl, (min_le_left _ _).trans (by linarith), by positivity, ?_⟩
  intro n _ _ _ _ _ s e γ t hs hb he ht ht₀
  constructor
  · let a := (l * t) ^ 2
    have ha : 0 < a := by unfold a; positivity
    have ha' : a ≤ d := by
      have hlt : l * t ≤ √d := (mul_le_of_le_one_left ht.le (min_le_left _ _)).trans ht₀
      exact (pow_le_pow_left₀ (by positivity) hlt 2).trans_eq (Real.sq_sqrt hd.le)
    have hmass := ((htail hs hb he).2.2.2 a ⟨ha.le, ha'⟩).1
    have hμ : ∀ᵐ y ∂densityOfStates s, y ≤ e := by
      filter_upwards [Measure.support_mem_ae] with y hy using he.isGreatest.2 hy
    have hsmall : l * (4 * B) ≤ c := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h := (mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ a * √a)).trans
      (hmass.trans (mul_le_mul_of_nonneg_left (tail_le_secondMoment hμ ha) hB.le))
    unfold a at h
    rw [Real.sqrt_sq (by positivity)] at h
    field_simp at h
    unfold B at h
    rw [mul_pow l t]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 3 * Real.pi)
    linarith
  · have h := (hupp hs hb).2.2.1 _ (pow_pos (mul_pos (by positivity : 0 < 2 * D) ht) 2)
    rw [Real.sqrt_sq (by positivity), mul_assoc] at h
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * D)
    linarith

/-! ### The component certificate -/

/-- The exterior real equation can be differentiated component by component. -/
@[blueprint "lem:constant-addition-component"
  (title := /-- Differentiated component equations -/)
  (statement := /-- In positive dimension with $L=1$ under \cref{def:variance-profile,def:edge-bound,def:right-edge}, for $x>e$ put $u_i=I_{1,i}(x)$ and $h_i=I_{2,i}(x)$ using the component measures. Then $0<u_i\le\Phi$, $h_i>0$, $1/u_i+(su)_i=x$ and $h_i/u_i^2-(sh)_i=1$. -/)
  (proof := /-- Use \cref{lem:right-edge-ae,lem:right-edge-transform,lem:edge-exterior-bound,lem:variance-profile-finite-bound,lem:right-edge-real}. Positivity follows from \cref{lem:exterior-integrable}. Differentiate the real equation with \cref{lem:exterior-deriv}. -/)
  (latexEnv := "lemma")]
private theorem exterior_components (hs : IsVarianceProfile s C p 1)
    (hbound : EdgeBound s e Φ) (he : IsRightEdge s e γ)
    {x : ℝ} (hx : e < x) :
    let u := fun i ↦ ∫ y, 1 / (x - y) ∂QVE.spectralMeasure s.toKernel 0 i
    let h := fun i ↦ ∫ y, 1 / (x - y) ^ 2 ∂QVE.spectralMeasure s.toKernel 0 i
    (∀ i, 0 < u i ∧ u i ≤ Φ ∧ 0 < h i) ∧
      (∀ i, 1 / u i + ∑ j, s i j * u j = x) ∧
      (∀ i, h i / (u i) ^ 2 - ∑ j, s i j * h j = 1) := by
  intro u h
  have hs₀ := hs.isVarianceProfileWithBoundedSolution
  let U := fun w : ℝ ↦ fun i ↦ ∫ y, 1 / (w - y) ∂QVE.spectralMeasure s.toKernel 0 i
  have hd (i) : HasDerivAt (fun w ↦ U w i) (-h i) x :=
    (hasDerivAt_integral_one_div_sub (he.ae_le hs₀ i) hx).2
  have hu (i) : 0 < u i := integral_pos_of_ae_pos (integrable_one_div_sub (he.ae_le hs₀ i) hx)
    ((he.ae_le hs₀ i).mono fun _ hy ↦ one_div_pos.2 (sub_pos.2 (hy.trans_lt hx)))
  have heq (w : ℝ) (hw : e < w) (i) : 1 / U w i + ∑ j, s i j * U w j = w :=
    hs₀.one_div_add_sum_eq (he.extendedSolution_eq_neg_integral hs₀ hw) i
  refine ⟨fun i ↦ ⟨hu i, ?_, ?_⟩, heq x hx, fun i ↦ ?_⟩
  · have hnorm := hbound.norm_extendedSolution_le hs he (z := x) (by simp) hx i
    rw [he.extendedSolution_eq_neg_integral hs₀ hx, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hu i)] at hnorm
    exact hnorm
  · exact integral_pos_of_ae_pos (hasDerivAt_integral_one_div_sub (he.ae_le hs₀ i) hx).1
      ((he.ae_le hs₀ i).mono fun _ hy ↦ one_div_pos.2 (pow_pos (sub_pos.2 (hy.trans_lt hx)) 2))
  · have hder := ((hd i).inv (hu i).ne').add
      (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hd j).const_mul (s i j))
    have hder' : HasDerivAt (fun w ↦ (U w i)⁻¹ + ∑ j, s i j * U w j) 1 x := by
      refine (hasDerivAt_id' x).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hx] with w hw
      simpa only [one_div] using heq w hw i
    simpa only [neg_neg, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg] using hder.unique hder'

/-- Adding a constant to each entry turns the exterior vectors into an edge certificate. -/
@[blueprint "lem:constant-addition-certificate"
  (title := /-- Certificate after constant addition -/)
  (statement := /-- For a nonempty profile and exterior point as in \cref{lem:constant-addition-component} with $L=1$, if $tI_2(x)=1$ then the same vectors give a certificate of \cref{def:right-edge-certificate} for $s+t/N$ at $x+tI_1(x)$, with $u_i\le\Phi$. -/)
  (proof := /-- Average the component integrals by \cref{lem:exterior-integrable,lem:exterior-deriv} and \cref{lem:density-of-states-integral,lem:integral-uniform}. Substitute both averages into \cref{lem:constant-addition-component}. -/)
  (latexEnv := "lemma")]
private theorem constantAddition_certificate (hs : IsVarianceProfile s C p 1)
    (hbound : EdgeBound s e Φ)
    (he : IsRightEdge s e γ) {x t : ℝ} (hx : e < x)
    (hcrit : t * (∫ y, 1 / (x - y) ^ 2 ∂densityOfStates s) = 1) :
    ∃ c : EdgeCertificate (Matrix.of fun i j ↦ s i j + t / Fintype.card n)
      (x + t * ∫ y, 1 / (x - y) ∂densityOfStates s), ∀ i, c.u i ≤ Φ := by
  have hμ : ∀ᵐ y ∂densityOfStates s, y ≤ e := by
    filter_upwards [Measure.support_mem_ae] with y hy using he.isGreatest.2 hy
  have hav {f : ℝ → ℝ} (hi : Integrable f (densityOfStates s)) :
      t / Fintype.card n * ∑ j, ∫ y, f y ∂QVE.spectralMeasure s.toKernel 0 j =
        t * ∫ y, f y ∂densityOfStates s := by
    rw [QVE.integral_densityOfStates hi, integral_uniformOn_univ, smul_eq_mul, div_eq_mul_inv,
      mul_assoc]
  obtain ⟨hu, heq, hd⟩ := exterior_components hs hbound he hx
  refine ⟨⟨_, _, fun i ↦ (hu i).1, fun i ↦ (hu i).2.2, fun i ↦ ?_, fun i ↦ ?_⟩,
    fun i ↦ (hu i).2.1⟩
  · simp only [Matrix.of_apply, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← add_assoc,
      hav (integrable_one_div_sub hμ hx), heq]
  · simp only [Matrix.of_apply, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hav (hasDerivAt_integral_one_div_sub hμ hx).1, hcrit]
    linarith [hd i]

/-- The constructed value is close to every target at small row distance from the addition. -/
@[blueprint "lem:constant-addition-match"
  (title := /-- Comparison with the target -/)
  (statement := /-- Let two nonempty matrices satisfy \cref{def:variance-profile,def:edge-bound} with common $C,p,\Phi$ and $L=1$. For the first matrix $s$ take a right edge of \cref{def:right-edge} and a critical point as in \cref{lem:constant-addition-certificate}. If the second is within row distance $r$ of $s+t/N$, its certified location differs from $x+tI_1(x)$ by at most $\Phi r$. -/)
  (proof := /-- Use \cref{lem:constant-addition-certificate,prop:right-edge-comparison}. -/)
  (latexEnv := "lemma")]
private theorem abs_criticalValue_sub_le (hs : IsVarianceProfile s C p 1)
    (hbound : EdgeBound s e Φ)
    (he : IsRightEdge s e γ) {x t : ℝ} (hx : e < x)
    (hcrit : t * (∫ y, 1 / (x - y) ^ 2 ∂densityOfStates s) = 1)
    {S : Matrix n n ℝ} {b r : ℝ} (hS : IsVarianceProfile S C p 1)
    (hb : EdgeBound S b Φ) (hr : ∀ i, ∑ j, |S i j - (s i j + t / Fintype.card n)| ≤ r) :
    |x + t * (∫ y, 1 / (x - y) ∂densityOfStates s) - b| ≤ Φ * r := by
  obtain ⟨c, hc⟩ := constantAddition_certificate hs hbound he hx hcrit
  obtain ⟨d, hd⟩ := hb
  rw [abs_sub_comm]
  exact abs_sub_le_of_certificates (T := Matrix.of fun i j ↦ s i j + t / Fintype.card n)
    hS.symm (fun i j ↦ by simp only [Matrix.of_apply, hs.symm i j]) d c hd hc hr

/-! ### The deterministic minimisation problem -/

/-- The unique exterior critical point, the minimum and its distance to a target edge.
The choice of the point and value is independent of the target. -/
@[blueprint "thm:right-edge-constant-addition"
  (title := /-- The centre after constant addition -/)
  (statement := /-- For fixed $C,p,\Phi$ with $p>0$ and a nonempty model $s_0$ of \cref{def:variance-profile,def:edge-bound,def:right-edge} with $L=1$ and edge $b$, let $I_j(x)=\int(x-y)^{-j}\,d\sigma(y)$ for its density of states. There are uniform $A\ge1,t_0>0$ such that for $0<t\le t_0$, $tI_2(x)=1$ has a unique solution $x>b$ with $t^2/A\le x-b\le At^2$. At $x$ the function $w+tI_1(w)$ has zero derivative and attains its minimum $E$ over $w>b$. For every target $s$ satisfying \cref{def:variance-profile,def:edge-bound} at $e$ with the same parameters and $\sum_j|s_{ij}-((s_0)_{ij}+t/N)|\le r$ for each $i$, we have $|E-e|\le\Phi r$. -/)
  (proof := /-- Use \cref{lem:constant-addition-bracket,lem:exterior-continuous,lem:exterior-decreasing} and the intermediate value theorem. Apply \cref{lem:exterior-deriv,lem:exterior-minimum,lem:constant-addition-match}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_rightEdge_constantAddition.{u} (C p Φ : ℝ) (hp : 0 < p) :
    ∃ A t₀ : ℝ, 1 ≤ A ∧ 0 < t₀ ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [Nonempty n] {s₀ : Matrix n n ℝ}
      {b g t : ℝ}, IsVarianceProfile s₀ C p 1 → EdgeBound s₀ b Φ → IsRightEdge s₀ b g →
      0 < t → t ≤ t₀ →
      let σ := densityOfStates s₀
      let f := fun w : ℝ ↦ w + t * ∫ y, 1 / (w - y) ∂σ
      ∃ x E : ℝ, b < x ∧ t ^ 2 / A ≤ x - b ∧ x - b ≤ A * t ^ 2 ∧
        t * (∫ y, 1 / (x - y) ^ 2 ∂σ) = 1 ∧
        (∀ w > b, t * (∫ y, 1 / (w - y) ^ 2 ∂σ) = 1 → w = x) ∧
        E = f x ∧ HasDerivAt f 0 x ∧ (∀ w > b, E ≤ f w) ∧
        ∀ {s : Matrix n n ℝ} {e r : ℝ},
          IsVarianceProfile s C p 1 → EdgeBound s e Φ →
          (∀ i, ∑ j, |s i j - (s₀ i j + t / Fintype.card n)| ≤ r) → |E - e| ≤ Φ * r := by
  obtain ⟨l, L, t₀, hl, hlL, ht₀, h⟩ := exists_forall_critical_bracket.{u} C p Φ hp
  let A := max 1 (max (1 / l ^ 2) (L ^ 2))
  refine ⟨A, t₀, le_max_left _ _, ht₀, ?_⟩
  intro n _ _ _ _ _ s₀ b g t hs hbound hb ht ht' σ f
  have hμ : ∀ᵐ y ∂σ, y ≤ b := by
    filter_upwards [Measure.support_mem_ae] with y hy using hb.isGreatest.2 hy
  have hleft : b < b + (l * t) ^ 2 := lt_add_of_pos_right _ (by positivity)
  have hle : b + (l * t) ^ 2 ≤ b + (L * t) ^ 2 := by gcongr
  obtain ⟨hlow, hupp⟩ := h hs hbound hb ht ht'
  have hc := (continuousOn_integral_one_div_sub_sq hμ).mono
    (show Icc (b + (l * t) ^ 2) (b + (L * t) ^ 2) ⊆ Ioi b from fun _ hw ↦ hleft.trans_le hw.1)
  obtain ⟨x, hx, hcrit⟩ := intermediate_value_Icc' hle (hc.const_mul t) ⟨hupp, hlow⟩
  have hbx := hleft.trans_le hx.1
  refine ⟨x, f x, hbx, ?_, ?_, hcrit, ?_, rfl, ?_,
    add_mul_integral_one_div_sub_le hμ hbx ht hcrit,
    abs_criticalValue_sub_le hs hbound hb hbx hcrit⟩
  · have hA : 1 / l ^ 2 ≤ A := le_max_of_le_right (le_max_left _ _)
    have hA' : 1 ≤ A * l ^ 2 := (div_le_iff₀ (by positivity)).1 hA
    rw [div_le_iff₀ (by unfold A; positivity)]
    calc
      _ ≤ A * l ^ 2 * t ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hA'
      _ = (l * t) ^ 2 * A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hx.1]) (by unfold A; positivity)
  · have hA : L ^ 2 ≤ A := le_max_of_le_right (le_max_right _ _)
    exact le_trans (by linarith [hx.2]) (mul_le_mul_of_nonneg_right hA (sq_nonneg t))
  · intro w hw hw'
    exact (strictAntiOn_integral_one_div_sub_sq hμ).injOn hw hbx
      (mul_left_cancel₀ ht.ne' (hw'.trans hcrit.symm))
  · have hd := (hasDerivAt_id' x).add ((hasDerivAt_integral_one_div_sub hμ hbx).2.const_mul t)
    simpa only [mul_neg, hcrit, add_neg_cancel] using! hd

end RandomMatrix

end

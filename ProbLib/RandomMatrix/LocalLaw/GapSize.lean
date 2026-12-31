/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.ErrorScale
public import ProbLib.QVE.MatrixStability
public import ProbLib.QVE.Measure
public import ProbLib.QVE.VarianceMatrix

import Architect
import ProbLib.QVE.Finite
import ProbLib.QVE.Shape.Gap
import ProbLib.RandomMatrix.LocalLaw.OutsideLaw

/-!
# The error scales of the local law in terms of gaps

The local law `RandomMatrix.exists_forall_localLaw` has an error in terms of the critical scale `ω` of the
cubic equation, and its form for the linear regime has an error in terms of the scale `A`. Here both
are bounded by explicit functions of the density of states.

Let `(a, b)` be an interval that does not meet the support of the density of states, let
`q = min {1, b - a} ^ (1 / 3)`, and let `v` be the average of `Im m`. Then `q + v ≤ D ω` if `Re z` is in `(a, b)` or
close to it. If `Re z` is in `(a, b)`, then the error in the linear regime is at most a constant times
`RandomMatrix.gapErrorSize` with `θ = (q + v) dist(z, supp)`. For `‖z‖ ≥ 2 √C + 2` the errors `1 / (√N ‖z‖)` and
`1 / (N ‖z‖)` are at most a constant times the errors of both forms.

The interval may be empty, `a = b = Re z`, and then `q = 0`. This is the case of a point that is not close to
a gap.

## Main definitions

* `RandomMatrix.gapErrorSize`: the error of the local law outside the spectrum.

## Main statements

* `RandomMatrix.exists_forall_gap_add_averageIm_le`: `q + v ≤ D ω`.
* `RandomMatrix.exists_forall_linearErrorSize_le`: the linear regime.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Theorem 1.7

## Tags

local law, density of states, spectral gap, quadratic vector equation
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory
open CubicEquation (errorSize linearErrorSize)

namespace RandomMatrix

universe u

/-- The error of averages in the local law outside the spectrum, `min {x ^ (-1 / 2), κ / x}` with
`κ = η / θ + 1 / (x √θ)`. Here `x = N η`, `η = Im z`, and `θ` is the distance of `z` to the spectrum times
`q + v`. If `θ = 0`, then `κ = 0` and the value is `0`; this case is not used. -/
@[blueprint "def:gap-error-size"
  (title := /-- The error outside the spectrum -/)
  (statement := /-- For $x,\eta,\theta>0$ let $e''(x,\eta,\theta)=\min\big\{x^{-1/2},\frac1x\big(\frac\eta\theta+\frac1{x\sqrt\theta}\big)\big\}$. -/)]
def gapErrorSize (x η θ : ℝ) : ℝ := min (√x)⁻¹ ((η / θ + (x * √θ)⁻¹) / x)

variable {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
  {s : Matrix n n ℝ} {C p Φ : ℝ} {L : ℕ} {z : ℂ}

omit [DecidableEq n] in
/-- The average of the imaginary part is positive in the upper half-plane. -/
@[blueprint "lem:matrix-average-im-pos"
  (title := /-- Positivity of the average -/)
  (statement := /-- If $N\ge1$ and $\operatorname{Im}z>0$, then $v(z)>0$ for the number of \cref{def:matrix-average-im}. -/)
  (proof := /-- $\operatorname{Im}m_i(z)>0$ for all $i$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = positivity
theorem averageIm_pos [Nonempty n] (s : Matrix n n ℝ) (hz : 0 < z.im) : 0 < averageIm s z := by
  rw [averageIm_eq s hz]
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  exact mul_pos (inv_pos.2 hN) (sum_pos
    (fun i _ ↦ (QVE.isSolution_solution s.toKernel measurable_zero hz).im_pos i) univ_nonempty)

/-- **The critical scale near a gap.** Let `(a, b)` be an interval that does not meet the support of the density
of states. If `Re z` is in `[a - δ, b + δ]`, then `min {1, b - a} ^ (1 / 3) + v ≤ D ω`. The constants depend only
on the parameters of the variance matrix. -/
@[blueprint "prop:gap-critical-scale"
  (title := /-- The critical scale near a gap -/)
  (statement := /-- For all $C,p,L,\Phi$ there are $\delta>0$ and $D\ge1$ with the following property. Let $s$ be an $N\times N$ matrix, $N\ge1$, with bounded solution, \cref{def:matrix-bounded-solution}, let $a\le b$ be such that $(a,b)$ does not meet the support of the density of states, \cref{def:matrix-density-of-states}, and let $\operatorname{Im}z>0$ and $a-\delta\le\operatorname{Re}z\le b+\delta$. Then $\min\{1,b-a\}^{1/3}+v(z)\le D\omega(z)$, \cref{def:matrix-average-im,def:matrix-critical-scale}. -/)
  (proof := /-- $v\le\omega$ by definition. For $a<b$ the bound of the first summand is \cref{thm:lower-bound-near-gap} for the profile of \cref{lem:matrix-bounded-solution-profile}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_gap_add_averageIm_le (C p Φ : ℝ) (L : ℕ) : ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧
    ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
      [Nonempty n] {s : Matrix n n ℝ}, IsVarianceProfileWithBoundedSolution s C p L Φ →
      ∀ {a b : ℝ} {z : ℂ}, a ≤ b → (∀ t ∈ Set.Ioo a b,
        t ∉ (densityOfStates s).support) → 0 < z.im →
        a - δ ≤ z.re → z.re ≤ b + δ →
        min 1 (b - a) ^ (3⁻¹ : ℝ) + averageIm s z ≤ D * criticalScale s z := by
  obtain ⟨δ, D, hδ, hD, h⟩ := QVE.exists_forall_min_rpow_le.{u} C.toNNReal 0 Φ (ENNReal.ofReal p) L
  refine ⟨δ, D + 1, hδ, by linarith, fun {n _ _ _ _ _ s} hs {a b z} hab hg hz h1 h2 ↦ ?_⟩
  have hv0 := averageIm_pos s hz
  have e : criticalScale s z = √(z.im / averageIm s z) + averageIm s z +
    |QVE.shapeSigma (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 z| := rfl
  have hv : averageIm s z ≤ criticalScale s z := by
    rw [e]
    linarith [Real.sqrt_nonneg (z.im / averageIm s z), abs_nonneg (QVE.shapeSigma
      (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 z)]
  have hω : 0 ≤ criticalScale s z := hv0.le.trans hv
  rcases hab.eq_or_lt with rfl | hab
  · rw [sub_self, min_eq_right zero_le_one, Real.zero_rpow (by norm_num), zero_add]
    exact hv.trans (le_mul_of_one_le_left hω (by linarith))
  have g := h hs.hasBoundedSolution_profile
  simp only [QVE.profileKernel_uniformOn] at g
  have g := g a b z hab hg hz h1 h2
  rw [← averageIm_eq_integral s hz, ← e] at g
  linarith

/-- The error in the linear regime, in terms of `θ`. -/
private theorem linearErrorSize_le_gapErrorSize {x η v A θ D : ℝ} (hx1 : 1 ≤ x) (hD : 1 ≤ D)
    (hv : 0 < v) (hA : 0 < A) (hθ : 0 < θ) (hvA : v ^ 2 ≤ A) (hxA : 1 ≤ A * x)
    (hvθ : v ≤ D * (η / √θ)) (hθA : √θ ≤ D * A) :
    linearErrorSize x v A ≤ 2 * D ^ 2 * gapErrorSize x η θ := by
  have hx : 0 < x := by linarith
  have hs : 0 < √θ := Real.sqrt_pos.2 hθ
  have hsx : 0 < √x := Real.sqrt_pos.2 hx
  have h2 : (1 : ℝ) ≤ D ^ 2 := one_le_pow₀ hD
  have hη : 0 < η := by
    have : 0 < D * (η / √θ) := hv.trans_le hvθ
    have := pos_of_mul_pos_right this (by linarith)
    exact (div_pos_iff_of_pos_right hs).1 this
  rw [gapErrorSize, mul_min_of_nonneg _ _ (by positivity), linearErrorSize, div_le_iff₀ hA]
  refine le_of_le_of_eq (b := min (2 * D ^ 2 * (√x)⁻¹ * A)
    (2 * D ^ 2 * ((η / θ + (x * √θ)⁻¹) / x) * A)) (le_min ?_ ?_) (min_mul_of_nonneg _ _ hA.le).symm
  · -- both terms are at most `A / √x`, because `1 ≤ A x` and `v ≤ √A`
    have hAx : 1 ≤ √A * √x := by
      rw [← Real.sqrt_mul hA.le]
      exact Real.one_le_sqrt.2 hxA
    have hvs : v ≤ √A := Real.le_sqrt_of_sq_le hvA
    have hsA : √A ^ 2 = A := Real.sq_sqrt hA.le
    have hxx : √x ^ 2 = x := Real.sq_sqrt hx.le
    have k1 : v / x ≤ (√x)⁻¹ * A := by
      rw [div_le_iff₀ hx]
      calc v ≤ √A * (√A * √x) := hvs.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hAx)
        _ = √A ^ 2 * √x := by ring
        _ = (√x)⁻¹ * √A ^ 2 * √x ^ 2 := by field_simp
        _ = _ := by rw [hsA, hxx]
    have k2 : (x ^ 2)⁻¹ ≤ (√x)⁻¹ * A := by
      have k3 : x⁻¹ ≤ (√x)⁻¹ :=
        inv_anti₀ hsx (Real.sqrt_le_iff.2 ⟨hx.le, by nlinarith⟩)
      calc (x ^ 2)⁻¹ = x⁻¹ * (1 / x) := by field_simp
        _ ≤ (√x)⁻¹ * A := by
          gcongr
          rwa [div_le_iff₀ hx]
    nlinarith [mul_pos (inv_pos.2 hsx) hA]
  · calc v / x + (x ^ 2)⁻¹ ≤ D * (η / √θ) / x + (x ^ 2)⁻¹ := by gcongr
      _ = (D * (η / θ) + 1 / (x * √θ)) / x * √θ := by
        have : θ = √θ ^ 2 := (Real.sq_sqrt hθ.le).symm
        rw [this, Real.sqrt_sq hs.le]
        field_simp
      _ ≤ (D * (η / θ) + D * (1 / (x * √θ))) / x * (D * A) := by
        gcongr
        exact le_mul_of_one_le_left (by positivity) hD
      _ = D ^ 2 * ((η / θ + (x * √θ)⁻¹) / x) * A := by ring
      _ ≤ _ := by
        have : 0 ≤ D ^ 2 * ((η / θ + (x * √θ)⁻¹) / x) * A := by positivity
        linarith

/-- **The linear regime outside the spectrum.** Let `(a, b)` be an interval that does not meet the support of
the density of states, let `Re z` be in `(a, b)`, and let `θ = (min {1, b - a} ^ (1 / 3) + v) dist(z, supp)`.
Then `√θ ≤ D A`, and the error of the linear regime is at most `D * gapErrorSize x (Im z) θ` if `x ≥ 1` and
`A x ≥ 1`. -/
@[blueprint "prop:gap-linear-scale"
  (title := /-- The linear regime outside the spectrum -/)
  (statement := /-- For all $C,p,L,\Phi$ there is $D\ge1$ with the following property. Let $s$ be an $N\times N$ matrix, $N\ge1$, with bounded solution, \cref{def:matrix-bounded-solution}, let $(a,b)$ be an interval that does not meet the support $\mathcal S$ of the density of states, \cref{def:matrix-density-of-states}, let $\operatorname{Im}z>0$, $\operatorname{Re}z\in(a,b)$ and $\theta=\big(\min\{1,b-a\}^{1/3}+v(z)\big)\operatorname{dist}(z,\mathcal S)$. Then $\theta>0$ and $\sqrt\theta\le DA(z)$, \cref{def:matrix-average-im,def:matrix-linear-scale}. If $x\ge1$ and $A(z)x\ge1$, then $\frac1A\big(\frac vx+\frac1{x^2}\big)\le De''(x,\operatorname{Im}z,\theta)$, \cref{def:cubic-linear-error-size,def:gap-error-size}. -/)
  (proof := /-- By \cref{thm:solution-above-gap} for the profile of \cref{lem:matrix-bounded-solution-profile}, $v\le D\frac{\operatorname{Im}z}{\sqrt\theta}$. Hence $\sqrt\theta\le D\frac{\operatorname{Im}z}v\le DA$, which gives the second bound in $e''$. The first bound follows from $v^2\le A$, \cref{lem:matrix-average-im-pos}, and $Ax\ge1$. -/)
  (latexEnv := "proposition")]
theorem exists_forall_linearErrorSize_le (C p Φ : ℝ) (L : ℕ) : ∃ D : ℝ, 1 ≤ D ∧
    ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
      [Nonempty n] {s : Matrix n n ℝ}, IsVarianceProfileWithBoundedSolution s C p L Φ →
      ∀ {a b : ℝ} {z : ℂ}, (∀ t ∈ Set.Ioo a b,
        t ∉ (densityOfStates s).support) → 0 < z.im →
        z.re ∈ Set.Ioo a b → ∀ {θ : ℝ}, θ = (min 1 (b - a) ^ (3⁻¹ : ℝ) + averageIm s z) *
          Metric.infDist z (Complex.ofReal '' (densityOfStates s).support) →
        0 < θ ∧ √θ ≤ D * linearScale s z ∧ ∀ {x : ℝ}, 1 ≤ x → 1 ≤ linearScale s z * x →
          linearErrorSize x (averageIm s z) (linearScale s z) ≤ D * gapErrorSize x z.im θ := by
  obtain ⟨D, hD, h⟩ :=
    QVE.exists_forall_integral_im_le_of_mem_gap.{u} C.toNNReal 0 Φ (ENNReal.ofReal p) L
  refine ⟨2 * D ^ 2, by nlinarith, fun {n _ _ _ _ _ s} hs {a b z} hg hz hzI θ hθ ↦ ?_⟩
  have hv0 := averageIm_pos s hz
  have g := h hs.hasBoundedSolution_profile
  simp only [QVE.profileKernel_uniformOn] at g
  have g := g a b z hg hz hzI
  rw [← averageIm_eq_integral s hz, ← hθ] at g
  have hσ := abs_nonneg (QVE.shapeSigma (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 z)
  have hAe : linearScale s z = z.im / averageIm s z + averageIm s z * (averageIm s z +
    |QVE.shapeSigma (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 z|) := rfl
  set σ := |QVE.shapeSigma (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 z|
  set v := averageIm s z
  have hθ0 : 0 < θ := by
    have h1 : 0 < z.im / √θ := by
      refine pos_of_mul_pos_right (hv0.trans_le g) (by linarith)
    exact Real.sqrt_pos.1 ((div_pos_iff_of_pos_left hz).1 h1)
  have hs0 : 0 < √θ := Real.sqrt_pos.2 hθ0
  have hb : 0 < z.im / v := div_pos hz hv0
  have hA0 : 0 < linearScale s z := by rw [hAe]; positivity
  have hbA : z.im / v ≤ linearScale s z := by rw [hAe]; exact le_add_of_nonneg_right (by positivity)
  have hvA : v ^ 2 ≤ linearScale s z := by
    rw [hAe]
    nlinarith [mul_nonneg hv0.le hσ]
  have hθA : √θ ≤ D * linearScale s z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hbA (by linarith))
    rw [← mul_div_assoc, le_div_iff₀ hv0, mul_comm, ← le_div_iff₀ hs0, mul_div_assoc]
    exact g
  refine ⟨hθ0, hθA.trans (mul_le_mul_of_nonneg_right (by nlinarith) hA0.le), fun {x} hx hxA ↦ ?_⟩
  exact linearErrorSize_le_gapErrorSize hx hD hv0 hA0 hθ0 hvA hxA g hθA

omit [DecidableEq n] in
/-- **The errors for large spectral parameters.** For `‖z‖ ≥ 2 √C + 2` the errors `1 / (√N ‖z‖)` for the entries
and `1 / (N ‖z‖)` for averages are at most a constant times the errors in terms of a gap. Here `q` stands for
`min {1, b - a} ^ (1 / 3)`, and `d` for the distance to the spectrum. -/
@[blueprint "lem:gap-errors-large-parameter"
  (title := /-- The errors for large spectral parameters -/)
  (statement := /-- Let $0\le s_{ij}\le C/N$ with $N\ge1$, let $|z|\ge2\sqrt C+2$, $\operatorname{Im}z>0$ and $x=N\operatorname{Im}z\ge1$, and let $0\le q\le1$. Then $\frac1{\sqrt N|z|}\le2\sqrt{\frac{v(z)}x}$ with the number of \cref{def:matrix-average-im}, $\frac1{N|z|}\le2\min\{x^{-1/2},\frac1{(q+v)x}\}$, and $\frac1{N|z|}\le4e''(x,\operatorname{Im}z,(q+v)d)$ for $0<d\le2|z|$, \cref{def:gap-error-size}. -/)
  (proof := /-- $\frac{\operatorname{Im}z}{4|z|^2}\le v\le1$ by \cref{lem:average-im-away-ge,lem:matrix-stability-away}, and $\operatorname{Im}z\le|z|$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = comparison of explicit error bounds
theorem inv_mul_norm_le_of_le_norm [Nonempty n] (hs : ∀ a b, 0 ≤ s a b) (hC : IsFlat s C)
    (hsymm : ∀ a b, s a b = s b a) (hz : 0 < z.im) (hR : 2 * √C + 2 ≤ ‖z‖)
    (hx : 1 ≤ Fintype.card n * z.im) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (√(Fintype.card n) * ‖z‖)⁻¹ ≤ 2 * √(averageIm s z / (Fintype.card n * z.im)) ∧
      (Fintype.card n * ‖z‖)⁻¹ ≤ 2 * errorSize (Fintype.card n * z.im) (q + averageIm s z) ∧
      ∀ {d : ℝ}, 0 < d → d ≤ 2 * ‖z‖ → (Fintype.card n * ‖z‖)⁻¹ ≤
        4 * gapErrorSize (Fintype.card n * z.im) z.im ((q + averageIm s z) * d) := by
  classical
  obtain ⟨_, _, _, _, hst⟩ := exists_forall_isLinearlyStable_of_le_norm.{u} C
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hz0 : 0 < ‖z‖ := by linarith [Real.sqrt_nonneg C]
  have hv := averageIm_pos s hz
  have hb := (hst hs hC hsymm hz (by linarith)).isBoundedSolution hz
  have hv1 : averageIm s z ≤ 1 := by
    rw [averageIm_eq s hz, inv_mul_le_iff₀ hN, mul_one]
    calc _ ≤ ∑ _i : n, (1 : ℝ) := sum_le_sum fun i _ ↦
          (Complex.im_le_norm _).trans (hb.norm_le i)
      _ = _ := by simp
  have hv2 := im_div_le_average_im_solution hs hC hz (by linarith)
  rw [← averageIm_eq s hz] at hv2
  have hzn : z.im ≤ ‖z‖ := Complex.im_le_norm z
  set v := averageIm s z
  set N : ℝ := (Fintype.card n : ℝ)
  have hx0 : 0 < N * z.im := by positivity
  have hinv : (N * ‖z‖)⁻¹ ≤ (N * z.im)⁻¹ := by gcongr
  have hsq : (N * z.im)⁻¹ ≤ (√(N * z.im))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.2 hx0) (Real.sqrt_le_iff.2 ⟨hx0.le, by nlinarith⟩)
  have hsq0 : 0 ≤ (√(N * z.im))⁻¹ := by positivity
  refine ⟨?_, ?_, fun {d} hd hd2 ↦ ?_⟩
  · have h1 : ((√N * ‖z‖)⁻¹ / 2) ^ 2 ≤ v / (N * z.im) := by
      calc _ = z.im / (4 * ‖z‖ ^ 2) / (N * z.im) := by
            rw [div_pow, inv_pow, mul_pow, Real.sq_sqrt hN.le]
            field_simp
            norm_num
        _ ≤ _ := by gcongr
    linarith [Real.le_sqrt_of_sq_le h1]
  · rw [errorSize, mul_min_of_nonneg _ _ zero_le_two]
    refine le_min (hinv.trans (hsq.trans (by linarith))) (hinv.trans ?_)
    rw [mul_inv (q + v), ← mul_assoc]
    refine le_mul_of_one_le_left (by positivity) ?_
    rw [← div_eq_mul_inv, one_le_div₀ (by positivity)]
    linarith
  · rw [gapErrorSize, mul_min_of_nonneg _ _ (by norm_num)]
    refine le_min (hinv.trans (hsq.trans (by linarith))) ?_
    have hqv : 0 < q + v := by positivity
    calc (N * ‖z‖)⁻¹ = 4 * (z.im / (2 * (2 * ‖z‖)) / (N * z.im)) := by field_simp; norm_num
      _ ≤ 4 * (z.im / ((q + v) * d) / (N * z.im)) := by
        gcongr
        linarith
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)

end RandomMatrix

end

end

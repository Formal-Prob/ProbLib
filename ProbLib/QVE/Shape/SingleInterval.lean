/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Cubic.Regularity

import Architect
import ProbLib.Analysis.Cubic.CubeRoot
import ProbLib.Analysis.Cubic.ShapeAsymptotics
import ProbLib.Analysis.Cubic.SquareRootBranch
import ProbLib.QVE.Cubic.UpperHalfPlane
import ProbLib.QVE.Regularity.Density
import ProbLib.QVE.Shape.ComponentExpansion
import ProbLib.QVE.Shape.Data
import ProbLib.QVE.Shape.EdgeExpansion
import ProbLib.QVE.Shape.SolutionBranch
import ProbLib.QVE.Shape.Support
import ProbLib.QVE.Shape.Zeros
import ProbLib.QVE.Stability

/-!
# Densities supported on one interval

For a primitive profile with bounded solution, sufficiently connected data give
a single interval of support with square root decay at both ends.
The connectivity condition rules out a split of the data `(a x, S x)` into two
separated sets in `ℝ × L¹(π)`. At small density it forces the real part of the
solution to have one sign. This keeps `σ` away from zero, excludes gaps and interior
zeros, and makes the quadratic term dominate the cubic equation.

## Main statements

* `QVE.exists_forall_le_abs_shapeSigma`: `σ` is bounded away from zero where the density is small.
* `QVE.exists_forall_support_eq_Icc_and_im_bounds`: the support is one interval, and the shape of the
  density.
* `QVE.exists_abs_sub_add_integral_le_of_tendsto`: the hypothesis for connected index spaces.

## Differences from the reference

The hypothesis (2.27) in the reference is a supremum over all measurable subsets of `X`. For the empty set the
infimum there is `+∞`, so the hypothesis cannot hold. Here the sets `∅` and `X` are excluded: for every
measurable `B` with `∅ ≠ B ≠ X` there are `x ∈ B` and `y ∉ B` such that `|a x - a y| + ∫ |S x u - S y u| dπ(u)`
is at most a small constant. A possible extension, which is not proved here, is to ask this only for the sets with
`κ ≤ π(B) ≤ 1 - κ` for a small constant `κ > 0`. The expansions at the two ends hold at every distance.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.11.

## Tags

quadratic vector equation, spectral edge, square root, density of states
-/

public section

open MeasureTheory ProbabilityTheory Set Complex CubicEquation
open scoped ENNReal NNReal Topology

namespace QVE

universe u

/-! ### The sign of the real part -/

section Sign

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
  {S : X → X → ℝ} {M : ℝ≥0} {a : X → ℝ}

/-- The real part of a solution with a small imaginary part has one sign if the data cannot be split. -/
@[blueprint "lem:real-part-one-sign"
  (title := /-- The real part has one sign -/)
  (statement := /-- Let $C,P\ge1$, let $S$ be a profile, \cref{def:qve-profile}, and $m$ a solution bounded by $P$ at a real point, \cref{def:qve-bounded-solution}, with $|m_x|\ge C^{-1}$ and $\operatorname{Im}m_x\le\frac1{2C}$ for all $x$. Let $2CP^3\xi<1$, and suppose that for every measurable $B$ with $\emptyset\ne B\ne X$ there are $x\in B$ and $y\notin B$ with $|a_x-a_y|+\int|S_{xu}-S_{yu}|\,\pi(du)\le\xi$. Then there is a sign $i\in\{1,-1\}$ with $i\operatorname{Re}m_x\ge\frac1{2C}$ for all $x$. -/)
  (proof := /-- We have $|\operatorname{Re}m_x|\ge\frac1{2C}$. Let $B=\{\operatorname{Re}m>0\}$ and suppose that $\emptyset\ne B\ne X$. Take $x\in B$ and $y\notin B$ as in the hypothesis. Then $|m_x-m_y|\ge C^{-1}$. By the equation $m_x-m_y=m_xm_y\bigl(a_x-a_y+\int(S_{xu}-S_{yu})m_u\,\pi(du)\bigr)$, so $|m_x-m_y|\le P^3\xi$, a contradiction. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_le_mul_re (hS : IsProfile π S M) {t C P ξ : ℝ} {m : X → ℂ}
    (hC : 1 ≤ C) (hP : 1 ≤ P) (hm : IsBoundedSolution (profileKernel π S) a P t m)
    (hmc : ∀ x, C⁻¹ ≤ ‖m x‖)
    (hmi : ∀ x, (m x).im ≤ C⁻¹ / 2) (hξ : 2 * C * P ^ 3 * ξ < 1)
    (hconn : ∀ B : Set X, MeasurableSet B → B.Nonempty → Bᶜ.Nonempty →
      ∃ x ∈ B, ∃ y ∈ Bᶜ, |a x - a y| + ∫ u, |S x u - S y u| ∂π ≤ ξ) :
    ∃ i : ℝ, (i = 1 ∨ i = -1) ∧ ∀ x, C⁻¹ / 2 ≤ i * (m x).re := by
  have hC0 : 0 < C := by linarith
  have hre (x) : C⁻¹ / 2 ≤ |(m x).re| := by
    have := norm_le_abs_re_add_abs_im (m x)
    rw [abs_of_nonneg (hm.im_nonneg x)] at this
    linarith [hmc x, hmi x]
  rcases (({x | 0 < (m x).re} : Set X)ᶜ).eq_empty_or_nonempty with h | h
  · refine ⟨1, .inl rfl, fun x ↦ ?_⟩
    have : 0 < (m x).re := by
      by_contra hx
      exact (h ▸ (show x ∈ ({x | 0 < (m x).re} : Set X)ᶜ from hx) : x ∈ (∅ : Set X))
    rw [one_mul]; exact (hre x).trans_eq (abs_of_pos this)
  rcases ({x | 0 < (m x).re} : Set X).eq_empty_or_nonempty with h' | h'
  · refine ⟨-1, .inr rfl, fun x ↦ ?_⟩
    have : (m x).re ≤ 0 := by
      by_contra hx
      exact (h' ▸ (show x ∈ ({x | 0 < (m x).re} : Set X) from not_le.1 hx) : x ∈ (∅ : Set X))
    rw [neg_one_mul]; exact (hre x).trans_eq (abs_of_nonpos this)
  exfalso
  obtain ⟨x, hx, y, hy, hxy⟩ := hconn _
    (measurableSet_lt measurable_const (measurable_re.comp hm.measurable)) h' h
  have hi (x) : Integrable (fun u ↦ S x u • m u) π :=
    hS.integrable_smul (.of_bound hm.measurable.aestronglyMeasurable P (.of_forall hm.norm_le)) x
  have hiS (x) : Integrable (S x) π := by
    simpa using hS.integrable_smul (memLp_const (1 : ℝ)) x
  have h1 : (m x - m y) = (m x * m y) * ((a x - a y : ℝ) + ∫ u, (S x u - S y u) • m u ∂π) := by
    have e1 := hm.neg_inv_eq x
    have e2 := hm.neg_inv_eq y
    rw [hS.integral_profileKernel, Pi.zero_apply, add_zero] at e1 e2
    simp only [sub_smul]
    rw [integral_sub (hi x) (hi y)]
    have e3 : ((a x - a y : ℝ) : ℂ) + (∫ u, S x u • m u ∂π - ∫ u, S y u • m u ∂π) =
        -(m x)⁻¹ - -(m y)⁻¹ := by rw [e1, e2]; push_cast; ring
    have := hm.ne_zero x
    have := hm.ne_zero y
    rw [e3]; field_simp; ring
  have h2 : ‖∫ u, (S x u - S y u) • m u ∂π‖ ≤ P * ∫ u, |S x u - S y u| ∂π := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (((hiS x).sub (hiS y)).abs.const_mul P)
      (.of_forall fun u ↦ ?_)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hm.norm_le u) (abs_nonneg _)
  have h3 : ‖m x - m y‖ ≤ P * P * (P * ξ) := by
    rw [h1]
    refine norm_mul_le_of_le (norm_mul_le_of_le (hm.norm_le x) (hm.norm_le y))
      ((norm_add_le_of_le (norm_real _).le h2).trans ?_)
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (a x - a y)]
  have h4 : C⁻¹ ≤ ‖m x - m y‖ := by
    refine le_trans ?_ (re_le_norm _)
    have g1 := (hre x).trans_eq (abs_of_pos hx)
    have g2 := (hre y).trans_eq (abs_of_nonpos (not_lt.1 hy))
    rw [sub_re]; linarith
  have h5 := mul_le_mul_of_nonneg_left (h4.trans h3) hC0.le
  rw [mul_inv_cancel₀ hC0.ne'] at h5
  have h6 : 0 ≤ C * P ^ 3 * ξ := by nlinarith
  nlinarith

/-- If the real part has one sign and is bounded below, then so is the coefficient `σ`. -/
@[blueprint "lem:cubic-sigma-lower-one-sign"
  (title := /-- Lower bound for $\sigma$ -/)
  (statement := /-- Let $f$ be a Perron function with constant $C$, \cref{def:perron-function}, and $m$ measurable with $C^{-1}\le|m|\le P$ and $i\operatorname{Re}m\ge\frac1{2C}$ for a sign $i$. Then $|\sigma|\ge\frac1{2PC^4}$ for the coefficient $\sigma$ of \cref{def:qve-cubic-sigma}. -/)
  (proof := /-- $i\sigma=\int\frac{i\operatorname{Re}m}{|m|}f^3\,d\pi$ and $f\ge C^{-1}$. -/)
  (latexEnv := "lemma")]
private theorem le_abs_cubicSigma {C P i : ℝ} {k : X → X → ℝ} {f : X → ℝ} {m : X → ℂ}
    (hf : IsPerronFunction π k f C) (hm : Measurable m) (hmc : ∀ x, C⁻¹ ≤ ‖m x‖)
    (hmP : ∀ x, ‖m x‖ ≤ P) (hi : i = 1 ∨ i = -1) (h : ∀ x, C⁻¹ / 2 ≤ i * (m x).re) :
    C⁻¹ / 2 / P * C⁻¹ ^ 3 ≤ |cubicSigma π m f| := by
  have hC : 0 < C := by linarith [hf.one_le]
  have h1 (x) : ‖(m x).re / ‖m x‖‖ ≤ 1 := by
    rw [norm_div, norm_norm, Real.norm_eq_abs]
    exact div_le_one_of_le₀ (abs_re_le_norm _) (norm_nonneg _)
  have h2 (x) : ‖f x ^ 3‖ ≤ C ^ 3 := by
    rw [Real.norm_of_nonneg (pow_nonneg (hf.pos_and_norm_le x).1.le 3)]
    exact pow_le_pow_left₀ (hf.pos_and_norm_le x).1.le (hf.le x) 3
  have hint : Integrable (fun x ↦ i * ((m x).re / ‖m x‖ * f x ^ 3)) π :=
    (Integrable.of_bound (((measurable_re.comp hm).div hm.norm).mul
      (hf.measurable.pow_const 3)).aestronglyMeasurable (1 * C ^ 3)
      (.of_forall fun x ↦ norm_mul_le_of_le (h1 x) (h2 x))).const_mul i
  have h3 : C⁻¹ / 2 / P * C⁻¹ ^ 3 ≤ i * cubicSigma π m f := by
    rw [cubicSigma, ← integral_const_mul]
    have h4 := integral_mono (integrable_const (C⁻¹ / 2 / P * C⁻¹ ^ 3)) hint fun x ↦ ?_
    · rwa [integral_const, probReal_univ, one_smul] at h4
    have h0 : 0 < ‖m x‖ := (inv_pos.2 hC).trans_le (hmc x)
    calc _ ≤ i * (m x).re / ‖m x‖ * f x ^ 3 := by
          have h5 : 0 ≤ i * (m x).re := (by positivity : (0 : ℝ) ≤ C⁻¹ / 2).trans (h x)
          gcongr
          exacts [h x, hmP x, hf.inv_le x]
      _ = _ := by ring
  refine h3.trans ((le_abs_self _).trans_eq ?_)
  rcases hi with rfl | rfl <;> simp

end Sign

/-- **The coefficient `σ` does not vanish where the density is small.** Suppose that every partition of `X`
into two non-empty measurable sets has points `x`, `y` in the two parts such that
`|a x - a y| + ∫ |S x u - S y u| dπ(u) ≤ ξ`, where `ξ` is small. If the average of the density at `t` is at most `ε`,
then `|σ(t)| ≥ c`. If `X` has only trivial measurable sets, the hypothesis is empty. -/
@[blueprint "thm:sigma-lower-connected"
  (title := /-- The coefficient $\sigma$ does not vanish -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there are $\varepsilon,\xi,c>0$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Suppose that for every measurable $B$ with $\emptyset\ne B\ne X$ there are $x\in B$ and $y\notin B$ with $|a_x-a_y|+\int|S_{xu}-S_{yu}|\,\pi(du)\le\xi$. Let $t\in[-R,R]$ and $V(t)=\int\operatorname{Im}\hat m(t)\,d\pi$ for the extended solution, \cref{def:qve-extended-solution}. If $V(t)\le\varepsilon$, then $|\sigma(t)|\ge c$ for $\sigma$ of \cref{def:shape-sigma}. -/)
  (proof := /-- By \cref{prop:saturated-perron-uniform,thm:qve-extended-solves,prop:qve-bounds} the hypotheses of \cref{lem:real-part-one-sign,lem:cubic-sigma-lower-one-sign} hold with uniform constants. -/)
  (latexEnv := "theorem")]
theorem exists_forall_le_abs_shapeSigma (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ ε ξ c : ℝ, 0 < ε ∧ 0 < ξ ∧ 0 < c ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      (∀ B : Set X, MeasurableSet B → B.Nonempty → Bᶜ.Nonempty →
        ∃ x ∈ B, ∃ y ∈ Bᶜ, |a x - a y| + ∫ u, |S x u - S y u| ∂π ≤ ξ) →
      ∀ t : ℝ, |t| ≤ R → ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π ≤ ε →
        c ≤ |shapeSigma π S a t| := by
  obtain ⟨C, hC, hpf⟩ := exists_forall_isPerronFunction_saturatedPerron.{u} M A Φ R ρ L
  obtain ⟨B, hB, hbd⟩ := exists_forall_isBoundedSolution_bounds.{u} M A (|Φ| + 1) ρ L
  have hC0 : 0 < C := by linarith
  have hP : 1 ≤ |Φ| + 1 := by linarith [abs_nonneg Φ]
  refine ⟨C⁻¹ / 2 / B, (4 * C * (|Φ| + 1) ^ 3)⁻¹, C⁻¹ / 2 / (|Φ| + 1) * C⁻¹ ^ 3, by positivity,
    by positivity, by positivity, ?_⟩
  intro X _ π _ S a hQ hconn t htR hv
  have hm : IsBoundedSolution (profileKernel π S) a (|Φ| + 1) t
      (extendedSolution (profileKernel π S) a t) :=
    { isBoundedSolution_extendedSolution hQ trivial (z := t) (by simp) with
      norm_le := fun x ↦ ((isBoundedSolution_extendedSolution hQ trivial (z := t)
        (by simp)).norm_le x).trans (by linarith [le_abs_self Φ]) }
  obtain ⟨hc, hf⟩ := hpf hQ t trivial (by simp) ((norm_real t).trans_le htR)
  obtain ⟨i, hi, h⟩ := exists_forall_le_mul_re hQ.isProfile hC hP hm hc
    (fun x ↦ ((hbd hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le hm x).2.2.2).trans (by
      rwa [le_div_iff₀ (by linarith), mul_comm] at hv)) (by field_simp; norm_num) hconn
  exact le_abs_cubicSigma hf hm.measurable hc hm.norm_le hi h

/-! ### One interval -/

/-- A finite disjoint union of intervals is one of the intervals, or there is a gap between two of them. -/
@[blueprint "lem:union-intervals-gap"
  (title := /-- One interval or a gap -/)
  (statement := /-- Let $s$ be a finite set of pairwise disjoint intervals $[p_1,p_2]$ with $p_1\le p_2$, let $K$ be the union and $p\in s$. Then $K=[p_1,p_2]$, or there are $p,q\in s$ with $p_2<q_1$ such that $(p_2,q_1)$ does not meet $K$. -/)
  (proof := /-- If there are $p,q\in s$ with $p_2<q_1$, take $q$ with the smallest $q_1$. An interval that meets $(p_2,q_1)$ starts at or before $p_2$, so it contains $p_2$ and is $[p_1,p_2]$, a contradiction. Otherwise any two intervals of $s$ intersect, so $s$ has one element. -/)
  (latexEnv := "lemma")]
private theorem eq_Icc_or_exists_gap {s : Finset (ℝ × ℝ)} (hle : ∀ p ∈ s, p.1 ≤ p.2)
    (hdisj : (s : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Icc p.1 p.2) {p : ℝ × ℝ} (hp : p ∈ s) :
    ⋃ p ∈ s, Icc p.1 p.2 = Icc p.1 p.2 ∨ ∃ p ∈ s, ∃ q ∈ s, p.2 < q.1 ∧
      ∀ r ∈ Ioo p.2 q.1, r ∉ ⋃ p ∈ s, Icc p.1 p.2 := by
  by_cases hno : ∃ p ∈ s, ∃ q ∈ s, p.2 < q.1
  · right
    obtain ⟨p, hp, q, hq, hpq⟩ := hno
    obtain ⟨q, hq, hmin⟩ := (s.filter fun q ↦ p.2 < q.1).exists_min_image (fun q ↦ q.1)
      ⟨q, Finset.mem_filter.2 ⟨hq, hpq⟩⟩
    obtain ⟨hq, hpq⟩ := Finset.mem_filter.1 hq
    refine ⟨p, hp, q, hq, hpq, fun r hr ↦ ?_⟩
    rw [mem_iUnion₂]
    rintro ⟨q', hq', hr'⟩
    rcases lt_or_ge p.2 q'.1 with h1 | h1
    · linarith [hmin q' (Finset.mem_filter.2 ⟨hq', h1⟩), hr'.1, hr.2]
    · have : q' = p := by
        by_contra hne
        exact Set.disjoint_left.1 (hdisj hq' hp hne)
          (show p.2 ∈ Icc q'.1 q'.2 from ⟨h1, hr.1.le.trans hr'.2⟩) (right_mem_Icc.2 (hle p hp))
      rw [this] at hr'
      exact hr'.2.not_gt hr.1
  · left
    push Not at hno
    refine (iUnion₂_subset fun q hq ↦ ?_).antisymm
      (subset_biUnion_of_mem (u := fun p : ℝ × ℝ ↦ Icc p.1 p.2) hp)
    have : q = p := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hq hp hne)
        (show max q.1 p.1 ∈ Icc q.1 q.2 from ⟨le_max_left _ _, max_le (hle q hq) (hno q hq p hp)⟩)
        ⟨le_max_right _ _, max_le (hno p hp q hq) (hle p hp)⟩
    rw [this]

/-- **One interval.** If `σ` does not vanish at the zeros of the density, then the support is one interval, and
the density is positive inside. The length of the interval is bounded below. -/
@[blueprint "prop:support-one-interval"
  (title := /-- The support is one interval -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $\ell>0$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $V(t)=\int\operatorname{Im}\hat m(t)\,d\pi$ for the extended solution, \cref{def:qve-extended-solution}, and suppose that $\sigma(t)\ne0$, \cref{def:shape-sigma}, for all $|t|\le|A|+2\sqrt M$ with $V(t)=0$. Then the support of the density of states, \cref{def:density-of-states}, is an interval $[\alpha,\beta]$ with $\beta-\alpha\ge\ell$, $V(\alpha)=V(\beta)=0$, $\sigma(\alpha)>0>\sigma(\beta)$, and $V>0$ on $(\alpha,\beta)$. -/)
  (proof := /-- By \cref{thm:support-finite-union} the support is a finite union of disjoint intervals of length at least $\ell$ with $\sigma>0$ at the left ends and $\sigma<0$ at the right ends. Suppose there is more than one. By \cref{lem:union-intervals-gap} there is a gap. On the gap $V=0$, \cref{thm:shape-data-exists}, and $\sigma$ is continuous, \cref{thm:saturated-holder,lem:continuous-of-cube-root}, and changes its sign, so it has a zero, a contradiction. The support is bounded by \cref{lem:density-of-states-support-interval}. If $V(t)=0$ for an interior point $t$, then $\sigma(t)=0$ by \cref{lem:shape-data-interior-zero}, a contradiction. -/)
  (latexEnv := "proposition")]
theorem exists_forall_support_eq_Icc (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      (∀ t : ℝ, |t| ≤ |A| + 2 * √M →
        ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π = 0 → shapeSigma π S a t ≠ 0) →
      ∃ α β : ℝ, α + ℓ ≤ β ∧ (densityOfStates (profileKernel π S) a π).support = Icc α β ∧
        (∫ x, (extendedSolution (profileKernel π S) a α x).im ∂π = 0 ∧ 0 < shapeSigma π S a α) ∧
        (∫ x, (extendedSolution (profileKernel π S) a β x).im ∂π = 0 ∧ shapeSigma π S a β < 0) ∧
        ∀ t ∈ Ioo α β, 0 < ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π := by
  obtain ⟨ℓ, N, hℓ, h⟩ := exists_forall_support_eq_biUnion_Icc.{u} M A Φ ρ L
  obtain ⟨C, -, hC⟩ := exists_forall_abs_saturated_sub_le.{u} M A Φ (|A| + 2 * √M) ρ L
  obtain ⟨_, _, -, -, hd⟩ := exists_forall_isShapeData.{u} M A Φ ρ L
  refine ⟨ℓ, hℓ, fun {X _ π _ S a} hQ hσ ↦ ?_⟩
  obtain ⟨s, -, hsl, hdisj, hsupp, hends⟩ := h hQ
  have hdat := hd hQ
  have hle := support_densityOfStates_subset hQ.isProfile hQ.measurable hQ.abs_le
  have hmem {p : ℝ × ℝ} (hp : p ∈ s) : Icc p.1 p.2 ⊆
      (densityOfStates (profileKernel π S) a π).support := by
    rw [hsupp]; exact subset_biUnion_of_mem (u := fun p : ℝ × ℝ ↦ Icc p.1 p.2) hp
  have hpl (p) (hp : p ∈ s) : p.1 ≤ p.2 := by linarith [hsl p hp]
  obtain ⟨t₀, ht₀⟩ := hdat.support_nonempty
  rw [hsupp, mem_iUnion₂] at ht₀
  obtain ⟨p, hp, -⟩ := ht₀
  rcases eq_Icc_or_exists_gap hpl hdisj hp with hK | ⟨p, hp, q, hq, hpq, hout⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hends p hp
    refine ⟨p.1, p.2, hsl p hp, hsupp.trans hK, ⟨h1, h2⟩, ⟨h3, h4⟩, fun t ht ↦ ?_⟩
    refine (hdat.nonneg t (by simp)).lt_of_ne' fun h0 ↦ ?_
    have htK := hle (hmem hp (Ioo_subset_Icc_self ht))
    refine hσ t (abs_le.2 htK) h0 (hdat.sigma_eq_zero_of_mem_interior ?_ h0)
    rwa [hsupp, hK, interior_Icc]
  · exfalso
    have hR {r : ℝ} (hr : r ∈ Icc p.2 q.1) : |r| ≤ |A| + 2 * √M := abs_le.2
      ⟨(hle (hmem hp (right_mem_Icc.2 (hpl p hp)))).1.trans hr.1,
        hr.2.trans (hle (hmem hq (left_mem_Icc.2 (hpl q hq)))).2⟩
    have hcont : ContinuousOn (fun t : ℝ ↦ shapeSigma π S a t) (Icc p.2 q.1) := fun t ht ↦ by
      refine continuousWithinAt_of_norm_sub_le (C := C) ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have := (hC hQ r t trivial trivial (by simp) (by simp) ((norm_real r).trans_le (hR hr))
        ((norm_real t).trans_le (hR ht))).2.2
      rwa [← ofReal_sub, norm_real] at this
    obtain ⟨-, hσq, -⟩ := hends q hq
    obtain ⟨-, -, hvp, hσp⟩ := hends p hp
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hpq.le hcont ⟨hσp.le, hσq.le⟩
    refine hσ r (hR hr) ?_ hr0
    rcases eq_or_lt_of_le hr.1 with h1 | h1
    · rw [← h1]; exact hvp
    rcases eq_or_lt_of_le hr.2 with h2 | h2
    · rw [h2]; exact (hends q hq).1
    exact hdat.eq_zero r (hsupp ▸ hout r ⟨h1, h2⟩)

/-! ### The shape of the density -/

/-- The lower bound for the density inside the support. -/
@[blueprint "lem:single-interval-bulk"
  (title := /-- Lower bound inside the support -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ and $\varepsilon_0,c_0>0$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Suppose that $|\sigma(t)|\ge c_0$, \cref{def:shape-sigma}, for all $|t|\le|A|+2\sqrt M$ with $V(t)\le\varepsilon_0$, where $V(t)=\int\operatorname{Im}\hat m(t)\,d\pi$ for the extended solution, \cref{def:qve-extended-solution}. Let the support of the density of states, \cref{def:density-of-states}, be $[\alpha,\beta]$, and $V>0$ on $(\alpha,\beta)$. If $d\ge0$ and $\alpha+d\le t\le\beta-d$, then $d^{1/2}\le CV(t)$. -/)
  (proof := /-- The density is nonnegative by \cref{thm:qve-extended-solves}. If $V(t)$ is not small, this holds because $d$ is bounded, \cref{lem:density-of-states-support-interval}. Otherwise $|\sigma(t)|\ge c_0$ is at least a large multiple of $V(t)$. By \cref{thm:zero-near-point} there is a zero $e$ of $V$ in the support at distance at most a multiple of $V(t)^2$, since $\sigma$ is bounded, \cref{lem:shape-sigma-bounded}. It is $\alpha$ or $\beta$, so $d\le|t-e|$. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_sqrt_le_integral_im (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) {ε₀ c₀ : ℝ}
    (hε₀ : 0 < ε₀) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      (∀ t : ℝ, |t| ≤ |A| + 2 * √M →
        ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π ≤ ε₀ → c₀ ≤ |shapeSigma π S a t|) →
      ∀ α β : ℝ, (densityOfStates (profileKernel π S) a π).support = Icc α β →
        (∀ t ∈ Ioo α β, 0 < ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π) →
        ∀ t d : ℝ, 0 ≤ d → α + d ≤ t → t ≤ β - d →
          √d ≤ C * ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π := by
  obtain ⟨ε, K, D, hε, hK, hD, hz⟩ := exists_forall_exists_zero.{u} M A Φ ρ L
  obtain ⟨B, hB, hσB⟩ := exists_forall_abs_shapeSigma_le.{u} M A Φ (|A| + 2 * √M) ρ L
  set R := |A| + 2 * √M
  have hR : 0 ≤ R := by positivity
  set ε₁ := min (min ε ε₀) (c₀ / K)
  have hε₁ : 0 < ε₁ := by positivity
  have hDB : 1 ≤ D * B := one_le_mul_of_one_le_of_one_le hD hB
  refine ⟨D * B + (R + 1) / ε₁, by linarith [show 0 ≤ (R + 1) / ε₁ by positivity], ?_⟩
  intro X _ π _ S a hQ hσ α β hsupp hpos t d hd hα hβ
  have hle := support_densityOfStates_subset hQ.isProfile hQ.measurable hQ.abs_le
  rw [hsupp] at hle
  have hv0 (t : ℝ) : 0 ≤ ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π :=
    integral_nonneg fun x ↦
      (isBoundedSolution_extendedSolution hQ trivial (z := t) (by simp)).im_nonneg x
  rcases hd.eq_or_lt with rfl | hd
  · rw [Real.sqrt_zero]
    exact mul_nonneg (by positivity) (hv0 t)
  have ht : t ∈ Ioo α β := ⟨by linarith, by linarith⟩
  have htR : |t| ≤ R := abs_le.2 (hle (Ioo_subset_Icc_self ht))
  have hv := hpos t ht
  have hh := hz hQ t hv
  have hσt := hσ t htR
  have hσt' := hσB hQ t trivial (by simp) ((norm_real t).trans_le htR)
  set v := ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π
  rcases le_or_gt v ε₁ with h1 | h1
  · have hKv : K * v ≤ |shapeSigma π S a t| := by
      refine le_trans ?_ (hσt (h1.trans ((min_le_left _ _).trans (min_le_right _ _))))
      have := h1.trans (min_le_right _ _)
      rwa [le_div_iff₀ (by linarith), mul_comm] at this
    obtain ⟨e, he, hve, -, -, hde, -⟩ :=
      hh (h1.trans ((min_le_left _ _).trans (min_le_left _ _))) hKv
    rw [hsupp] at he
    have h2 : d ≤ |t - e| := by
      rcases he.1.eq_or_lt with h3 | h3
      · rw [← h3]; exact le_trans (by linarith) (le_abs_self _)
      rcases he.2.eq_or_lt with h4 | h4
      · rw [h4]; exact le_trans (by linarith) (neg_le_abs _)
      exact absurd hve (hpos e ⟨h3, h4⟩).ne'
    calc √d ≤ D * B * v := by
          refine Real.sqrt_le_iff.2 ⟨by positivity, h2.trans (hde.trans ?_)⟩
          calc D * (v ^ 2 * |shapeSigma π S a t|) ≤ D * (v ^ 2 * B) := by gcongr
            _ = D * B * v ^ 2 * 1 := by ring
            _ ≤ D * B * v ^ 2 * (D * B) := by gcongr
            _ = _ := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have h2 : d ≤ R := by
      have := (hle (left_mem_Icc.2 (ht.1.trans ht.2).le)).1
      have := (hle (right_mem_Icc.2 (ht.1.trans ht.2).le)).2
      linarith
    calc √d ≤ R + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      _ = (R + 1) / ε₁ * ε₁ := by field_simp
      _ ≤ (D * B + (R + 1) / ε₁) * v := by
          gcongr; linarith

/-- The edge shape function is a square root up to an error of the order of the distance. -/
@[blueprint "lem:shape-edge-sqrt"
  (title := /-- The edge shape and the square root -/)
  (statement := /-- $|\Psi_{\rm edge}(\lambda)-\frac13\lambda^{1/2}|\le6\lambda$ for $\lambda\ge0$, with \cref{def:shape-edge}. -/)
  (proof := /-- For $\lambda\le1$ use \cref{prop:shape-edge-origin}. For $\lambda\ge1$ both terms are between $0$ and $\lambda$, \cref{lem:shape-edge-nonneg,lem:shape-edge-upper}. -/)
  (latexEnv := "lemma")]
private theorem abs_shapeEdge_sub_sqrt_le_mul {ω : ℝ} (hω : 0 ≤ ω) :
    |shapeEdge ω - √ω / 3| ≤ 6 * ω := by
  have h0 := shapeEdge_nonneg hω
  rw [Real.sqrt_eq_rpow]
  rcases le_total ω 1 with h | h
  · refine (abs_shapeEdge_sub_sqrt_le hω).trans ?_
    have := Real.rpow_le_rpow_of_exponent_ge' hω h zero_le_one (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    rw [Real.rpow_one] at this
    linarith
  · have h1 := Real.rpow_le_rpow_of_exponent_le h (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h1
    have h2 := (shapeEdge_le hω).trans (min_le_left _ _)
    have h3 : 0 ≤ ω ^ (1 / 2 : ℝ) := by positivity
    rw [abs_le]; constructor <;> linarith

/-- **The square root at an extreme edge.** Let `e` be a point of the support such that the support does not meet
the half-line on one side of `e`. On the other side the density at distance `ω` from `e` is `h x √ω` up to an
error of order `ω`. There is no restriction on the size of `ω`. -/
@[blueprint "prop:edge-square-root"
  (title := /-- The square root at an extreme edge -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $s\in\{1,-1\}$ and let $e$ be a point of the support of the density of states, \cref{def:density-of-states}, such that $e-sr$ is not in the support for $r>0$. There is $h\colon X\to[C^{-1},C]$ with $|\operatorname{Im}\hat m_x(e+s\omega)-h_x\omega^{1/2}|\le C\omega$ for all $x$ and all $\omega\ge0$, where $\hat m$ is the extended solution, \cref{def:qve-extended-solution}. -/)
  (proof := /-- Use \cref{thm:density-shape-edge} with $\Delta=1$. The shape function is compared with the square root in \cref{lem:shape-edge-sqrt}, and its square is at most $\omega$, \cref{lem:shape-edge-nonneg,lem:shape-edge-upper}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_abs_im_sub_mul_sqrt_le (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ e s : ℝ, |s| = 1 → e ∈ (densityOfStates (profileKernel π S) a π).support →
        (∀ r, 0 < r → e - s * r ∉ (densityOfStates (profileKernel π S) a π).support) →
        ∃ h : X → ℝ, (∀ x, C⁻¹ ≤ h x ∧ h x ≤ C) ∧ ∀ x, ∀ ω : ℝ, 0 ≤ ω →
          |(extendedSolution (profileKernel π S) a (e + s * ω : ℝ) x).im - h x * √ω| ≤ C * ω := by
  obtain ⟨C, hC, h⟩ := exists_forall_abs_im_sub_shapeEdge_le.{u} M A Φ ρ L
  refine ⟨7 * C, by linarith, fun {X _ π _ S a} hQ e s hs he hout ↦ ?_⟩
  obtain ⟨hh, hv⟩ := h hQ e s 1 hs one_pos he (fun r hr ↦ hout r hr.1)
    (.inr ⟨rfl, hout⟩)
  set h := edgeAmplitude π S a e 1
  have hC0 : 0 < C⁻¹ := by positivity
  refine ⟨fun x ↦ h x / 3, fun x ↦ ⟨by rw [mul_inv]; linarith [(hh x).1],
    by linarith [(hh x).2]⟩, fun x ω hω ↦ ?_⟩
  have h1 := hv x ω hω
  simp only [Real.one_rpow, one_mul, div_one] at h1
  have h2 : shapeEdge ω ^ 2 ≤ ω := by
    have := (shapeEdge_le hω).trans (min_le_left _ _)
    rw [← Real.sqrt_eq_rpow] at this
    exact (pow_le_pow_left₀ (shapeEdge_nonneg hω) this 2).trans_eq (Real.sq_sqrt hω)
  have h3 : |h x * shapeEdge ω - h x / 3 * √ω| ≤ C * (6 * ω) := by
    rw [show h x * shapeEdge ω - h x / 3 * √ω = h x * (shapeEdge ω - √ω / 3) by ring, abs_mul,
      abs_of_nonneg (hC0.le.trans (hh x).1)]
    exact mul_le_mul (hh x).2 (abs_shapeEdge_sub_sqrt_le_mul hω) (abs_nonneg _) (by linarith)
  have h4 : C * shapeEdge ω ^ 2 ≤ C * ω := by gcongr
  exact (abs_sub_le _ (h x * shapeEdge ω) _).trans (by linarith)

/-- The square root bound for the increment of the solution at a point of small density. -/
@[blueprint "lem:increment-sqrt-small"
  (title := /-- Increment at a point of small density -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ and $c_0>0$ there are $\varepsilon,d>0$ and $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $t\in[-R,R]$ be in the support of the density of states, \cref{def:density-of-states}, with $\int\operatorname{Im}\hat m(t)\,d\pi\le\varepsilon$ for the extended solution, \cref{def:qve-extended-solution}, and $|\sigma(t)|\ge c_0$, \cref{def:shape-sigma}. Then $|\hat m_x(t+w)-\hat m_x(t)|\le C|w|^{1/2}$ for all $x$ and all real $|w|\le d$. -/)
  (proof := /-- The component $\Theta$ at $t$ is a cubic branch, \cref{thm:solution-cubic-branch}, so $|\Theta(w)|^2\le K|w|$ by \cref{lem:cubic-branch-sqrt-bound}. By \cref{thm:solution-component-expansion} the increment of $\hat m_x$ is at most a multiple of $|\Theta|+|w|$. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_norm_sub_le_mul_sqrt_of_le (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ ε d C : ℝ, 0 < ε ∧ 0 < d ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ t : ℝ, |t| ≤ R → t ∈ (densityOfStates (profileKernel π S) a π).support →
        ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π ≤ ε → c₀ ≤ |shapeSigma π S a t| →
        ∀ (w : ℝ) (x : X), |w| ≤ d → ‖extendedSolution (profileKernel π S) a (t + w) x -
          extendedSolution (profileKernel π S) a t x‖ ≤ C * √(|w|) := by
  obtain ⟨ε₁, δ₁, C₁, hε₁, hδ₁, hC₁, hbr⟩ :=
    exists_forall_isBranch_shapeComponent.{u} M A Φ R ρ L
  obtain ⟨δ₂, K, hδ₂, hK, hsq⟩ := IsBranch.exists_forall_norm_sq_le C₁ hc₀
  obtain ⟨ε₃, δ₃, C₃, hε₃, hδ₃, hC₃, hex⟩ :=
    exists_forall_norm_extendedSolution_sub_le.{u} M A Φ R ρ L
  refine ⟨min (min ε₁ ε₃) (min 1 δ₂ / C₁), min (min 1 δ₁) (min δ₂ δ₃), 4 * C₃ * K, by positivity,
    by positivity, by nlinarith, ?_⟩
  intro X _ π _ S a hQ t htR hts hv hσ w x hw
  obtain ⟨hb1, hb2⟩ := hbr hQ t htR hts
    (hv.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨hfb, hexp⟩ := hex hQ t htR
    (hv.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hα : cubicAlpha π (extendedSolution (profileKernel π S) a t) (saturatedPerron π S a t) ≤
      min 1 δ₂ := by
    have h1 := (hb2 0 (by simp)).2
    rw [hb1.map_zero, add_zero, zero_im, add_zero] at h1
    have h2 := hv.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith), mul_comm] at h2
    exact h1.trans h2
  have hn : ‖(w : ℂ)‖ = |w| := norm_real w
  have hw1 := hw.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hw2 := hw.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hw3 := hw.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hw4 := hw.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [← hn] at hw2 hw3 hw4
  have h1 := hsq hb1 (hα.trans (min_le_right _ _)) hσ w (by simp) hw2 hw3
  have h2 := hexp w (by simp) hw4 x
  have hα0 := hb1.alpha_nonneg
  have hα1 := hα.trans (min_le_left _ _)
  rw [hn] at h1 h2
  set r := √(|w|)
  set y := ‖shapeComponent π S a t w‖ with hy
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := norm_nonneg _
  have hrr : r ^ 2 = |w| := Real.sq_sqrt (abs_nonneg w)
  have hr1 : r ≤ 1 := Real.sqrt_le_one.2 hw1
  have h3 : |w| ≤ K * r := by nlinarith [mul_nonneg hr (sub_nonneg.2 hr1)]
  have h4 : y ≤ K * r := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hrr]
    exact h1.trans (by gcongr; nlinarith)
  have h5 : y ^ 2 ≤ K * r := h1.trans (by gcongr; nlinarith)
  have h6 : ‖shapeComponent π S a t w * (‖extendedSolution (profileKernel π S) a t x‖ *
      saturatedPerron π S a t x)‖ ≤ y * C₃ := by
    refine norm_mul_le_of_le le_rfl ?_
    rw [← ofReal_mul, norm_real, Real.norm_of_nonneg
      ((inv_nonneg.2 (by linarith)).trans (hfb x).1)]
    exact (hfb x).2
  have h7 := norm_add_le_of_le h2 h6
  rw [sub_add_cancel] at h7
  refine h7.trans ?_
  calc _ ≤ C₃ * (K * r + 1 * (K * r) + K * r) + K * r * C₃ := by gcongr
    _ = _ := by ring

/-- **Hölder continuity with exponent `1/2`.** If `σ` is bounded below where the density is small, then the
increment of the solution from a point of the support is at most a multiple of the square root of the
distance. -/
@[blueprint "prop:solution-half-holder"
  (title := /-- Hölder continuity with exponent $1/2$ -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ and $\varepsilon_0,c_0>0$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Suppose that $|\sigma(t)|\ge c_0$, \cref{def:shape-sigma}, for all $|t|\le|A|+2\sqrt M$ with $V(t)\le\varepsilon_0$, where $V(t)=\int\operatorname{Im}\hat m(t)\,d\pi$ for the extended solution, \cref{def:qve-extended-solution}. If $t$ is in the support of the density of states, \cref{def:density-of-states}, then $|\hat m_x(t+w)-\hat m_x(t)|\le C|w|^{1/2}$ for all $x$ and all $w\in\mathbb R$. -/)
  (proof := /-- The point $t$ is bounded by \cref{lem:density-of-states-support-interval}. If $V(t)$ and $|w|$ are small, this is \cref{lem:increment-sqrt-small}. If $V(t)$ is not small and $|w|$ is small, then $V(t+w)$ is not small by \cref{thm:qve-extended-holder,lem:qve-average-holder}, and the solution is Lipschitz continuous, \cref{thm:qve-lipschitz}. If $|w|$ is not small, use the bound $\Phi$, \cref{thm:qve-extended-solves}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_norm_sub_le_mul_sqrt (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) {ε₀ c₀ : ℝ}
    (hε₀ : 0 < ε₀) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      (∀ t : ℝ, |t| ≤ |A| + 2 * √M →
        ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π ≤ ε₀ → c₀ ≤ |shapeSigma π S a t|) →
      ∀ t : ℝ, t ∈ (densityOfStates (profileKernel π S) a π).support → ∀ (w : ℝ) (x : X),
        ‖extendedSolution (profileKernel π S) a (t + w) x -
          extendedSolution (profileKernel π S) a t x‖ ≤ C * √(|w|) := by
  obtain ⟨ε₁, d₁, C₁, hε₁, hd₁, hC₁, h₁⟩ :=
    exists_forall_norm_sub_le_mul_sqrt_of_le.{u} M A Φ (|A| + 2 * √M) ρ L hc₀
  obtain ⟨H, hH⟩ := exists_forall_holderOnWith_extendedSolution.{u} M A Φ ρ L
  obtain ⟨C₄, hC₄, hlip⟩ := exists_forall_norm_sub_le_of_isBoundedSolution.{u} M A Φ ρ L
  set ε := min ε₀ ε₁
  have hε : 0 < ε := by positivity
  set d := min (min 1 d₁) ((ε / 2 / (H + 1)) ^ 3)
  have hd : 0 < d := by positivity
  have hHd : H * d ^ (3⁻¹ : ℝ) ≤ ε / 2 := by
    have h1 : d ^ (3⁻¹ : ℝ) ≤ ε / 2 / (H + 1) := by
      rw [Real.rpow_inv_le_iff_of_pos hd.le (by positivity) (by norm_num)]
      exact_mod_cast min_le_right _ _
    calc H * d ^ (3⁻¹ : ℝ) ≤ (H + 1) * (ε / 2 / (H + 1)) := by gcongr; linarith
      _ = _ := by field_simp
  refine ⟨C₁ + C₄ / ε ^ 2 + (|Φ| + |Φ|) / √d, by
    linarith [show 0 ≤ C₄ / ε ^ 2 + (|Φ| + |Φ|) / √d by positivity], ?_⟩
  intro X _ π _ S a hQ hσ t ht w x
  have htR : |t| ≤ |A| + 2 * √M :=
    abs_le.2 (support_densityOfStates_subset hQ.isProfile hQ.measurable hQ.abs_le ht)
  have hm (q : ℝ) := isBoundedSolution_extendedSolution hQ trivial (z := q) (by simp)
  have hle {c : ℝ} (hc : c ≤ C₁ + C₄ / ε ^ 2 + (|Φ| + |Φ|) / √d) : c * √(|w|) ≤
      (C₁ + C₄ / ε ^ 2 + (|Φ| + |Φ|) / √d) * √(|w|) := by gcongr
  have p₁ : 0 ≤ C₄ / ε ^ 2 := by positivity
  have p₂ : 0 ≤ (|Φ| + |Φ|) / √d := by positivity
  rcases lt_or_ge d |w| with hw | hw
  · refine le_trans ?_ (hle (c := (|Φ| + |Φ|) / √d) (by linarith))
    rw [← ofReal_add]
    refine (norm_sub_le_of_le (((hm _).norm_le x).trans (le_abs_self Φ))
      (((hm t).norm_le x).trans (le_abs_self Φ))).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hd)]
    gcongr
  rcases le_or_gt (∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π) ε with hv | hv
  · exact (h₁ hQ t htR ht (hv.trans (min_le_right _ _)) (hσ t htR
      (hv.trans (min_le_left _ _))) w x (hw.trans ((min_le_left _ _).trans
        (min_le_right _ _)))).trans (hle (by linarith))
  have h2 := (holderOnWith_integral_im_extendedSolution hQ
    (hH hQ)).dist_le (x := (t : ℂ)) (y := ((t + w : ℝ) : ℂ)) (by simp) (by simp)
  rw [Real.dist_eq, dist_eq_norm, ← ofReal_sub, sub_add_cancel_left, norm_real, norm_neg,
    Real.norm_eq_abs] at h2
  have h3 : H * |w| ^ (3⁻¹ : ℝ) ≤ ε / 2 := le_trans (by gcongr) hHd
  have h4 := (abs_le.1 (h2.trans (by exact_mod_cast h3))).2
  have h5 := hlip hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le (hm t) (hm (t + w))
    (by linarith) (by linarith) x
  rw [← ofReal_sub, add_sub_cancel_left, norm_real, Real.norm_eq_abs, ofReal_add] at h5
  refine h5.trans (le_trans ?_ (hle (c := C₄ / ε ^ 2) (by linarith)))
  have h6 : |w| ≤ √(|w|) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := hw.trans ((min_le_left _ _).trans (min_le_left _ _))
    nlinarith [abs_nonneg w]
  gcongr
  rw [← ofReal_add]
  linarith

/-- A square root bound for the increments from the points of the support holds between any two points. -/
@[blueprint "lem:half-holder-line"
  (title := /-- From the support to the line -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $\hat m$ be the extended solution, \cref{def:qve-extended-solution}, and $C\ge0$. Suppose that $|\hat m_x(t+w)-\hat m_x(t)|\le C|w|^{1/2}$ for all $t$ in the support of the density of states, \cref{def:density-of-states}, and all $w\in\mathbb R$. Then $|\operatorname{Im}\hat m_x(t)-\operatorname{Im}\hat m_x(t^\prime)|\le C|t-t^\prime|^{1/2}$ for all real $t,t^\prime$. -/)
  (proof := /-- This is clear if $t$ or $t^\prime$ is in the support. Otherwise both imaginary parts vanish by \cref{thm:qve-extended-solves,prop:density-of-states-support,lem:solution-real-of-average}. -/)
  (latexEnv := "lemma")]
private theorem abs_im_sub_im_le_of_support {X : Type*} [MeasurableSpace X] {π : Measure X}
    [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {M : ℝ≥0} {A Φ C : ℝ} {ρ : ℝ≥0∞} {L : ℕ}
    (hQ : HasBoundedSolution π S a M A ρ L Φ) (hC : 0 ≤ C) {x : X}
    (h : ∀ t : ℝ, t ∈ (densityOfStates (profileKernel π S) a π).support → ∀ w : ℝ,
      ‖extendedSolution (profileKernel π S) a (t + w) x -
        extendedSolution (profileKernel π S) a t x‖ ≤ C * √(|w|)) (τ τ' : ℝ) :
    |(extendedSolution (profileKernel π S) a τ x).im -
      (extendedSolution (profileKernel π S) a τ' x).im| ≤ C * √(|τ - τ'|) := by
  have hs {τ : ℝ} (hτ : τ ∈ (densityOfStates (profileKernel π S) a π).support) (τ' : ℝ) :
      |(extendedSolution (profileKernel π S) a τ' x).im -
        (extendedSolution (profileKernel π S) a τ x).im| ≤ C * √(|τ' - τ|) := by
    have g := h τ hτ (τ' - τ)
    rw [← ofReal_add, add_sub_cancel] at g
    rw [← sub_im]
    exact (abs_im_le_norm _).trans g
  by_cases h1 : τ ∈ (densityOfStates (profileKernel π S) a π).support
  · rw [abs_sub_comm, abs_sub_comm τ]; exact hs h1 τ'
  by_cases h2 : τ' ∈ (densityOfStates (profileKernel π S) a π).support
  · exact hs h2 τ
  have h0 {q : ℝ} (hq : q ∉ (densityOfStates (profileKernel π S) a π).support) :
      (extendedSolution (profileKernel π S) a q x).im = 0 := by
    refine im_extendedSolution_eq_zero hQ ?_ x
    rw [support_densityOfStates_eq_closure hQ] at hq
    exact le_antisymm (not_lt.1 fun h ↦ hq (subset_closure h)) (integral_nonneg fun x ↦
      (isBoundedSolution_extendedSolution hQ trivial (z := q) (by simp)).im_nonneg x)
  rw [h0 h1, h0 h2, sub_zero, abs_zero]
  positivity

/-- **Densities on one interval.** Suppose that every partition of `X` into two non-empty measurable sets has
points `x`, `y` in the two parts such that `|a x - a y| + ∫ |S x u - S y u| dπ(u) ≤ ξ`, where `ξ` is small. Then the
support of the density of states is an interval `[α, β]`, whose length is bounded below, and
`|α|, |β| ≤ |A| + 2 √M`. At distance `d` from the ends the density at every `x` is at least a multiple of `√d`. At the ends it behaves like a square root
with an error of the order of the distance. It is Hölder continuous on the line with exponent `1/2`. The
density at `x` is written as the imaginary part of the extended solution, without the factor `1 / π`. -/
@[blueprint "thm:single-interval"
  (title := /-- Densities on one interval -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there are $\xi>0$ and $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Suppose that for every measurable $B$ with $\emptyset\ne B\ne X$ there are $x\in B$ and $y\notin B$ with $|a_x-a_y|+\int|S_{xu}-S_{yu}|\,\pi(du)\le\xi$. Let $v_x(t)=\operatorname{Im}\hat m_x(t)$ for the extended solution, \cref{def:qve-extended-solution}. Then the support of the density of states, \cref{def:density-of-states}, is an interval $[\alpha,\beta]$ with $\beta-\alpha\ge C^{-1}$ and $|\alpha|,|\beta|\le|A|+2\sqrt M$. For all $x$, $v_x(t)\ge C^{-1}d^{1/2}$ if $d\ge0$ and $\alpha+d\le t\le\beta-d$. There are $h,h^\prime\colon X\to[C^{-1},C]$ with $|v_x(\alpha+\omega)-h_x\omega^{1/2}|\le C\omega$ and $|v_x(\beta-\omega)-h^\prime_x\omega^{1/2}|\le C\omega$ for all $x$ and $\omega\ge0$. Finally $|v_x(t)-v_x(t^\prime)|\le C|t-t^\prime|^{1/2}$ for all $x$ and $t,t^\prime\in\mathbb R$. -/)
  (proof := /-- By \cref{thm:sigma-lower-connected} $|\sigma|$ is bounded below where the average density is small. Hence the support is one interval, \cref{prop:support-one-interval}. The lower bound is \cref{lem:single-interval-bulk} with \cref{thm:qve-extended-solves,prop:qve-bounds}, and the behaviour at the ends is \cref{prop:edge-square-root}. The last bound follows from \cref{prop:solution-half-holder,lem:half-holder-line}. The support is bounded by \cref{lem:density-of-states-support-interval}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_support_eq_Icc_and_im_bounds (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ ξ C : ℝ, 0 < ξ ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      (∀ B : Set X, MeasurableSet B → B.Nonempty → Bᶜ.Nonempty →
        ∃ x ∈ B, ∃ y ∈ Bᶜ, |a x - a y| + ∫ u, |S x u - S y u| ∂π ≤ ξ) →
      ∃ α β : ℝ, C⁻¹ ≤ β - α ∧ (densityOfStates (profileKernel π S) a π).support = Icc α β ∧
        (|α| ≤ |A| + 2 * √M ∧ |β| ≤ |A| + 2 * √M) ∧
        (∀ x, ∀ τ d : ℝ, 0 ≤ d → α + d ≤ τ → τ ≤ β - d →
          C⁻¹ * √d ≤ (extendedSolution (profileKernel π S) a τ x).im) ∧
        (∃ h h' : X → ℝ, (∀ x, (C⁻¹ ≤ h x ∧ h x ≤ C) ∧ C⁻¹ ≤ h' x ∧ h' x ≤ C) ∧
          ∀ x, ∀ ω : ℝ, 0 ≤ ω →
            |(extendedSolution (profileKernel π S) a (α + ω : ℝ) x).im - h x * √ω| ≤ C * ω ∧
            |(extendedSolution (profileKernel π S) a (β - ω : ℝ) x).im - h' x * √ω| ≤ C * ω) ∧
        ∀ x, ∀ τ τ' : ℝ, |(extendedSolution (profileKernel π S) a τ x).im -
          (extendedSolution (profileKernel π S) a τ' x).im| ≤ C * √(|τ - τ'|) := by
  obtain ⟨ε, ξ, c, hε, hξ, hc, hσ⟩ :=
    exists_forall_le_abs_shapeSigma.{u} M A Φ (|A| + 2 * √M) ρ L
  obtain ⟨ℓ, hℓ, hint⟩ := exists_forall_support_eq_Icc.{u} M A Φ ρ L
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_sqrt_le_integral_im.{u} M A Φ ρ L hε hc
  obtain ⟨C₂, hC₂, h₂⟩ := exists_forall_abs_im_sub_mul_sqrt_le.{u} M A Φ ρ L
  obtain ⟨C₃, hC₃, h₃⟩ := exists_forall_norm_sub_le_mul_sqrt.{u} M A Φ ρ L hε hc
  obtain ⟨B, hB, hbd⟩ := exists_forall_isBoundedSolution_bounds.{u} M A Φ ρ L
  obtain ⟨C, hC1, hCℓ, hC₁', hC₂', hC₃'⟩ : ∃ C : ℝ, 1 ≤ C ∧ ℓ⁻¹ ≤ C ∧ C₁ * B ≤ C ∧ C₂ ≤ C ∧
      C₃ ≤ C := by
    have : 0 ≤ C₁ * B ∧ 0 ≤ ℓ⁻¹ := ⟨by positivity, by positivity⟩
    exact ⟨ℓ⁻¹ + C₁ * B + C₂ + C₃, by and_intros <;> linarith⟩
  refine ⟨ξ, C, hξ, hC1, fun {X _ π _ S a} hQ hconn ↦ ?_⟩
  have hσ := hσ hQ hconn
  obtain ⟨α, β, hαβ, hsupp, -, -, hpos⟩ := hint hQ fun t ht hv ↦
    abs_pos.1 (hc.trans_le (hσ t ht (hv.trans_le hε.le)))
  have hle : α ≤ β := by linarith
  have hαs : α ∈ (densityOfStates (profileKernel π S) a π).support := hsupp ▸ left_mem_Icc.2 hle
  have hβs : β ∈ (densityOfStates (profileKernel π S) a π).support := hsupp ▸ right_mem_Icc.2 hle
  have hR := support_densityOfStates_subset hQ.isProfile hQ.measurable hQ.abs_le
  obtain ⟨h, hh, hh'⟩ := h₂ hQ α 1 (by simp) hαs fun r hr hm ↦ by
    rw [hsupp] at hm; linarith [hm.1]
  obtain ⟨h', hh₂, hh₂'⟩ := h₂ hQ β (-1) (by simp) hβs fun r hr hm ↦ by
    rw [hsupp] at hm; linarith [hm.2]
  have hinv : C⁻¹ ≤ C₂⁻¹ := inv_anti₀ (by linarith) hC₂'
  refine ⟨α, β, (inv_le_of_inv_le₀ hℓ hCℓ).trans (by linarith), hsupp,
    ⟨abs_le.2 (hR hαs), abs_le.2 (hR hβs)⟩, fun x τ d hd h1 h2 ↦ ?_,
    ⟨h, h', fun x ↦ ⟨⟨hinv.trans (hh x).1, (hh x).2.trans hC₂'⟩, hinv.trans (hh₂ x).1,
      (hh₂ x).2.trans hC₂'⟩, fun x ω hω ↦ ⟨?_, ?_⟩⟩, fun x ↦
    abs_im_sub_im_le_of_support hQ (by linarith) fun t ht w ↦
      (h₃ hQ hσ t ht w x).trans (by gcongr)⟩
  · have hm := isBoundedSolution_extendedSolution hQ trivial (z := τ) (by simp)
    have g1 := h₁ hQ hσ α β hsupp hpos τ d hd h1 h2
    have g2 := (hbd hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le hm x).2.2.1
    rw [inv_mul_le_iff₀ (by linarith)]
    refine (g1.trans (mul_le_mul_of_nonneg_left g2 (by linarith))).trans ?_
    exact (mul_assoc _ _ _).symm.trans_le <| mul_le_mul_of_nonneg_right hC₁' (hm.im_nonneg x)
  · have g := hh' x ω hω
    rw [one_mul] at g
    exact g.trans (by gcongr)
  · have g := hh₂' x ω hω
    rw [neg_one_mul, ← sub_eq_add_neg] at g
    exact g.trans (by gcongr)

/-- **Connected index spaces.** Let `X` be connected and let `x ↦ (a x, S x)` be continuous with values in
`ℝ × L¹(π)`, in the sense that `|a z - a y| + ∫ |S z u - S y u| dπ(u)` tends to `0` as `y` tends to `z`. Then the
hypothesis of `QVE.exists_forall_support_eq_Icc_and_im_bounds` on the partitions of `X` holds for every
`ξ > 0`. -/
-- leanbrowse: supporting = example for the hypothesis of the theorem above, not used in the library
@[blueprint "lem:connected-not-split"
  (title := /-- Connected index spaces -/)
  (statement := /-- Let $X$ be a connected topological space with a measure $\pi$, and let $|a_z-a_y|+\int|S_{zu}-S_{yu}|\,\pi(du)\to0$ as $y\to z$ for every $z\in X$. Then for every $\xi>0$ and every $B$ with $\emptyset\ne B\ne X$ there are $x\in B$ and $y\notin B$ with $|a_x-a_y|+\int|S_{xu}-S_{yu}|\,\pi(du)\le\xi$. -/)
  (proof := /-- The set $B$ has a boundary point $z$, since $X$ is connected. If $z\in B$, take $x=z$ and $y\notin B$ close to $z$. If $z\notin B$, take $y=z$ and $x\in B$ close to $z$. -/)
  (latexEnv := "lemma")]
theorem exists_abs_sub_add_integral_le_of_tendsto {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] [MeasurableSpace X] {π : Measure X} {S : X → X → ℝ} {a : X → ℝ}
    (hc : ∀ z, Filter.Tendsto (fun y ↦ |a z - a y| + ∫ u, |S z u - S y u| ∂π) (𝓝 z) (𝓝 0))
    {ξ : ℝ} (hξ : 0 < ξ) {B : Set X} (h₁ : B.Nonempty) (h₂ : Bᶜ.Nonempty) :
    ∃ x ∈ B, ∃ y ∈ Bᶜ, |a x - a y| + ∫ u, |S x u - S y u| ∂π ≤ ξ := by
  obtain ⟨z, hz⟩ := nonempty_frontier_iff.2 ⟨h₁, fun h ↦ by simp [h] at h₂⟩
  rw [frontier_eq_closure_inter_closure] at hz
  have hev := (hc z).eventually (gt_mem_nhds hξ)
  by_cases hzB : z ∈ B
  · obtain ⟨y, hy, hyB⟩ := ((mem_closure_iff_frequently.1 hz.2).and_eventually hev).exists
    exact ⟨z, hzB, y, hy, hyB.le⟩
  · obtain ⟨x, hx, hxB⟩ := ((mem_closure_iff_frequently.1 hz.1).and_eventually hev).exists
    refine ⟨x, hx, z, hzB, ?_⟩
    simp_rw [abs_sub_comm (a x), abs_sub_comm (S x _)]
    exact hxB.le

end QVE

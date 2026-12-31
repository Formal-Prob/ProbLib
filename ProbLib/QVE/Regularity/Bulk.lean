/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module


public import ProbLib.QVE.Existence
public import ProbLib.QVE.Profile

import Architect
import Mathlib.Topology.Order.IntermediateValue
import ProbLib.Analysis.Stieltjes.Basic
import ProbLib.QVE.Regularity.Holder
import ProbLib.QVE.Stability

/-!
# The solution above a point of positive density

Let `τ` be a real number such that the average of `Im m(τ + iη)` is at least `r₀` for arbitrarily
small `η > 0`. We show that this average is bounded below, and the solution `m` is bounded, on the
whole segment `0 < η ≤ H`. Boundedness of the solution on the half-plane is not assumed. With these
two bounds, the theorems of `ProbLib.QVE.Stability` hold on the segment with uniform constants.

The proof has two parts. For `η` bounded below, `Im m` is at least a multiple of `η`. For small `η`
the solution is bounded wherever the average is at least `r₀ / 2`, and there it is Lipschitz
continuous in the spectral parameter, so that the average cannot fall from `r₀` to `r₀ / 2` on a short
segment.

## Primitivity with a higher power

The bound for the solution by the inverse average, `‖m x‖ ⟨Im m⟩ ≤ C`, needs no further hypothesis
if the profile is bounded below (uniform primitivity with `L = 1`). For `L ≥ 2` we use a lower bound for
`‖m x‖`, and this needs a bound for the norm of `m` in `L²(π)`. We therefore assume such a bound on the
segment. It holds

* if the solution is bounded on the segment;
* if there is no shift, `a = 0`, and `|τ|` is bounded below, by `QVE.eLpNorm_solution_zero_le`.

We do not know whether the assumption can be dropped for `L ≥ 2`, for example near `τ = 0`.

## Main statements

* `QVE.exists_forall_le_integral_im_of_primitive`: bounds above a point of positive density.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Lemma 5.4 and Theorem 2.12 (i).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal NNReal Topology

namespace QVE

universe u

section Line

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {τ η : ℝ}

/-- The average of the imaginary part is continuous along vertical lines. -/
@[blueprint "lem:qve-average-continuous"
  (title := /-- Continuity of the average on vertical lines -/)
  (statement := /-- Let $\kappa$ be finite, $a$ measurable, $\pi$ a probability measure and $\tau\in\mathbb R$. With the solution $m$ of \cref{def:qve-the-solution}, $\eta\mapsto\int\operatorname{Im}m(\tau+i\eta)\,d\pi$ is continuous on $(0,\infty)$. -/)
  (proof := /-- By \cref{thm:density-of-states-transform} it is the imaginary part of the transform of a finite measure. -/)
  (latexEnv := "lemma")]
private theorem continuousOn_integral_im {κ : Kernel X X} [IsFiniteKernel κ] {a : X → ℝ}
    (ha : Measurable a) (π : Measure X) [IsProbabilityMeasure π] (τ : ℝ) :
    ContinuousOn (fun η : ℝ ↦ ∫ y, (solution κ a (τ + η * I) y).im ∂π) (Ioi 0) := by
  have him (η : ℝ) : ((τ : ℂ) + η * I).im = η := by simp
  have h1 : ContinuousOn (fun η : ℝ ↦
      (resolventTransform (densityOfStates κ a π) (τ + η * I)).im) (Ioi 0) := by
    intro η hη
    have h2 : ContinuousAt (resolventTransform (densityOfStates κ a π)) (τ + η * I) :=
      continuousAt_resolventTransform (by rw [him]; exact (ne_of_gt hη))
    have h3 : Continuous fun η : ℝ ↦ (τ : ℂ) + η * I := by fun_prop
    exact (continuous_im.continuousAt.comp
      (ContinuousAt.comp (f := fun η : ℝ ↦ (τ : ℂ) + η * I) h2 h3.continuousAt)).continuousWithinAt
  refine h1.congr fun η hη ↦ ?_
  have hp : 0 < ((τ : ℂ) + η * I).im := by rw [him]; exact hη
  beta_reduce
  rw [resolventTransform_densityOfStates ha π hp]
  exact integral_im (𝕜 := ℂ) ((isSolution_solution κ ha hp).isPerturbedSolution.integrable π)

/-- The solution at distance `η` from the real axis is a bounded solution with bound `η⁻¹`. -/
@[blueprint "lem:qve-bounded-height"
  (title := /-- The trivial bound on a vertical line -/)
  (statement := /-- Let $\kappa$ be finite, $a$ measurable, $\tau\in\mathbb R$ and $\eta>0$. The solution at $\tau+i\eta$, \cref{def:qve-the-solution}, is a bounded solution with bound $\eta^{-1}$, \cref{def:qve-bounded-solution}. -/)
  (proof := /-- By \cref{thm:qve-solution-spec,cor:qve-solution-norm,lem:qve-solution-bounded-solution}. -/)
  (latexEnv := "lemma")]
private theorem isBoundedSolution_solution_inv {κ : Kernel X X} [IsFiniteKernel κ] {a : X → ℝ}
    (ha : Measurable a) (τ : ℝ) (hη : 0 < η) :
    IsBoundedSolution κ a η⁻¹ (τ + η * I) (solution κ a (τ + η * I)) := by
  have hz : 0 < ((τ : ℂ) + η * I).im := by simpa using hη
  refine (isSolution_solution κ ha hz).isBoundedSolution hz fun x ↦ ?_
  simpa using norm_solution_le (κ := κ) (a := a) hz x

/-- Two-sided size of the solution on a segment on which its `L²` norm is bounded. -/
@[blueprint "lem:qve-line-lower"
  (title := /-- Lower bound for the solution on a segment -/)
  (statement := /-- Let $\pi$ be a probability measure, $S$ a profile with bound $M$, \cref{def:qve-profile}, $a$ measurable with $|a|\le A$, $|\tau|\le K$ and $0<\eta\le H$. If the solution $m$ at $\tau+i\eta$, \cref{def:qve-the-solution}, has norm at most $\Lambda$ in $L^2(\pi)$, then $|m_x|\ge(|K|+H+|A|+M|\Lambda|+1)^{-1}$ for all $x$. -/)
  (proof := /-- By \cref{lem:qve-inverse-norm,lem:qve-bounded-height}. -/)
  (latexEnv := "lemma")]
private theorem inv_le_norm_solution {S : X → X → ℝ} {M : ℝ≥0} {a : X → ℝ} {A K H Λ : ℝ}
    (hS : IsProfile π S M) (ham : Measurable a) (ha : ∀ x, |a x| ≤ A) (hτ : |τ| ≤ K) (hη : 0 < η)
    (hηH : η ≤ H) (hΛ : (eLpNorm (solution (profileKernel π S) a (τ + η * I)) 2 π).toReal ≤ Λ)
    (x : X) :
    (|K| + H + |A| + M * |Λ| + 1)⁻¹ ≤ ‖solution (profileKernel π S) a (τ + η * I) x‖ := by
  have := hS.isFiniteKernel
  have hH : 0 < H := hη.trans_le hηH
  have h1 := ((isBoundedSolution_solution_inv ham τ hη).norm_mul_bounds hS ha hΛ x).1
  have h2 : ‖(τ : ℂ) + η * I‖ ≤ |τ| + η := by
    refine (norm_add_le _ _).trans ?_
    simp [abs_of_pos hη]
  have h3 : (M : ℝ) * Λ ≤ M * |Λ| := by gcongr; exact le_abs_self Λ
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  linarith [le_abs_self K, le_abs_self A]

/-- Away from the real axis the average of the imaginary part is bounded below. -/
@[blueprint "lem:qve-average-high"
  (title := /-- The average away from the real axis -/)
  (statement := /-- Let $\pi,S,a,\tau$ be as in \cref{lem:qve-line-lower}, $c>0$ and $B=|K|+H+|A|+Mc^{-1}+1$. If $c\le\eta\le H$, then $\int\operatorname{Im}m(\tau+i\eta)\,d\pi\ge B^{-2}c$. -/)
  (proof := /-- The solution is bounded by $c^{-1}$, so $|m|\ge B^{-1}$ by \cref{lem:qve-line-lower}, and $\operatorname{Im}m\ge B^{-2}\eta$ by \cref{lem:qve-bounded-im-lower}. -/)
  (latexEnv := "lemma")]
private theorem le_integral_im_of_le {S : X → X → ℝ} {M : ℝ≥0} {a : X → ℝ} {A K H c : ℝ}
    (hS : IsProfile π S M) (ham : Measurable a) (ha : ∀ x, |a x| ≤ A) (hτ : |τ| ≤ K) (hc : 0 < c)
    (hcη : c ≤ η) (hηH : η ≤ H) :
    (|K| + H + |A| + M * |c⁻¹| + 1)⁻¹ ^ 2 * c ≤
      ∫ y, (solution (profileKernel π S) a (τ + η * I) y).im ∂π := by
  have := hS.isFiniteKernel
  have hη : 0 < η := hc.trans_le hcη
  have hH : 0 < H := hη.trans_le hηH
  have hb := isBoundedSolution_solution_inv (κ := profileKernel π S) ham τ hη
  have hΛ := (hb.memLp_two (π := π)).2.trans (inv_anti₀ hc hcη)
  have h3 (x) := (hb.sq_mul_le_im (by positivity) (inv_le_norm_solution hS ham ha hτ hη hηH hΛ) x).1
  calc _ = ∫ _, (|K| + H + |A| + M * |c⁻¹| + 1)⁻¹ ^ 2 * c ∂π := by simp
    _ ≤ _ := integral_mono (integrable_const _) (hb.toIsPerturbedSolution.integrable π).im
        fun x ↦ le_trans (by gcongr; simpa using hcη) (h3 x)

end Line

/-- The average cannot fall from `r₀` to `r₀ / 2` on a short segment, if the solution is bounded by the
inverse average. -/
@[blueprint "lem:qve-average-low"
  (title := /-- The average near the real axis -/)
  (statement := /-- For all $M,A,\rho,L$ and $\beta,r_0>0$ there is $c>0$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$, \cref{def:qve-profile}, whose kernel is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, and $a$ measurable with $|a|\le A$. Let $\tau\in\mathbb R$, let $m(\eta)$ be the solution at $\tau+i\eta$, \cref{def:qve-the-solution}, and $r(\eta)=\int\operatorname{Im}m(\eta)\,d\pi$. Let $0<\eta\le c$ and suppose that $\beta r(s)|m_x(s)|\le1$ for all $x$ and $0<s\le\eta$, and that $r(s)\ge r_0$ for arbitrarily small $s>0$. Then $r(\eta)\ge\frac12r_0$. -/)
  (proof := /-- Otherwise there are $0<\eta_1<s\le\eta$ with $r(\eta_1)\ge r_0$ and $r(s)=\frac12r_0$, by \cref{lem:qve-average-continuous}. At both points $|m|\le\frac2{\beta r_0}$, so $\frac12r_0\le|r(s)-r(\eta_1)|\le Cr_0^{-2}c$ by \cref{thm:qve-lipschitz}. This is false for $c=\frac{r_0^3}{4C}$. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_half_le_integral_im (M : ℝ≥0) (A : ℝ) (ρ : ℝ≥0∞) (L : ℕ) {β r₀ : ℝ}
    (hβ : 0 < β) (hr₀ : 0 < r₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {τ η : ℝ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → Measurable a → (∀ x, |a x| ≤ A) →
      0 < η → η ≤ c →
      (∀ s ∈ Ioc 0 η, ∀ x, ‖solution (profileKernel π S) a (τ + s * I) x‖ *
        (β * ∫ y, (solution (profileKernel π S) a (τ + s * I) y).im ∂π) ≤ 1) →
      (∃ᶠ s : ℝ in 𝓝[>] 0, r₀ ≤ ∫ y, (solution (profileKernel π S) a (τ + s * I) y).im ∂π) →
      r₀ / 2 ≤ ∫ y, (solution (profileKernel π S) a (τ + η * I) y).im ∂π := by
  obtain ⟨C, hC, h⟩ :=
    exists_forall_norm_sub_le_of_isBoundedSolution.{u} M A (β * (r₀ / 2))⁻¹ ρ L
  refine ⟨r₀ ^ 3 / (4 * C), by positivity, ?_⟩
  intro X _ π _ S a τ η hS hp ham ha hη hηc hup hfr
  have := hS.isFiniteKernel
  have him (s : ℝ) : ((τ : ℂ) + s * I).im = s := by simp
  set r : ℝ → ℝ := fun s ↦ ∫ y, (solution (profileKernel π S) a (τ + s * I) y).im ∂π
  have hsol {s : ℝ} (hs : 0 < s) := isSolution_solution (z := τ + s * I) (profileKernel π S) ham
    (by rw [him]; exact hs)
  have hbd {s : ℝ} (hs : 0 < s) (hsη : s ≤ η) (hrs : r₀ / 2 ≤ r s) :=
    (hsol hs).isBoundedSolution (Φ := (β * (r₀ / 2))⁻¹) (by rw [him]; exact hs) fun x ↦ by
      rw [← one_div, le_div_iff₀ (by positivity)]
      refine le_trans ?_ (hup s ⟨hs, hsη⟩ x)
      gcongr
  by_contra! hlt
  obtain ⟨η₁, hr₁, h₁, hη₁⟩ := (hfr.and_eventually (Ioo_mem_nhdsGT hη)).exists
  change r₀ ≤ r η₁ at hr₁
  obtain ⟨s, hs, hrs⟩ := intermediate_value_Icc' hη₁.le
    ((continuousOn_integral_im ham π τ).mono fun t ht ↦ h₁.trans_le ht.1)
    (show r₀ / 2 ∈ Icc (r η) (r η₁) from ⟨hlt.le, by linarith⟩)
  change r s = r₀ / 2 at hrs
  have hs0 : 0 < s := h₁.trans_le hs.1
  have hd := h hS hp ha (hbd h₁ hη₁.le (by linarith)) (hbd hs0 hs.2 hrs.ge)
    ((hsol h₁).integral_im_pos π) ((hsol hs0).integral_im_pos π)
  have hdist : ‖((τ : ℂ) + s * I) - (τ + η₁ * I)‖ ≤ r₀ ^ 3 / (4 * C) := by
    have e : ((τ : ℂ) + s * I) - (τ + η₁ * I) = ((s - η₁ : ℝ) : ℂ) * I := by push_cast; ring
    rw [e, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith [hs.1])]
    linarith [hs.2]
  have h5 : C / (r η₁ + r s) ^ 2 * ‖((τ : ℂ) + s * I) - (τ + η₁ * I)‖ ≤ r₀ / 4 := by
    calc _ ≤ C / r₀ ^ 2 * (r₀ ^ 3 / (4 * C)) := by gcongr; linarith
      _ = _ := by field_simp
  have h7 : |r s - r η₁| ≤ r₀ / 4 := by
    have i₁ := ((hsol h₁).isPerturbedSolution.integrable π).im
    have i₂ := ((hsol hs0).isPerturbedSolution.integrable π).im
    have e : r s - r η₁ = ∫ y, ((solution (profileKernel π S) a (τ + s * I) y).im -
      (solution (profileKernel π S) a (τ + η₁ * I) y).im) ∂π := (integral_sub i₂ i₁).symm
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (μ := π) (C := r₀ / 4) (.of_forall fun x ↦ ?_)).trans
      (by simp)
    rw [Real.norm_eq_abs, ← sub_im]
    exact (abs_im_le_norm _).trans ((hd x).trans h5)
  linarith [(abs_le.1 h7).1]

/-- Both parts together, if the solution is bounded by the inverse average. -/
@[blueprint "lem:qve-average-segment"
  (title := /-- The average on a segment -/)
  (statement := /-- For all $M,A,\rho,L,K$ and $\beta,r_0,H>0$ there is $r_1>0$ such that for $\pi,S,a,m,r$ as in \cref{lem:qve-average-low} and $|\tau|\le K$ the following holds. If $\beta r(\eta)|m_x(\eta)|\le1$ for all $x$ and $0<\eta\le H$, and $r(\eta)\ge r_0$ for arbitrarily small $\eta>0$, then $r(\eta)\ge r_1$ and $|m_x(\eta)|\le(\beta r_1)^{-1}$ for all $x$ and $0<\eta\le H$. -/)
  (proof := /-- Take $c$ from \cref{lem:qve-average-low} for $\eta\le c$ and use \cref{lem:qve-average-high} for $\eta\ge c$. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_le_integral_im (M : ℝ≥0) (A : ℝ) (ρ : ℝ≥0∞) (L : ℕ) (K : ℝ)
    {β r₀ H : ℝ} (hβ : 0 < β) (hr₀ : 0 < r₀) (hH : 0 < H) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {τ : ℝ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → Measurable a → (∀ x, |a x| ≤ A) → |τ| ≤ K →
      (∀ η ∈ Ioc 0 H, ∀ x, ‖solution (profileKernel π S) a (τ + η * I) x‖ *
        (β * ∫ y, (solution (profileKernel π S) a (τ + η * I) y).im ∂π) ≤ 1) →
      (∃ᶠ η : ℝ in 𝓝[>] 0, r₀ ≤ ∫ y, (solution (profileKernel π S) a (τ + η * I) y).im ∂π) →
      ∀ η ∈ Ioc 0 H, r₁ ≤ ∫ y, (solution (profileKernel π S) a (τ + η * I) y).im ∂π ∧
        ∀ x, ‖solution (profileKernel π S) a (τ + η * I) x‖ ≤ (β * r₁)⁻¹ := by
  obtain ⟨c, hc, h⟩ := exists_forall_half_le_integral_im.{u} M A ρ L hβ hr₀
  set r₁ := min (r₀ / 2) ((|K| + H + |A| + M * |c⁻¹| + 1)⁻¹ ^ 2 * c)
  have hr₁ : 0 < r₁ := lt_min (by positivity) (by positivity)
  refine ⟨r₁, hr₁, fun {X _ π _ S a τ} hS hp ham ha hτ hup hfr η hη ↦ ?_⟩
  have main : r₁ ≤ ∫ y, (solution (profileKernel π S) a (τ + η * I) y).im ∂π := by
    rcases le_total η c with hηc | hηc
    · exact (min_le_left _ _).trans
        (h hS hp ham ha hη.1 hηc (fun s hs ↦ hup s ⟨hs.1, hs.2.trans hη.2⟩) hfr)
    · exact (min_le_right _ _).trans (le_integral_im_of_le hS ham ha hτ hc hηc hη.2)
  refine ⟨main, fun x ↦ ?_⟩
  rw [← one_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hup η hη x)
  gcongr

/-- **Above a point of positive density, for primitive profiles.** For `L = 1` no bound on
the solution is needed. For higher powers assume an `L²(π)` bound along the segment. -/
@[blueprint "thm:qve-bulk-primitive"
  (title := /-- Above a point of positive density, primitive profiles -/)
  (statement := /-- For all $M,A,\Lambda,\rho,L,K$ and $r_0,H>0$ there are $r_1>0$ and $\Phi$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$, \cref{def:qve-profile}, whose kernel is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, and $a$ measurable with $|a|\le A$. Let $m(z)$ be the solution, \cref{def:qve-the-solution}, and $|\tau|\le K$, and suppose that $L=1$ or $\|m(\tau+i\eta)\|_{L^2(\pi)}\le\Lambda$ for $0<\eta\le H$. If $\int\operatorname{Im}m(\tau+i\eta)\,d\pi\ge r_0$ for arbitrarily small $\eta>0$, then $\int\operatorname{Im}m(\tau+i\eta)\,d\pi\ge r_1$ and $|m_x(\tau+i\eta)|\le\Phi$ for all $x$ and $0<\eta\le H$. -/)
  (proof := /-- For $L>1$ use \cref{lem:qve-line-lower} to get $|m|\ge c>0$ on the segment. For $L=1$ the factor $c^{2(L-1)}$ is one and no lower bound is needed. By \cref{lem:qve-norm-mul-average-le}, $c^{2(L-1)}\rho\,|m_x|\int\operatorname{Im}m\,d\pi\le1$. Apply \cref{lem:qve-average-segment}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_le_integral_im_of_primitive (M : ℝ≥0) (A Λ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) (K : ℝ)
    {r₀ H : ℝ} (hr₀ : 0 < r₀) (hH : 0 < H) :
    ∃ r₁ Φ : ℝ, 0 < r₁ ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {τ : ℝ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → Measurable a → (∀ x, |a x| ≤ A) → |τ| ≤ K →
      (L = 1 ∨ ∀ η ∈ Ioc 0 H,
        (eLpNorm (solution (profileKernel π S) a (τ + η * I)) 2 π).toReal ≤ Λ) →
      (∃ᶠ η : ℝ in 𝓝[>] 0, r₀ ≤ ∫ y, (solution (profileKernel π S) a (τ + η * I) y).im ∂π) →
      ∀ η ∈ Ioc 0 H, r₁ ≤ ∫ y, (solution (profileKernel π S) a (τ + η * I) y).im ∂π ∧
        ∀ x, ‖solution (profileKernel π S) a (τ + η * I) x‖ ≤ Φ := by
  rcases (ENNReal.toReal_nonneg (a := ρ)).eq_or_lt with hρ | hρ
  · refine ⟨1, 0, one_pos, fun hS hp ↦ ?_⟩
    have := hS.isFiniteKernel
    exact absurd hρ hp.toReal_pos.ne
  set c := (|K| + H + |A| + M * |Λ| + 1)⁻¹
  have hc : 0 < c := by positivity
  obtain ⟨r₁, hr₁, h⟩ := exists_forall_le_integral_im.{u} M A ρ L K
    (β := (c ^ 2) ^ (L - 1) * ρ.toReal) (by positivity) hr₀ hH
  refine ⟨r₁, _, hr₁, fun {X _ π _ S a τ} hS hp ham ha hτ hΛ hfr ↦
    h hS hp ham ha hτ (fun η hη x ↦ ?_) hfr⟩
  have := hS.isFiniteKernel
  rcases hΛ with rfl | hΛ
  · simpa using (isBoundedSolution_solution_inv ham τ hη.1).norm_mul_integral_im_le_one hp
      (c := 0) le_rfl (fun _ ↦ norm_nonneg _) x
  rw [mul_assoc]
  exact (isBoundedSolution_solution_inv ham τ hη.1).norm_mul_integral_im_le_one hp hc.le
    (inv_le_norm_solution hS ham ha hτ hη.1 hη.2 (hΛ η hη)) x

end QVE

end

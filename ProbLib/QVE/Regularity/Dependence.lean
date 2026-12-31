/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Profile
public import ProbLib.QVE.Regularity.Extension

import Architect
import ProbLib.Analysis.ContinuityArgument
import ProbLib.QVE.Bounds
import ProbLib.QVE.Stability
import ProbLib.QVE.UniformStability

/-!
# Dependence of the solution on the profile and on the spectral parameter

Let `m` be the solution of the quadratic vector equation for the profile `S` at the point `z`, and `m'`
the solution for the profile `S'` at `z'`. If `m` is bounded and the average of `Im m` is bounded below,
then `‖m' - m‖ ≤ K (|z' - z| + t)`, where `t` bounds the `L¹` norms of the rows of `S' - S`, provided
that `|z' - z| + t` is small. Only `S` has to be primitive, and nothing is assumed about `m'`. In
particular a point near a point of positive density has positive density, also for a nearby profile.

The solution `m'` solves the equation for `S` and `z` up to an error of size `|z' - z| + t`. To apply the
stability of the equation, `m'` has to be close to `m` in advance. This follows from a continuity
argument along the segment from `(S, z)` to `(S', z')`: along the segment the solution is continuous, and
its distance to `m` cannot take values in a certain interval.

At large heights the equation is a contraction, and `‖m' - m‖ ≤ 2 t / (Im z) ^ 3` for all profiles.

## Main statements

* `QVE.exists_forall_norm_solution_profile_sub_le`: near a point of positive density.
* `QVE.exists_forall_norm_solution_sub_extendedSolution_le`: the same for boundary values.
* `QVE.norm_solution_profile_sub_le_of_two_mul_le`: at large heights.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.12.

## Tags

quadratic vector equation, stability, variance profile, continuity argument
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace QVE

universe u

section Profile

variable {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
  {S S' : X → X → ℝ} {a : X → ℝ} {M : ℝ≥0} {A t : ℝ} {z z' : ℂ}

omit [IsProbabilityMeasure π] in
/-- Points of the segment between two profiles are profiles. -/
@[blueprint "lem:profile-segment"
  (title := /-- Segments of profiles -/)
  (statement := /-- If $S,S'$ are profiles with bound $M$, \cref{def:qve-profile}, so is $(1-\theta)S+\theta S'$ for $0\le\theta\le1$. -/)
  (proof := /-- The triangle inequality in $L^2$ for every row. -/)
  (latexEnv := "lemma")]
private theorem IsProfile.segment (h : IsProfile π S M) (h' : IsProfile π S' M) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) : IsProfile π (fun x y ↦ (1 - θ) * S x y + θ * S' x y) M where
  measurable := (h.measurable.const_mul (1 - θ)).add (h'.measurable.const_mul θ)
  eLpNorm_le x := by
    have h1 : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
    refine (eLpNorm_add_le (f := (1 - θ) • S x) (g := θ • S' x) (p := 2) (by norm_num)).trans ?_
    rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_of_nonneg h1, Real.eNorm_of_nonneg hθ.1]
    refine (add_le_add (mul_le_mul_right (h.eLpNorm_le x) _)
      (mul_le_mul_right (h'.eLpNorm_le x) _)).trans_eq ?_
    rw [← add_mul, ← ENNReal.ofReal_add h1 hθ.1]
    simp
  nonneg x y := add_nonneg (mul_nonneg (sub_nonneg.2 hθ.2) (h.nonneg x y))
    (mul_nonneg hθ.1 (h'.nonneg x y))
  symm x y := by rw [h.symm, h'.symm]

/-- The kernels of two profiles on a bounded function. -/
@[blueprint "lem:profile-kernel-sub"
  (title := /-- Difference of the kernels of two profiles -/)
  (statement := /-- Let $S,S'$ be profiles with bound $M$ and kernels $\kappa,\kappa'$, \cref{def:qve-profile,def:qve-profile-kernel}, and let $\int|S'_{xy}-S_{xy}|\,\pi(dy)\le t$. If $g$ is measurable with $|g|\le B$, then $|\int g\,d\kappa'_x-\int g\,d\kappa_x|\le Bt$. -/)
  (proof := /-- By \cref{lem:profile-kernel-integral} the difference is $\int(S'_{xy}-S_{xy})g_y\,\pi(dy)$. -/)
  (latexEnv := "lemma")]
private theorem IsProfile.norm_integral_sub_le (h : IsProfile π S M) (h' : IsProfile π S' M)
    {g : X → ℂ} (hg : Measurable g) {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) {x : X}
    (ht : ∫ y, |S' x y - S x y| ∂π ≤ t) :
    ‖∫ y, g y ∂profileKernel π S' x - ∫ y, g y ∂profileKernel π S x‖ ≤ B * t := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
  have hg2 : MemLp g 2 π := .of_bound hg.aestronglyMeasurable B (.of_forall hB)
  have hi : Integrable (fun y ↦ |S' x y - S x y|) π :=
    (((h'.memLp x).sub (h.memLp x)).integrable (by norm_num)).abs
  rw [h.integral_profileKernel, h'.integral_profileKernel,
    ← integral_sub (h'.integrable_smul hg2 x) (h.integrable_smul hg2 x)]
  refine (norm_integral_le_of_norm_le (hi.const_mul B) (.of_forall fun y ↦ ?_)).trans ?_
  · rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB y) (abs_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ht hB0

/-- A solution for one kernel solves the equation for another kernel at another point, up to an error. -/
@[blueprint "lem:qve-solution-other-data"
  (title := /-- Change of the data -/)
  (statement := /-- Let $m'$ be a solution for the kernel $\kappa'$ at $z'$, \cref{def:qve-solution}. Then $m'$ solves the perturbed equation for $\kappa$ at $z$ with the error $z'-z+\int m'\,d\kappa'_x-\int m'\,d\kappa_x$, \cref{def:qve-perturbed}. -/)
  (proof := /-- Rewrite the equation. The solution has no zeros by \cref{lem:qve-solution-perturbed}. -/)
  (latexEnv := "lemma")]
private theorem IsSolution.isPerturbedSolution_of_ne {κ κ' : Kernel X X} {m : X → ℂ}
    (h : IsSolution κ' a z' m) : IsPerturbedSolution κ a z
      (fun x ↦ z' - z + (∫ y, m y ∂κ' x - ∫ y, m y ∂κ x)) m :=
  ⟨h.measurable, h.bounded, h.isPerturbedSolution.ne_zero, fun x ↦ by rw [h.neg_inv_eq]; ring⟩

/-- At a fixed point of the upper half-plane the solution is Lipschitz along the segment between two
profiles and two spectral parameters. The constant is not uniform near the real axis. -/
@[blueprint "lem:qve-segment-lipschitz"
  (title := /-- The solution along a segment -/)
  (statement := /-- Let $S,S'$ be profiles with bound $M$, \cref{def:qve-profile}, $a$ bounded and measurable, and $\operatorname{Im}z,\operatorname{Im}z'>0$, and suppose that $\int|S'_{xy}-S_{xy}|\,\pi(dy)\le t$ for all $x$. For $0\le\theta\le1$ let $m_\theta$ be the solution of \cref{def:qve-the-solution} for the kernel of $(1-\theta)S+\theta S'$ at $z+\theta(z'-z)$. There is $K$ with $|m_\theta(x)-m_{\theta'}(x)|\le K|\theta-\theta'|$ for all $x,\theta,\theta'$. -/)
  (proof := /-- The heights on the segment are at least $\eta=\min(\operatorname{Im}z,\operatorname{Im}z')$. The data on the segment are profiles, \cref{lem:profile-segment}. Change $z$ first, \cref{lem:qve-solution-lipschitz-height}, and then the profile. The error in the equation is then at most $|\theta-\theta'|t/\eta$ by \cref{lem:profile-kernel-sub,lem:qve-solution-other-data}, and \cref{thm:qve-uniform-stability} applies. -/)
  (latexEnv := "lemma")]
private theorem exists_segment_lipschitz (h : IsProfile π S M) (h' : IsProfile π S' M)
    (ham : Measurable a) (ha : ∀ x, |a x| ≤ A) (hz : 0 < z.im) (hz' : 0 < z'.im)
    (ht : ∀ x, ∫ y, |S' x y - S x y| ∂π ≤ t) :
    ∃ K : ℝ, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ θ' ∈ Icc (0 : ℝ) 1, ∀ x,
      ‖solution (profileKernel π fun x y ↦ (1 - θ) * S x y + θ * S' x y) a (z + θ * (z' - z)) x -
        solution (profileKernel π fun x y ↦ (1 - θ') * S x y + θ' * S' x y) a
          (z + θ' * (z' - z)) x‖ ≤ K * |θ - θ'| := by
  set η := min z.im z'.im
  have hη : 0 < η := lt_min hz hz'
  obtain ⟨K, hK, hst⟩ := exists_forall_norm_sub_solution_le.{u} M (‖z‖ + ‖z' - z‖ + A) hη
  refine ⟨‖z' - z‖ / (η * η) + K * (η⁻¹ * t), fun θ hθ θ' hθ' x ↦ ?_⟩
  have him {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : η ≤ (z + θ * (z' - z)).im := by
    have e : (z + θ * (z' - z)).im = (1 - θ) * z.im + θ * z'.im := by simp; ring
    rw [e]
    nlinarith [min_le_left z.im z'.im, min_le_right z.im z'.im, hθ.1, hθ.2]
  have hP := h.segment h' hθ
  have hP' := h.segment h' hθ'
  have := hP.isFiniteKernel
  have := hP'.isFiniteKernel
  have h1 := norm_solution_sub_solution_le (κ := profileKernel π fun x y ↦ (1 - θ) * S x y +
    θ * S' x y) ham (hη.trans_le (him hθ)) (hη.trans_le (him hθ')) x
  have hsol := isSolution_solution (profileKernel π fun x y ↦ (1 - θ) * S x y + θ * S' x y) ham
    (hη.trans_le (him hθ'))
  have hle (x) : ‖solution (profileKernel π fun x y ↦ (1 - θ) * S x y + θ * S' x y) a
      (z + θ' * (z' - z)) x‖ ≤ (z + θ' * (z' - z)).im⁻¹ :=
    norm_solution_le (hη.trans_le (him hθ')) x
  have h2 := hst (profileKernel π fun x y ↦ (1 - θ') * S x y + θ' * S' x y) a (z + θ' * (z' - z))
    _ _ (η⁻¹ * (|θ - θ'| * t)) ham
    (fun x ↦ ENNReal.toReal_le_coe_of_le_coe (hP'.profileKernel_univ_le x)) (him hθ') (fun x ↦ ?_)
    (hsol.isPerturbedSolution_of_ne (z := z + θ' * (z' - z))) (fun x ↦ (hsol.im_pos x).le) hle
    (fun x ↦ ?_) x
  · have e : ‖z + θ * (z' - z) - (z + θ' * (z' - z))‖ = ‖z' - z‖ * |θ - θ'| := by
      rw [add_sub_add_left_eq_sub, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, mul_comm]
    rw [e] at h1
    have h3 : ‖z' - z‖ * |θ - θ'| / ((z + θ * (z' - z)).im * (z + θ' * (z' - z)).im) ≤
        ‖z' - z‖ * |θ - θ'| / (η * η) := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul (him hθ) (him hθ') hη.le (hη.le.trans (him hθ)))
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add (h1.trans h3) h2
      _ = _ := by ring
  · refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (by simpa using ha x))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ'.1]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) hθ'.2
  · rw [sub_self, zero_add]
    refine hP'.norm_integral_sub_le hP hsol.measurable (B := η⁻¹)
      (fun x ↦ (hle x).trans (inv_anti₀ hη (him hθ'))) ?_
    have e (y : X) : |(1 - θ) * S x y + θ * S' x y - ((1 - θ') * S x y + θ' * S' x y)| =
        |θ - θ'| * |S' x y - S x y| := by rw [← abs_mul]; congr 1; ring
    simp_rw [e]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (ht x) (abs_nonneg _)

end Profile

/-- The conclusion of the next theorem, if the two solutions are known to be close. -/
@[blueprint "prop:qve-dependence-near"
  (title := /-- Dependence on the data for solutions that are close -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ and $r>0$ there are $b>0$ and $K>0$ with the following property. Let $\pi$ be a probability measure, let $S,S'$ be profiles with bound $M$, \cref{def:qve-profile}, let the kernel of $S$ be uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, let $a$ be measurable with $|a|\le A$, and $\operatorname{Im}z,\operatorname{Im}z'>0$. Let $m$ be the solution, \cref{def:qve-the-solution}, for $S$ at $z$ and $m'$ the solution for $S'$ at $z'$. Suppose that $|m|\le\Phi$, $\int\operatorname{Im}m\,d\pi\ge r$ and $\int|S'_{xy}-S_{xy}|\,\pi(dy)\le t$ for all $x$. If $|m'-m|\le b$, then $|m'-m|\le K(|z'-z|+t)$. -/)
  (proof := /-- Let $\lambda,C$ be the constants of \cref{thm:qve-bulk-stability}, $b=\lambda r$ and $B=1+|\Phi|+b$. Then $|m'|\le B$, and $m'$ solves the equation for $S$ at $z$ with an error of at most $B(|z'-z|+t)$ by \cref{lem:qve-solution-other-data,lem:profile-kernel-sub}. The theorem gives the claim with $K=Cr^{-2}B$. -/)
  (latexEnv := "proposition")]
private theorem exists_forall_norm_sub_le_of_norm_sub_le (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ)
    {r : ℝ} (hr : 0 < r) :
    ∃ b K : ℝ, 0 < b ∧ 0 < K ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S S' : X → X → ℝ} {a : X → ℝ} {z z' : ℂ} {t : ℝ},
      IsProfile π S M → IsProfile π S' M → (profileKernel π S).IsUniformlyPrimitive π ρ L →
      Measurable a → (∀ x, |a x| ≤ A) → 0 < z.im → 0 < z'.im →
      (∀ x, ‖solution (profileKernel π S) a z x‖ ≤ Φ) →
      r ≤ ∫ y, (solution (profileKernel π S) a z y).im ∂π →
      (∀ x, ∫ y, |S' x y - S x y| ∂π ≤ t) →
      (∀ x, ‖solution (profileKernel π S') a z' x - solution (profileKernel π S) a z x‖ ≤ b) →
      ∀ x, ‖solution (profileKernel π S') a z' x - solution (profileKernel π S) a z x‖ ≤
        K * (‖z' - z‖ + t) := by
  obtain ⟨lam, C, hlam, hC, hst⟩ := exists_forall_norm_sub_le_of_isPerturbedSolution.{u} M A Φ ρ L
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨lam * r, C / r ^ 2 * (1 + |Φ| + lam * r), by positivity, by positivity, ?_⟩
  intro X _ π _ S S' a z z' t hS hS' hp ham ha hz hz' hΦ hv ht hcl x
  have := hS.isFiniteKernel
  have := hS'.isFiniteKernel
  have hm := isSolution_solution (profileKernel π S) ham hz
  have hm' := isSolution_solution (profileKernel π S') ham hz'
  have hle (x) := (norm_le_norm_add_norm_sub' (solution (profileKernel π S') a z' x)
    (solution (profileKernel π S) a z x)).trans
      (add_le_add ((hΦ x).trans (le_abs_self Φ)) (hcl x))
  refine (hst hS hp ha (hm.isBoundedSolution hz hΦ) (hr.trans_le hv)
    (hm'.isPerturbedSolution_of_ne (z := z)) (D := (1 + |Φ| + lam * r) * (‖z' - z‖ + t))
    (fun x ↦ ?_) (fun x ↦ (hcl x).trans (by gcongr)) x).trans ?_
  · have h1 := hS.norm_integral_sub_le hS' hm'.measurable hle (ht x)
    have h2 : 0 ≤ t := (integral_nonneg fun y ↦ abs_nonneg _).trans (ht x)
    have h3 : 0 ≤ (|Φ| + lam * r) * ‖z' - z‖ := by positivity
    refine (norm_add_le _ _).trans ((add_le_add_right h1 _).trans ?_)
    nlinarith
  · have h2 : 0 ≤ t := (integral_nonneg fun y ↦ abs_nonneg _).trans (ht x)
    rw [← mul_assoc]
    gcongr

/-- **Dependence of the solution on the profile and the spectral parameter.** Let the solution `m` for
the profile `S` at `z` be bounded by `Φ`, with an average of `Im m` of at least `r`. If the rows of
`S' - S` have `L¹` norm at most `t`, and `|z' - z| + t ≤ c`, then the solution for `S'` at `z'` differs
from `m` by at most `K (|z' - z| + t)`. The profile `S'` need not be primitive. The constants depend
neither on the heights of `z` and `z'` nor on the space. -/
@[blueprint "thm:qve-dependence"
  (title := /-- Dependence on the profile and on the spectral parameter -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ and $r>0$ there are $c,K>0$ with the following property. Let $\pi$ be a probability measure, let $S,S'$ be profiles with bound $M$, \cref{def:qve-profile}, let the kernel of $S$ be uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, let $a$ be measurable with $|a|\le A$, and $\operatorname{Im}z,\operatorname{Im}z'>0$. Let $m$ be the solution, \cref{def:qve-the-solution}, for $S$ at $z$ and $m'$ the solution for $S'$ at $z'$. Suppose that $|m|\le\Phi$, $\int\operatorname{Im}m\,d\pi\ge r$ and $\int|S'_{xy}-S_{xy}|\,\pi(dy)\le t$ for all $x$. If $|z'-z|+t\le c$, then $|m'_x-m_x|\le K(|z'-z|+t)$ for all $x$. -/)
  (proof := /-- Join the data by a segment, \cref{lem:profile-segment}, and let $m_\theta$ be the solutions along it. By \cref{prop:qve-dependence-near} $|m_\theta-m|\le b$ implies $|m_\theta-m|\le K(|z'-z|+t)$, which is at most $\frac b2$ if $c$ is small. By \cref{lem:continuity-argument,lem:qve-segment-lipschitz} $|m_\theta-m|\le\frac b2$ for $\theta=1$. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_solution_profile_sub_le (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) {r : ℝ}
    (hr : 0 < r) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S S' : X → X → ℝ} {a : X → ℝ} {z z' : ℂ} {t : ℝ},
      IsProfile π S M → IsProfile π S' M → (profileKernel π S).IsUniformlyPrimitive π ρ L →
      Measurable a → (∀ x, |a x| ≤ A) → 0 < z.im → 0 < z'.im →
      (∀ x, ‖solution (profileKernel π S) a z x‖ ≤ Φ) →
      r ≤ ∫ y, (solution (profileKernel π S) a z y).im ∂π →
      (∀ x, ∫ y, |S' x y - S x y| ∂π ≤ t) → ‖z' - z‖ + t ≤ c → ∀ x,
        ‖solution (profileKernel π S') a z' x - solution (profileKernel π S) a z x‖ ≤
          K * (‖z' - z‖ + t) := by
  obtain ⟨b, K, hb, hK, hst⟩ := exists_forall_norm_sub_le_of_norm_sub_le.{u} M A Φ ρ L hr
  refine ⟨b / 2 / K, K, by positivity, hK, ?_⟩
  intro X _ π _ S S' a z z' t hS hS' hp ham ha hz hz' hΦ hv ht hc
  rw [le_div_iff₀ hK] at hc
  have key {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hcl : ∀ x, ‖solution
      (profileKernel π fun x y ↦ (1 - θ) * S x y + θ * S' x y) a (z + θ * (z' - z)) x -
        solution (profileKernel π S) a z x‖ ≤ b) (x : X) :
      ‖solution (profileKernel π fun x y ↦ (1 - θ) * S x y + θ * S' x y) a
        (z + θ * (z' - z)) x - solution (profileKernel π S) a z x‖ ≤ K * (‖z' - z‖ + t) := by
    have him : 0 < (z + θ * (z' - z)).im := by
      have e : (z + θ * (z' - z)).im = (1 - θ) * z.im + θ * z'.im := by simp; ring
      rw [e]
      rcases hθ.1.eq_or_lt with h | h
      · simpa [← h] using hz
      · nlinarith [mul_pos h hz', mul_nonneg (sub_nonneg.2 hθ.2) hz.le]
    refine (hst hS (hS.segment hS' hθ) hp ham ha hz him hΦ hv (t := t) (fun x ↦ ?_) hcl x).trans ?_
    · have e (y : X) : |(1 - θ) * S x y + θ * S' x y - S x y| = θ * |S' x y - S x y| := by
        rw [← abs_of_nonneg hθ.1, ← abs_mul, abs_of_nonneg hθ.1]; congr 1; ring
      simp_rw [e]
      rw [integral_const_mul]
      exact (mul_le_of_le_one_left (integral_nonneg fun y ↦ abs_nonneg _) hθ.2).trans (ht x)
    · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ.1]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
  obtain ⟨K', hK'⟩ := exists_segment_lipschitz hS hS' ham ha hz hz' ht
  have h1 := norm_le_of_forall_norm_le_two_mul (b := b / 2) (K := K') (by positivity)
    (u := fun θ x ↦ solution (profileKernel π fun x y ↦ (1 - θ) * S x y + θ * S' x y) a
      (z + θ * (z' - z)) x - solution (profileKernel π S) a z x)
    (fun s hs θ hθ x ↦ by simpa only [sub_sub_sub_cancel_right] using hK' s hs θ hθ x)
    (fun x ↦ by simp) fun θ hθ h x ↦ (key hθ (fun x ↦ (h x).trans_eq (by ring)) x).trans (by
      linarith)
  intro x
  simpa using key (θ := 1) ⟨zero_le_one, le_rfl⟩ (fun x ↦ (h1 x).trans (by linarith)) x

/-! ### Boundary values -/

/-- The points `τ + i η` tend to `τ` in the upper half-plane as `η → 0`. -/
-- leanbrowse: supporting = elementary limit
@[blueprint "lem:vertical-approach"
  (title := /-- Vertical approach to a real point -/)
  (statement := /-- Let $\tau\in\mathbb R$. Then $\tau+i\eta\to\tau$ within the upper half-plane as $\eta\to0^+$. -/)
  (proof := /-- Continuity. -/)
  (latexEnv := "lemma")]
theorem tendsto_add_mul_I_nhdsWithin (τ : ℝ) :
    Tendsto (fun η : ℝ ↦ (τ : ℂ) + η * Complex.I) (𝓝[>] 0) (𝓝[{z | 0 < z.im}] τ) := by
  refine tendsto_nhdsWithin_iff.2
    ⟨?_, eventually_mem_nhdsWithin.mono fun η hη ↦ by simpa using hη⟩
  have : Continuous fun η : ℝ ↦ (τ : ℂ) + η * Complex.I := by fun_prop
  simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds

/-- A function in the upper half-plane that is Lipschitz at the real point `τ`, up to an error that is
arbitrarily small, extends continuously to `τ`. -/
@[blueprint "lem:extension-of-lipschitz"
  (title := /-- Existence of a boundary value -/)
  (statement := /-- Let $f$ be a function on the upper half-plane, $\tau\in\mathbb R$ and $c,K>0$. Suppose that for arbitrarily small $\eta>0$ there is $v$ with $|f(z)-v|\le K(|z-\tau|+\eta)$ for all $z$ with $|z-\tau|\le c$. Then $f$ has a limit at $\tau$. -/)
  (proof := /-- $|f(z)-f(w)|\le K(|z-\tau|+|w-\tau|+2\eta)$, so that $f$ has the Cauchy property at $\tau$. -/)
  (latexEnv := "lemma")]
private theorem tendsto_extendFrom_of_frequently {f : ℂ → ℂ} {τ c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (h : ∃ᶠ η : ℝ in 𝓝[>] 0, ∃ v : ℂ, ∀ z : ℂ, 0 < z.im → ‖z - τ‖ ≤ c →
      ‖f z - v‖ ≤ K * (‖z - τ‖ + η)) :
    Tendsto f (𝓝[{z | 0 < z.im}] τ) (𝓝 (extendFrom {z | 0 < z.im} f τ)) := by
  have : (𝓝[{z : ℂ | 0 < z.im}] (τ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [Complex.closure_setOfPred_lt_im]; simp)
  refine tendsto_extendFrom (cauchy_map_iff_exists_tendsto.1 ?_)
  refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ⟨_, image_mem_map
    (inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds _
      (show 0 < min c (ε / (8 * K)) by positivity))), ?_⟩⟩
  rintro _ ⟨z, ⟨hz, hzc⟩, rfl⟩ _ ⟨w, ⟨hw, hwc⟩, rfl⟩
  rw [mem_closedBall_iff_norm, le_min_iff] at hzc hwc
  obtain ⟨η, ⟨v, hv⟩, hη⟩ := (h.and_eventually
    (Ioc_mem_nhdsGT (show 0 < ε / (8 * K) by positivity))).exists
  have e : K * (ε / (8 * K)) = ε / 8 := by field_simp
  have h1 := (hv z hz hzc.1).trans (mul_le_mul_of_nonneg_left (add_le_add hzc.2 hη.2) hK.le)
  have h2 := (hv w hw hwc.1).trans (mul_le_mul_of_nonneg_left (add_le_add hwc.2 hη.2) hK.le)
  rw [mul_add, e] at h1 h2
  rw [dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ v _).trans_lt ?_
  rw [norm_sub_rev v]
  linarith

/-- **Boundary values of the solution, and their dependence on the data.** Suppose that for arbitrarily
small heights above the real point `τ` the solution for the profile `S` is bounded by `Φ` and the
average of its imaginary part is at least `r`. Then it extends continuously to `τ`, and the solution for
every nearby profile `S'` at every nearby point differs from the boundary value by at most
`K (|z - τ| + t)`. The case `S' = S`, `t = 0` says that the solution is Lipschitz at `τ`. -/
@[blueprint "thm:qve-boundary-value"
  (title := /-- Boundary values and their dependence on the data -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ and $r>0$ there are $c,K>0$ with the following property. Let $\pi$ be a probability measure, let $S,S'$ be profiles with bound $M$, \cref{def:qve-profile}, let the kernel of $S$ be uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, let $a$ be measurable with $|a|\le A$, and $\tau\in\mathbb R$. Suppose that $\int|S'_{xy}-S_{xy}|\,\pi(dy)\le t$ for all $x$, and that the solution $m$ for $S$, \cref{def:qve-the-solution}, satisfies $|m(\tau+i\eta)|\le\Phi$ and $\int\operatorname{Im}m(\tau+i\eta)\,d\pi\ge r$ for arbitrarily small $\eta>0$. Then $m_x$ has a limit at $\tau$ in the upper half-plane, which is the boundary value $m_x(\tau)$ of \cref{def:qve-extended-solution}, and the solution $m'$ for $S'$ satisfies $|m'_x(z)-m_x(\tau)|\le K(|z-\tau|+t)$ for all $x$ and all $z$ in the upper half-plane with $|z-\tau|+t\le c$. -/)
  (proof := /-- Apply \cref{thm:qve-dependence} at $\tau+i\eta$ with small $\eta$. For $S'=S$ it gives $|m(z)-m(z')|\le K(|z-\tau|+|z'-\tau|+2\eta)$, hence the limit exists, \cref{lem:extension-of-lipschitz}. For general $S'$ let $\eta\to0$, \cref{lem:vertical-approach}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_solution_sub_extendedSolution_le (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ)
    {r : ℝ} (hr : 0 < r) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S S' : X → X → ℝ} {a : X → ℝ} {τ t : ℝ},
      IsProfile π S M → IsProfile π S' M → (profileKernel π S).IsUniformlyPrimitive π ρ L →
      Measurable a → (∀ x, |a x| ≤ A) →
      (∃ᶠ η : ℝ in 𝓝[>] 0, (∀ x, ‖solution (profileKernel π S) a (τ + η * Complex.I) x‖ ≤ Φ) ∧
        r ≤ ∫ y, (solution (profileKernel π S) a (τ + η * Complex.I) y).im ∂π) →
      (∀ x, ∫ y, |S' x y - S x y| ∂π ≤ t) → ∀ x,
        Tendsto (fun z ↦ solution (profileKernel π S) a z x) (𝓝[{z | 0 < z.im}] τ)
          (𝓝 (extendedSolution (profileKernel π S) a τ x)) ∧
        ∀ z : ℂ, 0 < z.im → ‖z - τ‖ + t ≤ c →
          ‖solution (profileKernel π S') a z x - extendedSolution (profileKernel π S) a τ x‖ ≤
            K * (‖z - τ‖ + t) := by
  obtain ⟨c, K, hc, hK, h⟩ := exists_forall_norm_solution_profile_sub_le.{u} M A Φ ρ L hr
  refine ⟨c / 2, K, by positivity, hK, ?_⟩
  intro X _ π _ S S' a τ t hS hS' hp ham ha hf ht x
  -- The estimate at an arbitrarily small height.
  have key {S'' : X → X → ℝ} (hS'' : IsProfile π S'' M) {u : ℝ}
      (hu : ∀ x, ∫ y, |S'' x y - S x y| ∂π ≤ u) : ∃ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧
      ∀ z : ℂ, 0 < z.im → ‖z - τ‖ + u ≤ c / 2 → ‖solution (profileKernel π S'') a z x -
        solution (profileKernel π S) a (τ + η * Complex.I) x‖ ≤ K * (‖z - τ‖ + η + u) := by
    refine (hf.and_eventually (Ioc_mem_nhdsGT (show 0 < c / 2 by positivity))).mono ?_
    rintro η ⟨⟨h1, h2⟩, hη⟩
    refine ⟨hη.1, fun z hz hzc ↦ ?_⟩
    have h3 : ‖z - (τ + η * Complex.I)‖ ≤ ‖z - τ‖ + η := by
      rw [← sub_sub]
      refine (norm_sub_le _ _).trans_eq ?_
      simp [abs_of_pos hη.1]
    refine (h hS hS'' hp ham ha (by simpa using hη.1) hz h1 h2 hu (by linarith [hη.2]) x).trans ?_
    gcongr
  have hlim : Tendsto (fun z ↦ solution (profileKernel π S) a z x) (𝓝[{z | 0 < z.im}] τ)
      (𝓝 (extendedSolution (profileKernel π S) a τ x)) := by
    refine tendsto_extendFrom_of_frequently (half_pos hc) hK
      ((key hS (u := 0) (by simp)).mono fun η h ↦
        ⟨solution (profileKernel π S) a (τ + η * Complex.I) x, fun z hz hzc ↦ ?_⟩)
    simpa using h.2 z hz (by simpa using hzc)
  refine ⟨hlim, fun z hz hzc ↦ ?_⟩
  have h1 := (tendsto_const_nhds (x := solution (profileKernel π S') a z x)).sub (hlim.comp
    (tendsto_add_mul_I_nhdsWithin τ))
  have h2 : Tendsto (fun η : ℝ ↦ K * (‖z - τ‖ + η + t)) (𝓝[>] 0) (𝓝 (K * (‖z - τ‖ + 0 + t))) :=
    ((Continuous.tendsto (by fun_prop) 0)).mono_left nhdsWithin_le_nhds
  rw [add_zero] at h2
  exact le_of_tendsto_of_tendsto_of_frequently h1.norm h2 ((key hS' ht).mono fun η h ↦ h.2 z hz hzc)

/-! ### Large heights -/

/-- **Dependence on the profile at large heights.** If `(Im z) ^ 2 ≥ 2 M`, the solutions for two profiles
with bound `M` differ by at most `2 t / (Im z) ^ 3`, where `t` bounds the `L¹` norms of the rows of the
difference. The profiles need not be primitive, and the shift need not be bounded. -/
@[blueprint "prop:qve-dependence-large-height"
  (title := /-- Dependence on the profile at large heights -/)
  (statement := /-- Let $\pi$ be a probability measure, let $S,S'$ be profiles with bound $M$, \cref{def:qve-profile}, $a$ measurable, and $\int|S'_{xy}-S_{xy}|\,\pi(dy)\le t$ for all $x$. If $\operatorname{Im}z>0$ and $(\operatorname{Im}z)^2\ge2M$, the solutions $m,m'$ of \cref{def:qve-the-solution} for the kernels of $S$ and $S'$ satisfy $|m'_x-m_x|\le2t(\operatorname{Im}z)^{-3}$ for all $x$. -/)
  (proof := /-- Let $y=\operatorname{Im}z$. Then $|m|,|m'|\le\frac1y$ by \cref{cor:qve-solution-norm}, and $m'_x-m_x=m_xm'_x\bigl(\int m'\,d\kappa'_x-\int m\,d\kappa_x\bigr)$ by \cref{lem:qve-solution-other-data,lem:qve-difference}. By \cref{lem:profile-kernel-sub,lem:profile-kernel-bounded} the supremum $s$ of $|m'-m|$ satisfies $s\le y^{-2}(\frac ty+Ms)\le ty^{-3}+\frac s2$. -/)
  (latexEnv := "proposition")]
theorem norm_solution_profile_sub_le_of_two_mul_le {X : Type*} [MeasurableSpace X] {π : Measure X}
    [IsProbabilityMeasure π] {S S' : X → X → ℝ} {a : X → ℝ} {M : ℝ≥0} {z : ℂ} {t : ℝ}
    (hS : IsProfile π S M) (hS' : IsProfile π S' M) (ha : Measurable a) (hz : 0 < z.im)
    (hM : 2 * M ≤ z.im ^ 2) (ht : ∀ x, ∫ y, |S' x y - S x y| ∂π ≤ t) (x : X) :
    ‖solution (profileKernel π S') a z x - solution (profileKernel π S) a z x‖ ≤
      2 * t / z.im ^ 3 := by
  have := hS.isFiniteKernel
  have := hS'.isFiniteKernel
  set m := solution (profileKernel π S) a z
  set m' := solution (profileKernel π S') a z
  have hm : IsSolution _ a z m := isSolution_solution (profileKernel π S) ha hz
  have hm' : IsSolution _ a z m' := isSolution_solution (profileKernel π S') ha hz
  have b (x) : ‖m x‖ ≤ z.im⁻¹ := norm_solution_le hz x
  have b' (x) : ‖m' x‖ ≤ z.im⁻¹ := norm_solution_le hz x
  have hbdd : BddAbove (range fun x ↦ ‖m' x - m x‖) :=
    ⟨z.im⁻¹ + z.im⁻¹, by rintro _ ⟨x, rfl⟩; exact (norm_sub_le _ _).trans (add_le_add (b' x) (b x))⟩
  set s := ⨆ x, ‖m' x - m x‖
  have hs (x) : ‖m' x - m x‖ ≤ s := le_ciSup hbdd x
  have key (x : X) : ‖m' x - m x‖ ≤ z.im⁻¹ * z.im⁻¹ * (z.im⁻¹ * t + s * M) := by
    have h1 := hm.isPerturbedSolution.sub_div_sub_eq (hm'.isPerturbedSolution_of_ne (z := z)) x
    simp only [Pi.zero_apply, sub_self, sub_zero, zero_add] at h1
    have h2 : m' x - m x = m x * m' x * (∫ y, m' y ∂profileKernel π S' x -
        ∫ y, m' y ∂profileKernel π S x + ∫ y, (m' y - m y) ∂profileKernel π S x) := by
      rw [← h1]
      have := hm.isPerturbedSolution.ne_zero x
      have := hm'.isPerturbedSolution.ne_zero x
      field_simp
      ring
    rw [h2, norm_mul, norm_mul]
    refine mul_le_mul (mul_le_mul (b x) (b' x) (norm_nonneg _) (by positivity))
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) (by positivity)
    · exact hS.norm_integral_sub_le hS' hm'.measurable b' (ht x)
    · exact hS.norm_integral_profileKernel_le hs x
  have : Nonempty X := ⟨x⟩
  have hs' : s ≤ z.im⁻¹ * z.im⁻¹ * (z.im⁻¹ * t + s * M) := ciSup_le key
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hs x)
  refine (hs x).trans ?_
  have e : z.im⁻¹ * z.im⁻¹ * (z.im⁻¹ * t + s * M) = (t / z.im + s * M) / z.im ^ 2 := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)] at hs'
  rw [show 2 * t / z.im ^ 3 = 2 * (t / z.im) / z.im ^ 2 by field_simp, le_div_iff₀ (by positivity)]
  nlinarith

end QVE

end

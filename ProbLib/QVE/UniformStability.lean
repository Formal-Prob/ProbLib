/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Existence

import Architect

/-!
# Linear stability of the quadratic vector equation away from the real axis

For spectral parameters in a compact subset of the upper half-plane an approximate solution of the
quadratic vector equation is close to the solution in the supremum norm, with an error that is linear
in the error of the equation. The kernel is an arbitrary finite kernel: neither symmetry nor
primitivity is assumed. This applies to block matrices, whose kernels are never primitive.

The file differs from its neighbours in the norm and in the hypotheses. In
`ProbLib.QVE.ApproximateSolution` the kernel is reversible and the errors are measured in `L¹`. In
`ProbLib.QVE.Stability` the spectral parameter may approach the real axis, but the kernel is
primitive and the approximate solution is assumed to be close to the solution from the start.

The proof measures the distance to the solution in the hyperbolic metric, in which the fixed point
map is a contraction, and uses that all values in the range of the map have an imaginary part
bounded from below.

## Main statements

* `QVE.exists_forall_norm_sub_solution_le`: linear stability in the supremum norm.

## Tags

quadratic vector equation, stability, hyperbolic contraction
-/

public section

open MeasureTheory ProbabilityTheory

universe u

namespace QVE

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} {a : X → ℝ} {z : ℂ} {u v g : X → ℂ}
  {d : X → ℂ} {M R c q s δ : ℝ}

/-- The values of the fixed point map have an imaginary part that is bounded from below. -/
@[blueprint "lem:qve-step-im-lower"
  (title := /-- Lower bound for the imaginary part of the step map -/)
  (statement := /-- Let $\kappa_x(X)\le M$, $\operatorname{Im}z=\eta>0$ and $|z+a_x|\le R$. For $u$ in the set $\mathcal D_z$ of \cref{def:qve-step-domain} the map of \cref{def:qve-step} satisfies $\operatorname{Im}\Phi(u)_x\ge\eta/(R+M/\eta)^2$. -/)
  (proof := /-- $\operatorname{Im}(-1/w)=\operatorname{Im}w/|w|^2$ for $w=z+a_x+\int u\,d\kappa_x$, and $|w|\le R+M/\eta$. -/)
  (latexEnv := "lemma")]
theorem le_im_step [IsFiniteKernel κ] (hz : 0 < z.im) (hM : ∀ x, (κ x).real Set.univ ≤ M)
    (hR : ∀ x, ‖z + a x‖ ≤ R) (hu : u ∈ stepDomain X z) (x : X) :
    z.im / (R + M / z.im) ^ 2 ≤ (step κ a z u x).im := by
  set w := z + a x + ∫ y, u y ∂κ x with hw
  have h1 : z.im ≤ w.im := im_le_im_add_integral (fun y ↦ (hu.2 y).1) x
  have h2 : ‖w‖ ≤ R + M / z.im := by
    refine (norm_add_le _ _).trans (add_le_add (hR x) ?_)
    refine (norm_integral_le_of_norm_le_const (.of_forall fun y ↦ (hu.2 y).2)).trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hM x) (inv_pos.2 hz).le
  have h3 : 0 < ‖w‖ := norm_pos_iff.2 fun h ↦ by
    rw [h, Complex.zero_im] at h1
    exact hz.not_ge h1
  have h4 : (step κ a z u x).im = w.im / ‖w‖ ^ 2 := by
    rw [step, ← hw, Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq, neg_div, neg_neg]
  have h5 := hz.trans_le h1
  rw [h4]
  gcongr

/-- One step of the comparison with the solution in the hyperbolic metric. The numbers `x`, `y`, `t`
are the imaginary parts of the approximate solution, of its image and of the solution. -/
private theorem le_of_le_add {n x y t : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hx : c / 2 ≤ x) (ht : c ≤ t) (hyx : y ≤ x + δ) (hn : n ≤ δ + √(q ^ 2 * s ^ 2 * (y * t))) :
    n ≤ (2 * δ / c + q * s * (1 + δ / c)) * √(x * t) := by
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < t := by linarith
  have h1 : c / 2 ≤ √(x * t) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h2 : √(q ^ 2 * s ^ 2 * (y * t)) ≤ q * s * (1 + δ / c) * √(x * t) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h0 : (q * s * (1 + δ / c) * √(x * t)) ^ 2 =
        q ^ 2 * s ^ 2 * ((1 + δ / c) ^ 2 * (x * t)) := by
      rw [mul_pow, Real.sq_sqrt (mul_pos hx0 ht0).le]
      ring
    rw [h0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h3 : δ ≤ x * (2 * (δ / c)) := by
      have h0 : 0 ≤ 2 * (δ / c) := by positivity
      have := mul_le_mul_of_nonneg_right hx h0
      refine le_trans (le_of_eq ?_) this
      field_simp
    have h4 : y ≤ (1 + δ / c) ^ 2 * x := by nlinarith [sq_nonneg (δ / c)]
    nlinarith
  have h5 : δ ≤ 2 * δ / c * √(x * t) := by
    have h0 : 0 ≤ 2 * δ / c := by positivity
    have := mul_le_mul_of_nonneg_left h1 h0
    refine le_trans (le_of_eq ?_) this
    field_simp
  linarith

/-- The bound for the supremum `s` that follows from one step of the comparison. -/
private theorem le_div_of_le_add_mul (hc : 0 < c) (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hq1 : q < 1)
    (hδc : δ ≤ c * (1 - q) / 2) (h : s ≤ 2 * δ / c + q * s * (1 + δ / c)) :
    s ≤ 4 * δ / (c * (1 - q)) := by
  have h4 : δ / c ≤ (1 - q) / 2 := by rw [div_le_iff₀ hc]; linarith
  have h5 : q * s * (δ / c) ≤ s * ((1 - q) / 2) := by
    refine mul_le_mul (mul_le_of_le_one_left hs hq1.le) h4 (by positivity) hs
  rw [le_div_iff₀ (mul_pos hc (by linarith))]
  have h6 : 2 * δ / c * c = 2 * δ := by field_simp
  nlinarith

private theorem sqrt_im_mul_im_le {x y : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (hy0 : 0 ≤ y.im) : √(x.im * y.im) ≤ r := by
  have hr : 0 ≤ r := (norm_nonneg x).trans hx
  refine Real.sqrt_le_iff.2 ⟨hr, ?_⟩
  rw [pow_two]
  exact mul_le_mul ((Complex.im_le_norm _).trans hx) ((Complex.im_le_norm _).trans hy) hy0 hr

/-- Linear stability for a small error. -/
private theorem norm_sub_solution_le_of_small [IsFiniteKernel κ] (h : IsPerturbedSolution κ a z d g)
    (ha : Measurable a) (hz : 0 < z.im) (hM : ∀ x, (κ x).real Set.univ ≤ M)
    (hR : ∀ x, ‖z + a x‖ ≤ R) (hg0 : ∀ x, 0 ≤ (g x).im) (hg1 : ∀ x, ‖g x‖ ≤ z.im⁻¹)
    (hc : 0 < c) (hcz : c ≤ z.im / (R + M / z.im) ^ 2) (hq : 0 ≤ q) (hq1 : q < 1)
    (hqM : M / (M + z.im ^ 2) ≤ q ^ 2) (hδ : ∀ x, z.im⁻¹ * z.im⁻¹ * ‖d x‖ ≤ δ)
    (hδc : δ ≤ c * (1 - q) / 2) (x : X) :
    ‖g x - solution κ a z x‖ ≤ 4 * δ / (c * (1 - q)) * z.im⁻¹ := by
  set m := solution κ a z
  have hsol : IsSolution κ a z m := isSolution_solution κ ha hz
  have hg : g ∈ stepDomain X z := ⟨h.measurable, fun x ↦ ⟨hg0 x, hg1 x⟩⟩
  have hm := hsol.mem_stepDomain hz
  have hδ0 : 0 ≤ δ := le_trans (by positivity) (hδ x)
  have h1 (x : X) : ‖g x - step κ a z g x‖ ≤ δ :=
    (norm_sub_rev _ _).trans_le ((h.norm_step_sub_le hz hg0 hg1 x).trans (hδ x))
  have him (x : X) : |(g x).im - (step κ a z g x).im| ≤ δ := by
    simpa using (Complex.abs_im_le_norm _).trans (h1 x)
  have hmc (x : X) : c ≤ (m x).im := by
    rw [← hsol.step_eq]
    exact hcz.trans (le_im_step hz hM hR hm x)
  have hgc (x : X) : c / 2 ≤ (g x).im := by
    have := hcz.trans (le_im_step hz hM hR hg x)
    nlinarith [abs_le.1 (him x)]
  let f : X → ℝ := fun x ↦ √(Complex.hyperbolicGap (g x) (m x))
  have hf (x : X) : ‖g x - m x‖ = f x * √((g x).im * (m x).im) := by
    have h2 := hc.trans_le (hmc x)
    have h3 := (half_pos hc).trans_le (hgc x)
    rw [← Real.sqrt_mul (Complex.hyperbolicGap_nonneg h3.le h2.le),
      Complex.hyperbolicGap, div_mul_cancel₀ _ (by positivity), Real.sqrt_sq (norm_nonneg _)]
  have hpos (x : X) : c / 2 ≤ √((g x).im * (m x).im) :=
    Real.le_sqrt_of_sq_le (by nlinarith [hmc x, hgc x])
  have hle (x : X) : √((g x).im * (m x).im) ≤ z.im⁻¹ :=
    sqrt_im_mul_im_le (hg1 x) (hm.2 x).2 (hc.le.trans (hmc x))
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨2 * z.im⁻¹ / (c / 2), ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hpos x) (Real.sqrt_nonneg _)).trans ?_
    rw [← hf]
    linarith [norm_sub_le (g x) (m x), hg1 x, (hm.2 x).2]
  set s := ⨆ x, f x
  have hs0 : 0 ≤ s := (Real.sqrt_nonneg _).trans (le_ciSup hbdd x)
  have key (x : X) : f x ≤ 2 * δ / c + q * s * (1 + δ / c) := by
    refine le_of_mul_le_mul_right ?_ ((half_pos hc).trans_le (hpos x))
    rw [← hf]
    refine le_of_le_add hc hδ0 hs0 hq (hgc x) (hmc x) (y := (step κ a z g x).im)
      (by linarith [abs_le.1 (him x)]) ?_
    refine (norm_sub_le_norm_sub_add_norm_sub _ (step κ a z g x) _).trans (add_le_add (h1 x) ?_)
    have h2 := hyperbolicGap_step_le (a := a) hz hg hm (fun y ↦ (half_pos hc).trans_le (hgc y))
      (fun y ↦ hc.trans_le (hmc y)) (sq_nonneg s) (fun y ↦ Real.sqrt_le_left hs0 |>.1
        (le_ciSup hbdd y)) (hM x)
    rw [hsol.step_eq] at h2
    refine Real.le_sqrt_of_sq_le ((Complex.hyperbolicGap_le_iff
      (im_step_pos hz hg0 x) (hc.trans_le (hmc x))).1 (h2.trans ?_))
    gcongr
  have hs : s ≤ 2 * δ / c + q * s * (1 + δ / c) := by
    have : Nonempty X := ⟨x⟩
    exact ciSup_le key
  have h3 := le_div_of_le_add_mul hc hδ0 hs0 hq1 hδc hs
  rw [hf]
  exact mul_le_mul ((le_ciSup hbdd x).trans h3) (hle x) (Real.sqrt_nonneg _) (hs0.trans h3)

/-- **Linear stability away from the real axis.** Approximate solutions of the quadratic vector
equation are close to the solution in the supremum norm. The constant `K` depends only on the bound
`M` for the total masses of the kernel, on the bound `R` for `z + a` and on the lower bound `η` for
`Im z`. -/
@[blueprint "thm:qve-uniform-stability"
  (title := /-- Linear stability away from the real axis -/)
  (statement := /-- For all $M,R\in\mathbb R$ and $\eta>0$ there is $K>0$ with the following property. Let $\kappa$ be a finite kernel with $\kappa_x(X)\le M$, $a$ measurable, $\operatorname{Im}z\ge\eta$ and $|z+a_x|\le R$ for all $x$. Let $g$ solve the perturbed equation of \cref{def:qve-perturbed} with an error $|d_x|\le e$, and let $\operatorname{Im}g\ge0$ and $|g|\le1/\operatorname{Im}z$. Then the solution $m$ of \cref{def:qve-the-solution} satisfies $|g_x-m_x|\le Ke$ for all $x$. -/)
  (proof := /-- Let $c$ be the lower bound of \cref{lem:qve-step-im-lower}. The image $\Phi(g)$ differs from $g$ by at most $e/\eta^2$, \cref{lem:qve-step-perturbed}, so that $\operatorname{Im}g\ge c/2$ if $e$ is small. The map $\Phi$ contracts the hyperbolic distance to $m$ by a factor less than one, \cref{prop:qve-step-contraction}. Hence the supremum of $|g-m|/\sqrt{\operatorname{Im}g\operatorname{Im}m}$ is at most a constant times $e$. If $e$ is not small, the trivial bound $|g-m|\le2/\eta$ is sufficient. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_sub_solution_le (M R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type u} [MeasurableSpace X] (κ : Kernel X X) [IsFiniteKernel κ]
      (a : X → ℝ) (z : ℂ) (d g : X → ℂ) (e : ℝ), Measurable a → (∀ x, (κ x).real Set.univ ≤ M) →
      η ≤ z.im → (∀ x, ‖z + a x‖ ≤ R) → IsPerturbedSolution κ a z d g → (∀ x, 0 ≤ (g x).im) →
      (∀ x, ‖g x‖ ≤ z.im⁻¹) → (∀ x, ‖d x‖ ≤ e) → ∀ x, ‖g x - solution κ a z x‖ ≤ K * e := by
  set M' := max M 0
  set R' := max R 0
  have hM' : 0 ≤ M' := le_max_right M 0
  have hR' : 0 ≤ R' := le_max_right R 0
  set q := √(M' / (M' + η ^ 2)) with hq
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
    linarith [pow_pos hη 2]
  set c := η / (R' + M' / η + 1) ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have hcq : 0 < c * (1 - q) := mul_pos hc0 (by linarith)
  refine ⟨4 * (η⁻¹ * η⁻¹) / (c * (1 - q)) * η⁻¹, by positivity, ?_⟩
  intro X _ κ _ a z d g e ha hM hz hR h hg0 hg1 hd x
  have hz0 := hη.trans_le hz
  have hzi : z.im⁻¹ ≤ η⁻¹ := inv_anti₀ hη hz
  have he : 0 ≤ e := (norm_nonneg _).trans (hd x)
  have hle : 4 * (η⁻¹ * η⁻¹ * e) / (c * (1 - q)) * z.im⁻¹ ≤
      4 * (η⁻¹ * η⁻¹) / (c * (1 - q)) * η⁻¹ * e := by
    refine (mul_le_mul_of_nonneg_left hzi (by positivity)).trans_eq ?_
    ring
  refine le_trans ?_ hle
  rcases le_or_gt (η⁻¹ * η⁻¹ * e) (c * (1 - q) / 2) with h1 | h1
  · refine norm_sub_solution_le_of_small h ha hz0 (fun x ↦ (hM x).trans (le_max_left M 0))
      (fun x ↦ (hR x).trans (le_max_left R 0)) hg0 hg1 hc0 ?_ (Real.sqrt_nonneg _) hq1 ?_
      (fun x ↦ ?_) h1 x
    · have h2 : R' + M' / z.im ≤ R' + M' / η + 1 := by
        have : M' / z.im ≤ M' / η := by gcongr
        linarith
      have h3 : 0 < R' + M' / z.im := lt_of_lt_of_le (hz0.trans_le ((le_abs_self _).trans
        (by simpa using Complex.abs_im_le_norm (z + a x)))) (((hR x).trans (le_max_left R 0)).trans
          (le_add_of_nonneg_right (by positivity)))
      rw [hc]
      gcongr
    · rw [Real.sq_sqrt (by positivity)]
      gcongr
    · gcongr
      exact hd x
  · have h2 : ‖g x - solution κ a z x‖ ≤ 2 * z.im⁻¹ := by
      linarith [norm_sub_le (g x) (solution κ a z x), hg1 x,
        norm_solution_le (κ := κ) (a := a) hz0 x]
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (inv_pos.2 hz0).le)
    rw [le_div_iff₀ hcq]
    linarith

end QVE

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Probability.Kernel.Invariance
public import ProbLib.QVE.Existence

import Architect
import ProbLib.Probability.Kernel.Integrable
import ProbLib.Probability.Kernel.Reversible

/-!
# Approximate solutions of the quadratic vector equation

Let the kernel be reversible with respect to a probability measure `π`. A function that satisfies
the quadratic vector equation up to an error which is small in `L¹(π)` is close to the solution in
`L¹(π)`. The bound depends only on `Im z`, on the size of the error and on a bound for the total
masses of the kernel. It holds in the whole upper half-plane, and neither boundedness of the
solution nor a spectral gap is used.

The fixed point map is Lipschitz in `L¹(π)`, so that an approximate solution moves little under
finitely many iterations. After sufficiently many iterations it is close to the solution, by the
hyperbolic contraction in `QVE.norm_iterate_step_sub_le`.

Two other files treat stability in the supremum norm. `ProbLib.QVE.UniformStability` needs an error
that is small at every point, and gives a bound linear in the error, with constants that depend also
on an upper bound for `|z + a|`. `ProbLib.QVE.Stability` reaches the real axis, where it uses a
bound for the solution and a spectral gap. Here the error is small only on average, as for the
diagonal of the Green function of a random matrix with two moments.

## Main statements

* `QVE.exists_forall_integral_norm_sub_solution_le`: for every `ε > 0` the distance in `L¹(π)` is
  at most `ε` plus a constant times the error, and the constant depends only on `ε`, on a lower
  bound for `Im z` and on a bound for the total masses.

## Tags

quadratic vector equation, stability, hyperbolic contraction
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

universe u

namespace QVE

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} {a : X → ℝ} {z : ℂ} {u v g : X → ℂ}
  {d : X → ℂ} {M : ℝ} {π : Measure X}

/-- The bounded function `x ↦ ‖u x - v x‖` is integrable. -/
private theorem integrable_norm_sub_of_mem_stepDomain [IsFiniteMeasure π] (hu : u ∈ stepDomain X z)
    (hv : v ∈ stepDomain X z) : Integrable (fun x ↦ ‖u x - v x‖) π :=
  ((integrable_of_mem_stepDomain hu).sub (integrable_of_mem_stepDomain hv)).norm

/-- The fixed point map is Lipschitz in `L¹(π)` if the kernel is reversible. -/
@[blueprint "lem:qve-step-lipschitz"
  (title := /-- The fixed point map is Lipschitz in the mean -/)
  (statement := /-- Let $\kappa$ be finite and reversible with respect to the probability measure $\pi$, with $\kappa_x(X)\le M$, and let $\operatorname{Im}z=\eta>0$. For $u,v$ in the set $\mathcal D_z$ of \cref{def:qve-step-domain} the map of \cref{def:qve-step} satisfies $\int|\Phi(u)-\Phi(v)|\,d\pi\le\frac M{\eta^2}\int|u-v|\,d\pi$. -/)
  (proof := /-- $\Phi(u)-\Phi(v)=\Phi(u)\Phi(v)\,\kappa(u-v)$, and $\Phi(u),\Phi(v)$ are at most $1/\eta$ by \cref{lem:qve-step-norm}. By reversibility $\int\kappa|u-v|\,d\pi=\int|u-v|\,\kappa_x(X)\,\pi(dx)$. -/)
  (latexEnv := "lemma")]
theorem integral_norm_step_sub_step_le [IsFiniteKernel κ] [IsProbabilityMeasure π]
    (hκ : κ.IsReversible π) (ha : Measurable a) (hz : 0 < z.im) (hM : ∀ x, (κ x).real Set.univ ≤ M)
    (hu : u ∈ stepDomain X z) (hv : v ∈ stepDomain X z) :
    ∫ x, ‖step κ a z u x - step κ a z v x‖ ∂π ≤ M / z.im ^ 2 * ∫ x, ‖u x - v x‖ ∂π := by
  have hi := integrable_norm_sub_of_mem_stepDomain (π := π) hu hv
  have hb (x : X) : ‖‖u x - v x‖‖ ≤ z.im⁻¹ + z.im⁻¹ := by
    simpa using (norm_sub_le _ _).trans (add_le_add (hu.2 x).2 (hv.2 x).2)
  have hum := hu.1
  have hvm := hv.1
  have hne {w : X → ℂ} (hw : w ∈ stepDomain X z) (x : X) : z + a x + ∫ y, w y ∂κ x ≠ 0 := fun h ↦ by
    have := im_le_im_add_integral (z := z) (κ := κ) (a := a) (fun y ↦ (hw.2 y).1) x
    rw [h, Complex.zero_im] at this
    exact hz.not_ge this
  have hpt (x : X) : ‖step κ a z u x - step κ a z v x‖ ≤
      z.im⁻¹ * z.im⁻¹ * (1 * ∫ y, ‖u y - v y‖ ∂κ x) := by
    have he : step κ a z u x - step κ a z v x =
        step κ a z u x * step κ a z v x * ∫ y, (u y - v y) ∂κ x := by
      rw [integral_sub (integrable_of_mem_stepDomain hu) (integrable_of_mem_stepDomain hv)]
      have h1 := hne hu x
      have h2 := hne hv x
      simp only [step]
      field_simp
      ring
    rw [he, norm_mul, norm_mul, one_mul]
    exact mul_le_mul (mul_le_mul (norm_step_le hz (fun y ↦ (hu.2 y).1) x)
      (norm_step_le hz (fun y ↦ (hv.2 y).1) x) (norm_nonneg _) (by positivity))
      (norm_integral_le_integral_norm _) (norm_nonneg _) (by positivity)
  have hr := hκ.integral_mul (u := fun _ ↦ (1 : ℝ)) (v := fun x ↦ ‖u x - v x‖) (C := 1)
    measurable_const (by fun_prop) (by simp) hb
  have hk : Integrable (fun x ↦ 1 * ∫ y, ‖u y - v y‖ ∂κ x) π :=
    κ.integrable_mul_integral π (u := fun _ ↦ (1 : ℝ)) (v := fun x ↦ ‖u x - v x‖) (C := 1)
      measurable_const (by fun_prop) (by simp) hb
  refine (integral_mono (integrable_norm_sub_of_mem_stepDomain (mapsTo_step ha hz hu)
    (mapsTo_step ha hz hv)) (hk.const_mul _) hpt).trans ?_
  rw [integral_const_mul, hr]
  have h1 : ∫ x, ‖u x - v x‖ * ∫ _, (1 : ℝ) ∂κ x ∂π ≤ ∫ x, M * ‖u x - v x‖ ∂π := by
    refine integral_mono_of_nonneg (.of_forall fun x ↦ ?_) (hi.const_mul _) (.of_forall fun x ↦ ?_)
    · simp only [integral_const, smul_eq_mul, mul_one, Pi.zero_apply]; positivity
    · simp only [integral_const, smul_eq_mul, mul_one]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
  rw [integral_const_mul] at h1
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  field_simp

/-- An orbit of the fixed point map stays close to its first point in `L¹(π)`. -/
@[blueprint "lem:qve-orbit-displacement"
  (title := /-- Displacement along an orbit -/)
  (statement := /-- In the setting of \cref{lem:qve-step-lipschitz}, $\int|\Phi^k(u)-u|\,d\pi\le\sum_{j<k}\left(\frac M{\eta^2}\right)^j\int|\Phi(u)-u|\,d\pi$ for all $k\ge0$. -/)
  (proof := /-- Telescope, and apply \cref{lem:qve-step-lipschitz} $j$ times to $\Phi^{j+1}(u)-\Phi^j(u)$. -/)
  (latexEnv := "lemma")]
private theorem integral_norm_iterate_step_sub_le [IsFiniteKernel κ] [IsProbabilityMeasure π]
    (hκ : κ.IsReversible π) (ha : Measurable a) (hz : 0 < z.im) (hM : ∀ x, (κ x).real Set.univ ≤ M)
    (hM0 : 0 ≤ M) (hu : u ∈ stepDomain X z) (k : ℕ) :
    ∫ x, ‖(step κ a z)^[k] u x - u x‖ ∂π ≤
      (∑ j ∈ range k, (M / z.im ^ 2) ^ j) * ∫ x, ‖step κ a z u x - u x‖ ∂π := by
  have hmem (j : ℕ) : (step κ a z)^[j] u ∈ stepDomain X z := (mapsTo_step ha hz).iterate j hu
  have hstep (j : ℕ) : ∫ x, ‖(step κ a z)^[j + 1] u x - (step κ a z)^[j] u x‖ ∂π ≤
      (M / z.im ^ 2) ^ j * ∫ x, ‖step κ a z u x - u x‖ ∂π := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := integral_norm_step_sub_step_le hκ ha hz hM (hmem (j + 1)) (hmem j)
      simp only [← Function.iterate_succ_apply' (step κ a z)] at h
      rw [pow_succ', mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left ih (by positivity))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, add_mul, add_comm (_ * _)]
    refine le_trans ?_ (add_le_add (hstep k) ih)
    rw [← integral_add (integrable_norm_sub_of_mem_stepDomain (hmem _) (hmem _))
      (integrable_norm_sub_of_mem_stepDomain (hmem _) hu)]
    exact integral_mono (integrable_norm_sub_of_mem_stepDomain (hmem _) hu)
      ((integrable_norm_sub_of_mem_stepDomain (hmem _) (hmem _)).add
        (integrable_norm_sub_of_mem_stepDomain (hmem _) hu))
      fun x ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- Explicit stability bound, with the number `k` of iterations as a free parameter. -/
@[blueprint "prop:qve-mean-stability-explicit"
  (title := /-- Stability in the mean, explicit form -/)
  (statement := /-- Let $\kappa$ be finite and reversible with respect to the probability measure $\pi$, with $\kappa_x(X)\le M$, let $a$ be measurable and $\operatorname{Im}z=\eta>0$. Let $g$ solve the perturbed equation of \cref{def:qve-perturbed} with a $\pi$-integrable error $d$, and let $\operatorname{Im}g\ge0$ and $|g|\le1/\eta$. Then the solution $m$ of \cref{def:qve-the-solution} satisfies $\int|g-m|\,d\pi\le\frac{2M}{\eta^3}\left(\frac M{M+\eta^2}\right)^{k/2}+\frac1{\eta^2}\sum_{j\le k}\left(\frac M{\eta^2}\right)^j\int|d|\,d\pi$ for every $k\ge0$. -/)
  (proof := /-- One step of the map $\Phi$ of \cref{def:qve-step} moves $g$ by at most $|d|/\eta^2$, \cref{lem:qve-step-perturbed}. By \cref{lem:qve-orbit-displacement} this bounds the distance from $g$ to $\Phi^{k+1}(g)$. By \cref{thm:qve-orbits} the distance from $\Phi^{k+1}(g)$ to the fixed point $m$ is at most the first term. -/)
  (latexEnv := "proposition")]
theorem IsPerturbedSolution.integral_norm_sub_solution_le [IsFiniteKernel κ]
    [IsProbabilityMeasure π] (h : IsPerturbedSolution κ a z d g) (hκ : κ.IsReversible π)
    (ha : Measurable a) (hz : 0 < z.im) (hM : ∀ x, (κ x).real Set.univ ≤ M)
    (hg0 : ∀ x, 0 ≤ (g x).im) (hg1 : ∀ x, ‖g x‖ ≤ z.im⁻¹) (hd : Integrable d π) (k : ℕ) :
    ∫ x, ‖g x - solution κ a z x‖ ∂π ≤ 2 * M / z.im ^ 3 * √(M / (M + z.im ^ 2)) ^ k +
      (∑ j ∈ range (k + 1), (M / z.im ^ 2) ^ j) * (z.im⁻¹ * z.im⁻¹ * ∫ x, ‖d x‖ ∂π) := by
  have hg : g ∈ stepDomain X z := ⟨h.measurable, fun x ↦ ⟨hg0 x, hg1 x⟩⟩
  have hsol := isSolution_solution κ ha hz
  have hm := hsol.mem_stepDomain hz
  have hk := (mapsTo_step (κ := κ) ha hz).iterate (k + 1) hg
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure π
  have hM0 : 0 ≤ M := measureReal_nonneg.trans (hM x₀)
  have h1 := integral_norm_iterate_step_sub_le hκ ha hz hM hM0 hg (k + 1)
  have h2 : ∫ x, ‖step κ a z g x - g x‖ ∂π ≤ z.im⁻¹ * z.im⁻¹ * ∫ x, ‖d x‖ ∂π := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_norm_sub_of_mem_stepDomain (mapsTo_step ha hz hg) hg)
      (hd.norm.const_mul _) fun x ↦ h.norm_step_sub_le hz hg0 hg1 x
  have h3 (x : X) : ‖g x - solution κ a z x‖ ≤ 2 * M / z.im ^ 3 * √(M / (M + z.im ^ 2)) ^ k +
      ‖(step κ a z)^[k + 1] g x - g x‖ := by
    have h4 := norm_iterate_step_sub_le ha hz hM hg hm k x
    rw [Function.iterate_fixed hsol.step_eq] at h4
    rw [norm_sub_rev _ (g x), add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add_right h4 _)
  refine (integral_mono (integrable_norm_sub_of_mem_stepDomain hg hm) ((integrable_const _).add
    (integrable_norm_sub_of_mem_stepDomain hk hg)) h3).trans ?_
  rw [integral_add' (integrable_const _) (integrable_norm_sub_of_mem_stepDomain hk hg),
    integral_const, probReal_univ, one_smul]
  exact add_le_add_right (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) _

/-- **Stability in the mean.** Approximate solutions of the quadratic vector equation with a
reversible kernel are close to the solution in `L¹(π)`, everywhere in the upper half-plane. The
constant `K` depends only on `ε`, on the bound `M` for the total masses and on the lower bound `η`
for `Im z`. -/
@[blueprint "thm:qve-mean-stability"
  (title := /-- Stability in the mean -/)
  (statement := /-- For all $M\in\mathbb R$, $\eta>0$ and $\varepsilon>0$ there is $K>0$ with the following property. Let $\kappa$ be a finite kernel that is reversible with respect to a probability measure $\pi$, with $\kappa_x(X)\le M$ for all $x$, let $a$ be measurable and $\operatorname{Im}z\ge\eta$. Let $g$ solve the perturbed equation of \cref{def:qve-perturbed} with a $\pi$-integrable error $d$, and let $\operatorname{Im}g\ge0$ and $|g|\le1/\operatorname{Im}z$. Then the solution $m$ of \cref{def:qve-the-solution} satisfies $\int|g-m|\,d\pi\le\varepsilon+K\int|d|\,d\pi$. -/)
  (proof := /-- The first term in \cref{prop:qve-mean-stability-explicit} decreases in $\operatorname{Im}z$ and tends to zero as $k\to\infty$, \cref{lem:qve-rate}. Choose $k$ so that it is at most $\varepsilon$. The factor of the error also decreases in $\operatorname{Im}z$. -/)
  (latexEnv := "theorem")]
theorem exists_forall_integral_norm_sub_solution_le (M : ℝ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {X : Type u} [MeasurableSpace X] (κ : Kernel X X) [IsFiniteKernel κ]
      (π : Measure X) [IsProbabilityMeasure π] (a : X → ℝ) (z : ℂ) (d g : X → ℂ),
      κ.IsReversible π → Measurable a → (∀ x, (κ x).real Set.univ ≤ M) → η ≤ z.im →
      IsPerturbedSolution κ a z d g → (∀ x, 0 ≤ (g x).im) → (∀ x, ‖g x‖ ≤ z.im⁻¹) →
      Integrable d π →
        ∫ x, ‖g x - solution κ a z x‖ ∂π ≤ ε + K * ∫ x, ‖d x‖ ∂π := by
  obtain ⟨k, hk⟩ := ((tendsto_mul_sqrt_div_pow_atTop_nhds_zero (le_max_right M 0) hη).eventually
    (ge_mem_nhds hε)).exists
  set M' := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  refine ⟨(∑ j ∈ range (k + 1), (M' / η ^ 2) ^ j) * (η⁻¹ * η⁻¹), ?_, ?_⟩
  · refine mul_pos (sum_pos' (fun j _ ↦ by positivity) ⟨0, by simp, by simp⟩) (by positivity)
  intro X _ κ _ π _ a z d g hκ ha hM hz h hg0 hg1 hd
  have hd0 : 0 ≤ ∫ x, ‖d x‖ ∂π := integral_nonneg fun _ ↦ norm_nonneg _
  refine (h.integral_norm_sub_solution_le hκ ha (hη.trans_le hz)
    (fun x ↦ (hM x).trans (le_max_left M 0)) hg0 hg1 hd k).trans (add_le_add ?_ ?_)
  · refine le_trans ?_ hk
    gcongr
  · rw [← mul_assoc]
    have := hη.trans_le hz
    gcongr

end QVE

end

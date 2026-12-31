/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import ProbLib.QVE.Measure
public import ProbLib.QVE.Profile
public import ProbLib.QVE.Regularity.Extension

import Architect
import ProbLib.Analysis.HolomorphicRestriction
import ProbLib.Analysis.Stieltjes.Boundary
import ProbLib.Operator.BoundedMeasurable
import ProbLib.QVE.Bounds
import ProbLib.QVE.Regularity.Continuation

/-!
# The densities of the spectral measures

For a primitive profile with a globally bounded solution, the spectral measures have
comparable densities with a common Hölder bound of exponent `1/3`. We identify these
densities and their average from the boundary values of the solution.
Where the average density `ρ` is positive, holomorphic continuation gives real analyticity
and the derivative bound `k! (C / ρ³) ^ k` for `k ≥ 1`.

## Main statements

* `QVE.holderOnWith_integral_im_extendedSolution`: Hölder continuity of the average of `Im m`.
* `QVE.exists_forall_spectralDensity`: all properties of the densities of the `v_x`.
* `QVE.support_spectralMeasure_eq`: all `v_x` have the same support as the density of states.
* `QVE.densityOfStates_eq_withDensity_densityAt`, `QVE.exists_forall_densityAt`: the same for the density of
  states.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.4. The bound for the derivatives does not hold for `k = 0`.

## Tags

quadratic vector equation, density of states, real analytic function, Hölder continuity
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat Topology

namespace QVE

universe u

section Fixed

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ}
  {M : ℝ≥0} {a : X → ℝ} {A Φ : ℝ} {ρ : ℝ≥0∞} {L : ℕ}

/-- The boundary values are real outside a bounded interval. -/
@[blueprint "lem:qve-boundary-real-outside"
  (title := /-- Boundary values far from the origin -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. If $\int\operatorname{Im}m_x(\tau)\,\pi(dx)>0$ for the boundary values, \cref{def:qve-extended-solution}, then $|\tau|\le A+2\sqrt M$. -/)
  (proof := /-- For larger $|\tau|$ one has $\operatorname{Im}m_x(\tau+\mathrm i\eta)\to0$ as $\eta\to0$ by \cref{lem:profile-kernel-finite,lem:profile-kernel-mass,prop:qve-solution-im-outside}. Pass to the boundary by \cref{lem:qve-vertical-limit}. -/)
  (latexEnv := "lemma")]
private theorem abs_le_of_integral_im_pos (hQ : HasBoundedSolution π S a M A ρ L Φ) {τ : ℝ}
    (hτ : 0 < ∫ x, (extendedSolution (profileKernel π S) a τ x).im ∂π) :
    |τ| ≤ A + 2 * √M := by
  have := hQ.isProfile.isFiniteKernel
  by_contra! hc
  have hs := Real.sqrt_nonneg (M : ℝ)
  have hd : 0 < (|τ| - A) ^ 2 - 4 * M := by
    have h₁ : 2 * √(M : ℝ) < |τ| - A := by linarith
    have h₂ := pow_lt_pow_left₀ h₁ (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt M.coe_nonneg] at h₂
    linarith
  refine hτ.not_ge (integral_nonpos fun x ↦ ?_)
  have h₁ := (Complex.continuous_im.tendsto _).comp
    (tendsto_solution_add_mul_I hQ trivial (z := (τ : ℂ)) (by simp) x)
  have h₂ : Tendsto (fun η : ℝ ↦ 4 * η / ((|τ| - A) ^ 2 - 4 * M)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun η : ℝ ↦ 4 * η / ((|τ| - A) ^ 2 - 4 * M)) (𝓝 0)
        (𝓝 (4 * 0 / ((|τ| - A) ^ 2 - 4 * M))) := (tendsto_id.const_mul 4).div_const _
    rw [mul_zero, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto h₁ h₂ ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη0 : 0 < η := hη
  have him : ((τ : ℂ) + η * Complex.I).im = η := by simp
  have hre : ((τ : ℂ) + η * Complex.I).re = τ := by simp
  have hn : |τ| ≤ ‖(τ : ℂ) + η * Complex.I‖ := by
    have := Complex.abs_re_le_norm ((τ : ℂ) + η * Complex.I)
    rwa [hre] at this
  have hM (x : X) : (profileKernel π S x).real Set.univ ≤ M :=
    ENNReal.toReal_le_coe_of_le_coe (hQ.isProfile.profileKernel_univ_le x)
  have h₃ := im_solution_le_of_lt_norm (z := τ + η * Complex.I) hQ.measurable hQ.abs_le hM
    (by rwa [him])
    (hc.trans_le hn) x
  rw [him] at h₃
  refine h₃.trans ?_
  have h₄ : 0 ≤ |τ| - A := by linarith
  gcongr

/-- The average of the boundary values as a function on closed rays. -/
@[blueprint "lem:qve-average-holder"
  (title := /-- Hölder continuity of the average -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-lines}. Let all functions $z\mapsto m_x(z)$ on the closed rays above $J$, \cref{def:qve-extended-solution}, be Hölder continuous with exponent $\frac13$ and constant $C$. Then $z\mapsto\int\operatorname{Im}m_x(z)\,\pi(dx)$ has the same property. -/)
  (proof := /-- Use \cref{thm:qve-extended-solves,lem:qve-perturbed-integrable} for integrability and integrate the inequality for $m_x$. -/)
  (latexEnv := "lemma")]
theorem holderOnWith_integral_im_extendedSolution
    {J : Set ℝ} (hQ : HasBoundedSolutionOn π S a M A ρ L Φ J) {C : ℝ≥0}
    (hC : ∀ x, HolderOnWith C 3⁻¹ (fun z ↦ extendedSolution (profileKernel π S) a z x)
      {z | z.re ∈ J ∧ 0 ≤ z.im}) :
    HolderOnWith C 3⁻¹ (fun z ↦ ∫ x, (extendedSolution (profileKernel π S) a z x).im ∂π)
      {z | z.re ∈ J ∧ 0 ≤ z.im} := by
  have hi {z : ℂ} (hz : z.re ∈ J ∧ 0 ≤ z.im) :
      Integrable (fun x ↦ (extendedSolution (profileKernel π S) a z x).im) π :=
    ((isBoundedSolution_extendedSolution hQ hz.1 hz.2).integrable π).im
  intro z hz w hw
  rw [eDist_nnDist, eDist_nnDist, ← ENNReal.coe_rpow_of_nonneg _ (NNReal.coe_nonneg _),
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnDist, Real.dist_eq,
    ← integral_sub (hi hz) (hi hw)]
  have key := norm_integral_le_of_norm_le_const (μ := π)
    (f := fun x ↦ (extendedSolution (profileKernel π S) a z x).im -
      (extendedSolution (profileKernel π S) a w x).im)
    (C := (C * nnDist z w ^ ((3⁻¹ : ℝ≥0) : ℝ) : ℝ≥0)) (.of_forall fun x ↦ ?_)
  · rwa [probReal_univ, mul_one] at key
  · rw [← Complex.sub_im]
    refine (Complex.abs_im_le_norm _).trans ?_
    have := hC x z hz w hw
    rwa [eDist_nnDist, eDist_nnDist, ← ENNReal.coe_rpow_of_nonneg _ (NNReal.coe_nonneg _),
      ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnDist, dist_eq_norm] at this

/-- **The density of the density of states.** If the solution is bounded on the upper half-plane, then
`QVE.densityAt` is the Lebesgue density of `QVE.densityOfStates` on the whole real axis. -/
@[blueprint "thm:qve-density-of-states-density"
  (title := /-- The density of states has a density -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. The density of states, \cref{def:density-of-states}, has the density $\tau\mapsto\rho(\tau)$ of \cref{def:qve-density-at} with respect to Lebesgue measure on $\mathbb R$. -/)
  (proof := /-- Use \cref{lem:profile-kernel-finite,thm:qve-solution-spec,lem:qve-solution-perturbed,lem:qve-perturbed-integrable} for integrability. The imaginary part of its Stieltjes transform is $\int\operatorname{Im}m_x(z)\,\pi(dx)$ by \cref{thm:density-of-states-transform,lem:qve-extended-solution-eq}. By \cref{lem:qve-average-holder,thm:qve-extended-holder} this function is continuous on the closed upper half-plane. Apply \cref{cor:stieltjes-density-extension}. -/)
  (latexEnv := "theorem")]
theorem densityOfStates_eq_withDensity_densityAt (hQ : HasBoundedSolution π S a M A ρ L Φ) :
    densityOfStates (profileKernel π S) a π =
      volume.withDensity fun τ ↦ ENNReal.ofReal (densityAt (profileKernel π S) a π τ) := by
  have := hQ.isProfile.isFiniteKernel
  obtain ⟨C, hC⟩ := exists_forall_holderOnWith_extendedSolution M A Φ ρ L
  have hu := holderOnWith_integral_im_extendedSolution hQ (hC hQ)
  have key := Measure.restrict_eq_withDensity_of_continuousOn
    (μ := densityOfStates (profileKernel π S) a π) isOpen_univ
    (u := fun z ↦ ∫ x, (extendedSolution (profileKernel π S) a z x).im ∂π)
    (hu.continuousOn (by positivity)) fun z _ hz ↦ by
      rw [resolventTransform_densityOfStates hQ.measurable π hz,
        extendedSolution_of_im_pos hQ.measurable hz]
      exact (integral_im
        ((isSolution_solution _ hQ.measurable hz).isPerturbedSolution.integrable π)).symm
  rwa [Measure.restrict_univ, Measure.restrict_univ] at key

end Fixed

/-- The boundary values near a point with positive density are the values of a bounded holomorphic
function on a disc. -/
@[blueprint "lem:qve-boundary-holomorphic"
  (title := /-- Boundary values and the holomorphic continuation -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $\tau\in\mathbb R$ and let $q=\int\operatorname{Im}m_x(\tau)\,\pi(dx)>0$ for the boundary values, \cref{def:qve-extended-solution}. There is a holomorphic map $G$ from the disc of radius $q^3/C$ around $\tau$ to $\mathcal B(X)$, \cref{def:bounded-measurable}, with $\|G\|\le C$ and $m(t)=G(t)$ for all real $t$ sufficiently close to $\tau$. -/)
  (proof := /-- By \cref{lem:qve-boundary-real-outside} $|\tau|\le A+2\sqrt M$, so \cref{thm:qve-solution-continuation} applies. Since $m(\tau)$ is bounded by $\Phi$, \cref{thm:qve-extended-solves}, so is $q$, and $G$ is bounded by \cref{lem:bounded-measurable-norm-le}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_holomorphic_boundary (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ → ∀ τ : ℝ,
      0 < ∫ x, (extendedSolution (profileKernel π S) a τ x).im ∂π →
      ∃ G : ℂ → BoundedMeasurable X,
        DifferentiableOn ℂ G (Metric.ball (τ : ℂ)
          ((∫ x, (extendedSolution (profileKernel π S) a τ x).im ∂π) ^ 3 / C)) ∧
        (∀ w ∈ Metric.ball (τ : ℂ)
          ((∫ x, (extendedSolution (profileKernel π S) a τ x).im ∂π) ^ 3 / C), ‖G w‖ ≤ C) ∧
        ∀ᶠ t : ℝ in 𝓝 τ, extendedSolution (profileKernel π S) a t = G t := by
  obtain ⟨c, K, hc, hK, hcont⟩ :=
    exists_forall_holomorphic_extendedSolution.{u} M A Φ ρ L (A + 2 * √M)
  set C : ℝ := 1 + c⁻¹ + |Φ| * (1 + K * c)
  have hΦ : 0 ≤ |Φ| * (1 + K * c) := by positivity
  have hci : 0 < c⁻¹ := by positivity
  have hcC : 1 / C ≤ c := by
    rw [one_div]
    exact inv_le_of_inv_le₀ hc (by simp only [C]; linarith)
  refine ⟨C, by simp only [C]; linarith, fun {X _ π _ S a} hQ τ hq ↦ ?_⟩
  set q := ∫ x, (extendedSolution (profileKernel π S) a τ x).im ∂π
  have hC : 0 < C := by simp only [C]; linarith
  have hτ : ‖(τ : ℂ)‖ ≤ A + 2 * √M := by
    rw [Complex.norm_real]; exact abs_le_of_integral_im_pos hQ hq
  have hm := isBoundedSolution_extendedSolution hQ trivial (z := (τ : ℂ)) (by simp)
  obtain ⟨G, hG, hG'⟩ := hcont hQ τ (by simp) hτ hq
  have hsub : Metric.ball (τ : ℂ) (q ^ 3 / C) ⊆ Metric.ball (τ : ℂ) (c * q ^ 3) := by
    refine Metric.ball_subset_ball ?_
    calc q ^ 3 / C = 1 / C * q ^ 3 := by ring
      _ ≤ _ := by gcongr
  have hqΦ : q ≤ |Φ| := by
    have h₁ := norm_integral_le_of_norm_le_const (μ := π) (C := |Φ|)
      (f := fun x ↦ (extendedSolution (profileKernel π S) a τ x).im) (.of_forall fun x ↦
        (Complex.abs_im_le_norm _).trans ((hm.norm_le x).trans (le_abs_self Φ)))
    rw [probReal_univ, mul_one] at h₁
    exact (Real.le_norm_self _).trans h₁
  refine ⟨G, hG.mono hsub, fun w hw ↦ ?_, ?_⟩
  · refine BoundedMeasurable.norm_le_of_forall_le hC.le fun x ↦ ?_
    have h₁ := (hG' w (hsub hw)).2.1 x
    have h₂ : ‖w - τ‖ ≤ c * q ^ 3 := (mem_ball_iff_norm.1 (hsub hw)).le
    have h₃ : K / q ^ 2 * ‖w - τ‖ ≤ K * c * |Φ| := by
      calc _ ≤ K / q ^ 2 * (c * q ^ 3) := by gcongr
        _ = K * c * q := by field_simp
        _ ≤ _ := by gcongr
    have h₄ := norm_le_norm_add_norm_sub' (G w x) (extendedSolution (profileKernel π S) a τ x)
    have h₅ := (hm.norm_le x).trans (le_abs_self Φ)
    simp only [C]
    linarith
  · filter_upwards [Complex.continuous_ofReal.continuousAt.eventually_mem
      (Metric.ball_mem_nhds (τ : ℂ) (show 0 < c * q ^ 3 by positivity))] with t ht
    exact (hG' t ht).2.2 (by simp)

/-- The consequence of the holomorphic continuation for a linear functional of the boundary values. -/
@[blueprint "lem:analytic-functional"
  (title := /-- Derivatives of a functional of the boundary values -/)
  (statement := /-- Let $\ell$ be a bounded linear functional on $\mathcal B(X)$, \cref{def:bounded-measurable}, with $|\ell(g)|\le\|g\|$, let $G$ be holomorphic on the disc of radius $p/C$ around $\tau\in\mathbb R$ with values in $\mathcal B(X)$ and $\|G\|\le C$, where $C\ge1$ and $p>0$, and let $u(t)=\frac1\pi\operatorname{Im}\ell(G(t))$ for all real $t$ near $\tau$. Then $u$ is real analytic at $\tau$ and $|u^{(k)}(\tau)|\le k!\,(C^2/p)^k$ for $k\ge1$. -/)
  (proof := /-- Apply \cref{lem:im-holomorphic-real-analytic,lem:im-holomorphic-cauchy} to $\frac1\pi\ell\circ G$. For $k\ge1$ one has $C\cdot C^k\le C^{2k}$. -/)
  (latexEnv := "lemma")]
private theorem analyticAt_and_abs_iteratedDeriv_le {X : Type*} [MeasurableSpace X]
    (ℓ : BoundedMeasurable X →L[ℂ] ℂ) (hℓ : ∀ g, ‖ℓ g‖ ≤ ‖g‖) {G : ℂ → BoundedMeasurable X}
    {τ p C : ℝ} (hC : 1 ≤ C) (hp : 0 < p) (hG : DifferentiableOn ℂ G (Metric.ball (τ : ℂ) (p / C)))
    (hGC : ∀ w ∈ Metric.ball (τ : ℂ) (p / C), ‖G w‖ ≤ C) {u : ℝ → ℝ}
    (hu : ∀ᶠ t : ℝ in 𝓝 τ, u t = Real.pi⁻¹ * (ℓ (G t)).im) :
    AnalyticAt ℝ u τ ∧ ∀ k : ℕ, 1 ≤ k → |iteratedDeriv k u τ| ≤ k ! * (C ^ 2 / p) ^ k := by
  have hC0 : 0 < C := by linarith
  have hR : 0 < p / C := by positivity
  set f : ℂ → ℂ := fun w ↦ (Real.pi⁻¹ : ℝ) * ℓ (G w)
  have hf : DifferentiableOn ℂ f (Metric.ball (τ : ℂ) (p / C)) :=
    (ℓ.differentiable.comp_differentiableOn hG).const_mul _
  have huf : u =ᶠ[𝓝 τ] fun t : ℝ ↦ (f t).im := hu.mono fun t ht ↦ by
    rw [ht]; exact (Complex.im_ofReal_mul _ _).symm
  refine ⟨(Complex.analyticAt_im_comp_ofReal Metric.isOpen_ball hf
    (Metric.mem_ball_self hR)).congr huf.symm, fun k hk ↦ ?_⟩
  rw [huf.iteratedDeriv_eq k]
  refine (Complex.abs_iteratedDeriv_im_comp_ofReal_le hR hf (B := C) (fun w hw ↦ ?_) k).trans ?_
  · have h₁ : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans ((hℓ _).trans (hGC w hw))
  · have h₁ : C ≤ C ^ k := le_self_pow₀ hC (by lia)
    calc (k ! : ℝ) * C / (p / C) ^ k = k ! * (C * C ^ k / p ^ k) := by
          rw [div_pow]; field_simp
      _ ≤ k ! * (C ^ k * C ^ k / p ^ k) := by gcongr
      _ = _ := by rw [div_pow]; ring

/-- Conversion of the average of the boundary values to the density of states. -/
private theorem mul_div_integral_pow_le {C D q : ℝ} (hD : 1 ≤ D) (hC : D ^ 2 ≤ C) (hq : 0 < q)
    (k : ℕ) : (k ! : ℝ) * (D ^ 2 / q ^ 3) ^ k ≤ k ! * (C / (Real.pi⁻¹ * q) ^ 3) ^ k := by
  have h₁ : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have h₂ : 0 < Real.pi⁻¹ := by positivity
  have h₃ : 0 ≤ C := (sq_nonneg D).trans hC
  gcongr
  exact mul_le_of_le_one_left hq.le h₁

/-- **Regularity of the densities of the spectral measures.** Suppose that the solution is bounded by `Φ`
on the upper half-plane. The spectral measures `v_x` have Lebesgue densities on the whole real axis, which are
comparable, Hölder continuous with exponent `1/3`, and real analytic where the density of states is
positive. The constant depends only on the parameters. The bound for the derivatives is for order `k ≥ 1`. -/
@[blueprint "thm:qve-spectral-density-regularity"
  (title := /-- Regularity of the spectral densities -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $\rho_x$ be as in \cref{def:qve-spectral-density} and $\rho(\tau)=\int\rho_x(\tau)\,\pi(dx)$ as in \cref{def:qve-density-at}. The spectral measure of every $x$, \cref{def:qve-spectral-measure}, has the density $\rho_x$ with respect to Lebesgue measure on $\mathbb R$. For all $x,y$ and all real $\tau,\tau'$: (i) $\rho_x(\tau)\le C\rho_y(\tau)$. (ii) $|\rho_x(\tau)-\rho_x(\tau')|\le C|\tau-\tau'|^{1/3}$. (iii) If $\rho(\tau)>0$, then $\rho_x$ is real analytic at $\tau$ and $|\rho_x^{(k)}(\tau)|\le k!\,\big(C/\rho(\tau)^3\big)^k$ for all $k\ge1$. -/)
  (proof := /-- The first statement is \cref{thm:qve-density-extended}, (i) is \cref{thm:qve-extended-solves,thm:qve-density-comparable} and (ii) is \cref{thm:qve-extended-holder}. For (iii) apply \cref{lem:analytic-functional} to the map $G$ of \cref{lem:qve-boundary-holomorphic} and to the evaluation at $x$ bounded by \cref{lem:bounded-measurable-norm}, with $p=(\pi\rho(\tau))^3$. -/)
  (latexEnv := "theorem")]
theorem exists_forall_spectralDensity (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      (∀ x, spectralMeasure (profileKernel π S) a x = volume.withDensity fun τ ↦
        ENNReal.ofReal (spectralDensity (profileKernel π S) a x τ)) ∧
      (∀ x y τ, spectralDensity (profileKernel π S) a x τ ≤
        C * spectralDensity (profileKernel π S) a y τ) ∧
      (∀ x τ τ', |spectralDensity (profileKernel π S) a x τ -
        spectralDensity (profileKernel π S) a x τ'| ≤ C * |τ - τ'| ^ (3⁻¹ : ℝ)) ∧
      ∀ x τ, 0 < densityAt (profileKernel π S) a π τ →
        AnalyticAt ℝ (spectralDensity (profileKernel π S) a x) τ ∧
        ∀ k : ℕ, 1 ≤ k → |iteratedDeriv k (spectralDensity (profileKernel π S) a x) τ| ≤
          k ! * (C / densityAt (profileKernel π S) a π τ ^ 3) ^ k := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_im_extendedSolution_le.{u} M A Φ ρ L
  obtain ⟨C₂, h₂⟩ := exists_forall_holderOnWith_extendedSolution.{u} M A Φ ρ L
  obtain ⟨C₃, hC₃, h₃⟩ := exists_forall_holomorphic_boundary.{u} M A Φ ρ L
  have hπ : 0 < Real.pi⁻¹ := by positivity
  have hπ1 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hC₂ : (0 : ℝ) ≤ C₂ := C₂.coe_nonneg
  have hC₃' : 0 ≤ C₃ ^ 2 := by positivity
  refine ⟨C₁ + C₂ + C₃ ^ 2, by linarith, fun {X _ π _ S a} hQ ↦
    ⟨spectralMeasure_eq_withDensity_spectralDensity hQ, fun x y τ ↦ ?_,
      fun x τ τ' ↦ ?_, fun x τ hτ ↦ ?_⟩⟩
  · have h0 := (isBoundedSolution_extendedSolution hQ trivial (z := (τ : ℂ))
      (by simp)).im_nonneg y
    calc _ ≤ Real.pi⁻¹ * (C₁ * (extendedSolution (profileKernel π S) a τ y).im) :=
          mul_le_mul_of_nonneg_left (h₁ hQ τ (by simp) x y) hπ.le
      _ = C₁ * spectralDensity (profileKernel π S) a y τ := by rw [spectralDensity]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hπ.le h0)
  · have h := (h₂ hQ x).dist_le (x := (τ : ℂ)) (y := (τ' : ℂ)) (by simp) (by simp)
    have hd : dist (τ : ℂ) τ' = |τ - τ'| := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hd, dist_eq_norm] at h
    rw [spectralDensity, spectralDensity, ← mul_sub, ← Complex.sub_im, abs_mul, abs_of_pos hπ]
    calc _ ≤ 1 * |(extendedSolution (profileKernel π S) a τ x -
            extendedSolution (profileKernel π S) a τ' x).im| := by gcongr
      _ ≤ C₂ * |τ - τ'| ^ (3⁻¹ : ℝ) := by
          rw [one_mul]; exact (Complex.abs_im_le_norm _).trans (by simpa using h)
      _ ≤ _ := by gcongr; linarith
  · have hq := pos_of_mul_pos_right hτ hπ.le
    obtain ⟨G, hG, hG₁, hG₂⟩ := h₃ hQ τ hq
    let ℓ : BoundedMeasurable X →L[ℂ] ℂ := LinearMap.mkContinuous
      { toFun := fun g ↦ g x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
      fun g ↦ by rw [one_mul]; exact g.norm_apply_le x
    obtain ⟨e₁, e₂⟩ := analyticAt_and_abs_iteratedDeriv_le ℓ
      (fun g ↦ g.norm_apply_le x) hC₃ (pow_pos hq 3) hG hG₁
      (u := spectralDensity (profileKernel π S) a x) (hG₂.mono fun t ht ↦ by
        rw [spectralDensity, ht]; rfl)
    exact ⟨e₁, fun k hk ↦ (e₂ k hk).trans (mul_div_integral_pow_le hC₃ (by linarith) hq k)⟩

/-- **All spectral measures have the same support.** Suppose that the solution is bounded on the upper
half-plane. Then the support of the spectral measure `v_x` is the support of the density of states, for
every `x`. -/
@[blueprint "cor:qve-spectral-support"
  (title := /-- The support of the spectral measures -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Then for every $x$ the measure of \cref{def:qve-spectral-measure} at $x$ and the density of states, \cref{def:density-of-states}, have the same support. -/)
  (proof := /-- By \cref{cor:qve-spectral-ac} the spectral measures have the same null sets. A measurable set is a null set of the average if and only if it is a null set of almost all of them, hence of all of them. The support depends on the null sets only. -/)
  (latexEnv := "corollary")]
theorem support_spectralMeasure_eq {X : Type*} [MeasurableSpace X] {π : Measure X}
    [IsProbabilityMeasure π] {S : X → X → ℝ} {M : ℝ≥0} {a : X → ℝ} {A Φ : ℝ} {ρ : ℝ≥0∞} {L : ℕ}
    (hQ : HasBoundedSolution π S a M A ρ L Φ) (x : X) :
    (spectralMeasure (profileKernel π S) a x).support =
      (densityOfStates (profileKernel π S) a π).support := by
  have hac := spectralMeasure_absolutelyContinuous hQ
  refine (Measure.AbsolutelyContinuous.support_mono (.mk fun s hs h ↦ ?_)).antisymm
    (Measure.AbsolutelyContinuous.support_mono (.mk fun s hs h ↦ ?_))
  · rw [densityOfStates, Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_eq_zero_iff (Kernel.measurable_coe _ hs)] at h
    obtain ⟨y, hy⟩ := h.exists
    exact hac x y hy
  · rw [densityOfStates, Measure.bind_apply hs (Kernel.aemeasurable _),
      lintegral_congr fun y ↦ hac y x h, lintegral_zero]

/-- **Regularity of the density of states.** Suppose that the solution is bounded by `Φ` on the upper
half-plane. The density of states is comparable to the density of every spectral measure, Hölder continuous
with exponent `1/3`, and real analytic where it is positive. The constant depends only on the parameters.
By `QVE.densityOfStates_eq_withDensity_densityAt` it is the Lebesgue density. -/
@[blueprint "thm:qve-density-regularity"
  (title := /-- Regularity of the density of states -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. For all $x$ and all real $\tau,\tau'$: (i) $\rho_x(\tau)\le C\rho(\tau)$ and $\rho(\tau)\le C\rho_x(\tau)$. (ii) $|\rho(\tau)-\rho(\tau')|\le C|\tau-\tau'|^{1/3}$. (iii) If $\rho(\tau)>0$, then $\rho$ is real analytic at $\tau$ and $|\rho^{(k)}(\tau)|\le k!\,\big(C/\rho(\tau)^3\big)^k$ for all $k\ge1$. -/)
  (proof := /-- (i) follows from \cref{prop:qve-bounds} for the bounded solution of \cref{thm:qve-extended-solves}, (ii) from \cref{lem:qve-average-holder,thm:qve-extended-holder}. For (iii) apply \cref{lem:analytic-functional} to the map $G$ of \cref{lem:qve-boundary-holomorphic} and to the integral with respect to $\pi$, using \cref{lem:qve-perturbed-integrable,lem:bounded-measurable-norm}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_densityAt (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      (∀ x τ, spectralDensity (profileKernel π S) a x τ ≤
          C * densityAt (profileKernel π S) a π τ ∧
        densityAt (profileKernel π S) a π τ ≤ C * spectralDensity (profileKernel π S) a x τ) ∧
      (∀ τ τ', |densityAt (profileKernel π S) a π τ - densityAt (profileKernel π S) a π τ'| ≤
        C * |τ - τ'| ^ (3⁻¹ : ℝ)) ∧
      ∀ τ, 0 < densityAt (profileKernel π S) a π τ →
        AnalyticAt ℝ (densityAt (profileKernel π S) a π) τ ∧
        ∀ k : ℕ, 1 ≤ k → |iteratedDeriv k (densityAt (profileKernel π S) a π) τ| ≤
          k ! * (C / densityAt (profileKernel π S) a π τ ^ 3) ^ k := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_isBoundedSolution_bounds.{u} M A Φ ρ L
  obtain ⟨C₂, h₂⟩ := exists_forall_holderOnWith_extendedSolution.{u} M A Φ ρ L
  obtain ⟨C₃, hC₃, h₃⟩ := exists_forall_holomorphic_boundary.{u} M A Φ ρ L
  have hπ : 0 < Real.pi⁻¹ := by positivity
  have hπ1 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hC₂ : (0 : ℝ) ≤ C₂ := C₂.coe_nonneg
  have hC₃' : 0 ≤ C₃ ^ 2 := by positivity
  refine ⟨C₁ + C₂ + C₃ ^ 2, by linarith, fun {X _ π _ S a} hQ ↦
    ⟨fun x τ ↦ ?_, fun τ τ' ↦ ?_, fun τ hτ ↦ ?_⟩⟩
  · have hm := isBoundedSolution_extendedSolution hQ trivial (z := (τ : ℂ)) (by simp)
    obtain ⟨-, -, e₁, e₂⟩ := h₁ hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le hm x
    have h0 : 0 ≤ ∫ y, (extendedSolution (profileKernel π S) a τ y).im ∂π :=
      integral_nonneg hm.im_nonneg
    constructor
    · calc _ ≤ Real.pi⁻¹ * (C₁ * ∫ y, (extendedSolution (profileKernel π S) a τ y).im ∂π) :=
            mul_le_mul_of_nonneg_left e₂ hπ.le
        _ = C₁ * densityAt (profileKernel π S) a π τ := by rw [densityAt]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hπ.le h0)
    · calc _ ≤ Real.pi⁻¹ * (C₁ * (extendedSolution (profileKernel π S) a τ x).im) :=
            mul_le_mul_of_nonneg_left e₁ hπ.le
        _ = C₁ * spectralDensity (profileKernel π S) a x τ := by rw [spectralDensity]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hπ.le (hm.im_nonneg x))
  · have h := (holderOnWith_integral_im_extendedSolution hQ
      (h₂ hQ)).dist_le (x := (τ : ℂ)) (y := (τ' : ℂ)) (by simp) (by simp)
    have hd : dist (τ : ℂ) τ' = |τ - τ'| := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hd, Real.dist_eq] at h
    rw [densityAt, densityAt, ← mul_sub, abs_mul, abs_of_pos hπ]
    refine (mul_le_of_le_one_left (abs_nonneg _) hπ1).trans (h.trans ?_)
    rw [NNReal.coe_inv, NNReal.coe_ofNat]
    gcongr
    linarith
  · have hq := pos_of_mul_pos_right hτ hπ.le
    obtain ⟨G, hG, hG₁, hG₂⟩ := h₃ hQ τ hq
    have hℓ (g : BoundedMeasurable X) : ‖integralLinearMap π g‖ ≤ ‖g‖ := by
      refine (norm_integral_le_of_norm_le_const (μ := π)
        (.of_forall g.norm_apply_le)).trans_eq ?_
      rw [probReal_univ, mul_one]
    let ℓ : BoundedMeasurable X →L[ℂ] ℂ :=
      (integralLinearMap π).mkContinuous 1 fun g ↦ by rw [one_mul]; exact hℓ g
    obtain ⟨e₁, e₂⟩ := analyticAt_and_abs_iteratedDeriv_le ℓ hℓ hC₃ (pow_pos hq 3) hG hG₁
      (u := densityAt (profileKernel π S) a π) (hG₂.mono fun t ht ↦ by
        have hi : Integrable (fun x ↦ G t x) π := by
          simp only [← ht]
          exact (isBoundedSolution_extendedSolution hQ trivial (z := (t : ℂ))
            (by simp)).integrable π
        rw [densityAt]
        simp only [ht]
        exact congrArg (Real.pi⁻¹ * ·) (integral_im hi))
    exact ⟨e₁, fun k hk ↦ (e₂ k hk).trans (mul_div_integral_pow_le hC₃ (by linarith) hq k)⟩

end QVE

end

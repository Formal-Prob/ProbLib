/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Topology.ExtendFrom
public import ProbLib.QVE.Regularity.Holder

import Architect
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import ProbLib.Analysis.Stieltjes.Boundary
import ProbLib.Operator.Perron
import ProbLib.QVE.Analytic
import ProbLib.QVE.Stability

/-!
# The solution on the closed upper half-plane

A bound on vertical lines gives a uniform Hölder estimate up to their real endpoints.
Descending from large heights extends the bound to a neighborhood of those lines.
This identifies the full boundary limit and gives the equation with the original bound.
For a global bound the imaginary part on the real axis gives the spectral densities.

## Main definitions

* `QVE.extendedSolution`: the continuous extension.
* `QVE.spectralDensity`, `QVE.densityAt`: the densities of the spectral measures and of their
  average.

## Main statements

* `QVE.exists_forall_holderOnWith_extendedSolution`: Hölder continuity on closed lines.
* `QVE.exists_forall_holderOnWith_extendedSolution_of_bound_on` gives Proposition 7.1 (ii)
  up to the real line.
* `QVE.isBoundedSolution_of_tendsto`: pointwise limits of bounded solutions are bounded solutions.
* `QVE.isBoundedSolution_extendedSolution`: the extension solves the equation.
* `QVE.spectralMeasure_eq_withDensity_spectralDensity`: the density of the spectral measures.
* `QVE.exists_forall_im_extendedSolution_le`: comparability of the densities at different points.
* `QVE.IsBoundedSolution.eq_extendedSolution`: a bounded solution with positive density is the
  extension.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.4 and Proposition 7.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal NNReal Topology

namespace QVE

universe u

section Extension

variable {X : Type*} [MeasurableSpace X]

/-- The extension by continuity of the solution of the quadratic vector equation from the upper
half-plane to its closure. In the upper half-plane it is the solution. At a real point at which the
solution has no limit, and in the lower half-plane, the value has no meaning. -/
@[blueprint "def:qve-extended-solution"
  (title := /-- Extended solution -/)
  (statement := /-- Let $\kappa$ be a finite kernel on $X$, $a\colon X\to\mathbb R$ measurable, and $m(z)$ the solution, \cref{def:qve-the-solution}, in the upper half-plane $\mathbb H$. For $z\in\overline{\mathbb H}$ and $x\in X$ let $\hat m_x(z)=\lim_{\mathbb H\ni w\to z}m_x(w)$ if the limit exists. -/)]
noncomputable def extendedSolution (κ : Kernel X X) (a : X → ℝ) (z : ℂ) (x : X) : ℂ :=
  extendFrom {w : ℂ | 0 < w.im} (fun w ↦ solution κ a w x) z

/-- The value at the real point `τ` of the density of the spectral measure of `x`, that is, `1 / π` times the
imaginary part of the boundary value of the solution. It has a meaning only if the solution extends
continuously to `τ`. For the density of the average of the spectral
measures see `QVE.densityAt`. -/
@[blueprint "def:qve-spectral-density"
  (title := /-- Density of a spectral measure -/)
  (statement := /-- For real $\tau$ let $\rho_x(\tau)=\frac1\pi\operatorname{Im}m_x(\tau)$, where $m(\tau)$ is the boundary value of the solution, \cref{def:qve-extended-solution}. -/)]
noncomputable def spectralDensity (κ : Kernel X X) (a : X → ℝ)
    (x : X) (τ : ℝ) : ℝ :=
  Real.pi⁻¹ * (extendedSolution κ a τ x).im

/-- The value at the real point `τ` of the density of the density of states, that is, `1 / π` times
the average of the imaginary part of the boundary value of the solution. It has a meaning only if
the solution extends continuously to `τ`, for instance above points with bounded solution and
positive density, see `QVE.exists_forall_norm_solution_sub_extendedSolution_le`. -/
@[blueprint "def:qve-density-at"
  (title := /-- Density at a point -/)
  (statement := /-- For real $\tau$ let $\rho(\tau)=\frac1\pi\int\operatorname{Im}m_x(\tau)\,\pi(dx)$, where $m(\tau)$ is the boundary value of the solution, \cref{def:qve-extended-solution}. -/)]
noncomputable def densityAt (κ : Kernel X X) (a : X → ℝ)
    (π : Measure X) (τ : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ x, (extendedSolution κ a τ x).im ∂π

/-- In the upper half-plane the extension is the solution. -/
@[blueprint "lem:qve-extended-solution-eq"
  (title := /-- The extension in the upper half-plane -/)
  (statement := /-- For finite $\kappa$, measurable $a$ and $\operatorname{Im}z>0$, the function of \cref{def:qve-extended-solution} is the solution at $z$. -/)
  (proof := /-- The solution is holomorphic, hence continuous, by \cref{thm:qve-holomorphic}. -/)
  (latexEnv := "lemma")]
theorem extendedSolution_of_im_pos {κ : Kernel X X} [IsFiniteKernel κ] {a : X → ℝ}
    (ha : Measurable a) {z : ℂ} (hz : 0 < z.im) : extendedSolution κ a z = solution κ a z :=
  funext fun x ↦ extendFrom_eq (subset_closure hz)
    ((differentiableOn_solution κ ha x).continuousOn z hz)

/-- **Limits of bounded solutions are bounded solutions.** -/
@[blueprint "prop:qve-bounded-solution-limit"
  (title := /-- Limits of bounded solutions -/)
  (statement := /-- Let $\kappa$ be a finite kernel and let $m_i$ be bounded solutions at $z_i$ with the same bound $\Phi$, \cref{def:qve-bounded-solution}. If $z_i\to z$ and $m_i(x)\to m(x)$ for every $x$ along a nontrivial countably generated filter, then $m$ is a bounded solution at $z$ with bound $\Phi$. -/)
  (proof := /-- By dominated convergence $\int m_i\,d\kappa_x\to\int m\,d\kappa_x$, so that $m_x(z+a_x+\int m\,d\kappa_x)=-1$. The other properties are closed conditions. -/)
  (latexEnv := "proposition")]
theorem isBoundedSolution_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {κ : Kernel X X} [IsFiniteKernel κ] {a : X → ℝ} {Φ : ℝ} {z : ℂ} {m : X → ℂ} {zs : ι → ℂ}
    {ms : ι → X → ℂ} (h : ∀ i, IsBoundedSolution κ a Φ (zs i) (ms i)) (hz : Tendsto zs l (𝓝 z))
    (hm : ∀ x, Tendsto (fun i ↦ ms i x) l (𝓝 (m x))) : IsBoundedSolution κ a Φ z m := by
  have hmeas : Measurable m :=
    measurable_of_tendsto_metrizable' l (fun i ↦ (h i).measurable) (tendsto_pi_nhds.2 hm)
  have hle (x) : ‖m x‖ ≤ Φ := le_of_tendsto (hm x).norm (.of_forall fun i ↦ (h i).norm_le x)
  have hint (x) : Tendsto (fun i ↦ ∫ y, ms i y ∂κ x) l (𝓝 (∫ y, m y ∂κ x)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Φ)
      (.of_forall fun i ↦ (h i).measurable.aestronglyMeasurable)
      (.of_forall fun i ↦ .of_forall fun y ↦ (h i).norm_le y) (integrable_const _)
      (.of_forall fun y ↦ hm y)
  have heq (x) : m x * (z + a x + ∫ y, m y ∂κ x) = -1 := by
    refine tendsto_nhds_unique ((hm x).mul ((hz.add_const (a x : ℂ)).add (hint x))) ?_
    refine tendsto_const_nhds.congr fun i ↦ ?_
    have h1 := (h i).neg_inv_eq x
    have h2 := (h i).ne_zero x
    simp only [Pi.zero_apply, add_zero] at h1
    rw [← h1]
    field_simp
  have hne (x) : m x ≠ 0 := fun h0 ↦ by simpa [h0] using heq x
  refine ⟨⟨hmeas, ⟨Φ, hle⟩, hne, fun x ↦ ?_⟩, ?_, fun x ↦ ?_, hle⟩
  · have := hne x
    simp only [Pi.zero_apply, add_zero]
    field_simp
    linear_combination -heq x
  · exact ge_of_tendsto ((continuous_im.tendsto z).comp hz)
      (.of_forall fun i ↦ (h i).im_param_nonneg)
  · exact ge_of_tendsto ((continuous_im.tendsto _).comp (hm x))
      (.of_forall fun i ↦ (h i).im_nonneg x)

/-- **Vertical limits of bounded solutions.** If the solution above `z` is bounded by `Φ` and tends
to the extension at `z`, then the extension is a bounded solution at `z`. -/
-- leanbrowse: supporting = the extension solves the equation
@[blueprint "lem:qve-extended-solves-of-limit"
  (title := /-- Vertical limits of bounded solutions -/)
  (statement := /-- Let $\kappa$ be a finite kernel, $a$ measurable and $\operatorname{Im}z\ge0$. Let the solution $m$, \cref{def:qve-the-solution}, satisfy $|m_x(z+i\eta)|\le\Phi$ for all $x$ and $\eta>0$, and $m_x(z+i\eta)\to\hat m_x(z)$ as $\eta\to0^+$ for all $x$, \cref{def:qve-extended-solution}. Then $\hat m(z)$ is a bounded solution at $z$ with bound $\Phi$, \cref{def:qve-bounded-solution}. -/)
  (proof := /-- Apply \cref{prop:qve-bounded-solution-limit} to $z+\frac i{n+1}$. -/)
  (latexEnv := "lemma")]
theorem isBoundedSolution_extendedSolution_of_tendsto {κ : Kernel X X} [IsFiniteKernel κ]
    {a : X → ℝ} (ha : Measurable a) {Φ : ℝ} {z : ℂ} (hz : 0 ≤ z.im)
    (hb : ∀ η : ℝ, 0 < η → ∀ x, ‖solution κ a (z + η * I) x‖ ≤ Φ)
    (h : ∀ x, Tendsto (fun η : ℝ ↦ solution κ a (z + η * I) x) (𝓝[>] 0)
      (𝓝 (extendedSolution κ a z x))) :
    IsBoundedSolution κ a Φ z (extendedSolution κ a z) := by
  have hu : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n ↦ by rw [mem_Ioi]; positivity⟩
  have hη (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  have hpos (n : ℕ) : 0 < (z + ((1 : ℝ) / (n + 1) : ℝ) * I).im := by
    rw [add_im, im_ofReal_mul, I_im]; linarith [hη n]
  refine isBoundedSolution_of_tendsto (l := atTop)
    (zs := fun n : ℕ ↦ z + ((1 : ℝ) / (n + 1) : ℝ) * I)
    (fun n ↦ (isSolution_solution κ ha (hpos n)).isBoundedSolution (hpos n) (hb _ (hη n))) ?_
    fun x ↦ (h x).comp hu
  have h1 : Continuous fun η : ℝ ↦ z + η * I := by fun_prop
  have h0 := (h1.tendsto 0).comp (hu.mono_right nhdsWithin_le_nhds)
  rwa [ofReal_zero, zero_mul, add_zero] at h0

/-- If a Hölder region contains a relative neighborhood of each point, the full upper
half-plane limits exist there and preserve the Hölder constant. -/
@[blueprint "lem:qve-extended-holder-limit"
  (title := /-- Passing a local estimate to the boundary -/)
  (statement := /-- Suppose $m_x$ of \cref{def:qve-the-solution} is $1/3$-Hölder on $s\subseteq\mathbb H$ with constant $C$. If each $z\in t\subseteq\overline{\mathbb H}$ has a neighborhood whose intersection with $\mathbb H$ lies in $s$, then $\hat m_x$ of \cref{def:qve-extended-solution} has the same estimate on $t$. -/)
  (proof := /-- The images of the upper half-plane neighborhood filters are Cauchy by uniform continuity. Pass to the limit in the estimate at $z+i\eta$ and $w+i\eta$. -/)
  (latexEnv := "lemma")]
private theorem holderOnWith_extendedSolution_of_nhdsWithin {κ : Kernel X X} {a : X → ℝ}
    {x : X} {s t : Set ℂ} {C : ℝ≥0}
    (h : HolderOnWith C 3⁻¹ (fun z ↦ solution κ a z x) s)
    (ht : ∀ z ∈ t, 0 ≤ z.im ∧ s ∈ 𝓝[{w : ℂ | 0 < w.im}] z) :
    HolderOnWith C 3⁻¹ (fun z ↦ extendedSolution κ a z x) t := by
  let H := {w : ℂ | 0 < w.im}
  have vertical (z : ℂ) (hz : z ∈ t) :
      Tendsto (fun η : ℝ ↦ z + η * I) (𝓝[>] 0) (𝓝[H] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun η : ℝ ↦ z + η * I := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      simpa [H] using add_pos_of_nonneg_of_pos (ht z hz).1 hη
  have limit (z : ℂ) (hz : z ∈ t) :
      Tendsto (fun η : ℝ ↦ solution κ a (z + η * I) x) (𝓝[>] 0)
        (𝓝 (extendedSolution κ a z x)) := by
    have := (vertical z hz).neBot
    have hc : Cauchy (𝓝[H] z) := cauchy_nhds.mono nhdsWithin_le_nhds
    have hm := hc.map_of_le (h.uniformContinuousOn (by positivity))
      (le_principal_iff.mpr (ht z hz).2)
    exact (tendsto_extendFrom (CompleteSpace.complete hm)).comp (vertical z hz)
  intro z hz w hw
  refine le_of_tendsto ((limit z hz).edist (limit w hw)) ?_
  filter_upwards [(vertical z hz).eventually (ht z hz).2,
    (vertical w hw).eventually (ht w hw).2] with η hz' hw'
  simpa only [edist_add_right] using h.edist_le hz' hw'

end Extension

/-- **Proposition 7.1 (ii) up to the real axis.** Assume a bound above any set `J` of
energies. With `Σ = A + 2 √M`, the extension is uniformly Hölder at distance at least `ε`
from every point of `[-2Σ, 2Σ] ∖ J`. The condition is vacuous if this set is empty. -/
@[blueprint "thm:qve-extended-holder-local"
  (title := /-- Hölder continuity away from the remaining energies -/)
  (statement := /-- Fix $M,A,\Phi,\rho,L$ and $\varepsilon>0$. Let $\pi$ be a probability measure, let $S$ satisfy \cref{def:qve-profile,def:kernel-uniformly-primitive}, $a$ be measurable with $|a|\le A$, and $|m_x(z)|\le\Phi$ for all $x$ above $J\subseteq\mathbb R$, where $m$ is given by \cref{def:qve-the-solution}. Set $\Sigma=A+2\sqrt M$. The extension of \cref{def:qve-extended-solution} is uniformly $1/3$-Hölder on the closed upper half-plane at distance at least $\varepsilon$ from every point of $[-2\Sigma,2\Sigma]\setminus J$; if this set is empty, on the whole closed upper half-plane. -/)
  (proof := /-- Above $J$, above height $\varepsilon/2$, or outside $|\operatorname{Re}z|\le2\Sigma$, use respectively the hypothesis, \cref{cor:qve-solution-norm} or \cref{prop:qve-solution-norm-outside,lem:profile-kernel-mass}. Here $M>0$ by \cref{lem:profile-primitive,lem:primitive-norm-pos,lem:l2-rows-operator-norm}. This union is closed upwards and contains the upper half of each required $\varepsilon/2$-ball. Apply \cref{thm:qve-holder,lem:qve-extended-holder-limit}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_holderOnWith_extendedSolution_of_bound_on (M : ℝ≥0) (A Φ : ℝ)
    (ρ : ℝ≥0∞) (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {J : Set ℝ}, IsProfile π S M →
      (profileKernel π S).IsUniformlyPrimitive π ρ L → Measurable a → (∀ x, |a x| ≤ A) →
      (∀ z : ℂ, 0 < z.im → z.re ∈ J → ∀ x, ‖solution (profileKernel π S) a z x‖ ≤ Φ) →
      ∀ x, HolderOnWith C 3⁻¹ (fun z ↦ extendedSolution (profileKernel π S) a z x)
        {z | 0 ≤ z.im ∧ ∀ t : ℝ, |t| ≤ 2 * (A + 2 * √M) → t ∉ J → ε ≤ dist z (t : ℂ)} := by
  let B := max Φ (max (ε / 2)⁻¹ (2 / √M))
  obtain ⟨C, h⟩ := exists_forall_holderOnWith_solution.{u} M A B ρ L
  refine ⟨C, ?_⟩
  intro X _ π _ S a J hS hp ham ha hb x
  have := hS.isFiniteKernel
  let R := 2 * (A + 2 * √M)
  let s := {z : ℂ | 0 < z.im ∧ (z.re ∈ J ∨ ε / 2 ≤ z.im ∨ R < |z.re|)}
  have hup (z : ℂ) (hz : z ∈ s) (t : ℝ) (ht : 0 ≤ t) : z + t * I ∈ s := by
    simp only [s, mem_ofPred_eq, add_im, im_ofReal_mul, I_im, mul_one, add_re, re_ofReal_mul,
      I_re, mul_zero, add_zero]
    exact ⟨add_pos_of_pos_of_nonneg hz.1 ht, hz.2.imp_right
      (Or.imp_left fun hη ↦ hη.trans (le_add_of_nonneg_right ht))⟩
  have bound (z : ℂ) (hz : z ∈ s) (y : X) : ‖solution (profileKernel π S) a z y‖ ≤ B := by
    rcases hz.2 with hj | hη | hout
    · exact (hb z hz.1 hj y).trans (le_max_left _ _)
    · exact ((norm_solution_le hz.1 y).trans (inv_anti₀ (half_pos hε) hη)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hM : 0 < (M : ℝ) := (hS.norm_integralOperator_pos (𝕜 := ℝ)
      (hS.isUniformlyPrimitive hp)).trans_le hS.norm_integralOperator_le
    have hA := (abs_nonneg _).trans (ha y)
    have hR : 2 * (A + 2 * √M) < ‖z‖ := hout.trans_le (abs_re_le_norm z)
    have hsqrt := Real.sqrt_pos.mpr hM
    have hmass (u : X) := ENNReal.toReal_le_coe_of_le_coe (hS.profileKernel_univ_le u)
    refine (norm_solution_le_of_lt_norm ham ha hmass hz.1 (by linarith) y).trans ?_
    exact (div_le_div_of_nonneg_left zero_le_two hsqrt (by linarith)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  refine holderOnWith_extendedSolution_of_nhdsWithin
    (h hS hp ham ha hup (fun z hz ↦ ⟨hz.1, bound z hz⟩) x) fun z hz ↦ ⟨hz.1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds z (half_pos hε))] with w (hw : 0 < w.im) hwz
  refine ⟨hw, ?_⟩
  by_cases hj : w.re ∈ J
  · exact .inl hj
  rcases le_or_gt |w.re| R with hr | hr
  · have hd := (hz.2 w.re hr hj).trans (dist_triangle z w (w.re : ℂ))
    rw [dist_comm z w, dist_of_re_eq (z := w) (w := (w.re : ℂ)) rfl, ofReal_im,
      Real.dist_eq, sub_zero, abs_of_pos hw] at hd
    exact .inr (.inl (by linarith [Metric.mem_ball.mp hwz]))
  · exact .inr (.inr hr)

/-! ### Extension above arbitrary sets of energies -/

/-- A gain of one half on each bounded upward ray propagates the bound down to every height. -/
@[blueprint "lem:qve-ray-descent"
  (title := /-- Descent on a vertical ray -/)
  (statement := /-- For a finite kernel, measurable shift and $\Phi\ge0$, suppose that on every upward ray above a fixed energy in the open half-plane, the bound $\Phi+1$ implies $\Phi+1/2$ at its foot. Then the bound $\Phi+1/2$ holds on the whole open line. -/)
  (proof := /-- Above height $2$ use \cref{cor:qve-solution-norm}. Down to height $\eta>0$ take steps of size $\eta^2/2$ using \cref{lem:qve-solution-lipschitz-height}, then apply the gain. -/)
  (latexEnv := "lemma")]
private theorem bound_on_ray_of_improvement {X : Type*} [MeasurableSpace X]
    {κ : Kernel X X} [IsFiniteKernel κ] {a : X → ℝ} (ha : Measurable a)
    {Φ τ : ℝ} (hΦ : 0 ≤ Φ)
    (gain : ∀ w : ℂ, w.re = τ → 0 < w.im →
      (∀ v : ℂ, v.re = τ → w.im ≤ v.im → ∀ x, ‖solution κ a v x‖ ≤ Φ + 1) →
      ∀ x, ‖solution κ a w x‖ ≤ Φ + 1 / 2)
    {z : ℂ} (hre : z.re = τ) (hz : 0 < z.im) : ∀ x, ‖solution κ a z x‖ ≤ Φ + 1 / 2 := by
  let d := z.im ^ 2 / 2
  have hd : 0 < d := by unfold d; positivity
  have step (n : ℕ) (w : ℂ) (hw : w.re = τ) (h : z.im ≤ w.im) (ht : 2 ≤ w.im + n * d) :
      ∀ x, ‖solution κ a w x‖ ≤ Φ + 1 / 2 := by
    induction n generalizing w with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero] at ht
      intro x
      exact (norm_solution_le (hz.trans_le h) x).trans
        ((inv_anti₀ (by norm_num) ht).trans (by linarith))
    | succ n ih =>
      refine gain w hw (hz.trans_le h) fun v hv hvw x ↦ ?_
      have hvz := h.trans hvw
      have hv0 := hz.trans_le hvz
      have him : (v + d * I).im = v.im + d := by simp
      push_cast at ht
      have htop := ih (v + d * I) (by simpa using hv) (by rw [him]; linarith)
        (by rw [him]; linarith) x
      have hdiff := norm_solution_sub_solution_le (κ := κ) ha hv0
        (show 0 < (v + d * I).im by rw [him]; positivity) x
      rw [sub_add_cancel_left, norm_neg, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg hd.le, him] at hdiff
      have hhalf : d / (v.im * (v.im + d)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul hvz (hvz.trans (le_add_of_nonneg_right hd.le)) hz.le hv0.le
        change z.im ^ 2 / 2 ≤ _
        nlinarith
      exact (norm_le_norm_add_norm_sub' _ _).trans
        ((add_le_add htop (hdiff.trans hhalf)).trans (by linarith))
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / d)
  exact step n z hre le_rfl (by linarith [(div_lt_iff₀ hd).mp hn])

/-- A bound above arbitrary energies gives Hölder continuity even at their real endpoints. -/
@[blueprint "thm:qve-extended-holder"
  (title := /-- Hölder continuity on closed rays -/)
  (statement := /-- For fixed $M,A,\Phi,\rho,L$ there is a common $1/3$-Hölder constant for every component of \cref{def:qve-extended-solution} on $\{\operatorname{Re}z\in J,\operatorname{Im}z\ge0\}$ under \cref{def:qve-bounded-lines} on a probability space. -/)
  (proof := /-- Apply \cref{lem:profile-kernel-finite,thm:qve-holder} to all rays bounded by $\Phi+1$. Comparison at equal height with a ray above $J$ gives a gain of $1/2$ for nearby energies. By \cref{lem:qve-ray-descent} these rays fill a neighborhood, so \cref{lem:qve-extended-holder-limit} applies. -/)
  (latexEnv := "theorem")]
theorem exists_forall_holderOnWith_extendedSolution (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ≥0, ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {J : Set ℝ}, HasBoundedSolutionOn π S a M A ρ L Φ J →
      ∀ x, HolderOnWith C 3⁻¹ (fun z ↦ extendedSolution (profileKernel π S) a z x)
        {z | z.re ∈ J ∧ 0 ≤ z.im} := by
  obtain ⟨C, holder⟩ := exists_forall_holderOnWith_solution.{u} M A (Φ + 1) ρ L
  refine ⟨C, ?_⟩
  intro X _ π _ S a J hQ x
  have := hQ.isProfile.isFiniteKernel
  let m := solution (profileKernel π S) a
  let U := {w : ℂ | 0 < w.im ∧ ∀ v : ℂ, v.re = w.re → w.im ≤ v.im → ∀ y, ‖m v y‖ ≤ Φ + 1}
  have up (w : ℂ) (hw : w ∈ U) (t : ℝ) (ht : 0 ≤ t) : w + t * I ∈ U := by
    simp only [U, mem_ofPred_eq, add_im, im_ofReal_mul, I_im, mul_one, add_re, re_ofReal_mul,
      I_re, mul_zero, add_zero]
    exact ⟨add_pos_of_pos_of_nonneg hw.1 ht, fun v hv h ↦ hw.2 v hv
      ((le_add_of_nonneg_right ht).trans h)⟩
  have hH := holder hQ.isProfile hQ.isUniformlyPrimitive hQ.measurable hQ.abs_le up
    (fun w hw ↦ ⟨hw.1, hw.2 w rfl le_rfl⟩)
  refine holderOnWith_extendedSolution_of_nhdsWithin (hH x) fun z hz ↦ ⟨hz.2, ?_⟩
  have hc : Continuous fun w : ℂ ↦ (C : ℝ) * dist w.re z.re ^ (3⁻¹ : ℝ) :=
    continuous_const.mul ((continuous_re.dist continuous_const).rpow_const (by norm_num))
  have near : ∀ᶠ w : ℂ in 𝓝 z, (C : ℝ) * dist w.re z.re ^ (3⁻¹ : ℝ) < 1 / 2 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simp [Real.zero_rpow]))
  filter_upwards [self_mem_nhdsWithin, near.filter_mono nhdsWithin_le_nhds] with w hw hdist
  refine ⟨hw, fun v hv hle y ↦ ?_⟩
  have orig (u : ℂ) (hu : u.re = z.re) (hu0 : 0 < u.im) (i : X) :=
    hQ.norm_solution_le u (by rw [hu]; exact hz.1) hu0 i
  have hΦ : 0 ≤ Φ := (norm_nonneg _).trans (orig (z.re + I) (by simp) (by simp) x)
  refine (bound_on_ray_of_improvement (κ := profileKernel π S) hQ.measurable hΦ ?_ hv
    (lt_of_lt_of_le hw hle) y).trans (by linarith)
  intro u hu hu0 hray i
  let b : ℂ := z.re + u.im * I
  have hb : b.re = z.re := by simp [b]
  have hbi : b.im = u.im := by simp [b]
  have hb0 : 0 < b.im := hbi.symm ▸ hu0
  have hbU : b ∈ U := ⟨hb0, fun t ht he j ↦
    (orig t (ht.trans hb) (hb0.trans_le he) j).trans (by linarith)⟩
  have huU : u ∈ U := ⟨hu0, fun t ht ↦ hray t (ht.trans hu)⟩
  have hdiff := (hH i).dist_le huU hbU
  rw [dist_eq_norm, dist_of_im_eq hbi.symm, hu, hb] at hdiff
  exact (norm_le_norm_add_norm_sub' (m u i) (m b i)).trans
    (add_le_add (orig b hb hb0 i) (hdiff.trans hdist.le))

section Boundary

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
  {S : X → X → ℝ} {M : ℝ≥0} {a : X → ℝ} {A Φ : ℝ} {ρ : ℝ≥0∞} {L : ℕ} {z : ℂ}

/-- **Vertical limits of the solution.** -/
@[blueprint "lem:qve-vertical-limit"
  (title := /-- Vertical limits of the solution -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-lines}. Let $\operatorname{Re}z\in J$ and $\operatorname{Im}z\ge0$. Then $m_x(z+i\eta)\to\hat m_x(z)$, \cref{def:qve-extended-solution}, as $\eta\downarrow0$, for every $x$. -/)
  (proof := /-- By \cref{lem:profile-kernel-finite,thm:qve-extended-holder} the kernel is finite and the extension is continuous on the closed rays, and it is the solution at $z+i\eta$ by \cref{lem:qve-extended-solution-eq}. -/)
  (latexEnv := "lemma")]
theorem tendsto_solution_add_mul_I {J : Set ℝ}
    (hQ : HasBoundedSolutionOn π S a M A ρ L Φ J) (hj : z.re ∈ J) (hz : 0 ≤ z.im)
    (x : X) : Tendsto (fun η : ℝ ↦ solution (profileKernel π S) a (z + η * I) x) (𝓝[>] 0)
      (𝓝 (extendedSolution (profileKernel π S) a z x)) := by
  have := hQ.isProfile.isFiniteKernel
  obtain ⟨C, h⟩ := exists_forall_holderOnWith_extendedSolution M A Φ ρ L
  have h1 := ((h hQ x).continuousOn (by positivity)) z ⟨hj, hz⟩
  have him (η : ℝ) : (z + η * I).im = z.im + η := by simp
  have h2 : Tendsto (fun η : ℝ ↦ z + η * I) (𝓝[>] 0) (𝓝[{w | w.re ∈ J ∧ 0 ≤ w.im}] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun η : ℝ ↦ z + η * I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      exact ⟨by simpa using hj, by rw [him]; linarith⟩
  refine (h1.tendsto.comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rw [Function.comp_apply, extendedSolution_of_im_pos hQ.measurable (by rw [him]; linarith)]

/-- **The extension solves the equation on the closed rays.** -/
@[blueprint "thm:qve-extended-solves"
  (title := /-- The extension solves the equation -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-lines}. Let $\operatorname{Re}z\in J$ and $\operatorname{Im}z\ge0$. Then $\hat m(z)$, \cref{def:qve-extended-solution}, is a bounded solution at $z$ with bound $\Phi$, \cref{def:qve-bounded-solution}. -/)
  (proof := /-- Combine \cref{lem:profile-kernel-finite,lem:qve-vertical-limit,lem:qve-extended-solves-of-limit}. -/)
  (latexEnv := "theorem")]
theorem isBoundedSolution_extendedSolution
    {J : Set ℝ}
    (hQ : HasBoundedSolutionOn π S a M A ρ L Φ J) (hj : z.re ∈ J) (hz : 0 ≤ z.im) :
    IsBoundedSolution (profileKernel π S) a Φ z (extendedSolution (profileKernel π S) a z) := by
  have := hQ.isProfile.isFiniteKernel
  exact isBoundedSolution_extendedSolution_of_tendsto hQ.measurable hz
    (fun η hη ↦ hQ.norm_solution_le _ (by simpa using hj)
      (by rw [add_im, im_ofReal_mul, I_im]; linarith))
    (tendsto_solution_add_mul_I hQ hj hz)

/-- **The density of the spectral measures** is `π⁻¹` times the imaginary part of the extension, that is
`QVE.spectralDensity`. -/
@[blueprint "thm:qve-density-extended"
  (title := /-- The density in terms of the extension -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. For every $x$ the measure of \cref{def:qve-spectral-measure} has the density $\tau\mapsto\frac1\pi\operatorname{Im}\hat m_x(\tau)$ of \cref{def:qve-spectral-density} with respect to Lebesgue measure on $\mathbb R$. -/)
  (proof := /-- The function $\hat m_x$ is continuous on the closed half-plane, \cref{thm:qve-extended-holder}, and its restriction to the open half-plane is the transform of the measure, \cref{lem:profile-kernel-finite,lem:qve-extended-solution-eq,thm:qve-representation}. Use \cref{cor:stieltjes-density-extension}. -/)
  (latexEnv := "theorem")]
theorem spectralMeasure_eq_withDensity_spectralDensity
    (hQ : HasBoundedSolution π S a M A ρ L Φ) (x : X) :
    spectralMeasure (profileKernel π S) a x = volume.withDensity fun t : ℝ ↦
      ENNReal.ofReal (spectralDensity (profileKernel π S) a x t) := by
  have := hQ.isProfile.isFiniteKernel
  obtain ⟨C, h⟩ := exists_forall_holderOnWith_extendedSolution M A Φ ρ L
  have h1 := (h hQ x).continuousOn (by positivity)
  have h2 := Measure.restrict_eq_withDensity_of_continuousOn
    (μ := spectralMeasure (profileKernel π S) a x) isOpen_univ
    (u := fun z ↦ (extendedSolution (profileKernel π S) a z x).im)
    (continuous_im.comp_continuousOn (h1.mono fun z hz ↦ ⟨mem_univ _, hz.2⟩)) fun z _ hz ↦ by
      rw [resolventTransform_spectralMeasure hQ.measurable hz,
        extendedSolution_of_im_pos hQ.measurable hz]
  rwa [Measure.restrict_univ, Measure.restrict_univ] at h2

/-- **Comparability of the densities.** The densities of the spectral measures at different points of
`X` are comparable, uniformly on the real line. In particular all spectral measures have the same
null sets and the same support. The statement holds on the closed half-plane. -/
@[blueprint "thm:qve-density-comparable"
  (title := /-- Comparability of the densities -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Then $\operatorname{Im}\hat m_x(z)\le C\operatorname{Im}\hat m_y(z)$, \cref{def:qve-extended-solution}, for all $x,y$ and all $z$ with $\operatorname{Im}z\ge0$. -/)
  (proof := /-- By \cref{thm:qve-extended-solves} the extension is a bounded solution, so both sides are comparable to $\int\operatorname{Im}\hat m(z)\,d\pi$ by \cref{prop:qve-bounds}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_im_extendedSolution_le (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ z : ℂ, 0 ≤ z.im → ∀ x y, (extendedSolution (profileKernel π S) a z x).im ≤
        C * (extendedSolution (profileKernel π S) a z y).im := by
  obtain ⟨C, hC, h⟩ := exists_forall_isBoundedSolution_bounds.{u} M A Φ ρ L
  refine ⟨C * C, by nlinarith, fun hQ z hz x y ↦ ?_⟩
  have hm := isBoundedSolution_extendedSolution hQ (Set.mem_univ _) hz
  rw [mul_assoc]
  have bounds := h hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le hm
  exact (bounds x).2.2.2.trans (by gcongr; exact (bounds y).2.2.1)

/-- If the solution is bounded, the spectral measures at different points of `X` are absolutely
continuous with respect to each other. -/
@[blueprint "cor:qve-spectral-ac"
  (title := /-- Mutual absolute continuity of the spectral measures -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Then for all $x,y$ the measure of \cref{def:qve-spectral-measure} at $x$ is absolutely continuous with respect to the one at $y$. -/)
  (proof := /-- By \cref{thm:qve-density-extended,thm:qve-density-comparable} the first measure is at most a constant times the second. -/)
  (latexEnv := "corollary")]
theorem spectralMeasure_absolutelyContinuous (hQ : HasBoundedSolution π S a M A ρ L Φ) (x y : X) :
    spectralMeasure (profileKernel π S) a x ≪ spectralMeasure (profileKernel π S) a y := by
  obtain ⟨C, hC, h⟩ := exists_forall_im_extendedSolution_le M A Φ ρ L
  refine Measure.absolutelyContinuous_of_le_smul (c := ENNReal.ofReal C) ?_
  rw [spectralMeasure_eq_withDensity_spectralDensity hQ x,
    spectralMeasure_eq_withDensity_spectralDensity hQ y,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_mono (.of_forall fun t ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (zero_le_one.trans hC)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := mul_le_mul_of_nonneg_left (h hQ t (by simp) x y)
    (inv_nonneg.2 Real.pi_pos.le)
  simp only [spectralDensity]
  linarith

/-- **Uniqueness at points with positive density.** On the closed half-plane, a bounded solution whose
imaginary part has positive average is the extension of the solution. -/
@[blueprint "thm:qve-extended-unique"
  (title := /-- Uniqueness of bounded solutions with positive density -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $g$ be a bounded solution at $z$, $\operatorname{Im}z\ge0$, with bound $\Phi$, \cref{def:qve-bounded-solution}. If $\int\operatorname{Im}g\,d\pi>0$, then $g=\hat m(z)$, \cref{def:qve-extended-solution}. -/)
  (proof := /-- Let $r=\int\operatorname{Im}g\,d\pi$. By \cref{lem:profile-kernel-finite,thm:qve-solution-spec,lem:qve-solution-bounded-solution,lem:qve-solution-average-pos,thm:qve-lipschitz}, $|g-m(z+i\eta)|\le Cr^{-2}\eta$ for $\eta>0$. Let $\eta\to0$ and use \cref{lem:qve-vertical-limit}. -/)
  (latexEnv := "theorem")]
theorem IsBoundedSolution.eq_extendedSolution (hQ : HasBoundedSolution π S a M A ρ L Φ) {g : X → ℂ}
    (hg : IsBoundedSolution (profileKernel π S) a Φ z g) (hr : 0 < ∫ y, (g y).im ∂π) :
    g = extendedSolution (profileKernel π S) a z := by
  have := hQ.isProfile.isFiniteKernel
  obtain ⟨C, hC, h⟩ := exists_forall_norm_sub_le_of_isBoundedSolution M A Φ ρ L
  set r := ∫ y, (g y).im ∂π
  refine funext fun x ↦ tendsto_nhds_unique ?_
    (tendsto_solution_add_mul_I hQ (Set.mem_univ _) hg.im_param_nonneg x)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun η : ℝ ↦ C / r ^ 2 * η) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun η : ℝ ↦ C / r ^ 2 * η := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  have hz : 0 < (z + η * I).im := by
    have := hg.im_param_nonneg
    rw [add_im, im_ofReal_mul, I_im]; linarith
  have hs := isSolution_solution (profileKernel π S) hQ.measurable hz
  have hpos := hs.integral_im_pos π
  have h1 := h hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le hg
    (hs.isBoundedSolution hz (hQ.norm_solution_le _ (mem_univ _) hz)) hr hpos x
  rw [add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hη.le] at h1
  refine h1.trans ?_
  gcongr
  linarith

end Boundary

end QVE

end

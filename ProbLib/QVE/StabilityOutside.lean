/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Regularity.Extension
public import ProbLib.QVE.ScaledKernel

import Architect
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.MeasurableIntegral
import ProbLib.Analysis.Stieltjes.Basic
import ProbLib.QVE.SaturatedOperator
import ProbLib.QVE.Stability

/-!
# Stability of the quadratic vector equation outside the support

Let `z` be a point of the closed upper half-plane at distance at least `δ` from the spectral measures
of the quadratic vector equation. Then a perturbed solution `g` with error `d` in a ball of radius
`c δ²` around the solution satisfies `‖g - m‖ ≤ C δ⁻² ‖d‖`, and averages of `g - m` are linear in
`d` up to an error of size `‖d‖²`. The constants `c` and `C` depend on the bound of the profile, on the
bound of the shift and on a bound for the solution at `z`, but neither on `δ` nor on `z`. Primitivity
of the profile is not needed. At real points the solution is `QVE.extendedSolution`; in the open
half-plane this is `QVE.solution`, see `QVE.extendedSolution_of_im_pos`.

If the profile is primitive and `m` is bounded on the half-plane, then `ProbLib.QVE.Cubic.LinearRegime` gives
a radius proportional to `δ`; its header has a table of the stability theorems and their hypotheses.

## The distance to the support

The hypothesis is that for every `x` almost all points of `spectralMeasure κ a x` have distance at
least `δ` from `z`; this holds if the topological support has this distance. It implies the same for
the density of states `densityOfStates κ a π`. Conversely, a bound for the density of states gives
the hypothesis for almost every `x` only, see `QVE.ae_densityOfStates_iff`. This suffices if every
point of `X` has positive mass, for example for a finite variance matrix with the uniform measure. If
the solution is bounded on the half-plane and the profile is primitive, it gives the hypothesis for
every `x`, see `QVE.ae_spectralMeasure_iff_ae_densityOfStates`.

The solution at `z` is bounded by `δ⁻¹`, see `QVE.isBoundedSolution_extendedSolution_of_le_dist`, so
that the bound for the solution is not a restriction if the constants may depend on `δ`. For finite
index sets with the uniform measure `QVE.exists_forall_norm_sub_le_of_le_dist_support` is stated in
this form, with the topological support of the density of states.

The bounds hold for all `z`, but they do not improve as `|z| → ∞`: the linear response to `d` is of
size `‖m‖²`, which is of order `|z|⁻²`, and this factor is not recorded. Estimates with this gain need a
separate argument.

## Main statements

* `QVE.exists_forall_norm_saturated_le_of_le_dist`: the operator `F` has norm at most `1 - c δ²`.
* `QVE.exists_forall_norm_sub_le_of_le_dist`: stability in the supremum norm.
* `QVE.exists_forall_norm_integral_sub_le_of_le_dist`: the averaged bound.
* `QVE.exists_forall_norm_sub_le_of_le_dist_support`: stability for finite index sets.

## Implementation notes

The Schur test uses the function `v x = ∫ ‖t - z‖⁻² ρ_x(dt)`, which is `Im m / Im z` in the open
half-plane. It satisfies `v = ‖m‖² (1 + κ v)` also at real points, where `Im m` vanishes. As in
`ProbLib.QVE.Stability` the kernel is scaled by `√(‖m‖ ‖g‖)`, so that the equation for `g - m` is
linear and the radius is proportional to the gap.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.12 (i).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal NNReal Topology

namespace QVE

universe u

section Distance

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} {a : X → ℝ} {z : ℂ} {δ : ℝ}

/-- Moving a point of the closed upper half-plane upwards increases its distance to real numbers. -/
@[blueprint "lem:distance-upwards"
  (title := /-- Distance to real numbers -/)
  (statement := /-- If $\operatorname{Im}z\ge0$, $\eta\ge0$ and $t\in\mathbb R$, then $|t-z|\le|t-z-i\eta|$. -/)
  (proof := /-- The real parts agree and the imaginary part grows in absolute value. -/)
  (latexEnv := "lemma")]
private theorem norm_sub_le_norm_sub_add (hz : 0 ≤ z.im) {η : ℝ} (hη : 0 ≤ η) (t : ℝ) :
    ‖(t : ℂ) - z‖ ≤ ‖(t : ℂ) - (z + η * I)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp only [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, add_re, add_im, mul_re, mul_im,
    I_re, I_im]
  nlinarith [mul_nonneg hz hη]

variable [IsFiniteKernel κ]

/-- **The extension outside the support** is the Stieltjes transform of the spectral measure, also at
real points. The solution need not be bounded on the half-plane. -/
@[blueprint "lem:qve-extended-outside"
  (title := /-- The extension outside the support -/)
  (statement := /-- Let $\kappa$ be finite, $a$ measurable, $\operatorname{Im}z\ge0$, $\delta>0$, and let $\rho_x$ be the measure of \cref{def:qve-spectral-measure}. If $|t-z|\ge\delta$ for $\rho_x$-almost every $t$, then $\hat m_x(z)=\int\frac{\rho_x(dt)}{t-z}$, \cref{def:qve-extended-solution}. -/)
  (proof := /-- The transform is continuous at $z$ by \cref{lem:transform-continuous-outside} and equals the solution in the open half-plane by \cref{thm:qve-representation}. -/)
  (latexEnv := "lemma")]
theorem extendedSolution_eq_resolventTransform (ha : Measurable a) (hz : 0 ≤ z.im) (hδ : 0 < δ)
    {x : X} (h : ∀ᵐ t : ℝ ∂spectralMeasure κ a x, δ ≤ ‖(t : ℂ) - z‖) :
    extendedSolution κ a z x = resolventTransform (spectralMeasure κ a x) z := by
  have hcl : closure {w : ℂ | 0 < w.im} = {w : ℂ | 0 ≤ w.im} := closure_setOfPred_lt_im 0
  have hc := (continuousAt_resolventTransform_of_ae_le hδ h).tendsto
  refine extendFrom_eq (hcl ▸ hz) ((hc.mono_left nhdsWithin_le_nhds).congr' ?_)
  exact eventually_nhdsWithin_of_forall fun w hw ↦ resolventTransform_spectralMeasure ha hw x

/-- Along the vertical line above `z` the solution converges to the extension. -/
@[blueprint "lem:qve-vertical-limit-outside"
  (title := /-- Vertical limits outside the support -/)
  (statement := /-- In the setting of \cref{lem:qve-extended-outside}, $m_x(z+i\eta)\to\hat m_x(z)$ as $\eta\downarrow0$. -/)
  (proof := /-- Combine \cref{lem:qve-extended-outside,lem:transform-continuous-outside,thm:qve-representation}. -/)
  (latexEnv := "lemma")]
private theorem tendsto_solution_of_ae_le (ha : Measurable a) (hz : 0 ≤ z.im) (hδ : 0 < δ)
    {x : X} (h : ∀ᵐ t : ℝ ∂spectralMeasure κ a x, δ ≤ ‖(t : ℂ) - z‖) :
    Tendsto (fun η : ℝ ↦ solution κ a (z + η * I) x) (𝓝[>] 0) (𝓝 (extendedSolution κ a z x)) := by
  rw [extendedSolution_eq_resolventTransform ha hz hδ h]
  have h1 : Continuous fun η : ℝ ↦ z + η * I := by fun_prop
  have h2 : Tendsto (fun η : ℝ ↦ z + η * I) (𝓝[>] 0) (𝓝 z) := by
    have h3 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [ofReal_zero, zero_mul, add_zero] at h3
  refine ((continuousAt_resolventTransform_of_ae_le hδ h).tendsto.comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  exact resolventTransform_spectralMeasure ha (by simp; linarith) x

/-- **The extension solves the equation outside the support**, with bound `δ⁻¹`. -/
@[blueprint "prop:qve-extended-solves-outside"
  (title := /-- The extension solves the equation outside the support -/)
  (statement := /-- Let $\kappa$ be finite, $a$ measurable, $\operatorname{Im}z\ge0$, $\delta>0$, and suppose that for every $x$ one has $|t-z|\ge\delta$ for almost every $t$ with respect to the measure of \cref{def:qve-spectral-measure} at $x$. Then $\hat m(z)$, \cref{def:qve-extended-solution}, is a bounded solution at $z$ with bound $\delta^{-1}$, \cref{def:qve-bounded-solution}. -/)
  (proof := /-- By \cref{lem:distance-upwards,thm:qve-representation} the solution at $z+i\eta$ is bounded by $\delta^{-1}$. Use \cref{lem:qve-vertical-limit-outside,lem:qve-extended-solves-of-limit}. -/)
  (latexEnv := "proposition")]
theorem isBoundedSolution_extendedSolution_of_le_dist (ha : Measurable a) (hz : 0 ≤ z.im)
    (hδ : 0 < δ) (h : ∀ x, ∀ᵐ t : ℝ ∂spectralMeasure κ a x, δ ≤ ‖(t : ℂ) - z‖) :
    IsBoundedSolution κ a δ⁻¹ z (extendedSolution κ a z) := by
  refine isBoundedSolution_extendedSolution_of_tendsto ha hz (fun η hη x ↦ ?_)
    fun x ↦ tendsto_solution_of_ae_le ha hz hδ (h x)
  have hpos : 0 < (z + η * I).im := by rw [add_im, im_ofReal_mul, I_im]; linarith
  rw [← resolventTransform_spectralMeasure ha hpos]
  refine (norm_resolventTransform_le_of_ae_le hδ ((h x).mono fun t ht ↦ ht.trans
    (norm_sub_le_norm_sub_add hz hη.le t))).trans_eq ?_
  rw [probReal_univ, mul_one]

/-- The quotient `Im m / Im z` in the open half-plane is an integral of the squared kernel, and it
satisfies the equation for the imaginary part divided by `Im z`. -/
@[blueprint "lem:qve-im-quotient-open"
  (title := /-- The quotient of imaginary parts in the open half-plane -/)
  (statement := /-- Let $\kappa$ be finite, $a$ measurable, $\operatorname{Im}z>0$, $m$ the solution at $z$, \cref{def:qve-the-solution}, and $v_x=\int|t-z|^{-2}\rho_x(dt)$ with $\rho_x$ as in \cref{def:qve-spectral-measure}. Then $v_x=|m_x|^2\left(1+\int v\,d\kappa_x\right)$ for all $x$. -/)
  (proof := /-- By \cref{thm:qve-representation}, $\operatorname{Im}m=(\operatorname{Im}z)\,v$. Divide the identity of \cref{lem:qve-perturbed-im} by $\operatorname{Im}z$. -/)
  (latexEnv := "lemma")]
private theorem im_quotient_eq (ha : Measurable a) {w : ℂ} (hw : 0 < w.im) (x : X) :
    ∫ t : ℝ, (‖(t : ℂ) - w‖ ^ 2)⁻¹ ∂spectralMeasure κ a x = ‖solution κ a w x‖ ^ 2 *
      (1 + ∫ y, ∫ t : ℝ, (‖(t : ℂ) - w‖ ^ 2)⁻¹ ∂spectralMeasure κ a y ∂κ x) := by
  have h1 (y : X) : (solution κ a w y).im =
      w.im * ∫ t : ℝ, (‖(t : ℂ) - w‖ ^ 2)⁻¹ ∂spectralMeasure κ a y := by
    rw [← resolventTransform_spectralMeasure ha hw, im_resolventTransform, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
    rw [div_eq_mul_inv]
    congr 2
    ring
  have h2 := (isSolution_solution κ ha hw).isPerturbedSolution.im_eq x
  simp only [h1, integral_const_mul, Pi.zero_apply, zero_im, add_zero] at h2
  refine mul_left_cancel₀ hw.ne' (h2.trans ?_)
  ring

/-- The limit of `Im m / Im z` at a point outside the support. -/
@[blueprint "lem:qve-im-quotient"
  (title := /-- The quotient of imaginary parts -/)
  (statement := /-- In the setting of \cref{prop:qve-extended-solves-outside} there is a measurable $v\colon X\to\mathbb R$ with $0<v\le\delta^{-2}$ and $v_x=|\hat m_x(z)|^2\left(1+\int v\,d\kappa_x\right)$ for all $x$. -/)
  (proof := /-- For $\eta>0$ let $v^\eta=\operatorname{Im}m(z+i\eta)/\operatorname{Im}(z+i\eta)$. The equation holds for $v^\eta$ and $m(z+i\eta)$ by \cref{lem:qve-im-quotient-open}, and $v^\eta_x=\int|t-z-i\eta|^{-2}\rho_x(dt)\le\delta^{-2}$ converges to $v_x=\int|t-z|^{-2}\rho_x(dt)$ as $\eta\downarrow0$ by dominated convergence. Use \cref{lem:qve-vertical-limit-outside}. -/)
  (latexEnv := "lemma")]
private theorem exists_im_quotient (ha : Measurable a) (hz : 0 ≤ z.im) (hδ : 0 < δ)
    (h : ∀ x, ∀ᵐ t : ℝ ∂spectralMeasure κ a x, δ ≤ ‖(t : ℂ) - z‖) :
    ∃ v : X → ℝ, Measurable v ∧ (∀ x, 0 < v x ∧ v x ≤ (δ ^ 2)⁻¹) ∧
      ∀ x, v x = ‖extendedSolution κ a z x‖ ^ 2 * (1 + ∫ y, v y ∂κ x) := by
  set V : ℝ → X → ℝ := fun η x ↦
    ∫ t : ℝ, (‖(t : ℂ) - (z + η * I)‖ ^ 2)⁻¹ ∂spectralMeasure κ a x with hVdef
  have hdist {η : ℝ} (hη : 0 ≤ η) (x) : ∀ᵐ t : ℝ ∂spectralMeasure κ a x,
      ‖(‖(t : ℂ) - (z + η * I)‖ ^ 2)⁻¹‖ ≤ (δ ^ 2)⁻¹ := (h x).mono fun t ht ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact ht.trans (norm_sub_le_norm_sub_add hz hη t)
  have hmeas (η : ℝ) : Measurable fun t : ℝ ↦ (‖(t : ℂ) - (z + η * I)‖ ^ 2)⁻¹ := by fun_prop
  have hVm (η : ℝ) : Measurable (V η) :=
    (StronglyMeasurable.integral_kernel (hmeas η).stronglyMeasurable).measurable
  have hV₀ (η : ℝ) (x) : 0 ≤ V η x := integral_nonneg fun t ↦ by positivity
  have hV₁ {η : ℝ} (hη : 0 ≤ η) (x) : V η x ≤ (δ ^ 2)⁻¹ := by
    refine (le_abs_self _).trans ((norm_integral_le_of_norm_le_const (hdist hη x)).trans ?_)
    rw [probReal_univ, mul_one]
  have hVt (x) : Tendsto (fun η ↦ V η x) (𝓝[>] 0) (𝓝 (V 0 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (δ ^ 2)⁻¹)
      (.of_forall fun η ↦ (hmeas η).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η) using hdist hη.le x
    · filter_upwards [h x] with t ht
      have h1 : ContinuousAt (fun η : ℝ ↦ (‖(t : ℂ) - (z + η * I)‖ ^ 2)⁻¹) 0 := by
        refine ContinuousAt.inv₀ (by fun_prop) ?_
        have : 0 < ‖(t : ℂ) - z‖ := hδ.trans_le ht
        simpa using norm_pos_iff.1 this
      exact h1.tendsto.mono_left nhdsWithin_le_nhds
  have heq (x) : V 0 x = ‖extendedSolution κ a z x‖ ^ 2 * (1 + ∫ y, V 0 y ∂κ x) := by
    have hint : Tendsto (fun η ↦ ∫ y, V η y ∂κ x) (𝓝[>] 0) (𝓝 (∫ y, V 0 y ∂κ x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (δ ^ 2)⁻¹)
        (.of_forall fun η ↦ (hVm η).aestronglyMeasurable) ?_ (integrable_const _) (.of_forall hVt)
      filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      exact .of_forall fun y ↦ (Real.norm_of_nonneg (hV₀ η y)).trans_le (hV₁ hη.le y)
    refine tendsto_nhds_unique (hVt x) (((((tendsto_solution_of_ae_le ha hz hδ (h x)).norm.pow
      2).mul (hint.const_add 1))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact (im_quotient_eq ha (by simp; linarith) x).symm
  refine ⟨V 0, hVm 0, fun x ↦ ⟨?_, hV₁ le_rfl x⟩, heq⟩
  have h1 := (isBoundedSolution_extendedSolution_of_le_dist ha hz hδ h).ne_zero x
  have h2 : 0 ≤ ∫ y, V 0 y ∂κ x := integral_nonneg (hV₀ 0)
  rw [heq x]
  positivity

end Distance

section Support

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} {a : X → ℝ} {π : Measure X} {p : ℝ → Prop}

/-- A property holds almost everywhere for the density of states if and only if it holds almost
everywhere for the spectral measure at `π`-almost every point. The exceptional points form a null set,
which may be nonempty. -/
-- leanbrowse: supporting = almost everywhere statements for mixtures
@[blueprint "lem:density-of-states-ae"
  (title := /-- Null sets of the density of states -/)
  (statement := /-- Let $\kappa$ be a kernel, $a\colon X\to\mathbb R$ and $\pi$ a measure on $X$. A measurable property holds for almost every $t$ with respect to the density of states, \cref{def:density-of-states}, if and only if for $\pi$-almost every $x$ it holds for almost every $t$ with respect to the measure of \cref{def:qve-spectral-measure} at $x$. -/)
  (proof := /-- The density of states is the average of the spectral measures. -/)
  (latexEnv := "lemma")]
theorem ae_densityOfStates_iff (hp : MeasurableSet {t | p t}) :
    (∀ᵐ t ∂densityOfStates κ a π, p t) ↔ ∀ᵐ x ∂π, ∀ᵐ t ∂spectralMeasure κ a x, p t :=
  Measure.ae_comp_iff hp

/-- If the solution is bounded on the half-plane and the profile is primitive, then the density of
states and each spectral measure have the same null sets. -/
@[blueprint "prop:density-of-states-ae-every"
  (title := /-- The density of states and every spectral measure -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. A measurable property holds for almost every $t$ with respect to the density of states, \cref{def:density-of-states}, if and only if for every $x$ it holds for almost every $t$ with respect to the measure of \cref{def:qve-spectral-measure} at $x$. -/)
  (proof := /-- By \cref{lem:density-of-states-ae} it holds for the measure at some $x$, hence at every $x$ by \cref{cor:qve-spectral-ac}. -/)
  (latexEnv := "proposition")]
theorem ae_spectralMeasure_iff_ae_densityOfStates [IsProbabilityMeasure π] {S : X → X → ℝ} {M : ℝ≥0}
    {A Φ : ℝ} {ρ : ℝ≥0∞} {L : ℕ} (hQ : HasBoundedSolution π S a M A ρ L Φ)
    (hp : MeasurableSet {t | p t}) :
    (∀ x, ∀ᵐ t ∂spectralMeasure (profileKernel π S) a x, p t) ↔
      ∀ᵐ t ∂densityOfStates (profileKernel π S) a π, p t := by
  rw [ae_densityOfStates_iff hp]
  refine ⟨fun h ↦ .of_forall h, fun h x ↦ ?_⟩
  obtain ⟨y, hy⟩ := h.exists
  exact (spectralMeasure_absolutelyContinuous hQ x y).ae_le hy

end Support

section Contraction

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
  {S : X → X → ℝ} {M P : ℝ≥0} {a : X → ℝ} {z : ℂ} {d g m : X → ℂ} {r v : X → ℝ}
  {A B D E G c θ : ℝ}

/-- Two-sided bound for `1 / ‖g x‖`, for a perturbed solution. -/
@[blueprint "lem:qve-perturbed-inverse-norm"
  (title := /-- Size of a perturbed solution -/)
  (statement := /-- Let $\pi$ be a probability measure, $S$ a profile with bound $M$ and kernel $\kappa$, \cref{def:qve-profile,def:qve-profile-kernel}, and $|a|\le A$. Let $g$ solve the equation at $z$ with error $d$, \cref{def:qve-perturbed}, $|g|\le G$ and $|d|\le D$. Then $1\le|g_x|(|z|+A+GM+D)$ and $|g_x|(|z|-A-GM-D)\le1$ for all $x$. -/)
  (proof := /-- The number $z+a_x+\int g\,d\kappa_x+d_x$ has absolute value $1/|g_x|$. Use \cref{lem:profile-kernel-bounded}. -/)
  (latexEnv := "lemma")]
private theorem IsPerturbedSolution.norm_mul_bounds (hS : IsProfile π S M) (ha : ∀ x, |a x| ≤ A)
    (hg : IsPerturbedSolution (profileKernel π S) a z d g) (hG : ∀ x, ‖g x‖ ≤ G)
    (hd : ∀ x, ‖d x‖ ≤ D) (x : X) :
    1 ≤ ‖g x‖ * (‖z‖ + A + G * M + D) ∧ ‖g x‖ * (‖z‖ - A - G * M - D) ≤ 1 := by
  have h0 : 0 < ‖g x‖ := norm_pos_iff.2 (hg.ne_zero x)
  have h1 : ‖g x‖ * ‖z + a x + ∫ y, g y ∂profileKernel π S x + d x‖ = 1 := by
    rw [← hg.neg_inv_eq x, norm_neg, norm_inv, mul_inv_cancel₀ h0.ne']
  have h2 := hS.norm_integral_profileKernel_le hG x
  have h3 : ‖(a x : ℂ)‖ ≤ A := by rw [norm_real]; exact ha x
  have h4 : ‖(a x : ℂ) + ∫ y, g y ∂profileKernel π S x + d x‖ ≤ A + G * M + D :=
    norm_add₃_le.trans (add_le_add_three h3 h2 (hd x))
  have e : z + a x + ∫ y, g y ∂profileKernel π S x + d x =
      z + ((a x : ℂ) + ∫ y, g y ∂profileKernel π S x + d x) := by ring
  have h5 := norm_add_le z ((a x : ℂ) + ∫ y, g y ∂profileKernel π S x + d x)
  have h6 := norm_sub_le_norm_add z ((a x : ℂ) + ∫ y, g y ∂profileKernel π S x + d x)
  rw [e] at h1
  constructor
  · rw [← h1]; gcongr; linarith
  · rw [← h1]; gcongr; linarith

/-- A perturbed solution is small if the spectral parameter is large. -/
@[blueprint "lem:qve-perturbed-small"
  (title := /-- Smallness for large spectral parameters -/)
  (statement := /-- In the setting of \cref{lem:qve-perturbed-inverse-norm} let $T>0$ and $|z|\ge A+GM+D+T$. Then $|g_x|\le T^{-1}$ for all $x$. -/)
  (proof := /-- This is the second bound of \cref{lem:qve-perturbed-inverse-norm}. -/)
  (latexEnv := "lemma")]
private theorem IsPerturbedSolution.norm_le_inv (hS : IsProfile π S M) (ha : ∀ x, |a x| ≤ A)
    (hg : IsPerturbedSolution (profileKernel π S) a z d g) (hG : ∀ x, ‖g x‖ ≤ G)
    (hd : ∀ x, ‖d x‖ ≤ D) {T : ℝ} (hT : 0 < T) (hz : A + G * M + D + T ≤ ‖z‖) (x : X) :
    ‖g x‖ ≤ T⁻¹ := by
  rw [← one_div, le_div_iff₀ hT]
  refine le_trans ?_ (hg.norm_mul_bounds hS ha hG hd x).2
  gcongr
  linarith

/-- The Schur test for a positive solution of `v = ‖m‖² (1 + κ v)`. -/
@[blueprint "lem:quotient-contraction"
  (title := /-- Contraction from the quotient of imaginary parts -/)
  (statement := /-- Let $\pi$ be a probability measure, $S$ a profile with bound $M$ and kernel $\kappa$, \cref{def:qve-profile,def:qve-profile-kernel}. Let $v>0$ be bounded and measurable with $v_x=|m_x|^2\left(1+\int v\,d\kappa_x\right)$, let $0\le\theta\le1$ with $\theta v\le|m|^2$, and let $r>0$ be bounded and measurable with $r^2\le(1+\frac\theta2)|m|^2$. Then the operator of $S^{(r)}$, \cref{def:scaled-kernel}, has norm at most $1-\frac\theta2$ on $L^2(\pi)$. -/)
  (proof := /-- One has $r^2\kappa v\le(1+\frac\theta2)(v-|m|^2)\le(1+\frac\theta2)(1-\theta)v\le(1-\frac\theta2)v$. Apply \cref{lem:scaled-kernel-schur} with $v_1=v_2=v$. -/)
  (latexEnv := "lemma")]
private theorem norm_scaledKernel_le_of_quotient (hS : IsProfile π S M) (hv : Measurable v)
    (hv₀ : ∀ x, 0 < v x) (hvB : ∀ x, v x ≤ B)
    (heq : ∀ x, v x = ‖m x‖ ^ 2 * (1 + ∫ y, v y ∂profileKernel π S x)) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hθ : ∀ x, θ * v x ≤ ‖m x‖ ^ 2) (hr : Measurable r) (hr₀ : ∀ x, 0 < r x) (hrP : ∀ x, r x ≤ P)
    (hrm : ∀ x, r x ^ 2 ≤ (1 + θ / 2) * ‖m x‖ ^ 2) :
    ‖integralOperator ℂ π (scaledKernel S r)‖ ≤ 1 - θ / 2 := by
  refine hS.norm_integralOperator_scaledKernel_le ℂ hr hr₀ hrP hv hv hv₀ hv₀ hvB hvB
    (by linarith) fun x ↦ ?_
  have hk : 0 ≤ ∫ y, v y ∂profileKernel π S x := integral_nonneg fun y ↦ (hv₀ y).le
  have h1 := heq x
  set k := ∫ y, v y ∂profileKernel π S x
  have h2 : r x ^ 2 * k ≤ (1 - θ / 2) * v x := by
    calc r x ^ 2 * k ≤ (1 + θ / 2) * ‖m x‖ ^ 2 * k := by gcongr; exact hrm x
      _ = (1 + θ / 2) * (v x - ‖m x‖ ^ 2) := by rw [h1]; ring
      _ ≤ (1 + θ / 2) * ((1 - θ) * v x) := by gcongr; linarith [hθ x]
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg θ) (hv₀ x).le]
  calc r x ^ 4 * (k * k) = (r x ^ 2 * k) ^ 2 := by ring
    _ ≤ ((1 - θ / 2) * v x) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    _ = _ := by ring

/-- The linear estimate for differences, if the scaled kernel is a strict contraction. -/
@[blueprint "lem:contraction-linear-estimate"
  (title := /-- Linear estimate for a contraction -/)
  (statement := /-- Let $\pi$ be a probability measure, $S$ a profile with bound $M$ and kernel $\kappa$, \cref{def:qve-profile,def:qve-profile-kernel}. Let $g_1,g_2\colon X\to\mathbb C\setminus\{0\}$ be measurable, $r=\sqrt{|g_1||g_2|}$ with $0<c\le r\le P$, and let the operator of $S^{(r)}$, \cref{def:scaled-kernel}, have norm at most $1-\theta$ on $L^2(\pi)$, $\theta>0$. If $h$ is bounded and measurable and $\left|\frac h{g_1g_2}-\kappa h\right|\le E$, then $|h|\le P^2(1+P^2M\theta^{-1})E$. -/)
  (proof := /-- For $y=h/r$ and $U=|g_1||g_2|/(g_1g_2)$ one has $Uy-S^{(r)}y=r\left(\frac h{g_1g_2}-\kappa h\right)$ by \cref{lem:scaled-kernel-rotated}. The operator is invertible with inverse bounded by $\theta^{-1}$, \cref{lem:unimodular-minus-contraction,lem:phase-norm}. Use \cref{thm:resolvent-sup-bound,lem:scaled-kernel-profile}. -/)
  (latexEnv := "lemma")]
private theorem norm_le_of_contraction (hS : IsProfile π S M) {g₁ g₂ h : X → ℂ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hh : Measurable h) (h₁ : ∀ x, g₁ x ≠ 0)
    (h₂ : ∀ x, g₂ x ≠ 0) (hr : Measurable r) (hc : 0 < c) (hcr : ∀ x, c ≤ r x)
    (hrP : ∀ x, r x ≤ P) (hrg : ∀ x, r x ^ 2 = ‖g₁ x‖ * ‖g₂ x‖) (hθ : 0 < θ)
    (hT : ‖integralOperator ℂ π (scaledKernel S r)‖ ≤ 1 - θ) (hhb : ∃ B, ∀ x, ‖h x‖ ≤ B)
    (he : ∀ x, ‖h x / (g₁ x * g₂ x) - ∫ y, h y ∂profileKernel π S x‖ ≤ E) (x : X) :
    ‖h x‖ ≤ P ^ 2 * (1 + P ^ 2 * M * θ⁻¹) * E := by
  obtain ⟨B, hB⟩ := hhb
  have hr₀ (x) : 0 < r x := hc.trans_le (hcr x)
  have hF := hS.scaledKernel hr (fun x ↦ (hr₀ x).le) hrP
  have hU : Measurable fun x ↦ ((‖g₁ x‖ * ‖g₂ x‖ : ℝ) : ℂ) / (g₁ x * g₂ x) :=
    (measurable_ofReal.comp (hg₁.norm.mul hg₂.norm)).div (hg₁.mul hg₂)
  have hU₁ (x) := norm_phase (h₁ x) (h₂ x)
  obtain ⟨hunit, hK⟩ := isUnit_mulOperator_sub_of_norm_le hU hU₁ hθ hT
  have hy2 : MemLp (fun x ↦ h x / r x) 2 π :=
    .of_bound (hh.div (measurable_ofReal.comp hr)).aestronglyMeasurable (B / c)
    (.of_forall fun x ↦ by
      rw [norm_div, norm_real, Real.norm_of_nonneg (hr₀ x).le]
      exact div_le_div₀ ((norm_nonneg _).trans (hB x)) (hB x) hc (hcr x))
  have hE : 0 ≤ E := (norm_nonneg _).trans (he x)
  have key := hF.norm_le_of_sub_integralTransform_eq (W := P * E) hU ⟨1, fun x ↦ (hU₁ x).le⟩ one_pos
    (fun x ↦ (hU₁ x).ge) hunit hK (fun x ↦ ?_) hy2 (fun x ↦ rfl) x
  · rw [norm_div, norm_real, Real.norm_of_nonneg (hr₀ x).le, div_le_iff₀ (hr₀ x), div_one] at key
    push_cast at key
    calc ‖h x‖ ≤ (1 + P ^ 2 * M * θ⁻¹) * (P * E) * r x := key
      _ ≤ (1 + P ^ 2 * M * θ⁻¹) * (P * E) * P := by gcongr; exact hrP x
      _ = _ := by ring
  · have e := hS.mul_div_sub_integralTransform_eq (fun x ↦ (hr₀ x).ne') h (δ := 0) (h₁ x) (h₂ x)
      (x := x) (by rw [add_zero, one_mul, hrg])
    refine (congrArg norm e).trans_le ?_
    rw [ofReal_zero, zero_mul, add_zero, add_zero, one_mul, norm_mul, norm_real,
      Real.norm_of_nonneg (hr₀ x).le]
    exact mul_le_mul (hrP x) (he x) (norm_nonneg _) P.coe_nonneg

end Contraction

section Core

/-- For functions of size `(1 + 2 M)⁻¹` the scaled kernel is a contraction. -/
@[blueprint "lem:scaled-kernel-small"
  (title := /-- Small scales -/)
  (statement := /-- Let $\pi$ be a probability measure and $S$ a profile with bound $M$, \cref{def:qve-profile}. If $|f|,|g|\le(1+2M)^{-1}$ and $r=\sqrt{|f||g|}$ is measurable, then the operator of $S^{(r)}$, \cref{def:scaled-kernel}, has norm at most $\frac12$ on $L^2(\pi)$. -/)
  (proof := /-- The norm is at most $(1+2M)^{-2}M$ by \cref{lem:l2-rows-operator-norm,lem:scaled-kernel-profile}. -/)
  (latexEnv := "lemma")]
private theorem norm_scaledKernel_le_half {X : Type*} [MeasurableSpace X] {π : Measure X}
    [IsProbabilityMeasure π] {S : X → X → ℝ} {M : ℝ≥0} (hS : IsProfile π S M) {f g : X → ℂ}
    (hr : Measurable fun x ↦ √(‖f x‖ * ‖g x‖)) (hr₀ : ∀ x, 0 ≤ √(‖f x‖ * ‖g x‖))
    (hf : ∀ x, ‖f x‖ ≤ (1 + 2 * M : ℝ)⁻¹) (hg : ∀ x, ‖g x‖ ≤ (1 + 2 * M : ℝ)⁻¹) :
    ‖integralOperator ℂ π (scaledKernel S fun x ↦ √(‖f x‖ * ‖g x‖))‖ ≤ 1 / 2 := by
  let P : ℝ≥0 := ⟨(1 + 2 * M : ℝ)⁻¹, by positivity⟩
  have hF := hS.scaledKernel (P := P) hr hr₀ fun x ↦ Real.sqrt_le_iff.2 ⟨P.coe_nonneg, by
    rw [sq]
    exact mul_le_mul (hf x) (hg x) (norm_nonneg _) P.coe_nonneg⟩
  refine (hF.norm_integralOperator_le (𝕜 := ℂ)).trans ?_
  push_cast
  rw [show (P : ℝ) = (1 + 2 * M : ℝ)⁻¹ from rfl, inv_pow, inv_mul_le_iff₀ (by positivity)]
  nlinarith [M.coe_nonneg]

/-- **The contraction outside the support**, for the kernel scaled by a solution and a nearby
perturbed solution. The point `z` enters only through the function `v`. -/
@[blueprint "lem:outside-contraction"
  (title := /-- Contraction outside the support -/)
  (statement := /-- For all $M,A,\Phi$ there are $c\in(0,1]$ and $\theta>0$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$ and kernel $\kappa$, \cref{def:qve-profile,def:qve-profile-kernel}, $|a|\le A$, $0<\delta\le1$, and let $m$ and $g$ solve the equation at $z$ with errors $0$ and $d$, \cref{def:qve-perturbed}, where $|m|\le\Phi$, $|d|\le1$ and $|g-m|\le c\delta^2$. Let $0<v\le\delta^{-2}$ be measurable with $v_x=|m_x|^2\left(1+\int v\,d\kappa_x\right)$ for all $x$. Then the operator of $S^{(r)}$ with $r=\sqrt{|m||g|}$, \cref{def:scaled-kernel}, has norm at most $1-\theta\delta^2$ on $L^2(\pi)$. -/)
  (proof := /-- Let $R=|A|+M(|\Phi|+1)+2+2M$. If $|z|\ge R$, then $|m|,|g|\le(1+2M)^{-1}$ by \cref{lem:qve-perturbed-small}, and the norm is at most $\frac12$ by \cref{lem:scaled-kernel-small}. If $|z|<R$, then $|m|\ge B^{-1}$ with $B$ depending on $M,A,\Phi$, by \cref{lem:qve-perturbed-inverse-norm}, so that $\delta^2B^{-2}v\le|m|^2$ and $|g|\le(1+\frac12\delta^2B^{-2})|m|$ for $c=\frac12B^{-3}$. Use \cref{lem:quotient-contraction}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_contraction (M : ℝ≥0) (A Φ : ℝ) :
    ∃ c θ : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < θ ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {d g m : X → ℂ} {v : X → ℝ}
      {δ : ℝ}, IsProfile π S M → (∀ x, |a x| ≤ A) →
      IsPerturbedSolution (profileKernel π S) a z 0 m → (∀ x, ‖m x‖ ≤ Φ) → 0 < δ → δ ≤ 1 →
      Measurable v → (∀ x, 0 < v x ∧ v x ≤ (δ ^ 2)⁻¹) →
      (∀ x, v x = ‖m x‖ ^ 2 * (1 + ∫ y, v y ∂profileKernel π S x)) →
      IsPerturbedSolution (profileKernel π S) a z d g → (∀ x, ‖d x‖ ≤ 1) →
      (∀ x, ‖g x - m x‖ ≤ c * δ ^ 2) →
      ‖integralOperator ℂ π (scaledKernel S fun x ↦ √(‖m x‖ * ‖g x‖))‖ ≤ 1 - θ * δ ^ 2 := by
  set T : ℝ := 1 + 2 * M
  set R := |A| + (|Φ| + 1) * M + 1 + T
  set B := R + |A| + |Φ| * M
  have hT : 1 ≤ T := by simp only [T]; linarith [M.coe_nonneg]
  have hR : T ≤ R := by simp only [R]; linarith [show 0 ≤ |A| + (|Φ| + 1) * M by positivity]
  have hB : 1 ≤ B := by simp only [B]; linarith [show 0 ≤ |A| + |Φ| * M by positivity]
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hc1 : (2 * B ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [one_le_pow₀ hB (n := 3)])
  refine ⟨(2 * B ^ 3)⁻¹, (2 * B ^ 2)⁻¹, by positivity, hc1, by positivity, ?_⟩
  intro X _ π _ S a z d g m v δ hS ha hm hmΦ hδ hδ₁ hv hvb heq hg hd hgm
  have ha' (x) : |a x| ≤ |A| := (ha x).trans (le_abs_self A)
  have hmΦ' (x) : ‖m x‖ ≤ |Φ| := (hmΦ x).trans (le_abs_self Φ)
  have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ₁
  have hgG (x) : ‖g x‖ ≤ |Φ| + 1 := by
    have h1 := norm_le_norm_sub_add (g x) (m x)
    have h2 := (hgm x).trans ((mul_le_of_le_one_left (by positivity) hc1).trans hδ2)
    linarith [hmΦ' x]
  have hr : Measurable fun x ↦ √(‖m x‖ * ‖g x‖) := (hm.measurable.norm.mul hg.measurable.norm).sqrt
  have hm₀ (x) : 0 < ‖m x‖ := norm_pos_iff.2 (hm.ne_zero x)
  have hr₀ (x) : 0 < √(‖m x‖ * ‖g x‖) :=
    Real.sqrt_pos.2 (mul_pos (hm₀ x) (norm_pos_iff.2 (hg.ne_zero x)))
  rcases le_total R ‖z‖ with hz | hz
  · -- far from the origin
    have h1 := norm_scaledKernel_le_half hS hr (fun x ↦ (hr₀ x).le)
      (hm.norm_le_inv hS ha' (fun x ↦ (hmΦ' x).trans (by linarith)) (by simp)
        (zero_lt_one.trans_le hT) hz) (hg.norm_le_inv hS ha' hgG hd (zero_lt_one.trans_le hT) hz)
    have h3 : (B ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hB)
    rw [mul_inv]
    linarith [(mul_le_of_le_one_left (sq_nonneg δ) h3).trans hδ2]
  · -- bounded spectral parameters
    have hlow (x) : B⁻¹ ≤ ‖m x‖ := by
      have h1 := (hm.norm_mul_bounds hS ha' hmΦ' (D := 0) (by simp) x).1
      rw [inv_le_iff_one_le_mul₀ hB0]
      refine h1.trans ?_
      gcongr
      simp only [B]; linarith
    have e : (2 * B ^ 2)⁻¹ * δ ^ 2 = δ ^ 2 / B ^ 2 / 2 := by field_simp
    rw [e]
    refine norm_scaledKernel_le_of_quotient hS (P := (|Φ| + 1).toNNReal) (B := (δ ^ 2)⁻¹) hv
      (fun x ↦ (hvb x).1) (fun x ↦ (hvb x).2) heq (by positivity)
      ((div_le_one (by positivity)).2 (hδ2.trans (one_le_pow₀ hB))) (fun x ↦ ?_) hr hr₀
      (fun x ↦ ?_) fun x ↦ ?_
    · calc δ ^ 2 / B ^ 2 * v x ≤ δ ^ 2 / B ^ 2 * (δ ^ 2)⁻¹ := by gcongr; exact (hvb x).2
        _ = B⁻¹ ^ 2 := by field_simp
        _ ≤ _ := by gcongr; exact hlow x
    · rw [Real.coe_toNNReal _ (by positivity)]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [sq]
      exact mul_le_mul ((hmΦ' x).trans (by linarith)) (hgG x) (norm_nonneg _) (by positivity)
    · rw [Real.sq_sqrt (by positivity)]
      have h1 : ‖g x‖ ≤ (1 + δ ^ 2 / B ^ 2 / 2) * ‖m x‖ := by
        have h2 := norm_le_norm_sub_add (g x) (m x)
        have h3 : (2 * B ^ 3)⁻¹ * δ ^ 2 ≤ δ ^ 2 / B ^ 2 / 2 * ‖m x‖ := by
          calc (2 * B ^ 3)⁻¹ * δ ^ 2 = δ ^ 2 / B ^ 2 / 2 * B⁻¹ := by field_simp
            _ ≤ _ := by gcongr; exact hlow x
        linarith [hgm x]
      calc ‖m x‖ * ‖g x‖ ≤ ‖m x‖ * ((1 + δ ^ 2 / B ^ 2 / 2) * ‖m x‖) := by gcongr
        _ = _ := by ring

/-- Bounds for the square root of a product of two norms. -/
@[blueprint "lem:sqrt-product-bounds"
  (title := /-- Bounds for the geometric mean -/)
  (statement := /-- If $N>0$, $1\le uN$, $1\le wN$, $0\le u\le G$ and $0\le w\le G$, then $N^{-1}\le\sqrt{uw}\le G$. -/)
  (proof := /-- Both $u$ and $w$ lie in $[N^{-1},G]$. -/)
  (latexEnv := "lemma")]
private theorem sqrt_bounds {N G : ℝ} (hN : 0 < N) {w₁ w₂ : ℂ} (h₁ : 1 ≤ ‖w₁‖ * N) (h₂ : ‖w₁‖ ≤ G)
    (h₃ : 1 ≤ ‖w₂‖ * N) (h₄ : ‖w₂‖ ≤ G) :
    N⁻¹ ≤ √(‖w₁‖ * ‖w₂‖) ∧ √(‖w₁‖ * ‖w₂‖) ≤ G := by
  rw [← inv_le_iff_one_le_mul₀ hN] at h₁ h₃
  have hG : 0 ≤ G := (norm_nonneg _).trans h₂
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨hG, ?_⟩⟩ <;> rw [sq]
  · exact mul_le_mul h₁ h₃ (by positivity) (norm_nonneg _)
  · exact mul_le_mul h₂ h₄ (norm_nonneg _) hG

/-- The dependence of the constant on `δ`. -/
@[blueprint "lem:outside-constant"
  (title := /-- The constant outside the support -/)
  (statement := /-- If $0<\delta\le1$, $K_1,K_2\ge0$ and $\theta>0$, then $K_1\left(1+K_2(\theta\delta^2)^{-1}\right)\le K_1(1+K_2\theta^{-1})\,\delta^{-2}$. -/)
  (proof := /-- Use $1\le\delta^{-2}$. -/)
  (latexEnv := "lemma")]
private theorem outside_constant {δ θ K₁ K₂ : ℝ} (hδ : 0 < δ) (hδi : 1 ≤ 1 / δ ^ 2) (h₁ : 0 ≤ K₁)
    (h₂ : 0 ≤ K₂) (hθ : 0 < θ) :
    K₁ * (1 + K₂ * (θ * δ ^ 2)⁻¹) ≤ K₁ * (1 + K₂ * θ⁻¹) / δ ^ 2 := by
  calc K₁ * (1 + K₂ * (θ * δ ^ 2)⁻¹) ≤ K₁ * (1 / δ ^ 2 + K₂ * (θ * δ ^ 2)⁻¹) := by gcongr
    _ = _ := by field_simp

end Core

section Main

/-- **Gap of the operator `F` outside the support.** The operator with kernel
`‖m x‖ * S x y * ‖m y‖` has norm at most `1 - θ δ²`, uniformly in `z`. -/
@[blueprint "thm:qve-saturated-outside"
  (title := /-- The saturated operator outside the support -/)
  (statement := /-- For all $M,A,\Phi$ there is $\theta>0$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$ and kernel $\kappa$, \cref{def:qve-profile,def:qve-profile-kernel}, $a$ measurable with $|a|\le A$, $\operatorname{Im}z\ge0$ and $0<\delta\le1$. Suppose that for every $x$ one has $|t-z|\ge\delta$ for almost every $t$ with respect to the measure of \cref{def:qve-spectral-measure} at $x$, and that $m=\hat m(z)$, \cref{def:qve-extended-solution}, satisfies $|m|\le\Phi$. Then the operator of $S^{(|m|)}$, \cref{def:scaled-kernel}, has norm at most $1-\theta\delta^2$ on $L^2(\pi)$. -/)
  (proof := /-- Take $g=m$ in \cref{lem:outside-contraction}, with $v$ from \cref{lem:qve-im-quotient} and \cref{prop:qve-extended-solves-outside}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_saturated_le_of_le_dist (M : ℝ≥0) (A Φ : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {δ : ℝ}, IsProfile π S M → Measurable a →
      (∀ x, |a x| ≤ A) → 0 ≤ z.im → 0 < δ → δ ≤ 1 →
      (∀ x, ∀ᵐ t : ℝ ∂spectralMeasure (profileKernel π S) a x, δ ≤ ‖(t : ℂ) - z‖) →
      (∀ x, ‖extendedSolution (profileKernel π S) a z x‖ ≤ Φ) →
      ‖integralOperator ℂ π (scaledKernel S fun x ↦ ‖extendedSolution (profileKernel π S) a z x‖)‖ ≤
        1 - θ * δ ^ 2 := by
  obtain ⟨c, θ, hc, -, hθ, h⟩ := exists_forall_contraction.{u} M A Φ
  refine ⟨θ, hθ, fun {X _ π _ S a z δ} hS ham ha hz hδ hδ₁ hd hΦ ↦ ?_⟩
  have := hS.isFiniteKernel
  have hm := (isBoundedSolution_extendedSolution_of_le_dist ham hz hδ hd).toIsPerturbedSolution
  obtain ⟨v, hv, hvb, heq⟩ := exists_im_quotient ham hz hδ hd
  have h1 := h hS ha hm hΦ hδ hδ₁ hv hvb heq hm (by simp) fun x ↦ by
    rw [sub_self, norm_zero]; positivity
  simpa only [Real.sqrt_mul_self (norm_nonneg _)] using h1

/-- **Stability outside the support.** If `g` solves the equation with error `d` and lies in the ball
of radius `c δ²` around the solution, then `‖g - m‖ ≤ C δ⁻² ‖d‖`. The constants do not depend on `δ`
or on `z`. -/
@[blueprint "thm:qve-stability-outside"
  (title := /-- Stability outside the support -/)
  (statement := /-- For all $M,A,\Phi$ there are $c>0$ and $C\ge1$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$ and kernel $\kappa$, \cref{def:qve-profile,def:qve-profile-kernel}, $a$ measurable with $|a|\le A$, $\operatorname{Im}z\ge0$ and $0<\delta\le1$. Suppose that for every $x$ one has $|t-z|\ge\delta$ for almost every $t$ with respect to the measure of \cref{def:qve-spectral-measure} at $x$, and that $m=\hat m(z)$, \cref{def:qve-extended-solution}, satisfies $|m|\le\Phi$. Let $g$ solve the equation at $z$ with error $d$, \cref{def:qve-perturbed}, $|d|\le D$ and $|g-m|\le c\delta^2$. Then $|g-m|\le C\delta^{-2}D$. -/)
  (proof := /-- For $D\le1$ apply \cref{lem:contraction-linear-estimate} to the equation of \cref{lem:qve-difference}. By \cref{prop:qve-extended-solves-outside}, $m$ solves the equation at $z$. The contraction is \cref{lem:outside-contraction}, with $v$ from \cref{lem:qve-im-quotient}, and the bounds for $\sqrt{|m||g|}$ come from \cref{lem:qve-perturbed-inverse-norm,lem:sqrt-product-bounds}. The dependence on $\delta$ is \cref{lem:outside-constant}. For $D>1$ the assertion follows from $c\le1$. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_sub_le_of_le_dist (M : ℝ≥0) (A Φ : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {g d : X → ℂ} {δ D : ℝ},
      IsProfile π S M → Measurable a → (∀ x, |a x| ≤ A) → 0 ≤ z.im → 0 < δ → δ ≤ 1 →
      (∀ x, ∀ᵐ t : ℝ ∂spectralMeasure (profileKernel π S) a x, δ ≤ ‖(t : ℂ) - z‖) →
      (∀ x, ‖extendedSolution (profileKernel π S) a z x‖ ≤ Φ) →
      IsPerturbedSolution (profileKernel π S) a z d g → (∀ x, ‖d x‖ ≤ D) →
      (∀ x, ‖g x - extendedSolution (profileKernel π S) a z x‖ ≤ c * δ ^ 2) → ∀ x,
        ‖g x - extendedSolution (profileKernel π S) a z x‖ ≤ C / δ ^ 2 * D := by
  obtain ⟨c, θ, hc, hc₁, hθ, h⟩ := exists_forall_contraction.{u} M A Φ
  set G := |Φ| + 1
  have hG : 1 ≤ G := by simp only [G]; linarith [abs_nonneg Φ]
  set K := G ^ 2 * (1 + G ^ 2 * M * θ⁻¹)
  have hK : 0 ≤ K := by positivity
  refine ⟨c, 1 + K, hc, by linarith, ?_⟩
  intro X _ π _ S a z g d δ D hS ham ha hz hδ hδ₁ hdist hΦ hg hd hgm x₀
  have := hS.isFiniteKernel
  have hD : 0 ≤ D := (norm_nonneg _).trans (hd x₀)
  have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ₁
  have hδi : 1 ≤ 1 / δ ^ 2 := by rwa [one_le_div (by positivity)]
  have hm := (isBoundedSolution_extendedSolution_of_le_dist ham hz hδ hdist).toIsPerturbedSolution
  set m := extendedSolution (profileKernel π S) a z
  have hcδ : c * δ ^ 2 ≤ 1 := (mul_le_of_le_one_left (by positivity) hc₁).trans hδ2
  rcases le_total D 1 with hD₁ | hD₁
  swap
  · calc ‖g x₀ - m x₀‖ ≤ 1 * 1 := (hgm x₀).trans (by linarith)
      _ ≤ (1 + K) / δ ^ 2 * D := by
        gcongr
        exact hδi.trans (by gcongr; linarith)
  obtain ⟨v, hv, hvb, heq⟩ := exists_im_quotient ham hz hδ hdist
  have hT := h hS ha hm hΦ hδ hδ₁ hv hvb heq hg (fun x ↦ (hd x).trans hD₁) hgm
  have hmG (x) : ‖m x‖ ≤ G := (hΦ x).trans ((le_abs_self Φ).trans (by simp only [G]; linarith))
  have hgG (x) : ‖g x‖ ≤ G := by
    have h1 := norm_le_norm_sub_add (g x) (m x)
    simp only [G]; linarith [hgm x, (hΦ x).trans (le_abs_self Φ)]
  set N := ‖z‖ + |A| + G * M + 1
  have ha' (x) : |a x| ≤ |A| := (ha x).trans (le_abs_self A)
  have hN : 0 < N := by positivity
  have hrb (x) := sqrt_bounds hN ((hm.norm_mul_bounds hS ha' hmG (D := 1) (by simp) x).1) (hmG x)
    ((hg.norm_mul_bounds hS ha' hgG (fun x ↦ (hd x).trans hD₁) x).1) (hgG x)
  have key := norm_le_of_contraction hS (h := fun x ↦ g x - m x) (P := G.toNNReal) (c := N⁻¹)
    (E := D) hm.measurable
    hg.measurable (hg.measurable.sub hm.measurable) hm.ne_zero hg.ne_zero
    (hm.measurable.norm.mul hg.measurable.norm).sqrt (by positivity) (fun x ↦ (hrb x).1)
    (fun x ↦ (hrb x).2.trans (Real.le_coe_toNNReal G))
    (fun x ↦ Real.sq_sqrt (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    (by positivity) hT ⟨_, hgm⟩ (fun x ↦ by
      have h1 := hm.sub_div_sub_eq hg x
      simp only [Pi.zero_apply, sub_zero, sub_self, zero_add] at h1
      exact (congrArg norm h1).trans_le (hd x)) x₀
  rw [Real.coe_toNNReal _ (by positivity)] at key
  refine key.trans (mul_le_mul_of_nonneg_right ?_ hD)
  exact (outside_constant hδ hδi (by positivity) (by positivity) hθ).trans (by gcongr; linarith)

/-- The dual linear equation has a bounded solution outside the support. -/
@[blueprint "lem:qve-dual-outside"
  (title := /-- The dual equation outside the support -/)
  (statement := /-- For all $M,A,\Phi$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$ and kernel $\kappa$, \cref{def:qve-profile,def:qve-profile-kernel}, $a$ measurable with $|a|\le A$, $\operatorname{Im}z\ge0$ and $0<\delta\le1$. Suppose that for every $x$ one has $|t-z|\ge\delta$ for almost every $t$ with respect to the measure of \cref{def:qve-spectral-measure} at $x$, and that $m=\hat m(z)$, \cref{def:qve-extended-solution}, satisfies $|m|\le\Phi$. If $w\colon X\to\mathbb C$ is measurable with $|w|\le W$, then there is a measurable $t\colon X\to\mathbb C$ with $|t|\le C\delta^{-2}W$ and $t-m^2\kappa t=m^2w$. -/)
  (proof := /-- By \cref{prop:qve-extended-solves-outside}, $m$ is a bounded solution at $z$. The operator of $S^{(|m|)}$ has norm at most $1-\theta\delta^2$ by \cref{thm:qve-saturated-outside}, and $|m|$ is bounded below by \cref{lem:qve-perturbed-inverse-norm}. Existence is \cref{lem:qve-linearised-existence} with \cref{lem:unimodular-minus-contraction,lem:phase-norm}, and the bound is \cref{lem:contraction-linear-estimate,lem:outside-constant}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_dual_solution (M : ℝ≥0) (A Φ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {w : X → ℂ} {δ W : ℝ},
      IsProfile π S M → Measurable a → (∀ x, |a x| ≤ A) → 0 ≤ z.im → 0 < δ → δ ≤ 1 →
      (∀ x, ∀ᵐ t : ℝ ∂spectralMeasure (profileKernel π S) a x, δ ≤ ‖(t : ℂ) - z‖) →
      (∀ x, ‖extendedSolution (profileKernel π S) a z x‖ ≤ Φ) →
      Measurable w → (∀ x, ‖w x‖ ≤ W) →
      ∃ t : X → ℂ, Measurable t ∧ (∀ x, ‖t x‖ ≤ C / δ ^ 2 * W) ∧
        ∀ x, t x - extendedSolution (profileKernel π S) a z x ^ 2 *
          ∫ y, t y ∂profileKernel π S x = extendedSolution (profileKernel π S) a z x ^ 2 * w x := by
  obtain ⟨θ, hθ, h⟩ := exists_forall_norm_saturated_le_of_le_dist.{u} M A Φ
  set K := |Φ| ^ 2 * (1 + |Φ| ^ 2 * M * θ⁻¹)
  have hK : 0 ≤ K := by positivity
  refine ⟨1 + K, by linarith, ?_⟩
  intro X _ π _ S a z w δ W hS ham ha hz hδ hδ₁ hdist hΦ hwm hw
  have := hS.isFiniteKernel
  have hF := h hS ham ha hz hδ hδ₁ hdist hΦ
  have hδi : 1 ≤ 1 / δ ^ 2 := by rw [one_le_div (by positivity)]; exact pow_le_one₀ hδ.le hδ₁
  have hb := isBoundedSolution_extendedSolution_of_le_dist ham hz hδ hdist
  have hm := hb.toIsPerturbedSolution
  set m := extendedSolution (profileKernel π S) a z
  have hmΦ (x) : ‖m x‖ ≤ |Φ| := (hΦ x).trans (le_abs_self Φ)
  set N := ‖z‖ + |A| + |Φ| * M + 1
  have hN : 0 < N := by positivity
  have hlow (x) : N⁻¹ ≤ ‖m x‖ := by
    rw [inv_le_iff_one_le_mul₀ hN]
    exact (hm.norm_mul_bounds hS (fun x ↦ (ha x).trans (le_abs_self A)) hmΦ (D := 1) (by simp) x).1
  have hun := (isUnit_mulOperator_sub_of_norm_le (μ := π)
    (d := fun x ↦ ((‖m x‖ * ‖m x‖ : ℝ) : ℂ) / (m x * m x))
    ((measurable_ofReal.comp (hm.measurable.norm.mul hm.measurable.norm)).div
      (hm.measurable.mul hm.measurable)) (fun x ↦ norm_phase (hm.ne_zero x) (hm.ne_zero x))
    (by positivity) hF).1
  obtain ⟨t, htm, htb, hte⟩ := exists_sub_sq_mul_eq hS hb (c := N⁻¹) (by positivity) hlow hun
    (w := fun x ↦ m x ^ 2 * w x) ((hm.measurable.pow_const 2).mul hwm) ⟨|Φ| ^ 2 * W, fun x ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hmΦ x) 2) (hw x) (norm_nonneg _)
        (by positivity)⟩
  refine ⟨t, htm, fun x ↦ ?_, hte⟩
  have hW : 0 ≤ W := (norm_nonneg _).trans (hw x)
  have key := norm_le_of_contraction hS (P := |Φ|.toNNReal) (c := N⁻¹) (E := W) hm.measurable
    hm.measurable htm hm.ne_zero hm.ne_zero hm.measurable.norm (by positivity) hlow
    (fun x ↦ (hmΦ x).trans (Real.le_coe_toNNReal _)) (fun x ↦ sq _) (by positivity) hF htb
    (fun x ↦ by
      have e : t x / (m x * m x) - ∫ y, t y ∂profileKernel π S x = w x := by
        have h0 := hm.ne_zero x
        field_simp
        linear_combination hte x
      rw [e]; exact hw x) x
  rw [Real.coe_toNNReal _ (abs_nonneg Φ)] at key
  refine key.trans (mul_le_mul_of_nonneg_right ?_ hW)
  exact (outside_constant hδ hδi (by positivity) (by positivity) hθ).trans (by gcongr; linarith)

/-- **Averaged stability outside the support.** For every bounded weight `w` there is a bounded
function `t`, which does not depend on the perturbation, such that `∫ w (g - m)` equals `∫ t d` up to
an error that is quadratic in `d`. The constants do not depend on `δ` or on `z`. -/
@[blueprint "thm:qve-averaged-stability-outside"
  (title := /-- Averaged stability outside the support -/)
  (statement := /-- For all $M,A,\Phi$ there are $c>0$ and $C\ge1$ with the following property. Let $\pi$ be a probability measure, $S$ a profile with bound $M$ and kernel $\kappa$, \cref{def:qve-profile,def:qve-profile-kernel}, $a$ measurable with $|a|\le A$, $\operatorname{Im}z\ge0$ and $0<\delta\le1$. Suppose that for every $x$ one has $|t-z|\ge\delta$ for almost every $t$ with respect to the measure of \cref{def:qve-spectral-measure} at $x$, and that $m=\hat m(z)$, \cref{def:qve-extended-solution}, satisfies $|m|\le\Phi$. Let $w\colon X\to\mathbb C$ be measurable with $|w|\le W$. Then there is a measurable $t\colon X\to\mathbb C$ with $|t|\le C\delta^{-2}W$ such that the following holds. If $g$ solves the equation at $z$ with error $d$, \cref{def:qve-perturbed}, $|d|\le D$ and $|g-m|\le c\delta^2$, then $\left|\int w\,(g-m)\,d\pi-\int t\,d\,d\pi\right|\le C\delta^{-6}WD^2$. -/)
  (proof := /-- Let $t$ be the solution of the dual equation from \cref{lem:qve-dual-outside}. By \cref{prop:qve-extended-solves-outside}, $m$ solves the equation at $z$, so \cref{lem:qve-duality} applies. The quadratic term is bounded by \cref{thm:qve-stability-outside,lem:profile-kernel-bounded}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_integral_sub_le_of_le_dist (M : ℝ≥0) (A Φ : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {w : X → ℂ} {δ W : ℝ},
      IsProfile π S M → Measurable a → (∀ x, |a x| ≤ A) → 0 ≤ z.im → 0 < δ → δ ≤ 1 →
      (∀ x, ∀ᵐ t : ℝ ∂spectralMeasure (profileKernel π S) a x, δ ≤ ‖(t : ℂ) - z‖) →
      (∀ x, ‖extendedSolution (profileKernel π S) a z x‖ ≤ Φ) →
      Measurable w → (∀ x, ‖w x‖ ≤ W) →
      ∃ t : X → ℂ, Measurable t ∧ (∀ x, ‖t x‖ ≤ C / δ ^ 2 * W) ∧
        ∀ {g d : X → ℂ} {D : ℝ}, IsPerturbedSolution (profileKernel π S) a z d g →
          (∀ x, ‖d x‖ ≤ D) →
          (∀ x, ‖g x - extendedSolution (profileKernel π S) a z x‖ ≤ c * δ ^ 2) →
          ‖∫ x, w x * (g x - extendedSolution (profileKernel π S) a z x) ∂π - ∫ x, t x * d x ∂π‖ ≤
            C / δ ^ 6 * (W * D ^ 2) := by
  obtain ⟨c, C₁, hc, hC₁, h₁⟩ := exists_forall_norm_sub_le_of_le_dist.{u} M A Φ
  obtain ⟨C₂, hC₂, h₂⟩ := exists_forall_dual_solution.{u} M A Φ
  set K := C₂ * ((|Φ| + c) * (C₁ * M + 1) ^ 2)
  have hK : 0 ≤ K := by positivity
  refine ⟨c, C₂ + K, hc, by linarith, ?_⟩
  intro X _ π _ S a z w δ W hS ham ha hz hδ hδ₁ hdist hΦ hwm hw
  have := hS.isFiniteKernel
  obtain ⟨x₀⟩ : Nonempty X := π.nonempty_of_neZero
  have hW : 0 ≤ W := (norm_nonneg _).trans (hw x₀)
  have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ₁
  have hδi : 1 ≤ 1 / δ ^ 2 := by rwa [one_le_div (by positivity)]
  obtain ⟨t, htm, ht, hte⟩ := h₂ hS ham ha hz hδ hδ₁ hdist hΦ hwm hw
  refine ⟨t, htm, fun x ↦ (ht x).trans (by gcongr; linarith), fun {g d D} hg hd hgm ↦ ?_⟩
  have hD : 0 ≤ D := (norm_nonneg _).trans (hd x₀)
  have hh := h₁ hS ham ha hz hδ hδ₁ hdist hΦ hg hd hgm
  have hm := (isBoundedSolution_extendedSolution_of_le_dist ham hz hδ hdist).toIsPerturbedSolution
  rw [integral_mul_sub_eq_of_dual hS hm hg hd hwm hw htm ht hte]
  set m := extendedSolution (profileKernel π S) a z
  have h1 (x) : ‖∫ y, (g y - m y) ∂profileKernel π S x + d x‖ ≤ (C₁ * M + 1) / δ ^ 2 * D := by
    refine (norm_add_le _ _).trans ((add_le_add (hS.norm_integral_profileKernel_le hh x)
      ((hd x).trans (le_mul_of_one_le_left hD hδi))).trans_eq ?_)
    ring
  have h2 (x) : ‖g x‖ ≤ |Φ| + c := by
    have h3 := norm_le_norm_sub_add (g x) (m x)
    linarith [hgm x, (hΦ x).trans (le_abs_self Φ), mul_le_of_le_one_right hc.le hδ2]
  have h4 := norm_integral_le_of_norm_le_const (μ := π) (f := fun x ↦
    t x * (g x * (∫ y, (g y - m y) ∂profileKernel π S x + d x) ^ 2)) (.of_forall fun x ↦ by
      rw [norm_mul, norm_mul, norm_pow]
      exact mul_le_mul (ht x) (mul_le_mul (h2 x) (pow_le_pow_left₀ (norm_nonneg _) (h1 x) 2)
        (by positivity) (by positivity)) (by positivity) (by positivity))
  rw [probReal_univ, mul_one] at h4
  refine h4.trans ?_
  calc _ = K / δ ^ 6 * (W * D ^ 2) := by simp only [K]; field_simp
    _ ≤ _ := by gcongr; linarith

/-- **Stability outside the support for finite index sets.** The distance is measured to the
topological support of the density of states, the constants are chosen before the index set, and no
bound for the solution is assumed. -/
@[blueprint "cor:qve-stability-outside-finite"
  (title := /-- Stability outside the support for finite index sets -/)
  (statement := /-- For all $M,A$ and $0<\delta\le1$ there are $c>0$ and $C\ge1$ with the following property. Let $n$ be a finite set with the uniform measure $\pi$, $S$ a profile with bound $M$, \cref{def:qve-profile}, $|a|\le A$ and $\operatorname{Im}z>0$, and suppose that $z$ has distance at least $\delta$ from the topological support of the density of states, \cref{def:density-of-states}. Let $m$ be the solution at $z$, \cref{def:qve-the-solution}, and let $g$ solve the equation at $z$ with error $d$, \cref{def:qve-perturbed}, $|d|\le D$ and $|g-m|\le c\delta^2$. Then $|g-m|\le C\delta^{-2}D$. -/)
  (proof := /-- Every point has positive mass, so by \cref{lem:density-of-states-ae} the distance bound holds for every spectral measure. By \cref{prop:qve-extended-solves-outside}, $|m|\le\delta^{-1}$. Apply \cref{thm:qve-stability-outside} with $\Phi=\delta^{-1}$. -/)
  (latexEnv := "corollary")]
theorem exists_forall_norm_sub_le_of_le_dist_support (M : ℝ≥0) (A : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {n : Type u} [Fintype n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] {S : n → n → ℝ} {a : n → ℝ} {z : ℂ} {g d : n → ℂ} {D : ℝ},
      IsProfile (uniformOn (univ : Set n)) S M → (∀ x, |a x| ≤ A) → 0 < z.im →
      (∀ t : ℝ, t ∈ Measure.support (densityOfStates (profileKernel (uniformOn (univ : Set n)) S) a
        (uniformOn univ)) → δ ≤ ‖(t : ℂ) - z‖) →
      IsPerturbedSolution (profileKernel (uniformOn (univ : Set n)) S) a z d g → (∀ x, ‖d x‖ ≤ D) →
      (∀ x, ‖g x - solution (profileKernel (uniformOn (univ : Set n)) S) a z x‖ ≤ c * δ ^ 2) →
      ∀ x,
        ‖g x - solution (profileKernel (uniformOn (univ : Set n)) S) a z x‖ ≤ C / δ ^ 2 * D := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_forall_norm_sub_le_of_le_dist.{u} M A δ⁻¹
  refine ⟨c, C, hc, hC, fun {n _ _ _ S a z g d D} hS ha hz hsup hg hd hgm x ↦ ?_⟩
  have : Nonempty n := ⟨x⟩
  have := hS.isFiniteKernel
  have ham : Measurable a := Measurable.of_discrete
  have hz' : ∀ᵐ t : ℝ ∂densityOfStates (profileKernel (uniformOn (univ : Set n)) S) a
      (uniformOn univ), δ ≤ ‖(t : ℂ) - z‖ := by
    filter_upwards [Measure.support_mem_ae] with t ht using hsup t ht
  rw [ae_densityOfStates_iff (measurableSet_le measurable_const (by fun_prop))] at hz'
  have hall : ∀ x, ∀ᵐ t : ℝ ∂spectralMeasure (profileKernel (uniformOn (univ : Set n)) S) a x,
      δ ≤ ‖(t : ℂ) - z‖ := fun x ↦ by
    by_contra hx
    have h0 : uniformOn (univ : Set n) {x} = 0 := measure_mono_null (by simpa using hx) hz'
    rw [uniformOn_univ] at h0
    simp at h0
  have e := extendedSolution_of_im_pos (κ := profileKernel (uniformOn (univ : Set n)) S) (a := a)
    ham hz
  have hb := (isBoundedSolution_extendedSolution_of_le_dist ham hz.le hδ hall).norm_le
  have := h hS ham ha hz.le hδ hδ₁ hall hb hg hd (by simpa only [e] using hgm) x
  simpa only [e] using this

end Main

end QVE

end

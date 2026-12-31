/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.UniformOn
public import ProbLib.Operator.Basic
public import ProbLib.Probability.Kernel.UniformlyPrimitive
public import ProbLib.QVE.Defs

import Architect
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import ProbLib.Probability.Kernel.Reversible

/-!
# Variance profiles

A variance profile is a symmetric non-negative function on `X × X` whose rows are bounded in `L²` of
a probability measure `π`. It defines the kernel `S x y π(dy)`. The regularity theory of the
quadratic vector equation concerns these kernels.

A variance matrix `s` of dimension `N` corresponds to the profile `N * s` and the uniform probability
measure, see `QVE.profileKernel_uniformOn`. This is the only place where the factor `N` appears.

## Main definitions

* `QVE.profileKernel`: the kernel `S x y π(dy)`.
* `QVE.IsProfile`: assumptions A1 and A2 of Ajanki, Erdős and Krüger. Their assumption A3 is
  `ProbabilityTheory.Kernel.IsUniformlyPrimitive`.

## Main statements

* `QVE.IsProfile.isFiniteKernel`, `QVE.IsProfile.isReversible`: the kernel is finite and reversible.
* `QVE.IsProfile.iterate_integralTransform_eq`, `QVE.IsProfile.isUniformlyPrimitive`: powers of the
  kernel are iterates of the integral transform, and assumption A3 passes to the density.
* `QVE.isSolution_toKernel_iff`: the equation for a finite variance matrix.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace QVE

section Profile

variable {X : Type*} [MeasurableSpace X] {π : Measure X} {S : X → X → ℝ} {M : ℝ≥0}

/-- The kernel `S x y π(dy)` with density `S` with respect to `π`. Negative values of `S` are
replaced by `0`. If `(x, y) ↦ ENNReal.ofReal (S x y)` is not jointly measurable the kernel is
`0`. -/
@[blueprint "def:qve-profile-kernel"
  (title := /-- Kernel with a density -/)
  (statement := /-- For a measure $\pi$ on $X$ and a measurable $S\colon X\times X\to[0,\infty)$ let $\kappa_x(dy)=S_{xy}\,\pi(dy)$. -/)]
noncomputable def profileKernel (π : Measure X) [SFinite π] (S : X → X → ℝ) : Kernel X X :=
  (Kernel.const X π).withDensity fun x y ↦ ENNReal.ofReal (S x y)

/-- A variance profile: a measurable, symmetric, non-negative function on `X × X` whose rows have
`L²(π)` norm at most `M`. The measure `π` is meant to be a probability measure. -/
@[blueprint "def:qve-profile"
  (title := /-- Variance profile -/)
  (statement := /-- A profile with bound $M\ge0$ is a measurable, symmetric $S\colon X\times X\to[0,\infty)$ with rows bounded by $M$ in $L^2(\pi)$, \cref{def:l2-rows}, that is $\int S_{xy}^2\,\pi(dy)\le M^2$ for every $x\in X$. -/)]
structure IsProfile (π : Measure X) (S : X → X → ℝ) (M : ℝ≥0) : Prop extends HasL2Rows π S M where
  /-- The profile is non-negative. -/
  nonneg : ∀ x y, 0 ≤ S x y
  /-- The profile is symmetric. -/
  symm : ∀ x y, S x y = S y x

/-- Every row of a profile is measurable. -/
-- leanbrowse: supporting = rows
@[blueprint "lem:profile-row-measurable"
  (title := /-- Rows of a profile are measurable -/)
  (statement := /-- If $S$ is a profile, \cref{def:qve-profile}, then $y\mapsto S_{xy}$ is measurable for every $x$. -/)
  (proof := /-- A section of a jointly measurable function is measurable. -/)
  (latexEnv := "lemma")]
theorem IsProfile.measurable_row (h : IsProfile π S M) (x : X) : Measurable (S x) :=
  h.measurable.of_uncurry_left

/-- The rows of the kernel of a profile. -/
-- leanbrowse: supporting = rows of the kernel
@[blueprint "lem:profile-kernel-apply"
  (title := /-- Rows of the kernel of a profile -/)
  (statement := /-- The kernel of a profile, \cref{def:qve-profile-kernel} and \cref{def:qve-profile}, is $\kappa_x(dy)=S_{xy}\,\pi(dy)$. -/)
  (proof := /-- Joint measurability makes the density admissible. -/)
  (latexEnv := "lemma")]
theorem IsProfile.profileKernel_apply [SFinite π] (h : IsProfile π S M) (x : X) :
    profileKernel π S x = π.withDensity fun y ↦ ENNReal.ofReal (S x y) := by
  rw [profileKernel, Kernel.withDensity_apply _ (by
    exact h.measurable.ennreal_ofReal), Kernel.const_apply]

/-- Integration against the kernel of a profile. -/
@[blueprint "lem:profile-kernel-integral"
  (title := /-- Integration against the kernel of a profile -/)
  (statement := /-- If $S$ is a profile, \cref{def:qve-profile}, then $\int f\,d\kappa_x=\int S_{xy}f(y)\,\pi(dy)$ for the kernel $\kappa$ of \cref{def:qve-profile-kernel} and every $f$ with values in a real normed space. -/)
  (proof := /-- Use the density from \cref{lem:profile-kernel-apply}, which is measurable by \cref{lem:profile-row-measurable}. -/)
  (latexEnv := "lemma")]
theorem IsProfile.integral_profileKernel [SFinite π] (h : IsProfile π S M) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x : X) (f : X → E) :
    ∫ y, f y ∂profileKernel π S x = ∫ y, S x y • f y ∂π := by
  rw [h.profileKernel_apply]
  have : (fun y ↦ ENNReal.ofReal (S x y)) = fun y ↦ ((S x y).toNNReal : ℝ≥0∞) := rfl
  rw [this, integral_withDensity_eq_integral_smul (h.measurable_row x).real_toNNReal]
  simp [NNReal.smul_def, h.nonneg]

/-- The kernel of a profile has row mass at most `M`. -/
-- leanbrowse: supporting = row mass
@[blueprint "lem:profile-kernel-mass"
  (title := /-- Row mass of a profile -/)
  (statement := /-- If $\pi$ is a probability measure and $S$ is a profile with bound $M$, \cref{def:qve-profile}, then $\kappa_x(X)\le M$ for every $x$, where $\kappa$ is the kernel of \cref{def:qve-profile-kernel}. -/)
  (proof := /-- By \cref{lem:profile-kernel-apply} the mass is the $L^1$ norm of a row, which is measurable by \cref{lem:profile-row-measurable}. The $L^1$ norm is at most the $L^2$ norm. -/)
  (latexEnv := "lemma")]
theorem IsProfile.profileKernel_univ_le [IsProbabilityMeasure π] (h : IsProfile π S M) (x : X) :
    profileKernel π S x Set.univ ≤ M := by
  rw [h.profileKernel_apply, withDensity_apply _ .univ, Measure.restrict_univ]
  calc ∫⁻ y, ENNReal.ofReal (S x y) ∂π = eLpNorm (S x) 1 π := by
        rw [eLpNorm_one_eq_lintegral_eNorm (h.measurable_row x).aestronglyMeasurable]
        exact lintegral_congr fun y ↦ (Real.eNorm_of_nonneg (h.nonneg x y)).symm
    _ ≤ eLpNorm (S x) 2 π := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    _ ≤ M := h.eLpNorm_le x

/-- The kernel of a profile over a probability measure is finite. -/
-- leanbrowse: supporting = finiteness
@[blueprint "lem:profile-kernel-finite"
  (title := /-- The kernel of a profile is finite -/)
  (statement := /-- If $\pi$ is a probability measure and $S$ is a profile, \cref{def:qve-profile}, then the kernel of \cref{def:qve-profile-kernel} is finite. -/)
  (proof := /-- The mass of every row is bounded by \cref{lem:profile-kernel-mass}. -/)
  (latexEnv := "lemma")]
theorem IsProfile.isFiniteKernel [IsProbabilityMeasure π] (h : IsProfile π S M) :
    IsFiniteKernel (profileKernel π S) :=
  ⟨⟨M, ENNReal.coe_lt_top, h.profileKernel_univ_le⟩⟩

/-- The kernel of a profile applied to a bounded function. -/
-- leanbrowse: supporting = bound
@[blueprint "lem:profile-kernel-bounded"
  (title := /-- The kernel of a profile on bounded functions -/)
  (statement := /-- Let $\pi$ be a probability measure and $S$ a profile with bound $M$ and kernel $\kappa$, \cref{def:qve-profile,def:qve-profile-kernel}. If $|f|\le B$, then $\left|\int f\,d\kappa_x\right|\le BM$ for all $x$. -/)
  (proof := /-- The row masses are at most $M$, \cref{lem:profile-kernel-mass}. -/)
  (latexEnv := "lemma")]
theorem IsProfile.norm_integral_profileKernel_le [IsProbabilityMeasure π] (hS : IsProfile π S M)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} {B : ℝ}
    (hB : ∀ x, ‖f x‖ ≤ B) (x : X) : ‖∫ y, f y ∂profileKernel π S x‖ ≤ B * M := by
  have := hS.isFiniteKernel
  refine (norm_integral_le_of_norm_le_const (.of_forall hB)).trans ?_
  gcongr
  · exact (norm_nonneg _).trans (hB x)
  · exact ENNReal.toReal_le_coe_of_le_coe (hS.profileKernel_univ_le x)

/-- The kernel of a profile is reversible. -/
@[blueprint "lem:profile-kernel-reversible"
  (title := /-- The kernel of a profile is reversible -/)
  (statement := /-- The kernel of a profile, \cref{def:qve-profile-kernel,def:qve-profile}, is reversible with respect to $\pi$. -/)
  (proof := /-- Write both sides with \cref{lem:profile-kernel-apply}, exchange the integrals and use the symmetry of $S$. -/)
  (latexEnv := "lemma")]
theorem IsProfile.isReversible [SFinite π] (h : IsProfile π S M) :
    (profileKernel π S).IsReversible π := by
  intro A B hA hB
  have hm : Measurable (Function.uncurry fun x y ↦ ENNReal.ofReal (S x y)) :=
    h.measurable.ennreal_ofReal
  simp_rw [h.profileKernel_apply, withDensity_apply _ hB, withDensity_apply _ hA]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [h.symm]

/-- Iterates of the integral transform of a profile are integrals against powers of its kernel. -/
@[blueprint "lem:profile-iterate"
  (title := /-- Iterates and powers -/)
  (statement := /-- Let $\pi$ be a probability measure and $S$ a profile, \cref{def:qve-profile}, with kernel $\kappa$, \cref{def:qve-profile-kernel}. For bounded measurable $u$ the $n$-th iterate of the integral transform, \cref{def:integral-transform}, is $(S^nu)(x)=\int u\,d\kappa^n_x$ for every $x$. -/)
  (proof := /-- Induction on $n$ with \cref{lem:profile-kernel-integral}. The powers are finite kernels by \cref{lem:profile-kernel-finite,inst:kernel-pow-finite}. -/)
  (latexEnv := "lemma")]
theorem IsProfile.iterate_integralTransform_eq [IsProbabilityMeasure π] (h : IsProfile π S M)
    (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {u : X → E}
    (hu : Measurable u) (hb : ∃ C, ∀ x, ‖u x‖ ≤ C) (x : X) :
    (integralTransform π S)^[n] u x = ∫ y, u y ∂(profileKernel π S ^ n) x := by
  have := h.isFiniteKernel
  induction n generalizing u with
  | zero =>
    rw [pow_zero]
    change u x = ∫ y, u y ∂(Kernel.id x)
    rw [Kernel.id_apply, integral_dirac' _ _ hu.stronglyMeasurable]
  | succ n ih =>
    obtain ⟨C, hC⟩ := hb
    have hu2 : MemLp u 2 π := .of_bound hu.aestronglyMeasurable C (.of_forall hC)
    have hpow : profileKernel π S ^ (n + 1) = profileKernel π S ∘ₖ (profileKernel π S ^ n) :=
      pow_succ' _ _
    rw [Function.iterate_succ_apply,
      ih (h.stronglyMeasurable_integralTransform hu2.aestronglyMeasurable).measurable
        ⟨_, h.norm_integralTransform_le hu2⟩,
      hpow, Kernel.integral_comp (.of_bound hu.aestronglyMeasurable C (.of_forall hC))]
    simp only [h.integral_profileKernel, integralTransform]

/-- **Primitivity of a profile.** If the kernel of a profile is uniformly primitive, then so is the
profile as a kernel function. The constant is finite because the kernel is. -/
@[blueprint "lem:profile-primitive"
  (title := /-- Primitivity of a profile -/)
  (statement := /-- Let $\pi$ be a probability measure and $S$ a profile, \cref{def:qve-profile}. If the kernel of $S$, \cref{def:qve-profile-kernel}, is uniformly primitive with constants $\rho,L$, \cref{def:kernel-uniformly-primitive}, then $\rho<\infty$ and $S$ is uniformly primitive with the same constants in the sense of \cref{def:kernel-function-primitive}. -/)
  (proof := /-- By \cref{lem:profile-iterate} the $L$-th iterate is an integral against $\kappa^L_x\ge\rho\,\pi$. The constant is finite and positive by \cref{lem:uniformly-primitive-toreal-pos}. -/)
  (latexEnv := "lemma")]
theorem IsProfile.isUniformlyPrimitive [IsProbabilityMeasure π] (h : IsProfile π S M)
    {ρ : ℝ≥0∞} {L : ℕ} (hp : (profileKernel π S).IsUniformlyPrimitive π ρ L) :
    IsUniformlyPrimitive π S ρ.toReal L := by
  have := h.isFiniteKernel
  refine ⟨hp.toReal_pos, hp.ne_zero, fun u hu hu₀ ⟨C, hC⟩ x ↦ ?_⟩
  have hC' (x) : ‖u x‖ ≤ C := by rw [Real.norm_of_nonneg (hu₀ x)]; exact hC x
  rw [h.iterate_integralTransform_eq L hu ⟨C, hC'⟩, ← smul_eq_mul, ← integral_smul_measure]
  exact integral_mono_measure (hp.smul_le_pow x) (.of_forall hu₀)
    (.of_bound hu.aestronglyMeasurable C (.of_forall hC'))

/-- The kernel of a profile acts symmetrically on bounded measurable functions. -/
@[blueprint "lem:profile-symmetric"
  (title := /-- Symmetry of the integral transform of a profile -/)
  (statement := /-- Let $\pi$ be a probability measure and $S$ a profile, \cref{def:qve-profile}. Then $\int u\,(Sv)\,d\pi=\int(Su)\,v\,d\pi$ for all bounded measurable real or complex functions $u,v$ on $X$, where $S$ acts by \cref{def:integral-transform}. -/)
  (proof := /-- The kernel is finite and reversible, \cref{lem:profile-kernel-finite,lem:profile-kernel-reversible}, so \cref{lem:reversible-integral} applies. Rewrite the integrals with \cref{lem:profile-kernel-integral}. -/)
  (latexEnv := "lemma")]
theorem IsProfile.integral_mul_integralTransform [IsProbabilityMeasure π] (h : IsProfile π S M)
    {𝕜 : Type*} [RCLike 𝕜] {u v : X → 𝕜} (hu : Measurable u) (hv : Measurable v) {C D : ℝ}
    (hC : ∀ x, ‖u x‖ ≤ C) (hD : ∀ x, ‖v x‖ ≤ D) :
    ∫ x, u x * integralTransform π S v x ∂π = ∫ x, integralTransform π S u x * v x ∂π := by
  have := h.isFiniteKernel
  have h1 := h.isReversible.integral_mul hu hv hC hD
  simp only [h.integral_profileKernel] at h1
  exact h1.trans (integral_congr_ae (.of_forall fun x ↦ mul_comm _ _))

end Profile

section Finite

variable {n : Type*} [Fintype n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
  {s : Matrix n n ℝ}

/-- The quadratic vector equation for a finite variance matrix. -/
@[blueprint "prop:qve-finite"
  (title := /-- The equation for a variance matrix -/)
  (statement := /-- Let $s$ be an $N\times N$ matrix with non-negative entries. Then $m$ solves the quadratic vector equation, \cref{def:qve-solution}, for the kernel of $s$, \cref{def:matrix-kernel}, if and only if $\operatorname{Im}m_i>0$ and $-1/m_i=z+a_i+\sum_js_{ij}m_j$ for all $i$. -/)
  (proof := /-- Integrals against the kernel are sums by \cref{lem:matrix-kernel-integral}. On a finite discrete space every function is bounded and measurable. -/)
  (latexEnv := "proposition")]
theorem isSolution_toKernel_iff (hs : ∀ i j, 0 ≤ s i j) {a : n → ℝ} {z : ℂ}
    {u : n → ℂ} : IsSolution s.toKernel a z u ↔
      (∀ i, 0 < (u i).im) ∧ ∀ i, -(u i)⁻¹ = z + a i + ∑ j, s i j * u j := by
  refine ⟨fun h ↦ ⟨h.im_pos, fun i ↦ by
      simp [h.neg_inv_eq, Matrix.integral_toKernel hs]⟩,
    fun h ↦ ⟨.of_discrete, ⟨∑ i, ‖u i‖, fun i ↦ ?_⟩, h.1, fun i ↦ by
      simp [h.2, Matrix.integral_toKernel hs]⟩⟩
  exact Finset.single_le_sum (f := fun i ↦ ‖u i‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)

/-- The kernel of a variance matrix `s` of dimension `N` is the kernel of the profile `N * s` with
respect to the uniform measure. Negative entries are read as `0` on both sides. -/
@[blueprint "lem:profile-finite"
  (title := /-- Variance matrix and profile -/)
  (statement := /-- Let $s$ be a real $N\times N$ matrix. The kernel of $s$, \cref{def:matrix-kernel}, equals the kernel of \cref{def:qve-profile-kernel} for the function $Ns$ and the uniform measure, zero for an empty index set. -/)
  (proof := /-- Compare the masses of points, which determine a measure on a finite discrete space. -/)
  (latexEnv := "lemma")]
theorem profileKernel_uniformOn (s : Matrix n n ℝ) :
    profileKernel (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) = s.toKernel := by
  classical
  refine Kernel.ext fun i ↦ Measure.ext_of_singleton fun j ↦ ?_
  have : Nonempty n := ⟨i⟩
  have hN : (Fintype.card n : ℝ≥0∞) ≠ 0 := by simp
  have hR : s.toKernel i {j} = ENNReal.ofReal (s i j) := by
    simp [Matrix.toKernel_apply, Set.indicator_apply]
  rw [hR, profileKernel, Kernel.withDensity_apply _ (by fun_prop), Kernel.const_apply,
    withDensity_apply _ (measurableSet_singleton j), lintegral_singleton, uniformOn_univ,
    Measure.count_singleton, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    one_div, mul_right_comm, ENNReal.mul_inv_cancel hN (ENNReal.natCast_ne_top _), one_mul]

end Finite

end QVE

end

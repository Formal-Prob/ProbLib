/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Invariance

import Architect
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# The heat semigroup and the Ornstein–Uhlenbeck semigroup of a Gaussian measure

Let `μ` be a centred Gaussian measure on a separable Banach space and `Z ∼ μ`. The kernels

* `heatKernel μ t x`, the law of `x + √t Z`,
* `ouKernel μ t x`, the law of `e^{-t/2} x + √(1 - e^{-t}) Z`,

are semigroups in `t`. The measure `μ` is reversible for the second one. They are the transition
kernels of the Brownian motion and of the stationary Ornstein–Uhlenbeck process with covariance `μ`.

## Main definitions

* `ProbabilityTheory.additiveNoiseKernel`: the law of `a x + b Z`.
* `ProbabilityTheory.heatKernel`, `ProbabilityTheory.ouKernel`.

## Main statements

* `ProbabilityTheory.heatKernel_comp`, `ProbabilityTheory.ouKernel_comp`: the semigroup property.
* `ProbabilityTheory.isReversible_ouKernel`: reversibility.
* `ProbabilityTheory.IndepFun.map_smul_add_smul_eq_bind`: the law of `a X + b Z` for independent `X`
  and `Z`.

## Tags

Ornstein–Uhlenbeck semigroup, Mehler formula, heat semigroup, Gaussian measure
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ProbabilityTheory

namespace ProbabilityTheory

section Basic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]

/-- The kernel that maps `x` to the law of `a x + b Z`, where `Z` has the law `μ`. It is
`0` if `μ` is not s-finite. -/
@[blueprint "def:additive-noise-kernel"
  (title := /-- Adding independent noise -/)
  (statement := /-- For an s-finite measure $\mu$ on $E$ and $a,b\in\mathbb R$ let $K_{a,b}(x,\cdot)$ be the image of $\mu$ under $z\mapsto ax+bz$. -/)]
noncomputable def additiveNoiseKernel (μ : Measure E) (a b : ℝ) : Kernel E E :=
  (Kernel.id ×ₖ Kernel.const E μ).map fun p ↦ a • p.1 + b • p.2

/-- **The heat kernel** of `μ`: the law of `x + √t Z`. -/
@[blueprint "def:gaussian-heat-kernel"
  (title := /-- The heat kernel -/)
  (statement := /-- $Q_t(x,\cdot)$ is the law of $x+\sqrt t\,Z$, $Z\sim\mu$, \cref{def:additive-noise-kernel}. -/)]
noncomputable abbrev heatKernel (μ : Measure E) (t : ℝ≥0) : Kernel E E :=
  additiveNoiseKernel μ 1 √t

/-- **The Ornstein–Uhlenbeck kernel** of `μ`: the law of `e^{-t/2} x + √(1 - e^{-t}) Z`. -/
@[blueprint "def:ornstein-uhlenbeck-kernel"
  (title := /-- The Ornstein–Uhlenbeck kernel -/)
  (statement := /-- $P_t(x,\cdot)$ is the law of $e^{-t/2}x+\sqrt{1-e^{-t}}\,Z$, $Z\sim\mu$, \cref{def:additive-noise-kernel}. -/)]
noncomputable abbrev ouKernel (μ : Measure E) (t : ℝ≥0) : Kernel E E :=
  additiveNoiseKernel μ (Real.exp (-t / 2)) √(1 - Real.exp (-t))

variable [MeasurableAdd₂ E] [MeasurableConstSMul ℝ E] {μ : Measure E} [IsFiniteMeasure μ]

/-- The kernel evaluated at a point. -/
@[blueprint "lem:additive-noise-kernel-apply"
  (title := /-- The kernel at a point -/)
  (statement := /-- The kernel of \cref{def:additive-noise-kernel} at $x$ is the image of $\mu$ under $z\mapsto ax+bz$. -/)
  (proof := /-- This is the definition. -/)
  (latexEnv := "lemma"), simp]
theorem additiveNoiseKernel_apply (a b : ℝ) (x : E) :
    additiveNoiseKernel μ a b x = μ.map fun z ↦ a • x + b • z := by
  rw [additiveNoiseKernel, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The kernel is Markov if the law of the noise is a probability measure. -/
-- leanbrowse: supporting = noise with a probability law
@[blueprint "inst:additive-noise-markov"
  (title := /-- Noise with a probability law -/)
  (statement := /-- If $\mu$ is a probability measure, the kernel in \cref{def:additive-noise-kernel} is Markov. -/)
  (proof := /-- The image of a Markov kernel under a measurable map is Markov. -/)
  (latexEnv := "lemma")]
instance [IsProbabilityMeasure μ] (a b : ℝ) : IsMarkovKernel (additiveNoiseKernel μ a b) := by
  rw [additiveNoiseKernel]
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- **The law of `a X + b Z`** for independent `X` and `Z`. -/
@[blueprint "lem:additive-noise-independent"
  (title := /-- Independent noise -/)
  (statement := /-- If $X$ and $Z$ are independent, then the law of $aX+bZ$ is the image of the law of $X$ under the kernel $K_{a,b}$ of \cref{def:additive-noise-kernel} for the law of $Z$. -/)
  (proof := /-- Fubini, with \cref{lem:additive-noise-kernel-apply}. -/)
  (latexEnv := "lemma")]
theorem IndepFun.map_smul_add_smul_eq_bind {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X Z : Ω → E} (h : IndepFun X Z P) (hX : Measurable X)
    (hZ : Measurable Z) (a b : ℝ) :
    P.map (fun ω ↦ a • X ω + b • Z ω) = (P.map X).bind (additiveNoiseKernel (P.map Z) a b) := by
  have h₁ : P.map (fun ω ↦ a • X ω + b • Z ω) =
      ((P.map X).prod (P.map Z)).map fun p ↦ a • p.1 + b • p.2 := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable).1 h,
      Measure.map_map (by fun_prop) (hX.prodMk hZ)]
    rfl
  ext s hs
  rw [h₁, Measure.map_apply (by fun_prop) hs, Measure.prod_apply (by measurability),
    Measure.bind_apply hs (Kernel.aemeasurable _)]
  refine lintegral_congr fun x ↦ ?_
  rw [additiveNoiseKernel_apply, Measure.map_apply (by fun_prop) hs]
  rfl

end Basic

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E] {μ : Measure E} [IsGaussian μ]

/-- Sums of two independent copies of a centred Gaussian vector. -/
@[blueprint "lem:gaussian-stable"
  (title := /-- Stability of centred Gaussian measures -/)
  (statement := /-- If $Z,Z'$ are independent with a centred Gaussian law $\mu$, then $aZ+bZ'$ has the law of $\sqrt{a^2+b^2}\,Z$. -/)
  (proof := /-- $\mu\otimes\mu$ is invariant under rotations. Write $a=r\cos\theta$, $b=r\sin\theta$. -/)
  (latexEnv := "lemma")]
theorem map_smul_add_smul_prod_self (hμ : ∫ x, x ∂μ = 0) (a b : ℝ) :
    (μ.prod μ).map (fun p : E × E ↦ a • p.1 + b • p.2) = μ.map fun z ↦ √(a ^ 2 + b ^ 2) • z := by
  set z : ℂ := ⟨a, b⟩
  have hr : ‖z‖ = √(a ^ 2 + b ^ 2) := by rw [Complex.norm_eq_sqrt_sq_add_sq]
  have ha : a = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
  have hb : b = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
  have hrot := IsGaussian.map_rotation_eq_self (μ := μ) hμ z.arg
  have e : (fun p : E × E ↦ a • p.1 + b • p.2) =
      (fun p : E × E ↦ ‖z‖ • p.1) ∘ ContinuousLinearMap.rotation z.arg := by
    ext p
    simp only [Function.comp_apply, ContinuousLinearMap.rotation_apply, smul_add, smul_smul]
    rw [← ha, ← hb]
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), hrot, ← hr,
    show (fun p : E × E ↦ ‖z‖ • p.1) = (fun x ↦ ‖z‖ • x) ∘ Prod.fst from rfl,
    ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

/-- Composition of two kernels with Gaussian noise. -/
@[blueprint "lem:additive-noise-kernel-comp"
  (title := /-- Composition -/)
  (statement := /-- For a centred Gaussian measure the kernels of \cref{def:additive-noise-kernel} satisfy $K_{a,b}K_{a',b'}=K_{a''\!,b''}$ in the order first $K_{a,b}$, with $a''=a'a$ and $b''=\sqrt{(a'b)^2+b'^2}$. -/)
  (proof := /-- $a'(ax+bZ)+b'Z'=a'ax+(a'bZ+b'Z')$. Use \cref{lem:gaussian-stable,lem:additive-noise-kernel-apply}. -/)
  (latexEnv := "lemma")]
theorem additiveNoiseKernel_comp (hμ : ∫ x, x ∂μ = 0) (a b a' b' : ℝ) :
    additiveNoiseKernel μ a' b' ∘ₖ additiveNoiseKernel μ a b =
      additiveNoiseKernel μ (a' * a) √((a' * b) ^ 2 + b' ^ 2) := by
  ext x s hs
  have hg : Measurable fun p : E × E ↦ (a' * a) • x + ((a' * b) • p.1 + b' • p.2) := by fun_prop
  have h : (μ.map fun z ↦ (a' * a) • x + √((a' * b) ^ 2 + b' ^ 2) • z) =
      (μ.prod μ).map fun p : E × E ↦ (a' * a) • x + ((a' * b) • p.1 + b' • p.2) := by
    rw [show (fun z : E ↦ (a' * a) • x + √((a' * b) ^ 2 + b' ^ 2) • z) =
      (fun y ↦ (a' * a) • x + y) ∘ fun z ↦ √((a' * b) ^ 2 + b' ^ 2) • z from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), ← map_smul_add_smul_prod_self hμ,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [additiveNoiseKernel_apply, h, Measure.map_apply hg hs, Measure.prod_apply (hg hs),
    Kernel.comp_apply' _ _ _ hs, additiveNoiseKernel_apply,
    lintegral_map (Kernel.measurable_coe _ hs) (by fun_prop)]
  refine lintegral_congr fun z ↦ ?_
  rw [additiveNoiseKernel_apply, Measure.map_apply (by fun_prop) hs]
  congr 1
  ext y
  simp only [Set.mem_preimage, smul_add, smul_smul, add_assoc]

/-- **The semigroup property of the heat kernels.** -/
@[blueprint "thm:heat-semigroup"
  (title := /-- The heat semigroup -/)
  (statement := /-- For a centred Gaussian measure the kernels of \cref{def:gaussian-heat-kernel} satisfy $Q_sQ_t=Q_{s+t}$. -/)
  (proof := /-- \cref{lem:additive-noise-kernel-comp}. -/)
  (latexEnv := "theorem")]
theorem heatKernel_comp (hμ : ∫ x, x ∂μ = 0) (s t : ℝ≥0) :
    heatKernel μ t ∘ₖ heatKernel μ s = heatKernel μ (s + t) := by
  rw [heatKernel, heatKernel, additiveNoiseKernel_comp hμ, heatKernel]
  congr 1
  · ring
  · rw [one_mul, Real.sq_sqrt s.coe_nonneg, Real.sq_sqrt t.coe_nonneg, NNReal.coe_add]

/-- **The semigroup property of the Ornstein–Uhlenbeck kernels.** -/
@[blueprint "thm:ornstein-uhlenbeck-semigroup"
  (title := /-- The Ornstein–Uhlenbeck semigroup -/)
  (statement := /-- For a centred Gaussian measure the kernels of \cref{def:ornstein-uhlenbeck-kernel} satisfy $P_sP_t=P_{s+t}$. -/)
  (proof := /-- \cref{lem:additive-noise-kernel-comp} and $e^{-t}(1-e^{-s})+1-e^{-t}=1-e^{-(s+t)}$. -/)
  (latexEnv := "theorem")]
theorem ouKernel_comp (hμ : ∫ x, x ∂μ = 0) (s t : ℝ≥0) :
    ouKernel μ t ∘ₖ ouKernel μ s = ouKernel μ (s + t) := by
  have h (u : ℝ≥0) : 0 ≤ 1 - Real.exp (-u) := by
    rw [sub_nonneg, Real.exp_le_one_iff, neg_nonpos]; exact u.coe_nonneg
  rw [ouKernel, ouKernel, additiveNoiseKernel_comp hμ, ouKernel]
  congr 1
  · rw [← Real.exp_add]; congr 1; push_cast; ring
  · congr 1
    rw [mul_pow, Real.sq_sqrt (h s), Real.sq_sqrt (h t), ← Real.exp_natCast_mul]
    have e₁ : ((2 : ℕ) : ℝ) * (-(t : ℝ) / 2) = -t := by push_cast; ring
    have e₂ : Real.exp (-((s + t : ℝ≥0) : ℝ)) = Real.exp (-t) * Real.exp (-s) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [e₁, e₂]
    ring

/-- **Reversibility.** The Ornstein–Uhlenbeck semigroup is reversible with respect to `μ`. -/
@[blueprint "thm:ornstein-uhlenbeck-reversible"
  (title := /-- Reversibility of the Ornstein–Uhlenbeck semigroup -/)
  (statement := /-- A centred Gaussian measure $\mu$ is reversible for the kernels of \cref{def:ornstein-uhlenbeck-kernel}. In particular $\mu P_t=\mu$. -/)
  (proof := /-- Let $a=e^{-t/2}=\cos\theta$ and $b=\sqrt{1-e^{-t}}=\sin\theta$, and let $Z,Z'$ be independent with law $\mu$. By invariance under rotations $(aZ+bZ',-bZ+aZ')$ has the same law as $(Z,Z')$, so $(Z,aZ+bZ')$ has the same law as $(aZ+bZ',a(aZ+bZ')+b(bZ-aZ'))=(aZ+bZ',Z)$, where the symmetry of $\mu$ was used. -/)
  (latexEnv := "theorem")]
theorem isReversible_ouKernel (hμ : ∫ x, x ∂μ = 0) (t : ℝ≥0) :
    (ouKernel μ t).IsReversible μ := by
  set a := Real.exp (-t / 2)
  set b := √(1 - Real.exp (-t))
  have hb : 0 ≤ 1 - Real.exp (-t) := by
    rw [sub_nonneg, Real.exp_le_one_iff, neg_nonpos]; exact t.coe_nonneg
  have hab : a ^ 2 + b ^ 2 = 1 := by
    rw [Real.sq_sqrt hb, ← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (-(t : ℝ) / 2) = -t by
      push_cast; ring]
    ring
  -- the map `(x, y) ↦ (a x + b y, b x - a y)` preserves `μ ⊗ μ`
  let T : E × E → E × E := fun p ↦ (a • p.1 + b • p.2, b • p.1 - a • p.2)
  have hneg : μ.map (fun x ↦ -x) = μ := by
    have h := map_smul_add_smul_prod_self hμ (-1) 0
    simp only [neg_smul, one_smul, zero_smul, add_zero, even_two, Even.neg_pow, one_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sqrt_one, Measure.map_id'] at h
    rwa [show (fun p : E × E ↦ -p.1) = (fun x ↦ -x) ∘ Prod.fst from rfl,
      ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul] at h
  have hT : (μ.prod μ).map T = μ.prod μ := by
    set z : ℂ := ⟨a, b⟩
    have hr : ‖z‖ = 1 := by rw [Complex.norm_eq_sqrt_sq_add_sq, hab, Real.sqrt_one]
    have ha : a = Real.cos z.arg := by simpa [hr] using (Complex.norm_mul_cos_arg z).symm
    have hb : b = Real.sin z.arg := by simpa [hr] using (Complex.norm_mul_sin_arg z).symm
    have hrot := IsGaussian.map_rotation_eq_self (μ := μ) hμ z.arg
    have e : T = Prod.map id (fun x ↦ -x) ∘ ContinuousLinearMap.rotation z.arg := by
      ext p
      · simp only [T, Function.comp_apply, ContinuousLinearMap.rotation_apply, Prod.map_fst, id]
        rw [← ha, ← hb]
      · simp only [T, Function.comp_apply, ContinuousLinearMap.rotation_apply, Prod.map_snd]
        rw [← ha, ← hb]
        module
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), hrot,
      ← Measure.map_prod_map _ _ measurable_id (by fun_prop), hneg, Measure.map_id]
  intro A B hA hB
  have key (A B : Set E) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      ∫⁻ x in A, ouKernel μ t x B ∂μ = (μ.prod μ) {p | p.1 ∈ A ∧ a • p.1 + b • p.2 ∈ B} := by
    have hm : MeasurableSet {p : E × E | p.1 ∈ A ∧ a • p.1 + b • p.2 ∈ B} :=
      (measurable_fst hA).inter ((by fun_prop : Measurable fun p : E × E ↦ a • p.1 + b • p.2) hB)
    rw [Measure.prod_apply hm, ← lintegral_indicator hA]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, additiveNoiseKernel_apply, Measure.map_apply (by fun_prop) hB]
      congr 1
      ext y; simp [hx, a, b]
    · rw [Set.indicator_of_notMem hx]
      simp [hx]
  rw [key A B hA hB, key B A hB hA]
  have hm : MeasurableSet {p : E × E | p.1 ∈ B ∧ a • p.1 + b • p.2 ∈ A} :=
    (measurable_fst hB).inter ((by fun_prop : Measurable fun p : E × E ↦ a • p.1 + b • p.2) hA)
  nth_rewrite 2 [← hT]
  rw [Measure.map_apply (by fun_prop) hm]
  congr 1
  ext p
  have e : a • (a • p.1 + b • p.2) + b • (b • p.1 - a • p.2) = p.1 := by
    calc _ = (a ^ 2 + b ^ 2) • p.1 := by module
      _ = p.1 := by rw [hab, one_smul]
  simp only [T, Set.mem_ofPred_eq, Set.mem_preimage, e]
  exact and_comm

end Gaussian

end ProbabilityTheory

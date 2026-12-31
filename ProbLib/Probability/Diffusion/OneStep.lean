/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import ProbLib.Analysis.TaylorBound

import Architect
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# The increment of a diffusion with additive noise over a short time

Let `X t = X 0 + c W t + ∫₀ᵗ b (X s) ds`, where `W` is a Brownian motion in `ℝ^ι`. For a test
function `f` with a uniform Taylor expansion the expected increment of `f (X t)` over a time step
`h` is `h` times the expectation of the generator applied to `f`, up to an error of order
`h ^ (3 / 2)`. The estimate holds on every event that is known at the beginning of the step. This
replaces Itô's formula where only expectations are needed: one adds up the estimate along a fine
partition of time.

## Main definitions

* `ProbabilityTheory.IsAdaptedBrownian`: Brownian motion in `ℝ^ι` with respect to a filtration.
* `ProbabilityTheory.additiveGenerator`: the generator `b · ∇ + (c² / 2) Δ`.

## Main statements

* `ProbabilityTheory.exists_abs_setIntegral_sub_le`: the expansion for one time step.

## Tags

generator, Itô formula, Brownian motion, additive noise
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W X : ℝ≥0 → Ω → ι → ℝ}

/-- `IsAdaptedBrownian W ℱ P` means that `W` is a standard Brownian motion in `ℝ^ι` with respect to
the filtration `ℱ`: it starts at `0`, all its paths are continuous, it is adapted, and the increment
`W (s + h) - W s` is independent of `ℱ s` and has independent centred Gaussian coordinates of
variance `h`. -/
@[blueprint "def:adapted-brownian"
  (title := /-- Brownian motion for a filtration -/)
  (statement := /-- A Brownian motion in $\mathbb R^N$ for a filtration $(\mathcal F_t)_{t\ge0}$ is an adapted process $W$ with continuous paths and $W_0=0$ such that $W_{s+h}-W_s$ is independent of $\mathcal F_s$ and has independent $N(0,h)$ coordinates, for all $s,h\ge0$. -/)]
structure IsAdaptedBrownian (W : ℝ≥0 → Ω → ι → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    Prop where
  /-- The paths are continuous. -/
  continuous : ∀ ω, Continuous (W · ω)
  /-- The process is adapted. -/
  measurable : ∀ t, Measurable[ℱ t] (W t)
  /-- The process starts at the origin. -/
  apply_zero : ∀ ω, W 0 ω = 0
  /-- The law of the increments. -/
  map_sub : ∀ s h, P.map (fun ω ↦ W (s + h) ω - W s ω) = Measure.pi fun _ ↦ gaussianReal 0 h
  /-- The increments are independent of the past. -/
  indep : ∀ s h, Indep (MeasurableSpace.comap (fun ω ↦ W (s + h) ω - W s ω) inferInstance) (ℱ s) P

/-- **The generator of a diffusion with additive noise**, `b · ∇ + (c² / 2) Δ`, applied to a
function with first and second derivatives `f₁` and `f₂`. -/
@[blueprint "def:additive-generator"
  (title := /-- The generator -/)
  (statement := /-- For a drift $b:\mathbb R^N\to\mathbb R^N$ and $c\in\mathbb R$, and for a linear form $f_1(x)$ and a bilinear form $f_2(x)$ at every $x$, put $L(x)=f_1(x)b(x)+\frac{c^2}2\sum_if_2(x)(e_i,e_i)$. -/)]
noncomputable def additiveGenerator [DecidableEq ι] (b : (ι → ℝ) → ι → ℝ) (c : ℝ)
    (f₁ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] ℝ) (f₂ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) :
    ℝ :=
  f₁ x (b x) + c ^ 2 / 2 * ∑ i, f₂ x (Pi.single i 1) (Pi.single i 1)

/-! ### Moments of the increments -/

/-- The law of the increments scales like the square root of time. -/
@[blueprint "lem:gaussian-vector-scaling"
  (title := /-- Scaling of the standard Gaussian vector -/)
  (statement := /-- If $Z$ has independent $N(0,1)$ coordinates, then $\sqrt h\,Z$ has independent $N(0,h)$ coordinates. -/)
  (proof := /-- Coordinate by coordinate. -/)
  (latexEnv := "lemma")]
theorem map_smul_pi_gaussianReal (h : ℝ≥0) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun z i ↦ √(h : ℝ) * z i) =
      Measure.pi fun _ ↦ gaussianReal 0 h := by
  have e : (gaussianReal 0 1).map (√(h : ℝ) * ·) = gaussianReal 0 h := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.sq_sqrt h.coe_nonneg
  have := Measure.pi_map_pi (μ := fun _ : ι ↦ gaussianReal 0 1) (f := fun _ x ↦ √(h : ℝ) * x)
    (hμ := fun i ↦ by rw [e]; infer_instance) fun i ↦ (measurable_const_mul _).aemeasurable
  rw [this, e]

/-- Powers of the norm of a standard Gaussian vector are integrable. -/
@[blueprint "lem:gaussian-vector-moments"
  (title := /-- Moments of a standard Gaussian vector -/)
  (statement := /-- If $Z$ has independent $N(0,1)$ coordinates, then $\mathbb E\|Z\|_\infty^p<\infty$ for every $p$. -/)
  (proof := /-- $\|Z\|^p\le\sum_i|Z_i|^p$. -/)
  (latexEnv := "lemma")]
theorem integrable_norm_pow_pi_gaussianReal (p : ℕ) :
    Integrable (fun z : ι → ℝ ↦ ‖z‖ ^ p) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  rcases p.eq_zero_or_pos with rfl | hp
  · simp
  have h1 : Integrable (fun x : ℝ ↦ |x| ^ p) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) (p : ℝ≥0)).integrable_norm_rpow
      (by simpa using hp.ne') (by simp)
    simpa using this
  have h2 : Integrable (fun z : ι → ℝ ↦ ∑ i, |z i| ^ p) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    integrable_finsetSum _ fun i _ ↦
      (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).integrable_comp_of_integrable h1
  refine h2.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Subsingleton.elim z 0, hp.ne']
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ |z i|
    have : ‖z‖ ≤ |z i| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 hi
    exact (pow_le_pow_left₀ (norm_nonneg _) this p).trans
      (Finset.single_le_sum (f := fun i ↦ |z i| ^ p) (fun j _ ↦ by positivity) (Finset.mem_univ i))

/-- The norm of a scaled vector. -/
private theorem norm_sqrt_mul_pow (h : ℝ≥0) (z : ι → ℝ) (p : ℕ) :
    ‖fun i ↦ √(h : ℝ) * z i‖ ^ p = √h ^ p * ‖z‖ ^ p := by
  have : (fun i ↦ √(h : ℝ) * z i) = √(h : ℝ) • z := rfl
  rw [this, norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

namespace IsAdaptedBrownian

/-- The increments are random variables. -/
@[blueprint "lem:brownian-increment-measurable"
  (title := /-- Measurability of the increments -/)
  (statement := /-- The increments of a Brownian motion, \cref{def:adapted-brownian}, are measurable. -/)
  (proof := /-- The process is adapted. -/)
  (latexEnv := "lemma")]
theorem measurable_sub (hW : IsAdaptedBrownian W ℱ P) (s t : ℝ≥0) :
    Measurable fun ω ↦ W t ω - W s ω :=
  ((hW.measurable t).mono (ℱ.le t) le_rfl).sub ((hW.measurable s).mono (ℱ.le s) le_rfl)

/-- The increments have moments of all orders. -/
@[blueprint "lem:brownian-increment-integrable"
  (title := /-- Integrability of the increments -/)
  (statement := /-- For a Brownian motion, \cref{def:adapted-brownian}, $\mathbb E\|W_{s+h}-W_s\|^p<\infty$ for all $p$. -/)
  (proof := /-- \cref{lem:gaussian-vector-scaling,lem:gaussian-vector-moments,lem:brownian-increment-measurable}. -/)
  (latexEnv := "lemma")]
theorem integrable_norm_sub_pow (hW : IsAdaptedBrownian W ℱ P) (s h : ℝ≥0) (p : ℕ) :
    Integrable (fun ω ↦ ‖W (s + h) ω - W s ω‖ ^ p) P := by
  have hs : Measurable fun (z : ι → ℝ) i ↦ √(h : ℝ) * z i := by fun_prop
  have hφ : Measurable fun z : ι → ℝ ↦ ‖z‖ ^ p := by fun_prop
  have : Integrable (fun z : ι → ℝ ↦ ‖z‖ ^ p) (P.map fun ω ↦ W (s + h) ω - W s ω) := by
    rw [hW.map_sub, ← map_smul_pi_gaussianReal,
      integrable_map_measure hφ.aestronglyMeasurable hs.aemeasurable]
    simpa only [Function.comp_def, norm_sqrt_mul_pow] using
      (integrable_norm_pow_pi_gaussianReal p).const_mul _
  exact this.comp_measurable (hW.measurable_sub s (s + h))

/-- Moments of the norm of the increments. -/
@[blueprint "lem:brownian-increment-moments"
  (title := /-- Moments of the increments -/)
  (statement := /-- For a Brownian motion, \cref{def:adapted-brownian}, $\mathbb E\|W_{s+h}-W_s\|^p=h^{p/2}\,\mathbb E\|Z\|^p$, where $Z$ has independent $N(0,1)$ coordinates. -/)
  (proof := /-- \cref{lem:gaussian-vector-scaling}. -/)
  (latexEnv := "lemma")]
theorem integral_norm_sub_pow (hW : IsAdaptedBrownian W ℱ P) (s h : ℝ≥0) (p : ℕ) :
    ∫ ω, ‖W (s + h) ω - W s ω‖ ^ p ∂P =
      √h ^ p * ∫ z, ‖z‖ ^ p ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hm := hW.measurable_sub s (s + h)
  have hs : Measurable fun (z : ι → ℝ) i ↦ √(h : ℝ) * z i := by fun_prop
  have hφ : Measurable fun z : ι → ℝ ↦ ‖z‖ ^ p := by fun_prop
  rw [← integral_map (f := fun z : ι → ℝ ↦ ‖z‖ ^ p) hm.aemeasurable hφ.aestronglyMeasurable,
    hW.map_sub, ← map_smul_pi_gaussianReal,
    integral_map hs.aemeasurable hφ.aestronglyMeasurable]
  simp only [norm_sqrt_mul_pow, integral_const_mul]

/-- First and second moments of the increments. -/
@[blueprint "lem:brownian-increment-covariance"
  (title := /-- Covariances of the increments -/)
  (statement := /-- The coordinates $G_i$ of the increment $W_{s+h}-W_s$ of a Brownian motion, \cref{def:adapted-brownian}, satisfy $\mathbb EG_i=0$ and $\mathbb EG_iG_j=h\delta_{ij}$, and all of them are integrable. -/)
  (proof := /-- The coordinates are independent $N(0,h)$ variables. -/)
  (latexEnv := "lemma")]
theorem integral_sub_apply [DecidableEq ι] (hW : IsAdaptedBrownian W ℱ P) (s h : ℝ≥0) (i j : ι) :
    ∫ ω, (W (s + h) ω - W s ω) i ∂P = 0 ∧
      ∫ ω, (W (s + h) ω - W s ω) i * (W (s + h) ω - W s ω) j ∂P = if i = j then (h : ℝ) else 0 := by
  have hm := hW.measurable_sub s (s + h)
  set μ : ι → Measure ℝ := fun _ ↦ gaussianReal 0 h
  have h0 (i : ι) : ∫ z : ι → ℝ, z i ∂Measure.pi μ = 0 :=
    (integral_comp_eval (μ := μ) (i := i) (f := fun x ↦ x)
      measurable_id.aestronglyMeasurable).trans integral_id_gaussianReal
  constructor
  · rw [← integral_map (f := fun z : ι → ℝ ↦ z i) hm.aemeasurable
      (measurable_pi_apply i).aestronglyMeasurable, hW.map_sub, h0]
  · have hφ : Measurable fun z : ι → ℝ ↦ z i * z j := by fun_prop
    rw [← integral_map (f := fun z : ι → ℝ ↦ z i * z j) hm.aemeasurable hφ.aestronglyMeasurable,
      hW.map_sub]
    split_ifs with hij
    · subst hij
      rw [integral_comp_eval (μ := μ) (i := i) (f := fun x ↦ x * x)
        (by fun_prop : Measurable fun x : ℝ ↦ x * x).aestronglyMeasurable]
      have := variance_id_gaussianReal (μ := 0) (v := h)
      rw [variance_eq_integral measurable_id.aemeasurable] at this
      simpa [sq] using this
    · have hind : IndepFun (fun z : ι → ℝ ↦ z i) (fun z ↦ z j) (Measure.pi μ) :=
        (iIndepFun_pi (μ := μ) (X := fun _ x ↦ x) fun _ ↦ measurable_id.aemeasurable).indepFun hij
      refine (hind.integral_mul_eq_mul_integral (measurable_pi_apply i).aestronglyMeasurable
        (measurable_pi_apply j).aestronglyMeasurable).trans ?_
      rw [h0, zero_mul]

/-- Functions of the past are uncorrelated with functions of the increments. -/
@[blueprint "lem:brownian-increment-independent"
  (title := /-- Independence of the past -/)
  (statement := /-- For a Brownian motion, \cref{def:adapted-brownian}, a real $\mathcal F_s$-measurable $Y$ and a measurable $\varphi$, $\mathbb E[Y\varphi(W_{s+h}-W_s)]=\mathbb EY\,\mathbb E\varphi(W_{s+h}-W_s)$. -/)
  (proof := /-- The two factors are independent. -/)
  (latexEnv := "lemma")]
theorem integral_mul_comp_sub (hW : IsAdaptedBrownian W ℱ P) (s h : ℝ≥0) {Y : Ω → ℝ}
    (hY : Measurable[ℱ s] Y) {φ : (ι → ℝ) → ℝ} (hφ : Measurable φ) :
    ∫ ω, Y ω * φ (W (s + h) ω - W s ω) ∂P =
      (∫ ω, Y ω ∂P) * ∫ ω, φ (W (s + h) ω - W s ω) ∂P := by
  have hind : IndepFun Y (fun ω ↦ φ (W (s + h) ω - W s ω)) P := by
    refine (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (hW.indep s h).symm ?_) hY.comap_le)
    rw [← Function.comp_def φ, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hφ.comap_le
  exact hind.integral_mul_eq_mul_integral (hY.mono (ℱ.le s) le_rfl).aestronglyMeasurable
    (hφ.comp (hW.measurable_sub s (s + h))).aestronglyMeasurable

/-- The time integral of the size of the increments. -/
@[blueprint "lem:brownian-increment-time-integral"
  (title := /-- Oscillation over a time step -/)
  (statement := /-- For a Brownian motion, \cref{def:adapted-brownian}, $\mathbb E\int_s^{s+h}\|W_u-W_s\|\,du\le h^{3/2}\,\mathbb E\|Z\|$, where $Z$ has independent $N(0,1)$ coordinates. -/)
  (proof := /-- Fubini and \cref{lem:brownian-increment-integrable,lem:brownian-increment-moments}. -/)
  (latexEnv := "lemma")]
theorem integral_intervalIntegral_le [IsProbabilityMeasure P] (hW : IsAdaptedBrownian W ℱ P)
    (s h : ℝ≥0) :
    Integrable (fun ω ↦ ∫ u in (0 : ℝ)..h, ‖W (s + u.toNNReal) ω - W s ω‖) P ∧
      ∫ ω, (∫ u in (0 : ℝ)..h, ‖W (s + u.toNNReal) ω - W s ω‖) ∂P ≤
        h * √h * ∫ z, ‖z‖ ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set m := ∫ z, ‖z‖ ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1)
  have hm : 0 ≤ m := integral_nonneg fun _ ↦ norm_nonneg _
  set g : Ω → ℝ → ℝ := fun ω u ↦ ‖W (s + u.toNNReal) ω - W s ω‖
  have hgc (ω : Ω) : Continuous (g ω) := by
    have := (hW.continuous ω).comp (continuous_const.add continuous_real_toNNReal :
      Continuous fun u : ℝ ↦ s + u.toNNReal)
    exact (this.sub continuous_const).norm
  have hgm (u : ℝ) : Measurable fun ω ↦ g ω u := (hW.measurable_sub s _).norm
  have hj' : StronglyMeasurable (Function.uncurry fun (u : ℝ) (ω : Ω) ↦ g ω u) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hgc fun u ↦
      (hgm u).stronglyMeasurable
  have hj : StronglyMeasurable (Function.uncurry g) :=
    hj'.comp_measurable (g := Prod.swap) measurable_swap
  have hgi (u : ℝ) : Integrable (fun ω ↦ g ω u) P ∧ ∫ ω, g ω u ∂P = √(u.toNNReal : ℝ) * m := by
    simpa using And.intro (hW.integrable_norm_sub_pow s u.toNNReal 1)
      (hW.integral_norm_sub_pow s u.toNNReal 1)
  have hint : Integrable (Function.uncurry g) (P.prod (volume.restrict (Ioc 0 (h : ℝ)))) := by
    refine (integrable_prod_iff' hj.aestronglyMeasurable).2 ⟨ae_of_all _ fun u ↦ (hgi u).1, ?_⟩
    have e (u : ℝ) : ∫ ω, ‖Function.uncurry g (ω, u)‖ ∂P = √(u.toNNReal : ℝ) * m := by
      simpa only [Function.uncurry, g, norm_norm] using (hgi u).2
    simp only [e]
    exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  simp only [intervalIntegral.integral_of_le h.coe_nonneg]
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [integral_integral_swap hint]
  refine (integral_congr_ae (ae_of_all _ fun u ↦ (hgi u).2)).trans_le ?_
  calc ∫ u in Ioc 0 (h : ℝ), √(u.toNNReal : ℝ) * m ≤ ∫ _u in Ioc 0 (h : ℝ), √(h : ℝ) * m := by
        refine setIntegral_mono_on
          ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self)
          (continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
          fun u hu ↦ ?_
        gcongr
        exact Real.toNNReal_le_iff_le_coe.2 hu.2
    _ = h * √h * m := by simp [mul_assoc]

end IsAdaptedBrownian

/-! ### One time step -/

section OneStep

variable {b : (ι → ℝ) → ι → ℝ} {K : ℝ≥0} {M c C : ℝ}

/-- The increments of the solution. -/
@[blueprint "lem:additive-noise-increment"
  (title := /-- Increments of the solution -/)
  (statement := /-- If $b$ and $X$ are continuous and $X_t=X_0+cW_t+\int_0^tb(X_s)\,ds$ for all $t$, then $X_{t+h}-X_t=c(W_{t+h}-W_t)+\int_0^hb(X_{t+u})\,du$. -/)
  (proof := /-- Subtract the two equations and substitute $s=t+u$. -/)
  (latexEnv := "lemma")]
theorem sub_eq_of_eq_add_integral {w x : ℝ≥0 → ι → ℝ} (hb : Continuous b) (hx : Continuous x)
    (h : ∀ t, x t = x 0 + c • w t + ∫ s in (0 : ℝ)..t, b (x s.toNNReal)) (t r : ℝ≥0) :
    x (t + r) - x t = c • (w (t + r) - w t) + ∫ u in (0 : ℝ)..r, b (x (t + u.toNNReal)) := by
  have hc : Continuous fun s : ℝ ↦ b (x s.toNNReal) := hb.comp (hx.comp continuous_real_toNNReal)
  have e : ∫ u in (0 : ℝ)..r, b (x (t + u.toNNReal)) =
      ∫ s in (t : ℝ)..(t + r), b (x s.toNNReal) := by
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := (r : ℝ))
      (fun s : ℝ ↦ b (x s.toNNReal)) (t : ℝ)
    rw [add_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le r.coe_nonneg] at hu
    simp only [Real.toNNReal_add t.coe_nonneg hu.1, Real.toNNReal_coe]
  rw [e, h (t + r), h t, NNReal.coe_add, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t (t + r)), smul_sub]
  abel

/-- The expansion along one path. -/
@[blueprint "lem:one-step-pathwise"
  (title := /-- One time step, path by path -/)
  (statement := /-- Let $f$ have the uniform Taylor expansion $(f_1,f_2)$ with constant $C$, \cref{def:taylor-bound}, let $\|\beta\|\le M$, $\|I\|\le Mh$ and $S\in\mathbb R$. Then $f(x+cG+I)-f(x)-h(f_1(x)\beta+\frac{c^2}2S)$ equals $cf_1(x)G+\frac{c^2}2(f_2(x)(G,G)-hS)$ up to an error of at most $C\big(\|I-h\beta\|+|c|\|G\|Mh+M^2h^2+4|c|^3\|G\|^3+4M^3h^3\big)$. -/)
  (proof := /-- Expand $f_1(x)(cG+I)$ and $f_2(x)(cG+I,cG+I)$, and use $(u+v)^3\le4(u^3+v^3)$. -/)
  (latexEnv := "lemma")]
private theorem abs_sub_expansion_le {f : (ι → ℝ) → ℝ} {f₁ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] ℝ}
    {f₂ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ} (hf : HasTaylorBound f f₁ f₂ C) (hM : 0 ≤ M)
    {h : ℝ} (hh : 0 ≤ h) (x G : ι → ℝ) {I β : ι → ℝ} (hI : ‖I‖ ≤ M * h) (S : ℝ) :
    |f (x + (c • G + I)) - f x - h * (f₁ x β + c ^ 2 / 2 * S) -
      (c * f₁ x G + c ^ 2 / 2 * (f₂ x G G - h * S))| ≤
      C * (‖I - h • β‖ + |c| * ‖G‖ * (M * h) + (M * h) ^ 2 +
        4 * (|c| ^ 3 * ‖G‖ ^ 3 + (M * h) ^ 3)) := by
  have hC := hf.nonneg
  have hMh : 0 ≤ M * h := by positivity
  have r₀ := hf.remainder x (c • G + I)
  have r₁ : |f₁ x I - h * f₁ x β| ≤ C * ‖I - h • β‖ := by
    simpa using hf.abs_le₁ x (I - h • β)
  have r₂ : |c * f₂ x G I| ≤ C * (|c| * ‖G‖ * (M * h)) := by
    rw [abs_mul]
    calc |c| * |f₂ x G I| ≤ |c| * (C * ‖G‖ * (M * h)) := by
          gcongr; exact (hf.abs_le₂ _ _ _).trans (by gcongr)
      _ = _ := by ring
  have r₃ : |c * f₂ x I G| ≤ C * (|c| * ‖G‖ * (M * h)) := by
    rw [abs_mul]
    calc |c| * |f₂ x I G| ≤ |c| * (C * (M * h) * ‖G‖) := by
          gcongr; exact (hf.abs_le₂ _ _ _).trans (by gcongr)
      _ = _ := by ring
  have r₄ : |f₂ x I I| ≤ C * (M * h) ^ 2 :=
    (hf.abs_le₂ _ _ _).trans (by
      calc C * ‖I‖ * ‖I‖ ≤ C * (M * h) * (M * h) := by gcongr
        _ = _ := by ring)
  have r₅ : C * ‖c • G + I‖ ^ 3 ≤ C * (4 * (|c| ^ 3 * ‖G‖ ^ 3 + (M * h) ^ 3)) := by
    gcongr
    calc ‖c • G + I‖ ^ 3 ≤ (|c| * ‖G‖ + M * h) ^ 3 := by
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
      _ ≤ 2 ^ (3 - 1) * ((|c| * ‖G‖) ^ 3 + (M * h) ^ 3) :=
          add_pow_le (by positivity) hMh 3
      _ = _ := by rw [mul_pow]; norm_num
  have p₂ : 0 ≤ C * (M * h) ^ 2 := by positivity
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at r₀
  rw [abs_le] at *
  constructor <;> nlinarith [r₀.1, r₀.2, r₁.1, r₁.2, r₂.1, r₂.2, r₃.1, r₃.2, r₄.1, r₄.2]

variable [DecidableEq ι]

/-- The generator of a bounded diffusion is bounded and continuous. Supporting lemma. -/
@[blueprint "lem:additive-generator-integrable"
  (title := /-- The generator is bounded -/)
  (statement := /-- Let $b$ be continuous and bounded, and let $f$ have a uniform Taylor expansion, \cref{def:taylor-bound}. Then the function $L$ of \cref{def:additive-generator} is bounded and continuous, so $L(Z)$ is integrable for every random vector $Z$. -/)
  (proof := /-- Clear from the definitions. -/)
  (latexEnv := "lemma")]
theorem integrable_additiveGenerator [IsFiniteMeasure P] (hb : Continuous b)
    (hM : ∀ y, ‖b y‖ ≤ M) {f : (ι → ℝ) → ℝ} {f₁ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] ℝ}
    {f₂ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ} (hf : HasTaylorBound f f₁ f₂ C) {Z : Ω → ι → ℝ}
    (hZ : Measurable Z) : Integrable (fun ω ↦ additiveGenerator b c f₁ f₂ (Z ω)) P := by
  have hC := hf.nonneg
  have e (y : ι → ℝ) : f₁ y (b y) = ∑ i, b y i * f₁ y (Pi.single i 1) := by
    conv_lhs => rw [show b y = ∑ i, b y i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hcont : Continuous fun y ↦ additiveGenerator b c f₁ f₂ y := by
    simp only [additiveGenerator, e]
    exact (continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp hb).mul
      (hf.continuous₁ _)).add (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        hf.continuous₂ _ _))
  refine .of_bound (hcont.measurable.comp hZ).aestronglyMeasurable
    (C * M + c ^ 2 / 2 * ∑ _i : ι, C) (ae_of_all _ fun ω ↦ ?_)
  rw [additiveGenerator, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ((hf.abs_le₁ _ _).trans (by gcongr; exact hM _)) ?_)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c ^ 2 / 2)]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ (hf.abs_le₂ _ _ _).trans_eq ?_)
  rw [Pi.norm_single, norm_one, mul_one, mul_one]

omit [DecidableEq ι] in
/-- A bounded function of the past times a function of the increment. -/
@[blueprint "lem:past-times-increment"
  (title := /-- The past and the increment on an event -/)
  (statement := /-- Let $G=W_{t+h}-W_t$ for a Brownian motion, \cref{def:adapted-brownian}, let $Y$ be an $\mathcal F_t$-measurable vector, $A\in\mathcal F_t$, let $q$ be bounded and continuous and $\varphi(G)$ integrable. Then $\mathbb E[q(Y)\varphi(G);A]=\mathbb E[q(Y);A]\,\mathbb E\varphi(G)$. -/)
  (proof := /-- \cref{lem:brownian-increment-independent} for $\mathbf 1_Aq(Y)$. -/)
  (latexEnv := "lemma")]
private theorem setIntegral_mul_comp_sub (hW : IsAdaptedBrownian W ℱ P) (t h : ℝ≥0)
    {Y : Ω → ι → ℝ} (hY : Measurable[ℱ t] Y) {A : Set Ω} (hA : MeasurableSet[ℱ t] A)
    {q : (ι → ℝ) → ℝ} (hq : Continuous q) {B : ℝ} (hB : ∀ y, |q y| ≤ B) {φ : (ι → ℝ) → ℝ}
    (hφ : Measurable φ) (hi : Integrable (fun ω ↦ φ (W (t + h) ω - W t ω)) P) :
    Integrable (fun ω ↦ q (Y ω) * φ (W (t + h) ω - W t ω)) P ∧
      ∫ ω in A, q (Y ω) * φ (W (t + h) ω - W t ω) ∂P =
        (∫ ω in A, q (Y ω) ∂P) * ∫ ω, φ (W (t + h) ω - W t ω) ∂P := by
  have hY' : Measurable Y := hY.mono (ℱ.le t) le_rfl
  refine ⟨hi.bdd_mul (hq.measurable.comp hY').aestronglyMeasurable (ae_of_all _ fun ω ↦ hB _), ?_⟩
  have h0 := hW.integral_mul_comp_sub t h (Y := A.indicator fun ω ↦ q (Y ω))
    ((hq.measurable.comp hY).indicator hA) hφ
  rw [← integral_indicator (ℱ.le t _ hA), ← integral_indicator (ℱ.le t _ hA)]
  exact (integral_congr_ae (ae_of_all _ fun ω ↦ by simp [indicator])).trans h0

omit [DecidableEq ι] in
/-- The first order term has mean zero. -/
@[blueprint "lem:one-step-first-order"
  (title := /-- The first order term has mean zero -/)
  (statement := /-- Let $G=W_{t+h}-W_t$ for a Brownian motion, \cref{def:adapted-brownian}, let $f$ have the uniform Taylor expansion $(f_1,f_2)$, \cref{def:taylor-bound}, let $Y$ be an $\mathcal F_t$-measurable vector and $A\in\mathcal F_t$. Then $f_1(Y)G$ is integrable, with integral $0$ over $A$. -/)
  (proof := /-- Write $G=\sum_iG_ie_i$, factor out the coefficients by \cref{lem:past-times-increment} and use $\mathbb EG_i=0$, \cref{lem:brownian-increment-covariance}. The variables $G_i$ are integrable by \cref{lem:brownian-increment-integrable}. -/)
  (latexEnv := "lemma")]
private theorem setIntegral_first_order_eq_zero (hW : IsAdaptedBrownian W ℱ P)
    {f : (ι → ℝ) → ℝ} {f₁ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] ℝ}
    {f₂ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ} (hf : HasTaylorBound f f₁ f₂ C) (t h : ℝ≥0)
    {Y : Ω → ι → ℝ} (hY : Measurable[ℱ t] Y) {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    Integrable (fun ω ↦ f₁ (Y ω) (W (t + h) ω - W t ω)) P ∧
      ∫ ω in A, f₁ (Y ω) (W (t + h) ω - W t ω) ∂P = 0 := by
  classical
  have hGm := hW.measurable_sub t (t + h)
  have n1 := hW.integrable_norm_sub_pow t h 1
  simp only [pow_one] at n1
  have hGi (i : ι) : Integrable (fun ω ↦ (W (t + h) ω - W t ω) i) P :=
    n1.mono' ((measurable_pi_apply i).comp hGm).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ norm_le_pi_norm (W (t + h) ω - W t ω) i)
  have key (i : ι) := setIntegral_mul_comp_sub hW t h hY hA (hf.continuous₁ (Pi.single i 1))
    (fun y ↦ hf.abs_le₁ y _) (measurable_pi_apply i) (hGi i)
  have e (y z : ι → ℝ) : f₁ y z = ∑ i, f₁ y (Pi.single i 1) * z i := by
    conv_lhs => rw [show z = ∑ i, z i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  simp only [fun ω ↦ e (Y ω) (W (t + h) ω - W t ω)]
  refine ⟨integrable_finsetSum _ fun i _ ↦ (key i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ (key i).1.integrableOn]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [(key i).2, (hW.integral_sub_apply t h i i).1, mul_zero]

/-- The mean of the second order term. -/
@[blueprint "lem:one-step-second-order"
  (title := /-- The mean of the second order term -/)
  (statement := /-- Let $G=W_{t+h}-W_t$ for a Brownian motion, \cref{def:adapted-brownian}, let $f$ have the uniform Taylor expansion $(f_1,f_2)$, \cref{def:taylor-bound}, let $Y$ be an $\mathcal F_t$-measurable vector and $A\in\mathcal F_t$. Then $f_2(Y)(G,G)$ is integrable, and its integral over $A$ is $h\,\mathbb E[\sum_if_2(Y)(e_i,e_i);A]$. -/)
  (proof := /-- Write $G=\sum_iG_ie_i$, factor out the coefficients by \cref{lem:past-times-increment} and use $\mathbb EG_iG_j=h\delta_{ij}$, \cref{lem:brownian-increment-covariance}. The variables $G_iG_j$ are integrable by \cref{lem:brownian-increment-integrable}. -/)
  (latexEnv := "lemma")]
private theorem setIntegral_second_order_eq [IsProbabilityMeasure P]
    (hW : IsAdaptedBrownian W ℱ P) {f : (ι → ℝ) → ℝ} {f₁ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] ℝ}
    {f₂ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ} (hf : HasTaylorBound f f₁ f₂ C) (t h : ℝ≥0)
    {Y : Ω → ι → ℝ} (hY : Measurable[ℱ t] Y) {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    Integrable (fun ω ↦ f₂ (Y ω) (W (t + h) ω - W t ω) (W (t + h) ω - W t ω)) P ∧
      Integrable (fun ω ↦ h * ∑ i, f₂ (Y ω) (Pi.single i 1) (Pi.single i 1)) P ∧
      ∫ ω in A, f₂ (Y ω) (W (t + h) ω - W t ω) (W (t + h) ω - W t ω) ∂P =
        ∫ ω in A, h * ∑ i, f₂ (Y ω) (Pi.single i 1) (Pi.single i 1) ∂P := by
  have hGm := hW.measurable_sub t (t + h)
  have n2 := hW.integrable_norm_sub_pow t h 2
  have hGij (i j : ι) :
      Integrable (fun ω ↦ (W (t + h) ω - W t ω) i * (W (t + h) ω - W t ω) j) P :=
    n2.mono' (((measurable_pi_apply i).comp hGm).mul
      ((measurable_pi_apply j).comp hGm)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [norm_mul, sq]
        exact mul_le_mul (norm_le_pi_norm _ i) (norm_le_pi_norm _ j) (norm_nonneg _)
          (norm_nonneg _))
  have key (i j : ι) := setIntegral_mul_comp_sub hW t h hY hA
    (hf.continuous₂ (Pi.single i 1) (Pi.single j 1)) (fun y ↦ hf.abs_le₂ y _ _)
    (φ := fun z ↦ z i * z j) (by fun_prop) (hGij i j)
  have hS (i : ι) : Integrable (fun ω ↦ f₂ (Y ω) (Pi.single i 1) (Pi.single i 1)) P :=
    .of_bound ((hf.continuous₂ _ _).measurable.comp
      (hY.mono (ℱ.le t) le_rfl)).aestronglyMeasurable _ (ae_of_all _ fun ω ↦ hf.abs_le₂ _ _ _)
  have e (y z : ι → ℝ) :
      f₂ y z z = ∑ i, ∑ j, f₂ y (Pi.single i 1) (Pi.single j 1) * (z i * z j) := by
    conv_lhs => rw [show z = ∑ i, z i • Pi.single i (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [fun ω ↦ e (Y ω) (W (t + h) ω - W t ω)]
  have hs (i : ι) : Integrable (fun ω ↦ ∑ j, f₂ (Y ω) (Pi.single i 1) (Pi.single j 1) *
      ((W (t + h) ω - W t ω) i * (W (t + h) ω - W t ω) j)) P :=
    integrable_finsetSum _ fun j _ ↦ (key i j).1
  refine ⟨integrable_finsetSum _ fun i _ ↦ hs i,
    (integrable_finsetSum _ fun i _ ↦ hS i).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ (hs i).integrableOn, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ (hS i).integrableOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (key i j).1.integrableOn]
  simp only [(key i _).2, (hW.integral_sub_apply t h i _).2]
  simp [mul_comm]

/-- The terms of order `√h` and the fluctuation of the second order terms have mean zero. -/
@[blueprint "lem:one-step-mean-zero"
  (title := /-- The leading fluctuations have mean zero -/)
  (statement := /-- In the situation of \cref{lem:one-step-first-order}, $cf_1(Y)G+\frac{c^2}2(f_2(Y)(G,G)-h\sum_if_2(Y)(e_i,e_i))$ is integrable, with integral $0$ over $A$. -/)
  (proof := /-- \cref{lem:one-step-first-order,lem:one-step-second-order}. -/)
  (latexEnv := "lemma")]
private theorem setIntegral_fluctuation_eq_zero [IsProbabilityMeasure P]
    (hW : IsAdaptedBrownian W ℱ P) {f : (ι → ℝ) → ℝ} {f₁ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] ℝ}
    {f₂ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ} (hf : HasTaylorBound f f₁ f₂ C) (t h : ℝ≥0)
    {Y : Ω → ι → ℝ} (hY : Measurable[ℱ t] Y) {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    Integrable (fun ω ↦ c * f₁ (Y ω) (W (t + h) ω - W t ω) + c ^ 2 / 2 *
      (f₂ (Y ω) (W (t + h) ω - W t ω) (W (t + h) ω - W t ω) -
        h * ∑ i, f₂ (Y ω) (Pi.single i 1) (Pi.single i 1))) P ∧
    ∫ ω in A, (c * f₁ (Y ω) (W (t + h) ω - W t ω) + c ^ 2 / 2 *
      (f₂ (Y ω) (W (t + h) ω - W t ω) (W (t + h) ω - W t ω) -
        h * ∑ i, f₂ (Y ω) (Pi.single i 1) (Pi.single i 1))) ∂P = 0 := by
  obtain ⟨i₁, z₁⟩ := setIntegral_first_order_eq_zero hW hf t h hY hA
  obtain ⟨i₂, i₃, z₂⟩ := setIntegral_second_order_eq hW hf t h hY hA
  have i₄ : Integrable (fun ω ↦ f₂ (Y ω) (W (t + h) ω - W t ω) (W (t + h) ω - W t ω) -
    h * ∑ i, f₂ (Y ω) (Pi.single i 1) (Pi.single i 1)) P := i₂.sub i₃
  refine ⟨(i₁.const_mul c).add (i₄.const_mul _), ?_⟩
  rw [integral_add (i₁.const_mul c).integrableOn (i₄.const_mul _).integrableOn,
    integral_const_mul, integral_const_mul, integral_sub i₂.integrableOn i₃.integrableOn, z₁, z₂]
  simp

omit [DecidableEq ι] in
/-- The change of the drift during one time step. -/
@[blueprint "lem:one-step-drift"
  (title := /-- The change of the drift -/)
  (statement := /-- Let $b$ be $K$-Lipschitz with $\|b\|\le M$, let $x,w$ be continuous with $x_t=x_0+cw_t+\int_0^tb(x_s)\,ds$, and $I=\int_0^hb(x_{t+u})\,du$. Then $\|I\|\le Mh$ and $\|I-hb(x_t)\|\le K\big(|c|\int_0^h\|w_{t+u}-w_t\|\,du+Mh^2\big)$. -/)
  (proof := /-- $\|b(x_{t+u})-b(x_t)\|\le K\|x_{t+u}-x_t\|\le K(|c|\|w_{t+u}-w_t\|+Mh)$ by \cref{lem:additive-noise-increment}. Integrate over $u$. -/)
  (latexEnv := "lemma")]
private theorem norm_integral_drift_sub_le {w x : ℝ≥0 → ι → ℝ} (hb : LipschitzWith K b)
    (hM : ∀ x, ‖b x‖ ≤ M) (hw : Continuous w) (hx : Continuous x)
    (h : ∀ t, x t = x 0 + c • w t + ∫ s in (0 : ℝ)..t, b (x s.toNNReal)) (t r : ℝ≥0) :
    ‖∫ u in (0 : ℝ)..r, b (x (t + u.toNNReal))‖ ≤ M * r ∧
      ‖(∫ u in (0 : ℝ)..r, b (x (t + u.toNNReal))) - (r : ℝ) • b (x t)‖ ≤
        K * (|c| * (∫ u in (0 : ℝ)..r, ‖w (t + u.toNNReal) - w t‖) + M * r * r) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hIb (r : ℝ≥0) : ‖∫ u in (0 : ℝ)..r, b (x (t + u.toNNReal))‖ ≤ M * r := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (r : ℝ))
      fun u _ ↦ hM (x (t + u.toNNReal))
  have hshift : Continuous fun u : ℝ ↦ t + u.toNNReal :=
    continuous_const.add continuous_real_toNNReal
  have hi : IntervalIntegrable (fun u : ℝ ↦ b (x (t + u.toNNReal))) volume 0 r :=
    (hb.continuous.comp (hx.comp hshift)).intervalIntegrable _ _
  have hWc : Continuous fun u : ℝ ↦ ‖w (t + u.toNNReal) - w t‖ :=
    ((hw.comp hshift).sub continuous_const).norm
  have hgi : IntervalIntegrable
      (fun u : ℝ ↦ K * (|c| * ‖w (t + u.toNNReal) - w t‖ + M * r)) volume 0 r :=
    (((hWc.const_mul _).add continuous_const).const_mul _).intervalIntegrable _ _
  have e : (∫ u in (0 : ℝ)..r, b (x (t + u.toNNReal))) - (r : ℝ) • b (x t) =
      ∫ u in (0 : ℝ)..r, (b (x (t + u.toNNReal)) - b (x t)) := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero]
  refine ⟨hIb r, ?_⟩
  rw [e]
  refine (intervalIntegral.norm_integral_le_of_norm_le r.coe_nonneg
    (ae_of_all _ fun u hu ↦ ?_) hgi).trans (le_of_eq ?_)
  · refine (hb.norm_sub_le _ _).trans ?_
    gcongr
    rw [sub_eq_of_eq_add_integral hb.continuous hx h t u.toNNReal]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    gcongr
    refine (hIb _).trans ?_
    gcongr
    exact Real.toNNReal_le_iff_le_coe.2 hu.2
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((hWc.const_mul _).intervalIntegrable _ _) (by simp), intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring

omit [Fintype ι] [DecidableEq ι] in
/-- The expected size of the error terms of one time step. -/
@[blueprint "lem:one-step-error"
  (title := /-- The size of the error terms -/)
  (statement := /-- Let $0\le h\le1$, and let $j,g$ be random variables with $\mathbb Ej\le h^{3/2}m_1$, $\mathbb Eg=h^{1/2}m_1$ and $\mathbb Eg^3=h^{3/2}m_3$. For constants $K,M,m_1,m_3\ge0$ the expectation of $K(|c|j+Mh^2)+|c|gMh+M^2h^2+4(|c|^3g^3+M^3h^3)$ is at most $\big(K(|c|m_1+M)+|c|m_1M+M^2+4(|c|^3m_3+M^3)\big)h^{3/2}$. -/)
  (proof := /-- Take the expectation term by term and use $h^3\le h^2\le h^{3/2}$. -/)
  (latexEnv := "lemma")]
private theorem integral_error_le [IsProbabilityMeasure P] (hM : 0 ≤ M) {m₁ m₃ : ℝ}
    {h : ℝ≥0} (h1 : h ≤ 1) {j g : Ω → ℝ} (hj : Integrable j P) (hj' : ∫ ω, j ω ∂P ≤ h * √h * m₁)
    (hg : Integrable g P) (hg' : ∫ ω, g ω ∂P = √h * m₁) (hg₃ : Integrable (fun ω ↦ g ω ^ 3) P)
    (hg₃' : ∫ ω, g ω ^ 3 ∂P = √h ^ 3 * m₃) :
    Integrable (fun ω ↦ K * (|c| * j ω + M * h * h) + |c| * g ω * (M * h) + (M * h) ^ 2 +
      4 * (|c| ^ 3 * g ω ^ 3 + (M * h) ^ 3)) P ∧
    ∫ ω, (K * (|c| * j ω + M * h * h) + |c| * g ω * (M * h) + (M * h) ^ 2 +
      4 * (|c| ^ 3 * g ω ^ 3 + (M * h) ^ 3)) ∂P ≤
      (K * (|c| * m₁ + M) + |c| * m₁ * M + M ^ 2 + 4 * (|c| ^ 3 * m₃ + M ^ 3)) * (h * √h) := by
  have k₀ : Integrable (fun ω ↦ |c| * j ω + M * h * h) P :=
    (hj.const_mul _).add (integrable_const _)
  have k₁ : Integrable (fun ω ↦ K * (|c| * j ω + M * h * h)) P := k₀.const_mul _
  have k₂ : Integrable (fun ω ↦ |c| * g ω * (M * h)) P := (hg.const_mul _).mul_const _
  have k₃ : Integrable (fun ω ↦ |c| ^ 3 * g ω ^ 3 + (M * h) ^ 3) P :=
    (hg₃.const_mul _).add (integrable_const _)
  have k₁₂ : Integrable (fun ω ↦ K * (|c| * j ω + M * h * h) + |c| * g ω * (M * h)) P :=
    k₁.add k₂
  have k₄ : Integrable (fun ω ↦ K * (|c| * j ω + M * h * h) + |c| * g ω * (M * h) +
    (M * h) ^ 2) P := k₁₂.add (integrable_const _)
  refine ⟨k₄.add (k₃.const_mul _), ?_⟩
  have e₁ : ∫ ω, (|c| * j ω + M * h * h) ∂P = |c| * ∫ ω, j ω ∂P + M * h * h := by
    rw [integral_add (hj.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  have e₂ : ∫ ω, |c| * g ω * (M * h) ∂P = |c| * (√h * m₁) * (M * h) := by
    rw [integral_mul_const, integral_const_mul, hg']
  have e₃ : ∫ ω, (|c| ^ 3 * g ω ^ 3 + (M * h) ^ 3) ∂P = |c| ^ 3 * (√h ^ 3 * m₃) + (M * h) ^ 3 := by
    rw [integral_add (hg₃.const_mul _) (integrable_const _), integral_const_mul, hg₃',
      integral_const, probReal_univ, one_smul]
  rw [integral_add k₄ (k₃.const_mul _), integral_add k₁₂ (integrable_const _),
    integral_add k₁ k₂, integral_const_mul, e₁, e₂, integral_const_mul, e₃, integral_const,
    probReal_univ, one_smul]
  have hh : (h : ℝ) ≤ √h := Real.le_sqrt_of_sq_le (by
    nlinarith [h.coe_nonneg, NNReal.coe_le_one.2 h1])
  have hh' : (h : ℝ) ≤ 1 := h1
  have hs : √(h : ℝ) ^ 3 = h * √h := by rw [pow_succ, Real.sq_sqrt h.coe_nonneg]
  have b₁ : M * h * h ≤ M * (h * √h) := by rw [mul_assoc]; gcongr
  have b₂ : (M * h) ^ 2 ≤ M ^ 2 * (h * √h) := by rw [mul_pow, sq (h : ℝ)]; gcongr
  have b₀ : (h : ℝ) ^ 3 ≤ h * √h := by
    calc (h : ℝ) ^ 3 = h * h * h := by ring
      _ ≤ h * h * 1 := by gcongr
      _ ≤ h * √h := by rw [mul_one]; gcongr
  have b₃ : (M * h) ^ 3 ≤ M ^ 3 * (h * √h) := by rw [mul_pow]; gcongr
  calc _ ≤ K * (|c| * (h * √h * m₁) + M * (h * √h)) + |c| * (√h * m₁) * (M * h) +
        M ^ 2 * (h * √h) + 4 * (|c| ^ 3 * (h * √h * m₃) + M ^ 3 * (h * √h)) := by
        rw [hs]; gcongr
    _ = _ := by ring

/-- The expansion of `f` along one time step of a path. -/
@[blueprint "lem:one-step-path"
  (title := /-- One time step of a path -/)
  (statement := /-- Let $b$ be $K$-Lipschitz with $\|b\|\le M$, let $x,w$ be continuous with $x_t=x_0+cw_t+\int_0^tb(x_s)\,ds$, and let $f$ have the uniform Taylor expansion $(f_1,f_2)$ with constant $C$, \cref{def:taylor-bound}. Put $G=w_{t+h}-w_t$, $j=\int_0^h\|w_{t+u}-w_t\|\,du$ and let $L$ be the generator, \cref{def:additive-generator}. Then $f(x_{t+h})-f(x_t)-hL(x_t)$ differs from $cf_1(x_t)G+\frac{c^2}2(f_2(x_t)(G,G)-h\sum_if_2(x_t)(e_i,e_i))$ by at most $C\big(K(|c|j+Mh^2)+|c|\|G\|Mh+M^2h^2+4(|c|^3\|G\|^3+M^3h^3)\big)$. -/)
  (proof := /-- By \cref{lem:additive-noise-increment}, $x_{t+h}-x_t=cG+I$ with $I=\int_0^hb(x_{t+u})\,du$. Use \cref{lem:one-step-pathwise,lem:one-step-drift}. -/)
  (latexEnv := "lemma")]
private theorem abs_sub_generator_sub_le {w x : ℝ≥0 → ι → ℝ} (hb : LipschitzWith K b)
    (hM : ∀ x, ‖b x‖ ≤ M) (hw : Continuous w) (hxc : Continuous x)
    (hx : ∀ t, x t = x 0 + c • w t + ∫ s in (0 : ℝ)..t, b (x s.toNNReal)) {f : (ι → ℝ) → ℝ}
    {f₁ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] ℝ} {f₂ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ}
    (hf : HasTaylorBound f f₁ f₂ C) (t h : ℝ≥0) :
    |f (x (t + h)) - f (x t) - h * additiveGenerator b c f₁ f₂ (x t) -
      (c * f₁ (x t) (w (t + h) - w t) + c ^ 2 / 2 * (f₂ (x t) (w (t + h) - w t) (w (t + h) - w t) -
        h * ∑ i, f₂ (x t) (Pi.single i 1) (Pi.single i 1)))| ≤
      C * (K * (|c| * (∫ u in (0 : ℝ)..h, ‖w (t + u.toNNReal) - w t‖) + M * h * h) +
        |c| * ‖w (t + h) - w t‖ * (M * h) + (M * h) ^ 2 +
          4 * (|c| ^ 3 * ‖w (t + h) - w t‖ ^ 3 + (M * h) ^ 3)) := by
  have hC := hf.nonneg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨hI, hJ⟩ := norm_integral_drift_sub_le hb hM hw hxc hx t h
  have e : x (t + h) = x t + (c • (w (t + h) - w t) +
      ∫ u in (0 : ℝ)..h, b (x (t + u.toNNReal))) := by
    rw [← sub_eq_of_eq_add_integral hb.continuous hxc hx t h]; abel
  rw [e]
  refine (abs_sub_expansion_le hf hM0 h.coe_nonneg (x t) _ (β := b (x t)) hI _).trans ?_
  gcongr

omit [Fintype ι] [DecidableEq ι] in
/-- Integration of an expansion whose middle term has mean zero. -/
@[blueprint "lem:integrate-expansion"
  (title := /-- Integration of an expansion -/)
  (statement := /-- Let $L,F,R$ be integrable, let $\Delta$ be measurable and $|\Delta-L-F|\le R$. Then $\Delta$ is integrable, and $|\mathbb E[\Delta;A]-\mathbb E[L;A]|\le\mathbb ER$ for every set $A$ with $\mathbb E[F;A]=0$. -/)
  (proof := /-- $\mathbb E[\Delta;A]-\mathbb E[L;A]=\mathbb E[\Delta-L-F;A]$. -/)
  (latexEnv := "lemma")]
private theorem integrable_and_abs_setIntegral_sub_le {Δ L F R : Ω → ℝ}
    (hΔ : AEStronglyMeasurable Δ P) (hL : Integrable L P) (hF : Integrable F P)
    (hR : Integrable R P) (h : ∀ ω, |Δ ω - L ω - F ω| ≤ R ω) :
    Integrable Δ P ∧ ∀ A, ∫ ω in A, F ω ∂P = 0 →
      |∫ ω in A, Δ ω ∂P - ∫ ω in A, L ω ∂P| ≤ ∫ ω, R ω ∂P := by
  have hD₀ : Integrable (fun ω ↦ Δ ω - L ω - F ω) P :=
    hR.mono' ((hΔ.sub hL.aestronglyMeasurable).sub hF.aestronglyMeasurable) (ae_of_all _ h)
  have hD : Integrable Δ P :=
    ((hD₀.add hF).add hL).congr (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply]; ring)
  have hD₁ : Integrable (fun ω ↦ Δ ω - L ω) P := hD.sub hL
  refine ⟨hD, fun A hA ↦ ?_⟩
  have e : ∫ ω in A, Δ ω ∂P - ∫ ω in A, L ω ∂P = ∫ ω in A, (Δ ω - L ω - F ω) ∂P := by
    rw [integral_sub hD₁.integrableOn hF.integrableOn,
      integral_sub hD.integrableOn hL.integrableOn, hA, sub_zero]
  rw [e, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hR.integrableOn (ae_of_all _ h)).trans
    (setIntegral_le_integral hR (ae_of_all _ fun ω ↦ (abs_nonneg _).trans (h ω)))

/-- **One time step of a diffusion with additive noise.** Let `b` be bounded by `M` and Lipschitz,
and let `X` be adapted with continuous paths and `X t = X 0 + c W t + ∫₀ᵗ b (X s) ds`. If `f` has a
uniform Taylor expansion with constant `C`, then on every event `A` of the past the expected
increment of `f (X t)` over a time step `h ≤ 1` is `h` times the expected value of the generator, up
to an error `D h ^ (3 / 2)`. The constant `D` depends only on the number of coordinates and on `b`,
`c`, `C`. -/
@[blueprint "thm:additive-noise-one-step"
  (title := /-- One time step of a diffusion with additive noise -/)
  (statement := /-- Let $b:\mathbb R^N\to\mathbb R^N$ be bounded and Lipschitz and let $c,C\in\mathbb R$. There is a constant $D$ with the following property. Let $W$ be a Brownian motion for $(\mathcal F_t)$, \cref{def:adapted-brownian}, and $X$ an adapted process with continuous paths and $X_t=X_0+cW_t+\int_0^tb(X_s)\,ds$. Let $f$ have the uniform Taylor expansion $(f_1,f_2)$ with constant $C$, \cref{def:taylor-bound}. Then for $t\ge0$, $0\le h\le1$ and $A\in\mathcal F_t$, $\big|\mathbb E\mathbf 1_A(f(X_{t+h})-f(X_t))-h\,\mathbb E\mathbf 1_AL(X_t)\big|\le Dh^{3/2}$ with the generator $L=f_1b+\frac{c^2}2\sum_if_2(e_i,e_i)$, \cref{def:additive-generator}. -/)
  (proof := /-- Take expectations in \cref{lem:one-step-path} by \cref{lem:integrate-expansion}. The generator is integrable by \cref{lem:additive-generator-integrable}, and the main fluctuations vanish by \cref{lem:one-step-mean-zero}. The error terms are estimated by \cref{lem:brownian-increment-time-integral,lem:brownian-increment-integrable,lem:brownian-increment-moments,lem:one-step-error}. -/)
  (latexEnv := "theorem")]
theorem exists_abs_setIntegral_sub_le (hb : LipschitzWith K b) (hM : ∀ x, ‖b x‖ ≤ M) (c C : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ : Filtration ℝ≥0 mΩ} {W X : ℝ≥0 → Ω → ι → ℝ}, IsAdaptedBrownian W ℱ P →
      (∀ ω, Continuous (X · ω)) → (∀ t, Measurable[ℱ t] (X t)) →
      (∀ ω t, X t ω = X 0 ω + c • W t ω + ∫ s in (0 : ℝ)..t, b (X s.toNNReal ω)) →
      ∀ {f : (ι → ℝ) → ℝ} {f₁ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] ℝ}
        {f₂ : (ι → ℝ) → (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ}, HasTaylorBound f f₁ f₂ C →
      ∀ (t h : ℝ≥0), h ≤ 1 → Integrable (fun ω ↦ f (X (t + h) ω) - f (X t ω)) P ∧
        ∀ A, MeasurableSet[ℱ t] A →
          |∫ ω in A, (f (X (t + h) ω) - f (X t ω)) ∂P -
            h * ∫ ω in A, additiveGenerator b c f₁ f₂ (X t ω) ∂P| ≤ D * (h * √h) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  set m₁ := ∫ z, ‖z‖ ∂γ
  set m₃ := ∫ z, ‖z‖ ^ 3 ∂γ
  have hm₁ : 0 ≤ m₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hm₃ : 0 ≤ m₃ := integral_nonneg fun _ ↦ by positivity
  refine ⟨|C| * (K * (|c| * m₁ + M) + |c| * m₁ * M + M ^ 2 + 4 * (|c| ^ 3 * m₃ + M ^ 3)),
    by positivity, ?_⟩
  intro Ω mΩ P _ ℱ W X hW hXc hXm hX f f₁ f₂ hf t h h1
  have hC := hf.nonneg
  -- the error terms
  obtain ⟨hj, hj'⟩ := hW.integral_intervalIntegral_le t h
  have n₁ := hW.integrable_norm_sub_pow t h 1
  have n₁' := hW.integral_norm_sub_pow t h 1
  have n₃ := hW.integrable_norm_sub_pow t h 3
  have n₃' := hW.integral_norm_sub_pow t h 3
  simp only [pow_one] at n₁ n₁'
  obtain ⟨hR, hR'⟩ := integral_error_le (K := K) (c := c) hM0 h1 hj hj' n₁ n₁' n₃ n₃'
  -- the expansion
  have hfm (s : ℝ≥0) : Measurable fun ω ↦ f (X s ω) :=
    hf.continuous.measurable.comp ((hXm s).mono (ℱ.le s) le_rfl)
  obtain ⟨hD, hA⟩ := integrable_and_abs_setIntegral_sub_le
    ((hfm (t + h)).sub (hfm t)).aestronglyMeasurable
    ((integrable_additiveGenerator hb.continuous hM hf
      ((hXm t).mono (ℱ.le t) le_rfl)).const_mul (h : ℝ))
    (setIntegral_fluctuation_eq_zero (c := c) hW hf t h (hXm t) MeasurableSet.univ).1
    (hR.const_mul C)
    fun ω ↦ abs_sub_generator_sub_le hb hM (hW.continuous ω) (hXc ω) (hX ω) hf t h
  refine ⟨hD, fun A hAm ↦ ?_⟩
  have := hA A (setIntegral_fluctuation_eq_zero hW hf t h (hXm t) hAm).2
  rw [integral_const_mul, integral_const_mul] at this
  rw [abs_of_nonneg hC, mul_assoc]
  exact this.trans (mul_le_mul_of_nonneg_left hR' hC)

end OneStep

end ProbabilityTheory

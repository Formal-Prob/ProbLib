/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Integral.Prod
public import ProbLib.Analysis.L2Norm

import Architect

/-!
# Integral operators with a square integrable kernel function

A kernel function `k : X → X → ℝ` acts on functions in two ways, which this file relates.

* `integralTransform μ k u x = ∫ y, k x y • u y ∂μ` is defined at every point `x`.
* `integralOperator 𝕜 μ k` is the continuous linear map of `L²(μ; 𝕜)` that it induces.

If the rows of `k` are bounded in `L²` (`HasL2Rows`), the transform maps `L²` to bounded functions,
with a bound at every point. This is how statements about classes in `L²` become statements at every
point.

## Main definitions

* `MeasureTheory.integralTransform`, `MeasureTheory.integralOperator`, `MeasureTheory.HasL2Rows`.
* `MeasureTheory.IsUniformlyPrimitive`: an iterate of the transform is bounded below by the mean.

## Main statements

* `MeasureTheory.HasL2Rows.norm_integralTransform_le`: from `L²` to bounded functions.
* `MeasureTheory.isSymmetric_integralOperator`, `MeasureTheory.integralOperator_nonneg`:
  symmetry and positivity.
* `MeasureTheory.norm_integralOperator_eq_real`: the norm does not depend on the scalar field.
-/

@[expose] public section

noncomputable section

open Function
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

variable {X E 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X} {k : X → X → ℝ} {M : ℝ≥0}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RCLike 𝕜]

/-! ### Pointwise theory -/

/-- The integral transform `x ↦ ∫ y, k x y • u y ∂μ` of a function `u` with kernel function `k`,
defined at every point. Its value is `0` at a point where the integrand is not integrable. -/
@[blueprint "def:integral-transform"
  (title := /-- Integral transform -/)
  (statement := /-- For $k\colon X\times X\to\mathbb R$ and $u\colon X\to E$ set $(ku)(x)=\int k(x,y)\,u(y)\,\mu(dy)$ for every $x\in X$. -/)]
def integralTransform (μ : Measure X) (k : X → X → ℝ) (u : X → E) (x : X) : E :=
  ∫ y, k x y • u y ∂μ

/-- The kernel function `k` is measurable and every row `k x` has `L²` norm at most `M`. On a finite
measure space this makes the integral operator map `L²` to bounded functions. Neither symmetry nor a
sign is assumed. -/
@[blueprint "def:l2-rows"
  (title := /-- Kernel with square integrable rows -/)
  (statement := /-- A measurable $k\colon X\times X\to\mathbb R$ has rows bounded by $M\ge0$ in $L^2$ if $\|k(x,\cdot)\|_{L^2(\mu)}\le M$ for every $x\in X$. -/)]
structure HasL2Rows (μ : Measure X) (k : X → X → ℝ) (M : ℝ≥0) : Prop where
  /-- The kernel function is jointly measurable. -/
  measurable : Measurable (uncurry k)
  /-- Every row has `L²` norm at most `M`. -/
  eLpNorm_le : ∀ x, eLpNorm (k x) 2 μ ≤ M

/-- The `L`-th iterate of the integral transform is bounded below by `ρ` times the integral, on
bounded measurable non-negative functions and at every point. The bound is empty if `μ = 0`. This is
the analogue for a kernel function of `ProbabilityTheory.Kernel.IsUniformlyPrimitive`. -/
@[blueprint "def:kernel-function-primitive"
  (title := /-- Uniformly primitive kernel function -/)
  (statement := /-- A function $k\colon X\times X\to\mathbb R$ is uniformly primitive with constants $\rho>0$ and $L\ge1$ if $(k^Lu)(x)\ge\rho\int u\,d\mu$ for every $x\in X$ and every bounded measurable $u\ge0$, where $k^L$ is the $L$-fold iterate of \cref{def:integral-transform}. -/)]
structure IsUniformlyPrimitive (μ : Measure X) (k : X → X → ℝ) (ρ : ℝ) (L : ℕ) : Prop where
  /-- The constant is positive. -/
  pos : 0 < ρ
  /-- The number of iterations is at least one. -/
  ne_zero : L ≠ 0
  /-- The iterate is bounded below by the integral. -/
  le_iterate : ∀ u : X → ℝ, Measurable u → (∀ x, 0 ≤ u x) → (∃ C, ∀ x, u x ≤ C) →
    ∀ x, ρ * ∫ y, u y ∂μ ≤ (integralTransform μ k)^[L] u x

/-- Cauchy–Schwarz inequality for the integral transform at one point. -/
-- leanbrowse: supporting = bound for one row
@[blueprint "lem:integral-transform-enorm"
  (title := /-- Cauchy–Schwarz for one row -/)
  (statement := /-- For every $x$, the transform of \cref{def:integral-transform} satisfies $\|(ku)(x)\|\le\|k(x,\cdot)\|_2\,\|u\|_2$ in $[0,\infty]$. -/)
  (proof := /-- Hölder's inequality with exponents $2,2$. -/)
  (latexEnv := "lemma")]
theorem eNorm_integralTransform_le {x : X} {u : X → E} (hk : AEStronglyMeasurable (k x) μ)
    (hu : AEStronglyMeasurable u μ) :
    ‖integralTransform μ k u x‖ₑ ≤ eLpNorm (k x) 2 μ * eLpNorm u 2 μ := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hk hu
  rwa [eLpNorm_one_eq_lintegral_eNorm (hk.smul hu)] at h

namespace HasL2Rows

/-- Every row is square integrable. -/
-- leanbrowse: supporting = rows
@[blueprint "lem:l2-rows-memlp"
  (title := /-- Rows are square integrable -/)
  (statement := /-- Under \cref{def:l2-rows}, $k(x,\cdot)\in L^2(\mu)$ for every $x$. -/)
  (proof := /-- The norm is at most $M<\infty$. -/)
  (latexEnv := "lemma")]
theorem memLp (hk : HasL2Rows μ k M) (x : X) : MemLp (k x) 2 μ :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ((hk.eLpNorm_le x).trans_lt ENNReal.coe_lt_top)

/-- The integrand of the integral transform of an `L²` function is integrable at every point. -/
-- leanbrowse: supporting = rows
@[blueprint "lem:l2-rows-integrable"
  (title := /-- Integrability at every point -/)
  (statement := /-- Under \cref{def:l2-rows}, $y\mapsto k(x,y)u(y)$ is integrable for every $x$ and every $u\in L^2(\mu)$. -/)
  (proof := /-- Hölder's inequality and \cref{lem:l2-rows-memlp}. -/)
  (latexEnv := "lemma")]
theorem integrable_smul (hk : HasL2Rows μ k M) {u : X → E} (hu : MemLp u 2 μ) (x : X) :
    Integrable (fun y ↦ k x y • u y) μ :=
  memLp_one_iff_integrable.1 ((hk.memLp x).smul hu)

/-- The integral transform maps `L²` to bounded functions, with a bound at every point. -/
@[blueprint "lem:l2-to-sup"
  (title := /-- From L² to bounded functions -/)
  (statement := /-- Under \cref{def:l2-rows}, $\|(ku)(x)\|\le M\|u\|_2$ for every $x\in X$ and $u\in L^2(\mu)$. -/)
  (proof := /-- This is \cref{lem:integral-transform-enorm} with the bound on the rows. -/)
  (latexEnv := "lemma")]
theorem norm_integralTransform_le (hk : HasL2Rows μ k M) {u : X → E} (hu : MemLp u 2 μ) (x : X) :
    ‖integralTransform μ k u x‖ ≤ M * (eLpNorm u 2 μ).toReal := by
  have h := (eNorm_integralTransform_le (hk.memLp x).aestronglyMeasurable
    hu.aestronglyMeasurable).trans
    (mul_le_mul_left (hk.eLpNorm_le x) _)
  rw [← toReal_eNorm]
  refine (ENNReal.toReal_mono (by finiteness [hu.eLpNorm_ne_top]) h).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- The integral transform of an almost everywhere measurable function is strongly measurable. -/
-- leanbrowse: supporting = measurability
@[blueprint "lem:integral-transform-measurable"
  (title := /-- Measurability of the transform -/)
  (statement := /-- Under \cref{def:l2-rows}, $ku$ is strongly measurable for every almost everywhere strongly measurable $u$. -/)
  (proof := /-- Replace $u$ by a measurable version, which does not change $ku$ at any point, and use measurability of parameter integrals. -/)
  (latexEnv := "lemma")]
theorem stronglyMeasurable_integralTransform [SFinite μ] (hk : HasL2Rows μ k M) {u : X → E}
    (hu : AEStronglyMeasurable u μ) : StronglyMeasurable (integralTransform μ k u) := by
  have e : integralTransform μ k u = fun x ↦ ∫ y, k x y • hu.mk u y ∂μ := by
    ext x
    exact integral_congr_ae (hu.ae_eq_mk.mono fun y hy ↦ by simp only [hy])
  rw [e]
  exact (hk.measurable.stronglyMeasurable.smul
    (hu.stronglyMeasurable_mk.comp_measurable measurable_snd)).integral_prod_right'

/-- On a finite measure space, a kernel with bounded `L²` rows is square integrable. -/
-- leanbrowse: supporting = square integrability
@[blueprint "lem:l2-rows-hilbert-schmidt"
  (title := /-- Bounded rows give a Hilbert–Schmidt kernel -/)
  (statement := /-- If $\mu$ is finite and $k$ satisfies \cref{def:l2-rows}, then $k\in L^2(\mu\otimes\mu)$. -/)
  (proof := /-- By Tonelli and \cref{lem:operator-elpnorm-two-sq}, $\|k\|_2^2\le M^2\mu(X)$. -/)
  (latexEnv := "lemma")]
theorem memLp_uncurry [IsFiniteMeasure μ] (hk : HasL2Rows μ k M) :
    MemLp (uncurry k) 2 (μ.prod μ) := by
  have hm := hk.measurable.aestronglyMeasurable (μ := μ.prod μ)
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_not_ge fun h ↦ ?_)
  have h' : eLpNorm (uncurry k) 2 (μ.prod μ) ^ 2 < ∞ := ?_
  · simp [top_le_iff.1 h] at h'
  rw [eLpNorm_two_sq hm, lintegral_prod _ (by fun_prop)]
  refine (lintegral_mono (g := fun _ ↦ (M : ℝ≥0∞) ^ 2) fun x ↦ ?_).trans_lt ?_
  · dsimp only [uncurry]
    rw [← eLpNorm_two_sq (hk.memLp x).aestronglyMeasurable]
    gcongr
    exact hk.eLpNorm_le x
  · rw [lintegral_const]
    finiteness

end HasL2Rows

/-- The integral transform is bounded on `L²` by the `L²` norm of the kernel function. -/
-- leanbrowse: supporting = square integrability
@[blueprint "lem:hilbert-schmidt-bound"
  (title := /-- Hilbert–Schmidt bound -/)
  (statement := /-- For measurable $k$ and $u$, $\|ku\|_{L^2(\mu)}\le\|k\|_{L^2(\mu\otimes\mu)}\|u\|_{L^2(\mu)}$ in $[0,\infty]$. -/)
  (proof := /-- Square \cref{lem:integral-transform-enorm} and integrate in $x$ with \cref{lem:operator-elpnorm-two-sq}. -/)
  (latexEnv := "lemma")]
theorem eLpNorm_integralTransform_le [SFinite μ] (hk : AEStronglyMeasurable (uncurry k) (μ.prod μ))
    {u : X → E} (hu : AEStronglyMeasurable u μ) :
    eLpNorm (integralTransform μ k u) 2 μ ≤
      eLpNorm (uncurry k) 2 (μ.prod μ) * eLpNorm u 2 μ := by
  have hm : AEStronglyMeasurable (integralTransform μ k u) μ :=
    (hk.smul (hu.comp_snd)).integral_prod_right'
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_two_sq hm, mul_pow, eLpNorm_two_sq hk,
    lintegral_prod _ (by fun_prop), ← lintegral_mul_const'' _ ?_]
  · refine lintegral_mono_ae ?_
    filter_upwards [hk.prodMk_left] with x hx
    dsimp only [uncurry] at hx ⊢
    rw [← eLpNorm_two_sq hx, ← mul_pow]
    gcongr
    exact eNorm_integralTransform_le hx hu
  · exact (hk.eNorm.pow_const 2).lintegral_prod_right'

/-- Almost every row of a square integrable kernel function is square integrable. -/
-- leanbrowse: supporting = rows
@[blueprint "lem:hilbert-schmidt-rows"
  (title := /-- Almost every row is square integrable -/)
  (statement := /-- If $k\in L^2(\mu\otimes\mu)$, then $k(x,\cdot)\in L^2(\mu)$ for almost every $x$. -/)
  (proof := /-- Tonelli's theorem and \cref{lem:operator-elpnorm-two-sq}. -/)
  (latexEnv := "lemma")]
theorem MemLp.ae_memLp_row [SFinite μ] (hk : MemLp (uncurry k) 2 (μ.prod μ)) :
    ∀ᵐ x ∂μ, MemLp (k x) 2 μ := by
  have hm := hk.aestronglyMeasurable
  have h : ∫⁻ x, ∫⁻ y, ‖k x y‖ₑ ^ 2 ∂μ ∂μ ≠ ∞ := by
    have h := eLpNorm_two_sq hm
    rw [lintegral_prod _ (by fun_prop)] at h
    exact h ▸ ENNReal.pow_ne_top hk.eLpNorm_ne_top
  filter_upwards [hm.prodMk_left, ae_lt_top' (hm.eNorm.pow_const 2).lintegral_prod_right' h]
    with x hx hx'
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_not_ge fun h ↦ hx'.ne ?_)
  have e := eLpNorm_two_sq (μ := μ) (f := k x) hx
  rw [top_le_iff.1 h, ENNReal.top_pow two_ne_zero] at e
  exact e.symm

/-- A square integrable kernel function maps `L²` to `L²`. -/
-- leanbrowse: supporting = square integrability
@[blueprint "lem:hilbert-schmidt-memlp"
  (title := /-- The transform preserves L² -/)
  (statement := /-- If $k\in L^2(\mu\otimes\mu)$ and $u\in L^2(\mu)$, then $ku\in L^2(\mu)$. -/)
  (proof := /-- This is \cref{lem:hilbert-schmidt-bound}. -/)
  (latexEnv := "lemma")]
theorem MemLp.memLp_integralTransform [SFinite μ] (hk : MemLp (uncurry k) 2 (μ.prod μ)) {u : X → E}
    (hu : MemLp u 2 μ) : MemLp (integralTransform μ k u) 2 μ :=
  (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    ((eLpNorm_integralTransform_le hk.aestronglyMeasurable hu.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top hk.eLpNorm_lt_top hu.eLpNorm_lt_top))

/-- The integral transform depends only on the almost everywhere class of the function. -/
-- leanbrowse: supporting = independence of the version
@[blueprint "lem:integral-transform-congr"
  (title := /-- The transform depends on the class only -/)
  (statement := /-- If $u=v$ almost everywhere, then $(ku)(x)=(kv)(x)$ for every $x$. -/)
  (proof := /-- The integrands agree almost everywhere. -/)
  (latexEnv := "lemma")]
theorem integralTransform_congr_ae {u v : X → E} (h : u =ᵐ[μ] v) :
    integralTransform μ k u = integralTransform μ k v :=
  funext fun _ ↦ integral_congr_ae (h.mono fun y hy ↦ by simp only [hy])

/-! ### The operator on `L²` -/

open Classical in
/-- The integral operator on `L²(μ)` with kernel function `k`, as a continuous linear map. It is `0`
if `k` is not square integrable with respect to `μ ⊗ μ`. -/
@[blueprint "def:integral-operator"
  (title := /-- Integral operator on L² -/)
  (statement := /-- For $k\in L^2(\mu\otimes\mu)$ let $T_k\colon L^2(\mu)\to L^2(\mu)$ map $u$ to the class of the function $ku$ of \cref{def:integral-transform}. Otherwise $T_k=0$. -/)]
def integralOperator (𝕜 : Type*) [RCLike 𝕜] (μ : Measure X) [SFinite μ] (k : X → X → ℝ) :
    Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  if hk : MemLp (uncurry k) 2 (μ.prod μ) then
    LinearMap.mkContinuous
      { toFun := fun u ↦ (hk.memLp_integralTransform (Lp.memLp u)).toLp _
        map_add' := fun u v ↦ by
          rw [← MemLp.toLp_add]
          refine MemLp.toLp_congr _ _ ?_
          rw [integralTransform_congr_ae (Lp.coeFn_add u v)]
          filter_upwards [hk.ae_memLp_row] with x hx
          simp only [MeasureTheory.integralTransform, Pi.add_apply, smul_add]
          exact integral_add (memLp_one_iff_integrable.1 (hx.smul (Lp.memLp u)))
            (memLp_one_iff_integrable.1 (hx.smul (Lp.memLp v)))
        map_smul' := fun c u ↦ by
          rw [← MemLp.toLp_const_smul]
          refine MemLp.toLp_congr _ _ (.of_forall fun x ↦ ?_)
          rw [integralTransform_congr_ae (Lp.coeFn_smul c u)]
          simp only [MeasureTheory.integralTransform, Pi.smul_apply, RingHom.id_apply]
          rw [← integral_smul]
          simp only [smul_comm c] }
      (eLpNorm (uncurry k) 2 (μ.prod μ)).toReal fun u ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top hk.eLpNorm_ne_top (Lp.eLpNorm_ne_top u))
          (eLpNorm_integralTransform_le hk.aestronglyMeasurable (Lp.aestronglyMeasurable u))
  else 0

section Operator

variable [SFinite μ]

/-- The integral operator is given by the integral transform. -/
@[blueprint "lem:integral-operator-coe"
  (title := /-- Pointwise formula -/)
  (statement := /-- If $k\in L^2(\mu\otimes\mu)$, then $T_ku=ku$ almost everywhere, with $T_k$ as in \cref{def:integral-operator}. -/)
  (proof := /-- By definition. -/)
  (latexEnv := "lemma")]
theorem coeFn_integralOperator (hk : MemLp (uncurry k) 2 (μ.prod μ)) (u : Lp 𝕜 2 μ) :
    integralOperator 𝕜 μ k u =ᵐ[μ] integralTransform μ k u := by
  rw [integralOperator, dite_eq_left hk]
  exact (hk.memLp_integralTransform (Lp.memLp u)).coeFn_toLp

/-- The integral operator applied to the class of a function. -/
-- leanbrowse: supporting = operator on classes
@[blueprint "lem:integral-operator-tolp"
  (title := /-- Operator on classes -/)
  (statement := /-- Let $k\in L^2(\mu\otimes\mu)$, let $u$ be a square integrable function and $[u]$ its class in $L^2(\mu)$. Then $T_k[u]=[ku]$, with the operator $T_k$ of \cref{def:integral-operator} and the function $ku$ of \cref{def:integral-transform}. -/)
  (proof := /-- Combine \cref{lem:integral-operator-coe} and \cref{lem:integral-transform-congr}. -/)
  (latexEnv := "lemma")]
theorem integralOperator_toLp (hk : MemLp (uncurry k) 2 (μ.prod μ)) {u : X → 𝕜}
    (hu : MemLp u 2 μ) :
    integralOperator 𝕜 μ k (hu.toLp u) = (hk.memLp_integralTransform hu).toLp _ := by
  refine Lp.ext ((coeFn_integralOperator hk _).trans ?_)
  rw [integralTransform_congr_ae hu.coeFn_toLp]
  exact (MemLp.coeFn_toLp _).symm

/-- The operator norm is at most the Hilbert–Schmidt norm. -/
-- leanbrowse: supporting = bound by the Hilbert–Schmidt norm
@[blueprint "lem:integral-operator-norm"
  (title := /-- Norm bound by the Hilbert–Schmidt norm -/)
  (statement := /-- The operator of \cref{def:integral-operator} satisfies $\|T_k\|\le\|k\|_{L^2(\mu\otimes\mu)}$. -/)
  (proof := /-- This is \cref{lem:hilbert-schmidt-bound}. If $k$ is not square integrable, the operator is zero. -/)
  (latexEnv := "lemma")]
theorem norm_integralOperator_le :
    ‖integralOperator 𝕜 μ k‖ ≤ (eLpNorm (uncurry k) 2 (μ.prod μ)).toReal := by
  by_cases hk : MemLp (uncurry k) 2 (μ.prod μ)
  · rw [integralOperator, dite_eq_left hk]
    exact LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _
  · rw [integralOperator, dite_eq_right hk, norm_zero]
    exact ENNReal.toReal_nonneg

/-- A symmetric kernel function gives a symmetric operator. -/
@[blueprint "lem:integral-operator-symmetric"
  (title := /-- Symmetry -/)
  (statement := /-- If $k(x,y)=k(y,x)$ for all $x,y$, then $\langle T_ku,v\rangle=\langle u,T_kv\rangle$ on $L^2(\mu)$ for the operator of \cref{def:integral-operator}. -/)
  (proof := /-- Insert \cref{lem:integral-operator-coe} and exchange the integrals by Fubini. -/)
  (latexEnv := "lemma")]
theorem isSymmetric_integralOperator (hk : ∀ x y, k x y = k y x) :
    (integralOperator 𝕜 μ k).IsSymmetric := by
  by_cases h : MemLp (uncurry k) 2 (μ.prod μ)
  swap
  · intro u v; simp [integralOperator, h]
  intro u v
  have hl : ⟪integralOperator 𝕜 μ k u, v⟫_𝕜 =
      ∫ x, ∫ y, (k x y : 𝕜) * (starRingEnd 𝕜 (u y) * v x) ∂μ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ((coeFn_integralOperator h u).mono fun x hx ↦ ?_)
    simp only [hx, MeasureTheory.integralTransform, RCLike.inner_apply]
    rw [← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [RCLike.real_smul_eq_coe_mul, map_mul, RCLike.conj_ofReal]
    ring
  have hr : ⟪u, integralOperator 𝕜 μ k v⟫_𝕜 =
      ∫ y, ∫ x, (k x y : 𝕜) * (starRingEnd 𝕜 (u y) * v x) ∂μ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ((coeFn_integralOperator h v).mono fun y hy ↦ ?_)
    simp only [hy, MeasureTheory.integralTransform, RCLike.inner_apply]
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [RCLike.real_smul_eq_coe_mul, hk y x]
    ring
  refine hl.trans (.trans ?_ hr.symm)
  refine integral_integral_swap ?_
  have huv : MemLp (fun p : X × X ↦ starRingEnd 𝕜 (u p.2) * v p.1) 2 (μ.prod μ) := by
    have hu := Lp.memLp u
    have hv := Lp.memLp v
    rw [memLp_two_iff_integrable_sq_norm]
    · refine ((((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv).mul_prod
        ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu))).congr
        (.of_forall fun p ↦ ?_)
      simp [mul_pow, mul_comm]
    · exact (RCLike.continuous_conj.comp_aestronglyMeasurable
        hu.aestronglyMeasurable.comp_snd).mul hv.aestronglyMeasurable.comp_fst
  exact memLp_one_iff_integrable.1 (MemLp.smul (p := 2) (q := 2)
    (φ := fun p : X × X ↦ (k p.1 p.2 : 𝕜)) h.ofReal huv)

/-- A non-negative kernel function gives a positivity preserving operator. -/
@[blueprint "lem:integral-operator-positive"
  (title := /-- Non-negative kernels give positive operators -/)
  (statement := /-- If $k\ge0$ and $u\ge0$ in $L^2(\mu;\mathbb R)$, then $T_ku\ge0$ for the operator of \cref{def:integral-operator}. -/)
  (proof := /-- The integrand in \cref{lem:integral-operator-coe} is non-negative. -/)
  (latexEnv := "lemma")]
theorem integralOperator_nonneg (hk : ∀ x y, 0 ≤ k x y) {u : Lp ℝ 2 μ} (hu : 0 ≤ u) :
    0 ≤ integralOperator ℝ μ k u := by
  by_cases h : MemLp (uncurry k) 2 (μ.prod μ)
  swap
  · simp [integralOperator, h]
  rw [← Lp.coeFn_nonneg] at hu ⊢
  filter_upwards [coeFn_integralOperator h u] with x hx
  rw [hx]
  exact integral_nonneg_of_ae (hu.mono fun y hy ↦ mul_nonneg (hk x y) hy)

/-- The integral operator commutes with real linear functionals of the values, such as the real
part. -/
-- leanbrowse: supporting = real and imaginary parts
@[blueprint "lem:integral-operator-complp"
  (title := /-- Commutation with real and imaginary part -/)
  (statement := /-- If $k\in L^2(\mu\otimes\mu)$ and $A\colon\mathbb K\to\mathbb R$ is real linear, then $A(T_ku)=T_k(Au)$. -/)
  (proof := /-- Pull $A$ out of the integral, which converges for almost every $x$ by \cref{lem:hilbert-schmidt-rows}. -/)
  (latexEnv := "lemma")]
theorem compLp_integralOperator (hk : MemLp (uncurry k) 2 (μ.prod μ)) (L : 𝕜 →L[ℝ] ℝ)
    (u : Lp 𝕜 2 μ) :
    L.compLp (integralOperator 𝕜 μ k u) = integralOperator ℝ μ k (L.compLp u) := by
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLp (integralOperator 𝕜 μ k u), coeFn_integralOperator hk u,
    coeFn_integralOperator hk (L.compLp u), hk.ae_memLp_row] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, integralTransform_congr_ae (L.coeFn_compLp u), integralTransform,
    ← L.integral_comp_comm (φ := fun y ↦ k x y • u y)
      (memLp_one_iff_integrable.1 (h₄.smul (Lp.memLp u)))]
  simp [integralTransform]

/-- A bound for the real operator on real and imaginary part gives the bound for the operator over
`𝕜`. -/
-- leanbrowse: supporting = real and imaginary parts
@[blueprint "lem:integral-operator-real-parts"
  (title := /-- Reduction to real functions -/)
  (statement := /-- Let $c\ge0$ and $u\in L^2(\mu;\mathbb K)$. If $\|T_kv\|\le c\|v\|$ for $v=\operatorname{Re}u$ and $v=\operatorname{Im}u$, then $\|T_ku\|\le c\|u\|$. -/)
  (proof := /-- Add the squares, using \cref{lem:l2-norm-re-im} and \cref{lem:integral-operator-complp}. -/)
  (latexEnv := "lemma")]
theorem norm_integralOperator_apply_le_of_real {c : ℝ} (hc : 0 ≤ c) (u : Lp 𝕜 2 μ)
    (hre : ‖integralOperator ℝ μ k ((RCLike.reCLM (K := 𝕜)).compLp u)‖ ≤
      c * ‖(RCLike.reCLM (K := 𝕜)).compLp u‖)
    (him : ‖integralOperator ℝ μ k ((RCLike.imCLM (K := 𝕜)).compLp u)‖ ≤
      c * ‖(RCLike.imCLM (K := 𝕜)).compLp u‖) :
    ‖integralOperator 𝕜 μ k u‖ ≤ c * ‖u‖ := by
  by_cases hk : MemLp (uncurry k) 2 (μ.prod μ)
  swap
  · simp only [integralOperator, hk, dite_false, zero_apply, norm_zero]
    positivity
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Lp.norm_sq_eq_re_add_im,
    Lp.norm_sq_eq_re_add_im u, compLp_integralOperator hk, compLp_integralOperator hk, mul_add,
    ← mul_pow, ← mul_pow]
  gcongr

/-- The operators over `ℝ` and over `𝕜` agree on real functions. -/
-- leanbrowse: supporting = real functions
@[blueprint "lem:integral-operator-of-real"
  (title := /-- Agreement on real functions -/)
  (statement := /-- If $T_kf=g$ over $\mathbb R$, then $T_kf=g$ over $\mathbb K$, for $f,g\in L^2(\mu;\mathbb R)$ and $k\in L^2(\mu\otimes\mu)$. -/)
  (proof := /-- The inclusion $\mathbb R\subset\mathbb K$ commutes with the integral in \cref{lem:integral-operator-tolp}. -/)
  (latexEnv := "lemma")]
theorem integralOperator_ofReal (hk : MemLp (uncurry k) 2 (μ.prod μ)) {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : integralOperator ℝ μ k (hf.toLp f) = hg.toLp g) :
    integralOperator 𝕜 μ k ((hf.ofReal (K := 𝕜)).toLp _) = (hg.ofReal (K := 𝕜)).toLp _ := by
  rw [integralOperator_toLp hk]
  refine MemLp.toLp_congr _ _ ?_
  rw [integralOperator_toLp hk, MemLp.toLp_eq_toLp_iff] at h
  filter_upwards [h] with x hx
  rw [← hx, integralTransform, integralTransform, ← integral_ofReal]
  simp [RCLike.real_smul_eq_coe_mul]

/-- The operator norms over `ℝ` and over `𝕜` agree. -/
@[blueprint "lem:integral-operator-norm-real"
  (title := /-- The norm does not depend on the field -/)
  (statement := /-- The operator $T_k$ of \cref{def:integral-operator} has the same norm on $L^2(\mu;\mathbb R)$ and on $L^2(\mu;\mathbb K)$. -/)
  (proof := /-- One inequality is \cref{lem:integral-operator-real-parts}, the other is \cref{lem:integral-operator-of-real}. -/)
  (latexEnv := "lemma")]
theorem norm_integralOperator_eq_real :
    ‖integralOperator 𝕜 μ k‖ = ‖integralOperator ℝ μ k‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦
    norm_integralOperator_apply_le_of_real (norm_nonneg _) u (ContinuousLinearMap.le_opNorm _ _)
      (ContinuousLinearMap.le_opNorm _ _)) ?_
  by_cases hk : MemLp (uncurry k) 2 (μ.prod μ)
  swap
  · simp [integralOperator, hk]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  have key {f : X → ℝ} (hf : MemLp f 2 μ) : ‖(hf.ofReal (K := 𝕜)).toLp _‖ = ‖hf.toLp f‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact congrArg _ (eLpNorm_congr_norm_ae hf.ofReal.aestronglyMeasurable
      hf.aestronglyMeasurable (.of_forall fun x ↦ by simp))
  have hT := Lp.memLp (integralOperator ℝ μ k u)
  have h := integralOperator_ofReal (𝕜 := 𝕜) hk (Lp.memLp u) hT (by simp)
  have h' := ContinuousLinearMap.le_opNorm (integralOperator 𝕜 μ k)
    (((Lp.memLp u).ofReal (K := 𝕜)).toLp _)
  rwa [h, key hT, key (Lp.memLp u), Lp.toLp_coeFn, Lp.toLp_coeFn] at h'

omit [SFinite μ] in
/-- The inner product with a real function as an integral. -/
-- leanbrowse: supporting = real functions
@[blueprint "lem:inner-of-real"
  (title := /-- Inner product with a real function -/)
  (statement := /-- For $f\in L^2(\mu;\mathbb R)$ and $u\in L^2(\mu;\mathbb K)$, $\langle f,u\rangle=\int f\,u\,d\mu$. -/)
  (proof := /-- By definition of the inner product. -/)
  (latexEnv := "lemma")]
theorem inner_toLp_ofReal {f : X → ℝ} (hf : MemLp f 2 μ) (u : Lp 𝕜 2 μ) :
    ⟪(hf.ofReal (K := 𝕜)).toLp _, u⟫_𝕜 = ∫ x, (f x : 𝕜) * u x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ((hf.ofReal (K := 𝕜)).coeFn_toLp.mono fun x hx ↦ ?_)
  simp only [hx, RCLike.inner_apply, RCLike.conj_ofReal, mul_comm]

omit [SFinite μ] in
/-- The norm of a real function as an integral. -/
-- leanbrowse: supporting = real functions
@[blueprint "lem:norm-of-real"
  (title := /-- Norm of a real function -/)
  (statement := /-- For $f\in L^2(\mu;\mathbb R)$, its norm in $L^2(\mu;\mathbb K)$ satisfies $\|f\|^2=\int f^2\,d\mu$. -/)
  (proof := /-- This is \cref{lem:l2-norm-sq-integral}. -/)
  (latexEnv := "lemma")]
theorem norm_toLp_ofReal_sq {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖(hf.ofReal (K := 𝕜)).toLp _‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [Lp.norm_sq_eq_integral]
  refine integral_congr_ae ((hf.ofReal (K := 𝕜)).coeFn_toLp.mono fun x hx ↦ ?_)
  simp only [hx, RCLike.norm_ofReal, sq_abs]

omit [SFinite μ] in
/-- A real function whose square has integral one is a unit vector over `𝕜`. -/
-- leanbrowse: supporting = real functions
@[blueprint "lem:norm-of-real-one"
  (title := /-- Normalised real functions -/)
  (statement := /-- If $f\in L^2(\mu;\mathbb R)$ and $\int f^2\,d\mu=1$, then $f$ has norm $1$ in $L^2(\mu;\mathbb K)$. -/)
  (proof := /-- This is \cref{lem:norm-of-real}. -/)
  (latexEnv := "lemma")]
theorem norm_toLp_ofReal_eq_one {f : X → ℝ} (hf : MemLp f 2 μ) (hf₁ : ∫ x, f x ^ 2 ∂μ = 1) :
    ‖(hf.ofReal (K := 𝕜)).toLp _‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_toLp_ofReal_sq hf, hf₁, one_pow]

/-- A real eigenfunction gives an eigenvector over `𝕜`. -/
-- leanbrowse: supporting = real functions
@[blueprint "lem:eigenfunction-to-eigenvector"
  (title := /-- From eigenfunctions to eigenvectors -/)
  (statement := /-- Let $k\in L^2(\mu\otimes\mu)$ and $f\in L^2(\mu;\mathbb R)$ with $kf=rf$ almost everywhere. Then $T_kf=rf$ in $L^2(\mu;\mathbb K)$. -/)
  (proof := /-- Use \cref{lem:integral-operator-tolp} and pull the inclusion $\mathbb R\subset\mathbb K$ out of the integral. -/)
  (latexEnv := "lemma")]
theorem integralOperator_toLp_ofReal_eq_smul (hk : MemLp (uncurry k) 2 (μ.prod μ)) {f : X → ℝ}
    (hf : MemLp f 2 μ) {r : ℝ} (h : ∀ᵐ x ∂μ, ∫ y, k x y * f y ∂μ = r * f x) :
    integralOperator 𝕜 μ k ((hf.ofReal (K := 𝕜)).toLp _) =
      (r : 𝕜) • (hf.ofReal (K := 𝕜)).toLp _ := by
  rw [integralOperator_toLp hk, ← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (h.mono fun x hx ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← RCLike.ofReal_mul, ← hx, ← integral_ofReal]
  simp [integralTransform, RCLike.real_smul_eq_coe_mul]

/-- Iterates of the integral transform preserve `L²`. -/
-- leanbrowse: supporting = iterates
@[blueprint "lem:integral-transform-iterate"
  (title := /-- Iterates preserve L² -/)
  (statement := /-- If $k\in L^2(\mu\otimes\mu)$ and $u\in L^2(\mu)$, then $k^nu\in L^2(\mu)$ for every $n$. -/)
  (proof := /-- Induction with \cref{lem:hilbert-schmidt-memlp}. -/)
  (latexEnv := "lemma")]
theorem memLp_integralTransform_iterate (hk : MemLp (uncurry k) 2 (μ.prod μ)) {u : X → E}
    (hu : MemLp u 2 μ) (n : ℕ) : MemLp ((integralTransform μ k)^[n] u) 2 μ := by
  induction n with
  | zero => exact hu
  | succ n ih => rw [iterate_succ_apply']; exact hk.memLp_integralTransform ih

/-- Powers of the integral operator are iterates of the integral transform. -/
-- leanbrowse: supporting = iterates
@[blueprint "lem:integral-operator-pow"
  (title := /-- Powers of the operator -/)
  (statement := /-- If $k\in L^2(\mu\otimes\mu)$ and $u\in L^2(\mu)$, then $T_k^n[u]=[k^nu]$, where $k^n$ is the $n$-fold iterate of \cref{def:integral-transform}. -/)
  (proof := /-- Induction with \cref{lem:integral-operator-tolp}. -/)
  (latexEnv := "lemma")]
theorem integralOperator_pow_toLp (hk : MemLp (uncurry k) 2 (μ.prod μ)) {u : X → 𝕜}
    (hu : MemLp u 2 μ) (n : ℕ) :
    (integralOperator 𝕜 μ k ^ n) (hu.toLp u) =
      (memLp_integralTransform_iterate hk hu n).toLp _ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ' (integralOperator 𝕜 μ k)]
    change integralOperator 𝕜 μ k ((integralOperator 𝕜 μ k ^ n) (hu.toLp u)) = _
    rw [ih, integralOperator_toLp hk]
    simp only [iterate_succ_apply']

end Operator

/-- On a probability space the operator norm is at most the bound on the rows. -/
-- leanbrowse: supporting = bound by the rows
@[blueprint "lem:l2-rows-operator-norm"
  (title := /-- Norm bound by the rows -/)
  (statement := /-- If $\mu$ is a probability measure and $k$ satisfies \cref{def:l2-rows}, then $\|T_k\|\le M$. -/)
  (proof := /-- By \cref{lem:l2-to-sup}, $|T_ku|\le M\|u\|_2$ almost everywhere. -/)
  (latexEnv := "lemma")]
theorem HasL2Rows.norm_integralOperator_le [IsProbabilityMeasure μ] (hk : HasL2Rows μ k M) :
    ‖integralOperator 𝕜 μ k‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ M.coe_nonneg fun u ↦ ?_
  refine Lp.norm_le_of_ae_bound (C := M * ‖u‖) (by positivity) ?_ |>.trans
    (by simp [measureUnivNNReal])
  filter_upwards [coeFn_integralOperator hk.memLp_uncurry u] with x hx
  rw [hx, Lp.norm_def]
  exact hk.norm_integralTransform_le (Lp.memLp u) x

end MeasureTheory

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import ProbLib.Operator.Basic

import Architect
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import ProbLib.Operator.SchurTest
import ProbLib.Operator.Symmetric

/-!
# Spectral gap of positive operators

A symmetric operator on `L²`, a power of which is bounded below by a multiple of the mean, contracts
the complement of its positive eigenvector `f` by an explicit factor. The proof subtracts from the
power a multiple of the projection to `f` and applies the Schur test with weight `f`. It uses
neither compactness nor the spectral theorem.

## Main statements

* `MeasureTheory.Lp.norm_apply_le_of_smul_le_pow_apply`: the general form, for any measure.
* `MeasureTheory.norm_integralOperator_apply_le_of_primitive`: uniformly primitive kernels.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019]
-/

public section

noncomputable section

open Function Filter Topology InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

section Abstract

variable {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {f : Lp ℝ 2 μ} {r : ℝ} {L : ℕ}

/-- Powers of a positivity preserving operator preserve positivity. -/
@[blueprint "lem:positive-powers"
  (title := /-- Powers preserve positivity -/)
  (statement := /-- If $T$ preserves non-negative functions, so does $T^n$. -/)
  (proof := /-- Induction. -/)
  (latexEnv := "lemma")]
private theorem pow_apply_nonneg (hpos : ∀ u, 0 ≤ u → 0 ≤ T u) (n : ℕ) {u : Lp ℝ 2 μ} (hu : 0 ≤ u) :
    0 ≤ (T ^ n) u := by
  induction n with
  | zero => exact hu
  | succ n ih => rw [pow_succ' T]; exact hpos _ ih

/-- Powers of an operator on an eigenvector. -/
@[blueprint "lem:eigenvector-powers"
  (title := /-- Powers on an eigenvector -/)
  (statement := /-- If $Tf=rf$, then $T^nf=r^nf$. -/)
  (proof := /-- Induction. -/)
  (latexEnv := "lemma")]
private theorem pow_apply_eq_smul (hTf : T f = r • f) (n : ℕ) : (T ^ n) f = r ^ n • f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' T]
    change T ((T ^ n) f) = _
    rw [ih, map_smul, hTf, smul_smul, pow_succ]

/-- **Spectral gap by domination.** If a power of `T` dominates `δ` times the projection to a
positive unit eigenvector `f`, then `T` has a gap on the complement of `f`. The measure is arbitrary
and `T` need not be compact. -/
@[blueprint "thm:gap-domination"
  (title := /-- Spectral gap by domination -/)
  (statement := /-- Let $\mu$ be any measure and $T$ bounded and symmetric on $L^2(\mu;\mathbb R)$. Let $f>0$ almost everywhere, $\|f\|=1$, $Tf=rf$, $r>0$ and $L\ge1$. If $T^Lu\ge\delta\langle f,u\rangle f$ for every $u\ge0$, then $\|Tu\|\le\bigl(1-\frac{\delta}{Lr^L}\bigr)r\|u\|$ for every $u\perp f$. -/)
  (proof := /-- The operator $R=T^L-\delta\langle f,\cdot\rangle f$ is symmetric and positivity preserving, and $Rf=(r^L-\delta)f$ by \cref{lem:eigenvector-powers}. By \cref{thm:schur-test-operator}, $\|R\|\le r^L-\delta$. On $f^\perp$ it agrees with $T^L$, and \cref{lem:gap-from-power} removes the power. -/)
  (latexEnv := "theorem")]
theorem Lp.norm_apply_le_of_smul_le_pow_apply (hT : T.IsSymmetric) (hf : ‖f‖ = 1)
    (hf₀ : ∀ᵐ x ∂μ, 0 < f x) (hr : 0 < r) (hTf : T f = r • f) (hL : L ≠ 0) {δ : ℝ}
    (hδ : ∀ u, 0 ≤ u → (δ * ⟪f, u⟫_ℝ) • f ≤ (T ^ L) u) {u : Lp ℝ 2 μ} (hu : ⟪f, u⟫_ℝ = 0) :
    ‖T u‖ ≤ (1 - δ / (L * r ^ L)) * r * ‖u‖ := by
  set R : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := T ^ L - δ • rankOne ℝ f f with hR
  have hRu (v : Lp ℝ 2 μ) : R v = (T ^ L) v - (δ * ⟪f, v⟫_ℝ) • f := by
    simp [hR, smul_smul]
  have hRpos (v : Lp ℝ 2 μ) (hv : 0 ≤ v) : 0 ≤ R v := by
    rw [hRu, sub_nonneg]
    exact hδ v hv
  have hTL : (T ^ L).IsSymmetric := (hT.isSelfAdjoint.pow L).isSymmetric
  have hRsymm : R.IsSymmetric := fun v w ↦ by
    have h : ⟪(T ^ L) v, w⟫_ℝ = ⟪v, (T ^ L) w⟫_ℝ := hTL v w
    simp only [ContinuousLinearMap.coe_coe, hRu, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, h, real_inner_comm f v, conj_trivial]
    ring
  have hRf : R f = (r ^ L - δ) • f := by
    rw [hRu, pow_apply_eq_smul hTf, real_inner_self_eq_norm_sq, hf, sub_smul]
    simp
  have hf₁ : 0 ≤ f := (Lp.coeFn_nonneg f).1 (hf₀.mono fun x hx ↦ hx.le)
  have hc : 0 ≤ r ^ L - δ := by
    have h := Lp.inner_nonneg hf₁ (hRpos f hf₁)
    rwa [hRf, inner_smul_right, real_inner_self_eq_norm_sq, hf, one_pow, mul_one] at h
  have hRn : ‖R‖ ≤ r ^ L - δ :=
    Lp.opNorm_le_of_apply_le_smul hRsymm hRpos hf₀ hc hRf.le
  refine ContinuousLinearMap.norm_apply_le_of_norm_pow_apply_le hT hL hr ?_
  have h := R.le_of_opNorm_le hRn u
  rwa [hRu, hu, mul_zero, zero_smul, sub_zero] at h

/-- Spectral gap for a symmetric operator on `L²` of a finite measure, a power of which is bounded
below by `ρ` times the integral. -/
@[blueprint "thm:gap-primitive-operator"
  (title := /-- Spectral gap for primitive operators -/)
  (statement := /-- Let $\mu$ be finite and $T$ bounded and symmetric on $L^2(\mu;\mathbb R)$. Let $0\le f\le B$, $\|f\|=1$, $Tf=rf$, $r>0$, $L\ge1$ and $\rho>0$. If $T^Lu\ge\rho\int u\,d\mu$ for every $u\ge0$, then $\|Tu\|\le\bigl(1-\frac{\rho}{B^2Lr^L}\bigr)r\|u\|$ for every $u\perp f$. -/)
  (proof := /-- Since $r^Lf=T^Lf\ge\rho\int f>0$ by \cref{lem:eigenvector-powers}, $f$ is positive. Since $f\le B$, $\langle f,u\rangle f\le B^2\int u$ for $u\ge0$. Apply \cref{thm:gap-domination} with $\delta=\rho/B^2$. -/)
  (latexEnv := "theorem")]
theorem Lp.norm_apply_le_of_integral_le_pow_apply [IsFiniteMeasure μ] (hT : T.IsSymmetric)
    (hf : ‖f‖ = 1) (hf₀ : 0 ≤ f) {B : ℝ} (hfB : ∀ᵐ x ∂μ, f x ≤ B)
    (hr : 0 < r) (hTf : T f = r • f) (hL : L ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hprim : ∀ u, 0 ≤ u → ∀ᵐ x ∂μ, ρ * ∫ y, u y ∂μ ≤ (T ^ L) u x) {u : Lp ℝ 2 μ}
    (hu : ⟪f, u⟫_ℝ = 0) :
    ‖T u‖ ≤ (1 - ρ / (B ^ 2 * L * r ^ L)) * r * ‖u‖ := by
  have hint (v : Lp ℝ 2 μ) : Integrable v μ := (Lp.memLp v).integrable one_le_two
  have hf₁ := (Lp.coeFn_nonneg f).2 hf₀
  have hfint : 0 < ∫ y, f y ∂μ := by
    refine (integral_nonneg_of_ae hf₁).lt_of_ne' fun h ↦ ?_
    have h0 := (integral_eq_zero_iff_of_nonneg_ae hf₁ (hint f)).1 h
    have : f = 0 := Lp.ext (h0.trans (Lp.coeFn_zero ℝ 2 μ).symm)
    simp [this] at hf
  have hf₂ : ∀ᵐ x ∂μ, 0 < f x := by
    have h := hprim f hf₀
    rw [pow_apply_eq_smul hTf] at h
    filter_upwards [h, Lp.coeFn_smul (r ^ L) f] with x h₁ h₂
    rw [h₂, Pi.smul_apply, smul_eq_mul] at h₁
    exact pos_of_mul_pos_right ((mul_pos hρ hfint).trans_le h₁) (by positivity)
  have hμ : ∃ x, 0 < f x ∧ f x ≤ B := by
    have : (ae μ).NeBot := by
      rw [ae_neBot]
      rintro rfl
      simp at hfint
    exact (hf₂.and hfB).exists
  have hB : 0 < B := by obtain ⟨x, h₁, h₂⟩ := hμ; exact h₁.trans_le h₂
  have h := Lp.norm_apply_le_of_smul_le_pow_apply (δ := ρ / B ^ 2) hT hf hf₂ hr hTf hL ?_ hu
  · rwa [div_div, ← mul_assoc] at h
  intro v hv
  have hv₁ := (Lp.coeFn_nonneg v).2 hv
  have hfv : ⟪f, v⟫_ℝ ≤ B * ∫ y, v y ∂μ := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_mono_ae (L2.integrable_inner f v) ((hint v).const_mul B) ?_
    filter_upwards [hfB, hv₁] with x h₁ h₂
    simp only [RCLike.inner_apply, conj_trivial]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h₁ h₂
  have hfv₀ : 0 ≤ ⟪f, v⟫_ℝ := Lp.inner_nonneg hf₀ hv
  rw [← Lp.coeFn_le]
  filter_upwards [hprim v hv, hfB, hf₁, Lp.coeFn_smul (ρ / B ^ 2 * ⟪f, v⟫_ℝ) f] with x h₁ h₂ h₃ h₄
  rw [h₄, Pi.smul_apply, smul_eq_mul]
  refine le_trans ?_ h₁
  calc
    _ ≤ ρ / B ^ 2 * (B * ∫ y, v y ∂μ) * B := by
      have hi := hfv₀.trans hfv
      exact mul_le_mul (by gcongr) h₂ h₃ (by positivity)
    _ = _ := by field_simp

end Abstract

section Kernel

variable {𝕜 : Type*} [RCLike 𝕜] {k : X → X → ℝ} {f : X → ℝ} {B r ρ : ℝ} {L : ℕ}

/-- Uniform primitivity, stated for bounded functions, extends to `L²`. -/
-- leanbrowse: supporting = primitivity in L²
@[blueprint "lem:primitive-l2"
  (title := /-- Primitivity on L² -/)
  (statement := /-- Let $\mu$ be finite, $k\in L^2(\mu\otimes\mu)$ non-negative, and uniformly primitive with constants $\rho$, $L$ as in \cref{def:kernel-function-primitive}. Then $T_k^Lu\ge\rho\int u\,d\mu$ almost everywhere for every $u\ge0$ in $L^2(\mu)$. -/)
  (proof := /-- Apply the hypothesis to $\min(u,n)$, using \cref{lem:integral-operator-pow}, \cref{lem:integral-operator-positive} and \cref{lem:positive-powers}. The iterates lie in $L^2$ by \cref{lem:integral-transform-iterate}. Let $n\to\infty$ by dominated convergence. -/)
  (latexEnv := "lemma")]
theorem integral_le_integralOperator_pow_apply [IsFiniteMeasure μ]
    (hk : MemLp (uncurry k) 2 (μ.prod μ)) (hk₀ : ∀ x y, 0 ≤ k x y)
    (hprim : IsUniformlyPrimitive μ k ρ L)
    {u : Lp ℝ 2 μ} (hu : 0 ≤ u) :
    ∀ᵐ x ∂μ, ρ * ∫ y, u y ∂μ ≤ (integralOperator ℝ μ k ^ L) u x := by
  have hum : Measurable u := (Lp.stronglyMeasurable u).measurable
  have hu₁ := (Lp.coeFn_nonneg u).2 hu
  let v (n : ℕ) (x : X) : ℝ := min (max (u x) 0) n
  have hv₀ (n x) : 0 ≤ v n x := le_min (le_max_right _ _) n.cast_nonneg
  have hvm (n) : Measurable (v n) := (hum.max measurable_const).min measurable_const
  have hvu (n) : ∀ᵐ x ∂μ, v n x ≤ u x := by
    filter_upwards [hu₁] with x hx
    exact (min_le_left _ _).trans (max_le le_rfl hx)
  have hvL (n) : MemLp (v n) 2 μ :=
    MemLp.of_bound (hvm n).aestronglyMeasurable n (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hv₀ n x)]; exact min_le_right _ _)
  have hn (n : ℕ) : ∀ᵐ x ∂μ, ρ * ∫ y, v n y ∂μ ≤ (integralOperator ℝ μ k ^ L) u x := by
    have h₁ : 0 ≤ (integralOperator ℝ μ k ^ L) (u - (hvL n).toLp _) := by
      refine pow_apply_nonneg (fun _ ↦ integralOperator_nonneg hk₀) L (sub_nonneg.2 ?_)
      rw [← Lp.coeFn_le]
      filter_upwards [(hvL n).coeFn_toLp, hvu n] with x h₁ h₂
      rwa [h₁]
    rw [map_sub, sub_nonneg, integralOperator_pow_toLp hk, ← Lp.coeFn_le] at h₁
    filter_upwards [h₁, (memLp_integralTransform_iterate hk (hvL n) L).coeFn_toLp] with x h₂ h₃
    rw [h₃] at h₂
    exact (hprim.le_iterate (v n) (hvm n) (hv₀ n) ⟨n, fun x ↦ min_le_right _ _⟩ x).trans h₂
  have hlim : Tendsto (fun n ↦ ∫ y, v n y ∂μ) atTop (𝓝 (∫ y, u y ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun y ↦ u y)
      (fun n ↦ (hvm n).aestronglyMeasurable) ((Lp.memLp u).integrable one_le_two) (fun n ↦ ?_) ?_
    · filter_upwards [hvu n] with x hx
      rwa [Real.norm_of_nonneg (hv₀ n x)]
    · filter_upwards [hu₁] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈u x⌉₊] with n hn
      have : u x ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      simp only [v]
      rw [max_eq_left (show 0 ≤ u x from hx), min_eq_left this]
  filter_upwards [ae_all_iff.2 hn] with x hx
  exact le_of_tendsto (hlim.const_mul ρ) (.of_forall hx)

/-- Orthogonality to a real function passes to real and imaginary part. -/
@[blueprint "lem:orthogonal-real-parts"
  (title := /-- Orthogonality of real and imaginary part -/)
  (statement := /-- Let $f\in L^2(\mu;\mathbb R)$, $u\in L^2(\mu;\mathbb K)$ and $\int fu\,d\mu=0$. Then $Au\perp f$ for every real linear $A\colon\mathbb K\to\mathbb R$. -/)
  (proof := /-- Pull $A$ out of the integral. -/)
  (latexEnv := "lemma")]
private theorem inner_compLp_eq_zero (hf : MemLp f 2 μ) {u : Lp 𝕜 2 μ}
    (hu : ∫ x, (f x : 𝕜) * u x ∂μ = 0) (A : 𝕜 →L[ℝ] ℝ) :
    ⟪hf.toLp f, A.compLp u⟫_ℝ = 0 := by
  have h : ∫ x, f x • u x ∂μ = 0 := by simpa only [RCLike.real_smul_eq_coe_mul] using hu
  have hi : Integrable (fun x ↦ f x • u x) μ :=
    memLp_one_iff_integrable.1 (hf.smul (Lp.memLp u))
  rw [L2.inner_def, ← map_zero A, ← h, ← A.integral_comp_comm hi]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, A.coeFn_compLp u] with x h₁ h₂
  rw [h₁, h₂]
  simp [mul_comm]

/-- Spectral gap for a symmetric non-negative kernel, a power of which is bounded below. -/
@[blueprint "thm:gap-primitive-kernel"
  (title := /-- Spectral gap for primitive kernels -/)
  (statement := /-- Let $\mu$ be finite and $k\in L^2(\mu\otimes\mu)$ symmetric, non-negative and uniformly primitive with constants $\rho$, $L$ as in \cref{def:kernel-function-primitive}. Let $0\le f\le B$, $\int f^2=1$ and $kf=rf$ almost everywhere with $r>0$. Then $\|T_ku\|\le\bigl(1-\frac{\rho}{B^2Lr^L}\bigr)r\|u\|$ for every $u\in L^2(\mu;\mathbb K)$ with $\int fu\,d\mu=0$. -/)
  (proof := /-- For real $u$ combine \cref{thm:gap-primitive-operator} with \cref{lem:primitive-l2} and \cref{lem:integral-operator-symmetric}. For complex $u$ use \cref{lem:orthogonal-real-parts} and \cref{lem:integral-operator-real-parts}. -/)
  (latexEnv := "theorem")]
theorem norm_integralOperator_apply_le_of_primitive [IsFiniteMeasure μ]
    (hk : MemLp (uncurry k) 2 (μ.prod μ)) (hk₀ : ∀ x y, 0 ≤ k x y)
    (hsymm : ∀ x y, k x y = k y x) (hprim : IsUniformlyPrimitive μ k ρ L)
    (hf : MemLp f 2 μ) (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f x) (hfB : ∀ᵐ x ∂μ, f x ≤ B)
    (hf₁ : ∫ x, f x ^ 2 ∂μ = 1) (hr : 0 < r)
    (hkf : ∀ᵐ x ∂μ, ∫ y, k x y * f y ∂μ = r * f x)
    {u : Lp 𝕜 2 μ} (hu : ∫ x, (f x : 𝕜) * u x ∂μ = 0) :
    ‖integralOperator 𝕜 μ k u‖ ≤ (1 - ρ / (B ^ 2 * L * r ^ L)) * r * ‖u‖ := by
  have hn : ‖hf.toLp f‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Lp.norm_sq_eq_integral, one_pow, ← hf₁]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  have hTf : integralOperator ℝ μ k (hf.toLp f) = r • hf.toLp f := by
    rw [integralOperator_toLp hk, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ hkf
  have h₀ : 0 ≤ hf.toLp f := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [hf.coeFn_toLp, hf₀] with x h₁ h₂
    rwa [h₁]
  have hB : ∀ᵐ x ∂μ, hf.toLp f x ≤ B := by
    filter_upwards [hf.coeFn_toLp, hfB] with x h₁ h₂
    rwa [h₁]
  have key (v : Lp ℝ 2 μ) (hv : ⟪hf.toLp f, v⟫_ℝ = 0) :
      ‖integralOperator ℝ μ k v‖ ≤ (1 - ρ / (B ^ 2 * L * r ^ L)) * r * ‖v‖ :=
    Lp.norm_apply_le_of_integral_le_pow_apply (isSymmetric_integralOperator hsymm) hn h₀ hB hr
      hTf hprim.ne_zero hprim.pos (fun _ ↦ integral_le_integralOperator_pow_apply hk hk₀ hprim) hv
  have hre := key _ (inner_compLp_eq_zero hf hu RCLike.reCLM)
  have him := key _ (inner_compLp_eq_zero hf hu RCLike.imCLM)
  rcases eq_or_ne u 0 with rfl | hu₀
  · simp
  refine norm_integralOperator_apply_le_of_real ?_ u hre him
  by_contra! hc
  have h₁ : ‖(RCLike.reCLM (K := 𝕜)).compLp u‖ = 0 := by
    nlinarith [norm_nonneg (integralOperator ℝ μ k ((RCLike.reCLM (K := 𝕜)).compLp u)),
      norm_nonneg ((RCLike.reCLM (K := 𝕜)).compLp u)]
  have h₂ : ‖(RCLike.imCLM (K := 𝕜)).compLp u‖ = 0 := by
    nlinarith [norm_nonneg (integralOperator ℝ μ k ((RCLike.imCLM (K := 𝕜)).compLp u)),
      norm_nonneg ((RCLike.imCLM (K := 𝕜)).compLp u)]
  have h := Lp.norm_sq_eq_re_add_im u
  rw [h₁, h₂] at h
  exact hu₀ (norm_eq_zero.1 (by simpa using h))

/-- A kernel function bounded below by `ρ > 0` is uniformly primitive with `L = 1`. -/
-- leanbrowse: supporting = kernels bounded below
@[blueprint "lem:minorised-kernel"
  (title := /-- Kernels bounded below are primitive -/)
  (statement := /-- Let $\mu$ be finite and $k\ge\rho>0$ with integrable rows. Then $k$ satisfies \cref{def:kernel-function-primitive} with constants $\rho$ and $L=1$. -/)
  (proof := /-- Monotonicity of the integral. -/)
  (latexEnv := "lemma")]
theorem isUniformlyPrimitive_of_le [IsFiniteMeasure μ] (hρ : 0 < ρ) (hkρ : ∀ x y, ρ ≤ k x y)
    (hrow : ∀ x, Integrable (k x) μ) : IsUniformlyPrimitive μ k ρ 1 := by
  refine ⟨hρ, one_ne_zero, ?_⟩
  rintro v hv hv₀ ⟨C, hC⟩ x
  have hvb (y : X) : ‖v y‖ ≤ C := by rw [Real.norm_of_nonneg (hv₀ y)]; exact hC y
  have hvi : Integrable v μ := .of_bound hv.aestronglyMeasurable C (.of_forall hvb)
  rw [iterate_one, integralTransform, ← integral_const_mul]
  exact integral_mono (hvi.const_mul ρ)
    ((hrow x).mul_bdd hv.aestronglyMeasurable (.of_forall hvb))
    fun y ↦ mul_le_mul_of_nonneg_right (hkρ x y) (hv₀ y)

end Kernel

end MeasureTheory

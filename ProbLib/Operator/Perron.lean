/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import ProbLib.Operator.Basic

import Architect
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import ProbLib.Operator.HilbertSchmidt
import ProbLib.Operator.SchurTest
import ProbLib.Operator.SpectralGap
import ProbLib.Operator.Symmetric

/-!
# Perron eigenfunctions of positive integral operators

Let `k` be a symmetric non-negative kernel function on a probability space with `L²` rows bounded by
`M`, whose `L`-th iterate is bounded below by `ρ` times the mean. The norm of its integral operator
is a simple eigenvalue. The eigenfunction is bounded above and below, and there is a spectral gap,
with constants that depend on `M`, `ρ` and `L` only.

## Main statements

* `IsCompactOperator.exists_norm_eigenvalue_eq_norm`: a non-zero compact symmetric operator has an
  eigenvalue of modulus `‖T‖`.
* `MeasureTheory.Lp.exists_eigenvector_norm_of_isCompactOperator`: the norm of a compact, symmetric,
  positivity preserving operator is an eigenvalue with a non-negative eigenvector.
* `MeasureTheory.HasL2Rows.exists_perron_eigenfunction`: the eigenfunction and its bounds.
* `MeasureTheory.HasL2Rows.norm_integralOperator_apply_le`: the gap.
* `MeasureTheory.HasL2Rows.exists_ae_eq_const_mul_of_eigenvector`: simplicity.

These are the general statements behind Lemmas 5.5 and 5.6 of the reference.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019]
-/

public section

noncomputable section

open Function Filter Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Compact positivity preserving operators -/

/-- A non-zero compact symmetric operator has an eigenvalue of modulus `‖T‖`. -/
@[blueprint "lem:compact-extremal-eigenvalue"
  (title := /-- Extremal eigenvalue of a compact operator -/)
  (statement := /-- If $T\ne0$ is compact and symmetric on a real or complex Hilbert space, there are $c$ with $|c|=\|T\|$ and $u\ne0$ with $Tu=cu$. -/)
  (proof := /-- The spectral radius is $\|T\|$ and is attained on the compact spectrum. Non-zero points of the spectrum are eigenvalues by the Fredholm alternative. -/)
  (latexEnv := "lemma")]
theorem IsCompactOperator.exists_norm_eigenvalue_eq_norm {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] {T : E →L[𝕜] E}
    (hT : IsCompactOperator T) (hs : T.IsSymmetric) (h₀ : T ≠ 0) :
    ∃ (c : 𝕜) (u : E), ‖c‖ = ‖T‖ ∧ u ≠ 0 ∧ T u = c • u := by
  have hne : (spectrum 𝕜 T).Nonempty := by
    by_contra h
    refine h₀ ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hT hs).1
      fun c hc ↦ ?_)
    by_contra hc₀
    exact h ⟨c, (hT.hasEigenvalue_iff_mem_spectrum hc₀).1 hc⟩
  obtain ⟨c, hc, hcn⟩ := exists_eNorm_spectrum_eq_spectralRadius_of_nonempty hne
  rw [T.spectralRadius_eq_eNorm hs.isSelfAdjoint] at hcn
  have hcn' : ‖c‖ = ‖T‖ := eNorm_eq_iff_norm_eq.1 hcn
  have hc₀ : c ≠ 0 := by
    rintro rfl
    exact h₀ (norm_eq_zero.1 (by simpa using hcn'.symm))
  obtain ⟨u, hu⟩ := ((hT.hasEigenvalue_iff_mem_spectrum hc₀).2 hc).exists_hasEigenvector
  exact ⟨c, u, hcn', hu.2, hu.apply_eq_smul⟩

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Perron eigenvector**: the norm of a non-zero compact, symmetric, positivity preserving
operator on `L²` is an eigenvalue with a non-negative eigenvector. The measure is arbitrary. -/
@[blueprint "thm:perron-compact"
  (title := /-- Perron eigenvector of a compact positive operator -/)
  (statement := /-- Let $\mu$ be any measure and $T\ne0$ a compact, symmetric, positivity preserving operator on $L^2(\mu;\mathbb R)$. Then there is $f\ge0$ with $\|f\|=1$ and $Tf=\|T\|f$. -/)
  (proof := /-- Take $c,u$ from \cref{lem:compact-extremal-eigenvalue}. By \cref{lem:positive-operator-abs}, $\|T\||u|=|Tu|\le T|u|$. Since $\|T|u|\|\le\|T\|\|u\|$, \cref{lem:l2-inner-nonneg} forces equality, and $f=|u|/\|u\|$. -/)
  (latexEnv := "theorem")]
theorem Lp.exists_eigenvector_norm_of_isCompactOperator {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hT : IsCompactOperator T) (hs : T.IsSymmetric) (hpos : ∀ u, 0 ≤ u → 0 ≤ T u) (h₀ : T ≠ 0) :
    ∃ f : Lp ℝ 2 μ, 0 ≤ f ∧ ‖f‖ = 1 ∧ T f = ‖T‖ • f := by
  obtain ⟨c, u, hc, hu, hTu⟩ := hT.exists_norm_eigenvalue_eq_norm hs h₀
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have h₁ : ‖T‖ • |u| ≤ T |u| := by
    have h : |c • u| = ‖T‖ • |u| := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_abs (c • u), Lp.coeFn_smul c u, Lp.coeFn_abs u,
        Lp.coeFn_smul ‖T‖ |u|] with x h₁ h₂ h₃ h₄
      rw [h₁, h₂, h₄, Pi.smul_apply, Pi.smul_apply, h₃, smul_eq_mul, smul_eq_mul, abs_mul,
        ← Real.norm_eq_abs c, hc]
    rw [← h, ← hTu]
    exact Lp.abs_apply_le_of_abs_le hpos le_rfl
  have h₂ : ‖T |u|‖ ≤ ‖‖T‖ • |u|‖ := by
    rw [norm_smul, norm_norm]
    exact T.le_opNorm _
  have h₃ : T |u| = ‖T‖ • |u| := by
    have ha : 0 ≤ ‖T‖ • |u| := by
      rw [← Lp.coeFn_nonneg]
      filter_upwards [Lp.coeFn_smul ‖T‖ |u|, (Lp.coeFn_nonneg |u|).2 (abs_nonneg u)] with x h₁ h₂
      rw [h₁]
      exact mul_nonneg (norm_nonneg T) h₂
    have h := norm_add_sq_real (‖T‖ • |u|) (T |u| - ‖T‖ • |u|)
    rw [add_sub_cancel] at h
    have h' := Lp.inner_nonneg ha (sub_nonneg.2 h₁)
    have h'' := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (T |u| - ‖T‖ • |u|)]))
  refine ⟨‖u‖⁻¹ • |u|, ?_, ?_, ?_⟩
  · rw [← Lp.coeFn_nonneg]
    filter_upwards [Lp.coeFn_smul ‖u‖⁻¹ |u|, (Lp.coeFn_nonneg |u|).2 (abs_nonneg u)] with x h₁ h₂
    rw [h₁]
    exact mul_nonneg (inv_nonneg.2 (norm_nonneg u)) h₂
  · rw [norm_smul, norm_abs_eq_norm, norm_inv, norm_norm, inv_mul_cancel₀ hu'.ne']
  · rw [map_smul, h₃, smul_comm]

/-! ### Kernels -/

/-- A measurable function with `∫ f² = 1` is square integrable. -/
-- leanbrowse: supporting = normalisation
@[blueprint "lem:normalised-memlp"
  (title := /-- Normalised functions are square integrable -/)
  (statement := /-- If $f$ is measurable and $\int f^2\,d\mu=1$, then $f\in L^2(\mu)$. -/)
  (proof := /-- Otherwise the Bochner integral would be $0$. -/)
  (latexEnv := "lemma")]
theorem memLp_two_of_integral_sq_eq_one {f : X → ℝ} (hfm : Measurable f)
    (hf₁ : ∫ x, f x ^ 2 ∂μ = 1) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).2 <| by
    by_contra h
    rw [integral_undef h] at hf₁
    exact zero_ne_one hf₁

variable {𝕜 : Type*} [RCLike 𝕜] {k : X → X → ℝ} {M : ℝ≥0} {r ρ : ℝ} {L : ℕ} {f : X → ℝ}

/-- Upper bound for a normalised eigenfunction, at every point. -/
@[blueprint "lem:eigenfunction-upper"
  (title := /-- Upper bound for eigenfunctions -/)
  (statement := /-- Let $k$ satisfy \cref{def:l2-rows}, $\int f^2=1$, $r>0$ and $(kf)(x)=rf(x)$ for every $x$. Then $f(x)\le M/r$ for every $x$. -/)
  (proof := /-- This is \cref{lem:l2-to-sup} applied to $f$. -/)
  (latexEnv := "lemma")]
theorem HasL2Rows.apply_le_of_eigenfunction (hk : HasL2Rows μ k M) (hf : MemLp f 2 μ)
    (hf₁ : ∫ x, f x ^ 2 ∂μ = 1) (hr : 0 < r) (hkf : ∀ x, ∫ y, k x y * f y ∂μ = r * f x) (x : X) :
    f x ≤ M / r := by
  have hn : (eLpNorm f 2 μ).toReal = 1 := by
    rw [← Lp.norm_toLp f hf, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Lp.norm_sq_eq_integral,
      one_pow, ← hf₁]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  have h := hk.norm_integralTransform_le hf x
  rw [hn, mul_one] at h
  rw [le_div_iff₀ hr, mul_comm, ← hkf x]
  exact (le_abs_self _).trans h

/-- Iterates of the integral transform on an eigenfunction. -/
@[blueprint "lem:eigenfunction-iterate"
  (title := /-- Iterates on an eigenfunction -/)
  (statement := /-- If $(kf)(x)=rf(x)$ for every $x$, then $k^nf=r^nf$ at every point. -/)
  (proof := /-- Induction. -/)
  (latexEnv := "lemma")]
private theorem iterate_eigenfunction (hkf : ∀ x, ∫ y, k x y * f y ∂μ = r * f x) (n : ℕ) :
    (integralTransform μ k)^[n] f = fun x ↦ r ^ n * f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    ext x
    simp only [integralTransform, smul_eq_mul]
    rw [pow_succ, mul_assoc, ← hkf x, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by ring)

variable [IsProbabilityMeasure μ]

/-- Pointwise lower bound for a normalised non-negative eigenfunction of a primitive kernel. -/
@[blueprint "lem:eigenfunction-lower"
  (title := /-- Lower bound for eigenfunctions -/)
  (statement := /-- Let $\mu$ be a probability measure, $k$ as in \cref{def:l2-rows} and uniformly primitive with constants $\rho$, $L$ as in \cref{def:kernel-function-primitive}. If $f\ge0$, $\int f^2=1$, $r>0$ and $(kf)(x)=rf(x)$ for every $x$, then $f(x)\ge\dfrac{\rho r}{Mr^L}$ for every $x$. -/)
  (proof := /-- By \cref{lem:eigenfunction-upper}, $1=\int f^2\le\frac Mr\int f$. By \cref{lem:eigenfunction-iterate}, $r^Lf(x)=(k^Lf)(x)\ge\rho\int f\ge\rho r/M$. -/)
  (latexEnv := "lemma")]
theorem HasL2Rows.le_apply_of_eigenfunction (hk : HasL2Rows μ k M)
    (hprim : IsUniformlyPrimitive μ k ρ L)
    (hfm : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) (hf : MemLp f 2 μ)
    (hf₁ : ∫ x, f x ^ 2 ∂μ = 1) (hr : 0 < r) (hkf : ∀ x, ∫ y, k x y * f y ∂μ = r * f x) (x : X) :
    ρ * r / (M * r ^ L) ≤ f x := by
  have hρ := hprim.pos
  have hB := hk.apply_le_of_eigenfunction hf hf₁ hr hkf
  have hfi : Integrable f μ := hf.integrable one_le_two
  have h₁ : 1 ≤ M / r * ∫ y, f y ∂μ := by
    rw [← hf₁, ← integral_const_mul]
    refine integral_mono hf.integrable_sq (hfi.const_mul _) fun y ↦ ?_
    simp only [sq]
    exact mul_le_mul_of_nonneg_right (hB y) (hf₀ y)
  have hM : 0 < (M : ℝ) := by
    refine M.coe_nonneg.lt_of_ne' fun h ↦ ?_
    rw [h, zero_div, zero_mul] at h₁
    exact absurd h₁ (by norm_num)
  have h₂ := hprim.le_iterate f hfm hf₀ ⟨_, hB⟩ x
  rw [iterate_eigenfunction hkf] at h₂
  have h₃ : r / M ≤ ∫ y, f y ∂μ := by
    rw [div_le_iff₀ hM]
    rw [div_mul_eq_mul_div, le_div_iff₀ hr] at h₁
    linarith
  rw [div_le_iff₀ (by positivity)]
  calc
    ρ * r = M * (ρ * (r / M)) := by field_simp
    _ ≤ M * (r ^ L * f x) := by
      refine mul_le_mul_of_nonneg_left ?_ hM.le
      exact (mul_le_mul_of_nonneg_left h₃ hρ.le).trans h₂
    _ = _ := by ring

/-- Lower bound for the norm of the operator of a primitive kernel. -/
@[blueprint "lem:primitive-norm-lower"
  (title := /-- Lower bound for the norm -/)
  (statement := /-- Let $\mu$ be a probability measure, $k$ as in \cref{def:l2-rows} and uniformly primitive with constants $\rho$, $L$ as in \cref{def:kernel-function-primitive}. Then $\|T_k\|^L\ge\rho$. -/)
  (proof := /-- Test with the constant function: $\rho\le\langle1,T_k^L1\rangle\le\|T_k\|^L$, by \cref{lem:integral-operator-pow}. The field does not matter by \cref{lem:integral-operator-norm-real}. -/)
  (latexEnv := "lemma")]
theorem HasL2Rows.le_norm_integralOperator_pow (hk : HasL2Rows μ k M)
    (hprim : IsUniformlyPrimitive μ k ρ L) :
    ρ ≤ ‖integralOperator 𝕜 μ k‖ ^ L := by
  rw [norm_integralOperator_eq_real]
  have h1 : MemLp (fun _ : X ↦ (1 : ℝ)) 2 μ := memLp_const 1
  have hn : ‖h1.toLp _‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Lp.norm_sq_eq_integral,
      integral_congr_ae (g := fun _ ↦ (1 : ℝ)) (h1.coeFn_toLp.mono fun _ _ ↦ by simp)]
    simp
  have hit := memLp_integralTransform_iterate hk.memLp_uncurry h1 L
  have h : ρ ≤ ⟪h1.toLp _, (integralOperator ℝ μ k ^ L) (h1.toLp _)⟫_ℝ := by
    rw [integralOperator_pow_toLp hk.memLp_uncurry, L2.inner_def]
    calc
      ρ = ∫ _, ρ ∂μ := by simp
      _ ≤ ∫ x, (integralTransform μ k)^[L] (fun _ ↦ (1 : ℝ)) x ∂μ :=
        integral_mono (integrable_const ρ) (hit.integrable one_le_two) fun x ↦ by
          simpa using hprim.le_iterate (fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one)
            ⟨1, fun _ ↦ le_rfl⟩ x
      _ = _ := by
        refine integral_congr_ae ?_
        filter_upwards [h1.coeFn_toLp, hit.coeFn_toLp] with x h₁ h₂
        rw [h₁, h₂]
        simp
  refine h.trans ((real_inner_le_norm _ _).trans ?_)
  rw [hn, one_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [hn, mul_one]
  exact norm_pow_le' _ (Nat.pos_of_ne_zero hprim.ne_zero)

/-- The operator of a primitive kernel is not zero. -/
-- leanbrowse: supporting = positivity of the norm
@[blueprint "lem:primitive-norm-pos"
  (title := /-- The norm is positive -/)
  (statement := /-- In the setting of \cref{lem:primitive-norm-lower}, $\|T_k\|>0$. -/)
  (proof := /-- By \cref{lem:primitive-norm-lower}, $\|T_k\|^L\ge\rho>0$. -/)
  (latexEnv := "lemma")]
theorem HasL2Rows.norm_integralOperator_pos (hk : HasL2Rows μ k M)
    (hprim : IsUniformlyPrimitive μ k ρ L) :
    0 < ‖integralOperator 𝕜 μ k‖ :=
  (norm_nonneg _).lt_of_ne' fun h ↦ by
    have := hk.le_norm_integralOperator_pow (𝕜 := 𝕜) hprim
    rw [h, zero_pow hprim.ne_zero] at this
    exact absurd hprim.pos (not_lt.2 this)

/-- Comparison of the constants in terms of `r` with those in terms of `M`, `ρ` and `L`. -/
@[blueprint "lem:perron-constants"
  (title := /-- Uniform constants -/)
  (statement := /-- If $0<r\le M$, $\rho>0$, $L\ge1$ and $\rho\le r^L$, then $\frac{\rho^2}{M^{2L}}\le\frac{\rho r}{Mr^L}$, $\frac Mr\le\frac{M^L}\rho$ and $\frac{\rho^3}{LM^{3L}}\le\frac{\rho}{(M/r)^2Lr^L}$. -/)
  (proof := /-- Use $\rho\le rM^{L-1}$ and $r\le M$. -/)
  (latexEnv := "lemma")]
private theorem constants {r M ρ : ℝ} (n : ℕ) (hr : 0 < r) (hrM : r ≤ M) (hρ : 0 < ρ)
    (h : ρ ≤ r ^ (n + 1)) :
    ρ ^ 2 / M ^ (2 * (n + 1)) ≤ ρ * r / (M * r ^ (n + 1)) ∧ M / r ≤ M ^ (n + 1) / ρ ∧
      ρ ^ 3 / ((n + 1 : ℕ) * M ^ (3 * (n + 1))) ≤
        ρ / ((M / r) ^ 2 * (n + 1 : ℕ) * r ^ (n + 1)) := by
  have hM : 0 < M := hr.trans_le hrM
  have h₁ : ρ ≤ r * M ^ n := h.trans (by rw [pow_succ']; gcongr)
  have h₂ : r ^ (n + 1) ≤ M ^ (n + 1) := by gcongr
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = ρ * (M * (ρ * r ^ (n + 1))) := by ring
      _ ≤ ρ * (M * (r * M ^ n * M ^ (n + 1))) := by gcongr
      _ = _ := by ring
  · rw [div_le_div_iff₀ hr hρ]
    calc
      _ ≤ M * (r * M ^ n) := by gcongr
      _ = _ := by ring
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = ρ * (n + 1 : ℕ) * (M / r) ^ 2 * (ρ ^ 2 * r ^ (n + 1)) := by ring
      _ ≤ ρ * (n + 1 : ℕ) * (M / r) ^ 2 * ((r * M ^ n) ^ 2 * M ^ (n + 1)) := by gcongr
      _ = _ := by field_simp; ring

/-- **Perron eigenfunction** of a symmetric, non-negative, uniformly primitive kernel with bounded
`L²` rows: the norm of the operator is an eigenvalue with an eigenfunction that satisfies the
eigenvalue equation at every point and is bounded above and below by constants depending on `M`,
`ρ`, `L` only. -/
@[blueprint "thm:perron-kernel"
  (title := /-- Perron eigenfunction of a primitive kernel -/)
  (statement := /-- Let $\mu$ be a probability measure and $k\ge0$ symmetric with rows bounded by $M$ in the sense of \cref{def:l2-rows}. Let $k$ be uniformly primitive with constants $\rho$, $L$ as in \cref{def:kernel-function-primitive}. Then there is a measurable $f\ge0$ with $\int f^2\,d\mu=1$, $\int k(x,y)f(y)\,\mu(dy)=\|T_k\|f(x)$ and $\dfrac{\rho^2}{M^{2L}}\le f(x)\le\dfrac{M^L}{\rho}$ for every $x\in X$. -/)
  (proof := /-- The operator is compact by \cref{prop:integral-operator-compact} and non-zero by \cref{lem:primitive-norm-pos}, so \cref{thm:perron-compact} gives $g\in L^2$. Set $f=\|T_k\|^{-1}kg$, which is defined at every point. The bounds are \cref{lem:eigenfunction-upper}, \cref{lem:eigenfunction-lower} and \cref{lem:perron-constants}, which applies by \cref{lem:primitive-norm-lower}. -/)
  (latexEnv := "theorem")]
theorem HasL2Rows.exists_perron_eigenfunction (hk : HasL2Rows μ k M) (hk₀ : ∀ x y, 0 ≤ k x y)
    (hsymm : ∀ x y, k x y = k y x) (hprim : IsUniformlyPrimitive μ k ρ L) :
    ∃ f : X → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x ^ 2 ∂μ = 1) ∧
      (∀ x, ∫ y, k x y * f y ∂μ = ‖integralOperator ℝ μ k‖ * f x) ∧
      ∀ x, ρ ^ 2 / M ^ (2 * L) ≤ f x ∧ f x ≤ M ^ L / ρ := by
  set r := ‖integralOperator ℝ μ k‖ with hrdef
  have hr : 0 < r := hk.norm_integralOperator_pos hprim
  obtain ⟨g, hg₀, hg₁, hTg⟩ := Lp.exists_eigenvector_norm_of_isCompactOperator
    (isCompactOperator_integralOperator (𝕜 := ℝ) (μ := μ) (k := k))
    (isSymmetric_integralOperator hsymm) (fun _ ↦ integralOperator_nonneg hk₀) (norm_pos_iff.1 hr)
  have hg₀' := (Lp.coeFn_nonneg g).2 hg₀
  let f (x : X) : ℝ := r⁻¹ * integralTransform μ k g x
  have hfm : Measurable f :=
    (hk.stronglyMeasurable_integralTransform (Lp.aestronglyMeasurable g)).measurable.const_mul _
  have hfg : f =ᵐ[μ] g := by
    have h := coeFn_integralOperator hk.memLp_uncurry g
    rw [hTg] at h
    filter_upwards [h, Lp.coeFn_smul r g] with x h₁ h₂
    simp only [f]
    rw [← h₁, h₂, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hr.ne']
  have hf : MemLp f 2 μ := (memLp_congr_ae hfg).2 (Lp.memLp g)
  have hf₀ (x) : 0 ≤ f x := mul_nonneg (inv_nonneg.2 hr.le)
    (integral_nonneg_of_ae (hg₀'.mono fun y hy ↦ mul_nonneg (hk₀ x y) hy))
  have hkf (x) : ∫ y, k x y * f y ∂μ = r * f x := by
    have h : integralTransform μ k f x = integralTransform μ k g x :=
      congrFun (integralTransform_congr_ae hfg) x
    simp only [f, mul_inv_cancel_left₀ hr.ne']
    exact h
  have hf₁ : ∫ x, f x ^ 2 ∂μ = 1 := by
    rw [← one_pow 2, ← hg₁, Lp.norm_sq_eq_integral]
    exact integral_congr_ae (hfg.mono fun x hx ↦ by simp [hx])
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hprim.ne_zero
  obtain ⟨c₁, c₂, -⟩ := constants n hr hk.norm_integralOperator_le hprim.pos
    (hk.le_norm_integralOperator_pow (𝕜 := ℝ) hprim)
  exact ⟨f, hfm, hf₀, hf₁, hkf, fun x ↦
    ⟨c₁.trans (hk.le_apply_of_eigenfunction hprim hfm hf₀ hf hf₁ hr hkf x),
      (hk.apply_le_of_eigenfunction hf hf₁ hr hkf x).trans c₂⟩⟩

/-- **Uniform spectral gap** of a symmetric, non-negative, uniformly primitive kernel, with a
constant depending on `M`, `ρ`, `L` only. The function `f` is the one of
`exists_perron_eigenfunction`, or any other non-negative normalised eigenfunction for the eigenvalue
`‖T‖`. -/
@[blueprint "thm:gap-uniform"
  (title := /-- Uniform spectral gap -/)
  (statement := /-- In the setting of \cref{thm:perron-kernel}, let $f\ge0$ be measurable with $\int f^2\,d\mu=1$ and $(kf)(x)=\|T_k\|f(x)$ for every $x$. Then $\|T_ku\|\le\Bigl(1-\dfrac{\rho^3}{LM^{3L}}\Bigr)\|T_k\|\,\|u\|$ for every $u\in L^2(\mu;\mathbb K)$ with $\int fu\,d\mu=0$. -/)
  (proof := /-- Use \cref{thm:gap-primitive-kernel} with $B=M/\|T_k\|$ from \cref{lem:eigenfunction-upper}, and \cref{lem:perron-constants}, which applies by \cref{lem:primitive-norm-lower}. -/)
  (latexEnv := "theorem")]
theorem HasL2Rows.norm_integralOperator_apply_le (hk : HasL2Rows μ k M) (hk₀ : ∀ x y, 0 ≤ k x y)
    (hsymm : ∀ x y, k x y = k y x) (hprim : IsUniformlyPrimitive μ k ρ L)
    (hfm : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∫ x, f x ^ 2 ∂μ = 1)
    (hkf : ∀ x, ∫ y, k x y * f y ∂μ = ‖integralOperator ℝ μ k‖ * f x)
    {u : Lp 𝕜 2 μ} (hu : ∫ x, (f x : 𝕜) * u x ∂μ = 0) :
    ‖integralOperator 𝕜 μ k u‖ ≤
      (1 - ρ ^ 3 / (L * M ^ (3 * L))) * ‖integralOperator 𝕜 μ k‖ * ‖u‖ := by
  have hr := hk.norm_integralOperator_pos (𝕜 := ℝ) hprim
  have hf := memLp_two_of_integral_sq_eq_one hfm hf₁
  refine (norm_integralOperator_apply_le_of_primitive hk.memLp_uncurry hk₀ hsymm hprim hf
    (.of_forall hf₀) (.of_forall (hk.apply_le_of_eigenfunction hf hf₁ hr hkf)) hf₁ hr
    (.of_forall hkf) hu).trans ?_
  rw [norm_integralOperator_eq_real (𝕜 := 𝕜)]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hprim.ne_zero
  obtain ⟨-, -, c₃⟩ := constants n hr hk.norm_integralOperator_le hprim.pos
    (hk.le_norm_integralOperator_pow (𝕜 := ℝ) hprim)
  gcongr

/-- The eigenvalue `‖T‖` of a uniformly primitive kernel is simple. -/
@[blueprint "thm:perron-simple"
  (title := /-- The Perron eigenvalue is simple -/)
  (statement := /-- In the setting of \cref{thm:gap-uniform}, if $u\in L^2(\mu;\mathbb K)$ and $T_ku=\|T_k\|u$, then $u=cf$ almost everywhere for some $c\in\mathbb K$. -/)
  (proof := /-- Combine \cref{lem:simple-from-gap} with the gap \cref{thm:gap-uniform}, and \cref{lem:eigenfunction-to-eigenvector}. The function $f$ has norm one by \cref{lem:norm-of-real-one}. -/)
  (latexEnv := "theorem")]
theorem HasL2Rows.exists_ae_eq_const_mul_of_eigenvector (hk : HasL2Rows μ k M)
    (hk₀ : ∀ x y, 0 ≤ k x y) (hsymm : ∀ x y, k x y = k y x) (hprim : IsUniformlyPrimitive μ k ρ L)
    (hfm : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∫ x, f x ^ 2 ∂μ = 1)
    (hkf : ∀ x, ∫ y, k x y * f y ∂μ = ‖integralOperator ℝ μ k‖ * f x) {u : Lp 𝕜 2 μ}
    (hu : integralOperator 𝕜 μ k u = (‖integralOperator 𝕜 μ k‖ : 𝕜) • u) :
    ∃ c : 𝕜, u =ᵐ[μ] fun x ↦ c * f x := by
  have hf := memLp_two_of_integral_sq_eq_one hfm hf₁
  have hr := hk.norm_integralOperator_pos (𝕜 := 𝕜) hprim
  have hM : 0 < (M : ℝ) := hr.trans_le hk.norm_integralOperator_le
  have hL' : 0 < (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hprim.ne_zero
  have hρ := hprim.pos
  have hθ : 0 < ρ ^ 3 / (L * M ^ (3 * L)) := by positivity
  have h := ContinuousLinearMap.eq_smul_of_gap (T := integralOperator 𝕜 μ k)
    (norm_toLp_ofReal_eq_one hf hf₁)
    (integralOperator_toLp_ofReal_eq_smul hk.memLp_uncurry hf
      (.of_forall fun x ↦ by rw [hkf x, ← norm_integralOperator_eq_real (𝕜 := 𝕜)]))
    (mul_lt_of_lt_one_left hr (sub_lt_self 1 hθ))
    (fun v hv ↦ hk.norm_integralOperator_apply_le hk₀ hsymm hprim hfm hf₀ hf₁ hkf
      (by rwa [inner_toLp_ofReal hf] at hv)) hu
  obtain ⟨c, rfl⟩ : ∃ c : 𝕜, u = c • (hf.ofReal (K := 𝕜)).toLp _ := ⟨_, h⟩
  refine ⟨c, ?_⟩
  filter_upwards [Lp.coeFn_smul c ((hf.ofReal (K := 𝕜)).toLp _),
    (hf.ofReal (K := 𝕜)).coeFn_toLp] with x h₁ h₂
  rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]

/-- The hypotheses can be met: the constant kernel `1` is primitive with `ρ = L = M = 1`. -/
example : ∃ f : X → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∫ x, f x ^ 2 ∂μ = 1) ∧
    (∀ x, ∫ y, 1 * f y ∂μ = ‖integralOperator ℝ μ fun _ _ ↦ 1‖ * f x) ∧
    ∀ x, 1 ≤ f x ∧ f x ≤ 1 := by
  have hk : HasL2Rows μ (fun _ _ ↦ (1 : ℝ)) 1 :=
    ⟨measurable_const, fun x ↦ by simp [eLpNorm_const, NeZero.ne]⟩
  simpa using hk.exists_perron_eigenfunction (fun _ _ ↦ zero_le_one) (fun _ _ ↦ rfl)
    (isUniformlyPrimitive_of_le one_pos (fun _ _ ↦ le_rfl) fun _ ↦ integrable_const _)

end MeasureTheory

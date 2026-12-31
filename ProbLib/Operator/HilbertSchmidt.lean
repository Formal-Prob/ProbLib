/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import ProbLib.Operator.Basic

import Architect

/-!
# Hilbert–Schmidt operators are compact

## Main statements

* `isCompactOperator_of_summable_norm_sq`: an operator with `∑ ‖T b i‖² < ∞` for a Hilbert basis `b`
  is compact.
* `MeasureTheory.isCompactOperator_integralOperator`: integral operators on `L²` are compact.
-/

public section

open Function Filter Topology
open scoped ENNReal NNReal InnerProductSpace

section Abstract

variable {ι 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Cauchy–Schwarz inequality for finite parts of the basis expansion. -/
@[blueprint "lem:hilbert-schmidt-tail"
  (title := /-- Tails of the basis expansion -/)
  (statement := /-- Let $(b_i)$ be a Hilbert basis and $t$ a finite set with $\sum_{i\in t}\|Tb_i\|^2\le\varepsilon^2$. Then $\|\sum_{i\in t}\langle b_i,x\rangle Tb_i\|\le\varepsilon\|x\|$. -/)
  (proof := /-- Cauchy–Schwarz and Bessel's inequality. -/)
  (latexEnv := "lemma")]
private theorem norm_sum_inner_smul_le (b : HilbertBasis ι 𝕜 E) (T : E →L[𝕜] F) (t : Finset ι)
    {ε : ℝ} (hε : 0 ≤ ε) (ht : ∑ i ∈ t, ‖T (b i)‖ ^ 2 ≤ ε ^ 2) (x : E) :
    ‖∑ i ∈ t, ⟪b i, x⟫_𝕜 • T (b i)‖ ≤ ε * ‖x‖ := by
  refine (norm_sum_le _ _).trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  simp only [norm_smul]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [mul_pow, mul_comm (ε ^ 2)]
  exact mul_le_mul (b.orthonormal.sum_inner_products_le x) ht
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

/-- An operator with `∑ ‖T b i‖² < ∞` for some Hilbert basis `b` is compact. The target is any
Banach space. -/
@[blueprint "thm:hilbert-schmidt-compact"
  (title := /-- Hilbert–Schmidt operators are compact -/)
  (statement := /-- Let $E$ be a Hilbert space with Hilbert basis $(b_i)$, $F$ a Banach space and $T\colon E\to F$ bounded and linear with $\sum_i\|Tb_i\|^2<\infty$. Then $T$ is compact. -/)
  (proof := /-- By \cref{lem:hilbert-schmidt-tail}, $T$ is the norm limit of the finite rank operators $x\mapsto\sum_{i\in s}\langle b_i,x\rangle Tb_i$. -/)
  (latexEnv := "theorem")]
theorem isCompactOperator_of_summable_norm_sq [CompleteSpace F] (b : HilbertBasis ι 𝕜 E)
    (T : E →L[𝕜] F) (h : Summable fun i ↦ ‖T (b i)‖ ^ 2) : IsCompactOperator T := by
  classical
  let A (s : Finset ι) : E →L[𝕜] F := ∑ i ∈ s, (innerSL 𝕜 (b i)).smulRight (T (b i))
  have hA (s x) : A s x = ∑ i ∈ s, ⟪b i, x⟫_𝕜 • T (b i) := by simp [A]
  have hAc (s : Finset ι) : IsCompactOperator (A s) := by
    have hi (i : ι) : IsCompactOperator ((innerSL 𝕜 (b i)).smulRight (T (b i))) :=
      ((isCompactOperator_id (E := 𝕜)).clm_comp
        (ContinuousLinearMap.toSpanSingleton 𝕜 (T (b i)))).comp_clm (innerSL 𝕜 (b i))
    induction s using Finset.induction_on with
    | empty => exact isCompactOperator_zero
    | insert i s his ih =>
      rw [show A (insert i s) = _ + A s from Finset.sum_insert his]
      exact (hi i).add ih
  refine isCompactOperator_of_tendsto (l := atTop) (F := A) ?_ (.of_forall hAc)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 h ((ε / 2) ^ 2) (by positivity)
  refine ⟨s, fun t hst ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_).trans_lt
    (half_lt_self hε)
  have hsum : HasSum (fun i ↦ ⟪b i, x⟫_𝕜 • T (b i)) (T x) := by
    simpa [HilbertBasis.repr_apply_apply] using (b.hasSum_repr x).mapL T
  refine le_of_tendsto ((hsum.sub_const (A t x)).norm) ?_
  filter_upwards [eventually_ge_atTop t] with t' ht'
  rw [hA, ← Finset.sum_sdiff ht', add_sub_cancel_right]
  refine norm_sum_inner_smul_le b T _ (by positivity) ?_ x
  have := hs (t' \ t) (Finset.disjoint_of_subset_right hst Finset.sdiff_disjoint)
  exact (le_abs_self _).trans this.le

end Abstract

namespace MeasureTheory

variable {X 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] [RCLike 𝕜]
  {k : X → X → ℝ}

/-- Integral operators on `L²` are compact. -/
@[blueprint "prop:integral-operator-compact"
  (title := /-- Integral operators are compact -/)
  (statement := /-- For s-finite $\mu$, the operator $T_k$ of \cref{def:integral-operator} is compact. -/)
  (proof := /-- For a Hilbert basis $(b_i)$ and almost every $x$, Bessel's inequality gives $\sum_i|(T_kb_i)(x)|^2\le\int k(x,y)^2\,\mu(dy)$. Integrate in $x$ and use \cref{thm:hilbert-schmidt-compact}. -/)
  (latexEnv := "proposition")]
theorem isCompactOperator_integralOperator : IsCompactOperator (integralOperator 𝕜 μ k) := by
  by_cases hk : MemLp (uncurry k) 2 (μ.prod μ)
  swap
  · rw [integralOperator, dite_eq_right hk]
    exact isCompactOperator_zero
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 μ)
  have hk2 : Integrable (fun x ↦ ∫ y, k x y ^ 2 ∂μ) μ := hk.integrable_sq.integral_prod_left
  refine isCompactOperator_of_summable_norm_sq b _
    (summable_of_sum_le (fun _ ↦ sq_nonneg _) (c := ∫ x, ∫ y, k x y ^ 2 ∂μ ∂μ) fun s ↦ ?_)
  simp_rw [Lp.norm_sq_eq_integral]
  rw [← integral_finsetSum _ fun i _ ↦ (Lp.memLp _).integrable_norm_pow (by simp)]
  refine integral_mono_ae
    (integrable_finsetSum _ fun i _ ↦ (Lp.memLp _).integrable_norm_pow (by simp)) hk2 ?_
  have hs : ∀ᵐ x ∂μ, ∀ i ∈ s,
      integralOperator 𝕜 μ k (b i) x = integralTransform μ k (b i) x :=
    (ae_ball_iff s.countable_toSet).2 fun i _ ↦ coeFn_integralOperator hk (b i)
  filter_upwards [hs, hk.ae_memLp_row] with x hx hkx
  have hK := hkx.ofReal (K := 𝕜)
  have h₁ (i) (hi : i ∈ s) : integralOperator 𝕜 μ k (b i) x = ⟪hK.toLp _, b i⟫_𝕜 := by
    rw [hx i hi, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hK.coeFn_toLp] with y hy
    rw [hy]
    simp [RCLike.real_smul_eq_coe_mul, mul_comm]
  have h₂ : ‖hK.toLp _‖ ^ 2 = ∫ y, k x y ^ 2 ∂μ := by
    rw [Lp.norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hK.coeFn_toLp] with y hy
    rw [hy]
    simp
  calc
    _ = ∑ i ∈ s, ‖⟪b i, hK.toLp _⟫_𝕜‖ ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [h₁ i hi, norm_inner_symm]
    _ ≤ ‖hK.toLp _‖ ^ 2 := b.orthonormal.sum_inner_products_le _
    _ = _ := h₂

end MeasureTheory

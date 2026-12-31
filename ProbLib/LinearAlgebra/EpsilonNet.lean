/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module


public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

import Architect
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Nets of the unit sphere and operator norms

The unit sphere of a finite-dimensional real normed space of dimension `d` has a `1/2`-net with at
most `5 ^ d` points. The operator norm of a linear map between real or complex inner product spaces is
controlled by its bilinear form on nets, and the operator norm of a symmetric operator by its
quadratic form on one net.

## Main statements

* `exists_finset_half_net`: nets of the unit sphere.
* `ContinuousLinearMap.opNorm_le_of_nets`: operator norm and bilinear form.
* `ContinuousLinearMap.opNorm_le_of_net_of_isSymmetric`: operator norm and quadratic form.

## References

* [R. Vershynin, *High-Dimensional Probability*, §4.2 and §4.4]

## Tags

epsilon-net, operator norm
-/

public section

open Module RCLike
open scoped NNReal InnerProductSpace

/-- The unit sphere of a real normed space of dimension `d` has a `1/2`-net with at most `5 ^ d`
points, all of them on the sphere. In dimension `0` the net is empty. -/
@[blueprint "lem:half-net"
  (title := /-- Nets of the unit sphere -/)
  (statement := /-- Let $E$ be a real normed space of dimension $d<\infty$. There is a set $S$ of at most $5^d$ unit vectors such that every unit vector has distance at most $\frac12$ from $S$. -/)
  (proof := /-- Take a set of unit vectors with mutual distances greater than $\frac12$ of largest cardinality. The cardinality is at most $5^d$ by a volume argument, and by maximality the set is a net. -/)
  (latexEnv := "lemma")]
theorem exists_finset_half_net (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ s : Finset E, (∀ x ∈ s, ‖x‖ = 1) ∧ s.card ≤ 5 ^ finrank ℝ E ∧
      ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ 1 / 2 := by
  set S : Set E := Metric.sphere 0 1
  -- Separated subsets of the sphere have at most `5 ^ d` points.
  have hcard (s : Finset E) (hs : (s : Set E) ⊆ S)
      (hsep : Metric.IsSeparated ((1 / 2 : ℝ≥0) : ENNReal) (s : Set E)) :
      s.card ≤ 5 ^ finrank ℝ E := by
    classical
    have h2 : Function.Injective fun x : E ↦ (2 : ℝ) • x := smul_right_injective E two_ne_zero
    rw [← Finset.card_image_of_injective s h2]
    refine Besicovitch.card_le_of_separated _ ?_ ?_
    · simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      intro x hx
      simp [norm_smul, mem_sphere_zero_iff_norm.1 (hs hx)]
    · simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      intro x hx y hy hxy
      have h : ((1 / 2 : ℝ≥0) : ENNReal) < edist x y := hsep hx hy fun h ↦ hxy (by rw [h])
      rw [eDist_nnDist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnDist, dist_eq_norm] at h
      push_cast at h
      rw [← smul_sub, norm_smul, Real.norm_two]
      linarith
  have hpack : Metric.packingNumber (1 / 2) S ≤ ((5 ^ finrank ℝ E : ℕ) : ℕ∞) := by
    refine iSup_le fun C ↦ iSup_le fun hC ↦ iSup_le fun hsep ↦ ?_
    by_contra! hlt
    obtain ⟨t, htC, ht⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have htf : t.Finite := Set.finite_of_encard_eq_coe (k := 5 ^ finrank ℝ E + 1)
      (by simpa using ht)
    have h := hcard htf.toFinset (by simpa using htC.trans hC)
      (by rw [htf.coe_toFinset]; exact hsep.mono htC)
    rw [htf.encard_eq_coe_toFinset_card] at ht
    have : htf.toFinset.card = 5 ^ finrank ℝ E + 1 := by exact_mod_cast ht
    omega
  have htop : Metric.packingNumber (1 / 2) S ≠ ⊤ := (hpack.trans_lt (ENat.natCast_lt_top _)).ne
  have hfin : (Metric.maximalSeparatedSet (1 / 2) S).Finite := by
    rw [← Set.encard_ne_top_iff, Metric.encard_maximalSeparatedSet htop]; exact htop
  have hsub := Metric.maximalSeparatedSet_subset (ε := 1 / 2) (A := S)
  refine ⟨hfin.toFinset, fun x hx ↦ mem_sphere_zero_iff_norm.1 (hsub (hfin.mem_toFinset.1 hx)), ?_,
    fun x hx ↦ ?_⟩
  · exact hcard _ (by simpa using hsub)
      (by rw [hfin.coe_toFinset]; exact Metric.isSeparated_maximalSeparatedSet)
  · obtain ⟨y, hy, hxy⟩ := Metric.isCover_maximalSeparatedSet htop (mem_sphere_zero_iff_norm.2 hx)
    refine ⟨y, hfin.mem_toFinset.2 hy, ?_⟩
    have h : edist x y ≤ ((1 / 2 : ℝ≥0) : ENNReal) := hxy
    rw [eDist_nnDist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnDist, dist_eq_norm] at h
    simpa using h

section Deterministic

variable {𝕜 E G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- The operator norm is controlled by the bilinear form on two nets: if `s` is an `ε`-net and `t` a
`δ`-net of the unit sphere, then `(1 - ε) * (1 - δ) * ‖A‖` is at most the supremum of
`re ⟪x, A y⟫` over `x ∈ s` and `y ∈ t`. For `ε = δ = 1 / 2` the constant is `4`. -/
@[blueprint "lem:norm-from-nets"
  (title := /-- Operator norm and bilinear form on nets -/)
  (statement := /-- Let $S\subset G$ be an $\varepsilon$-net and $T\subset E$ a $\delta$-net of the unit spheres of two real or complex inner product spaces, where $\varepsilon<1$ and $0\le\delta<1$. Let $A\colon E\to G$ be linear and bounded, and $\operatorname{Re}\langle x,Ay\rangle\le\tau$ for $x\in S$, $y\in T$, where $\tau\ge0$. Then $\|A\|\le\tau/((1-\varepsilon)(1-\delta))$. -/)
  (proof := /-- For $z\in G$ and $x\in S$ with $\|z/\|z\|-x\|\le\varepsilon$ we get $\operatorname{Re}\langle x,z\rangle\ge(1-\varepsilon)\|z\|$. Hence $(1-\varepsilon)\|Ay\|\le\tau$ for $y\in T$. For a unit vector $y'$ and $y\in T$ with $\|y'-y\|\le\delta$ this gives $\|Ay'\|\le\tau/(1-\varepsilon)+\delta\|A\|$. -/)
  (latexEnv := "lemma")]
theorem ContinuousLinearMap.opNorm_le_of_nets (A : E →L[𝕜] G) {s : Set G} {t : Set E} {ε δ : ℝ}
    (hε : ε < 1) (hδ₀ : 0 ≤ δ) (hδ : δ < 1) (hs : ∀ x : G, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε)
    (ht : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ t, ‖x - y‖ ≤ δ) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ x ∈ s, ∀ y ∈ t, re ⟪x, A y⟫_𝕜 ≤ τ) : ‖A‖ ≤ τ / ((1 - ε) * (1 - δ)) := by
  have hε' : 0 < 1 - ε := sub_pos.2 hε
  have hδ' : 0 < 1 - δ := sub_pos.2 hδ
  have h₁ (y : E) (hy : y ∈ t) : ‖A y‖ ≤ τ / (1 - ε) := by
    set z := A y
    rcases eq_or_ne z 0 with hz | hz
    · rw [hz, norm_zero]; positivity
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    obtain ⟨x, hx, hzx⟩ := hs (((‖z‖⁻¹ : ℝ) : 𝕜) • z) (by
      rw [norm_smul, norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hz'.ne'])
    have e : re ⟪((‖z‖⁻¹ : ℝ) : 𝕜) • z, z⟫_𝕜 = ‖z‖ := by
      rw [inner_smul_left, conj_ofReal, re_ofReal_mul, inner_self_eq_norm_sq]
      field_simp
    have e' : re ⟪((‖z‖⁻¹ : ℝ) : 𝕜) • z - x, z⟫_𝕜 ≤ ε * ‖z‖ :=
      (re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by gcongr))
    rw [inner_sub_left, map_sub, e] at e'
    rw [le_div_iff₀ hε']
    linarith [h x hx y hy]
  have h₂ : ‖A‖ ≤ τ / (1 - ε) + δ * ‖A‖ := by
    refine A.opNorm_le_of_unit_norm (by positivity) fun y hy ↦ ?_
    obtain ⟨y', hy', hyy⟩ := ht y hy
    calc ‖A y‖ = ‖A y' + A (y - y')‖ := by rw [← map_add, add_sub_cancel]
      _ ≤ ‖A y'‖ + ‖A‖ * ‖y - y'‖ := (norm_add_le _ _).trans (by gcongr; exact A.le_opNorm _)
      _ ≤ τ / (1 - ε) + ‖A‖ * δ := by gcongr; exact h₁ y' hy'
      _ = _ := by ring
  rw [← div_div, le_div_iff₀ hδ']
  linarith

/-- The operator norm of a symmetric operator is controlled by its quadratic form on a net. -/
@[blueprint "lem:norm-from-net-quadratic"
  (title := /-- Operator norm and quadratic form on a net -/)
  (statement := /-- Let $S$ be a set of unit vectors that is a $\frac12$-net of the unit sphere of a real or complex inner product space, and $A$ a bounded symmetric operator with $|\operatorname{Re}\langle Ax,x\rangle|\le\tau$ for $x\in S$, where $\tau\ge0$. Then $\|A\|\le32\tau$. -/)
  (proof := /-- For unit vectors $v$, $x$ we have $\langle Av,v\rangle-\langle Ax,x\rangle=\operatorname{Re}\langle A(v-x),v+x\rangle$. By the parallelogram identity $\|v-x\|\|v+x\|\le\frac{\sqrt{15}}4\le\frac{31}{32}$ when $\|v-x\|\le\frac12$. Take the supremum over $v$, which is $\|A\|$. -/)
  (latexEnv := "lemma")]
theorem ContinuousLinearMap.opNorm_le_of_net_of_isSymmetric (A : E →L[𝕜] E)
    (hA : (A : E →ₗ[𝕜] E).IsSymmetric) {s : Set E} (hs1 : ∀ x ∈ s, ‖x‖ = 1)
    (hs : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ 1 / 2) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : ∀ x ∈ s, |re ⟪A x, x⟫_𝕜| ≤ τ) : ‖A‖ ≤ 32 * τ := by
  have key (v : E) (hv : ‖v‖ = 1) : |re ⟪A v, v⟫_𝕜| ≤ τ + 31 / 32 * ‖A‖ := by
    obtain ⟨x, hx, hvx⟩ := hs v hv
    have hsymm : re ⟪A x, v⟫_𝕜 = re ⟪A v, x⟫_𝕜 := by
      rw [← inner_conj_symm, conj_re]
      exact congrArg re (hA v x).symm
    have e : re ⟪A (v - x), v + x⟫_𝕜 = re ⟪A v, v⟫_𝕜 - re ⟪A x, x⟫_𝕜 := by
      simp only [map_sub, inner_sub_left, inner_add_right, map_add, hsymm]
      ring
    have hp := parallelogram_law_with_norm 𝕜 v x
    rw [hv, hs1 x hx] at hp
    have hprod : ‖v - x‖ * ‖v + x‖ ≤ 31 / 32 := by
      refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
      have h0 := norm_nonneg (v - x)
      have h1 : ‖v - x‖ ^ 2 ≤ 1 / 4 := by nlinarith
      have h2 : ‖v + x‖ ^ 2 = 4 - ‖v - x‖ ^ 2 := by nlinarith
      rw [mul_pow, h2]
      nlinarith
    have hd : |re ⟪A (v - x), v + x⟫_𝕜| ≤ 31 / 32 * ‖A‖ := by
      refine (abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      calc ‖A (v - x)‖ * ‖v + x‖ ≤ ‖A‖ * ‖v - x‖ * ‖v + x‖ := by gcongr; exact A.le_opNorm _
        _ = ‖v - x‖ * ‖v + x‖ * ‖A‖ := by ring
        _ ≤ _ := by gcongr
    have := h x hx
    rw [e] at hd
    rw [abs_le] at hd this ⊢
    constructor <;> linarith
  have hle : ‖A‖ ≤ τ + 31 / 32 * ‖A‖ := by
    refine (A.norm_eq_iSup_rayleighQuotient hA).trans_le (ciSup_le fun v ↦ ?_)
    rcases eq_or_ne v 0 with rfl | hv
    · simp only [ContinuousLinearMap.rayleighQuotient, norm_zero]
      rw [zero_pow two_ne_zero, div_zero, abs_zero]
      positivity
    have hv' : ((‖v‖⁻¹ : ℝ) : 𝕜) ≠ 0 := by simpa using hv
    have h1 : ‖((‖v‖⁻¹ : ℝ) : 𝕜) • v‖ = 1 := by
      rw [norm_smul, norm_ofReal, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    rw [← A.rayleigh_smul v hv', ContinuousLinearMap.rayleighQuotient, h1, one_pow, div_one]
    exact key _ h1
  linarith

end Deterministic

end

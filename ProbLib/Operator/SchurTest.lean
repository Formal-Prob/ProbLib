/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Operator.Basic
public import ProbLib.Operator.Symmetric

import Architect
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import ProbLib.Analysis.CauchySchwarz

/-!
# The Schur test

If a non-negative symmetric kernel `k` and a function `h > 0` satisfy `k h ≤ c h`, then the integral
operator of `k` has norm at most `c` on `L²`.

## Main statements

* `MeasureTheory.lintegral_sq_lintegral_mul_le_of_schur`: the test for two measure spaces with two
  weights.
* `MeasureTheory.norm_integralOperator_le_of_schur`: the test for a symmetric kernel function.
* `MeasureTheory.Lp.opNorm_le_of_apply_le_smul`: the test for a positivity preserving symmetric
  operator, which need not have a kernel. This is Lemma 4.6 of the reference.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019]
-/

public section

noncomputable section

open Function Filter Topology
open scoped ENNReal InnerProductSpace

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- **Schur test** for a non-negative kernel between two measure spaces, with two weights. -/
@[blueprint "thm:schur-test-lintegral"
  (title := /-- Schur test with weights -/)
  (statement := /-- Let $\mu,\nu$ be s-finite, let $k\colon X\times Y\to[0,\infty]$, $p\colon X\to[0,\infty]$ and $q\colon Y\to(0,\infty)$ be measurable with $\int k(x,y)q(y)\,\nu(dy)\le a\,p(x)$ and $\int k(x,y)p(x)\,\mu(dx)\le b\,q(y)$ almost everywhere. Then $\int\bigl(\int k(x,y)u(y)\,\nu(dy)\bigr)^2\mu(dx)\le ab\int u^2\,d\nu$ for every measurable $u\ge0$. -/)
  (proof := /-- By \cref{lem:lintegral-sq-le-mul}, $(ku)^2\le(kq)\cdot k(u^2/q)\le a\,p\cdot k(u^2/q)$. Integrate, exchange the integrals and use the second hypothesis. -/)
  (latexEnv := "theorem")]
theorem lintegral_sq_lintegral_mul_le_of_schur [SFinite μ] [SFinite ν] {k : X → Y → ℝ≥0∞}
    (hk : AEMeasurable (uncurry k) (μ.prod ν)) {p : X → ℝ≥0∞} {q : Y → ℝ≥0∞}
    (hp : AEMeasurable p μ) (hq : AEMeasurable q ν) (hq₀ : ∀ᵐ y ∂ν, q y ≠ 0)
    (hq₁ : ∀ᵐ y ∂ν, q y ≠ ∞) {a b : ℝ≥0∞}
    (h₁ : ∀ᵐ x ∂μ, ∫⁻ y, k x y * q y ∂ν ≤ a * p x)
    (h₂ : ∀ᵐ y ∂ν, ∫⁻ x, k x y * p x ∂μ ≤ b * q y) {u : Y → ℝ≥0∞} (hu : AEMeasurable u ν) :
    ∫⁻ x, (∫⁻ y, k x y * u y ∂ν) ^ 2 ∂μ ≤ a * b * ∫⁻ y, u y ^ 2 ∂ν := by
  have hw : AEMeasurable (fun y ↦ u y ^ 2 * (q y)⁻¹) ν := (hu.pow_const 2).mul hq.inv
  have hF : AEMeasurable (uncurry fun x y ↦ p x * (k x y * (u y ^ 2 * (q y)⁻¹))) (μ.prod ν) :=
    hp.comp_fst.mul (hk.mul hw.comp_snd)
  have hrow : ∀ᵐ x ∂μ, AEMeasurable (k x) ν :=
    hk.aestronglyMeasurable.prodMk_left.mono fun x hx ↦ hx.aemeasurable
  calc
    _ ≤ ∫⁻ x, a * ∫⁻ y, p x * (k x y * (u y ^ 2 * (q y)⁻¹)) ∂ν ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [h₁, hrow] with x hx hkx
      refine (lintegral_sq_le_of_sq_le_mul (hkx.mul hq) (hkx.mul hw) ?_).trans ?_
      · filter_upwards [hq₀, hq₁] with y h0 h1
        refine le_of_eq ?_
        rw [Pi.mul_apply, Pi.mul_apply]
        calc
          _ = (k x y * u y) ^ 2 * (q y * (q y)⁻¹) := by rw [ENNReal.mul_inv_cancel h0 h1, mul_one]
          _ = _ := by ring
      · have e := lintegral_const_mul'' (p x) (hkx.mul hw)
        simp only [Pi.mul_apply] at e ⊢
        rw [e, ← mul_assoc]
        exact mul_le_mul_left hx _
    _ ≤ a * ∫⁻ x, ∫⁻ y, p x * (k x y * (u y ^ 2 * (q y)⁻¹)) ∂ν ∂μ :=
      (lintegral_const_mul'' _ hF.lintegral_prod_right').le
    _ = a * ∫⁻ y, ∫⁻ x, p x * (k x y * (u y ^ 2 * (q y)⁻¹)) ∂μ ∂ν := by
      rw [lintegral_lintegral_swap hF]
    _ ≤ a * ∫⁻ y, b * u y ^ 2 ∂ν := by
      refine mul_le_mul_right (lintegral_mono_ae ?_) a
      filter_upwards [h₂, hq₀, hq₁, hk.prod_swap.aestronglyMeasurable.prodMk_left]
        with y hy h0 h1 hky
      calc
        _ = ∫⁻ x, (k x y * p x) * (u y ^ 2 * (q y)⁻¹) ∂μ := lintegral_congr fun x ↦ by ring
        _ = (∫⁻ x, k x y * p x ∂μ) * (u y ^ 2 * (q y)⁻¹) :=
          lintegral_mul_const'' _ (AEMeasurable.mul hky.aemeasurable hp)
        _ ≤ b * q y * (u y ^ 2 * (q y)⁻¹) := mul_le_mul_left hy _
        _ = b * u y ^ 2 * (q y * (q y)⁻¹) := by ring
        _ = _ := by rw [ENNReal.mul_inv_cancel h0 h1, mul_one]
    _ = _ := by rw [lintegral_const_mul'' _ (hu.pow_const 2), mul_assoc]

/-- **Schur test** for a symmetric kernel: if `h > 0` and `k h ≤ c h`, then the integral operator
has norm at most `c`. The function `h` need not be square integrable. -/
@[blueprint "thm:schur-test"
  (title := /-- Schur test for symmetric kernels -/)
  (statement := /-- Let $\mu$ be s-finite, $k\in L^2(\mu\otimes\mu)$ symmetric and non-negative, and $c\ge0$. If a measurable $h>0$ satisfies $\int k(x,y)h(y)\,\mu(dy)\le c\,h(x)$ for almost every $x$, the integrals being finite, then $\|T_k\|\le c$ on $L^2(\mu;\mathbb K)$. -/)
  (proof := /-- Apply \cref{thm:schur-test-lintegral} with $p=q=h$ and $a=b=c$, and \cref{lem:integral-operator-coe}. -/)
  (latexEnv := "theorem")]
theorem norm_integralOperator_le_of_schur {𝕜 : Type*} [RCLike 𝕜] [SFinite μ] {k : X → X → ℝ}
    (hk : MemLp (uncurry k) 2 (μ.prod μ)) (hk₀ : ∀ x y, 0 ≤ k x y) (hsymm : ∀ x y, k x y = k y x)
    {h : X → ℝ} (hm : AEMeasurable h μ) (h₀ : ∀ᵐ x ∂μ, 0 < h x) {c : ℝ} (hc : 0 ≤ c)
    (hint : ∀ᵐ x ∂μ, Integrable (fun y ↦ k x y * h y) μ)
    (hle : ∀ᵐ x ∂μ, ∫ y, k x y * h y ∂μ ≤ c * h x) :
    ‖integralOperator 𝕜 μ k‖ ≤ c := by
  have h₁ : ∀ᵐ x ∂μ, ∫⁻ y, ENNReal.ofReal (k x y) * ENNReal.ofReal (h y) ∂μ ≤
      ENNReal.ofReal c * ENNReal.ofReal (h x) := by
    filter_upwards [hint, hle] with x hx hx'
    simp_rw [← ENNReal.ofReal_mul (hk₀ x _)]
    rw [← ENNReal.ofReal_mul hc, ← ofReal_integral_eq_lintegral_ofReal hx
      (h₀.mono fun y hy ↦ mul_nonneg (hk₀ x y) hy.le)]
    exact ENNReal.ofReal_le_ofReal hx'
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun u ↦ ?_
  have hu := Lp.aestronglyMeasurable u
  have hs := lintegral_sq_lintegral_mul_le_of_schur
    (k := fun x y ↦ ENNReal.ofReal (k x y)) hk.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    hm.ennreal_ofReal hm.ennreal_ofReal (h₀.mono fun y hy ↦ by simpa using hy)
    (.of_forall fun _ ↦ ENNReal.ofReal_ne_top) h₁ (by simpa only [hsymm] using h₁) hu.eNorm
  have hT := Lp.aestronglyMeasurable (integralOperator 𝕜 μ k u)
  have hTu : eLpNorm (integralOperator 𝕜 μ k u) 2 μ ≤ ENNReal.ofReal c * eLpNorm u 2 μ := by
    rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_two_sq hT, mul_pow, eLpNorm_two_sq hu,
      sq (ENNReal.ofReal c)]
    refine (lintegral_mono_ae ?_).trans hs
    filter_upwards [coeFn_integralOperator hk u] with x hx
    rw [hx]
    gcongr
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y ↦ ?_)
    rw [eNorm_smul, Real.eNorm_eq_ofReal (hk₀ x y)]
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) hTu

/-! ### Positivity preserving operators -/

section Positive

variable {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

/-- A positivity preserving operator respects domination. -/
-- leanbrowse: supporting = domination
@[blueprint "lem:positive-operator-abs"
  (title := /-- Domination under positive operators -/)
  (statement := /-- Let $T$ be linear and positivity preserving on $L^2(\mu;\mathbb R)$. If $|u|\le v$, then $|Tu|\le Tv$. -/)
  (proof := /-- Apply $T$ to $v-u\ge0$ and $v+u\ge0$. -/)
  (latexEnv := "lemma")]
theorem Lp.abs_apply_le_of_abs_le (hpos : ∀ u, 0 ≤ u → 0 ≤ T u) {u v : Lp ℝ 2 μ} (h : |u| ≤ v) :
    |T u| ≤ T v := by
  rw [abs_le'] at h ⊢
  have h₁ := hpos (v - u) (sub_nonneg.2 h.1)
  have h₂ := hpos (v - -u) (sub_nonneg.2 h.2)
  rw [map_sub, sub_nonneg] at h₁ h₂
  exact ⟨h₁, map_neg T u ▸ h₂⟩

/-- The functions dominated by a multiple of a positive `h` are dense. -/
@[blueprint "lem:dominated-dense"
  (title := /-- Functions dominated by a positive function are dense -/)
  (statement := /-- If $h\in L^2(\mu)$ and $h>0$ almost everywhere, then $\{u:|u|\le Ch\text{ for some }C\}$ is dense in $L^2(\mu;\mathbb R)$. -/)
  (proof := /-- The set is a subspace. If $v$ is orthogonal to it, test with $u=\max(\min(v,h),-h)$, which has the sign of $v$, to get $v=0$. -/)
  (latexEnv := "lemma")]
private theorem dense_abs_le {h : Lp ℝ 2 μ} (h₀ : ∀ᵐ x ∂μ, 0 < h x) :
    Dense {u : Lp ℝ 2 μ | ∃ C : ℝ, 0 ≤ C ∧ |u| ≤ C • h} := by
  have hh : 0 ≤ h := (Lp.coeFn_nonneg h).1 (h₀.mono fun x hx ↦ hx.le)
  let S : Submodule ℝ (Lp ℝ 2 μ) :=
    { carrier := {u | ∃ C : ℝ, 0 ≤ C ∧ |u| ≤ C • h}
      zero_mem' := ⟨0, le_rfl, by simp⟩
      add_mem' := by
        rintro u v ⟨C, hC, hu⟩ ⟨D, hD, hv⟩
        exact ⟨C + D, add_nonneg hC hD, (abs_add_le u v).trans (add_smul C D h ▸ add_le_add hu hv)⟩
      smul_mem' := by
        rintro c u ⟨C, hC, hu⟩
        refine ⟨|c| * C, by positivity, ?_⟩
        rw [← Lp.coeFn_le] at hu ⊢
        filter_upwards [hu, Lp.coeFn_abs u, Lp.coeFn_abs (c • u), Lp.coeFn_smul c u,
          Lp.coeFn_smul C h, Lp.coeFn_smul (|c| * C) h] with x h₁ h₂ h₃ h₄ h₅ h₆
        rw [h₂, h₅] at h₁
        rw [h₃, h₄, h₆]
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc] at h₁ ⊢
        gcongr }
  change Dense (S : Set (Lp ℝ 2 μ))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v hv
  have hu : (v ⊓ h) ⊔ (-h) ∈ S := ⟨1, zero_le_one, by
    rw [one_smul, abs_le']
    exact ⟨sup_le inf_le_right (neg_le_self hh), neg_le.1 le_sup_right⟩⟩
  have h0 := hv _ hu
  have hsign : ∀ᵐ x ∂μ, 0 ≤ ⟪((v ⊓ h) ⊔ (-h) : Lp ℝ 2 μ) x, v x⟫_ℝ ∧
      (⟪((v ⊓ h) ⊔ (-h) : Lp ℝ 2 μ) x, v x⟫_ℝ = 0 → v x = 0) := by
    filter_upwards [h₀, Lp.coeFn_sup (v ⊓ h) (-h), Lp.coeFn_inf v h, Lp.coeFn_neg h]
      with x hx h₁ h₂ h₃
    rw [h₁, Pi.sup_apply, h₂, h₃, Pi.inf_apply, Pi.neg_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    rcases lt_trichotomy (v x) 0 with hv | hv | hv
    · have : (v x ⊓ h x) ⊔ (-h x) < 0 := by simp [hv, hx]
      exact ⟨(mul_pos_of_neg_of_neg hv this).le,
        fun h ↦ absurd h (mul_pos_of_neg_of_neg hv this).ne'⟩
    · simp [hv]
    · have : 0 < (v x ⊓ h x) ⊔ (-h x) := by simp [hv, hx]
      exact ⟨(mul_pos hv this).le, fun h ↦ absurd h (mul_pos hv this).ne'⟩
  rw [L2.inner_def, integral_eq_zero_iff_of_nonneg_ae (hsign.mono fun x hx ↦ hx.1)
    (L2.integrable_inner _ _)] at h0
  refine Lp.ext ?_
  filter_upwards [h0, hsign, Lp.coeFn_zero ℝ 2 μ] with x h₁ h₂ h₃
  rw [h₂.2 h₁, h₃, Pi.zero_apply]

/-- Powers of a positivity preserving operator with `T h ≤ c h` on dominated functions. -/
@[blueprint "lem:positive-operator-powers"
  (title := /-- Powers on dominated functions -/)
  (statement := /-- Let $T$ be positivity preserving with $Th\le ch$, $c\ge0$. If $|u|\le Ch$, then $|T^nu|\le Cc^nh$. -/)
  (proof := /-- Induction with \cref{lem:positive-operator-abs}. -/)
  (latexEnv := "lemma")]
private theorem abs_pow_apply_le (hpos : ∀ u, 0 ≤ u → 0 ≤ T u) {h : Lp ℝ 2 μ} {c : ℝ}
    (hc : 0 ≤ c) (hle : T h ≤ c • h) {u : Lp ℝ 2 μ} {C : ℝ} (hC : 0 ≤ C) (hu : |u| ≤ C • h)
    (n : ℕ) : |(T ^ n) u| ≤ (C * c ^ n) • h := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ' T]
    refine (Lp.abs_apply_le_of_abs_le hpos ih).trans ?_
    rw [map_smul, pow_succ, ← mul_assoc]
    have hD : 0 ≤ C * c ^ n := by positivity
    rw [← Lp.coeFn_le] at hle ⊢
    filter_upwards [hle, Lp.coeFn_smul (C * c ^ n) (T h), Lp.coeFn_smul (C * c ^ n * c) h,
      Lp.coeFn_smul c h] with x h₁ h₂ h₃ h₄
    rw [h₄] at h₁
    rw [h₂, h₃]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc (C * c ^ n)] at h₁ ⊢
    exact mul_le_mul_of_nonneg_left h₁ hD

/-- **Schur test** for operators: a symmetric positivity preserving operator on `L²` with
`T h ≤ c h` for some `h > 0` has norm at most `c`. The operator need not have a kernel and the
measure is arbitrary. -/
@[blueprint "thm:schur-test-operator"
  (title := /-- Schur test for positive operators -/)
  (statement := /-- Let $\mu$ be any measure and $T$ a bounded, symmetric, positivity preserving operator on $L^2(\mu;\mathbb R)$. If $h\in L^2(\mu)$, $h>0$ almost everywhere, $c\ge0$ and $Th\le ch$, then $\|T\|\le c$. -/)
  (proof := /-- For $|u|\le Ch$, \cref{lem:symmetric-power-norm} and \cref{lem:positive-operator-powers} give $\|Tu\|^{n+1}\le Cc^{n+1}\|h\|\,\|u\|^n$ for every $n$. Letting $n\to\infty$ gives $\|Tu\|\le c\|u\|$. Such $u$ are dense by \cref{lem:dominated-dense}. -/)
  (latexEnv := "theorem")]
theorem Lp.opNorm_le_of_apply_le_smul (hT : T.IsSymmetric) (hpos : ∀ u, 0 ≤ u → 0 ≤ T u)
    {h : Lp ℝ 2 μ} (h₀ : ∀ᵐ x ∂μ, 0 < h x) {c : ℝ} (hc : 0 ≤ c) (hle : T h ≤ c • h) :
    ‖T‖ ≤ c := by
  refine T.opNorm_le_bound hc fun u ↦ ?_
  refine (dense_abs_le h₀).induction (P := fun u ↦ ‖T u‖ ≤ c * ‖u‖) ?_
    (isClosed_le (by fun_prop) (by fun_prop)) u
  rintro u ⟨C, hC, hu⟩
  have key (n : ℕ) : ‖T u‖ ^ (n + 1) ≤ C * c ^ (n + 1) * ‖h‖ * ‖u‖ ^ n := by
    refine (ContinuousLinearMap.norm_apply_pow_le hT n u).trans ?_
    gcongr
    have hp := abs_pow_apply_le hpos hc hle hC hu (n + 1)
    have := norm_le_norm_of_abs_le_abs (hp.trans (le_abs_self _))
    rwa [norm_smul, Real.norm_of_nonneg (by positivity)] at this
  by_contra! hlt
  have hu₀ : 0 < ‖u‖ := norm_pos_iff.2 (by rintro rfl; simp at hlt)
  have hc₀ : 0 < c := hc.lt_of_ne' fun h ↦ by
    have := key 0
    simp only [h, zero_add, pow_one, mul_zero, zero_mul] at this hlt
    exact absurd this (not_le.2 hlt)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C * ‖h‖ / ‖u‖) ((one_lt_div (by positivity)).2 hlt)
  have h₁ : (‖T u‖ / (c * ‖u‖)) ^ n ≤ (‖T u‖ / (c * ‖u‖)) ^ (n + 1) :=
    pow_le_pow_right₀ ((one_lt_div (by positivity)).2 hlt).le n.le_succ
  refine absurd (hn.trans_le h₁) (not_lt.2 ?_)
  rw [div_pow, div_le_div_iff₀ (by positivity) hu₀]
  calc
    _ ≤ C * c ^ (n + 1) * ‖h‖ * ‖u‖ ^ n * ‖u‖ := by gcongr; exact key n
    _ = _ := by ring

end Positive

end MeasureTheory

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Architect
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Second order Taylor expansions with uniform remainder

`HasTaylorBound f f₁ f₂ C` says that `f x + f₁ x v + f₂ x v v / 2` approximates `f (x + v)` up to
`C ‖v‖ ^ 3`, uniformly in `x`, and that `f₁` and `f₂` are continuous and bounded by `C`. This is the
regularity of a test function that is needed to compute the generator of a diffusion from its small
increments. The property is stable under sums, affine substitutions and averages.

## Main definitions

* `HasTaylorBound`: the uniform expansion.

## Main statements

* `HasTaylorBound.of_hasDerivAt`: functions of one real variable.
* `ContDiff.exists_hasTaylorBound`: compactly supported functions of class `C³`.
* `HasTaylorBound.integral_add`: averages over translations.

## Tags

Taylor expansion, test function
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

variable {E F Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- `HasTaylorBound f f₁ f₂ C` means that `f₁ x` is a linear and `f₂ x` a bilinear form, continuous
in `x` and bounded by `C`, and that `|f (x + v) - f x - f₁ x v - f₂ x v v / 2| ≤ C ‖v‖ ^ 3` for all
`x` and `v`. Then `f₁` is the derivative of `f`. If `E` is trivial, this is no condition on `f`. -/
@[blueprint "def:taylor-bound"
  (title := /-- Uniform Taylor expansion of order two -/)
  (statement := /-- Let $E$ be a normed space, $f:E\to\mathbb R$, and for $x\in E$ let $f_1(x)$ be a linear and $f_2(x)$ a bilinear form on $E$, such that $f_1(x)v$ and $f_2(x)(v,w)$ are continuous in $x$, $|f_1(x)v|\le C\|v\|$ and $|f_2(x)(v,w)|\le C\|v\|\|w\|$. We say that $f$ has the Taylor expansion $(f_1,f_2)$ with constant $C\ge0$ if $|f(x+v)-f(x)-f_1(x)v-\frac12f_2(x)(v,v)|\le C\|v\|^3$ for all $x,v$. -/)]
structure HasTaylorBound (f : E → ℝ) (f₁ : E → E →ₗ[ℝ] ℝ) (f₂ : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (C : ℝ) : Prop where
  /-- The constant is non-negative. -/
  nonneg : 0 ≤ C
  /-- The linear term is continuous. -/
  continuous₁ : ∀ v, Continuous fun x ↦ f₁ x v
  /-- The quadratic term is continuous. -/
  continuous₂ : ∀ v w, Continuous fun x ↦ f₂ x v w
  /-- The linear term is bounded. -/
  abs_le₁ : ∀ x v, |f₁ x v| ≤ C * ‖v‖
  /-- The quadratic term is bounded. -/
  abs_le₂ : ∀ x v w, |f₂ x v w| ≤ C * ‖v‖ * ‖w‖
  /-- The remainder is of third order, uniformly. -/
  remainder : ∀ x v, |f (x + v) - f x - f₁ x v - 2⁻¹ * f₂ x v v| ≤ C * ‖v‖ ^ 3

/-- The scalar Taylor formula. -/
@[blueprint "lem:taylor-scalar"
  (title := /-- Taylor's formula on the line -/)
  (statement := /-- Let $g:\mathbb R\to\mathbb R$ be twice differentiable and let $g''$ be $L$-Lipschitz. Then $|g(x+v)-g(x)-g'(x)v-\frac12g''(x)v^2|\le L|v|^3$. -/)
  (proof := /-- Apply the mean value inequality on $[-|v|,|v|]$ to $w\mapsto g'(x+w)-g'(x)-g''(x)w$, whose derivative is at most $L|v|$, and then to $w\mapsto g(x+w)-g(x)-g'(x)w-\frac12g''(x)w^2$. -/)
  (latexEnv := "lemma")]
theorem abs_sub_taylor_le {g g₁ g₂ : ℝ → ℝ} (h₁ : ∀ x, HasDerivAt g (g₁ x) x)
    (h₂ : ∀ x, HasDerivAt g₁ (g₂ x) x) {L : ℝ} (hL : ∀ x y, |g₂ x - g₂ y| ≤ L * |x - y|) (x v : ℝ) :
    |g (x + v) - g x - g₁ x * v - 2⁻¹ * (g₂ x * v * v)| ≤ L * |v| ^ 3 := by
  have hL0 : 0 ≤ L := by simpa using (abs_nonneg _).trans (hL 1 0)
  have h0 : (0 : ℝ) ∈ Icc (-|v|) |v| := by simp
  have hv : v ∈ Icc (-|v|) |v| := ⟨neg_abs_le v, le_abs_self v⟩
  have habs (w : ℝ) (hw : w ∈ Icc (-|v|) |v|) : |w| ≤ |v| := abs_le.2 hw
  have hs (w : ℝ) : HasDerivAt (fun w ↦ x + w) 1 w := (hasDerivAt_id w).const_add x
  have a₁ (w : ℝ) (hw : w ∈ Icc (-|v|) |v|) : |g₁ (x + w) - g₁ x - g₂ x * w| ≤ L * |v| * |v| := by
    have hd (u : ℝ) : HasDerivAt (fun u ↦ g₁ (x + u) - g₁ x - g₂ x * u) (g₂ (x + u) - g₂ x) u := by
      have h := (((h₂ _).comp u (hs u)).sub_const (g₁ x)).sub ((hasDerivAt_id u).const_mul (g₂ x))
      exact h.congr_deriv (by simp only [mul_one])
    have h := (convex_Icc (-|v|) |v|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := L * |v|) (fun u _ ↦ (hd u).hasDerivWithinAt) (fun u hu ↦ ?_) h0 hw
    · simp only [Real.norm_eq_abs, add_zero, sub_self, mul_zero, sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left (habs w hw) (by positivity))
    · refine (hL _ _).trans ?_
      rw [add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left (habs u hu) hL0
  have hd (u : ℝ) : HasDerivAt (fun u ↦ g (x + u) - g x - g₁ x * u - 2⁻¹ * (g₂ x * u * u))
      (g₁ (x + u) - g₁ x - g₂ x * u) u := by
    have h := ((((h₁ _).comp u (hs u)).sub_const (g x)).sub
      ((hasDerivAt_id u).const_mul (g₁ x))).sub ((((hasDerivAt_id u).const_mul (g₂ x)).mul
        (hasDerivAt_id u)).const_mul 2⁻¹)
    refine h.congr_deriv ?_
    simp only [id]
    ring
  have h := (convex_Icc (-|v|) |v|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ ↦ (hd u).hasDerivWithinAt) a₁ h0 hv
  simp only [Real.norm_eq_abs, add_zero, sub_self, mul_zero, sub_zero] at h
  exact h.trans_eq (by ring)

/-- Functions of one real variable. -/
@[blueprint "lem:taylor-bound-line"
  (title := /-- Functions of one variable -/)
  (statement := /-- Let $g:\mathbb R\to\mathbb R$ be twice differentiable with $|g'|,|g''|\le C$, and let $g''$ be $C$-Lipschitz. Then $g$ has the Taylor expansion $(g',g'')$ with constant $C$, \cref{def:taylor-bound}. -/)
  (proof := /-- \cref{lem:taylor-scalar}. -/)
  (latexEnv := "lemma")]
theorem HasTaylorBound.of_hasDerivAt {g g₁ g₂ : ℝ → ℝ} {C : ℝ} (h₁ : ∀ x, HasDerivAt g (g₁ x) x)
    (h₂ : ∀ x, HasDerivAt g₁ (g₂ x) x) (hb₁ : ∀ x, |g₁ x| ≤ C) (hb₂ : ∀ x, |g₂ x| ≤ C)
    (hL : ∀ x y, |g₂ x - g₂ y| ≤ C * |x - y|) :
    HasTaylorBound g (fun x ↦ g₁ x • LinearMap.id) (fun x ↦ g₂ x • LinearMap.mul ℝ ℝ) C := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb₁ 0)
  have hc₂ : Continuous g₂ := (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ by
    rw [Real.coe_toNNReal C hC, Real.dist_eq, Real.dist_eq]; exact hL x y).continuous
  have hc₁ : Continuous g₁ := continuous_iff_continuousAt.2 fun x ↦ (h₂ x).continuousAt
  refine ⟨hC, fun v ↦ hc₁.mul continuous_const, fun v w ↦ hc₂.mul continuous_const, fun x v ↦ ?_,
    fun x v w ↦ ?_, fun x v ↦ ?_⟩
  · change |g₁ x * v| ≤ _
    rw [abs_mul, Real.norm_eq_abs]
    gcongr
    exact hb₁ x
  · change |g₂ x * (v * w)| ≤ _
    rw [abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
    gcongr
    exact hb₂ x
  · have h := abs_sub_taylor_le h₁ h₂ hL x v
    rw [mul_assoc (g₂ x)] at h
    exact h

namespace HasTaylorBound

variable {f : E → ℝ} {f₁ : E → E →ₗ[ℝ] ℝ} {f₂ : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C : ℝ}

/-- A function with a uniform Taylor expansion is continuous. -/
@[blueprint "lem:taylor-bound-continuous"
  (title := /-- Continuity -/)
  (statement := /-- A function with a uniform Taylor expansion, \cref{def:taylor-bound}, is continuous. -/)
  (proof := /-- $|f(x+v)-f(x)|\le C(\|v\|+\|v\|^2+\|v\|^3)$. -/)
  (latexEnv := "lemma")]
protected theorem continuous (h : HasTaylorBound f f₁ f₂ C) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hlim : Filter.Tendsto (fun y ↦ C * ‖y - x‖ + C * ‖y - x‖ * ‖y - x‖ + C * ‖y - x‖ ^ 3)
      (nhds x) (nhds 0) := by
    have : Continuous fun y ↦ C * ‖y - x‖ + C * ‖y - x‖ * ‖y - x‖ + C * ‖y - x‖ ^ 3 := by fun_prop
    simpa using this.tendsto x
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) hlim
  have hr := h.remainder x (y - x)
  have h1 := h.abs_le₁ x (y - x)
  have h2 := h.abs_le₂ x (y - x) (y - x)
  have hC := h.nonneg
  have h3 : 0 ≤ C * ‖y - x‖ * ‖y - x‖ := by positivity
  rw [add_sub_cancel] at hr
  rw [Real.norm_eq_abs]
  rw [abs_le] at *
  constructor <;> linarith [hr.1, hr.2, h1.1, h1.2, h2.1, h2.2]

/-- Sums. -/
@[blueprint "lem:taylor-bound-sum"
  (title := /-- Sums of uniform Taylor expansions -/)
  (statement := /-- If $f_a$ has a uniform Taylor expansion with constant $C_a$, \cref{def:taylor-bound}, for every $a$ in a finite set, then $\sum_af_a$ has the sum of the expansions with constant $\sum_aC_a$. -/)
  (proof := /-- The triangle inequality. -/)
  (latexEnv := "lemma")]
protected theorem sum {α : Type*} {s : Finset α} {f : α → E → ℝ} {f₁ : α → E → E →ₗ[ℝ] ℝ}
    {f₂ : α → E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C : α → ℝ}
    (h : ∀ a ∈ s, HasTaylorBound (f a) (f₁ a) (f₂ a) (C a)) :
    HasTaylorBound (fun x ↦ ∑ a ∈ s, f a x) (fun x ↦ ∑ a ∈ s, f₁ a x) (fun x ↦ ∑ a ∈ s, f₂ a x)
      (∑ a ∈ s, C a) where
  nonneg := Finset.sum_nonneg fun a ha ↦ (h a ha).nonneg
  continuous₁ v := by
    simp only [LinearMap.sum_apply]
    exact continuous_finsetSum _ fun a ha ↦ (h a ha).continuous₁ v
  continuous₂ v w := by
    simp only [LinearMap.sum_apply]
    exact continuous_finsetSum _ fun a ha ↦ (h a ha).continuous₂ v w
  abs_le₁ x v := by
    simp only [LinearMap.sum_apply, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun a ha ↦ (h a ha).abs_le₁ x v
  abs_le₂ x v w := by
    simp only [LinearMap.sum_apply, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun a ha ↦
      (h a ha).abs_le₂ x v w
  remainder x v := by
    simp only [LinearMap.sum_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun a ha ↦
      (h a ha).remainder x v

/-- The sum of two functions. -/
@[blueprint "lem:taylor-bound-add"
  (title := /-- The sum of two functions -/)
  (statement := /-- If $f$ and $g$ have uniform Taylor expansions with constants $C$ and $D$, \cref{def:taylor-bound}, then $f+g$ has the sum of the expansions with constant $C+D$. -/)
  (proof := /-- The triangle inequality. -/)
  (latexEnv := "lemma")]
protected theorem add {g : E → ℝ} {g₁ : E → E →ₗ[ℝ] ℝ} {g₂ : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {D : ℝ}
    (h : HasTaylorBound f f₁ f₂ C) (h' : HasTaylorBound g g₁ g₂ D) :
    HasTaylorBound (fun x ↦ f x + g x) (fun x ↦ f₁ x + g₁ x) (fun x ↦ f₂ x + g₂ x) (C + D) where
  nonneg := add_nonneg h.nonneg h'.nonneg
  continuous₁ v := (h.continuous₁ v).add (h'.continuous₁ v)
  continuous₂ v w := (h.continuous₂ v w).add (h'.continuous₂ v w)
  abs_le₁ x v := by
    rw [LinearMap.add_apply, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.abs_le₁ x v) (h'.abs_le₁ x v))
  abs_le₂ x v w := by
    rw [LinearMap.add_apply, LinearMap.add_apply, add_mul, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.abs_le₂ x v w) (h'.abs_le₂ x v w))
  remainder x v := by
    have e : f (x + v) + g (x + v) - (f x + g x) - (f₁ x + g₁ x) v -
        2⁻¹ * (f₂ x + g₂ x) v v = (f (x + v) - f x - f₁ x v - 2⁻¹ * f₂ x v v) +
          (g (x + v) - g x - g₁ x v - 2⁻¹ * g₂ x v v) := by
      simp only [LinearMap.add_apply]; ring
    rw [e, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.remainder x v) (h'.remainder x v))

/-- Affine substitutions. -/
@[blueprint "lem:taylor-bound-affine"
  (title := /-- Affine substitutions -/)
  (statement := /-- Let $f$ have a uniform Taylor expansion $(f_1,f_2)$ with constant $C$, \cref{def:taylor-bound}, and let $L:F\to E$ be linear with $\|Lv\|\le M\|v\|$, where $M\ge1$. Then $x\mapsto f(a+Lx)$ has the expansion $(f_1(a+Lx)L,\,f_2(a+Lx)(L\cdot,L\cdot))$ with constant $CM^3$. -/)
  (proof := /-- Substitute, and use $M\le M^2\le M^3$. -/)
  (latexEnv := "lemma")]
theorem comp_affine (h : HasTaylorBound f f₁ f₂ C) (a : E) (L : F →ₗ[ℝ] E) {M : ℝ} (hM : 1 ≤ M)
    (hL : ∀ v, ‖L v‖ ≤ M * ‖v‖) :
    HasTaylorBound (fun x ↦ f (a + L x)) (fun x ↦ f₁ (a + L x) ∘ₗ L)
      (fun x ↦ (f₂ (a + L x)).compl₁₂ L L) (C * M ^ 3) := by
  have hC := h.nonneg
  have hM0 : 0 ≤ M := by linarith
  have ha : Continuous fun x ↦ a + L x :=
    continuous_const.add (L.mkContinuous M hL).continuous
  refine ⟨by positivity, fun v ↦ (h.continuous₁ (L v)).comp ha,
    fun v w ↦ (h.continuous₂ (L v) (L w)).comp ha, fun x v ↦ ?_, fun x v w ↦ ?_, fun x v ↦ ?_⟩
  · calc |f₁ (a + L x) (L v)| ≤ C * (M * ‖v‖) :=
          (h.abs_le₁ _ _).trans (mul_le_mul_of_nonneg_left (hL v) hC)
      _ ≤ C * (M ^ 3 * ‖v‖) := by gcongr; exact le_self_pow₀ hM (by norm_num)
      _ = _ := by ring
  · calc |f₂ (a + L x) (L v) (L w)| ≤ C * (M * ‖v‖) * (M * ‖w‖) :=
          (h.abs_le₂ _ _ _).trans (by gcongr <;> exact hL _)
      _ = C * M ^ 2 * ‖v‖ * ‖w‖ := by ring
      _ ≤ _ := by gcongr; norm_num
  · have := h.remainder (a + L x) (L v)
    rw [add_assoc, ← map_add] at this
    refine this.trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
    exact hL v

/-- **Averages over translations.** -/
@[blueprint "lem:taylor-bound-average"
  (title := /-- Averages over translations -/)
  (statement := /-- Let $f$ be bounded with a uniform Taylor expansion $(f_1,f_2)$ and constant $C$, \cref{def:taylor-bound}, and let $Y$ be a measurable random vector in a space with measurable open sets. Then $x\mapsto\mathbb Ef(x+Y)$ has the expansion $(\mathbb Ef_1(x+Y),\mathbb Ef_2(x+Y))$ with constant $C$. -/)
  (proof := /-- Take expectations in the expansion at $x+Y$. Continuity is dominated convergence. -/)
  (latexEnv := "lemma")]
theorem exists_integral_add {_ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (h : HasTaylorBound f f₁ f₂ C) {B : ℝ} (hB : ∀ x, |f x| ≤ B) {Y : Ω → E} (hY : Measurable Y) :
    ∃ g₁ g₂, HasTaylorBound (fun x ↦ ∫ ω, f (x + Y ω) ∂P) g₁ g₂ C ∧
      (∀ x v, g₁ x v = ∫ ω, f₁ (x + Y ω) v ∂P) ∧
      ∀ x v w, g₂ x v w = ∫ ω, f₂ (x + Y ω) v w ∂P := by
  have hm {φ : E → ℝ} (hφ : Continuous φ) (x : E) :
      AEStronglyMeasurable (fun ω ↦ φ (x + Y ω)) P :=
    ((hφ.comp (continuous_const.add continuous_id)).measurable.comp hY).aestronglyMeasurable
  have i₀ (x : E) : Integrable (fun ω ↦ f (x + Y ω)) P :=
    .of_bound (hm h.continuous x) B (ae_of_all _ fun ω ↦ hB _)
  have i₁ (x v : E) : Integrable (fun ω ↦ f₁ (x + Y ω) v) P :=
    .of_bound (hm (h.continuous₁ v) x) (C * ‖v‖) (ae_of_all _ fun ω ↦ h.abs_le₁ _ _)
  have i₂ (x v w : E) : Integrable (fun ω ↦ f₂ (x + Y ω) v w) P :=
    .of_bound (hm (h.continuous₂ v w) x) (C * ‖v‖ * ‖w‖) (ae_of_all _ fun ω ↦ h.abs_le₂ _ _ _)
  have hb {φ : Ω → ℝ} {c : ℝ} (hφ : ∀ ω, |φ ω| ≤ c) : |∫ ω, φ ω ∂P| ≤ c := by
    simpa using norm_integral_le_of_norm_le_const (μ := P) (f := φ) (ae_of_all _ hφ)
  let g₁ (x : E) : E →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∫ ω, f₁ (x + Y ω) v ∂P
      map_add' := fun v w ↦ by simp only [map_add]; exact integral_add (i₁ x v) (i₁ x w)
      map_smul' := fun c v ↦ by simp only [map_smul, smul_eq_mul]; exact integral_const_mul _ _ }
  let g₂ (x : E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun v w ↦ ∫ ω, f₂ (x + Y ω) v w ∂P)
    (fun v v' w ↦ by
      simp only [map_add, LinearMap.add_apply]; exact integral_add (i₂ x v w) (i₂ x v' w))
    (fun c v w ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact integral_const_mul _ _)
    (fun v w w' ↦ by simp only [map_add]; exact integral_add (i₂ x v w) (i₂ x v w'))
    (fun c v w ↦ by simp only [map_smul, smul_eq_mul]; exact integral_const_mul _ _)
  refine ⟨g₁, g₂, ⟨h.nonneg, fun v ↦ ?_, fun v w ↦ ?_, fun x v ↦ hb fun ω ↦ h.abs_le₁ _ _,
    fun x v w ↦ hb fun ω ↦ h.abs_le₂ _ _ _, fun x v ↦ ?_⟩, fun x v ↦ rfl, fun x v w ↦ rfl⟩
  · exact continuous_of_dominated (fun x ↦ hm (h.continuous₁ v) x)
      (fun x ↦ ae_of_all _ fun ω ↦ h.abs_le₁ _ _) (integrable_const (C * ‖v‖))
      (ae_of_all _ fun ω ↦ (h.continuous₁ v).comp (by fun_prop))
  · exact continuous_of_dominated (fun x ↦ hm (h.continuous₂ v w) x)
      (fun x ↦ ae_of_all _ fun ω ↦ h.abs_le₂ _ _ _) (integrable_const (C * ‖v‖ * ‖w‖))
      (ae_of_all _ fun ω ↦ (h.continuous₂ v w).comp (by fun_prop))
  · change |∫ ω, f (x + v + Y ω) ∂P - ∫ ω, f (x + Y ω) ∂P - ∫ ω, f₁ (x + Y ω) v ∂P -
      2⁻¹ * ∫ ω, f₂ (x + Y ω) v v ∂P| ≤ _
    have j₁ : Integrable (fun ω ↦ f (x + v + Y ω) - f (x + Y ω)) P := (i₀ _).sub (i₀ _)
    have j₂ : Integrable (fun ω ↦ f (x + v + Y ω) - f (x + Y ω) - f₁ (x + Y ω) v) P :=
      j₁.sub (i₁ x v)
    rw [← integral_sub (i₀ _) (i₀ _), ← integral_const_mul, ← integral_sub j₁ (i₁ x v),
      ← integral_sub j₂ ((i₂ x v v).const_mul _)]
    refine hb fun ω ↦ ?_
    rw [add_right_comm]
    exact h.remainder _ v

end HasTaylorBound

/-- A compactly supported function of class `C¹` is bounded and Lipschitz. -/
@[blueprint "lem:compact-support-lipschitz"
  (title := /-- Compactly supported functions are bounded and Lipschitz -/)
  (statement := /-- For a compactly supported $f$ of class $C^1$ between normed spaces there is $C$ with $\|f\|\le C$ and $\|f(x)-f(y)\|\le C\|x-y\|$. -/)
  (proof := /-- $f$ and $f'$ are continuous with compact support, hence bounded. -/)
  (latexEnv := "lemma")]
private theorem ContDiff.exists_bound_and_lipschitz {f : E → F} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ x, ‖f x‖ ≤ C) ∧ ∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨C₁, h₁⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨C₂, h₂⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf one_ne_zero
  refine ⟨max C₁ C₂, C₂.val_nonneg.trans (le_max_right _ _), fun x ↦ (h₁ x).trans (le_max_left _ _),
    fun x y ↦ ?_⟩
  rw [← dist_eq_norm, ← dist_eq_norm]
  refine (h₂.dist_le_mul x y).trans ?_
  gcongr
  exact le_max_right _ _

/-- Taylor's formula along a line, with the second derivative as an operator. -/
@[blueprint "lem:taylor-along-line"
  (title := /-- Taylor's formula along a line -/)
  (statement := /-- Let $f:E\to\mathbb R$ be differentiable with derivative $f_1$, let $f_1$ be differentiable with derivative $f_2$, and let $f_2$ be $C$-Lipschitz. Then $|f(x+v)-f(x)-f_1(x)v-\frac12f_2(x)(v,v)|\le C\|v\|^3$. -/)
  (proof := /-- \cref{lem:taylor-scalar} for $t\mapsto f(x+tv)$ on $[0,1]$. -/)
  (latexEnv := "lemma")]
private theorem abs_sub_taylor_le_of_hasFDerivAt {f : E → ℝ} {f₁ : E → E →L[ℝ] ℝ}
    {f₂ : E → E →L[ℝ] E →L[ℝ] ℝ} (h₁ : ∀ x, HasFDerivAt f (f₁ x) x)
    (h₂ : ∀ x, HasFDerivAt f₁ (f₂ x) x) {C : ℝ} (hL : ∀ x y, ‖f₂ x - f₂ y‖ ≤ C * ‖x - y‖)
    (x v : E) : |f (x + v) - f x - f₁ x v - 2⁻¹ * f₂ x v v| ≤ C * ‖v‖ ^ 3 := by
  have hl (t : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have d₁ (t : ℝ) : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (f₁ (x + t • v) v) t :=
    (h₁ _).comp_hasDerivAt t (hl t)
  have d₂ (t : ℝ) : HasDerivAt (fun t : ℝ ↦ f₁ (x + t • v) v) (f₂ (x + t • v) v v) t := by
    simpa using ((h₂ _).comp_hasDerivAt t (hl t)).clm_apply (hasDerivAt_const t v)
  have h := abs_sub_taylor_le d₁ d₂ (L := C * ‖v‖ ^ 3) (fun s t ↦ ?_) 0 1
  · simpa using h
  · have h0 := (f₂ (x + s • v) - f₂ (x + t • v)).le_opNorm₂ v v
    refine h0.trans ?_
    calc _ ≤ C * ‖x + s • v - (x + t • v)‖ * ‖v‖ * ‖v‖ := by gcongr; exact hL _ _
      _ = _ := by
        rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
        ring

/-- **Compactly supported functions of class `C³`** have uniform Taylor expansions. -/
@[blueprint "lem:taylor-bound-compact"
  (title := /-- Compactly supported functions -/)
  (statement := /-- A compactly supported function $f$ of class $C^3$ has a uniform Taylor expansion $(f',f'')$, \cref{def:taylor-bound}, with some constant $C$. -/)
  (proof := /-- By \cref{lem:compact-support-lipschitz}, $f'$ and $f''$ are bounded and $f''$ is Lipschitz. Apply \cref{lem:taylor-along-line}. -/)
  (latexEnv := "lemma")]
theorem ContDiff.exists_hasTaylorBound {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (hc : HasCompactSupport f) :
    ∃ C f₂, HasTaylorBound f (fun x ↦ (fderiv ℝ f x : E →ₗ[ℝ] ℝ)) f₂ C := by
  have c₁ : ContDiff ℝ 2 (fderiv ℝ f) := ContDiff.fderiv_right hf (by norm_num)
  have c₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) := ContDiff.fderiv_right c₁ (by norm_num)
  have k₁ := hc.fderiv ℝ
  obtain ⟨C₁, h₁, b₁, -⟩ := (c₁.of_le one_le_two).exists_bound_and_lipschitz k₁
  obtain ⟨C₂, h₂, b₂, l₂⟩ := c₂.exists_bound_and_lipschitz (k₁.fderiv ℝ)
  have h := abs_sub_taylor_le_of_hasFDerivAt
    (fun x ↦ (ContDiff.differentiable hf (by norm_num)).differentiableAt.hasFDerivAt)
    (fun x ↦ (ContDiff.differentiable c₁ two_ne_zero).differentiableAt.hasFDerivAt) l₂
  have e₁ : C₁ ≤ C₁ + C₂ := by linarith
  have e₂ : C₂ ≤ C₁ + C₂ := by linarith
  refine ⟨C₁ + C₂, fun x ↦ ContinuousLinearMap.coeLM ℝ ∘ₗ
    (fderiv ℝ (fderiv ℝ f) x : E →ₗ[ℝ] E →L[ℝ] ℝ), by positivity,
    fun v ↦ c₁.continuous.clm_apply continuous_const,
    fun v w ↦ (c₂.continuous.clm_apply continuous_const).clm_apply continuous_const,
    fun x v ↦ (fderiv ℝ f x).le_of_opNorm_le ((b₁ x).trans e₁) v,
    fun x v w ↦ ((fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ v w).trans ?_,
    fun x v ↦ (h x v).trans (by gcongr)⟩
  gcongr
  exact (b₂ x).trans e₂

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.Holder
public import ProbLib.Operator.Basic

import Architect
import ProbLib.Operator.Inverse
import ProbLib.Operator.Perron

/-!
# From `L²` to bounded functions

If the rows of `k` are bounded in `L²` and `d` is bounded away from `0`, the equation
`d u - k u = w` can be solved in bounded functions as soon as it can be solved in `L²`, and the
bounds transfer. Solutions are functions and the equation holds at every point.

## Main definitions

* `MeasureTheory.mulOperator`: multiplication by a bounded function on `L²`.

## Main statements

* `MeasureTheory.isUnit_mulOperator_sub_of_norm_le`: a unimodular multiplication minus a
  contraction.
* `MeasureTheory.HasL2Rows.norm_le_of_sub_integralTransform_eq`: the bound, estimate (5.28) of the
  reference.
* `MeasureTheory.HasL2Rows.existsUnique_sub_integralTransform_eq`: existence and uniqueness.
* `MeasureTheory.HasL2Rows.isUnit_mulOperator_sub_and_norm_inverse_le`: the case of a unimodular `d`
  and a uniformly primitive kernel.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019]
-/

@[expose] public section

noncomputable section

open Function
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace MeasureTheory

variable {X 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜] {d : X → 𝕜}

/-! ### Multiplication operators -/

open Classical in
/-- The multiplication operator `u ↦ d * u` on `L²(μ)`. It is `0` unless `d` is in `L^∞(μ)`. -/
@[blueprint "def:multiplication-operator"
  (title := /-- Multiplication operator -/)
  (statement := /-- For $d\in L^\infty(\mu;\mathbb K)$ let $D\colon L^2(\mu)\to L^2(\mu)$, $Du=d\,u$. Otherwise $D=0$. -/)]
def mulOperator (μ : Measure X) (d : X → 𝕜) : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  if hd : MemLp d ∞ μ then
    (ContinuousLinearMap.lsmul 𝕜 𝕜).holderL μ ∞ 2 2 (hd.toLp d)
  else 0

/-- The multiplication operator is pointwise multiplication. -/
-- leanbrowse: supporting = pointwise formula
@[blueprint "lem:multiplication-operator-coe"
  (title := /-- Pointwise formula for multiplication -/)
  (statement := /-- If $d\in L^\infty(\mu)$, the operator of \cref{def:multiplication-operator} satisfies $Du=d\,u$ almost everywhere. -/)
  (proof := /-- By definition. -/)
  (latexEnv := "lemma")]
theorem coeFn_mulOperator (hd : MemLp d ∞ μ) (u : Lp 𝕜 2 μ) :
    mulOperator μ d u =ᵐ[μ] fun x ↦ d x * u x := by
  rw [mulOperator, dite_eq_left hd]
  filter_upwards [(ContinuousLinearMap.lsmul 𝕜 𝕜).coeFn_holder (r := 2) (hd.toLp d) u,
    hd.coeFn_toLp] with x h₁ h₂
  exact h₁.trans (by simp [h₂])

/-- Multiplication by a function of modulus one is unitary. -/
@[blueprint "lem:multiplication-unitary"
  (title := /-- Unimodular multiplication is unitary -/)
  (statement := /-- If $d$ is measurable and $|d|=1$ almost everywhere, the operator of \cref{def:multiplication-operator} is unitary. -/)
  (proof := /-- By \cref{lem:multiplication-operator-coe}, the adjoint is multiplication by $\bar d$, and $\bar dd=1$. -/)
  (latexEnv := "lemma")]
theorem mulOperator_mem_unitary (hd : AEStronglyMeasurable d μ) (h₁ : ∀ᵐ x ∂μ, ‖d x‖ = 1) :
    mulOperator μ d ∈ unitary (Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) := by
  have hm : MemLp d ∞ μ := memLp_top_of_bound hd 1 (h₁.mono fun _ h ↦ h.le)
  have hm' : MemLp (fun x ↦ conj (d x)) ∞ μ :=
    memLp_top_of_bound (RCLike.continuous_conj.comp_aestronglyMeasurable hd) 1
      (h₁.mono fun _ h ↦ by rw [RCLike.norm_conj, h])
  have hstar : star (mulOperator μ d) = mulOperator μ fun x ↦ conj (d x) := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v ↦ ?_).symm
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulOperator hm' u, coeFn_mulOperator hm v] with x hu hv
    rw [hu, hv]
    simp only [RCLike.inner_apply, map_mul, RCLike.conj_conj]
    ring
  have hone (x) (h : ‖d x‖ = 1) : conj (d x) * d x = 1 := by
    rw [RCLike.conj_mul, h]; simp
  rw [Unitary.mem_iff, hstar]
  constructor <;> ext1 u <;> refine Lp.ext ?_
  · filter_upwards [coeFn_mulOperator hm' (mulOperator μ d u), coeFn_mulOperator hm u, h₁]
      with x hx hu h
    exact hx.trans (by rw [hu, ← mul_assoc, hone x h, one_mul]; rfl)
  · filter_upwards [coeFn_mulOperator hm (mulOperator μ (fun x ↦ conj (d x)) u),
      coeFn_mulOperator hm' u, h₁] with x hx hu h
    exact hx.trans (by rw [hu, ← mul_assoc, mul_comm (d x), hone x h, one_mul]; rfl)

/-- Bounded measurable functions give multiplication operators that compose by multiplication. -/
-- leanbrowse: supporting = composition
@[blueprint "lem:multiplication-operator-mul"
  (title := /-- Composition of multiplication operators -/)
  (statement := /-- If $d,e\colon X\to\mathbb K$ are bounded and measurable, the operators of \cref{def:multiplication-operator} for $d$ and $e$ compose to the operator for $de$. -/)
  (proof := /-- By \cref{lem:multiplication-operator-coe}. -/)
  (latexEnv := "lemma")]
theorem mulOperator_mul {e : X → 𝕜} (hd : MemLp d ∞ μ) (he : MemLp e ∞ μ) :
    mulOperator μ d * mulOperator μ e = mulOperator μ fun x ↦ d x * e x := by
  have hde : MemLp (fun x ↦ d x * e x) ∞ μ := hd.fun_mul he
  ext1 u
  refine Lp.ext ?_
  filter_upwards [coeFn_mulOperator hd (mulOperator μ e u), coeFn_mulOperator he u,
    coeFn_mulOperator hde u] with x h₁ h₂ h₃
  rw [mul_apply_eq_comp, h₁, h₂, h₃, mul_assoc]

/-- Multiplication by one is the identity. -/
-- leanbrowse: supporting = unit
@[blueprint "lem:multiplication-operator-one"
  (title := /-- Multiplication by one -/)
  (statement := /-- The operator of \cref{def:multiplication-operator} for the constant function $1$ is the identity. -/)
  (proof := /-- By \cref{lem:multiplication-operator-coe}. -/)
  (latexEnv := "lemma"), simp]
theorem mulOperator_one : mulOperator μ (fun _ ↦ (1 : 𝕜)) = 1 := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [coeFn_mulOperator (memLp_top_const 1) u] with x hx
  rw [hx, one_mul]; rfl

/-- The norm of a multiplication operator is at most a bound for the function. -/
-- leanbrowse: supporting = norm
@[blueprint "lem:multiplication-operator-norm"
  (title := /-- Norm of a multiplication operator -/)
  (statement := /-- If $d\colon X\to\mathbb K$ is measurable and $|d|\le B$ with $B\ge0$, the operator of \cref{def:multiplication-operator} has norm at most $B$. -/)
  (proof := /-- By \cref{lem:multiplication-operator-coe}. -/)
  (latexEnv := "lemma")]
theorem norm_mulOperator_le {B : ℝ} (hd : Measurable d) (hB : 0 ≤ B) (h : ∀ x, ‖d x‖ ≤ B) :
    ‖mulOperator μ d‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun u ↦ ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_mulOperator (memLp_top_of_bound hd.aestronglyMeasurable B
    (.of_forall h)) u] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)

/-- A bounded function with a bounded inverse gives an invertible multiplication operator. -/
-- leanbrowse: supporting = inverse
@[blueprint "lem:multiplication-operator-unit"
  (title := /-- Invertible multiplication operators -/)
  (statement := /-- If $d,e\colon X\to\mathbb K$ are bounded and measurable with $de=1$, the operators of \cref{def:multiplication-operator} for $d$ and $e$ are inverse to each other. -/)
  (proof := /-- By \cref{lem:multiplication-operator-mul}. -/)
  (latexEnv := "lemma")]
theorem exists_units_mulOperator {e : X → 𝕜} (hd : Measurable d) (he : Measurable e) {D E : ℝ}
    (hD : ∀ x, ‖d x‖ ≤ D) (hE : ∀ x, ‖e x‖ ≤ E) (h : ∀ x, d x * e x = 1) :
    ∃ u : (Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ)ˣ, (u : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) = mulOperator μ d ∧
      ((u⁻¹ : (Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ)ˣ) : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) = mulOperator μ e := by
  have h₁ := memLp_top_of_bound (μ := μ) hd.aestronglyMeasurable D (.of_forall hD)
  have h₂ := memLp_top_of_bound (μ := μ) he.aestronglyMeasurable E (.of_forall hE)
  refine ⟨⟨mulOperator μ d, mulOperator μ e, ?_, ?_⟩, rfl, rfl⟩
  · rw [mulOperator_mul h₁ h₂, funext h, mulOperator_one]
  · rw [mulOperator_mul h₂ h₁, funext fun x ↦ (mul_comm _ _).trans (h x), mulOperator_one]

/-- A unimodular multiplication operator minus a strict contraction is invertible. No symmetry or
positivity is needed. -/
@[blueprint "lem:unimodular-minus-contraction"
  (title := /-- Unimodular multiplication minus a contraction -/)
  (statement := /-- Let $d\colon X\to\mathbb K$ be measurable with $|d_x|=1$ for all $x$, let $D$ be the operator of \cref{def:multiplication-operator}, and let $T$ be a bounded operator on $L^2(\mu)$ with $\|T\|\le1-\theta$, $\theta>0$. Then $D-T$ is invertible and $\|(D-T)^{-1}\|\le\theta^{-1}$. -/)
  (proof := /-- By \cref{lem:multiplication-operator-unit,lem:multiplication-operator-norm}, $D$ is invertible and $\|D^{-1}\|\le1$, so that $D-T=D(1-D^{-1}T)$ is invertible by the Neumann series, and $\|w\|=\|D^{-1}Dw\|\le\|(D-T)w\|+(1-\theta)\|w\|$. -/)
  (latexEnv := "lemma")]
theorem isUnit_mulOperator_sub_of_norm_le (hd : Measurable d) (hd₁ : ∀ x, ‖d x‖ = 1)
    {T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ} {θ : ℝ} (hθ : 0 < θ) (hT : ‖T‖ ≤ 1 - θ) :
    IsUnit (mulOperator μ d - T) ∧ ‖Ring.inverse (mulOperator μ d - T)‖ ≤ θ⁻¹ := by
  have hd₀ (x) : d x ≠ 0 := norm_pos_iff.1 (by rw [hd₁]; exact one_pos)
  have hi (x) : ‖(d x)⁻¹‖ ≤ 1 := by rw [norm_inv, hd₁, inv_one]
  obtain ⟨u, hu, hu'⟩ := exists_units_mulOperator (μ := μ) hd hd.inv (fun x ↦ (hd₁ x).le) hi
    fun x ↦ mul_inv_cancel₀ (hd₀ x)
  have hn : ‖((u⁻¹ : (Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ)ˣ) : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ)‖ ≤ 1 :=
    hu' ▸ norm_mulOperator_le hd.inv zero_le_one hi
  have hc : ‖((u⁻¹ : (Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ)ˣ) : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) * T‖ < 1 :=
    ((norm_mul_le _ _).trans (mul_le_mul hn hT (norm_nonneg _) zero_le_one)).trans_lt (by linarith)
  have hun : IsUnit (mulOperator μ d - T) := by
    have h1 := u.isUnit.mul (isUnit_one_sub_of_norm_lt_one hc)
    rwa [mul_sub, mul_one, ← mul_assoc, Units.mul_inv, one_mul, hu] at h1
  refine ⟨hun, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hθ.le) fun v ↦ ?_⟩
  set w := Ring.inverse (mulOperator μ d - T) v
  have hw : (mulOperator μ d - T) w = v :=
    congrArg (fun A : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ ↦ A v) (Ring.mul_inverse_cancel _ hun)
  have h1 : ‖w‖ ≤ ‖mulOperator μ d w‖ := by
    have h2 := congrArg (fun A : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ ↦ A w) u.inv_mul
    have h3 : ((u⁻¹ : (Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ)ˣ) : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ)
        (mulOperator μ d w) = w := by rw [← hu]; exact h2
    conv_lhs => rw [← h3]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)
  have h2 : ‖mulOperator μ d w‖ ≤ ‖v‖ + (1 - θ) * ‖w‖ := by
    have h3 : mulOperator μ d w = v + T w := by
      rw [← hw, sub_apply, sub_add_cancel]
    rw [h3]
    exact (norm_add_le _ _).trans (by gcongr; exact T.le_of_opNorm_le hT w)
  rw [inv_mul_eq_div, le_div_iff₀ hθ]
  linarith

/-! ### Transfer of resolvent bounds -/

variable [IsProbabilityMeasure μ] {k : X → X → ℝ} {M : ℝ≥0} {c K W : ℝ} {u w : X → 𝕜}

/-- On a probability space the `L²` norm is at most the supremum. -/
@[blueprint "lem:l2-norm-le-sup"
  (title := /-- The L² norm is at most the supremum -/)
  (statement := /-- If $\mu$ is a probability measure and $|w(x)|\le W$ for all $x$, then $\|w\|_2\le W$. -/)
  (proof := /-- Monotonicity of the norm. -/)
  (latexEnv := "lemma")]
private theorem norm_toLp_le (hw : MemLp w 2 μ) (hW : ∀ x, ‖w x‖ ≤ W) :
    ‖hw.toLp w‖ ≤ W := by
  have : Nonempty X := μ.nonempty_of_neZero
  have hW₀ : 0 ≤ W := (norm_nonneg _).trans (hW (Classical.arbitrary X))
  refine (Lp.norm_le_of_ae_bound (C := W) hW₀ ?_).trans (by simp [measureUnivNNReal])
  exact hw.coeFn_toLp.mono fun x hx ↦ hx ▸ hW x

omit [IsProbabilityMeasure μ] in
/-- A supremum bound from an `L²` bound, through the equation. -/
@[blueprint "lem:sup-from-l2"
  (title := /-- Supremum bound from an L² bound -/)
  (statement := /-- Let $k$ satisfy \cref{def:l2-rows}, $|d|\ge c>0$, $|w|\le W$ and $du-ku=w$ at every point. If $\|u\|_2\le KW$, then $|u(x)|\le\frac{1+MK}cW$ for every $x$. -/)
  (proof := /-- At every point $c|u|\le|du|\le|w|+|ku|\le W+MKW$, by \cref{lem:l2-to-sup}. -/)
  (latexEnv := "lemma")]
private theorem norm_le_of_eq (hk : HasL2Rows μ k M) (hc : 0 < c) (hdc : ∀ x, c ≤ ‖d x‖)
    (hW : ∀ x, ‖w x‖ ≤ W) (hu : MemLp u 2 μ) (hn : ‖hu.toLp u‖ ≤ K * W)
    (h : ∀ x, d x * u x - integralTransform μ k u x = w x) (x : X) :
    ‖u x‖ ≤ (1 + M * K) / c * W := by
  have h₁ := hk.norm_integralTransform_le hu x
  rw [← Lp.norm_toLp u hu] at h₁
  have h₂ : ‖d x‖ * ‖u x‖ ≤ W + M * (K * W) := by
    rw [← norm_mul, ← sub_add_cancel (d x * u x) (integralTransform μ k u x), h x]
    exact (norm_add_le _ _).trans (add_le_add (hW x) (h₁.trans (by gcongr)))
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  calc
    _ = c * ‖u x‖ := mul_comm _ _
    _ ≤ ‖d x‖ * ‖u x‖ := by gcongr; exact hdc x
    _ ≤ _ := h₂
    _ = _ := by ring

/-- **Transfer of resolvent bounds** from `L²` to the supremum norm: every square integrable
solution of `d u - k u = w` with bounded `w` is bounded, in terms of the norm of the inverse. -/
@[blueprint "thm:resolvent-sup-bound"
  (title := /-- Resolvent bound in the supremum norm -/)
  (statement := /-- Let $\mu$ be a probability measure, $k$ as in \cref{def:l2-rows}, $d$ bounded and measurable with $|d|\ge c>0$, and $D$ as in \cref{def:multiplication-operator}. Suppose $D-T_k$ is invertible on $L^2(\mu;\mathbb K)$ with $\|(D-T_k)^{-1}\|\le K$. If $u\in L^2(\mu)$ and $d(x)u(x)-(ku)(x)=w(x)$ for every $x$, with $|w|\le W$, then $|u(x)|\le\dfrac{1+MK}{c}\,W$ for every $x$. -/)
  (proof := /-- By \cref{lem:multiplication-operator-coe} and \cref{lem:integral-operator-coe} the class of $u$ is $(D-T_k)^{-1}w$, so $\|u\|_2\le KW$ by \cref{lem:l2-norm-le-sup}. Conclude by \cref{lem:sup-from-l2}. -/)
  (latexEnv := "theorem")]
theorem HasL2Rows.norm_le_of_sub_integralTransform_eq (hk : HasL2Rows μ k M) (hd : Measurable d)
    (hdb : ∃ C, ∀ x, ‖d x‖ ≤ C) (hc : 0 < c) (hdc : ∀ x, c ≤ ‖d x‖)
    (hunit : IsUnit (mulOperator μ d - integralOperator 𝕜 μ k))
    (hK : ‖Ring.inverse (mulOperator μ d - integralOperator 𝕜 μ k)‖ ≤ K)
    (hW : ∀ x, ‖w x‖ ≤ W) (hu : MemLp u 2 μ)
    (h : ∀ x, d x * u x - integralTransform μ k u x = w x) (x : X) :
    ‖u x‖ ≤ (1 + M * K) / c * W := by
  obtain ⟨C, hC⟩ := hdb
  have hd' : MemLp d ∞ μ := memLp_top_of_bound hd.aestronglyMeasurable C (.of_forall hC)
  have hw : MemLp w 2 μ := by
    have h' := (hd'.smul (r := 2) hu).sub (hk.memLp_uncurry.memLp_integralTransform hu)
    exact (memLp_congr_ae (.of_forall h)).1 h'
  have he : (mulOperator μ d - integralOperator 𝕜 μ k) (hu.toLp u) = hw.toLp w := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (mulOperator μ d (hu.toLp u)) (integralOperator 𝕜 μ k (hu.toLp u)),
      coeFn_mulOperator hd' (hu.toLp u), coeFn_integralOperator hk.memLp_uncurry (hu.toLp u),
      hu.coeFn_toLp, hw.coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅
    rw [sub_apply, h₁, Pi.sub_apply, h₂, h₃, h₄, h₅,
      integralTransform_congr_ae hu.coeFn_toLp, h x]
  refine norm_le_of_eq hk hc hdc hW hu ?_ h x
  have hi : hu.toLp u = Ring.inverse (mulOperator μ d - integralOperator 𝕜 μ k) (hw.toLp w) := by
    rw [← he]
    exact (congrArg (fun S : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ ↦ S (hu.toLp u))
      (Ring.inverse_mul_cancel _ hunit)).symm
  rw [hi]
  exact (ContinuousLinearMap.le_of_opNorm_le _ hK _).trans
    (mul_le_mul_of_nonneg_left (norm_toLp_le hw hW) ((norm_nonneg _).trans hK))

/-- **Transfer of invertibility** from `L²` to bounded measurable functions, with the equation
holding at every point. The bound for the solution is `norm_le_of_sub_integralTransform_eq`. -/
@[blueprint "thm:resolvent-bounded-functions"
  (title := /-- Invertibility on bounded functions -/)
  (statement := /-- In the setting of \cref{thm:resolvent-sup-bound}, for every bounded measurable $w$ there is exactly one bounded measurable $u$ with $d(x)u(x)-(ku)(x)=w(x)$ for every $x\in X$. -/)
  (proof := /-- Let $g=(D-T_k)^{-1}w$ in $L^2$ and $u=(w+kg)/d$, which is defined at every point and equals $g$ almost everywhere by \cref{lem:multiplication-operator-coe} and \cref{lem:integral-operator-coe}. Boundedness and uniqueness follow from \cref{thm:resolvent-sup-bound}. -/)
  (latexEnv := "theorem")]
theorem HasL2Rows.existsUnique_sub_integralTransform_eq (hk : HasL2Rows μ k M) (hd : Measurable d)
    (hdb : ∃ C, ∀ x, ‖d x‖ ≤ C) (hc : 0 < c) (hdc : ∀ x, c ≤ ‖d x‖)
    (hunit : IsUnit (mulOperator μ d - integralOperator 𝕜 μ k)) (hwm : Measurable w)
    (hwb : ∃ W, ∀ x, ‖w x‖ ≤ W) :
    ∃! u : X → 𝕜, (Measurable u ∧ ∃ B, ∀ x, ‖u x‖ ≤ B) ∧
      ∀ x, d x * u x - integralTransform μ k u x = w x := by
  obtain ⟨W, hW⟩ := hwb
  have hd₀ (x) : d x ≠ 0 := norm_pos_iff.1 (hc.trans_le (hdc x))
  have hd' : MemLp d ∞ μ := by
    obtain ⟨C, hC⟩ := hdb
    exact memLp_top_of_bound hd.aestronglyMeasurable C (.of_forall hC)
  have hw : MemLp w 2 μ := .of_bound hwm.aestronglyMeasurable W (.of_forall hW)
  have bdd {u : X → 𝕜} (hu : Measurable u ∧ ∃ B, ∀ x, ‖u x‖ ≤ B) : MemLp u 2 μ :=
    .of_bound hu.1.aestronglyMeasurable hu.2.choose (.of_forall hu.2.choose_spec)
  set g : Lp 𝕜 2 μ := Ring.inverse (mulOperator μ d - integralOperator 𝕜 μ k) (hw.toLp w) with hg
  have hgw : (mulOperator μ d - integralOperator 𝕜 μ k) g = hw.toLp w :=
    congrArg (fun S : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ ↦ S (hw.toLp w)) (Ring.mul_inverse_cancel _ hunit)
  let u (x : X) : 𝕜 := (d x)⁻¹ * (w x + integralTransform μ k g x)
  have hug : u =ᵐ[μ] g := by
    have h := hw.coeFn_toLp
    rw [← hgw, sub_apply] at h
    filter_upwards [h, Lp.coeFn_sub (mulOperator μ d g) (integralOperator 𝕜 μ k g),
      coeFn_mulOperator hd' g, coeFn_integralOperator hk.memLp_uncurry g] with x h₁ h₂ h₃ h₄
    simp only [u]
    rw [← h₁, h₂, Pi.sub_apply, h₃, h₄, sub_add_cancel, inv_mul_cancel_left₀ (hd₀ x)]
  have hum : Measurable u := hd.inv.mul
    (hwm.add (hk.stronglyMeasurable_integralTransform (Lp.aestronglyMeasurable g)).measurable)
  have heq (x) : d x * u x - integralTransform μ k u x = w x := by
    rw [integralTransform_congr_ae hug]
    simp only [u, mul_inv_cancel_left₀ (hd₀ x), add_sub_cancel_right]
  have huL : MemLp u 2 μ := (memLp_congr_ae hug).2 (Lp.memLp g)
  refine ⟨u, ⟨⟨hum, _, hk.norm_le_of_sub_integralTransform_eq hd hdb hc hdc hunit le_rfl hW huL
    heq⟩, heq⟩, ?_⟩
  rintro v ⟨hv, hveq⟩
  ext x
  have hdiff (x) : d x * (v - u) x - integralTransform μ k (v - u) x = 0 := by
    have h : integralTransform μ k (v - u) x =
        integralTransform μ k v x - integralTransform μ k u x := by
      simp only [integralTransform, Pi.sub_apply, smul_sub]
      exact integral_sub (hk.integrable_smul (bdd hv) x) (hk.integrable_smul huL x)
    rw [h, Pi.sub_apply, ← sub_self (w x)]
    nth_rw 1 [← hveq x]
    rw [← heq x]
    ring
  have h := hk.norm_le_of_sub_integralTransform_eq (W := 0) hd hdb hc hdc hunit le_rfl
    (w := fun _ ↦ 0) (by simp) ((bdd hv).sub huL) hdiff x
  rw [mul_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- A unimodular multiplication minus the integral operator of a uniformly primitive kernel is
invertible on `L²`, with a constant depending on `M`, `ρ`, `L` only. With
`existsUnique_sub_integralTransform_eq` it is invertible on bounded functions as well. -/
@[blueprint "cor:unimodular-minus-kernel"
  (title := /-- Unimodular multiplication minus a primitive kernel -/)
  (statement := /-- In the setting of \cref{thm:gap-uniform}, let $\|T_k\|\le1$ and $|d|=1$ almost everywhere, and let $\theta=\bigl|1-\|T_k\|\int d\,f^2\,d\mu\bigr|>0$. With $D$ as in \cref{def:multiplication-operator}, $D-T_k$ is invertible on $L^2(\mu;\mathbb K)$ and $\|(D-T_k)^{-1}\|\le\dfrac{10\,L\,M^{3L}}{\rho^3\,\theta}$. -/)
  (proof := /-- Apply \cref{thm:unitary-inverse} with the unitary of \cref{lem:multiplication-unitary} and the gap $g=\rho^3/(LM^{3L})$ of \cref{thm:gap-uniform}, which is at most $1$ by \cref{lem:primitive-norm-lower}. The operator $T_k$ is symmetric by \cref{lem:integral-operator-symmetric}, and $f$ is a unit eigenvector by \cref{lem:norm-of-real-one} and \cref{lem:eigenfunction-to-eigenvector}. -/)
  (latexEnv := "corollary")]
theorem HasL2Rows.isUnit_mulOperator_sub_and_norm_inverse_le (hk : HasL2Rows μ k M)
    (hk₀ : ∀ x y, 0 ≤ k x y) (hsymm : ∀ x y, k x y = k y x) {L : ℕ} {ρ : ℝ}
    (hprim : IsUniformlyPrimitive μ k ρ L)
    {f : X → ℝ} (hfm : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∫ x, f x ^ 2 ∂μ = 1)
    (hkf : ∀ x, ∫ y, k x y * f y ∂μ = ‖integralOperator ℝ μ k‖ * f x)
    (hT : ‖integralOperator ℝ μ k‖ ≤ 1) (hd : AEStronglyMeasurable d μ)
    (hd₁ : ∀ᵐ x ∂μ, ‖d x‖ = 1)
    (hne : (‖integralOperator ℝ μ k‖ : 𝕜) * ∫ x, d x * (f x : 𝕜) ^ 2 ∂μ ≠ 1) :
    IsUnit (mulOperator μ d - integralOperator 𝕜 μ k) ∧
      ‖Ring.inverse (mulOperator μ d - integralOperator 𝕜 μ k)‖ ≤
        10 / (ρ ^ 3 / (L * M ^ (3 * L)) *
          ‖1 - (‖integralOperator ℝ μ k‖ : 𝕜) * ∫ x, d x * (f x : 𝕜) ^ 2 ∂μ‖) := by
  have hρ := hprim.pos
  have hf := memLp_two_of_integral_sq_eq_one hfm hf₁
  have hr := hk.norm_integralOperator_pos (𝕜 := ℝ) hprim
  have hM : 0 < (M : ℝ) := hr.trans_le hk.norm_integralOperator_le
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hprim.ne_zero
  have hg : ρ ^ 3 / (L * M ^ (3 * L)) ≤ 1 := by
    have h : ρ ≤ (M : ℝ) ^ L := (hk.le_norm_integralOperator_pow (𝕜 := ℝ) hprim).trans
      (pow_le_pow_left₀ hr.le hk.norm_integralOperator_le L)
    rw [div_le_one (by positivity)]
    calc
      ρ ^ 3 ≤ ((M : ℝ) ^ L) ^ 3 := by gcongr
      _ = 1 * (M : ℝ) ^ (3 * L) := by ring
      _ ≤ _ := by gcongr
  have hin : ⟪(hf.ofReal (K := 𝕜)).toLp _, mulOperator μ d ((hf.ofReal (K := 𝕜)).toLp _)⟫_𝕜 =
      ∫ x, d x * (f x : 𝕜) ^ 2 ∂μ := by
    rw [inner_toLp_ofReal hf]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulOperator (memLp_top_of_bound hd 1 (hd₁.mono fun _ h ↦ h.le))
      ((hf.ofReal (K := 𝕜)).toLp _), (hf.ofReal (K := 𝕜)).coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]
    ring
  have h := ContinuousLinearMap.isUnit_unitary_sub_and_norm_inverse_le
    (mulOperator_mem_unitary hd hd₁) (isSymmetric_integralOperator hsymm)
    (norm_toLp_ofReal_eq_one hf hf₁)
    (integralOperator_toLp_ofReal_eq_smul hk.memLp_uncurry hf (.of_forall hkf))
    (by rwa [abs_norm]) (by positivity) hg (fun v hv ↦ ?_) (by rwa [hin])
  · rwa [hin] at h
  · refine (hk.norm_integralOperator_apply_le hk₀ hsymm hprim hfm hf₀ hf₁ hkf
      (by rwa [inner_toLp_ofReal hf] at hv)).trans ?_
    rw [norm_integralOperator_eq_real]
    gcongr
    exact mul_le_of_le_one_right (sub_nonneg.2 hg) hT

end MeasureTheory

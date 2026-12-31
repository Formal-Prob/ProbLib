/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.ErrorScale
public import ProbLib.QVE.Cubic.Expansion

import Architect
import ProbLib.Analysis.Cubic.Normalization

/-!
# Stability of the quadratic vector equation where the density is small

Let `m` be a solution with a cubic expansion, `QVE.IsCubicExpansion`, and let `g` be a nearby solution
with error `d`. This file bounds `g - m` in terms of `d` and three numbers that belong to `m`: the size
`α` of `Im m`, the distance `β` of the saturated norm to `1`, and `|σ|`. They enter through
`β + α |σ| + α²` and `α + |σ|`, the sizes of the linear and the quadratic coefficient of the cubic
equation for the component `Θ` of `g - m` in the bad direction. The error enters through
`δ = D² + |∫ ‖m‖ b d| + |∫ t d|` with `D = sup ‖d‖` and fixed functions `b, t`. When `d` is random, the
two averages are much smaller than `D`.

The cubic equation also excludes a band of values of `Θ`. This statement concerns one spectral
parameter, so the error has to be known only at the points of a grid, and only where `g` is
already close to `m`. Continuity in the spectral parameter then carries a bound from one point of the
grid to the next. No information on the shape of the density is used. The sizes of `α`, `β`, `σ` in terms
of the distance to the support are left to the user.

## Use in the local law

The local law follows Section 4 of [ajanki_erdos_kruger2017]. It uses two of the results, through
`QVE.IsScaleStable`.
* `QVE.exists_forall_norm_badComponent_notMem_Icc` gives the rough bound of `Θ` and every step from a
  bound of `Θ` to a better one.
* `QVE.exists_forall_norm_integral_mul_sub_le` bounds the averages of `g - m` in the averaged local
  law.

## Main definitions

* `QVE.cubicLinearSize`: the number `β + α |σ| + α²`.
* `QVE.cubicQuadraticSize`: the number `α + |σ|`.

## Main statements

* `QVE.exists_forall_exists_normalForm`: the cubic equation `Θ³ + π₂ Θ² + π₁ Θ = O(δ)` with two-sided
  bounds of the coefficients.
* `QVE.exists_forall_sum_le_of_norm_sub_le`: stability under an a priori bound of `g - m`.
* `QVE.exists_forall_norm_integral_mul_sub_le`: averages of `g - m`.
* `QVE.exists_forall_norm_badComponent_notMem_Icc`: a forbidden band for `Θ`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Proposition 10.1 and Theorem 2.12
* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Theorem 4.2 and Section 4.4

## Tags

quadratic vector equation, cubic equation, stability, bootstrap
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Complex

namespace QVE

universe u

/-- The size `β + α (α + |σ|)` of the linear coefficient of the cubic equation. It vanishes only if
`α = β = 0`. -/
@[blueprint "def:qve-cubic-linear-size"
  (title := /-- Size of the linear coefficient -/)
  (statement := /-- With $\alpha,\beta,\sigma$ from \cref{def:qve-cubic-alpha,def:qve-cubic-beta,def:qve-cubic-sigma} let $A=\beta+\alpha(\alpha+|\sigma|)$, the number of \cref{def:cubic-error-linear-size} for $\beta,\alpha,|\sigma|$. -/)]
def cubicLinearSize {X : Type*} [MeasurableSpace X] (π : Measure X) [SFinite π] (S : X → X → ℝ)
    (m : X → ℂ) (f : X → ℝ) : ℝ :=
  CubicEquation.linearSize (cubicBeta π S m) (cubicAlpha π m f) |cubicSigma π m f|

/-- The size `α + |σ|` of the quadratic coefficient of the cubic equation. It vanishes at a cubic root
singularity of the solution. -/
@[blueprint "def:qve-cubic-quadratic-size"
  (title := /-- Size of the quadratic coefficient -/)
  (statement := /-- With $\alpha,\sigma$ from \cref{def:qve-cubic-alpha,def:qve-cubic-sigma} let $B=\alpha+|\sigma|$. -/)]
def cubicQuadraticSize {X : Type*} [MeasurableSpace X] (π : Measure X) (m : X → ℂ)
    (f : X → ℝ) : ℝ :=
  cubicAlpha π m f + |cubicSigma π m f|

/-- The linear size as a sum of three terms. -/
-- leanbrowse: supporting = the three terms of the linear size
@[blueprint "lem:qve-cubic-linear-size"
  (title := /-- The size of the linear coefficient as a sum -/)
  (statement := /-- The number of \cref{def:qve-cubic-linear-size} is $\beta+\alpha|\sigma|+\alpha^2$, with $\alpha,\beta,\sigma$ from \cref{def:qve-cubic-alpha,def:qve-cubic-beta,def:qve-cubic-sigma}. -/)
  (proof := /-- Expand the product. -/)
  (latexEnv := "lemma")]
theorem cubicLinearSize_eq {X : Type*} [MeasurableSpace X] (π : Measure X) [SFinite π]
    (S : X → X → ℝ) (m : X → ℂ) (f : X → ℝ) : cubicLinearSize π S m f =
      cubicBeta π S m + cubicAlpha π m f * |cubicSigma π m f| + cubicAlpha π m f ^ 2 := by
  rw [cubicLinearSize, CubicEquation.linearSize]; ring

section Pointwise

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ}
  {a : X → ℝ} {z : ℂ} {m : X → ℂ} {f : X → ℝ} {b t : X → ℂ} {μ₁ μ₂ μ₃ : ℂ} {C : ℝ}

/-- The size of the imaginary part is nonnegative in a cubic expansion. -/
@[blueprint "lem:qve-cubic-alpha-nonneg"
  (title := /-- The coefficient $\alpha$ is non-negative -/)
  (statement := /-- In a cubic expansion, \cref{def:qve-cubic-expansion}, on a probability space, $\alpha\ge0$, \cref{def:qve-cubic-alpha}. -/)
  (proof := /-- $0\le|b-f|\le C\alpha$ at some point. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = sign needed for the sizes of the coefficients
theorem IsCubicExpansion.cubicAlpha_nonneg (h : IsCubicExpansion π S a z m f b t μ₁ μ₂ μ₃ C) :
    0 ≤ cubicAlpha π m f := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
  have hC : 0 < C := by linarith [h.perron.one_le]
  exact nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (h.norm_b_sub_le x)) hC

/-- The number `β` lies in `[0, 1]` in a cubic expansion. -/
@[blueprint "lem:qve-cubic-beta-mem"
  (title := /-- Range of the distance of the saturated norm to one -/)
  (statement := /-- In a cubic expansion, \cref{def:qve-cubic-expansion}, $0\le\beta\le1$, \cref{def:qve-cubic-beta}. -/)
  (proof := /-- The lower bound is part of the definition, and $1-\beta$ is a norm. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = range needed for the sizes of the coefficients
theorem IsCubicExpansion.cubicBeta_mem_Icc (h : IsCubicExpansion π S a z m f b t μ₁ μ₂ μ₃ C) :
    cubicBeta π S m ∈ Icc 0 1 :=
  ⟨h.beta_nonneg, sub_le_self _ (norm_nonneg _)⟩

/-- Bounds of the sizes of the coefficients. The choice `q = α` is always admissible in the a priori
bound of `QVE.exists_forall_sum_le_of_norm_sub_le`. -/
@[blueprint "lem:qve-cubic-size-bounds"
  (title := /-- Bounds of the sizes of the coefficients -/)
  (statement := /-- In a cubic expansion with constant $C$, \cref{def:qve-cubic-expansion}, on a probability space, the numbers of \cref{def:qve-cubic-linear-size,def:qve-cubic-quadratic-size} satisfy $A,B\ge0$, $\alpha B\le A$, $\alpha^2\le A$, and $A\le4C$ if $\alpha\le1$. -/)
  (proof := /-- Use $0\le\alpha$, \cref{lem:qve-cubic-alpha-nonneg}, $0\le\beta\le1$, \cref{lem:qve-cubic-beta-mem}, and $|\sigma|\le C$ in \cref{lem:qve-cubic-linear-size}. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = elementary bounds of the two sizes
theorem IsCubicExpansion.size_bounds (h : IsCubicExpansion π S a z m f b t μ₁ μ₂ μ₃ C) :
    0 ≤ cubicLinearSize π S m f ∧ 0 ≤ cubicQuadraticSize π m f ∧
      cubicAlpha π m f * cubicQuadraticSize π m f ≤ cubicLinearSize π S m f ∧
      cubicAlpha π m f ^ 2 ≤ cubicLinearSize π S m f ∧
      (cubicAlpha π m f ≤ 1 → cubicLinearSize π S m f ≤ 4 * C) := by
  have hα := h.cubicAlpha_nonneg
  obtain ⟨hβ, hβ1⟩ := h.cubicBeta_mem_Icc
  have hC := h.perron.one_le
  have hσ := h.abs_sigma_le
  have p : 0 ≤ cubicAlpha π m f * |cubicSigma π m f| := by positivity
  rw [cubicLinearSize_eq, cubicQuadraticSize]
  refine ⟨by positivity, by positivity, by linarith, by linarith, fun h1 ↦ ?_⟩
  have h2 : cubicAlpha π m f * |cubicSigma π m f| ≤ 1 * C := by gcongr
  have h3 : cubicAlpha π m f ^ 2 ≤ 1 := pow_le_one₀ hα h1
  linarith

/-- The component in the bad direction is bounded by the supremum. -/
@[blueprint "lem:qve-bad-component-bound"
  (title := /-- Bound of the bad component -/)
  (statement := /-- Let $\pi$ be a probability measure, $|f|\le C$, $|m|\ge c_0>0$ and $|h|\le r$ on $X$. Then $|\Theta(h)|\le\frac C{c_0}r$, \cref{def:qve-bad-component}. -/)
  (proof := /-- The weight $f/|m|$ is at most $C/c_0$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = bound by the supremum norm
theorem norm_badComponent_le {c₀ r : ℝ} {h : X → ℂ} (hc₀ : 0 < c₀)
    (hf : ∀ x, |f x| ≤ C) (hm : ∀ x, c₀ ≤ ‖m x‖) (hh : ∀ x, ‖h x‖ ≤ r) :
    ‖badComponent π m f h‖ ≤ C / c₀ * r := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure π
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf x₀)
  have := norm_integral_le_of_norm_le_const (μ := π) (f := fun x ↦ ((f x / ‖m x‖ : ℝ) : ℂ) * h x)
    (C := C / c₀ * r) (.of_forall fun x ↦ norm_mul_le_of_le ?_ (hh x))
  · rwa [probReal_univ, mul_one] at this
  · rw [norm_real, norm_div, norm_norm]
    exact div_le_div₀ hC (hf x) hc₀ (hm x)

/-- The bound of the bad component of a nearby solution, with the Perron function of an expansion. -/
@[blueprint "lem:qve-bad-component-expansion"
  (title := /-- Bound of the bad component in an expansion -/)
  (statement := /-- In a cubic expansion with constant $C$, \cref{def:qve-cubic-expansion}, on a probability space, let $|m|\ge c_0>0$ and $|g-m|\le r$ on $X$. Then $|\Theta(g-m)|\le\frac C{c_0}r$. -/)
  (proof := /-- The Perron function satisfies $0<f\le C$. Apply \cref{lem:qve-bad-component-bound}. -/)
  (latexEnv := "lemma")]
private theorem IsCubicExpansion.norm_badComponent_le
    (h : IsCubicExpansion π S a z m f b t μ₁ μ₂ μ₃ C) {c₀ r : ℝ} (hc₀ : 0 < c₀)
    (hm : ∀ x, c₀ ≤ ‖m x‖) {g : X → ℂ} (hg : ∀ x, ‖g x - m x‖ ≤ r) :
    ‖badComponent π m f (g - m)‖ ≤ C / c₀ * r := by
  refine QVE.norm_badComponent_le hc₀ (fun x ↦ ?_) hm hg
  have h1 : 0 < C⁻¹ := inv_pos.2 (by linarith [h.perron.one_le])
  rw [abs_of_nonneg (h1.le.trans (h.perron.inv_le x))]
  exact h.perron.le x

end Pointwise

/-! ### The cubic equation -/

/-- **The cubic equation in normal form.** The component `Θ` of `g - m` in the bad direction satisfies
`Θ³ + p₂ Θ² + p₁ Θ = O(D² + |∫ ‖m‖ b d| + |∫ t d|)`, where `‖p₁‖` is comparable to `β + α |σ| + α²` and
`‖p₂‖` to `α + |σ|`. The functions `b` and `t` belong to `m`, but `p₁` and `p₂` may depend on `g`. The
hypothesis `α ≤ ε` restricts the statement to a neighbourhood of the zeros of the density. -/
@[blueprint "thm:qve-cubic-normal-form"
  (title := /-- The cubic equation in normal form -/)
  (statement := /-- For all $C\ge1$ and $c_0>0$ there are $\varepsilon,r>0$ with $r\le C^{-1}$ and $K\ge1$ with the following property. Let $m$ have a cubic expansion with constant $C$ at $z$, \cref{def:qve-cubic-expansion}, on a probability space, with $|m|\ge c_0$ and $\alpha\le\varepsilon$, \cref{def:qve-cubic-alpha}. Let $g$ solve the equation at $z$ with error $d$, \cref{def:qve-perturbed}, where $|d|\le D\le1$ and $|g-m|\le r$ on $X$, and let $\Theta=\Theta(g-m)$, \cref{def:qve-bad-component}. With $A,B$ from \cref{def:qve-cubic-linear-size,def:qve-cubic-quadratic-size} there are $\pi_1,\pi_2\in\mathbb C$ with $A\le K|\pi_1|\le K^2A$, $B\le K|\pi_2|\le K^2B$ and \[|\Theta^3+\pi_2\Theta^2+\pi_1\Theta|\le K\Bigl(D^2+\Bigl|\int|m|b\,d\,d\pi\Bigr|+\Bigl|\int t\,d\,d\pi\Bigr|\Bigr).\] -/)
  (proof := /-- By \cref{lem:qve-bad-component-expansion} $\Theta$ is small if $r$ is small. Apply \cref{thm:cubic-normal-form} with $r=\int|m|bd+\Theta\int td$ and $E=D^2$; the signs of $\alpha,\beta$ and $\beta\le1$ are \cref{lem:qve-cubic-alpha-nonneg,lem:qve-cubic-beta-mem}. The size of $p_1$ is rewritten by \cref{lem:qve-cubic-linear-size}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_exists_normalForm {C c₀ : ℝ} (hC : 1 ≤ C) (hc₀ : 0 < c₀) :
    ∃ ε r K : ℝ, 0 < ε ∧ 0 < r ∧ r ≤ C⁻¹ ∧ 1 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X]
      {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ}
      {f : X → ℝ} {b t : X → ℂ} {μ₁ μ₂ μ₃ : ℂ},
      IsCubicExpansion π S a z m f b t μ₁ μ₂ μ₃ C → (∀ x, c₀ ≤ ‖m x‖) → cubicAlpha π m f ≤ ε →
      ∀ {g d : X → ℂ} {D : ℝ}, IsPerturbedSolution (profileKernel π S) a z d g → D ≤ 1 →
      (∀ x, ‖d x‖ ≤ D) → (∀ x, ‖g x - m x‖ ≤ r) →
      ∃ p₁ p₂ : ℂ,
        (cubicLinearSize π S m f ≤ K * ‖p₁‖ ∧ ‖p₁‖ ≤ K * cubicLinearSize π S m f) ∧
        (cubicQuadraticSize π m f ≤ K * ‖p₂‖ ∧ ‖p₂‖ ≤ K * cubicQuadraticSize π m f) ∧
        ‖badComponent π m f (g - m) ^ 3 + p₂ * badComponent π m f (g - m) ^ 2 +
          p₁ * badComponent π m f (g - m)‖ ≤
            K * (D ^ 2 + ‖∫ x, ‖m x‖ * b x * d x ∂π‖ + ‖∫ x, t x * d x ∂π‖) := by
  obtain ⟨ε, K, hε, hK, key⟩ := CubicEquation.exists_forall_exists_normalForm hC
  have hC0 : 0 < C := by linarith
  have hρ : 0 < min ε 1 * (c₀ / C) := by positivity
  refine ⟨ε, min C⁻¹ (min ε 1 * (c₀ / C)), K, hε, lt_min (by positivity) hρ, min_le_left _ _, hK,
    ?_⟩
  intro X _ π _ S a z m f b t μ₁ μ₂ μ₃ h hm hα g d D hg hD hd hgm
  have hΘ : ‖badComponent π m f (g - m)‖ ≤ min ε 1 := by
    refine (h.norm_badComponent_le hc₀ hm hgm).trans ?_
    calc C / c₀ * min C⁻¹ (min ε 1 * (c₀ / C)) ≤ C / c₀ * (min ε 1 * (c₀ / C)) := by
          gcongr; exact min_le_right _ _
      _ = min ε 1 := by field_simp
  have heq := h.equation g d D hg hD hd fun x ↦ (hgm x).trans (min_le_left _ _)
  set Θ := badComponent π m f (g - m)
  obtain ⟨hβ, hβ1⟩ := h.cubicBeta_mem_Icc
  obtain ⟨p₁, p₂, h1, h2, h3⟩ := key (r := (∫ x, ‖m x‖ * b x * d x ∂π) + Θ * ∫ x, t x * d x ∂π)
    hβ hβ1 h.cubicAlpha_nonneg hα h.im_le h.psi_nonneg h.psi_le h.abs_sigma_le h.inv_le
    h.linear h.quadratic h.cubic
    (hΘ.trans (min_le_left _ _)) (sq_nonneg D) (by rwa [← sub_sub])
  refine ⟨p₁, p₂, by rwa [cubicLinearSize_eq], h2, h3.trans ?_⟩
  have h4 : ‖Θ * ∫ x, t x * d x ∂π‖ ≤ 1 * ‖∫ x, t x * d x ∂π‖ := by
    rw [norm_mul]; gcongr; exact hΘ.trans (min_le_right _ _)
  have h5 := norm_add_le (∫ x, ‖m x‖ * b x * d x ∂π) (Θ * ∫ x, t x * d x ∂π)
  exact mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hK)

/-! ### Stability -/

/-- **Stability where the density is small.** Suppose that `‖g - m‖` is at most a small multiple of a
number `q` with `q (α + |σ|) ≤ β + α |σ| + α²` and `q² ≤ β + α |σ| + α²`; for example `q = α`. Then `Θ`
satisfies three bounds in terms of the error, and `g - m` is bounded by `Θ` and the error. If
`c (ρ² + ϖ ^ (2 / 3)) ≤ β + α |σ| + α²`, the bound of `Θ` is
`O(min {δ / ρ², δ / ϖ ^ (2 / 3), δ ^ (1 / 3)})`. -/
@[blueprint "thm:qve-cubic-stability"
  (title := /-- Cubic inequality for the bad component -/)
  (statement := /-- For all $C\ge1$ and $c_0>0$ there are $\varepsilon,\lambda>0$ and $K\ge1$ with the following property. Let $m$ have a cubic expansion with constant $C$ at $z$, \cref{def:qve-cubic-expansion}, on a probability space, with $|m|\ge c_0$ and $\alpha\le\varepsilon$, \cref{def:qve-cubic-alpha}, and let $A,B$ be as in \cref{def:qve-cubic-linear-size,def:qve-cubic-quadratic-size}. Let $q\ge0$ satisfy $qB\le A$ and $q^2\le A$. Let $g$ solve the equation at $z$ with error $d$, \cref{def:qve-perturbed}, where $|d|\le D\le1$ and $|g-m|\le\lambda q$ on $X$. Then $\Theta=\Theta(g-m)$, \cref{def:qve-bad-component}, satisfies \[|\Theta|^3+B|\Theta|^2+A|\Theta|\le K\Bigl(D^2+\Bigl|\int|m|b\,d\,d\pi\Bigr|+\Bigl|\int t\,d\,d\pi\Bigr|\Bigr),\] and $|g-m|\le K(|\Theta|+D)$ on $X$. -/)
  (proof := /-- Since $q^2\le A\le4C$ by \cref{lem:qve-cubic-size-bounds}, $\lambda q$ is at most the radius in \cref{thm:qve-cubic-normal-form} if $\lambda$ is small. By \cref{lem:qve-bad-component-expansion} $|\Theta|\le\frac C{c_0}\lambda q$, so the linear term dominates and \cref{prop:cubic-regime-size} applies. -/)
  (latexEnv := "theorem")]
theorem exists_forall_sum_le_of_norm_sub_le {C c₀ : ℝ} (hC : 1 ≤ C) (hc₀ : 0 < c₀) :
    ∃ ε lam K : ℝ, 0 < ε ∧ 0 < lam ∧ 1 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X]
      {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ}
      {f : X → ℝ} {b t : X → ℂ} {μ₁ μ₂ μ₃ : ℂ},
      IsCubicExpansion π S a z m f b t μ₁ μ₂ μ₃ C → (∀ x, c₀ ≤ ‖m x‖) → cubicAlpha π m f ≤ ε →
      ∀ {q : ℝ}, 0 ≤ q → q * cubicQuadraticSize π m f ≤ cubicLinearSize π S m f →
      q ^ 2 ≤ cubicLinearSize π S m f →
      ∀ {g d : X → ℂ} {D : ℝ}, IsPerturbedSolution (profileKernel π S) a z d g → D ≤ 1 →
      (∀ x, ‖d x‖ ≤ D) → (∀ x, ‖g x - m x‖ ≤ lam * q) →
      ‖badComponent π m f (g - m)‖ ^ 3 +
          cubicQuadraticSize π m f * ‖badComponent π m f (g - m)‖ ^ 2 +
          cubicLinearSize π S m f * ‖badComponent π m f (g - m)‖ ≤
        K * (D ^ 2 + ‖∫ x, ‖m x‖ * b x * d x ∂π‖ + ‖∫ x, t x * d x ∂π‖) ∧
      ∀ x, ‖g x - m x‖ ≤ K * (‖badComponent π m f (g - m)‖ + D) := by
  obtain ⟨ε, r, K, hε, hr, hrC, hK, key⟩ := exists_forall_exists_normalForm.{u} hC hc₀
  have hC0 : 0 < C := by linarith
  set lam := min (r / (2 * C)) (3 * K ^ 2 * (1 + C / c₀))⁻¹ with hlam
  have hlam0 : 0 < lam := by positivity
  refine ⟨min ε 1, lam, 5 * K ^ 2 + C, by positivity, hlam0, by nlinarith, ?_⟩
  intro X _ π _ S a z m f b t μ₁ μ₂ μ₃ h hm hα q hq hqB hqA g d D hg hD hd hgm
  obtain ⟨hA, hB, -, -, hA4⟩ := h.size_bounds
  have hq2 : q ≤ 2 * C := by
    have h1 := hqA.trans (hA4 (hα.trans (min_le_right _ _)))
    by_contra! h2
    nlinarith
  have hgr (x) : ‖g x - m x‖ ≤ r := (hgm x).trans <| by
    calc lam * q ≤ r / (2 * C) * (2 * C) := by gcongr; exact min_le_left _ _
      _ = r := by field_simp
  obtain ⟨p₁, p₂, h1, h2, h3⟩ := key h hm (hα.trans (min_le_left _ _)) hg hD hd hgr
  have hΘ := h.norm_badComponent_le hc₀ hm hgm
  have hsub := fun x ↦ (h.norm_sub_le g d D hg hD hd (fun x ↦ (hgr x).trans hrC) x).1
  set Θ := badComponent π m f (g - m)
  have h4 : 3 * K ^ 2 * ‖Θ‖ ≤ q := by
    calc 3 * K ^ 2 * ‖Θ‖ ≤ 3 * K ^ 2 * (C / c₀ * (lam * q)) := by gcongr
      _ ≤ 3 * K ^ 2 * ((1 + C / c₀) * (lam * q)) := by gcongr; linarith
      _ = lam * (3 * K ^ 2 * (1 + C / c₀)) * q := by ring
      _ ≤ (3 * K ^ 2 * (1 + C / c₀))⁻¹ * (3 * K ^ 2 * (1 + C / c₀)) * q := by
        gcongr; exact min_le_right _ _
      _ = q := by rw [inv_mul_cancel₀ (by positivity), one_mul]
  have hD0 : 0 ≤ D := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
    exact (norm_nonneg _).trans (hd x)
  constructor
  · refine (CubicEquation.sum_le_of_regime hK h1 h2 h3 (.inl ⟨?_, ?_⟩)).trans ?_
    · calc _ = 3 * K ^ 2 * ‖Θ‖ * cubicQuadraticSize π m f := by ring
        _ ≤ q * cubicQuadraticSize π m f := by gcongr
        _ ≤ _ := hqB
    · have h5 : ‖Θ‖ ≤ q := le_trans (le_mul_of_one_le_left (norm_nonneg _) (by nlinarith)) h4
      have h6 : 3 * K * ‖Θ‖ ≤ 3 * K ^ 2 * ‖Θ‖ := by gcongr; nlinarith
      calc 3 * K * ‖Θ‖ ^ 2 = 3 * K * ‖Θ‖ * ‖Θ‖ := by ring
        _ ≤ q * q := by gcongr; exact h6.trans h4
        _ ≤ _ := by rwa [← sq]
    · gcongr; linarith
  · exact fun x ↦ (hsub x).trans (by gcongr; nlinarith)

/-- **Averages of `g - m`.** For a bounded weight `w` the average `∫ w (g - m)` is controlled by `Θ`, the
square of the error, and one average of the error against a bounded weight `w'` that does not depend
on `g`. -/
@[blueprint "prop:qve-cubic-average"
  (title := /-- Averages of the difference to a perturbed solution -/)
  (statement := /-- For all $C\ge1$, $\Phi$ and $c_0>0$ there is $K\ge1$ with the following property. Let $m$ have a cubic expansion with constant $C$ at $z$, \cref{def:qve-cubic-expansion}, on a probability space, with $c_0\le|m|\le\Phi$, and let $w$ be measurable with $|w|\le W$. There is a measurable $w'$ with $|w'|\le KW$ such that for all $g,d$ that solve the equation at $z$, \cref{def:qve-perturbed}, with $|d|\le D\le1$ and $|g-m|\le C^{-1}$ on $X$, \[\Bigl|\int w(g-m)\,d\pi\Bigr|\le KW\bigl(|\Theta(g-m)|+D^2\bigr)+\Bigl|\int w'd\,d\pi\Bigr|.\] -/)
  (proof := /-- Use the last field of the expansion, $|\int w|m|b|\le W\Phi C$, and $|\Theta|\le c_0^{-1}$ from \cref{lem:qve-bad-component-expansion}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_norm_integral_mul_sub_le {C Φ c₀ : ℝ} (hC : 1 ≤ C) (hc₀ : 0 < c₀) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X]
      {π : Measure X} [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ}
      {f : X → ℝ} {b t : X → ℂ} {μ₁ μ₂ μ₃ : ℂ},
      IsCubicExpansion π S a z m f b t μ₁ μ₂ μ₃ C → (∀ x, c₀ ≤ ‖m x‖) → (∀ x, ‖m x‖ ≤ Φ) →
      ∀ {w : X → ℂ} {W : ℝ}, Measurable w → (∀ x, ‖w x‖ ≤ W) →
      ∃ w' : X → ℂ, Measurable w' ∧ (∀ x, ‖w' x‖ ≤ K * W) ∧ ∀ {g d : X → ℂ} {D : ℝ},
        IsPerturbedSolution (profileKernel π S) a z d g → D ≤ 1 → (∀ x, ‖d x‖ ≤ D) →
        (∀ x, ‖g x - m x‖ ≤ C⁻¹) →
        ‖∫ x, w x * (g x - m x) ∂π‖ ≤
          K * W * (‖badComponent π m f (g - m)‖ + D ^ 2) + ‖∫ x, w' x * d x ∂π‖ := by
  have hC0 : 0 < C := by linarith
  have hK : 0 ≤ C * |Φ| + C / c₀ := by positivity
  refine ⟨C + C * |Φ| + C / c₀, by linarith, ?_⟩
  intro X _ π _ S a z m f b t μ₁ μ₂ μ₃ h hm hmΦ w W hw hwW
  obtain ⟨w', hw', hw'W, key⟩ := h.average w W hw hwW
  have hW : 0 ≤ W := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
    exact (norm_nonneg _).trans (hwW x)
  have hc : 0 ≤ C / c₀ := by positivity
  refine ⟨w', hw', fun x ↦ (hw'W x).trans ?_, fun {g d D} hg hD hd hgm ↦ ?_⟩
  · gcongr
    linarith [mul_nonneg hC0.le (abs_nonneg Φ)]
  have h1 := key g d D hg hD hd hgm
  have h2 := h.norm_badComponent_le hc₀ hm hgm
  rw [show C / c₀ * C⁻¹ = c₀⁻¹ by field_simp] at h2
  set Θ := badComponent π m f (g - m)
  have h3 : ‖∫ x, w x * (‖m x‖ * b x) ∂π‖ ≤ W * (|Φ| * C) := by
    have := norm_integral_le_of_norm_le_const (μ := π) (f := fun x ↦ w x * (‖m x‖ * b x))
      (.of_forall fun x ↦ norm_mul_le_of_le (hwW x) (norm_mul_le_of_le
        ((norm_real _).trans_le ((norm_norm _).trans_le ((hmΦ x).trans (le_abs_self Φ))))
        (h.norm_b_le x)))
    rwa [probReal_univ, mul_one] at this
  have h4 : ‖Θ * ∫ x, w x * (‖m x‖ * b x) ∂π‖ ≤ ‖Θ‖ * (W * (|Φ| * C)) := by
    rw [norm_mul]; gcongr
  have h5 : C * W * ‖Θ‖ ^ 2 ≤ C * W * (c₀⁻¹ * ‖Θ‖) := by rw [sq]; gcongr
  have h6 := norm_le_norm_sub_add (∫ x, w x * (g x - m x) ∂π)
    (Θ * (∫ x, w x * (‖m x‖ * b x) ∂π) + ∫ x, w' x * d x ∂π)
  rw [← sub_sub] at h6
  have h7 := norm_add_le (Θ * ∫ x, w x * (‖m x‖ * b x) ∂π) (∫ x, w' x * d x ∂π)
  have h8 : 0 ≤ (C * |Φ| + C / c₀) * (W * D ^ 2) + C * (W * ‖Θ‖) := by positivity
  calc _ ≤ C * W * (‖Θ‖ ^ 2 + D ^ 2) + ‖Θ‖ * (W * (|Φ| * C)) + ‖∫ x, w' x * d x ∂π‖ := by linarith
    _ ≤ C * W * (c₀⁻¹ * ‖Θ‖) + C * W * D ^ 2 + ‖Θ‖ * (W * (|Φ| * C)) +
        ‖∫ x, w' x * d x ∂π‖ := by linarith
    _ ≤ C * W * (c₀⁻¹ * ‖Θ‖) + C * W * D ^ 2 + ‖Θ‖ * (W * (|Φ| * C)) +
        ‖∫ x, w' x * d x ∂π‖ + ((C * |Φ| + C / c₀) * (W * D ^ 2) + C * (W * ‖Θ‖)) := by linarith
    _ = _ := by rw [div_eq_mul_inv]; ring

/-! ### A forbidden band -/

/-- **A forbidden band for the bad component.** Let `g` be close to `m`. If one of the three terms of the
cubic equation dominates as long as `lo ≤ ‖Θ‖ ≤ hi`, and the three terms at `lo` add up to more than a
multiple of the error, then `‖Θ‖` is not in `[lo, hi]`. In the first and the third case only an upper
bound of `α + |σ|` is needed; well inside a gap of the support no lower bound is known. -/
@[blueprint "thm:qve-cubic-band"
  (title := /-- A forbidden band for the bad component -/)
  (statement := /-- For all $C\ge1$ and $c_0>0$ there are $\varepsilon,r>0$ and $K\ge1$ with the following property. Let $m$ have a cubic expansion with constant $C$ at $z$, \cref{def:qve-cubic-expansion}, on a probability space, with $|m|\ge c_0$ and $\alpha\le\varepsilon$, \cref{def:qve-cubic-alpha}, and let $g$ solve the equation at $z$ with error $d$, \cref{def:qve-perturbed}, where $|d|\le D\le1$ and $|g-m|\le r$ on $X$. Let $A,B$ be as in \cref{def:qve-cubic-linear-size,def:qve-cubic-quadratic-size}, and let $l\ge0$ and $h$ satisfy \[(KBh\le A,\ Kh^2\le A)\quad\text{or}\quad(KA\le Bl,\ Kh\le B)\quad\text{or}\quad(KA\le l^2,\ KB\le l)\] and \[K\Bigl(D^2+\Bigl|\int|m|b\,d\,d\pi\Bigr|+\Bigl|\int t\,d\,d\pi\Bigr|\Bigr)<l^3+Bl^2+Al.\] Then $|\Theta(g-m)|\notin[l,h]$, \cref{def:qve-bad-component}. -/)
  (proof := /-- If $l\le|\Theta|\le h$, then \cref{thm:qve-cubic-normal-form,prop:cubic-band-size} contradict the assumption on the error. The sizes $A,B$ are nonnegative by \cref{lem:qve-cubic-size-bounds}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_badComponent_notMem_Icc {C c₀ : ℝ} (hC : 1 ≤ C) (hc₀ : 0 < c₀) :
    ∃ ε r K : ℝ, 0 < ε ∧ 0 < r ∧ 1 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ} {f : X → ℝ}
      {b t : X → ℂ} {μ₁ μ₂ μ₃ : ℂ}, IsCubicExpansion π S a z m f b t μ₁ μ₂ μ₃ C →
      (∀ x, c₀ ≤ ‖m x‖) → cubicAlpha π m f ≤ ε → ∀ {g d : X → ℂ} {D lo hi : ℝ},
      IsPerturbedSolution (profileKernel π S) a z d g → D ≤ 1 → (∀ x, ‖d x‖ ≤ D) →
      (∀ x, ‖g x - m x‖ ≤ r) → 0 ≤ lo →
      (K * (cubicQuadraticSize π m f * hi) ≤ cubicLinearSize π S m f ∧
          K * hi ^ 2 ≤ cubicLinearSize π S m f) ∨
        (K * cubicLinearSize π S m f ≤ cubicQuadraticSize π m f * lo ∧
          K * hi ≤ cubicQuadraticSize π m f) ∨
        (K * cubicLinearSize π S m f ≤ lo ^ 2 ∧ K * cubicQuadraticSize π m f ≤ lo) →
      K * (D ^ 2 + ‖∫ x, ‖m x‖ * b x * d x ∂π‖ + ‖∫ x, t x * d x ∂π‖) <
        lo ^ 3 + cubicQuadraticSize π m f * lo ^ 2 + cubicLinearSize π S m f * lo →
      ‖badComponent π m f (g - m)‖ ∉ Icc lo hi := by
  obtain ⟨ε, r, K, hε, hr, -, hK, key⟩ := exists_forall_exists_normalForm.{u} hC hc₀
  refine ⟨ε, r, 5 * K ^ 2, hε, hr, by nlinarith, ?_⟩
  intro X _ π _ S a z m f b t μ₁ μ₂ μ₃ h hm hα g d D lo hi hg hD hd hgm hlo hreg hKδ hΘ
  obtain ⟨p₁, p₂, h1, h2, h3⟩ := key h hm hα hg hD hd hgm
  obtain ⟨hA, hB, -⟩ := h.size_bounds
  exact hKδ.not_ge (CubicEquation.sum_le_of_mem_Icc hK hA hB hlo h1 h2 h3 hΘ hreg)

end QVE

end

end

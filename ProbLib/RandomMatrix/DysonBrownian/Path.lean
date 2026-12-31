/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Fin.Basic

import Architect
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The equation of Dyson Brownian motion

Dyson Brownian motion with parameter `β` is the solution of the stochastic differential equation

  `dλ_i = √(2 / (β N)) dB_i + N⁻¹ ∑_{j ≠ i} (λ_i - λ_j)⁻¹ dt`, `λ_1 > ⋯ > λ_N`.

The noise is additive, so the equation can be read path by path as an integral equation for a
continuous function; no stochastic integral is needed. This file contains the theory of the integral
equation for an arbitrary continuous driving path `w`. The drift is monotone on the set of
configurations with a fixed order. Therefore the difference of two solutions with the same driving
path decreases in a strong sense: `∑ i, θ (X t i - Y t i)` is antitone in `t` for every convex `θ`.

## Main definitions

* `RandomMatrix.dysonDrift`: the drift `N⁻¹ ∑_{j ≠ i} (x_i - x_j)⁻¹`.
* `RandomMatrix.IsDysonPath`: the integral equation, for a given initial value and driving path.

## Main statements

* `RandomMatrix.IsDysonPath.antitone_sum_comp_sub`: the contraction for convex functions.
* `RandomMatrix.IsDysonPath.eq`: uniqueness.
* `RandomMatrix.IsDysonPath.sub_le`: the maximum principle.

## Sources

The definitions, the contraction, the uniqueness and the comparison theorem are adapted from TauCeti,
commit 5d07c80, files `Drift.lean` and `Basic.lean` of `Probability/DysonBrownianMotion` in
`TauCeti/`; modified by the ProbLib contributors. The convex function `θ` and the maximum principle
are not there.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Section 4.3.
* E. Cépa, D. Lépingle, *Diffusing particles with electrostatic repulsion*, 1997.

## Tags

Dyson Brownian motion, random matrix, Coulomb repulsion
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped NNReal

namespace RandomMatrix

variable {ι : Type*} [Fintype ι]

/-- The square of the positive part is differentiable. -/
@[blueprint "lem:positive-part-square"
  (title := /-- The square of the positive part -/)
  (statement := /-- The derivative of $u\mapsto\max(u-c,0)^2$ is $2\max(u-c,0)$. -/)
  (proof := /-- For $u\ne c$ this is clear. At $u=c$ the function is at most $(u-c)^2$. -/)
  (latexEnv := "lemma")]
theorem hasDerivAt_max_sub_zero_sq (c u : ℝ) :
    HasDerivAt (fun u ↦ max (u - c) 0 ^ 2) (2 * max (u - c) 0) u := by
  have h₁ : HasDerivAt (fun u ↦ (u - c) ^ 2) (2 * (u - c)) u := by
    simpa using ((hasDerivAt_id u).sub_const c).fun_pow 2
  rcases lt_trichotomy u c with hu | rfl | hu
  · rw [max_eq_right (by linarith), mul_zero]
    refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu] with v hv
    rw [max_eq_right (by linarith [mem_Iio.1 hv])]; simp
  · rw [sub_self, max_self, mul_zero]
    refine HasDerivAt.of_isLittleO ?_
    have h₂ := h₁.isLittleO
    simp only [sub_self, mul_zero, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, max_self] at h₂ ⊢
    refine (Asymptotics.IsBigO.of_bound 1 (.of_forall fun v ↦ ?_)).trans_isLittleO h₂
    rw [one_mul, norm_pow, norm_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (norm_nonneg _)
  · rw [max_eq_left (by linarith)]
    refine h₁.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [max_eq_left (by linarith [mem_Ioi.1 hv])]

/-! ### The drift -/

/-- **The drift of Dyson Brownian motion**, `N⁻¹ ∑_{j ≠ i} (x_i - x_j)⁻¹`, where `N` is the number of
particles. The term `j = i` of the sum is `0⁻¹ = 0`. More generally, pairs of equal coordinates do not
contribute. -/
@[blueprint "def:dyson-drift"
  (title := /-- The drift of Dyson Brownian motion -/)
  (statement := /-- For $x\in\mathbb R^N$, $b_i(x)=\frac1N\sum_{j:\,x_j\ne x_i}\frac1{x_i-x_j}$. -/)]
noncomputable def dysonDrift (x : ι → ℝ) (i : ι) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ j, (x i - x j)⁻¹

/-- Pairing with an antisymmetric matrix. -/
@[blueprint "lem:antisymmetric-pairing"
  (title := /-- Pairing with an antisymmetric matrix -/)
  (statement := /-- If $k_{ij}=-k_{ji}$, then $\sum_iw_i\sum_jk_{ij}=\frac12\sum_{i,j}(w_i-w_j)k_{ij}$. -/)
  (proof := /-- Exchange $i$ and $j$ in half of the sum. -/)
  (latexEnv := "lemma")]
theorem sum_mul_sum_of_antisymm {k : ι → ι → ℝ} (hk : ∀ i j, k i j = -k j i) (w : ι → ℝ) :
    ∑ i, w i * ∑ j, k i j = 2⁻¹ * ∑ i, ∑ j, (w i - w j) * k i j := by
  have h : ∑ i, ∑ j, w j * k i j = -∑ i, w i * ∑ j, k i j := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [hk j i]; ring
  simp only [sub_mul, sum_sub_distrib, h, ← mul_sum]
  ring

/-- The drift has mean zero. -/
@[blueprint "lem:dyson-drift-sum"
  (title := /-- The drift conserves the centre of mass -/)
  (statement := /-- For the drift of \cref{def:dyson-drift}, $\sum_ib_i(x)=0$. -/)
  (proof := /-- \cref{lem:antisymmetric-pairing} with $w=1$. -/)
  (latexEnv := "lemma")]
theorem sum_dysonDrift (x : ι → ℝ) : ∑ i, dysonDrift x i = 0 := by
  have h := sum_mul_sum_of_antisymm (k := fun i j ↦ (x i - x j)⁻¹)
    (fun i j ↦ by rw [← neg_sub (x j), inv_neg]) fun _ ↦ 1
  simp only [one_mul, sub_self, zero_mul, sum_const_zero, mul_zero] at h
  simp only [dysonDrift, ← mul_sum, h, mul_zero]

/-- **Monotonicity of the drift.** -/
@[blueprint "lem:dyson-drift-monotone"
  (title := /-- Monotonicity of the drift -/)
  (statement := /-- Let $x,y\in\mathbb R^N$ satisfy $(x_i-x_j)(y_i-y_j)>0$ for $i\ne j$, and let $\varphi$ be non-decreasing. Then $\sum_i(b_i(x)-b_i(y))\varphi(x_i-y_i)\le0$, with the drift of \cref{def:dyson-drift}. -/)
  (proof := /-- By \cref{lem:antisymmetric-pairing} it suffices that $(\varphi(x_i-y_i)-\varphi(x_j-y_j))\big((x_i-x_j)^{-1}-(y_i-y_j)^{-1}\big)\le0$. If $x_i-y_i\ge x_j-y_j$, then $x_i-x_j\ge y_i-y_j$, and both have the same sign. -/)
  (latexEnv := "lemma")]
theorem sum_dysonDrift_sub_mul_nonpos {x y : ι → ℝ}
    (h : Pairwise fun i j ↦ 0 < (x i - x j) * (y i - y j)) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    ∑ i, (dysonDrift x i - dysonDrift y i) * φ (x i - y i) ≤ 0 := by
  have e : ∑ i, (dysonDrift x i - dysonDrift y i) * φ (x i - y i) = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, φ (x i - y i) * ∑ j, ((x i - x j)⁻¹ - (y i - y j)⁻¹) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by simp only [dysonDrift, sum_sub_distrib]; ring
  rw [e, sum_mul_sum_of_antisymm fun i j ↦ by
    rw [← neg_sub (x j), ← neg_sub (y j), inv_neg, inv_neg]; ring]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) <| mul_nonpos_of_nonneg_of_nonpos
    (by norm_num) <| sum_nonpos fun i _ ↦ sum_nonpos fun j _ ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · simp
  have key (u v : ℝ) (huv : 0 < u * v) (hle : v ≤ u) : u⁻¹ ≤ v⁻¹ := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact inv_anti₀ hv hle
    · exact (inv_le_inv_of_neg hu hv).2 hle
  rcases le_total (x j - y j) (x i - y i) with hle | hle
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hφ hle))
      (sub_nonpos.2 (key _ _ (h hij) (by linarith)))
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hφ hle))
      (sub_nonneg.2 (key _ _ (by rw [mul_comm]; exact h hij) (by linarith)))

/-- The drift is continuous at configurations without collisions. -/
@[blueprint "lem:dyson-drift-continuous"
  (title := /-- Continuity of the drift -/)
  (statement := /-- The drift of \cref{def:dyson-drift} is continuous at every $x$ with distinct coordinates. -/)
  (proof := /-- The terms with $j\ne i$ are continuous there, and the term $j=i$ is zero. -/)
  (latexEnv := "lemma")]
theorem continuousAt_dysonDrift {x : ι → ℝ} (hx : Function.Injective x) :
    ContinuousAt (dysonDrift (ι := ι)) x := by
  refine continuousAt_pi.2 fun i ↦ continuousAt_const.mul (tendsto_finsetSum _ fun j _ ↦ ?_)
  rcases eq_or_ne i j with rfl | hij
  · simp
  · exact ((continuousAt_apply i x).sub (continuousAt_apply j x)).inv₀ (sub_ne_zero.2 (hx.ne hij))

/-! ### The integral equation -/

variable [LinearOrder ι]

/-- **The equation of Dyson Brownian motion, path by path.** `IsDysonPath x w X` means that the
continuous path `X` satisfies `X_i(t) = x_i + w_i(t) + ∫₀ᵗ N⁻¹ ∑_{j ≠ i} (X_i - X_j)⁻¹ ds` for all
`t ≥ 0`, that the integrals exist, and that the coordinates of `X t` are strictly decreasing for every
`t > 0`. The coordinates of `x + w 0` are allowed to coincide. Dyson Brownian motion with parameter
`β` is the case in which `w` is `√(2 / (β N))` times a Brownian motion. -/
@[blueprint "def:dyson-path"
  (title := /-- The equation of Dyson Brownian motion -/)
  (statement := /-- Let $x\in\mathbb R^N$ and let $w:[0,\infty)\to\mathbb R^N$ be a function. A continuous function $X:[0,\infty)\to\mathbb R^N$ is a Dyson path started at $x$ and driven by $w$ if $X_1(t)>\dots>X_N(t)$ for all $t>0$ and $X_i(t)=x_i+w_i(t)+\int_0^t\frac1N\sum_{j\ne i}\frac{ds}{X_i(s)-X_j(s)}$ for all $t\ge0$ and $i$, where the integrand, \cref{def:dyson-drift}, is integrable on $[0,t]$. -/)]
structure IsDysonPath (x : ι → ℝ) (w : ℝ≥0 → ι → ℝ) (X : ℝ≥0 → ι → ℝ) : Prop where
  /-- The path is continuous. -/
  continuous : Continuous X
  /-- At positive times the particles are distinct and in decreasing order. -/
  strictAnti : ∀ t, 0 < t → StrictAnti (X t)
  /-- The drift is integrable. -/
  intervalIntegrable : ∀ (t : ℝ≥0) (i : ι),
    IntervalIntegrable (fun s : ℝ ↦ dysonDrift (X s.toNNReal) i) volume 0 t
  /-- The integral equation. -/
  eq_integral : ∀ (t : ℝ≥0) (i : ι),
    X t i = x i + w t i + ∫ s in (0 : ℝ)..t, dysonDrift (X s.toNNReal) i

namespace IsDysonPath

variable {x y : ι → ℝ} {w X Y : ℝ≥0 → ι → ℝ}

/-- The initial value. -/
@[blueprint "lem:dyson-path-zero"
  (title := /-- The initial value -/)
  (statement := /-- A Dyson path, \cref{def:dyson-path}, satisfies $X(0)=x+w(0)$. -/)
  (proof := /-- The integral from $0$ to $0$ vanishes. -/)
  (latexEnv := "lemma")]
theorem apply_zero (hX : IsDysonPath x w X) (i : ι) : X 0 i = x i + w 0 i := by
  simpa using hX.eq_integral 0 i

/-- If the path starts at a strictly decreasing vector, it is strictly decreasing at all times. -/
@[blueprint "lem:dyson-path-strictly-decreasing"
  (title := /-- The order of the particles -/)
  (statement := /-- If $x_1>\dots>x_N$ and $w(0)=0$, then a Dyson path, \cref{def:dyson-path}, satisfies $X_1(t)>\dots>X_N(t)$ for all $t\ge0$. -/)
  (proof := /-- For $t>0$ this is part of the definition, and $X(0)=x$ by \cref{lem:dyson-path-zero}. -/)
  (latexEnv := "lemma")]
theorem strictAnti_apply (hX : IsDysonPath x w X) (hx : StrictAnti x) (hw : w 0 = 0) (t : ℝ≥0) :
    StrictAnti (X t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have : X 0 = x := by ext i; simp [hX.apply_zero, hw]
    rwa [this]
  · exact hX.strictAnti t (pos_iff_ne_zero.2 ht)

/-- The centre of mass moves with the driving path. -/
@[blueprint "lem:dyson-path-sum"
  (title := /-- The centre of mass -/)
  (statement := /-- A Dyson path, \cref{def:dyson-path}, satisfies $\sum_iX_i(t)=\sum_ix_i+\sum_iw_i(t)$. -/)
  (proof := /-- \cref{lem:dyson-drift-sum}. -/)
  (latexEnv := "lemma")]
theorem sum_eq (hX : IsDysonPath x w X) (t : ℝ≥0) : ∑ i, X t i = ∑ i, x i + ∑ i, w t i := by
  simp_rw [hX.eq_integral t, sum_add_distrib]
  rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hX.intervalIntegrable t i]
  simp [sum_dysonDrift]

/-- The difference of two solutions is differentiable at positive times. -/
@[blueprint "lem:dyson-path-derivative"
  (title := /-- The difference of two solutions -/)
  (statement := /-- Let $X,Y$ be Dyson paths, \cref{def:dyson-path}, with the same driving path. For $t>0$, $\frac d{dt}(X_i-Y_i)=b_i(X)-b_i(Y)$. -/)
  (proof := /-- The driving path cancels, and the integrand is continuous on $(0,\infty)$ by \cref{lem:dyson-drift-continuous}. -/)
  (latexEnv := "lemma")]
theorem hasDerivAt_sub (hX : IsDysonPath x w X) (hY : IsDysonPath y w Y) (i : ι) {t : ℝ}
    (ht : 0 < t) : HasDerivAt (fun s : ℝ ↦ X s.toNNReal i - Y s.toNNReal i)
      (dysonDrift (X t.toNNReal) i - dysonDrift (Y t.toNNReal) i) t := by
  have key {z : ι → ℝ} {Z : ℝ≥0 → ι → ℝ} (hZ : IsDysonPath z w Z) :
      HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, dysonDrift (Z u.toNNReal) i)
        (dysonDrift (Z t.toNNReal) i) t := by
    have hc : ∀ v ∈ Ioi (0 : ℝ), ContinuousAt (fun u : ℝ ↦ dysonDrift (Z u.toNNReal) i) v :=
      fun v hv ↦ (continuousAt_apply i _).comp <| ContinuousAt.comp (f := fun u : ℝ ↦ Z u.toNNReal)
        (continuousAt_dysonDrift (hZ.strictAnti _ (Real.toNNReal_pos.2 hv)).injective)
        (hZ.continuous.comp continuous_real_toNNReal).continuousAt
    have hi := hZ.intervalIntegrable t.toNNReal i
    rw [Real.coe_toNNReal t ht.le] at hi
    exact intervalIntegral.integral_hasDerivAt_right hi
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi hc t ht) (hc t ht)
  refine (((key hX).sub (key hY)).const_add (x i - y i)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  rw [hX.eq_integral, hY.eq_integral, Real.coe_toNNReal s (le_of_lt hs)]
  simp only [Pi.sub_apply]
  ring

/-- **Contraction.** For a differentiable convex function `θ` and two solutions with the same driving
path, `∑ i, θ (X t i - Y t i)` does not increase. -/
@[blueprint "thm:dyson-path-contraction"
  (title := /-- Contraction of the Dyson equation -/)
  (statement := /-- Let $X,Y$ be Dyson paths, \cref{def:dyson-path}, with the same driving path and arbitrary initial values, and let $\theta$ be differentiable and convex. Then $t\mapsto\sum_i\theta(X_i(t)-Y_i(t))$ is non-increasing on $[0,\infty)$. -/)
  (proof := /-- By \cref{lem:dyson-path-derivative} the derivative at $t>0$ is $\sum_i(b_i(X)-b_i(Y))\theta'(X_i-Y_i)$, which is not positive by \cref{lem:dyson-drift-monotone}. At $0$ the function is continuous. -/)
  (latexEnv := "theorem")]
theorem antitone_sum_comp_sub (hX : IsDysonPath x w X) (hY : IsDysonPath y w Y) {θ θ' : ℝ → ℝ}
    (hθ : ∀ u, HasDerivAt θ (θ' u) u) (hθ' : Monotone θ') :
    Antitone fun t : ℝ≥0 ↦ ∑ i, θ (X t i - Y t i) := by
  set F : ℝ → ℝ := fun s ↦ ∑ i, θ (X s.toNNReal i - Y s.toNNReal i)
  have hc : Continuous F := continuous_finsetSum _ fun i _ ↦
    (continuous_iff_continuousAt.2 fun u ↦ (hθ u).continuousAt).comp <|
      (((continuous_apply i).comp hX.continuous).sub
        ((continuous_apply i).comp hY.continuous)).comp continuous_real_toNNReal
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt F (∑ i, (dysonDrift (X s.toNNReal) i -
      dysonDrift (Y s.toNNReal) i) * θ' (X s.toNNReal i - Y s.toNNReal i)) s := by
    have h := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦
      (hθ _).comp s (hX.hasDerivAt_sub hY i hs)
    exact h.congr_deriv (sum_congr rfl fun i _ ↦ mul_comm _ _)
  have ha : AntitoneOn F (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hc.continuousOn (fun s hs ↦ ?_) fun s hs ↦ ?_
    · rw [interior_Ici] at hs
      exact (hd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hs
      rw [(hd s hs).deriv]
      have hp : 0 < s.toNNReal := Real.toNNReal_pos.2 hs
      refine sum_dysonDrift_sub_mul_nonpos (fun i j hij ↦ ?_) hθ'
      rcases lt_or_gt_of_ne hij with h | h
      · exact mul_pos (sub_pos.2 (hX.strictAnti _ hp h)) (sub_pos.2 (hY.strictAnti _ hp h))
      · exact mul_pos_of_neg_of_neg (sub_neg.2 (hX.strictAnti _ hp h))
          (sub_neg.2 (hY.strictAnti _ hp h))
  intro s t hst
  simpa [F] using ha s.coe_nonneg t.coe_nonneg (NNReal.coe_le_coe.2 hst)

/-- **`ℓ²` contraction.** -/
@[blueprint "cor:dyson-path-l2"
  (title := /-- Contraction in $\ell^2$ -/)
  (statement := /-- For two Dyson paths, \cref{def:dyson-path}, with the same driving path, $\sum_i(X_i(t)-Y_i(t))^2\le\sum_i(x_i-y_i)^2$. -/)
  (proof := /-- \cref{thm:dyson-path-contraction} with $\theta(u)=u^2$, and \cref{lem:dyson-path-zero}. -/)
  (latexEnv := "corollary")]
theorem sum_sub_sq_le (hX : IsDysonPath x w X) (hY : IsDysonPath y w Y) (t : ℝ≥0) :
    ∑ i, (X t i - Y t i) ^ 2 ≤ ∑ i, (x i - y i) ^ 2 := by
  have h := hX.antitone_sum_comp_sub hY (θ := fun u ↦ u ^ 2) (θ' := fun u ↦ 2 * u)
    (fun u ↦ by simpa using hasDerivAt_pow 2 u) (fun a b hab ↦ by dsimp only; linarith)
    (zero_le (a := t))
  simpa [hX.apply_zero, hY.apply_zero] using h

/-- **Uniqueness.** The initial value and the driving path determine the solution. -/
@[blueprint "thm:dyson-path-unique"
  (title := /-- Uniqueness for the Dyson equation -/)
  (statement := /-- For given $x$ and $w$ there is at most one Dyson path, \cref{def:dyson-path}. -/)
  (proof := /-- \cref{cor:dyson-path-l2}. -/)
  (latexEnv := "theorem")]
protected theorem eq (hX : IsDysonPath x w X) (hY : IsDysonPath x w Y) : X = Y := by
  ext t i
  have h := hX.sum_sub_sq_le hY t
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero] at h
  exact sub_eq_zero.1 <| pow_eq_zero_iff two_ne_zero |>.1 <| (sum_eq_zero_iff_of_nonneg
    fun j _ ↦ sq_nonneg _).1 (h.antisymm (sum_nonneg fun j _ ↦ sq_nonneg _)) i (Finset.mem_univ i)

/-- **The maximum principle.** An upper bound for the initial differences remains valid. For `c = 0`
this is the comparison theorem. -/
@[blueprint "thm:dyson-path-maximum"
  (title := /-- The maximum principle for the Dyson equation -/)
  (statement := /-- Let $X,Y$ be Dyson paths, \cref{def:dyson-path}, with the same driving path, and suppose $x_i-y_i\le c$ for all $i$. Then $X_i(t)-Y_i(t)\le c$ for all $i$ and $t$. In particular $x\le y$ implies $X(t)\le Y(t)$, and $\max_i|X_i(t)-Y_i(t)|\le\max_i|x_i-y_i|$. -/)
  (proof := /-- \cref{thm:dyson-path-contraction} with $\theta(u)=\max(u-c,0)^2$, \cref{lem:positive-part-square}, and \cref{lem:dyson-path-zero}. -/)
  (latexEnv := "theorem")]
theorem sub_le (hX : IsDysonPath x w X) (hY : IsDysonPath y w Y) {c : ℝ} (h : ∀ i, x i - y i ≤ c)
    (t : ℝ≥0) (i : ι) : X t i - Y t i ≤ c := by
  have hd := hasDerivAt_max_sub_zero_sq c
  have hm := hX.antitone_sum_comp_sub hY hd
    (fun a b hab ↦ by beta_reduce; gcongr) (zero_le (a := t))
  have h0 : ∑ i, max (X 0 i - Y 0 i - c) 0 ^ 2 = 0 := sum_eq_zero fun j _ ↦ by
    rw [hX.apply_zero, hY.apply_zero, max_eq_right (by linarith [h j])]; simp
  beta_reduce at hm
  rw [h0] at hm
  have hi := (sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).1
    (hm.antisymm (sum_nonneg fun j _ ↦ sq_nonneg _)) i (Finset.mem_univ i)
  have := le_max_left (X t i - Y t i - c) 0
  rw [pow_eq_zero_iff two_ne_zero |>.1 hi] at this
  linarith

end IsDysonPath

end RandomMatrix

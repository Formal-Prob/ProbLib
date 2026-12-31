/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Architect
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Layercake
import ProbLib.Analysis.LpNormBound

/-!
# Self-improving moment inequalities

Integration by parts often bounds a moment of a random variable `x` by its lower moments:
`𝔼 x ^ (k + 2) ≤ 𝔼 [a x ^ (k + 1) + (b + d y) x ^ k] + e M ^ k`. Such an inequality implies
`𝔼 x ^ (k + 2) ≤ M ^ (k + 2)` as soon as `a M + b + d M + e ≤ M ^ 2`. The variable `y` is either `x`
itself or a variable whose moment is already known to be at most `M ^ (k + 2)`.

## Main statements

* `Real.mul_pow_mul_le`: the inequality of arithmetic and geometric means in the form
  `(k + 2) y x ^ k M ≤ y ^ (k + 2) + k x ^ (k + 2) + M ^ (k + 2)`.
* `MeasureTheory.integral_pow_le_of_integral_pow_le`: the self-improving inequality.
* `MeasureTheory.norm_integral_mul_le_of_eLpNorm_le`,
  `MeasureTheory.norm_integral_mul_le_of_integral_sq_le`, `MeasureTheory.norm_integral_mul_le_add`:
  the expectation of a product, in terms of second moments and of the fluctuations of one factor.
* `MeasureTheory.exists_measurable_bound`: one random bound for all numbers whose square is at most
  a given random variable.
* `MeasureTheory.integral_abs_le_of_event`, `MeasureTheory.abs_integral_le_of_measure_compl_le`:
  expectations from a bound on an event and a bound everywhere.
* `ProbabilityTheory.integral_le_integral_of_measureReal_le`: expectations from ordered tails.

## Tags

moment, moment inequality
-/

public section

open MeasureTheory

/-- The inequality of arithmetic and geometric means for `k + 2` factors, `k` of them equal. -/
-- leanbrowse: supporting = arithmetic and geometric means of powers
@[blueprint "lem:am-gm-powers"
  (title := /-- Arithmetic and geometric means of powers -/)
  (statement := /-- For $x,y,M\ge0$ and $k\in\mathbb N$, $(k+2)\,y\,x^kM\le y^{k+2}+k\,x^{k+2}+M^{k+2}$. -/)
  (proof := /-- The weighted inequality of arithmetic and geometric means for three numbers. -/)
  (latexEnv := "lemma")]
theorem Real.mul_pow_mul_le {x y M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hM : 0 ≤ M) (k : ℕ) :
    (k + 2) * (y * x ^ k * M) ≤ y ^ (k + 2) + k * x ^ (k + 2) + M ^ (k + 2) := by
  have hs : (0 : ℝ) < k + 2 := by positivity
  have h := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1 / (k + 2 : ℝ)) (w₂ := k / (k + 2 : ℝ))
    (w₃ := 1 / (k + 2 : ℝ)) (by positivity) (by positivity) (by positivity)
    (pow_nonneg hy (k + 2)) (pow_nonneg hx (k + 2)) (pow_nonneg hM (k + 2)) (by field_simp; ring)
  have h₁ {u : ℝ} (hu : 0 ≤ u) : (u ^ (k + 2)) ^ (1 / (k + 2 : ℝ)) = u := by
    have := Real.pow_rpow_inv_natCast hu (by omega : k + 2 ≠ 0)
    rwa [Nat.cast_add, Nat.cast_ofNat, ← one_div] at this
  have h₂ : (x ^ (k + 2)) ^ (k / (k + 2 : ℝ)) = x ^ k := by
    rw [show (k : ℝ) / (k + 2) = 1 / (k + 2) * k by ring, Real.rpow_mul (by positivity), h₁ hx,
      Real.rpow_natCast]
  rw [h₁ hy, h₂, h₁ hM] at h
  calc _ ≤ (k + 2 : ℝ) * (1 / (k + 2) * y ^ (k + 2) + k / (k + 2) * x ^ (k + 2) +
        1 / (k + 2) * M ^ (k + 2)) := by gcongr
    _ = _ := by field_simp

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {x y r : Ω → ℝ} {a b d e M : ℝ}

/-- **Self-improving moment inequality.** -/
@[blueprint "thm:self-improving-moment"
  (title := /-- Self-improving moment inequality -/)
  (statement := /-- Let $x,y,r\ge0$ be random variables with $r\le a x^{k+1}+(b+dy)x^k$, where $a,d,e\ge0$ and $b,M>0$. Suppose $\mathbb Ex^{k+2}\le\mathbb Er+eM^k$, $\mathbb Ey^{k+2}\le\max(\mathbb Ex^{k+2},M^{k+2})$ and $aM+b+dM+e\le M^2$. Then $\mathbb Ex^{k+2}\le M^{k+2}$. -/)
  (proof := /-- Multiply by $(k+2)M^2$ and apply \cref{lem:am-gm-powers} to each term at every point. If $\mathbb Ex^{k+2}>M^{k+2}$, the resulting inequality is strict in the wrong direction. -/)
  (latexEnv := "theorem")]
theorem integral_pow_le_of_integral_pow_le [IsProbabilityMeasure P] {k : ℕ} (hx : ∀ ω, 0 ≤ x ω)
    (hy : ∀ ω, 0 ≤ y ω) (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hM : 0 < M)
    (hxi : Integrable (fun ω ↦ x ω ^ (k + 2)) P) (hyi : Integrable (fun ω ↦ y ω ^ (k + 2)) P)
    (hr : ∀ ω, 0 ≤ r ω) (hr' : ∀ ω, r ω ≤ a * x ω ^ (k + 1) + (b + d * y ω) * x ω ^ k)
    (h : ∫ ω, x ω ^ (k + 2) ∂P ≤ ∫ ω, r ω ∂P + e * M ^ k)
    (hyM : ∫ ω, y ω ^ (k + 2) ∂P ≤ max (∫ ω, x ω ^ (k + 2) ∂P) (M ^ (k + 2)))
    (hab : a * M + b + d * M + e ≤ M ^ 2) : ∫ ω, x ω ^ (k + 2) ∂P ≤ M ^ (k + 2) := by
  by_contra! hc
  rw [max_eq_left hc.le] at hyM
  set A := ∫ ω, x ω ^ (k + 2) ∂P
  -- Multiply by `(k + 2) * M ^ 2` and apply the elementary inequality to each term.
  have h₁ (ω : Ω) : (k + 2) * M ^ 2 * r ω ≤
      (a * M * (k + 1) + b * k + d * M * k) * x ω ^ (k + 2) + d * M * y ω ^ (k + 2) +
        (a * M + 2 * b + d * M) * M ^ (k + 2) := by
    have e₁ := mul_le_mul_of_nonneg_left (Real.mul_pow_mul_le (hx ω) (hx ω) hM.le k)
      (mul_nonneg ha hM.le)
    have e₂ := mul_le_mul_of_nonneg_left (Real.mul_pow_mul_le (hx ω) hM.le hM.le k) hb.le
    have e₃ := mul_le_mul_of_nonneg_left (Real.mul_pow_mul_le (hx ω) (hy ω) hM.le k)
      (mul_nonneg hd hM.le)
    have e₄ := mul_le_mul_of_nonneg_left (hr' ω) (by positivity : 0 ≤ (k + 2) * M ^ 2)
    linear_combination e₁ + e₂ + e₃ + e₄
  have i₁ := hxi.const_mul (a * M * (k + 1) + b * k + d * M * k)
  have i₂ := hyi.const_mul (d * M)
  have i₃ : Integrable (fun ω ↦ (a * M * (k + 1) + b * k + d * M * k) * x ω ^ (k + 2) +
      d * M * y ω ^ (k + 2)) P := i₁.add i₂
  have h₂ : (k + 2) * M ^ 2 * ∫ ω, r ω ∂P ≤ (a * M * (k + 1) + b * k + d * M * k) * A +
      d * M * ∫ ω, y ω ^ (k + 2) ∂P + (a * M + 2 * b + d * M) * M ^ (k + 2) := by
    rw [← integral_const_mul]
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω ↦ ?_)
      (i₃.add (integrable_const _)) (ae_of_all _ h₁)).trans_eq ?_
    · exact mul_nonneg (by positivity) (hr ω)
    · refine (integral_add i₃ (integrable_const _)).trans ?_
      rw [integral_add i₁ i₂, integral_const_mul, integral_const_mul]
      simp [A]
  have hA : 0 < A := lt_trans (by positivity) hc
  have h₃ : (a * M + 2 * b + d * M) * M ^ (k + 2) < (a * M + 2 * b + d * M) * A :=
    mul_lt_mul_of_pos_left hc (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (k + 2) * M ^ 2)
  have h₇ : (k + 2) * e * M ^ (k + 2) ≤ (k + 2) * e * A := by gcongr
  have h₅ := mul_le_mul_of_nonneg_left hyM (by positivity : 0 ≤ d * M)
  have h₆ := mul_le_mul_of_nonneg_right hab (by positivity : 0 ≤ (k + 2) * A)
  have h₈ : M ^ (k + 2) = M ^ 2 * M ^ k := by ring
  rw [h₈] at h₇
  linarith

/-- The expectation of a finite sum of random variables with a common bound. -/
-- leanbrowse: supporting = common bound
@[blueprint "lem:expectation-sum-common-bound"
  (title := /-- Expectation of a sum with a common bound -/)
  (statement := /-- If $\mathbb EY_j\le y$ for $j\in J$, $|J|\le N$ and $b,y\ge0$, then $\mathbb E\,b\sum_{j\in J}Y_j\le bNy$. -/)
  (proof := /-- Linearity of the expectation. -/)
  (latexEnv := "lemma")]
theorem integral_mul_sum_le {ι : Type*} {J : Finset ι} {Y : ι → Ω → ℝ} {y b N : ℝ}
    (hY : ∀ j ∈ J, Integrable (Y j) P ∧ ∫ ω, Y j ω ∂P ≤ y) (hy : 0 ≤ y) (hb : 0 ≤ b)
    (hJ : (J.card : ℝ) ≤ N) :
    Integrable (fun ω ↦ b * ∑ j ∈ J, Y j ω) P ∧ ∫ ω, b * ∑ j ∈ J, Y j ω ∂P ≤ b * (N * y) := by
  refine ⟨(integrable_finsetSum _ fun j hj ↦ (hY j hj).1).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun j hj ↦ (hY j hj).1]
  gcongr
  refine (Finset.sum_le_card_nsmul _ _ _ fun j hj ↦ (hY j hj).2).trans ?_
  rw [nsmul_eq_mul]
  gcongr

/-- A random bound for all numbers whose square is at most `Z`, outside an exceptional event. -/
-- leanbrowse: supporting = random bound
@[blueprint "lem:measurable-square-root-bound"
  (title := /-- A random bound from a second moment -/)
  (statement := /-- Let $Z\ge0$ be a random variable with $\mathbb EZ\le B$, $B>0$, let $S$ be an event and $d\ge0$. There is a random variable $\Theta\ge0$ with $\mathbb E\Theta\le\sqrt B+d+2\mathbb P(S)$, with $\Theta\ge2$ on $S$, and with $|x|+d\le\Theta(\omega)$ whenever $x^2\le Z(\omega)$. -/)
  (proof := /-- Take $\Theta=\frac Z{2\sqrt B}+\frac{\sqrt B}2+d+2\cdot1_S$. -/)
  (latexEnv := "lemma")]
theorem exists_measurable_bound [IsProbabilityMeasure P] {Z : Ω → ℝ} {S : Set Ω} {B d : ℝ}
    (hZ : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZi : Integrable Z P) (hB : 0 < B)
    (hZB : ∫ ω, Z ω ∂P ≤ B) (hS : MeasurableSet S) (hd : 0 ≤ d) :
    ∃ Θ : Ω → ℝ, Measurable Θ ∧ (∀ ω, 0 ≤ Θ ω) ∧ Integrable Θ P ∧
      ∫ ω, Θ ω ∂P ≤ √B + d + 2 * P.real S ∧ (∀ ω ∈ S, 2 ≤ Θ ω) ∧
      ∀ ω x, x ^ 2 ≤ Z ω → |x| + d ≤ Θ ω := by
  have hb : 0 < √B := Real.sqrt_pos.2 hB
  have hi : Integrable (S.indicator fun _ ↦ (2 : ℝ)) P := (integrable_const _).indicator hS
  have h0 (ω : Ω) : 0 ≤ S.indicator (fun _ ↦ (2 : ℝ)) ω :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_two) _
  refine ⟨fun ω ↦ Z ω / (2 * √B) + (√B / 2 + d) + S.indicator (fun _ ↦ 2) ω,
    ((hZ.div_const _).add_const _).add (measurable_const.indicator hS), fun ω ↦ ?_,
    ((hZi.div_const _).add (integrable_const _)).add hi, ?_, fun ω hω ↦ ?_, fun ω x hx ↦ ?_⟩
  · have := h0 ω
    have := hZ0 ω
    positivity
  · beta_reduce
    rw [integral_add (f := fun ω ↦ Z ω / (2 * √B) + (√B / 2 + d))
      (g := S.indicator fun _ ↦ 2) ((hZi.div_const _).add (integrable_const _)) hi,
      integral_add (hZi.div_const _) (integrable_const _), integral_div, integral_const,
      probReal_univ, one_smul, integral_indicator_const _ hS, smul_eq_mul]
    have : (∫ ω, Z ω ∂P) / (2 * √B) ≤ √B / 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ B := hZB
        _ = _ := by nth_rw 1 [← Real.mul_self_sqrt hB.le]; ring
    linarith
  · beta_reduce
    rw [Set.indicator_of_mem hω]
    have := hZ0 ω
    linarith [(by positivity : 0 ≤ Z ω / (2 * √B) + (√B / 2 + d))]
  · have h₁ : |x| ≤ Z ω / (2 * √B) + √B / 2 := by
      calc |x| ≤ |x| ^ 2 / (2 * √B) + √B / 2 := by
            rw [← sub_nonneg]
            have : |x| ^ 2 / (2 * √B) + √B / 2 - |x| = (|x| - √B) ^ 2 / (2 * √B) := by
              field_simp; ring
            rw [this]; positivity
        _ ≤ _ := by rw [sq_abs]; gcongr
    have := h0 ω
    linarith

/-- A property that fails with small outer probability holds on a large measurable set. -/
-- leanbrowse: supporting = measurable hull
@[blueprint "lem:measurable-good-set"
  (title := /-- A measurable set where a property holds -/)
  (statement := /-- If the outer measure of the set where $p$ fails is at most $\varepsilon$, then there is a measurable set $A$ with $P(A^c)\le\varepsilon$ on which $p$ holds. -/)
  (proof := /-- Take the complement of a measurable hull. -/)
  (latexEnv := "lemma")]
theorem exists_measurableSet_of_measureReal_not_le {p : Ω → Prop} {ε : ℝ}
    (h : P.real {ω | ¬p ω} ≤ ε) : ∃ A, MeasurableSet A ∧ P.real Aᶜ ≤ ε ∧ ∀ ω ∈ A, p ω :=
  ⟨_, (measurableSet_toMeasurable P _).compl, by
    rwa [compl_compl, measureReal_def, measure_toMeasurable],
    fun _ hω ↦ not_not.1 fun h ↦ hω (subset_toMeasurable P _ h)⟩

/-- A bound for the expectation of `|x|` from a bound `u` on an event `A` and the bound `u + M`
everywhere. The function `x` need not be measurable. -/
-- leanbrowse: supporting = expectation from an event and a bound everywhere
@[blueprint "lem:expectation-from-event"
  (title := /-- Expectation from an event -/)
  (statement := /-- Let $P$ be a probability measure, $A$ an event, $u$ integrable, $|x|\le u$ on $A$ and $|x|\le u+M$ everywhere. Then $\int|x|\,dP\le\int u\,dP+M\,P(A^c)$. If $x$ is measurable, it is integrable. -/)
  (proof := /-- $|x|\le u+M1_{A^c}$. -/)
  (latexEnv := "lemma")]
theorem integral_abs_le_of_event [IsProbabilityMeasure P] {x u : Ω → ℝ} {A : Set Ω} {M : ℝ}
    (hA : MeasurableSet A) (hu : Integrable u P) (h : ∀ ω ∈ A, |x ω| ≤ u ω)
    (h' : ∀ ω, |x ω| ≤ u ω + M) :
    ∫ ω, |x ω| ∂P ≤ ∫ ω, u ω ∂P + M * P.real Aᶜ ∧ (AEStronglyMeasurable x P → Integrable x P) := by
  have hi : Integrable (Aᶜ.indicator fun _ ↦ M) P := (integrable_const _).indicator hA.compl
  have key (ω : Ω) : |x ω| ≤ u ω + Aᶜ.indicator (fun _ ↦ M) ω := by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_notMem (by simpa using hω), add_zero]
      exact h ω hω
    · rw [Set.indicator_of_mem (by simpa using hω)]
      exact h' ω
  refine ⟨(integral_mono_of_nonneg (.of_forall fun ω ↦ abs_nonneg _) (hu.add hi)
    (.of_forall key)).trans_eq ?_, fun hx ↦ (hu.add hi).mono' hx (.of_forall key)⟩
  change ∫ ω, u ω + Aᶜ.indicator (fun _ ↦ M) ω ∂P = _
  rw [integral_add hu hi, integral_indicator_const _ hA.compl, smul_eq_mul, mul_comm]

/-- An expectation is at most `q + M ε` if the variable is at most `q` outside a set of outer
measure `ε` and at most `M` everywhere. No measurability is needed. -/
-- leanbrowse: supporting = expectation from an event and a bound everywhere
@[blueprint "lem:expectation-from-likely-property"
  (title := /-- Expectation from a likely property -/)
  (statement := /-- Let $P$ be a probability measure, $|x|\le M$, $q,\varepsilon\ge0$, and $|x|\le q$ outside a set of outer measure at most $\varepsilon$. Then $|\int x\,dP|\le q+M\varepsilon$. -/)
  (proof := /-- \cref{lem:expectation-from-event,lem:measurable-good-set}. -/)
  (latexEnv := "lemma")]
theorem abs_integral_le_of_measure_compl_le [IsProbabilityMeasure P] {x : Ω → ℝ} {p : Ω → Prop}
    {q M ε : ℝ} (hp : P {ω | p ω}ᶜ ≤ ENNReal.ofReal ε) (hε : 0 ≤ ε) (hq : 0 ≤ q)
    (h : ∀ ω, p ω → |x ω| ≤ q) (h' : ∀ ω, |x ω| ≤ M) : |∫ ω, x ω ∂P| ≤ q + M * ε := by
  obtain ⟨A, hA, hAε, hAp⟩ := exists_measurableSet_of_measureReal_not_le (p := p)
    (ENNReal.toReal_le_of_le_ofReal hε hp)
  have hM : 0 ≤ M := (abs_nonneg _).trans (h' (nonempty_of_isProbabilityMeasure P).some)
  refine (abs_integral_le_integral_abs).trans ((integral_abs_le_of_event hA (integrable_const q)
    (fun ω hω ↦ h ω (hAp ω hω)) fun ω ↦ (h' ω).trans (by linarith)).1.trans ?_)
  rw [integral_const, probReal_univ, one_smul]
  gcongr

end MeasureTheory

/-- The Cauchy–Schwarz inequality for the expectation of a product, with bounds for the `L²` norms.
-/
-- leanbrowse: supporting = cauchy-schwarz inequality with second moment bounds
@[blueprint "lem:cauchy-schwarz-l2-norm"
  (title := /-- Cauchy--Schwarz inequality with bounds for the $L^2$ norms -/)
  (statement := /-- Let $f,g$ be measurable complex functions with $\|f\|_{L^2}\le a$ and $\|g\|_{L^2}\le b$, where $a,b\ge0$. Then $|\int fg|\le ab$. -/)
  (proof := /-- The Cauchy--Schwarz inequality. -/)
  (latexEnv := "lemma")]
theorem MeasureTheory.norm_integral_mul_le_of_eLpNorm_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : eLpNorm f 2 P ≤ ENNReal.ofReal a) (hg : eLpNorm g 2 P ≤ ENNReal.ofReal b) :
    ‖∫ ω, f ω * g ω ∂P‖ ≤ a * b := by
  have h1 : eLpNorm (fun ω ↦ f ω * g ω) 1 P ≤ ENNReal.ofReal (a * b) := by
    rw [ENNReal.ofReal_mul ha]
    exact (eLpNorm_smul_le_mul_eLpNorm (aestronglyMeasurable_of_eLpNorm_le hf)
      (aestronglyMeasurable_of_eLpNorm_le hg) (p := 2) (q := 2) (r := 1)).trans
      (mul_le_mul' hf hg)
  have h2 := memLp_of_eLpNorm_le one_ne_zero h1
  have h3 := eNorm_integral_le_lintegral_eNorm (μ := P) fun ω ↦ f ω * g ω
  rw [← eLpNorm_one_eq_lintegral_eNorm h2.aestronglyMeasurable] at h3
  rw [← ofReal_norm] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h3.trans h1)

/-- The Cauchy–Schwarz inequality for the expectation of a product, with bounds for the second
moments. -/
-- leanbrowse: supporting = cauchy-schwarz inequality with second moment bounds
@[blueprint "lem:cauchy-schwarz-moments"
  (title := /-- Cauchy--Schwarz inequality with second moment bounds -/)
  (statement := /-- Let $f,g$ be square-integrable complex functions with $\int|f|^2\le a^2$ and $\int|g|^2\le b^2$, where $a,b\ge0$. Then $|\int fg|\le ab$. -/)
  (proof := /-- \cref{lem:cauchy-schwarz-l2-norm,lem:elpnorm-of-moment}. -/)
  (latexEnv := "lemma")]
theorem MeasureTheory.norm_integral_mul_le_of_integral_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {f g : Ω → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (hfa : ∫ ω, ‖f ω‖ ^ 2 ∂μ ≤ a ^ 2) (hgb : ∫ ω, ‖g ω‖ ^ 2 ∂μ ≤ b ^ 2) :
    ‖∫ ω, f ω * g ω ∂μ‖ ≤ a * b := by
  have h {u : Ω → ℂ} {c : ℝ} (hc : 0 ≤ c) (hu : MemLp u 2 μ) (huc : ∫ ω, ‖u ω‖ ^ 2 ∂μ ≤ c ^ 2) :
      eLpNorm u 2 μ ≤ ENNReal.ofReal c := by
    simpa using eLpNorm_natCast_le_of_integral_norm_pow_le (C := 1) hu.aestronglyMeasurable
      two_ne_zero (hu.integrable_norm_pow two_ne_zero) hc (by simpa using huc)
  exact norm_integral_mul_le_of_eLpNorm_le ha hb (h ha hf hfa) (h hb hg hgb)

/-- Jensen's inequality, with a bound for the second moment. -/
-- leanbrowse: supporting = jensen's inequality
@[blueprint "lem:expectation-second-moment"
  (title := /-- Expectation and second moment -/)
  (statement := /-- Let $\mu$ be a probability measure and $f$ a square-integrable complex function. If $\int|f|^2\le a^2$ with $a\ge0$, then $|\int f|\le a$. -/)
  (proof := /-- \cref{lem:cauchy-schwarz-moments} with the constant $1$. -/)
  (latexEnv := "lemma")]
theorem MeasureTheory.norm_integral_le_of_integral_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℂ} {a : ℝ} (hf : MemLp f 2 μ) (ha : 0 ≤ a)
    (h : ∫ ω, ‖f ω‖ ^ 2 ∂μ ≤ a ^ 2) : ‖∫ ω, f ω ∂μ‖ ≤ a := by
  simpa using norm_integral_mul_le_of_integral_sq_le ha zero_le_one hf (memLp_const (1 : ℂ)) h
    (by simp)

/-- The expectation of a product is close to the product of the expectations if one factor has small
fluctuations. -/
-- leanbrowse: supporting = covariance bound
@[blueprint "lem:integral-mul-fluctuation"
  (title := /-- Expectation of a product with small fluctuations -/)
  (statement := /-- Let $\mu$ be a probability measure, $f,g$ square-integrable complex functions, $\int|f|^2\le a^2$ and $\int|g-\int g|^2\le b^2$, where $a,b\ge0$. Then $|\int fg|\le|\int f||\int g|+ab$. -/)
  (proof := /-- Write $\int fg=\int f\int g+\int f(g-\int g)$ and apply \cref{lem:cauchy-schwarz-moments}. -/)
  (latexEnv := "lemma")]
theorem MeasureTheory.norm_integral_mul_le_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hfa : ∫ ω, ‖f ω‖ ^ 2 ∂μ ≤ a ^ 2)
    (hgb : ∫ ω, ‖g ω - ∫ ω', g ω' ∂μ‖ ^ 2 ∂μ ≤ b ^ 2) :
    ‖∫ ω, f ω * g ω ∂μ‖ ≤ ‖∫ ω, f ω ∂μ‖ * ‖∫ ω, g ω ∂μ‖ + a * b := by
  have hg' : MemLp (fun ω ↦ g ω - ∫ ω', g ω' ∂μ) 2 μ := hg.sub (memLp_const _)
  have e : ∫ ω, f ω * g ω ∂μ = (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ) +
      ∫ ω, f ω * (g ω - ∫ ω', g ω' ∂μ) ∂μ := by
    rw [← integral_mul_const]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)) (integral_add
      ((hf.integrable one_le_two).mul_const _) (hf.integrable_mul hg'))
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ?_)
  exact norm_integral_mul_le_of_integral_sq_le ha hb hf hg' hfa hgb

/-! ### Expectations from ordered tails -/

namespace ProbabilityTheory

open Set

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

/-- The integral of the positive part as an integral of tails. -/
@[blueprint "lem:positive-part-tails"
  (title := /-- Layer cake for the positive part -/)
  (statement := /-- For an almost everywhere measurable real function $Z$, $\int Z_+\,dP=\int_0^\infty P(Z\ge t)\,dt$ as nonnegative integrals. -/)
  (proof := /-- Apply the layer cake formula to $\max(Z,0)$ and use $t>0$. -/)
  (latexEnv := "lemma")]
private theorem lintegral_ofReal_eq {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
    ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P = ∫⁻ t in Ioi 0, P {ω | t ≤ Z ω} := by
  have h := lintegral_eq_lintegral_meas_le P (f := fun ω ↦ max (Z ω) 0)
    (ae_of_all _ fun ω ↦ le_max_right _ _) (hZ.max aemeasurable_const)
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_left] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  congr 1
  ext ω
  simp [not_le.2 (mem_Ioi.1 ht)]

-- leanbrowse: supporting = expectations from tails
/-- If every tail of `Z` is at most the tail of `W`, then `𝔼 Z ≤ 𝔼 W`. The variables may live on
different probability spaces. -/
@[blueprint "lem:expectation-of-tails"
  (title := /-- Expectations from tails -/)
  (statement := /-- Let $Z,W$ be integrable, on probability spaces that may differ. If $\mathbb P(Z\ge\tau)\le\mathbb P(W\ge\tau)$ for all real $\tau$, then $\mathbb EZ\le\mathbb EW$. -/)
  (proof := /-- By \cref{lem:positive-part-tails}, $\mathbb EZ_+=\int_0^\infty\mathbb P(Z\ge\tau)\,d\tau$ and $\mathbb EZ_-=\int_0^\infty\mathbb P(-Z>\tau)\,d\tau=\int_0^\infty(1-\mathbb P(Z\ge-\tau))\,d\tau$. So the positive part of $W$ has the larger expectation and the negative part the smaller one. -/)
  (latexEnv := "lemma")]
theorem integral_le_integral_of_measureReal_le [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Z : Ω → ℝ} {W : Ω' → ℝ} (hZ : Integrable Z P) (hW : Integrable W P')
    (h : ∀ τ, P.real {ω | τ ≤ Z ω} ≤ P'.real {ω | τ ≤ W ω}) : ∫ ω, Z ω ∂P ≤ ∫ ω, W ω ∂P' := by
  have h₀ (τ : ℝ) : P {ω | τ ≤ Z ω} ≤ P' {ω | τ ≤ W ω} :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 (h τ)
  have h₁ : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P ≤ ∫⁻ ω, ENNReal.ofReal (W ω) ∂P' := by
    rw [lintegral_ofReal_eq hZ.aemeasurable, lintegral_ofReal_eq hW.aemeasurable]
    exact lintegral_mono fun t ↦ h₀ t
  have h₂ : ∫⁻ ω, ENNReal.ofReal (-W ω) ∂P' ≤ ∫⁻ ω, ENNReal.ofReal (-Z ω) ∂P := by
    rw [lintegral_ofReal_eq (Z := fun ω ↦ -Z ω) hZ.neg.aemeasurable,
      lintegral_ofReal_eq (Z := fun ω ↦ -W ω) hW.neg.aemeasurable,
      lintegral_congr_ae (meas_le_ae_eq_meas_lt P' _ _),
      lintegral_congr_ae (meas_le_ae_eq_meas_lt P _ _)]
    refine lintegral_mono fun t ↦ ?_
    have e {Z : Ω → ℝ} : {ω | t < -Z ω} = {ω | -t ≤ Z ω}ᶜ := by ext ω; simp [lt_neg]
    have e' {W : Ω' → ℝ} : {ω | t < -W ω} = {ω | -t ≤ W ω}ᶜ := by ext ω; simp [lt_neg]
    rw [e, e', prob_compl_eq_one_sub₀ (nullMeasurableSet_le aemeasurable_const hZ.aemeasurable),
      prob_compl_eq_one_sub₀ (nullMeasurableSet_le aemeasurable_const hW.aemeasurable)]
    exact tsub_le_tsub_left (h₀ _) 1
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hZ,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hW]
  have hn {Z : Ω → ℝ} (hZ : Integrable Z P) : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂P ≠ ⊤ :=
    hZ.lintegral_lt_top.ne
  have hn' {W : Ω' → ℝ} (hW : Integrable W P') : ∫⁻ ω, ENNReal.ofReal (W ω) ∂P' ≠ ⊤ :=
    hW.lintegral_lt_top.ne
  exact sub_le_sub (ENNReal.toReal_mono (hn' hW) h₁) (ENNReal.toReal_mono (hn hZ.neg) h₂)

end ProbabilityTheory

end

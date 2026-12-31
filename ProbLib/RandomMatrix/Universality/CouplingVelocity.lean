/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Stieltjes.RegularData
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.RandomMatrix.Model.GaussianEnsemble

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.RandomMatrix.Universality.DeformedExpectation
import ProbLib.RandomMatrix.Universality.EigenvalueSpacing
import ProbLib.RandomMatrix.Universality.EigenvectorConcentration
import ProbLib.RandomMatrix.Universality.FarField

/-!
# The velocity of a gap between eigenvalues

When the diagonal matrix in `diagonal V + √t U` moves with velocity `w`, the gap between the
eigenvalues with labels `k` and `k'` moves with velocity `∑ a, w a (|v a| ^ 2 - |v' a| ^ 2)`, where `v`
and `v'` are the eigenvectors. We bound this for close labels and a weight `w` that is of order
`N ^ (-1 + ε)` near `E₀` and grows quadratically away from `E₀`.

The weight is split into two parts. For the bounded part, the concentration of eigenvectors gives two
values of one Lipschitz function at the two eigenvalues, and the eigenvalues are close to each
other. For the part that vanishes quadratically, both sums are close to the same number.

## Main statements

* `RandomMatrix.exists_velocity_bound`: the bound, for all unit eigenvectors.

## Tags

random matrix, eigenvector, eigenvalue gap, Hellmann–Feynman
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Finset

namespace RandomMatrix

variable {n Ω : Type*} [Fintype n] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Splitting the velocity -/

/-- The projection of `x` to `[-s, s]`. -/
@[blueprint "lem:clip-bounds"
  (title := /-- Projection to an interval -/)
  (statement := /-- If $|x|\le s+b$ with $s,b\ge0$, the projection $x_s$ of $x$ to $[-s,s]$ satisfies $|x_s|\le s$ and $|x-x_s|\le b$. -/)
  (proof := /-- Distinguish the cases $x<-s$, $|x|\le s$ and $x>s$. -/)
  (latexEnv := "lemma")]
private theorem clip_bounds {x s b : ℝ} (hs : 0 ≤ s) (hx : |x| ≤ s + b) (hb : 0 ≤ b) :
    |max (-s) (min s x)| ≤ s ∧ |x - max (-s) (min s x)| ≤ b := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hx
  constructor
  · exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · rcases le_total s x with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), abs_le]; constructor <;> linarith
    · rw [min_eq_right h]
      rcases le_total (-s) x with h' | h'
      · rw [max_eq_right h', sub_self, abs_zero]; exact hb
      · rw [max_eq_left h', abs_le]; constructor <;> linarith

/-- Two eigenvectors: the difference of the weighted sums, from the bounds for the two parts of the
weight. -/
@[blueprint "lem:weighted-sums-two-vectors"
  (title := /-- Two vectors and a split weight -/)
  (statement := /-- Let $w=u+(w-u)$, $s>0$, and suppose that $\sum_a\frac{u_a}s|v_a|^2$ is within $T$ of $c_1$, $\sum_a\frac{u_a}s|v^\prime_a|^2$ within $T^\prime$ of $c_2$, $|c_1-c_2|\le d$, and that $\sum_a(w_a-u_a)|v_a|^2$ and $\sum_a(w_a-u_a)|v_a^\prime|^2$ are within $e$ of the same number $y$. Then $\big|\sum_aw_a|v_a|^2-\sum_aw_a|v^\prime_a|^2\big|\le s(T+T^\prime+d)+2e$. -/)
  (proof := /-- The triangle inequality. The number $y$ cancels. -/)
  (latexEnv := "lemma")]
private theorem abs_sum_sub_sum_le {w u : n → ℝ} {v v' : n → ℂ} {s c₁ c₂ y e T T' d : ℝ}
    (hs : 0 < s) (h₁ : |∑ a, u a / s * ‖v a‖ ^ 2 - c₁| ≤ T)
    (h₂ : |∑ a, u a / s * ‖v' a‖ ^ 2 - c₂| ≤ T') (hc : |c₁ - c₂| ≤ d)
    (h₃ : |∑ a, (w a - u a) * ‖v a‖ ^ 2 - y| ≤ e) (h₄ : |∑ a, (w a - u a) * ‖v' a‖ ^ 2 - y| ≤ e) :
    |∑ a, w a * ‖v a‖ ^ 2 - ∑ a, w a * ‖v' a‖ ^ 2| ≤ s * (T + T' + d) + 2 * e := by
  have key (v : n → ℂ) : ∑ a, w a * ‖v a‖ ^ 2 =
      s * ∑ a, u a / s * ‖v a‖ ^ 2 + ∑ a, (w a - u a) * ‖v a‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    field_simp
    ring
  rw [key v, key v']
  have h₅ : |(∑ a, u a / s * ‖v a‖ ^ 2) - ∑ a, u a / s * ‖v' a‖ ^ 2| ≤ T + T' + d := by
    rw [abs_le] at *
    constructor <;> linarith
  have h₆ := mul_le_mul_of_nonneg_left h₅ hs.le
  rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, mul_sub] at h₆
  rw [abs_le] at *
  constructor <;> linarith

/-- The trivial bound for the difference of the weighted sums. -/
@[blueprint "lem:weighted-sums-trivial"
  (title := /-- Trivial bound for two vectors -/)
  (statement := /-- If $|w_a|\le M$ for all $a$ and $\|v\|=\|v^\prime\|=1$, then $\big|\sum_aw_a|v_a|^2-\sum_aw_a|v^\prime_a|^2\big|\le2M$. -/)
  (proof := /-- Each sum is at most $M$ in modulus. -/)
  (latexEnv := "lemma")]
private theorem abs_sum_sub_sum_le_two_mul {w : n → ℝ} {v v' : n → ℂ} {M : ℝ}
    (hw : ∀ a, |w a| ≤ M) (hv : ∑ a, ‖v a‖ ^ 2 = 1) (hv' : ∑ a, ‖v' a‖ ^ 2 = 1) :
    |∑ a, w a * ‖v a‖ ^ 2 - ∑ a, w a * ‖v' a‖ ^ 2| ≤ 2 * M := by
  have key {v : n → ℂ} (hv : ∑ a, ‖v a‖ ^ 2 = 1) : |∑ a, w a * ‖v a‖ ^ 2| ≤ M := by
    calc _ ≤ ∑ a, M * ‖v a‖ ^ 2 := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun a _ ↦ by
            rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v a‖)]; gcongr; exact hw a)
      _ = M := by rw [← Finset.mul_sum, hv, mul_one]
  exact (abs_sub _ _).trans (by linarith [key hv, key hv'])

/-- Few entries of a regular sequence are within `r` of `E₀`. -/
@[blueprint "lem:regular-count-ball"
  (title := /-- Number of entries near the reference point -/)
  (statement := /-- Let $V$ be regular near $E_0$ above the scale $\ell$ with constants $c_0,c,C$, \cref{def:regular-near}, and let $r\le c_0$ and $\ell\le2r$. Then $\#\{a:|V_a-E_0|\le r\}\le2CrN$. -/)
  (proof := /-- The definition for the interval $[E_0-r,E_0+r]$. -/)
  (latexEnv := "lemma")]
private theorem card_abs_sub_le_of_isRegularNear [Nonempty n] {V : n → ℝ} {E₀ c₀ c C ℓ r : ℝ}
    (h : IsRegularNear V E₀ c₀ c C ℓ) (hr : r ≤ c₀) (hℓ : ℓ ≤ 2 * r) :
    (#{a | |V a - E₀| ≤ r} : ℝ) ≤ 2 * C * (r * Fintype.card n) := by
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  have h₁ := (h (E₀ - r) (E₀ + r) (by linarith) (by linarith) (by linarith)).2
  rw [inv_mul_le_iff₀ hN] at h₁
  have e : ({a | |V a - E₀| ≤ r} : Finset n) = ({a | E₀ - r ≤ V a ∧ V a ≤ E₀ + r} : Finset n) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, abs_le]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [e]
  exact h₁.trans_eq (by ring)

/-! ### Scales -/

/-- The scales for the location of the two eigenvalues: the threshold `x ^ (-((1 - δ) / 3))`, the
window `x ^ (-(1 + δ / 12) / 2)` and the height `x ^ (-1 + a δ)`. -/
@[blueprint "lem:coupling-location-scales"
  (title := /-- Scales for the location -/)
  (statement := /-- Let $0<\delta\le\frac18$, $a<\frac12$, $c_0,c_1>0$, $R,D\in\mathbb R$, $r=x^{-(1-\delta)/3}$, $\Lambda=x^{-(1+\delta/12)/2}$ and $\eta=x^{-1+a\delta}$. For all large $x$, $r\le c_0$, $\eta\le r$, $\Lambda\le c_1$, $R\eta\le\frac12\Lambda$ and $3e^{-rx}\le x^{-D}$. -/)
  (proof := /-- Compare exponents, \cref{lem:smaller-power-negligible}. -/)
  (latexEnv := "lemma")]
private theorem eventually_location_scales {δ a c₀ c₁ R D : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    (ha : a < 1 / 2) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    ∀ᶠ x : ℝ in atTop, 0 < x ∧ x ^ (-((1 - δ) / 3)) ≤ c₀ ∧
      x ^ (-1 + a * δ) ≤ x ^ (-((1 - δ) / 3)) ∧ x ^ (-(1 + δ / 12) / 2) ≤ c₁ ∧
      R * x ^ (-1 + a * δ) ≤ 1 / 2 * x ^ (-(1 + δ / 12) / 2) ∧
      3 * Real.exp (-(x ^ (-((1 - δ) / 3)) * x)) ≤ x ^ (-D) := by
  have haδ : a * δ < 1 / 2 * δ := by gcongr
  set ρ := (1 - δ) / 3 with hρ
  have hρ1 : 0 < 1 - ρ := by linarith
  have hexp : Tendsto (fun x : ℝ ↦ (x ^ (1 - ρ)) ^ (D / (1 - ρ)) *
      Real.exp (-1 * x ^ (1 - ρ))) atTop (nhds 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ one_pos).comp (tendsto_rpow_atTop hρ1)
  filter_upwards [eventually_gt_atTop 0,
    Real.eventually_mul_rpow_le (by linarith : -ρ < 0) (1 / c₀),
    Real.eventually_mul_rpow_le (by linarith : -1 + a * δ < -ρ) 1,
    Real.eventually_mul_rpow_le (by linarith : -(1 + δ / 12) / 2 < 0) (1 / c₁),
    Real.eventually_mul_rpow_le (by linarith : -1 + a * δ < -(1 + δ / 12) / 2) (2 * R),
    hexp.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 3)] with x h0 h₁ h₂ h₃ h₄ h₅
  rw [Real.rpow_zero, div_mul_eq_mul_div, one_mul, div_le_one (by assumption)] at h₁ h₃
  refine ⟨h0, h₁, by linarith, h₃, by linarith, ?_⟩
  rw [← Real.rpow_mul h0.le, mul_div_cancel₀ _ hρ1.ne'] at h₅
  have e : x ^ (-ρ) * x = x ^ (1 - ρ) := by
    rw [← Real.rpow_add_one h0.ne']; congr 1; ring
  rw [e, Real.rpow_neg h0.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos h0 _), ← neg_one_mul]
  linarith

/-- The errors in the velocity add up to at most `x ^ (-1 - θ)`. -/
@[blueprint "lem:coupling-velocity-scales"
  (title := /-- Scales for the velocity -/)
  (statement := /-- Let $c^\prime,c_1,R,L>0$, $A\ge0$, $\theta+\varepsilon<b$, $\theta+\varepsilon<(1-a)\delta$, $\theta<c^\prime$ and $\theta<1$. For all large $x$, $x^{-(1+c^\prime)/2}\le c_1$, $x^{-A-2}\le\frac14$, and for all $t>0$ with $x^{-1+\delta}\le\kappa t$, $$x^{-1+\varepsilon}\Big(2Kx^{-b}+\frac LtRx^{-1+a\delta}\Big)+2K^\prime x^{-1-c^\prime}+4x^{A}x^{-A-2}\le x^{-1-\theta}.$$ -/)
  (proof := /-- Compare exponents, \cref{lem:smaller-power-negligible}. -/)
  (latexEnv := "lemma")]
private theorem eventually_velocity_scales {κ δ ε θ a b c' c₁ R L K K' A : ℝ} (hc' : 0 < c')
    (hc₁ : 0 < c₁) (hR : 0 < R) (hL : 0 < L) (hθb : θ + ε < b) (hθa : θ + ε < (1 - a) * δ)
    (hθc : θ < c') (hA : 0 ≤ A) (hθ : θ < 1) :
    ∀ᶠ x : ℝ in atTop, 0 < x ∧ x ^ (-(1 + c') / 2) ≤ c₁ ∧ x ^ (-(A + 2)) ≤ 1 / 4 ∧
      ∀ t, 0 < t → x ^ (-1 + δ) ≤ κ * t →
        x ^ (-1 + ε) * (2 * (K * x ^ (-b)) + L / t * (R * x ^ (-1 + a * δ))) +
          2 * (K' * x ^ (-1 - c')) + 2 * x ^ A * (2 * x ^ (-(A + 2))) ≤ x ^ (-1 - θ) := by
  filter_upwards [eventually_gt_atTop 0,
    Real.eventually_mul_rpow_le (by linarith : -(1 + c') / 2 < 0) (1 / c₁),
    Real.eventually_mul_rpow_le (by linarith : -(A + 2) < 0) 4,
    Real.eventually_mul_rpow_le (by linarith : -1 + ε + -b < -1 - θ) (8 * K),
    Real.eventually_mul_rpow_le (by linarith : -1 + ε + (1 - δ) + (-1 + a * δ) < -1 - θ)
      (4 * (L * κ * R)),
    Real.eventually_mul_rpow_le (by linarith : -1 - c' < -1 - θ) (8 * K'),
    Real.eventually_mul_rpow_le (by linarith : A + -(A + 2) < -1 - θ) 16]
    with x h0 h₃ h₆ h₇ h₈ h₉ h₁₀
  rw [Real.rpow_zero, div_mul_eq_mul_div, one_mul, div_le_one hc₁] at h₃
  rw [Real.rpow_zero] at h₆
  rw [Real.rpow_add h0 (-1 + ε)] at h₇
  rw [Real.rpow_add h0 _ (-1 + a * δ), Real.rpow_add h0 (-1 + ε)] at h₈
  rw [Real.rpow_add h0 A] at h₁₀
  refine ⟨h0, h₃, by linarith, fun t ht htx ↦ ?_⟩
  have hinv : 1 / t ≤ κ * x ^ (1 - δ) := by
    rw [show 1 - δ = -(-1 + δ) by ring, Real.rpow_neg h0.le, ← div_eq_mul_inv,
      div_le_div_iff₀ ht (Real.rpow_pos_of_pos h0 _), one_mul]
    exact htx
  have h₁₁ : x ^ (-1 + ε) * (L / t * (R * x ^ (-1 + a * δ))) ≤
      L * κ * R * (x ^ (-1 + ε) * x ^ (1 - δ) * x ^ (-1 + a * δ)) := by
    calc _ = x ^ (-1 + ε) * (L * (1 / t) * (R * x ^ (-1 + a * δ))) := by ring
      _ ≤ x ^ (-1 + ε) * (L * (κ * x ^ (1 - δ)) * (R * x ^ (-1 + a * δ))) := by gcongr
      _ = _ := by ring
  rw [mul_add]
  linarith

/-- The exponents of the height `N ^ (-1 + a δ)` and of the error `N ^ (-b)`. -/
@[blueprint "lem:coupling-exponents"
  (title := /-- Choice of the exponents -/)
  (statement := /-- Let $\delta>0$ and $0\le\theta+\varepsilon<\delta/12$. There are $\frac13<a<\frac12$ and $0\le b<(\frac12-a)\frac\delta2$ with $\theta+\varepsilon<b$ and $\theta+\varepsilon<(1-a)\delta$. -/)
  (proof := /-- Take $\theta+\varepsilon<b<\delta/12$ and $a=\frac12-(b+\frac\delta{12})/\delta$. -/)
  (latexEnv := "lemma")]
private theorem exists_coupling_exponents {δ ε θ : ℝ} (hδ : 0 < δ) (h₀ : 0 ≤ θ + ε)
    (h : θ + ε < δ / 12) : ∃ a b : ℝ, 1 / 3 < a ∧ a < 1 / 2 ∧ 0 ≤ b ∧ b < (1 / 2 - a) * δ / 2 ∧
      θ + ε < b ∧ θ + ε < (1 - a) * δ ∧ δ / 3 ≤ a * δ := by
  obtain ⟨b, hb, hb'⟩ := exists_between h
  have h₁ : (b + δ / 12) / δ < 1 / 6 := by rw [div_lt_iff₀ hδ]; linarith
  have h₂ : 0 < (b + δ / 12) / δ := div_pos (by linarith) hδ
  have h₃ : (1 / 2 - (b + δ / 12) / δ) * δ = δ / 2 - (b + δ / 12) := by field_simp
  exact ⟨1 / 2 - (b + δ / 12) / δ, b, by linarith, by linarith, by linarith, by linarith, hb,
    by linarith, by linarith⟩

/-! ### The velocity at a fixed time -/

/-- One random bound, from a bound on an event `G` and the trivial bound outside `G`. -/
@[blueprint "lem:coupling-dominating-variable"
  (title := /-- One random bound -/)
  (statement := /-- Let $G$ be an event with $P(G^c)\le p$, let $\Theta,\Theta^\prime\ge0$ be integrable with expectation at most $K_1x_1$, let $|w_a|\le N^A$, and let $Q_\omega(v,v^\prime)$ be conditions on pairs of vectors such that on $G$ the condition $Q_\omega(v,v^\prime)$ implies $\big|\sum_aw_a|v_a|^2-\sum_aw_a|v^\prime_a|^2\big|\le s(\Theta+\Theta^\prime+d)+2K_2x_2$. Then there is an integrable $\Psi$ with $E\Psi\le s(2K_1x_1+d)+2K_2x_2+2N^Ap$ that bounds the left side for all $\omega$ and all unit vectors with $Q_\omega(v,v^\prime)$. -/)
  (proof := /-- Add $2N^A1_{G^c}$ to the bound on $G$ and use \cref{lem:weighted-sums-trivial} outside $G$. -/)
  (latexEnv := "lemma")]
private theorem exists_dominating_bound {w : n → ℝ} {G : Set Ω} {Θ Θ' : Ω → ℝ}
    {Q : Ω → (n → ℂ) → (n → ℂ) → Prop} {s N A p K₁ K₂ x₁ x₂ d e : ℝ} [IsProbabilityMeasure P]
    (hG : MeasurableSet G) (hs : 0 < s) (hN : 0 < N) (hd : 0 ≤ d) (he : 0 ≤ K₂ * x₂)
    (hw : ∀ a, |w a| ≤ N ^ A) (hPG : P.real Gᶜ ≤ p) (hΘ0 : ∀ ω, 0 ≤ Θ ω) (hΘ0' : ∀ ω, 0 ≤ Θ' ω)
    (hΘi : Integrable Θ P) (hΘi' : Integrable Θ' P) (hΘ : ∫ ω, Θ ω ∂P ≤ K₁ * x₁)
    (hΘ' : ∫ ω, Θ' ω ∂P ≤ K₁ * x₁)
    (hsum : s * (2 * (K₁ * x₁) + d) + 2 * (K₂ * x₂) + 2 * N ^ A * p ≤ e)
    (h : ∀ ω (v v' : n → ℂ), Q ω v v' → ω ∈ G →
      |∑ a, w a * ‖v a‖ ^ 2 - ∑ a, w a * ‖v' a‖ ^ 2| ≤
        s * (Θ ω + Θ' ω + d) + 2 * (K₂ * x₂)) :
    ∃ Ψ : Ω → ℝ, Integrable Ψ P ∧ ∫ ω, Ψ ω ∂P ≤ e ∧ ∀ ω (v v' : n → ℂ), Q ω v v' →
      ∑ a, ‖v a‖ ^ 2 = 1 → ∑ a, ‖v' a‖ ^ 2 = 1 →
      |∑ a, w a * ‖v a‖ ^ 2 - ∑ a, w a * ‖v' a‖ ^ 2| ≤ Ψ ω := by
  have hM : 0 < N ^ A := Real.rpow_pos_of_pos hN _
  have hi₀ : Integrable (fun ω ↦ Θ ω + Θ' ω) P := hΘi.add hΘi'
  have hi₃ : Integrable (fun ω ↦ Θ ω + Θ' ω + d) P := hi₀.add (integrable_const d)
  have hi₁ : Integrable (fun ω ↦ s * (Θ ω + Θ' ω + d) + 2 * (K₂ * x₂)) P :=
    (hi₃.const_mul s).add (integrable_const _)
  have hi₂ : Integrable (Gᶜ.indicator fun _ ↦ 2 * N ^ A) P :=
    (integrable_const _).indicator hG.compl
  refine ⟨fun ω ↦ s * (Θ ω + Θ' ω + d) + 2 * (K₂ * x₂) + Gᶜ.indicator (fun _ ↦ 2 * N ^ A) ω,
    hi₁.add hi₂, ?_, fun ω v v' hQ hv hv' ↦ ?_⟩
  · have e₁ : ∫ ω, s * (Θ ω + Θ' ω + d) + 2 * (K₂ * x₂) ∂P =
        s * (∫ ω, Θ ω ∂P + ∫ ω, Θ' ω ∂P + d) + 2 * (K₂ * x₂) := by
      rw [integral_add (hi₃.const_mul s) (integrable_const _), integral_const_mul,
        integral_add hi₀ (integrable_const d), integral_add hΘi hΘi']
      simp
    rw [integral_add hi₁ hi₂, e₁, integral_indicator_const _ hG.compl, smul_eq_mul]
    refine le_trans (add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left
      (add_le_add hΘ hΘ') d) hs.le) _) (mul_le_mul_of_nonneg_right hPG (by positivity)))
        (le_trans (le_of_eq ?_) hsum)
    ring
  · have h₁ := hΘ0 ω
    have h₂ := hΘ0' ω
    beta_reduce
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_notMem (by simpa using hω), add_zero]
      exact h ω v v' hQ hω
    · rw [Set.indicator_of_mem (by simpa using hω)]
      exact (abs_sum_sub_sum_le_two_mul hw hv hv').trans (le_add_of_nonneg_left (by positivity))

/-- **The good event at a fixed time.** The two eigenvalues are near `E₀` and near each other, and the
part of the weight that vanishes quadratically at `E₀` gives the same number for both
eigenvectors. -/
@[blueprint "prop:coupling-good-event"
  (title := /-- The good event at a fixed time -/)
  (statement := /-- Let $c_0,c,\kappa>0$, $C\ge0$, $0<\delta\le\frac18$, $\frac14<a<\frac12$ and $D,m\in\mathbb R$. There are $R,K>0$ and $N_0$ such that the following holds for $N\ge N_0$. Let $U$ be a GUE or a GOE matrix of size $N$, \cref{def:gaussian-ensemble-beta}, let $V$ be regular near $E_0$ above the scale $\ell\le N^{-1+a\delta}$ with constants $c_0,c,C$, \cref{def:regular-near}, and let $N^{-1+\delta}\le\kappa t$, $t\le\kappa N^{-1+\delta}$ and $|w_a|\le B(V_a-E_0)^2$. Let $N\le k+\#\{V\le E_0\}$, $k<\#\{V\ge E_0\}$ and $|k-k^\prime|\le m$, and let $\lambda_k$ be the ordered eigenvalues of $H=\operatorname{diag}(V)+\sqrt tU$, \cref{def:sorted-eigenvalues}. There are an event $G$ with $P(G^c)\le2N^{-D}$ and a number $y$ such that on $G$ $\lambda_k$ and $\lambda_{k^\prime}$ are within $N^{-(1+\delta/12)/2}$ of $E_0$, $|\lambda_k-\lambda_{k^\prime}|\le RN^{-1+a\delta}$, and $\big|\sum_aw_a|v_a|^2-y\big|\le KBN^{-1-\delta/12}$ for all unit eigenvectors $v$ of $H$ with eigenvalue within $N^{-(1+\delta/12)/2}$ of $E_0$. -/)
  (proof := /-- \cref{cor:far-field-powers} with $\rho=(1-\delta)/3$ and $c=\delta/12$ gives the location of $\lambda_k$ and the last bound; the hypothesis on the entries near $E_0$ is \cref{lem:regular-count-ball}. \cref{cor:deformed-eigenvalue-spacing-powers} gives the distance of the two eigenvalues, and then the location of $\lambda_{k^\prime}$. The scales are in \cref{lem:coupling-location-scales}. -/)
  (latexEnv := "proposition")]
private theorem exists_good_event.{u, v} {c₀ c C κ δ a D : ℝ} (m : ℝ) (hc₀ : 0 < c₀) (hc : 0 < c)
    (hC : 0 ≤ C) (hκ : 0 < κ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (ha : 1 / 4 < a) (ha' : a < 1 / 2) :
    ∃ R > 0, ∃ K > 0, ∃ N₀ : ℕ, ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n]
      {Ω : Type v} {_ : MeasurableSpace Ω} {P : Measure Ω} {U : Ω → Matrix n n ℂ} {V w : n → ℝ}
      {E₀ ℓ t B β : ℝ} {k k' : Fin (Fintype.card n)},
      let N : ℝ := Fintype.card n
      N₀ ≤ Fintype.card n → IsGaussianEnsemble U P β → IsRegularNear V E₀ c₀ c C ℓ →
      ℓ ≤ N ^ (-1 + a * δ) → N ^ (-1 + δ) ≤ κ * t → t ≤ κ * N ^ (-1 + δ) → 0 ≤ B →
      (∀ a, |w a| ≤ B * (V a - E₀) ^ 2) →
      Fintype.card n ≤ k + #{a | V a ≤ E₀} → (k : ℕ) < #{a | E₀ ≤ V a} → |(k : ℝ) - k'| ≤ m →
      let H := fun ω ↦ diagonal (fun a ↦ (V a : ℂ)) + √t • U ω
      ∃ (G : Set Ω) (y : ℝ), MeasurableSet G ∧ P.real Gᶜ ≤ 2 * N ^ (-D) ∧ ∀ ω ∈ G,
        (|(H ω).sortedEigenvalues k - E₀| ≤ N ^ (-(1 + δ / 12) / 2) ∧
          |(H ω).sortedEigenvalues k' - E₀| ≤ N ^ (-(1 + δ / 12) / 2) ∧
          |(H ω).sortedEigenvalues k - (H ω).sortedEigenvalues k'| ≤ R * N ^ (-1 + a * δ)) ∧
        ∀ (μ : ℝ) (v : n → ℂ), H ω *ᵥ v = (μ : ℂ) • v → ∑ a, ‖v a‖ ^ 2 = 1 →
          |μ - E₀| ≤ N ^ (-(1 + δ / 12) / 2) →
          |∑ a, w a * ‖v a‖ ^ 2 - y| ≤ K * B * N ^ (-1 - δ / 12) := by
  obtain ⟨d, hd, R, hR, _, _, hS⟩ := exists_abs_sortedEigenvalues_sub_le_rpow.{u, v} hc₀ hc hC
  obtain ⟨N₂, hS⟩ := hS D m hκ hδ (by linarith) ha (by linarith)
  obtain ⟨K, hK, N₃, hF⟩ := exists_far_field_rpow.{u, v} (C := 2 * C) (κ := κ) (δ := δ)
    (ρ := (1 - δ) / 3) (c := δ / 12) (by positivity) hκ hδ (by positivity) (by linarith)
    (by linarith)
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    (eventually_location_scales (R := R) (D := D) hδ hδ' ha' hc₀ hd))
  refine ⟨R, hR, K, hK, max N₂ (max N₃ N₄), ?_⟩
  intro n _ _ _ Ω _ P U V w E₀ ℓ t B _ k k' N hN hU hV hℓ htx hxt hB hw hk hk' hkk H
  obtain ⟨hN₂, hN'⟩ := max_le_iff.1 hN
  obtain ⟨hN₃, hN₄'⟩ := max_le_iff.1 hN'
  obtain ⟨h0, e₁, e₂, e₃, e₄, e₅⟩ := hN₄ _ hN₄'
  have ht : 0 < t := pos_of_mul_pos_right ((Real.rpow_pos_of_pos h0 _).trans_le htx) hκ.le
  have hr : 0 < N ^ (-((1 - δ) / 3)) := Real.rpow_pos_of_pos h0 _
  have hΛ : 0 < N ^ (-(1 + δ / 12) / 2) := Real.rpow_pos_of_pos h0 _
  obtain ⟨A₁, hA₁, hPA₁, hF⟩ := hF hN₃ hU htx hxt
    (card_abs_sub_le_of_isRegularNear hV e₁ (by linarith)) hB hw
  obtain ⟨A₂, hA₂, hPA₂, hS⟩ := hS hN₂ hU hV hℓ ht.le hxt
  refine ⟨A₁ ∩ A₂, _, hA₁.inter hA₂, ?_, fun ω hω ↦ ⟨?_, (hF ω hω.1).2⟩⟩
  · rw [Set.compl_inter]
    exact (measureReal_union_le _ _).trans (by linarith [hPA₁.trans e₅])
  · have g₁ := (hF ω hω.1).1 k E₀ (by rw [sub_self, abs_zero]; positivity) hk hk'
    have g₂ := (hS ω hω.2).2 k k' (by linarith) hkk
    refine ⟨by linarith, ?_, g₂⟩
    have := abs_sub_le ((H ω).sortedEigenvalues k') ((H ω).sortedEigenvalues k) E₀
    rw [abs_sub_comm ((H ω).sortedEigenvalues k') ((H ω).sortedEigenvalues k)] at this
    linarith

/-- **The velocity at a fixed time.** Let `v` and `v'` be unit eigenvectors of `diagonal V + √t U` for
the labels `k` and `k'`, where `V` is regular near `E₀` and `k` is the label of `E₀` in `V`. If the weight
`w` is at most `N ^ (-1 + ε)` up to a part that vanishes quadratically at `E₀`, then the weighted sums
`∑ a, w a |v a| ^ 2` and `∑ a, w a |v' a| ^ 2` differ in mean by at most `N ^ (-1 - θ)`. The bound `Ψ`
does not depend on the choice of the eigenvectors. For `B = 0` and `ε = 0` the trivial bound is
`2 / N`. -/
-- leanbrowse: supporting = static coupling
@[blueprint "prop:coupling-velocity"
  (title := /-- The velocity at a fixed time -/)
  (statement := /-- Let $c_0,c,\kappa>0$, $C,B,A\ge0$, $m\in\mathbb R$, $0<\delta\le\frac18$ and $\theta,\varepsilon\ge0$ with $\theta+\varepsilon<\delta/12$. There is $N_0$ such that the following holds for $N\ge N_0$. Let $U$ be a GUE or a GOE matrix of size $N$, \cref{def:gaussian-ensemble-beta}, let $V$ be regular near $E_0$ above the scale $\ell$ with constants $c_0,c,C$, \cref{def:regular-near}, with $4\ell\le N^{-1+\delta/3}$, and let $N^{-1+\delta}\le\kappa t$, $t\le\kappa N^{-1+\delta}$, $|w_a|\le N^{-1+\varepsilon}+B(V_a-E_0)^2$ and $|w_a|\le N^A$. Let $N\le k+\#\{V\le E_0\}$, $k<\#\{V\ge E_0\}$ and $|k-k^\prime|\le m$. There is an integrable $\Psi$ with $E\Psi\le N^{-1-\theta}$ such that $\big|\sum_aw_a|v_a|^2-\sum_aw_a|v^\prime_a|^2\big|\le\Psi$ for all unit eigenvectors $v$ and $v^\prime$ of $\operatorname{diag}(V)+\sqrt tU$ for the ordered eigenvalues, \cref{def:sorted-eigenvalues}, with labels $k$ and $k^\prime$. -/)
  (proof := /-- Split $w=u+(w-u)$ with $|u_a|\le N^{-1+\varepsilon}$ and $|w_a-u_a|\le B(V_a-E_0)^2$, \cref{lem:clip-bounds}. For $u$ use \cref{thm:eigenvector-concentration-powers} with the exponents of \cref{lem:coupling-exponents}: both sums are close to values of the same Lipschitz function at the two eigenvalues. For $w-u$ use \cref{prop:coupling-good-event}, which also says that the two eigenvalues are close to each other and that they are in the window with probability at least $\frac12$. Combine by \cref{lem:weighted-sums-two-vectors,lem:coupling-dominating-variable,lem:coupling-velocity-scales}; a probability space carries $\sqrt tU$ by \cref{lem:gaussian-ensemble-sqrt-smul}. -/)
  (latexEnv := "proposition")]
theorem exists_velocity_bound.{u, v} {c₀ c C B κ δ ε θ A m : ℝ} (hc₀ : 0 < c₀) (hc : 0 < c)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hκ : 0 < κ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (hθ : 0 ≤ θ)
    (hε : 0 ≤ ε) (hθε : θ + ε < δ / 12) (hA : 0 ≤ A) :
    ∃ N₀ : ℕ, ∀ {n : Type u} [Fintype n] [DecidableEq n] [Nonempty n] {Ω : Type v}
      {_ : MeasurableSpace Ω} {P : Measure Ω} {U : Ω → Matrix n n ℂ} {V w : n → ℝ} {E₀ ℓ t β : ℝ}
      {k k' : Fin (Fintype.card n)},
      let N : ℝ := Fintype.card n
      N₀ ≤ Fintype.card n → IsGaussianEnsemble U P β → IsRegularNear V E₀ c₀ c C ℓ →
      4 * ℓ ≤ N ^ (-1 + δ / 3) → N ^ (-1 + δ) ≤ κ * t → t ≤ κ * N ^ (-1 + δ) →
      (∀ a, |w a| ≤ N ^ (-1 + ε) + B * (V a - E₀) ^ 2) → (∀ a, |w a| ≤ N ^ A) →
      Fintype.card n ≤ k + #{a | V a ≤ E₀} → (k : ℕ) < #{a | E₀ ≤ V a} → |(k : ℝ) - k'| ≤ m →
      let H := fun ω ↦ diagonal (fun a ↦ (V a : ℂ)) + √t • U ω
      ∃ Ψ : Ω → ℝ, Integrable Ψ P ∧ ∫ ω, Ψ ω ∂P ≤ N ^ (-1 - θ) ∧ ∀ ω (v v' : n → ℂ),
        H ω *ᵥ v = ((H ω).sortedEigenvalues k : ℂ) • v → ∑ a, ‖v a‖ ^ 2 = 1 →
        H ω *ᵥ v' = ((H ω).sortedEigenvalues k' : ℂ) • v' → ∑ a, ‖v' a‖ ^ 2 = 1 →
        |∑ a, w a * ‖v a‖ ^ 2 - ∑ a, w a * ‖v' a‖ ^ 2| ≤ Ψ ω := by
  obtain ⟨a, b, ha₁, ha₂, hb, hb', hθb, hθa, haδ⟩ :=
    exists_coupling_exponents hδ (by positivity) hθε
  obtain ⟨d, hd, L, hL, hQ⟩ :=
    exists_abs_sum_mul_norm_sq_eigenvector_sub_le_rpow.{u, v} hc₀ hc hC
  obtain ⟨K₁, hK₁, N₁, hQ⟩ := hQ hκ hδ (by linarith) ha₁ ha₂ hb hb'
  obtain ⟨R, hR, K₂, hK₂, N₂, hG⟩ := exists_good_event.{u, v} (D := A + 2) m hc₀ hc hC hκ hδ hδ'
    (by linarith) ha₂
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    (eventually_velocity_scales (κ := κ) (K := K₁) (K' := K₂ * B) (c' := δ / 12) (by positivity)
      hd hR hL hθb hθa (by linarith) hA (by linarith)))
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro n _ _ _ Ω _ P U V w E₀ ℓ t _ k k' N hN hU hV hℓ htx hxt hw hwA hk hk' hkk H
  obtain ⟨hN₁, hN'⟩ := max_le_iff.1 hN
  obtain ⟨hN₂, hN₃'⟩ := max_le_iff.1 hN'
  obtain ⟨h0, e₃, e₆, e₇⟩ := hN₃ _ hN₃'
  have h1 : 1 ≤ N := Nat.one_le_cast.2 (Fintype.card_pos (α := n))
  have ht : 0 < t := pos_of_mul_pos_right ((Real.rpow_pos_of_pos h0 _).trans_le htx) hκ.le
  have hη : N ^ (-1 + δ / 3) ≤ N ^ (-1 + a * δ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have hη0 : 0 < N ^ (-1 + a * δ) := Real.rpow_pos_of_pos h0 _
  have hs : 0 < N ^ (-1 + ε) := Real.rpow_pos_of_pos h0 _
  let u : n → ℝ := fun a ↦ max (-N ^ (-1 + ε)) (min (N ^ (-1 + ε)) (w a))
  have hu (a : n) := clip_bounds hs.le (hw a) (by positivity)
  obtain ⟨τ, hX, -, -⟩ := exists_isGaussianHermitian_sqrt_smul hU ht.le
  have := hX.isProbabilityMeasure
  obtain ⟨G, y, hG, hPG, hGω⟩ := hG (w := fun a ↦ w a - u a) hN₂ hU hV (by linarith) htx hxt hB
    (fun a ↦ (hu a).2) hk hk' hkk
  have hPG' : 1 / 2 ≤ P.real G := by
    have := probReal_compl_eq_one_sub (μ := P) hG
    linarith
  have hus (a : n) : |u a / N ^ (-1 + ε)| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_one hs]; exact (hu a).1
  obtain ⟨hdrift, Θ, -, hΘ0, hΘi, hΘ, hΘω⟩ := hQ k hN₁ hU hV (by linarith) htx hxt hus
    (hPG'.trans (measureReal_mono fun ω hω ↦ (hGω ω hω).1.1.trans e₃))
  obtain ⟨-, Θ', -, hΘ0', hΘi', hΘ', hΘω'⟩ := hQ k' hN₁ hU hV (by linarith) htx hxt hus
    (hPG'.trans (measureReal_mono fun ω hω ↦ (hGω ω hω).1.2.1.trans e₃))
  obtain ⟨Ψ, hΨ, hΨe, hΨω⟩ := exists_dominating_bound (Q := fun ω v v' ↦
      (H ω *ᵥ v = ((H ω).sortedEigenvalues k : ℂ) • v ∧ ∑ a, ‖v a‖ ^ 2 = 1) ∧
        H ω *ᵥ v' = ((H ω).sortedEigenvalues k' : ℂ) • v' ∧ ∑ a, ‖v' a‖ ^ 2 = 1)
    hG hs h0 (by positivity) (by positivity) hwA hPG hΘ0 hΘ0' hΘi hΘi' hΘ hΘ' (e₇ t ht htx)
    fun ω v v' hv hω ↦ by
      obtain ⟨⟨hv, hv1⟩, hv', hv1'⟩ := hv
      obtain ⟨⟨g₁, g₂, g₃⟩, hF⟩ := hGω ω hω
      have g₄ := hdrift _ _ (g₁.trans (by linarith)) (g₂.trans (by linarith))
      have g₅ : 0 < L / t := by positivity
      exact abs_sum_sub_sum_le hs (hΘω ω v hv hv1) (hΘω' ω v' hv' hv1')
        (g₄.trans (mul_le_mul_of_nonneg_left g₃ g₅.le))
        (hF _ v hv hv1 g₁) (hF _ v' hv' hv1' g₂)
  exact ⟨Ψ, hΨ, hΨe, fun ω v v' a b c d ↦ hΨω ω v v' ⟨⟨a, b⟩, c, d⟩ b d⟩

end RandomMatrix

end

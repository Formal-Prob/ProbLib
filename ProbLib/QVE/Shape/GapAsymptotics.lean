/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.ModelRoot
public import ProbLib.QVE.Cubic.Regularity

import Architect
import ProbLib.Analysis.Cubic.CubeRoot
import ProbLib.QVE.Regularity.Density
import ProbLib.QVE.Shape.Data
import ProbLib.QVE.Shape.Gap
import ProbLib.QVE.Shape.SolutionBranch

/-!
# The length of a short gap to leading order

At either end of a short gap of length `Δ`, the model cubic predicts the length
`4 |σ|³ / (27 τ² c)` with relative error of order `Δ^(1/3)`.
The two real components across the gap differ by a constant up to order `Δ^(2/3)`.
Evaluating the sum of their cubic equations at four equally spaced values bounds
the derivatives at the ends and locates the model critical point.

## Main statements

* `QVE.exists_forall_abs_modelGap_sub_le`: the gap of the model cubic is the length of the gap up to a
  relative error of the order of the cube root of the length.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Lemma 9.17. The proof by nodes is different.

## Tags

quadratic vector equation, spectral gap, cubic equation
-/

public section

open CubicEquation MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal

namespace QVE

universe u

/-! ### Two cubic branches with a common gap -/

section Cubic

/-- A sum of two cubics in `x` and `θ - x` that is almost constant at four nodes has a small derivative at the
two ends. -/
@[blueprint "lem:cubic-four-nodes"
  (title := /-- Four nodes -/)
  (statement := /-- Let $g(x)=px^2-qx^3+p'(\theta-x)^2-q'(\theta-x)^3-d$ satisfy $|g|\le\varepsilon$ at $0,\frac\theta3,\frac{2\theta}3,\theta$. Then $\theta^2|2p-3q\theta|\le20\varepsilon$ and $\theta^2|2p'-3q'\theta|\le20\varepsilon$. -/)
  (proof := /-- For a cubic polynomial $2\theta g'(\theta)=11g(\theta)-18g(\frac{2\theta}3)+9g(\frac\theta3)-2g(0)$, and $g'(\theta)=\theta(2p-3q\theta)$. The other bound follows by symmetry. -/)
  (latexEnv := "lemma")]
private theorem node_derivative {p q p' q' θ d ε : ℝ}
    (h : ∀ x, (x = 0 ∨ x = θ / 3 ∨ x = 2 * θ / 3 ∨ x = θ) →
      |p * x ^ 2 - q * x ^ 3 + (p' * (θ - x) ^ 2 - q' * (θ - x) ^ 3) - d| ≤ ε) :
    θ ^ 2 * |2 * p - 3 * q * θ| ≤ 20 * ε ∧ θ ^ 2 * |2 * p' - 3 * q' * θ| ≤ 20 * ε := by
  have h0 := abs_le.1 (h 0 (by simp))
  have h1 := abs_le.1 (h (θ / 3) (by simp))
  have h2 := abs_le.1 (h (2 * θ / 3) (by simp))
  have h3 := abs_le.1 (h θ (by simp))
  rw [← abs_of_nonneg (sq_nonneg θ), ← abs_mul, ← abs_mul, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring_nf at * <;>
    linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- An approximate critical value of the model cubic determines the leading order of `c s³`. -/
@[blueprint "lem:critical-value-cubic"
  (title := /-- An approximate critical value -/)
  (statement := /-- For every $K\ge1$ there are $s_0>0$ and $D\ge0$ with the following property. Let $0<s\le s_0$, $|\sigma|,|\theta|\le Ks$, $|\tau|\le K$, $c\ge K^{-1}$, $|\theta^2(\sigma-\tau\theta)-cs^3|\le Ks^4$ and $\theta^2|2\sigma-3\tau\theta|\le20Ks^4$. Then $|4\sigma^3-27\tau^2cs^3|\le Ds^4$ and $|\theta^2\sigma-3cs^3|\le Ds^4$. -/)
  (proof := /-- The first bound gives $\theta^2\ge\kappa s^2$ with $\kappa>0$, because $cs^3\ge K^{-1}s^3$. Hence $q=2\sigma-3\tau\theta$ is $O(s^2)$ by the second bound. Finally $4\sigma^3-27\tau^2\theta^2(\sigma-\tau\theta)=3\sigma q^2-q^3$ and $\theta^2\sigma=3\theta^2(\sigma-\tau\theta)-\theta^2q$. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_abs_four_mul_cube_sub_le {K : ℝ} (hK : 1 ≤ K) :
    ∃ s₀ D : ℝ, 0 < s₀ ∧ 0 ≤ D ∧ ∀ {σ τ c θ s : ℝ}, 0 < s → s ≤ s₀ → |σ| ≤ K * s → |θ| ≤ K * s →
      |τ| ≤ K → K⁻¹ ≤ c → |θ ^ 2 * (σ - τ * θ) - c * s ^ 3| ≤ K * s ^ 4 →
      θ ^ 2 * |2 * σ - 3 * τ * θ| ≤ 20 * (K * s ^ 4) →
      |4 * σ ^ 3 - 27 * τ ^ 2 * (c * s ^ 3)| ≤ D * s ^ 4 ∧
        |θ ^ 2 * σ - 3 * c * s ^ 3| ≤ D * s ^ 4 := by
  have hK0 : 0 < K := by linarith
  set κ := (2 * K * (K + K ^ 2))⁻¹
  have hκ : 0 < κ := by positivity
  set Q := 20 * K / κ
  have hQ : 0 ≤ Q := by positivity
  refine ⟨min 1 (2 * K ^ 2)⁻¹, 3 * K * Q ^ 2 + Q ^ 3 + 27 * K ^ 2 * K, by positivity,
    by positivity, ?_⟩
  intro σ τ c θ s hs hs₀ hσ hθ hτ hc h₁ h₂
  have hs1 : s ≤ 1 := hs₀.trans (min_le_left _ _)
  have hs2 : 2 * K ^ 2 * s ≤ 1 := by
    have := hs₀.trans (min_le_right _ _)
    rwa [← one_div, le_div_iff₀ (by positivity), mul_comm] at this
  have h₃ : κ * s ^ 2 ≤ θ ^ 2 := by
    have g₁ : θ ^ 2 * (σ - τ * θ) ≤ θ ^ 2 * ((K + K ^ 2) * s) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have : |τ * θ| ≤ K * (K * s) := by rw [abs_mul]; gcongr
      linarith [le_abs_self σ, neg_abs_le (τ * θ)]
    have g₂ : K⁻¹ * s ^ 3 ≤ c * s ^ 3 := by gcongr
    have g₃ : K * s ^ 4 ≤ K⁻¹ / 2 * s ^ 3 := by
      have : K * s ≤ K⁻¹ / 2 := by
        rw [le_div_iff₀ two_pos, ← one_div, le_div_iff₀ hK0]
        linarith
      calc K * s ^ 4 = K * s * s ^ 3 := by ring
        _ ≤ _ := by gcongr
    have g₄ : K⁻¹ / 2 * s ^ 3 ≤ θ ^ 2 * ((K + K ^ 2) * s) := by linarith [(abs_le.1 h₁).1]
    have g₅ : κ * s ^ 2 * ((K + K ^ 2) * s) = K⁻¹ / 2 * s ^ 3 := by simp only [κ]; field_simp
    rw [← g₅] at g₄
    exact le_of_mul_le_mul_right g₄ (by positivity)
  set q := 2 * σ - 3 * τ * θ with hq
  have hq' : |q| ≤ Q * s ^ 2 := by
    have g : κ * s ^ 2 * |q| ≤ κ * s ^ 2 * (Q * s ^ 2) := by
      refine (mul_le_mul_of_nonneg_right h₃ (abs_nonneg _)).trans (h₂.trans_eq ?_)
      simp only [Q]; field_simp
    exact le_of_mul_le_mul_left g (by positivity)
  constructor
  case right =>
    rw [← abs_of_nonneg (sq_nonneg θ), ← abs_mul] at h₂
    have hD : 23 * K ≤ 3 * K * Q ^ 2 + Q ^ 3 + 27 * K ^ 2 * K := by
      have : K ≤ K ^ 2 * K := le_mul_of_one_le_left hK0.le (one_le_pow₀ hK)
      linarith [show 0 ≤ K * Q ^ 2 by positivity, show 0 ≤ Q ^ 3 by positivity]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hD (by positivity))
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have e : 4 * σ ^ 3 - 27 * τ ^ 2 * (c * s ^ 3) =
      3 * σ * q ^ 2 - q ^ 3 + 27 * τ ^ 2 * (θ ^ 2 * (σ - τ * θ) - c * s ^ 3) := by
    simp only [hq]; ring
  rw [e]
  have g₁ : |3 * σ * q ^ 2| ≤ 3 * K * Q ^ 2 * s ^ 4 := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (three_pos (α := ℝ))]
    calc 3 * |σ| * |q| ^ 2 ≤ 3 * (K * s) * (Q * s ^ 2) ^ 2 := by gcongr
      _ = 3 * K * Q ^ 2 * s ^ 4 * s := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hs1
  have g₂ : |q ^ 3| ≤ Q ^ 3 * s ^ 4 := by
    rw [abs_pow]
    calc |q| ^ 3 ≤ (Q * s ^ 2) ^ 3 := by gcongr
      _ = Q ^ 3 * s ^ 4 * s ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs.le hs1)
  have g₃ : |27 * τ ^ 2 * (θ ^ 2 * (σ - τ * θ) - c * s ^ 3)| ≤ 27 * K ^ 2 * (K * s ^ 4) := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 27)]
    gcongr
  calc _ ≤ |3 * σ * q ^ 2| + |q ^ 3| + _ := (abs_add_le _ _).trans (by gcongr; exact abs_sub _ _)
    _ ≤ _ := add_le_add (add_le_add g₁ g₂) g₃
    _ = _ := by ring

/-- The equation of a cubic branch with `α = 0` at a real point at which the branch is real. -/
@[blueprint "lem:cubic-branch-real"
  (title := /-- A cubic branch at a real point -/)
  (statement := /-- Let $\Theta$ be a cubic branch, \cref{def:cubic-branch}, with $\alpha=0$ and constants $\delta,C$. If $w\in\mathbb R$, $|w|\le\delta$ and $x=\Theta(w)$ is real, then $|x^2(\sigma+\tau x)+cw|\le C(|x|^4+(|x|+|w|)|w|)$. -/)
  (proof := /-- This is the equation of the branch. -/)
  (latexEnv := "lemma")]
private theorem _root_.CubicEquation.IsBranch.abs_real_equation_le {Θ : ℂ → ℂ} {σ τ c δ C : ℝ}
    (h : IsBranch Θ 0 σ τ c δ C) {w : ℝ} (hw : |w| ≤ δ) (hi : (Θ w).im = 0) :
    |(Θ w).re ^ 2 * (σ + τ * (Θ w).re) + c * w| ≤
      C * (|(Θ w).re| ^ 4 + (|(Θ w).re| + |w|) * |w|) := by
  have h1 := h.equation w (by simp) (by rwa [norm_real])
  have e : Θ w = ((Θ w).re : ℂ) := Complex.ext rfl (by simpa using hi)
  rw [e] at h1
  simp only [norm_real, ofReal_zero, mul_zero, add_zero, zero_add, Real.norm_eq_abs] at h1
  have e2 : (((Θ w).re : ℂ) ^ 2 + 0 ^ 2) * ((σ : ℂ) + τ * (Θ w).re) + c * w =
      (((Θ w).re ^ 2 * (σ + τ * (Θ w).re) + c * w : ℝ) : ℂ) := by push_cast; ring
  rw [e2, norm_real, Real.norm_eq_abs] at h1
  exact h1.trans_eq (by ring)

/-- The sum of the cubic equations at the two ends of a gap. -/
@[blueprint "lem:gap-node-value"
  (title := /-- The sum of the two equations -/)
  (statement := /-- Let $C\ge1$, $H\ge0$, $0<s\le1$, $0\le u\le s^3$, $|x|,|y|\le Cs$, $|z|\le2Cs$, $|y-z|\le Hs^2$, $|\sigma_2|\le Hs$, $|\tau_2|\le C$ and $|c_1-c_2|\le Hs$. If $-x$ solves the equation with $\sigma_1,\tau_1,c_1$ at $-u$ and $y$ solves the equation with $\sigma_2,\tau_2,c_2$ at $s^3-u$, both with the error of \cref{def:cubic-branch}, then $\sigma_1x^2-\tau_1x^3-\sigma_2z^2-\tau_2z^3-c_1s^3$ is at most a constant times $s^4$, and the constant depends on $C$ and $H$. -/)
  (proof := /-- Subtract the equations. The errors are at most $C(C^4+C+1)s^4$. Replacing $y$ by $z$ costs $O(s\cdot s^2\cdot s)$ in the square and $O(s^2\cdot s^2)$ in the cube, and replacing $c_2$ by $c_1$ costs $Hs\cdot s^3$. -/)
  (latexEnv := "lemma")]
private theorem abs_node_sub_le {C H s σ₁ τ₁ c₁ σ₂ τ₂ c₂ x y z u : ℝ} (hC : 1 ≤ C) (hH : 0 ≤ H)
    (hs : 0 < s) (hs1 : s ≤ 1) (hσ₂ : |σ₂| ≤ H * s) (hτ₂ : |τ₂| ≤ C) (hc : |c₁ - c₂| ≤ H * s)
    (hu : 0 ≤ u) (hu' : u ≤ s ^ 3) (hx : |x| ≤ C * s) (hy : |y| ≤ C * s) (hz : |z| ≤ 2 * C * s)
    (hyz : |y - z| ≤ H * s ^ 2)
    (h₁ : |(-x) ^ 2 * (σ₁ + τ₁ * -x) + c₁ * -u| ≤ C * (|-x| ^ 4 + (|-x| + |-u|) * |-u|))
    (h₂ : |y ^ 2 * (σ₂ + τ₂ * y) + c₂ * (s ^ 3 - u)| ≤
      C * (|y| ^ 4 + (|y| + |s ^ 3 - u|) * |s ^ 3 - u|)) :
    |σ₁ * x ^ 2 - τ₁ * x ^ 3 + (-σ₂ * z ^ 2 - τ₂ * z ^ 3) - c₁ * s ^ 3| ≤
      (2 * (C * (C ^ 4 + C + 1)) + 3 * C * H ^ 2 + 7 * C ^ 3 * H + H) * s ^ 4 := by
  have key {r v : ℝ} (hr : |r| ≤ C * s) (hv : |v| ≤ s ^ 3) :
      C * (|r| ^ 4 + (|r| + |v|) * |v|) ≤ C * (C ^ 4 + C + 1) * s ^ 4 := by
    calc _ ≤ C * ((C * s) ^ 4 + (C * s + s ^ 3) * s ^ 3) := by gcongr
      _ = C * (C ^ 4 + C + s ^ 2) * s ^ 4 := by ring
      _ ≤ _ := by gcongr; exact pow_le_one₀ hs.le hs1
  have g₁ := h₁.trans (key (by rwa [abs_neg]) (by rwa [abs_neg, abs_of_nonneg hu]))
  have g₂ := h₂.trans (key hy (by rw [abs_of_nonneg (by linarith)]; linarith))
  have g₃ : |σ₂ * ((y - z) * (y + z))| ≤ 3 * C * H ^ 2 * s ^ 4 := by
    rw [abs_mul, abs_mul]
    have : |y + z| ≤ 3 * C * s := (abs_add_le _ _).trans (by linarith)
    calc _ ≤ H * s * (H * s ^ 2 * (3 * C * s)) := by gcongr
      _ = _ := by ring
  have g₄ : |τ₂ * ((y - z) * (y ^ 2 + y * z + z ^ 2))| ≤ 7 * C ^ 3 * H * s ^ 4 := by
    rw [abs_mul, abs_mul]
    have : |y ^ 2 + y * z + z ^ 2| ≤ 7 * C ^ 2 * s ^ 2 := by
      calc _ ≤ |y| ^ 2 + |y| * |z| + |z| ^ 2 := by
            rw [← abs_pow, ← abs_mul, ← abs_pow]
            exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
        _ ≤ (C * s) ^ 2 + C * s * (2 * C * s) + (2 * C * s) ^ 2 := by gcongr
        _ = _ := by ring
    calc _ ≤ C * (H * s ^ 2 * (7 * C ^ 2 * s ^ 2)) := by gcongr
      _ = _ := by ring
  have g₅ : |(c₁ - c₂) * (s ^ 3 - u)| ≤ H * s ^ 4 := by
    rw [abs_mul]
    have : |s ^ 3 - u| ≤ s ^ 3 := by rw [abs_of_nonneg (by linarith)]; linarith
    calc _ ≤ H * s * s ^ 3 := by gcongr
      _ = _ := by ring
  rw [abs_le] at g₁ g₂ g₃ g₄ g₅ ⊢
  constructor <;> nlinarith [g₁.1, g₁.2, g₂.1, g₂.2, g₃.1, g₃.2, g₄.1, g₄.2, g₅.1, g₅.2]

/-- The sum of the two cubic equations is almost satisfied at four equidistant nodes. -/
@[blueprint "lem:gap-four-nodes"
  (title := /-- The nodes are values of the component -/)
  (statement := /-- Let $\Theta_1,\Theta_2$ be cubic branches, \cref{def:cubic-branch}, with $\alpha=0$, the same $\delta,C$, and coefficients with $|\sigma_2|,|c_1-c_2|\le Hs$, where $0<s\le1$ and $s^3\le\delta$. Let $\Theta_1$ be real on $[-s^3,0]$, $\Theta_2$ real on $[0,s^3]$, and $|\Theta_2(s^3-u)-\Theta_1(-u)+\Theta_1(-s^3)|\le Hs^2$ for $0\le u\le s^3$. Then $\theta=-\Theta_1(-s^3)$ satisfies $|\theta|\le Cs$, and $\sigma_1x^2-\tau_1x^3-\sigma_2(\theta-x)^2-\tau_2(\theta-x)^3-c_1s^3=O(s^4)$ at $x=0,\frac\theta3,\frac{2\theta}3,\theta$. -/)
  (proof := /-- The function $u\mapsto-\Theta_1(-u)$ is continuous and goes from $0$ to $\theta$. By the intermediate value theorem it takes the value $x$ at some $u$. Then $\Theta_1(-u)=-x$, and $\Theta_2(s^3-u)$ differs from $\theta-x$ by at most $Hs^2$. Use \cref{lem:cubic-branch-real,lem:gap-node-value}. -/)
  (latexEnv := "lemma")]
private theorem _root_.CubicEquation.IsBranch.abs_node_le {C H : ℝ} {Θ₁ Θ₂ : ℂ → ℂ}
    {σ₁ τ₁ c₁ σ₂ τ₂ c₂ δ s θ : ℝ} (h₁ : IsBranch Θ₁ 0 σ₁ τ₁ c₁ δ C)
    (h₂ : IsBranch Θ₂ 0 σ₂ τ₂ c₂ δ C) (hH : 0 ≤ H) (hs : 0 < s) (hs1 : s ≤ 1)
    (hsδ : s ^ 3 ≤ δ) (hσ₂ : |σ₂| ≤ H * s) (hc : |c₁ - c₂| ≤ H * s)
    (him : ∀ u ∈ Icc 0 (s ^ 3), (Θ₁ (-u : ℝ)).im = 0 ∧ (Θ₂ (u : ℝ)).im = 0)
    (hrel : ∀ u ∈ Icc 0 (s ^ 3),
      ‖Θ₂ (s ^ 3 - u : ℝ) - (Θ₁ (-u : ℝ) - Θ₁ (-s ^ 3 : ℝ))‖ ≤ H * s ^ 2)
    (hθ : θ = -(Θ₁ (-s ^ 3 : ℝ)).re) :
    |θ| ≤ C * s ∧ ∀ x, (x = 0 ∨ x = θ / 3 ∨ x = 2 * θ / 3 ∨ x = θ) →
      |σ₁ * x ^ 2 - τ₁ * x ^ 3 + (-σ₂ * (θ - x) ^ 2 - τ₂ * (θ - x) ^ 3) - c₁ * s ^ 3| ≤
        (2 * (C * (C ^ 4 + C + 1)) + 3 * C * H ^ 2 + 7 * C ^ 3 * H + H) * s ^ 4 := by
  have hC := h₁.one_le
  have hs30 : 0 < s ^ 3 := by positivity
  have hle {Θ : ℂ → ℂ} {σ τ c : ℝ} (hΘ : IsBranch Θ 0 σ τ c δ C) {w : ℝ} (hw : |w| ≤ s ^ 3) :
      |(Θ w).re| ≤ C * s := by
    refine (abs_re_le_norm _).trans ((hΘ.norm_le w (by simp)
      ((norm_real w).trans_le (hw.trans hsδ))).trans ?_)
    rw [norm_real, Real.norm_eq_abs]
    gcongr
    rw [Real.rpow_inv_le_iff_of_pos (abs_nonneg _) hs.le (by norm_num)]
    exact_mod_cast hw
  have hθs : |θ| ≤ C * s := by
    rw [hθ, abs_neg]; exact hle h₁ (by rw [abs_neg, abs_of_pos hs30])
  refine ⟨hθs, fun x hx ↦ ?_⟩
  have hcont : ContinuousOn (fun u : ℝ ↦ -(Θ₁ (-u : ℝ)).re) (uIcc 0 (s ^ 3)) := by
    refine (continuous_re.comp_continuousOn (h₁.continuousOn.comp (by fun_prop) fun u hu ↦ ?_)).neg
    rw [uIcc_of_le hs30.le] at hu
    exact ⟨by simp, by rw [norm_real, norm_neg, Real.norm_of_nonneg hu.1]; exact hu.2.trans hsδ⟩
  have hx' : x ∈ uIcc 0 θ := by
    rw [mem_uIcc]
    rcases le_total 0 θ with h0 | h0
    · left; rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> linarith
    · right; rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> linarith
  have h0 : -(Θ₁ ((-0 : ℝ) : ℂ)).re = 0 := by
    rw [neg_zero, ofReal_zero, h₁.map_zero, zero_re, neg_zero]
  obtain ⟨u, hu, hux⟩ := intermediate_value_uIcc hcont (by simpa only [h0, ← hθ] using hx')
  rw [uIcc_of_le hs30.le] at hu
  simp only at hux
  have hu2 : s ^ 3 - u ∈ Icc 0 (s ^ 3) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hre : (Θ₁ (-u : ℝ)).re = -x := by rw [← hux, neg_neg]
  have hxs : |x| ≤ C * s := by
    rw [← hux, abs_neg]; exact hle h₁ (by rw [abs_neg, abs_of_nonneg hu.1]; exact hu.2)
  have hv : |s ^ 3 - u| ≤ s ^ 3 := by rw [abs_of_nonneg hu2.1]; exact hu2.2
  refine abs_node_sub_le (u := u) (y := (Θ₂ (s ^ 3 - u : ℝ)).re) hC hH hs hs1 hσ₂ h₂.abs_tau_le hc
    hu.1 hu.2 hxs (hle h₂ hv) ((abs_sub _ _).trans (by linarith)) ?_ ?_
    (h₂.abs_real_equation_le (hv.trans hsδ) (him _ hu2).2)
  · have g := (abs_re_le_norm _).trans (hrel u hu)
    rw [sub_re, sub_re, hre] at g
    convert g using 2
    rw [hθ]; ring
  · have g := h₁.abs_real_equation_le (w := -u)
      (by rw [abs_neg, abs_of_nonneg hu.1]; exact hu.2.trans hsδ) (him u hu).1
    rwa [hre] at g

/-- The same increment determines the leading coefficients at both ends of a short gap. -/
@[blueprint "lem:gap-two-branches"
  (title := /-- Two branches at the ends of a gap -/)
  (statement := /-- For all $C\ge1$ and $H\ge0$ there are $s_0>0$ and $D\ge0$ with the following property. Let the cubic branches $\Theta_1,\Theta_2$, \cref{def:cubic-branch}, and $s\le s_0$ be as in \cref{lem:gap-four-nodes}, and let also $|\sigma_1|\le Hs$. Then $\tau_1,\tau_2\ge\frac1{2C}$, $|4\sigma_1^3-27\tau_1^2c_1s^3|\le Ds^4$ and $|-4\sigma_2^3-27\tau_2^2c_2s^3|\le Ds^4$. There is $\theta\in\mathbb R$ with $|\theta^2\sigma_1-3c_1s^3|,|-\theta^2\sigma_2-3c_2s^3|\le Ds^4$. -/)
  (proof := /-- The lower bounds of $\tau_1$ and $\tau_2$ are \cref{lem:cubic-branch-dichotomy}, since $\sigma_1$ and $\sigma_2$ are small. By \cref{lem:gap-four-nodes,lem:cubic-four-nodes} the derivative at the two ends is small. Apply \cref{lem:critical-value-cubic} to the first end with $x=\theta$ and to the second end with $x=0$. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_two_branches {C H : ℝ} (hC : 1 ≤ C) (hH : 0 ≤ H) :
    ∃ s₀ D : ℝ, 0 < s₀ ∧ 0 ≤ D ∧ ∀ {Θ₁ Θ₂ : ℂ → ℂ} {σ₁ τ₁ c₁ σ₂ τ₂ c₂ δ s : ℝ},
      IsBranch Θ₁ 0 σ₁ τ₁ c₁ δ C → IsBranch Θ₂ 0 σ₂ τ₂ c₂ δ C → 0 < s → s ≤ s₀ →
      s ^ 3 ≤ δ → |σ₁| ≤ H * s → |σ₂| ≤ H * s → |c₁ - c₂| ≤ H * s →
      (∀ u ∈ Icc 0 (s ^ 3), (Θ₁ (-u : ℝ)).im = 0 ∧ (Θ₂ (u : ℝ)).im = 0) →
      (∀ u ∈ Icc 0 (s ^ 3), ‖Θ₂ (s ^ 3 - u : ℝ) - (Θ₁ (-u : ℝ) - Θ₁ (-s ^ 3 : ℝ))‖ ≤ H * s ^ 2) →
      ∃ θ : ℝ, (C⁻¹ / 2 ≤ τ₁ ∧ C⁻¹ / 2 ≤ τ₂) ∧
        (|4 * σ₁ ^ 3 - 27 * τ₁ ^ 2 * (c₁ * s ^ 3)| ≤ D * s ^ 4 ∧
          |θ ^ 2 * σ₁ - 3 * c₁ * s ^ 3| ≤ D * s ^ 4) ∧
        |4 * (-σ₂) ^ 3 - 27 * τ₂ ^ 2 * (c₂ * s ^ 3)| ≤ D * s ^ 4 ∧
          |θ ^ 2 * -σ₂ - 3 * c₂ * s ^ 3| ≤ D * s ^ 4 := by
  have hC0 : 0 < C := by linarith
  set K₁ := 2 * (C * (C ^ 4 + C + 1)) + 3 * C * H ^ 2 + 7 * C ^ 3 * H + H
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : C ≤ K₁ + H + C := by linarith
  obtain ⟨s₀, D, hs₀, hD, h⟩ := exists_forall_abs_four_mul_cube_sub_le (hC.trans hK₂)
  refine ⟨min (min 1 s₀) (C⁻¹ / 2 / (H + 1)), D, by positivity, hD, ?_⟩
  intro Θ₁ Θ₂ σ₁ τ₁ c₁ σ₂ τ₂ c₂ δ s h₁ h₂ hs hs' hsδ hσ₁ hσ₂ hc him hrel
  have hs1 : s ≤ 1 := hs'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : s ≤ s₀ := hs'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 : H * s < C⁻¹ / 2 := by
    have := hs'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hs30 : 0 < s ^ 3 := by positivity
  set θ := -(Θ₁ (-s ^ 3 : ℝ)).re with hθ
  obtain ⟨hθs, hnode⟩ := h₁.abs_node_le h₂ hH hs hs1 hsδ hσ₂ hc him hrel hθ
  obtain ⟨n₁, n₂⟩ := node_derivative hnode
  have hs4 : 0 < s ^ 4 := by positivity
  have hK₃ : K₁ * s ^ 4 ≤ (K₁ + H + C) * s ^ 4 := by gcongr; linarith
  have hKs {a B : ℝ} (ha : |a| ≤ B * s) (hB : B ≤ K₁ + H + C) : |a| ≤ (K₁ + H + C) * s :=
    ha.trans (by gcongr)
  have hinv : (K₁ + H + C)⁻¹ ≤ C⁻¹ := inv_anti₀ hC0 hK₂
  refine ⟨θ, ⟨h₁.le_tau_or_le_abs_sigma.resolve_right (by linarith),
    h₂.le_tau_or_le_abs_sigma.resolve_right (by linarith)⟩, ?_, ?_⟩
  · refine h hs hs2 (hKs hσ₁ (by linarith)) (hKs hθs hK₂) (h₁.abs_tau_le.trans hK₂)
      (hinv.trans h₁.inv_le_c) ?_ (n₁.trans (by linarith))
    refine le_trans (le_of_eq ?_) ((hnode θ (by simp)).trans hK₃)
    congr 1; ring
  · refine h hs hs2 (hKs (by rwa [abs_neg]) (by linarith)) (hKs hθs hK₂) (h₂.abs_tau_le.trans hK₂)
      (hinv.trans h₂.inv_le_c) ?_ (n₂.trans (by linarith))
    have g₁ := hnode 0 (by simp)
    have g₂ : |(c₁ - c₂) * s ^ 3| ≤ H * s ^ 4 := by
      rw [abs_mul, abs_of_pos hs30]
      calc _ ≤ H * s * s ^ 3 := by gcongr
        _ = _ := by ring
    rw [abs_le] at g₁ g₂ ⊢
    have : 0 ≤ C * s ^ 4 := by positivity
    constructor <;> nlinarith [g₁.1, g₁.2, g₂.1, g₂.2]

/-- Division by `27 τ² c`. -/
@[blueprint "lem:model-gap-division"
  (title := /-- From the cube to the gap -/)
  (statement := /-- Let $C\ge1$, $d>0$, $r=d^{1/3}$, $\tau\ge\frac1{2C}$, $c\ge C^{-1}$, $D\ge0$ and $K\ge0$. Suppose $|4|\sigma|^3-27\tau^2cr^3|,|\theta^2|\sigma|-3cr^3|\le Dr^4$. Let $D'=2C+C^3(D+K)$. Then $\tau\ge\frac1{D'}$, and the gap $\hat\Delta$ of \cref{def:model-gap} satisfies $|\hat\Delta-d|\le D'd^{4/3}$. Also $|\theta^2|\sigma|-3cd|\le D'd^{4/3}$. -/)
  (proof := /-- Divide by $27\tau^2c\ge\frac{27}4C^{-3}$. -/)
  (latexEnv := "lemma")]
private theorem le_and_abs_modelGap_sub_le {σ τ c d r θ D C K : ℝ} (hC : 1 ≤ C)
    (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hd0 : 0 < d) (hr : r = d ^ (3⁻¹ : ℝ)) (hτ : C⁻¹ / 2 ≤ τ) (hc : C⁻¹ ≤ c)
    (h : |4 * |σ| ^ 3 - 27 * τ ^ 2 * (c * r ^ 3)| ≤ D * r ^ 4 ∧
      |θ ^ 2 * |σ| - 3 * c * r ^ 3| ≤ D * r ^ 4) :
    let B := 2 * C + C ^ 3 * (D + K)
    B⁻¹ ≤ τ ∧ |modelGap σ τ c - d| ≤ B * d ^ (4 / 3 : ℝ) ∧
      |θ ^ 2 * |σ| - 3 * c * d| ≤ B * d ^ (4 / 3 : ℝ) := by
  have hr0 : 0 ≤ r := hr ▸ Real.rpow_nonneg hd0.le _
  have hd : r ^ 3 = d := by rw [hr, rpow_inv_three_pow hd0.le]
  have hdr : d ^ (4 / 3 : ℝ) = d * r := by
    rw [hr, ← Real.rpow_one_add' hd0.le (by norm_num)]; norm_num
  have hC0 : 0 < C := by linarith
  have hD0 : C ^ 3 * D ≤ C ^ 3 * (D + K) := by gcongr; linarith
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  have hc0 : 0 < c := (inv_pos.2 hC0).trans_le hc
  have hp : 0 < 27 * τ ^ 2 * c := by positivity
  have e : CubicEquation.modelGap σ τ c - d =
      (4 * |σ| ^ 3 - 27 * τ ^ 2 * (c * r ^ 3)) / (27 * τ ^ 2 * c) := by
    rw [CubicEquation.modelGap, ← hd]
    field_simp
  have h1 : 1 ≤ C ^ 3 * (27 * τ ^ 2 * c) := by
    calc (1 : ℝ) ≤ C ^ 3 * (27 * (C⁻¹ / 2) ^ 2 * C⁻¹) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ hτ
    rw [div_eq_mul_inv, ← mul_inv, mul_comm C]
    exact inv_anti₀ (by positivity) (by linarith [show 0 ≤ C ^ 3 * D by positivity])
  · rw [hdr, e, abs_div, abs_of_pos hp, div_le_iff₀ hp, ← hd]
    calc _ ≤ D * r ^ 4 * 1 := by rw [mul_one]; exact h.1
      _ ≤ D * r ^ 4 * (C ^ 3 * (27 * τ ^ 2 * c)) := by gcongr
      _ = C ^ 3 * D * (r ^ 3 * r) * (27 * τ ^ 2 * c) := by ring
      _ ≤ _ := by gcongr; linarith
  · rw [hdr, ← hd, ← pow_succ]
    exact h.2.trans (by gcongr; linarith [le_mul_of_one_le_left hD (one_le_pow₀ hC (n := 3))])

end Cubic

/-! ### The components at the two ends of a gap -/

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
  {S : X → X → ℝ} {M : ℝ≥0} {a : X → ℝ} {A Φ : ℝ} {ρ : ℝ≥0∞} {L : ℕ}

/-- The component in the bad direction depends continuously on the base point. -/
@[blueprint "lem:bad-component-weight-perturbation"
  (title := /-- Change of the weight of the component -/)
  (statement := /-- Let $f,f'$ be Perron functions with constant $C$, \cref{def:perron-function}, and $m,m'$ measurable with $|m|,|m'|\ge C^{-1}$, $|f-f'|\le h_1$ and $|m-m'|\le h_2$. If $g$ is measurable and $|g|\le B$, then the components of $g$, \cref{def:qve-bad-component}, for $(m,f)$ and for $(m',f')$ differ by at most $(Ch_1+C^3h_2)B$. -/)
  (proof := /-- Integrate the bound of \cref{lem:perron-weight-perturbation}. The integrals exist by \cref{lem:bad-component-integrable}. -/)
  (latexEnv := "lemma")]
private theorem norm_badComponent_sub_le {f f' : X → ℝ} {m m' g : X → ℂ} {C h₁ h₂ B : ℝ}
    {k k' : X → X → ℝ} (hf : IsPerronFunction π k f C) (hf' : IsPerronFunction π k' f' C)
    (hm : Measurable m) (hm' : Measurable m') (hg : Measurable g) (hmc : ∀ x, C⁻¹ ≤ ‖m x‖)
    (hmc' : ∀ x, C⁻¹ ≤ ‖m' x‖) (h1 : ∀ x, |f x - f' x| ≤ h₁) (h2 : ∀ x, ‖m x - m' x‖ ≤ h₂)
    (hB : ∀ x, ‖g x‖ ≤ B) :
    ‖badComponent π m f g - badComponent π m' f' g‖ ≤ (C * h₁ + C ^ 3 * h₂) * B := by
  rw [badComponent, badComponent, ← integral_sub (integrable_weight_mul hf hm hmc hg hB)
    (integrable_weight_mul hf' hm' hmc' hg hB)]
  have h3 := norm_integral_le_of_norm_le_const (μ := π)
    (f := fun x ↦ ((f x / ‖m x‖ : ℝ) : ℂ) * g x - ((f' x / ‖m' x‖ : ℝ) : ℂ) * g x)
    (C := (C * h₁ + C ^ 3 * h₂) * B) (.of_forall fun x ↦ ?_)
  · rwa [probReal_univ, mul_one] at h3
  · rw [← sub_mul, ← ofReal_sub]
    refine norm_mul_le_of_le ?_ (hB x)
    rw [norm_real, Real.norm_eq_abs]
    exact (weight_sub_le hf.one_le (hf'.pos_and_norm_le x).1.le (hf'.le x) (hmc x) (hmc' x) le_rfl
      (h1 x) (h2 x)).1

omit [IsProbabilityMeasure π] in
/-- The component of a real function is real. -/
@[blueprint "lem:bad-component-real"
  (title := /-- The component of a real function -/)
  (statement := /-- If $g$ is real, then the component of $g$, \cref{def:qve-bad-component}, is real. -/)
  (proof := /-- The weight is real. -/)
  (latexEnv := "lemma")]
private theorem im_badComponent_eq_zero {m g : X → ℂ} {f : X → ℝ} (h : ∀ x, (g x).im = 0) :
    (badComponent π m f g).im = 0 := by
  have e : badComponent π m f g = ((∫ x, f x / ‖m x‖ * (g x).re ∂π : ℝ) : ℂ) := by
    rw [badComponent, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have : g x = ((g x).re : ℂ) := Complex.ext rfl (by simpa using h x)
    simp only
    rw [this]; push_cast; simp
  rw [e, ofReal_im]

omit [IsProbabilityMeasure π] in
/-- The component of the increment between two points at which the solution is real. -/
@[blueprint "lem:shape-component-real"
  (title := /-- The component between two points where the solution is real -/)
  (statement := /-- If the extended solution, \cref{def:qve-extended-solution}, is real at the real points $e$ and $q=e+w$, then the component $\Theta(w)$ with base point $e$, \cref{def:shape-component}, is real. -/)
  (proof := /-- This is \cref{lem:bad-component-real}. -/)
  (latexEnv := "lemma")]
private theorem im_shapeComponent_eq_zero [SFinite π] {e q w : ℝ}
    (he : ∀ x, (extendedSolution (profileKernel π S) a e x).im = 0)
    (hq : ∀ x, (extendedSolution (profileKernel π S) a q x).im = 0) (hw : e + w = q) :
    (shapeComponent π S a e w).im = 0 := by
  refine im_badComponent_eq_zero fun x ↦ ?_
  rw [Pi.sub_apply, sub_im, ← ofReal_add, hw, hq, he, sub_zero]

/-- The solution is real on a closed gap. -/
@[blueprint "lem:solution-real-on-gap"
  (title := /-- The solution is real on a gap -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. If $s<t$ and $(s,t)$ does not meet the support of the density of states, \cref{def:density-of-states}, then the extended solution, \cref{def:qve-extended-solution}, is real on $[s,t]$ for every $x$. -/)
  (proof := /-- On $(s,t)$ the average of $\operatorname{Im}\hat m$ is zero by \cref{prop:density-of-states-support}. It is continuous by \cref{thm:qve-extended-holder,lem:qve-average-holder}, so it is zero on $[s,t]$. The average is nonnegative by \cref{thm:qve-extended-solves}. By \cref{lem:solution-real-of-average} the solution is real for every $x$. -/)
  (latexEnv := "lemma")]
private theorem im_extendedSolution_eq_zero_of_mem_Icc
    (hQ : HasBoundedSolution π S a M A ρ L Φ) {s t : ℝ} (hst : s < t)
    (hgap : ∀ r ∈ Ioo s t, r ∉ (densityOfStates (profileKernel π S) a π).support) {r : ℝ}
    (hr : r ∈ Icc s t) : ∫ x, (extendedSolution (profileKernel π S) a r x).im ∂π = 0 ∧
      ∀ x, (extendedSolution (profileKernel π S) a r x).im = 0 := by
  have hm (q : ℝ) := isBoundedSolution_extendedSolution hQ trivial (z := q) (by simp)
  obtain ⟨H, hH⟩ := exists_forall_holderOnWith_extendedSolution M A Φ ρ L
  have hc : Continuous fun r : ℝ ↦ ∫ x, (extendedSolution (profileKernel π S) a r x).im ∂π :=
    ((holderOnWith_integral_im_extendedSolution hQ (hH hQ)).continuousOn
      (by norm_num)).comp_continuous continuous_ofReal fun t ↦ by simp
  have h0 : ∫ x, (extendedSolution (profileKernel π S) a r x).im ∂π = 0 := by
    rw [← closure_Ioo hst.ne] at hr
    refine closure_minimal (fun q hq ↦ ?_) (isClosed_eq hc continuous_const) hr
    have h1 := hgap q hq
    rw [support_densityOfStates_eq_closure hQ] at h1
    exact le_antisymm (not_lt.1 fun h2 ↦ h1 (subset_closure h2)) (integral_nonneg fun x ↦
      (hm q).im_nonneg x)
  exact ⟨h0, im_extendedSolution_eq_zero hQ h0⟩

/-- Comparison of the coefficient `c` and of the components at the two ends of an interval. -/
@[blueprint "lem:gap-components-compare"
  (title := /-- The components at two points -/)
  (statement := /-- Let $s\le t$, $d=t-s$, and let $f,f'$ be Perron functions with constant $C_1$, \cref{def:perron-function}, with $|f-f'|\le C_2d^{1/3}$. Let the extended solution, \cref{def:qve-extended-solution}, be a solution bounded by $\Phi$, \cref{def:qve-bounded-solution}, Hölder continuous with exponent $\frac13$ and constant $H$ in the closed half-plane, and at least $C_1^{-1}$ in modulus at $s$ and at $t$. Then the weights $|\hat m(t)|f'$ and $|\hat m(s)|f$ and hence their integrals differ by at most $(|\Phi|C_2+C_1H)d^{1/3}$. For $s\le q\le t$ let $\Theta_s,\Theta_t$ be the components, \cref{def:qve-bad-component}, with the weights at $s$ and $t$. Then $|\Theta_s(\hat m(q)-\hat m(s))-\Theta_t(\hat m(q)-\hat m(t))+\Theta_t(\hat m(s)-\hat m(t))|\le(C_1C_2+C_1^3H)Hd^{2/3}$. -/)
  (proof := /-- The first bound is \cref{lem:perron-weight-perturbation}. By \cref{lem:bad-component-sub} the second expression is the difference of the two components of $\hat m(q)-\hat m(s)$, which is at most $Hd^{1/3}$. Use \cref{lem:bad-component-weight-perturbation}. -/)
  (latexEnv := "lemma")]
private theorem abs_sub_le_and_norm_badComponent_le {f f' : X → ℝ} {k k' : X → X → ℝ}
    {s t C₁ C₂ : ℝ} {H : ℝ≥0}
    (hm : ∀ z : ℂ, 0 ≤ z.im → IsBoundedSolution (profileKernel π S) a Φ z
      (extendedSolution (profileKernel π S) a z))
    (hH : ∀ x, HolderOnWith H 3⁻¹ (fun z ↦ extendedSolution (profileKernel π S) a z x)
      {z | 0 ≤ z.im}) (hst : s ≤ t)
    (hf : IsPerronFunction π k f C₁) (hf' : IsPerronFunction π k' f' C₁)
    (hs : ∀ x, C₁⁻¹ ≤ ‖extendedSolution (profileKernel π S) a s x‖)
    (ht : ∀ x, C₁⁻¹ ≤ ‖extendedSolution (profileKernel π S) a t x‖)
    (h1 : ∀ x, |f x - f' x| ≤ C₂ * (t - s) ^ (3⁻¹ : ℝ)) :
    (∀ x, |‖extendedSolution (profileKernel π S) a t x‖ * f' x -
        ‖extendedSolution (profileKernel π S) a s x‖ * f x| ≤
      (|Φ| * C₂ + C₁ * H) * (t - s) ^ (3⁻¹ : ℝ)) ∧
    |(∫ x, ‖extendedSolution (profileKernel π S) a t x‖ * f' x ∂π) -
        ∫ x, ‖extendedSolution (profileKernel π S) a s x‖ * f x ∂π| ≤
      (|Φ| * C₂ + C₁ * H) * (t - s) ^ (3⁻¹ : ℝ) ∧
    ∀ q ∈ Icc s t, ‖badComponent π (extendedSolution (profileKernel π S) a s) f
        (extendedSolution (profileKernel π S) a q - extendedSolution (profileKernel π S) a s) -
      (badComponent π (extendedSolution (profileKernel π S) a t) f'
        (extendedSolution (profileKernel π S) a q - extendedSolution (profileKernel π S) a t) -
      badComponent π (extendedSolution (profileKernel π S) a t) f'
        (extendedSolution (profileKernel π S) a s - extendedSolution (profileKernel π S) a t))‖ ≤
      (C₁ * C₂ + C₁ ^ 3 * H) * H * ((t - s) ^ (3⁻¹ : ℝ)) ^ 2 := by
  set r := (t - s) ^ (3⁻¹ : ℝ)
  have hr : 0 ≤ r := Real.rpow_nonneg (by linarith) _
  have hC₁ := hf.one_le
  have hmr (q : ℝ) := hm q (by simp)
  have hdist {p q : ℝ} (hpq : |p - q| ≤ t - s) (x) : ‖extendedSolution (profileKernel π S) a p x -
      extendedSolution (profileKernel π S) a q x‖ ≤ H * r := by
    have := (hH x).dist_le (x := (p : ℂ)) (y := (q : ℂ)) (by simp) (by simp)
    rw [dist_eq_norm, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hpq (by norm_num)) H.coe_nonneg)
  have hP {q : ℝ} (x) : ‖extendedSolution (profileKernel π S) a q x‖ ≤ |Φ| :=
    ((hmr q).norm_le x).trans (le_abs_self _)
  have hts : |t - s| ≤ t - s := (abs_of_nonneg (by linarith)).le
  have hw (x : X) : |‖extendedSolution (profileKernel π S) a t x‖ * f' x -
      ‖extendedSolution (profileKernel π S) a s x‖ * f x| ≤ (|Φ| * C₂ + C₁ * H) * r := by
    refine (weight_sub_le hC₁ (hf.pos_and_norm_le x).1.le (hf.le x) (ht x) (hs x) (hP x)
      (h₁ := C₂ * r) ?_ (hdist hts x)).2.trans_eq (by ring)
    rw [abs_sub_comm]; exact h1 x
  refine ⟨hw, ?_, ?_⟩
  · have hi {g : X → ℝ} {k : X → X → ℝ} (hg : IsPerronFunction π k g C₁) (q : ℝ) :
        Integrable (fun x ↦ ‖extendedSolution (profileKernel π S) a q x‖ * g x) π :=
      .of_bound ((hmr q).measurable.norm.mul hg.measurable).aestronglyMeasurable (|Φ| * C₁)
        (.of_forall fun x ↦ norm_mul_le_of_le ((norm_norm _).trans_le (hP x))
          ((Real.norm_of_nonneg (hg.pos_and_norm_le x).1.le).trans_le (hg.le x)))
    rw [← integral_sub (hi hf' t) (hi hf s), ← Real.norm_eq_abs]
    have h3 := norm_integral_le_of_norm_le_const (μ := π)
      (f := fun x ↦ ‖extendedSolution (profileKernel π S) a t x‖ * f' x -
        ‖extendedSolution (profileKernel π S) a s x‖ * f x)
      (C := (|Φ| * C₂ + C₁ * H) * r) (.of_forall fun x ↦ ?_)
    · rwa [probReal_univ, mul_one] at h3
    · rw [Real.norm_eq_abs]; exact hw x
  · intro q hq
    have hB (q : ℝ) (x) : ‖(extendedSolution (profileKernel π S) a q -
        extendedSolution (profileKernel π S) a t) x‖ ≤ |Φ| + |Φ| :=
      norm_sub_le_of_le (hP x) (hP x)
    rw [← badComponent_sub hf' (hmr t).measurable ht
      ((hmr q).measurable.sub (hmr t).measurable) ((hmr s).measurable.sub (hmr t).measurable)
      ⟨_, hB q⟩ ⟨_, hB s⟩, sub_sub_sub_cancel_right]
    refine (norm_badComponent_sub_le hf hf' (hmr s).measurable (hmr t).measurable
      ((hmr q).measurable.sub (hmr s).measurable) hs ht h1
      (h₂ := H * r) (fun x ↦ hdist (by rwa [abs_sub_comm]) x)
      (B := H * r) fun x ↦ hdist (p := q) (q := s) ?_ x).trans_eq (by ring)
    rw [abs_of_nonneg (by linarith [hq.1])]
    linarith [hq.2]

/-! ### The length of the gap -/

/-- **The length of a short gap to leading order.** Let `s < t` be points of the support of the density of
states at distance at most `δ` such that `(s, t)` does not meet the support. Let `e` be one of the two
ends, and let `σ`, `τ`, `c` be the coefficients of the cubic equation at `e`. Then `τ` is bounded below, and
the gap `4 |σ|³ / (27 τ² c)` of the model cubic differs from `t - s` by at most a multiple of
`(t - s)^(4/3)`. The same increment `θ` gives `θ² |σ| ≈ 3 c (t - s)` at both ends. -/
@[blueprint "thm:gap-length-asymptotics"
  (title := /-- The length of a short gap to leading order -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there are $\delta>0$ and $D\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $s<t\le s+\delta$ be points of the support of the density of states, \cref{def:density-of-states}, such that $(s,t)$ does not meet the support. Let $e\in\{s,t\}$, let $f$ be the Perron function at $e$, \cref{def:saturated-perron}, $\sigma=\sigma(e)$ from \cref{def:shape-sigma}, $\tau=\psi-\sigma^2$ with $\psi$ of \cref{def:qve-cubic-psi} for $\hat m(e)$ and $f$, and $c=\int|\hat m(e)|f\,d\pi$. Then $\tau\ge D^{-1}$, and the gap $\hat\Delta=\frac{4|\sigma|^3}{27\tau^2c}$ of the model cubic, \cref{def:model-gap}, satisfies $|\hat\Delta-(t-s)|\le D(t-s)^{4/3}$. There is a common $\theta$ with $|\theta^2|\sigma|-3c(t-s)|\le D(t-s)^{4/3}$ at both ends. The weights $|\hat m|f$ differ pointwise by at most $D(t-s)^{1/3}$. -/)
  (proof := /-- The ends lie in a bounded interval, \cref{lem:density-of-states-support-interval}, and the solution is real on $[s,t]$, \cref{lem:solution-real-on-gap}. By \cref{thm:solution-cubic-branch} the components at the two ends, \cref{def:shape-component}, are cubic branches with $\alpha=0$, and they are real on the gap, \cref{lem:bad-component-real,lem:shape-component-real}. Let $r=(t-s)^{1/3}$. By \cref{thm:gap-length} $\sigma(s)<0<\sigma(t)$ and both are $O(r)$. By \cref{prop:saturated-perron-uniform,thm:saturated-holder,thm:qve-extended-holder,thm:qve-extended-solves,lem:gap-components-compare} the coefficients $c$ differ by $O(r)$ and the components differ by a constant up to $O(r^2)$. Use $r^3=t-s$ from \cref{lem:cube-root-pow}, then apply \cref{lem:gap-two-branches,lem:model-gap-division}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_modelGap_sub_le (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ s t : ℝ, s < t → t - s ≤ δ → s ∈ (densityOfStates (profileKernel π S) a π).support →
        t ∈ (densityOfStates (profileKernel π S) a π).support →
        (∀ r ∈ Ioo s t, r ∉ (densityOfStates (profileKernel π S) a π).support) →
        let w := fun (e : ℝ) x ↦ ‖extendedSolution (profileKernel π S) a e x‖ *
          saturatedPerron π S a e x
        (∀ x, |w t x - w s x| ≤ D * (t - s) ^ (3⁻¹ : ℝ)) ∧
        ∃ θ : ℝ, ∀ e : ℝ, e = s ∨ e = t →
          let σ := shapeSigma π S a e
          let τ := cubicPsi π S (extendedSolution (profileKernel π S) a e)
            (saturatedPerron π S a e) - σ ^ 2
          let c := ∫ x, w e x ∂π
          D⁻¹ ≤ τ ∧ |modelGap σ τ c - (t - s)| ≤ D * (t - s) ^ (4 / 3 : ℝ) ∧
            |θ ^ 2 * |σ| - 3 * c * (t - s)| ≤ D * (t - s) ^ (4 / 3 : ℝ) := by
  set R := |A| + 2 * √M
  obtain ⟨ε, δ₁, C, hε, hδ₁, hC, hbr⟩ :=
    exists_forall_isBranch_shapeComponent.{u} M A Φ R ρ L
  obtain ⟨δ₂, D₂, hδ₂, hD₂, hlen⟩ := exists_forall_gap_length_comparable.{u} M A Φ ρ L
  obtain ⟨C₁, hC₁, hpf⟩ := exists_forall_isPerronFunction_saturatedPerron.{u} M A Φ R ρ L
  obtain ⟨C₂, hC₂, hsat⟩ := exists_forall_abs_saturated_sub_le.{u} M A Φ R ρ L
  obtain ⟨H, hH⟩ := exists_forall_holderOnWith_extendedSolution.{u} M A Φ ρ L
  have ha₁ : 0 ≤ |Φ| * C₂ + C₁ * H := by positivity
  have ha₂ : 0 ≤ (C₁ * C₂ + C₁ ^ 3 * H) * H := by positivity
  obtain ⟨K, hK, hK₁, hK₂, hK₃⟩ : ∃ K : ℝ, 0 ≤ K ∧ D₂ ≤ K ∧ |Φ| * C₂ + C₁ * H ≤ K ∧
      (C₁ * C₂ + C₁ ^ 3 * H) * H ≤ K :=
    ⟨D₂ + (|Φ| * C₂ + C₁ * H) + (C₁ * C₂ + C₁ ^ 3 * H) * H, by and_intros <;> linarith⟩
  obtain ⟨s₀, D, hs₀, hD, hmain⟩ := exists_forall_two_branches (H := K) hC hK
  have hDK : D + K ≤ 2 * C + C ^ 3 * (D + K) := by
    linarith [le_mul_of_one_le_left (add_nonneg hD hK) (one_le_pow₀ hC (n := 3))]
  refine ⟨min (min δ₁ δ₂) (s₀ ^ 3), 2 * C + C ^ 3 * (D + K), by positivity, by linarith, ?_⟩
  intro X _ π _ S a hQ s t hst hδ hs ht hgap
  have hd : 0 < t - s := sub_pos.2 hst
  have hsub := support_densityOfStates_subset hQ.isProfile hQ.measurable hQ.abs_le
  have hRs : ‖(s : ℂ)‖ ≤ R := (norm_real s).trans_le (abs_le.2 (hsub hs))
  have hRt : ‖(t : ℂ)‖ ≤ R := (norm_real t).trans_le (abs_le.2 (hsub ht))
  have hV {q : ℝ} (hq : q ∈ Icc s t) :=
    im_extendedSolution_eq_zero_of_mem_Icc hQ hst hgap hq
  have hsI := left_mem_Icc.2 hst.le
  have htI := right_mem_Icc.2 hst.le
  obtain ⟨hσs, hσt, -, -, hσ⟩ := hlen hQ s t hst
    (hδ.trans ((min_le_left _ _).trans (min_le_right _ _))) hs ht (hV hsI).1 (hV htI).1
  have bs := (hbr hQ s ((norm_real s).ge.trans hRs) hs ((hV hsI).1.trans_le hε.le)).1
  have bt := (hbr hQ t ((norm_real t).ge.trans hRt) ht ((hV htI).1.trans_le hε.le)).1
  rw [cubicAlpha, im_badComponent_eq_zero (hV hsI).2] at bs
  rw [cubicAlpha, im_badComponent_eq_zero (hV htI).2] at bt
  obtain ⟨hcs, hfs⟩ := hpf hQ s trivial (by simp) hRs
  obtain ⟨hct, hft⟩ := hpf hQ t trivial (by simp) hRt
  have hf := (hsat hQ s t trivial trivial (by simp) (by simp) hRs hRt).2.1
  rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_pos hd] at hf
  obtain ⟨hw, hc, hrel⟩ := abs_sub_le_and_norm_badComponent_le
    (fun z ↦ isBoundedSolution_extendedSolution (z := z) hQ trivial)
    (H := H) (by simpa using hH hQ) hst.le hfs hft hcs hct hf
  set r := (t - s) ^ (3⁻¹ : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hd _
  have hr3 : r ^ 3 = t - s := rpow_inv_three_pow hd.le
  have hq {u : ℝ} (hu : u ∈ Icc 0 (r ^ 3)) : t - u ∈ Icc s t := by
    rw [hr3] at hu; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hle {x B : ℝ} (hx : x ≤ B * r) (hB : B ≤ K) : x ≤ K * r := hx.trans (by gcongr)
  obtain ⟨θ, ⟨hτt, hτs⟩, ht', hs'⟩ := hmain bt bs hr
    (le_of_pow_le_pow_left₀ three_ne_zero hs₀.le (hr3.trans_le (hδ.trans (min_le_right _ _))))
    (hr3.trans_le (hδ.trans ((min_le_left _ _).trans (min_le_left _ _))))
    (hle (by linarith [abs_nonneg (shapeSigma π S a s)]) hK₁)
    (hle (by linarith [abs_nonneg (shapeSigma π S a t)]) hK₁) (hle hc hK₂)
    (fun u hu ↦ ⟨im_shapeComponent_eq_zero (hV htI).2 (hV (hq hu)).2 (by ring),
      im_shapeComponent_eq_zero (hV hsI).2 (hV (q := s + u) (by
        rw [hr3] at hu; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)).2 rfl⟩) fun u hu ↦ by
      have h1 := hrel (t - u) (hq hu)
      simp only [shapeComponent]
      rw [show ((s : ℂ) + (r ^ 3 - u : ℝ)) = (t - u : ℝ) by rw [hr3]; push_cast; ring,
        show ((t : ℂ) + (-u : ℝ)) = (t - u : ℝ) by push_cast; ring,
        show ((t : ℂ) + (-r ^ 3 : ℝ)) = s by rw [hr3]; push_cast; ring]
      exact h1.trans (by gcongr)
  refine ⟨fun x ↦ (hle (hw x) hK₂).trans (by gcongr; linarith), θ, ?_⟩
  rintro e (rfl | rfl)
  · exact le_and_abs_modelGap_sub_le hC hD hK hd rfl hτs bs.inv_le_c (by rwa [abs_of_neg hσs])
  · exact le_and_abs_modelGap_sub_le hC hD hK hd rfl hτt bt.inv_le_c (by rwa [abs_of_pos hσt])

end QVE

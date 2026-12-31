/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.Branch
public import ProbLib.Analysis.Cubic.ModelRoot

import Architect
import ProbLib.Analysis.Cubic.ConeBranch
import ProbLib.Analysis.Cubic.CubeRoot

/-!
# The shape of a branch of the cubic equation near a small minimum

Let `Θ` be a branch of the perturbed cubic equation with a small base value `α ≥ 0` and
`|σ| ≤ P α²`. On the real axis the imaginary part of `Θ` is a constant multiple of
`CubicEquation.scaledShapeMin`. With `R = ‖Θ‖ + α`, the error is bounded by a constant times
`‖Θ‖ R`. The comparison `‖Θ‖ R² ≍ |ω|` gives a bound of order `|ω| / R` when `R > 0`.

## Main statements

* `CubicEquation.IsBranch.exists_forall_minimum_increment` bounds the error even for `|ω| ≤ α³`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Proposition 9.3.
-/

public section

open Complex

namespace CubicEquation

/-! ### Growth of the scaled shape -/

/-- The scaled shape grows at most as the cube root, uniformly down to the cusp. -/
-- leanbrowse: supporting = growth of the minimum shape
@[blueprint "lem:scaled-minimum-upper"
  (title := /-- Upper bound for the scaled minimum shape -/)
  (statement := /-- For $r\ge0$ and real $\omega$, $\Psi_r(\omega)\le|\omega|^{1/3}$ with \cref{def:scaled-shape-min}. -/)
  (proof := /-- For $r>0$ rescale \cref{lem:shape-min-upper} and take cubes by \cref{lem:cubic-real-cbrt}. At the cusp the coefficient is $2^{-2/3}\le1$. -/)
  (latexEnv := "lemma")]
theorem scaledShapeMin_le {r : ℝ} (hr : 0 ≤ r) (ω : ℝ) :
    scaledShapeMin r ω ≤ |ω| ^ (1 / 3 : ℝ) := by
  rw [scaledShapeMin]
  split_ifs with h
  · exact mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num))
  refine (mul_le_mul_of_nonneg_left ((shapeMin_le _).trans (min_le_right _ _)) hr).trans ?_
  apply le_of_pow_le_pow_left₀ three_ne_zero (by positivity)
  rw [mul_pow, rpow_third_pow (abs_nonneg _), rpow_third_pow (abs_nonneg _), abs_div,
    abs_of_nonneg (pow_nonneg hr 3), mul_div_cancel₀ _ (pow_ne_zero 3 h)]

/-- A lower bound for the scaled minimum shape, including the cusp and zero displacement. -/
-- leanbrowse: supporting = growth of the minimum shape
@[blueprint "lem:scaled-minimum-quadratic"
  (title := /-- Quadratic growth of the scaled minimum shape -/)
  (statement := /-- If $0\le r\le R$ and $|\omega|\le R^3$, then $|\omega|^2\le675\,\Psi_r(\omega)R^5$ for the function of \cref{def:scaled-shape-min}. -/)
  (proof := /-- For $r>0$ rescale \cref{lem:shape-min-lower} by $r$. Its two alternatives give the bound with $r$ and $|\omega|^{1/3}$ in place of $R$, respectively. At $r=0$ use \cref{lem:scaled-shape-min-lower}. Take cubes by \cref{lem:cubic-real-cbrt}. -/)
  (latexEnv := "lemma")]
theorem sq_le_scaledShapeMin_mul_pow {r R ω : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (hω : |ω| ≤ R ^ 3) : |ω| ^ 2 ≤ 675 * scaledShapeMin r ω * R ^ 5 := by
  have hR := hr.trans hrR
  have hroot : |ω| ^ (1 / 3 : ℝ) ≤ R := by
    apply le_of_pow_le_pow_left₀ three_ne_zero hR
    rwa [rpow_third_pow (abs_nonneg _)]
  suffices |ω| ^ 2 ≤ 675 * scaledShapeMin r ω * r ^ 5 ∨
      |ω| ^ (1 / 3 : ℝ) ≤ 675 * scaledShapeMin r ω by
    have hΨ := (scaledShapeMin_nonneg_and_le hr ω).1
    rcases this with h | h
    · exact h.trans (by gcongr)
    calc |ω| ^ 2 = |ω| ^ (1 / 3 : ℝ) * (|ω| ^ (1 / 3 : ℝ)) ^ 5 := by
            rw [← pow_succ', show 5 + 1 = 3 * 2 by rfl, pow_mul, rpow_third_pow (abs_nonneg _)]
      _ ≤ _ := by gcongr
  rcases hr.eq_or_lt with rfl | hr
  · exact .inr (by simpa using (scaledShapeMin_nonneg_and_le le_rfl ω).2)
  rw [scaledShapeMin, ite_eq_right hr.ne']
  rcases min_le_iff.mp (le_shapeMin (ω / r ^ 3)) with h | h
  · left
    rw [sq_abs]
    calc ω ^ 2 = (ω / r ^ 3) ^ 2 * r ^ 6 := by field_simp
      _ ≤ 675 * shapeMin (ω / r ^ 3) * r ^ 6 := by gcongr
      _ = _ := by ring
  · right
    calc |ω| ^ (1 / 3 : ℝ) = r * |ω / r ^ 3| ^ (1 / 3 : ℝ) := by
            have he : (r ^ 3) ^ (1 / 3 : ℝ) = r := by
              simpa only [one_div, Nat.cast_ofNat] using
                Real.pow_rpow_inv_natCast hr.le three_ne_zero
            rw [abs_div, abs_of_pos (show 0 < r ^ 3 by positivity),
              Real.div_rpow (abs_nonneg _) (by positivity), he, mul_div_cancel₀ _ hr.ne']
      _ ≤ r * (675 * shapeMin (ω / r ^ 3)) := by gcongr
      _ = _ := by ring

namespace IsBranch

/-! ### Comparison with the model cubic -/

variable {Θ : ℂ → ℂ} {α σ τ c δ C : ℝ}

/-- The amplitude of the model at a minimum is bounded from both sides. -/
@[blueprint "lem:minimum-amplitude"
  (title := /-- The amplitude at a minimum -/)
  (statement := /-- Let $C\ge1$, $C^{-1}/2\le\tau\le C$, $C^{-1}\le c\le C$ and $k=\bigl(\frac{3\sqrt3}2\frac c\tau\bigr)^{1/3}$. Then $C^{-2}\le k\le6C^2$. -/)
  (proof := /-- $k^3\ge C^{-2}\ge C^{-6}$ and $k^3\le6C^2\le(6C^2)^3$, \cref{lem:cubic-real-cbrt}. -/)
  (latexEnv := "lemma")]
private theorem amplitude_bounds (hC : 1 ≤ C) (hτ : C⁻¹ / 2 ≤ τ) (hτC : τ ≤ C) (hc : C⁻¹ ≤ c)
    (hcC : c ≤ C) : (C ^ 2)⁻¹ ≤ (3 * √3 / 2 * (c / τ)) ^ (1 / 3 : ℝ) ∧
      (3 * √3 / 2 * (c / τ)) ^ (1 / 3 : ℝ) ≤ 6 * C ^ 2 := by
  have hC0 : 0 < C := by linarith
  have hτ0 : 0 < τ := (by positivity : 0 < C⁻¹ / 2).trans_le hτ
  have hc0 : 0 < c := (inv_pos.2 hC0).trans_le hc
  have h1 : 1 ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  have h2 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h3 : (C ^ 2)⁻¹ ≤ c / τ := by
    rw [le_div_iff₀ hτ0]
    calc (C ^ 2)⁻¹ * τ ≤ (C ^ 2)⁻¹ * C := by gcongr
      _ = C⁻¹ := by field_simp
      _ ≤ c := hc
  have h4 : c / τ ≤ 2 * C ^ 2 := by
    rw [div_le_iff₀ hτ0]
    calc c ≤ C := hcC
      _ = 2 * C ^ 2 * (C⁻¹ / 2) := by field_simp
      _ ≤ _ := by gcongr
  have h5 : 1 ≤ 6 * C ^ 2 := by nlinarith [one_le_pow₀ hC (n := 2)]
  have h6 : (C ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hC)
  have h7 : 0 ≤ c / τ := by positivity
  constructor
  · refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    rw [rpow_third_pow (by positivity)]
    calc (C ^ 2)⁻¹ ^ 3 ≤ (C ^ 2)⁻¹ := pow_le_of_le_one (by positivity) h6 three_ne_zero
      _ ≤ c / τ := h3
      _ ≤ _ := le_mul_of_one_le_left h7 (by linarith)
  · refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    rw [rpow_third_pow (by positivity)]
    calc 3 * √3 / 2 * (c / τ) ≤ 3 * (2 * C ^ 2) := by gcongr; linarith
      _ = 6 * C ^ 2 := by ring
      _ ≤ _ := le_self_pow₀ h5 three_ne_zero

/-- The model equation with its error at a point where `σ` is of the order of `α²`. -/
@[blueprint "lem:minimum-model-error"
  (title := /-- The model equation near a minimum -/)
  (statement := /-- Let $\Theta$ be a cubic branch with constant $C$, \cref{def:cubic-branch}, $p\ge1$ and $|\sigma|\le p\alpha^2$. Put $R=|\Theta(w)|+\alpha$ and $T=\Theta(w)+i\alpha$, and let $w$ lie in the half-disc with $2C^2(R+|w|)\le1$. Then $|w|\le12C^2p|\Theta|R^2$ and $|\tau T(T^2+\alpha^2)+cw|\le200C^5p^2|\Theta|R^3$. -/)
  (proof := /-- Since $R\le1$, $|\sigma|+R\le2pR$. Use \cref{prop:cubic-branch-error} and $|\sigma(T^2+\alpha^2)|\le2p\alpha^2|\Theta|R$. -/)
  (latexEnv := "lemma")]
private theorem norm_model_minimum_le (h : IsBranch Θ α σ τ c δ C) {p : ℝ} (hp : 1 ≤ p)
    (hσ : |σ| ≤ p * α ^ 2) {w : ℂ} (hw : 0 ≤ w.im) (hδ : ‖w‖ ≤ δ)
    (hs : 2 * C ^ 2 * (‖Θ w‖ + α + ‖w‖) ≤ 1) :
    ‖w‖ ≤ 12 * C ^ 2 * p * ‖Θ w‖ * (‖Θ w‖ + α) ^ 2 ∧
      ‖τ * (Θ w + I * α) * ((Θ w + I * α) ^ 2 + α ^ 2) + c * w‖ ≤
        200 * C ^ 5 * p ^ 2 * ‖Θ w‖ * (‖Θ w‖ + α) ^ 3 := by
  have hC := h.one_le
  have hα := h.alpha_nonneg
  have hC2 := one_le_pow₀ hC (n := 2)
  have hn := norm_nonneg (Θ w)
  have hw0 := norm_nonneg w
  obtain ⟨h1, e, he, h2⟩ := h.exists_norm_error_le hw hδ hs
  set R := ‖Θ w‖ + α with hR
  have hR0 : 0 ≤ R := by positivity
  have hR1 : R ≤ 1 := by nlinarith
  have hαR : α ≤ R := by linarith
  have hσR : |σ| + R ≤ 2 * p * R := by
    have : α ^ 2 ≤ R := by nlinarith
    nlinarith
  -- Keep the factor ‖Θ w‖ so that the error vanishes at w = 0.
  have hP : ‖Θ w‖ * R * (|σ| + R) ≤ 2 * p * ‖Θ w‖ * R ^ 2 := by
    calc _ ≤ ‖Θ w‖ * R * (2 * p * R) := by gcongr
      _ = _ := by ring
  have hw3 : ‖w‖ ≤ 12 * C ^ 2 * p * ‖Θ w‖ * R ^ 2 := by
    calc _ ≤ 6 * C ^ 2 * (2 * p * ‖Θ w‖ * R ^ 2) := h1.trans (by gcongr)
      _ = _ := by ring
  refine ⟨hw3, ?_⟩
  have hRw : R + ‖w‖ ≤ 13 * C ^ 2 * p * R := by
    have h3 : ‖Θ w‖ * R ^ 2 ≤ R := by
      simpa using mul_le_mul (show ‖Θ w‖ ≤ R by linarith) (pow_le_one₀ hR0 hR1 (n := 2))
        (sq_nonneg _) hR0
    have h4 : 1 ≤ C ^ 2 * p := one_le_mul_of_one_le_of_one_le hC2 hp
    nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ C ^ 2 * p by positivity)]
  have he2 : ‖e‖ ≤ 182 * C ^ 5 * p ^ 2 * ‖Θ w‖ * R ^ 3 := by
    calc _ ≤ 7 * C ^ 3 * (13 * C ^ 2 * p * R) * (2 * p * ‖Θ w‖ * R ^ 2) := h2.trans (by gcongr)
      _ = _ := by ring
  have h5 : ‖(Θ w + I * α) ^ 2 + α ^ 2‖ ≤ ‖Θ w‖ * (2 * R) := by
    have e1 : (Θ w + I * α) ^ 2 + α ^ 2 = Θ w * (Θ w + 2 * (I * α)) := by
      linear_combination (α : ℂ) ^ 2 * I_sq
    have e2 : ‖Θ w + 2 * (I * α)‖ ≤ 2 * R := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_I, norm_real, Real.norm_of_nonneg hα, RCLike.norm_ofNat]
      linarith
    rw [e1]
    exact norm_mul_le_of_le le_rfl e2
  have h6 : ‖(σ : ℂ) * ((Θ w + I * α) ^ 2 + α ^ 2)‖ ≤ 2 * p * ‖Θ w‖ * R ^ 3 := by
    calc _ ≤ p * R ^ 2 * (‖Θ w‖ * (2 * R)) := norm_mul_le_of_le
          (by rw [norm_real, Real.norm_eq_abs]; exact hσ.trans (by gcongr)) h5
      _ = _ := by ring
  have e3 : τ * (Θ w + I * α) * ((Θ w + I * α) ^ 2 + α ^ 2) + c * w =
      e - σ * ((Θ w + I * α) ^ 2 + α ^ 2) := by linear_combination he
  rw [e3]
  refine (norm_sub_le_of_le he2 h6).trans ?_
  have h7 : p ≤ C ^ 5 * p ^ 2 := by
    calc p ≤ p ^ 2 := le_self_pow₀ hp two_ne_zero
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC)
  have h8 := mul_le_mul_of_nonneg_right h7 (show 0 ≤ ‖Θ w‖ * R ^ 3 by positivity)
  have h9 : 0 ≤ C ^ 5 * p ^ 2 * ‖Θ w‖ * R ^ 3 := by positivity
  linarith

/-- At a small minimum the coefficient `τ` is bounded below. -/
@[blueprint "lem:minimum-tau-lower"
  (title := /-- The cubic coefficient at a minimum -/)
  (statement := /-- Let $\Theta$ be a cubic branch with constant $C$, \cref{def:cubic-branch}, $p\ge1$, $|\sigma|\le p\alpha^2$ and $\alpha\le\min\bigl(1,\frac1{4C^2p}\bigr)$. Then $\tau\ge\frac1{2C}$. -/)
  (proof := /-- $|\sigma|\le p\alpha\le\frac1{4C^2}<\frac1{2C}$. Use \cref{lem:cubic-branch-dichotomy}. -/)
  (latexEnv := "lemma")]
private theorem inv_le_tau_of_minimum (h : IsBranch Θ α σ τ c δ C) {p : ℝ} (hp : 1 ≤ p)
    (hσ : |σ| ≤ p * α ^ 2) (hα1 : α ≤ 1) (hαs : α ≤ (4 * C ^ 2 * p)⁻¹) : C⁻¹ / 2 ≤ τ := by
  have hC := h.one_le
  have hα := h.alpha_nonneg
  have hC0 : 0 < C := by linarith
  refine h.le_tau_or_le_abs_sigma.resolve_right (not_le.2 ?_)
  calc |σ| ≤ p * α := hσ.trans (by gcongr; nlinarith)
    _ ≤ p * (4 * C ^ 2 * p)⁻¹ := by gcongr
    _ = C⁻¹ * C⁻¹ / 4 := by field_simp
    _ < C⁻¹ / 2 := by
      have := inv_le_one_of_one_le₀ hC
      have := inv_pos.2 hC0
      nlinarith

/-- The shape of a cubic branch near a small minimum at one point in the cone. -/
@[blueprint "lem:minimum-pointwise"
  (title := /-- The shape at one point near a minimum -/)
  (statement := /-- Let $\Theta$ be a cubic branch with constant $C$, \cref{def:cubic-branch}, $p\ge1$, $|\sigma|\le p\alpha^2$ and $\tau\ge\frac1{2C}$. Let $\omega\in\mathbb R$, $|\omega|\le\delta$, $R=|\Theta(\omega)|+\alpha$, $2C^2(R+|\omega|)\le1$ and $R\le32(\alpha+\operatorname{Im}\Theta(\omega))$. With $k=\bigl(\frac{3\sqrt3}2\frac c\tau\bigr)^{1/3}$ and $\Psi=\Psi_{\alpha/k}(\omega)$, \cref{def:scaled-shape-min}, $R\le676C^3(\alpha+\Psi)$, $|\omega|\le12C^2p|\Theta|R^2$ and $|\operatorname{Im}\Theta(\omega)-k\Psi|\le500000C^6p^2|\Theta|R$. -/)
  (proof := /-- The number $k$ is bounded by \cref{lem:minimum-amplitude}. The first bound follows from $|\Theta(\omega)|\le C|\omega|^{1/3}$ and \cref{lem:scaled-shape-min-lower}. The others follow from \cref{lem:minimum-model-error,cor:model-comparison-scaled-minimum}. -/)
  (latexEnv := "lemma")]
private theorem minimum_pointwise (h : IsBranch Θ α σ τ c δ C) {p : ℝ} (hp : 1 ≤ p)
    (hσ : |σ| ≤ p * α ^ 2) (hτ : C⁻¹ / 2 ≤ τ) {ω k : ℝ} (hω : |ω| ≤ δ)
    (hk : k = (3 * √3 / 2 * (c / τ)) ^ (1 / 3 : ℝ))
    (hs : 2 * C ^ 2 * (‖Θ ω‖ + α + |ω|) ≤ 1) (hR : ‖Θ ω‖ + α ≤ 32 * (α + (Θ ω).im)) :
    ‖Θ ω‖ + α ≤ 676 * C ^ 3 * (α + scaledShapeMin (α / k) ω) ∧
      |ω| ≤ 12 * C ^ 2 * p * ‖Θ ω‖ * (‖Θ ω‖ + α) ^ 2 ∧
      |(Θ ω).im - k * scaledShapeMin (α / k) ω| ≤
        500000 * C ^ 6 * p ^ 2 * ‖Θ ω‖ * (‖Θ ω‖ + α) := by
  have hC := h.one_le
  have hα := h.alpha_nonneg
  have hC0 : 0 < C := by linarith
  have hC3 := one_le_pow₀ hC (n := 3)
  have hτ0 : 0 < τ := (by positivity : 0 < C⁻¹ / 2).trans_le hτ
  have hc0 : 0 < c := (inv_pos.2 hC0).trans_le h.inv_le_c
  have hk1 := (amplitude_bounds hC hτ ((le_abs_self τ).trans h.abs_tau_le) h.inv_le_c h.c_le).1
  rw [← hk] at hk1
  have hk0 : 0 < k := (by positivity : 0 < (C ^ 2)⁻¹).trans_le hk1
  have hn : ‖(ω : ℂ)‖ = |ω| := by rw [norm_real, Real.norm_eq_abs]
  rw [← hn] at hω hs ⊢
  have him : 0 ≤ (ω : ℂ).im := by simp
  obtain ⟨hw3, herr⟩ := norm_model_minimum_le h hp hσ him hω hs
  obtain ⟨hΨ0, hΨ⟩ := scaledShapeMin_nonneg_and_le (r := α / k) (by positivity) ω
  have hθ0 := norm_nonneg (Θ ω)
  have hR0 : 0 ≤ ‖Θ ω‖ + α := by positivity
  set Ψ := scaledShapeMin (α / k) ω
  set R := ‖Θ ω‖ + α
  refine ⟨?_, hw3, ?_⟩
  · have h1 := h.norm_le ω him hω
    rw [hn, show (3⁻¹ : ℝ) = 1 / 3 by norm_num] at h1
    have h2 : α / k ≤ C ^ 2 * α := by
      rw [div_le_iff₀ hk0]
      calc α = C ^ 2 * α * (C ^ 2)⁻¹ := by field_simp
        _ ≤ _ := by gcongr
    have h3 : ‖Θ ω‖ ≤ C ^ 3 * α + 675 * C * Ψ := by
      calc _ ≤ C * (C ^ 2 * α + 675 * Ψ) := h1.trans (by gcongr; linarith)
        _ = _ := by ring
    have h4 : C * Ψ ≤ C ^ 3 * Ψ := by gcongr; exact le_self_pow₀ hC three_ne_zero
    have h5 : α ≤ C ^ 3 * α := le_mul_of_one_le_left hα hC3
    have : 0 ≤ C ^ 3 * Ψ := by positivity
    linarith
  · rcases hR0.eq_or_lt with h0 | hpos
    · have hα0 : α = 0 := by linarith
      have hΘ0 : Θ ω = 0 := norm_eq_zero.1 (by linarith)
      have hω0 : ω = 0 := by
        rw [← h0] at hw3
        exact_mod_cast norm_le_zero_iff.1 (hw3.trans_eq (by ring))
      have : Ψ = 0 := by simp [Ψ, hα0, hω0, scaledShapeMin]
      rw [← h0, hΘ0, this]
      simp
    have hT : (1 / 32) * R ≤ (Θ ω + I * α).im := by
      simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
      linarith
    have h1 := abs_im_sub_scaledShapeMin_le (ε := 200 * C ^ 5 * p ^ 2 * ‖Θ ω‖) hα hτ0 hc0
      (by norm_num) hpos hT herr
    have e : (Θ ω + I * α).im - α = (Θ ω).im := by simp
    rw [e, ← hk] at h1
    refine h1.trans ?_
    calc 200 * C ^ 5 * p ^ 2 * ‖Θ ω‖ / ((1 / 32) ^ 2 * τ) * R
        ≤ 200 * C ^ 5 * p ^ 2 * ‖Θ ω‖ / ((1 / 32) ^ 2 * (C⁻¹ / 2)) * R := by gcongr
      _ = 409600 * (C ^ 6 * p ^ 2 * ‖Θ ω‖ * R) := by field_simp; ring
      _ ≤ 500000 * (C ^ 6 * p ^ 2 * ‖Θ ω‖ * R) := by gcongr; norm_num
      _ = _ := by ring

/-- In the cone, the two factors besides Θ give a lower bound even at a cusp. -/
@[blueprint "lem:minimum-branch-factor"
  (title := /-- Size of the increment in the cone -/)
  (statement := /-- For a branch as in \cref{def:cubic-branch}, let $R=|\Theta(w)|+\alpha$, $\tau\ge1/(2C)$, $R\le32(\alpha+\operatorname{Im}\Theta(w))$ and $R+|w|\le C^{-4}/10^5$ in the half-disc. Then $|\Theta(w)|R^2\le8192 C^2|w|$. -/)
  (proof := /-- Factor the cubic as $\Theta(\Theta+2i\alpha)(\sigma+\tau(\Theta+i\alpha))$. The imaginary parts of the last two factors are at least $R/32$ and $R/(64C)$. Absorb the term $C|\Theta|R^3$ using \cref{lem:cubic-branch-constants}. -/)
  (latexEnv := "lemma")]
private theorem norm_mul_sq_le_of_cone (h : IsBranch Θ α σ τ c δ C) {w : ℂ}
    (hw : 0 ≤ w.im) (hδ : ‖w‖ ≤ δ) (hτ : C⁻¹ / 2 ≤ τ)
    (hs : ‖Θ w‖ + α + ‖w‖ ≤ C⁻¹ ^ 4 / 10 ^ 5)
    (hcone : ‖Θ w‖ + α ≤ 32 * (α + (Θ w).im)) :
    ‖Θ w‖ * (‖Θ w‖ + α) ^ 2 ≤ 8192 * C ^ 2 * ‖w‖ := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hα := h.alpha_nonneg
  set θ := Θ w
  set R := ‖θ‖ + α
  have hR : 0 ≤ R := by positivity
  have hsmall := (pow_mul_le_of_le hC (by positivity) hs).1
  have hCR : C * R ≤ C⁻¹ / 4096 := by
    calc C * R ≤ C ^ 3 * (R + ‖w‖) := by
            gcongr
            · exact le_self_pow₀ hC three_ne_zero
            · exact le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ _ := by linarith [inv_pos.2 hC0]
  have hs1 : R + ‖w‖ ≤ 1 := hs.trans (by
    linarith [pow_le_one₀ (inv_nonneg.2 hC0.le) (inv_le_one_of_one_le₀ hC) (n := 4)])
  set T := θ + I * α
  -- The last two factors of the cubic have imaginary parts bounded below by the cone.
  have h₁ : R / 32 ≤ ‖θ + 2 * (I * α)‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _))
    simp
    linarith
  have h₂ : C⁻¹ / 2 * (R / 32) ≤ ‖σ + τ * T‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _))
    simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add,
      T, I_im, one_mul, mul_zero]
    gcongr <;> linarith [inv_pos.2 hC0]
  have he := h.equation w hw hδ
  have hf : T ^ 2 + α ^ 2 = θ * (θ + 2 * (I * α)) := by
    unfold T
    linear_combination (α : ℂ) ^ 2 * I_sq
  rw [hf] at he
  have hu := norm_sub_le_of_le he (norm_mul_le_of_le
    (show ‖(c : ℂ)‖ ≤ C by
      rw [norm_real, Real.norm_of_nonneg ((inv_pos.2 hC0).le.trans h.inv_le_c)]
      exact h.c_le) (le_refl ‖w‖))
  rw [add_sub_cancel_right, norm_mul, norm_mul] at hu
  have hl := (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (norm_nonneg θ)) h₂
    (by positivity) (by positivity)).trans hu
  -- The term C ‖θ‖ R³ costs at most half of the lower bound ‖θ‖ R² / (2048 C).
  apply le_of_mul_le_mul_left _ (inv_pos.2 hC0)
  rw [show C⁻¹ * (8192 * C ^ 2 * ‖w‖) = 8192 * C * ‖w‖ by field_simp]
  linear_combination 4096 * hl + 4096 * ‖θ‖ * R ^ 2 * hCR + 4096 * C * ‖w‖ * hs1

/-! ### Uniform estimates on the real axis -/

/-- The error at a minimum is of order `‖Θ‖ R`, with `R = ‖Θ‖ + α` and `‖Θ‖ R²` comparable
to `|ω|`. At a cusp `α = 0` this gives the two-thirds power, and at `ω = 0` the error vanishes. -/
@[blueprint "prop:cubic-minimum-increment"
  (title := /-- The error in the shape of a minimum -/)
  (statement := /-- For all $C,P$ there are $\delta_0>0$ and $K\ge1$ with the following property. Let $\Theta$ be a cubic branch with constant $C$ on the half-disc of radius $\delta$, \cref{def:cubic-branch}, $\alpha\le\delta_0$ and $|\sigma|\le P\alpha^2$. There is $k\in[K^{-1},K]$ such that for all real $\omega$ with $|\omega|\le\min(\delta,\delta_0)$, with $n=|\Theta(\omega)|$, $R=n+\alpha$ and $\Psi=\Psi_{\alpha/k}(\omega)$, \cref{def:scaled-shape-min}, $|\Theta(\omega)|+\alpha\le K(\alpha+\Psi)$, $R\le\min(1,32(\alpha+\operatorname{Im}\Theta))$, $nR^2\le K|\omega|$, $|\omega|\le KnR^2$ and $|\operatorname{Im}\Theta(\omega)-k\Psi|\le KnR$. -/)
  (proof := /-- For small $\alpha$, $\tau\ge\frac1{2C}$ by \cref{lem:minimum-tau-lower}. Let $k$ be the number of \cref{lem:minimum-amplitude}, which is bounded. By \cref{cor:cubic-cone-minimum}, $|\Theta(\omega)|+\alpha\le32(\alpha+\operatorname{Im}\Theta(\omega))$ for small $\omega$, and $|\Theta(\omega)|+\alpha+|\omega|$ is small by \cref{prop:cubic-cone,lem:cubic-branch-constants}. Use \cref{lem:minimum-pointwise,lem:minimum-branch-factor}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_minimum_increment (C P : ℝ) :
    ∃ δ₀ K : ℝ, 0 < δ₀ ∧ 1 ≤ K ∧
    ∀ {Θ : ℂ → ℂ} {α σ τ c δ : ℝ}, IsBranch Θ α σ τ c δ C → α ≤ δ₀ → |σ| ≤ P * α ^ 2 →
      ∃ k : ℝ, K⁻¹ ≤ k ∧ k ≤ K ∧ ∀ ω : ℝ, |ω| ≤ δ → |ω| ≤ δ₀ →
        ‖Θ ω‖ + α ≤ K * (α + scaledShapeMin (α / k) ω) ∧
        ‖Θ ω‖ + α ≤ 1 ∧ ‖Θ ω‖ + α ≤ 32 * (α + (Θ ω).im) ∧
        ‖Θ ω‖ * (‖Θ ω‖ + α) ^ 2 ≤ K * |ω| ∧ |ω| ≤ K * ‖Θ ω‖ * (‖Θ ω‖ + α) ^ 2 ∧
        |(Θ ω).im - k * scaledShapeMin (α / k) ω| ≤ K * ‖Θ ω‖ * (‖Θ ω‖ + α) := by
  rcases lt_or_ge C 1 with hC | hC
  · exact ⟨1, 1, one_pos, le_rfl, fun h ↦ absurd h.one_le (not_le.2 hC)⟩
  have hC0 : 0 < C := by linarith
  set p := 1 + |P|
  have hp : 1 ≤ p := by linarith [abs_nonneg P]
  obtain ⟨δ₁, hδ₁, hcone⟩ := exists_forall_cone_of_abs_sigma_le C p
  obtain ⟨δ₂, hδ₂, hsm⟩ := exists_forall_cone C
  set K := 676 * C ^ 3 + 12 * C ^ 2 * p + 500000 * C ^ 6 * p ^ 2 with hK
  have hC3 := one_le_pow₀ hC (n := 3)
  have hK1 : 676 * C ^ 3 ≤ K := by rw [hK]; have : 0 ≤ C ^ 6 * p ^ 2 := by positivity
                                   have : 0 ≤ C ^ 2 * p := by positivity
                                   linarith
  have hK2 : 12 * C ^ 2 * p ≤ K := by rw [hK]; have : 0 ≤ C ^ 6 * p ^ 2 := by positivity
                                      linarith
  have hK3 : 500000 * C ^ 6 * p ^ 2 ≤ K := by rw [hK]; have : 0 ≤ C ^ 2 * p := by positivity
                                              linarith
  have hC23 : C ^ 2 ≤ C ^ 3 := pow_le_pow_right₀ hC (by norm_num)
  refine ⟨min (min δ₁ δ₂) (min 1 (4 * C ^ 2 * p)⁻¹), K, by positivity, by linarith, ?_⟩
  intro Θ α σ τ c δ h hαδ hσ
  have hα := h.alpha_nonneg
  have hα1 : α ≤ 1 := hαδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαs : α ≤ (4 * C ^ 2 * p)⁻¹ := hαδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hσp : |σ| ≤ p * α ^ 2 := hσ.trans (by gcongr; linarith [le_abs_self P])
  have hτ := inv_le_tau_of_minimum h hp hσp hα1 hαs
  obtain ⟨hk1, hk2⟩ := amplitude_bounds hC hτ ((le_abs_self τ).trans h.abs_tau_le) h.inv_le_c h.c_le
  set k := (3 * √3 / 2 * (c / τ)) ^ (1 / 3 : ℝ)
  have hk0 : 0 < k := (by positivity : 0 < (C ^ 2)⁻¹).trans_le hk1
  refine ⟨k, (inv_anti₀ (by positivity) (by linarith)).trans hk1, by linarith, fun ω hω hω₀ ↦ ?_⟩
  have hn : ‖(ω : ℂ)‖ = |ω| := by rw [norm_real, Real.norm_eq_abs]
  have hω1 := hω₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hω2 := hω₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  rw [← hn] at hω hω1 hω2 ⊢
  have him : 0 ≤ (ω : ℂ).im := by simp
  have hαδ₁ := hαδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨c1, c2⟩ := hcone h hαδ₁ hσp ω him hω hω1
  have hsmall := (hsm h (hαδ.trans ((min_le_left _ _).trans (min_le_right _ _)))
    ω him hω hω2).1
  have hs := (pow_mul_le_of_le hC (by positivity) hsmall).2
  have hR1 : ‖Θ ω‖ + α ≤ 1 := by
    nlinarith [norm_nonneg (Θ ω), norm_nonneg (ω : ℂ), one_le_pow₀ hC (n := 2)]
  have hR : ‖Θ ω‖ + α ≤ 32 * (α + (Θ ω).im) := by
    have h1 := norm_le_abs_re_add_abs_im (Θ ω)
    have h2 : |(Θ ω).im| ≤ α + (α + (Θ ω).im) := by
      have := h.im_nonneg ω him hω
      rw [abs_le]
      constructor <;> linarith
    linarith
  have hΨ := (scaledShapeMin_nonneg_and_le (r := α / k) (by positivity) ω).1
  have hsize := h.norm_mul_sq_le_of_cone him hω hτ hsmall hR
  rw [hn] at hω hs hsize ⊢
  obtain ⟨g1, g2, g3⟩ := minimum_pointwise h hp hσp hτ hω rfl hs hR
  have hlarge : 8192 * C ^ 2 ≤ K := by
    have h26 : C ^ 2 ≤ C ^ 6 := pow_le_pow_right₀ hC (by norm_num)
    have := le_mul_of_one_le_right (pow_nonneg hC0.le 6) (one_le_pow₀ hp (n := 2))
    linarith
  exact ⟨g1.trans (by gcongr), hR1, hR, hsize.trans (by gcongr), g2.trans (by gcongr),
    g3.trans (by gcongr)⟩

end IsBranch

/-! ### Transfer to a real increment -/

/-- The error for an increment with leading term `c Im θ`, weighted to include `α = ω = 0`. -/
-- leanbrowse: supporting = transfer of the minimum shape
@[blueprint "lem:minimum-increment-transfer"
  (title := /-- Transfer of the sharp error at a minimum -/)
  (statement := /-- Let $K\ge1$, $B,\alpha\ge0$, $0\le c\le C$, $k\ge K^{-1}$, $n=|\theta|$, $R=n+\alpha\le1$, $s=\alpha/k+|\omega|^{1/3}$ and $\Psi=\Psi_{\alpha/k}(\omega)$ from \cref{def:scaled-shape-min}. Suppose $nR^2\le K|\omega|$, $|\omega|\le KnR^2$, $|\operatorname{Im}\theta-k\Psi|\le KnR$ and $|d-c\operatorname{Im}\theta|\le B(nR+|\omega|)$. Then $s\le2KR$ and $s|d-ck\Psi|\le 2K^2(B(1+K)+CK)|\omega|$. -/)
  (proof := /-- Take cube roots using \cref{lem:cubic-real-cbrt} to get $|\omega|^{1/3}\le KR$. The triangle inequality gives an error at most $(B(1+K)+CK)nR$. Multiply by $s$ and use $nR^2\le K|\omega|$. -/)
  (latexEnv := "lemma")]
theorem abs_sub_scaledShapeMin_mul_le {θ : ℂ} {α ω k c C B K d : ℝ} (hα : 0 ≤ α)
    (hK : 1 ≤ K) (hk : K⁻¹ ≤ k) (hc : 0 ≤ c) (hcC : c ≤ C) (hB : 0 ≤ B)
    (hR : ‖θ‖ + α ≤ 1) (hn : ‖θ‖ * (‖θ‖ + α) ^ 2 ≤ K * |ω|)
    (hw : |ω| ≤ K * ‖θ‖ * (‖θ‖ + α) ^ 2)
    (he : |θ.im - k * scaledShapeMin (α / k) ω| ≤ K * ‖θ‖ * (‖θ‖ + α))
    (hd : |d - c * θ.im| ≤ B * (α * ‖θ‖ + ‖θ‖ ^ 2 + |ω|)) :
    α / k + |ω| ^ (1 / 3 : ℝ) ≤ 2 * K * (‖θ‖ + α) ∧
    |d - c * k * scaledShapeMin (α / k) ω| * (α / k + |ω| ^ (1 / 3 : ℝ)) ≤
      2 * K ^ 2 * (B * (1 + K) + C * K) * |ω| := by
  have hK0 := zero_lt_one.trans_le hK
  have hk0 := (inv_pos.2 hK0).trans_le hk
  have hC := hc.trans hcC
  set R := ‖θ‖ + α
  have hR0 : 0 ≤ R := by positivity
  have hr : α / k ≤ K * R := by
    rw [div_le_iff₀ hk0]
    calc α ≤ R := le_add_of_nonneg_left (norm_nonneg _)
      _ = K * R * K⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  have ht : |ω| ^ (1 / 3 : ℝ) ≤ K * R := by
    apply le_of_pow_le_pow_left₀ three_ne_zero (by positivity)
    rw [rpow_third_pow (abs_nonneg _)]
    calc |ω| ≤ K ^ 3 * R * R ^ 2 := hw.trans (by
            gcongr
            · exact le_self_pow₀ hK three_ne_zero
            · exact le_add_of_nonneg_right hα)
      _ = _ := by ring
  have hs : α / k + |ω| ^ (1 / 3 : ℝ) ≤ 2 * K * R := by linarith
  have hω : |ω| ≤ K * ‖θ‖ * R :=
    hw.trans (by gcongr; exact pow_le_of_le_one hR0 hR two_ne_zero)
  set Ψ := scaledShapeMin (α / k) ω
  have hd' : |d - c * k * Ψ| ≤ (B * (1 + K) + C * K) * (‖θ‖ * R) := by
    rw [show d - c * k * Ψ = d - c * θ.im + c * (θ.im - k * Ψ) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hc]
    calc _ ≤ B * (α * ‖θ‖ + ‖θ‖ ^ 2 + K * ‖θ‖ * R) + C * (K * ‖θ‖ * R) :=
            add_le_add (hd.trans (by gcongr)) (mul_le_mul hcC he (abs_nonneg _) hC)
      _ = _ := by unfold R; ring
  refine ⟨hs, (mul_le_mul hd' hs (by positivity) (by positivity)).trans ?_⟩
  calc _ = 2 * K * (B * (1 + K) + C * K) * (‖θ‖ * R ^ 2) := by ring
    _ ≤ 2 * K * (B * (1 + K) + C * K) * (K * |ω|) := by gcongr
    _ = _ := by ring

/-- Away from zero a cube root bound on the increment suffices for the weighted estimate. -/
-- leanbrowse: supporting = extension of the minimum shape
@[blueprint "lem:minimum-increment-far"
  (title := /-- The sharp error away from the base point -/)
  (statement := /-- Write $t=|\omega|^{1/3}$. If $0\le r\le q\le t$, $q>0$, $0\le h\le B$, $D\ge0$ and $|d|\le Dt$, then $|d-h\Psi_r(\omega)|(r+t)\le 2(D+B)|\omega|/q$ with \cref{def:scaled-shape-min}. -/)
  (proof := /-- Use $0\le\Psi_r\le t$ by \cref{lem:scaled-shape-min-lower,lem:scaled-minimum-upper}, $r+t\le2t$ and $qt^2\le t^3=|\omega|$ by \cref{lem:cubic-real-cbrt}. -/)
  (latexEnv := "lemma")]
theorem abs_sub_scaledShapeMin_mul_le_of_le {r q ω h B d D : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q)
    (hq : 0 < q) (ht : q ≤ |ω| ^ (1 / 3 : ℝ)) (hh : 0 ≤ h) (hhB : h ≤ B)
    (hD : 0 ≤ D) (hd : |d| ≤ D * |ω| ^ (1 / 3 : ℝ)) :
    |d - h * scaledShapeMin r ω| * (r + |ω| ^ (1 / 3 : ℝ)) ≤ 2 * (D + B) / q * |ω| := by
  set t := |ω| ^ (1 / 3 : ℝ)
  have ht0 := hq.le.trans ht
  have hB := hh.trans hhB
  have he : |d - h * scaledShapeMin r ω| ≤ (D + B) * t := by
    refine (abs_sub _ _).trans ?_
    rw [add_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg (scaledShapeMin_nonneg_and_le hr ω).1]
    exact add_le_add hd (mul_le_mul hhB (scaledShapeMin_le hr ω)
      (scaledShapeMin_nonneg_and_le hr ω).1 hB)
  calc _ ≤ (D + B) * t * (2 * t) := by gcongr; linarith
    _ = 2 * (D + B) / q * (q * t ^ 2) := by field_simp
    _ ≤ 2 * (D + B) / q * (t * t ^ 2) := by gcongr
    _ = _ := by rw [← pow_succ', rpow_third_pow (abs_nonneg _)]

/-- A weighted increment estimate implies the quadratic error used in the shape theorem. -/
-- leanbrowse: supporting = comparison of errors
@[blueprint "lem:minimum-increment-quadratic"
  (title := /-- Quadratic error from the weighted estimate -/)
  (statement := /-- Let $0\le r\le Dv$, $D\ge675$, $H\ge0$ and $d=0$ if $\omega=0$. If $|d-h\Psi_r(\omega)|(r+|\omega|^{1/3})\le H|\omega|$ with \cref{def:scaled-shape-min}, then $|d-h\Psi_r(\omega)|\le2HD^2(v^2+\Psi_r(\omega)^2)$. -/)
  (proof := /-- The shape vanishes at zero by \cref{lem:scaled-minimum-upper,lem:scaled-shape-min-lower}. Otherwise cancel $t=|\omega|^{1/3}$ using \cref{lem:cubic-real-cbrt} and bound $t\le r+675\Psi_r\le D(v+\Psi_r)$. -/)
  (latexEnv := "lemma")]
theorem abs_sub_scaledShapeMin_le_of_mul_le {r ω d h v D H : ℝ} (hr : 0 ≤ r) (hrv : r ≤ D * v)
    (hD : 675 ≤ D) (hH : 0 ≤ H) (hd : ω = 0 → d = 0)
    (he : |d - h * scaledShapeMin r ω| * (r + |ω| ^ (1 / 3 : ℝ)) ≤ H * |ω|) :
    |d - h * scaledShapeMin r ω| ≤ 2 * H * D ^ 2 * (v ^ 2 + scaledShapeMin r ω ^ 2) := by
  obtain ⟨hΨ, ht⟩ := scaledShapeMin_nonneg_and_le hr ω
  by_cases hw : ω = 0
  · have hz : scaledShapeMin r ω = 0 := le_antisymm
      ((scaledShapeMin_le hr ω).trans (by simp [hw])) hΨ
    rw [hd hw, hz, mul_zero, sub_zero, abs_zero]
    positivity
  set t := |ω| ^ (1 / 3 : ℝ)
  have ht0 : 0 < t := by positivity
  have htv : t ≤ D * (v + scaledShapeMin r ω) := by
    rw [mul_add]
    exact ht.trans (add_le_add hrv (by gcongr))
  calc _ ≤ H * t ^ 2 := by
          apply le_of_mul_le_mul_right _ ht0
          rw [mul_assoc, ← pow_succ, rpow_third_pow (abs_nonneg _)]
          exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hr) (abs_nonneg _)).trans he
    _ ≤ H * (D * (v + scaledShapeMin r ω)) ^ 2 := by gcongr
    _ ≤ H * (D ^ 2 * (2 * (v ^ 2 + scaledShapeMin r ω ^ 2))) := by
          rw [mul_pow]
          gcongr
          exact add_sq_le
    _ = _ := by ring

/-- A nonpositive increment with the minimum shape forces a fourth-power bound, also at zero. -/
-- leanbrowse: supporting = comparison with the minimum shape
@[blueprint "lem:minimum-nonpositive-increment"
  (title := /-- Distance to a point with nonpositive increment -/)
  (statement := /-- Let $K>0$, $h\ge K^{-1}$, $r\ge0$, $s=r+|\omega|^{1/3}$ and $d\le0$. If $s|d-h\Psi_r(\omega)|\le K|\omega|$ with \cref{def:scaled-shape-min}, then $|\omega|\le675K^2s^4$. -/)
  (proof := /-- By \cref{lem:scaled-shape-min-lower} the shape is nonnegative, so $s\Psi_r\le K^2|\omega|$. Use \cref{lem:scaled-minimum-quadratic,lem:cubic-real-cbrt} and cancel $|\omega|$ when it is positive. -/)
  (latexEnv := "lemma")]
theorem abs_le_pow_four_of_nonpos_increment {r ω d h K : ℝ} (hr : 0 ≤ r) (hK : 0 < K)
    (hh : K⁻¹ ≤ h) (hd : d ≤ 0)
    (he : |d - h * scaledShapeMin r ω| * (r + |ω| ^ (1 / 3 : ℝ)) ≤ K * |ω|) :
    |ω| ≤ 675 * K ^ 2 * (r + |ω| ^ (1 / 3 : ℝ)) ^ 4 := by
  set s := r + |ω| ^ (1 / 3 : ℝ)
  have hs : 0 ≤ s := by positivity
  rcases (abs_nonneg ω).eq_or_lt with hz | hw
  · exact hz.symm.le.trans (by positivity)
  have hΨ := (scaledShapeMin_nonneg_and_le hr ω).1
  have hsmall : scaledShapeMin r ω * s ≤ K ^ 2 * |ω| := by
    rw [sq, mul_assoc, ← inv_mul_le_iff₀ hK, ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hs) he
    refine (mul_le_mul_of_nonneg_right hh hΨ).trans ?_
    linarith [neg_le_abs (d - h * scaledShapeMin r ω)]
  have hr' : r ≤ s := le_add_of_nonneg_right (by positivity)
  have hw' : |ω| ≤ s ^ 3 := by
    calc |ω| = (|ω| ^ (1 / 3 : ℝ)) ^ 3 := (rpow_third_pow hw.le).symm
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hr
  apply le_of_mul_le_mul_right _ hw
  calc |ω| * |ω| ≤ 675 * scaledShapeMin r ω * s ^ 5 := by
          rw [← sq]
          exact sq_le_scaledShapeMin_mul_pow hr hr' hw'
    _ = 675 * (scaledShapeMin r ω * s) * s ^ 4 := by ring
    _ ≤ 675 * (K ^ 2 * |ω|) * s ^ 4 := by gcongr
    _ = _ := by ring

end CubicEquation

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
import ProbLib.Analysis.Cubic.EdgeSize

/-!
# The shape of a branch of the cubic equation at an edge

Let `Θ` be a branch of the perturbed cubic equation with base value `α = 0`. On the side `σ ω ≥ 0`
of the real axis its imaginary part is a constant multiple of `Δ ^ (1 / 3) * shapeEdge (|ω| / Δ)`,
up to an error of quadratic order. Here `Δ` is a number close to the gap of the model cubic if this
gap is short. If it is not, then `σ` is bounded below, and the branch is a square root to leading
order.

## Main statements

* `CubicEquation.IsBranch.exists_forall_abs_im_sub_shapeEdge_le`: the shape.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Section 9.2.
-/

public section

open Complex

namespace CubicEquation

/-! ### The scaled shape function -/

/-- The size of an edge is bounded by the shape function of the edge. -/
@[blueprint "lem:edge-size-le-shape-edge"
  (title := /-- The size at an edge and the shape function -/)
  (statement := /-- Let $\Delta>0$, $\omega\ge0$, $G\ge1$, $s\ge0$ and $\Delta\le Gs$. The function of \cref{def:edge-size} satisfies $\frac{\omega^{1/2}}{(s+\omega)^{1/6}}\le19\,G\,\Delta^{1/3}\Psi_{\mathrm{edge}}(\omega/\Delta)$. -/)
  (proof := /-- The sixth power of the left side is $\frac{\omega^3}{s+\omega}\le G\frac{\omega^3}{\Delta+\omega}\le G\min(\omega^3/\Delta,\omega^2)$. Use \cref{lem:shape-edge-lower}. -/)
  (latexEnv := "lemma")]
private theorem edgeSize_le_shapeEdge {Δ ω G s : ℝ} (hΔ : 0 < Δ) (hω : 0 ≤ ω) (hG : 1 ≤ G)
    (hs : 0 ≤ s) (h : Δ ≤ G * s) :
    edgeSize s ω ≤ 19 * G * (Δ ^ (1 / 3 : ℝ) * shapeEdge (ω / Δ)) := by
  obtain ⟨h0, h6⟩ := edgeSize_nonneg_and_pow hs hω
  have hx : 0 ≤ ω / Δ := by positivity
  have hG0 : 0 < G := by linarith
  have h1 : edgeSize s ω ≤
      G * (Δ ^ (1 / 3 : ℝ) * min ((ω / Δ) ^ (1 / 2 : ℝ)) ((ω / Δ) ^ (1 / 3 : ℝ))) := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
    have hΔ6 : (Δ ^ (1 / 3 : ℝ)) ^ 6 = Δ ^ 2 := by
      rw [← Real.rpow_mul_natCast hΔ.le]; norm_num
    have h3 : ((ω / Δ) ^ (1 / 3 : ℝ)) ^ 6 = (ω / Δ) ^ 2 := by
      rw [← Real.rpow_mul_natCast hx]; norm_num
    have h2 : ((ω / Δ) ^ (1 / 2 : ℝ)) ^ 6 = (ω / Δ) ^ 3 := by
      rw [← Real.rpow_mul_natCast hx]; norm_num
    have hG6 : G ≤ G ^ 6 := le_self_pow₀ hG (by norm_num)
    rw [h6]
    rcases hω.eq_or_lt with rfl | hω0
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      positivity
    have h4 : ω ^ 3 / (s + ω) ≤ G * (ω ^ 3 / (Δ + ω)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have : Δ + ω ≤ G * (s + ω) := by nlinarith
      calc ω ^ 3 * (Δ + ω) ≤ ω ^ 3 * (G * (s + ω)) := by gcongr
        _ = _ := by ring
    refine h4.trans ?_
    rw [mul_pow, mul_pow, hΔ6]
    refine mul_le_mul hG6 ?_ (by positivity) (by positivity)
    rcases min_choice ((ω / Δ) ^ (1 / 2 : ℝ)) ((ω / Δ) ^ (1 / 3 : ℝ)) with e | e <;> rw [e]
    · rw [h2]
      calc ω ^ 3 / (Δ + ω) ≤ ω ^ 3 / Δ := by gcongr; linarith
        _ = _ := by field_simp
    · rw [h3]
      calc ω ^ 3 / (Δ + ω) ≤ ω ^ 3 / ω := by gcongr; linarith
        _ = _ := by field_simp
  refine h1.trans ?_
  calc _ ≤ G * (Δ ^ (1 / 3 : ℝ) * (19 * shapeEdge (ω / Δ))) := by gcongr; exact le_shapeEdge hx
    _ = _ := by ring

/-- The scaled shape function of an edge is not small away from the edge. -/
-- leanbrowse: supporting = lower bound of the shape function
@[blueprint "lem:shape-edge-far"
  (title := /-- The shape function away from the edge -/)
  (statement := /-- Let $0<d\le1\le B$, $0<\Delta\le B$ and $\omega\ge d$. Then $\Delta^{1/3}\Psi_{\mathrm{edge}}(\omega/\Delta)\ge\frac{d^{1/3}}{19}\frac dB$. -/)
  (proof := /-- Use \cref{lem:shape-edge-lower}. For $\omega\ge\Delta$ the left side is at least $\omega^{1/3}/19$. For $\omega\le\Delta$ one has $\Delta\ge d$ and $(\omega/\Delta)^{1/2}\ge\omega/\Delta\ge d/B$. -/)
  (latexEnv := "lemma")]
theorem le_shapeEdge_of_le {d B Δ ω : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hB : 1 ≤ B)
    (hΔ : 0 < Δ) (hΔB : Δ ≤ B) (hω : d ≤ ω) :
    d ^ (1 / 3 : ℝ) / 19 * (d / B) ≤ Δ ^ (1 / 3 : ℝ) * shapeEdge (ω / Δ) := by
  have hω0 : 0 < ω := hd.trans_le hω
  have hB0 : 0 < B := by linarith
  have hx : 0 < ω / Δ := by positivity
  have h := le_shapeEdge hx.le
  have hdB : d / B ≤ 1 := (div_le_one hB0).2 (hd1.trans hB)
  rcases le_total (ω / Δ) 1 with h1 | h1
  · have h2 : ω / Δ ≤ min ((ω / Δ) ^ (1 / 2 : ℝ)) ((ω / Δ) ^ (1 / 3 : ℝ)) :=
      le_min (Real.self_le_rpow_of_le_one hx.le h1 (by norm_num))
        (Real.self_le_rpow_of_le_one hx.le h1 (by norm_num))
    have h3 : d ≤ Δ := hω.trans ((div_le_one hΔ).1 h1)
    have h4 : d / B ≤ ω / Δ := by gcongr
    calc _ ≤ Δ ^ (1 / 3 : ℝ) / 19 * (19 * shapeEdge (ω / Δ)) := by
          gcongr
          exact h4.trans (h2.trans h)
      _ = _ := by ring
  · have h2 : (ω / Δ) ^ (1 / 3 : ℝ) ≤ 19 * shapeEdge (ω / Δ) := by
      refine le_trans (le_min ?_ le_rfl) h
      exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    calc _ ≤ ω ^ (1 / 3 : ℝ) / 19 * 1 := by gcongr
      _ = Δ ^ (1 / 3 : ℝ) / 19 * (ω / Δ) ^ (1 / 3 : ℝ) := by
        rw [Real.div_rpow hω0.le hΔ.le]
        field_simp
      _ ≤ Δ ^ (1 / 3 : ℝ) / 19 * (19 * shapeEdge (ω / Δ)) := by gcongr
      _ = _ := by ring

/-! ### Approximate roots -/

/-- The amplitude of the model at an edge is bounded from both sides. -/
@[blueprint "lem:edge-amplitude"
  (title := /-- Bounds for the amplitude at an edge -/)
  (statement := /-- Let $C,D\ge1$, $D^{-1}\le\tau\le C$ and $C^{-1}\le c\le C$. Then $C^{-2}\le\bigl(6\sqrt3\frac c\tau\bigr)^{1/3}\le12CD$. -/)
  (proof := /-- $C^{-2}\le\frac c\tau\le CD$. Compare the cubes, \cref{lem:cubic-real-cbrt}. -/)
  (latexEnv := "lemma")]
private theorem edge_amplitude_bounds {C D τ c : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) (hτ : D⁻¹ ≤ τ)
    (hτC : τ ≤ C) (hc : C⁻¹ ≤ c) (hcC : c ≤ C) :
    (C ^ 2)⁻¹ ≤ (6 * √3 * (c / τ)) ^ (1 / 3 : ℝ) ∧
      (6 * √3 * (c / τ)) ^ (1 / 3 : ℝ) ≤ 12 * (C * D) := by
  have hC0 : 0 < C := by linarith
  have hD0 : 0 < D := by linarith
  have hCD : 1 ≤ C * D := one_le_mul_of_one_le_of_one_le hC hD
  have hτ0 : 0 < τ := (inv_pos.2 hD0).trans_le hτ
  have hc0 : 0 < c := (inv_pos.2 hC0).trans_le hc
  have hs1 : 1 ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
  have hs2 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  constructor <;> refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_ <;>
    rw [rpow_third_pow (by positivity)]
  · calc (C ^ 2)⁻¹ ^ 3 ≤ (C ^ 2)⁻¹ := pow_le_of_le_one (by positivity)
          (inv_le_one_of_one_le₀ (one_le_pow₀ hC)) three_ne_zero
      _ = C⁻¹ / C := by field_simp
      _ ≤ c / τ := by gcongr
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith)
  · calc 6 * √3 * (c / τ) ≤ 6 * 2 * (C / D⁻¹) := by gcongr
      _ = 12 * (C * D) := by field_simp; norm_num
      _ ≤ _ := le_self_pow₀ (by linarith) three_ne_zero

/-- The sixth-root correction for the true gap gives the square-root coefficient exactly. -/
@[blueprint "lem:edge-amplitude-rescale"
  (title := /-- Rescaling the amplitude -/)
  (statement := /-- For $\sigma\ne0$ and $\tau,c,\Delta>0$, the model gap of \cref{def:model-gap} satisfies $(6\sqrt3 c/\tau)^{1/3}(\Delta/\hat\Delta)^{1/6}=3\sqrt{c/|\sigma|}\,\Delta^{1/6}$. -/)
  (proof := /-- Raise both sides to the sixth power and use \cref{lem:cubic-real-cbrt}. -/)
  (latexEnv := "lemma")]
private theorem rescale_edge_amplitude {σ τ c Δ : ℝ} (hσ : σ ≠ 0) (hτ : 0 < τ)
    (hc : 0 < c) (hΔ : 0 < Δ) :
    (6 * √3 * (c / τ)) ^ (1 / 3 : ℝ) * (Δ / modelGap σ τ c) ^ (1 / 6 : ℝ) =
      3 * √(c / |σ|) * Δ ^ (1 / 6 : ℝ) := by
  have hσ0 := abs_pos.2 hσ
  have hd : 0 < modelGap σ τ c := by unfold modelGap; positivity
  have sixth {x : ℝ} (hx : 0 < x) : (x ^ (1 / 6 : ℝ)) ^ 6 = x := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 6 ≠ 0)).mp
  rw [mul_pow, mul_pow, sixth (by positivity), sixth hΔ, show 6 = 3 * 2 from rfl,
    pow_mul, rpow_third_pow (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
    show 3 * 2 = 2 * 3 from rfl, pow_mul, mul_pow, Real.sq_sqrt (by positivity), modelGap]
  field_simp
  ring

/-- An approximate root at an edge that faces a short gap. The gap `Δ` differs from the gap of the
model by a relative error of the order `Δ ^ (1 / 3)`. -/
@[blueprint "lem:edge-short-gap"
  (title := /-- An edge next to a short gap -/)
  (statement := /-- For $C,D\ge1$ and $K_0\ge0$ there is $K\ge1$ with the following property. Let $\sigma\ne0$, $D^{-1}\le\tau\le C$, $C^{-1}\le c\le C$, $\Delta>0$, $D\Delta^{1/3}\le\frac14$ and $|\hat\Delta-\Delta|\le D\Delta^{4/3}$ for the model gap $\hat\Delta$ of \cref{def:model-gap}. The factor $k=3\sqrt{c/|\sigma|}\,\Delta^{1/6}$ lies in $[K^{-1},K]$ and, if $\sigma\omega\ge0$, $|\theta|\le11\operatorname{Im}\theta$ and $|\theta^2(\sigma+\tau\theta)+c\omega|\le K_0|\theta|^3(|\sigma|+|\theta|)$, then $|\operatorname{Im}\theta-k\Psi|\le K(|\theta|^2+\Psi^2)$ with $\Psi=\Delta^{1/3}\Psi_{\mathrm{edge}}(|\omega|/\Delta)$. -/)
  (proof := /-- By \cref{lem:edge-amplitude-rescale}, $k=\bigl(6\sqrt3\frac c\tau\bigr)^{1/3}(\Delta/\hat\Delta)^{1/6}$, which is bounded by \cref{lem:edge-amplitude}. Use \cref{thm:model-comparison-edge} with $\varepsilon=K_0|\theta|$ and \cref{thm:shape-edge-change-gap}. -/)
  (latexEnv := "lemma")]
private theorem exists_short_gap {C D K₀ : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) (hK₀ : 0 ≤ K₀) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {σ τ c Δ : ℝ}, σ ≠ 0 → D⁻¹ ≤ τ → τ ≤ C → C⁻¹ ≤ c → c ≤ C → 0 < Δ →
      D * Δ ^ (1 / 3 : ℝ) ≤ 1 / 4 → |modelGap σ τ c - Δ| ≤ D * Δ ^ (4 / 3 : ℝ) →
      let k := 3 * √(c / |σ|) * Δ ^ (1 / 6 : ℝ)
      K⁻¹ ≤ k ∧ k ≤ K ∧ ∀ (θ : ℂ) (ω : ℝ), 0 ≤ σ * ω → ‖θ‖ ≤ 11 * θ.im →
        ‖θ ^ 2 * (σ + τ * θ) + c * ω‖ ≤ K₀ * ‖θ‖ * (‖θ‖ ^ 2 * (|σ| + ‖θ‖)) →
        |θ.im - k * (Δ ^ (1 / 3 : ℝ) * shapeEdge (|ω| / Δ))| ≤
          K * (‖θ‖ ^ 2 + (Δ ^ (1 / 3 : ℝ) * shapeEdge (|ω| / Δ)) ^ 2) := by
  have hC0 : 0 < C := by linarith
  have hD0 : 0 < D := by linarith
  set K₁ := 242 * K₀ * D
  set K₂ := 12 * (C * D) * (10 ^ 6 * D)
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  have hCD : 0 ≤ C * D := by positivity
  have hC2 := one_le_pow₀ hC (n := 2)
  refine ⟨2 * C ^ 2 + 24 * (C * D) + K₁ + K₂, by linarith, ?_⟩
  intro σ τ c Δ hσ hτ hτC hc hcC hΔ hDΔ hgap
  have hτ0 : 0 < τ := (inv_pos.2 hD0).trans_le hτ
  have hc0 : 0 < c := (inv_pos.2 hC0).trans_le hc
  obtain ⟨hh1, hh2⟩ := edge_amplitude_bounds hC hD hτ hτC hc hcC
  set h := (6 * √3 * (c / τ)) ^ (1 / 3 : ℝ)
  have hh0 : 0 ≤ h := by positivity
  obtain ⟨-, ⟨hq1, hq2⟩, -⟩ := abs_shapeEdge_sub_of_gap_le hΔ le_rfl hgap hDΔ
  set q := (Δ / modelGap σ τ c) ^ (1 / 6 : ℝ)
  dsimp only
  rw [← rescale_edge_amplitude hσ hτ0 hc0 hΔ]
  refine ⟨?_, ?_, fun θ ω hω hθ herr ↦ ?_⟩
  · calc _ ≤ (2 * C ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = (C ^ 2)⁻¹ * (1 / 2) := by rw [mul_inv]; ring
      _ ≤ _ := by gcongr
  · calc h * q ≤ 12 * (C * D) * 2 := by gcongr
      _ ≤ _ := by linarith
  have h1 := abs_im_sub_shapeEdge_le hσ hτ0 hc0 hω (show (0 : ℝ) < 1 / 11 by norm_num)
    (by linarith) herr
  obtain ⟨-, -, h2⟩ := abs_shapeEdge_sub_of_gap_le hΔ (abs_nonneg ω) hgap hDΔ
  set Ψ := Δ ^ (1 / 3 : ℝ) * shapeEdge (|ω| / Δ)
  set Ψ' := modelGap σ τ c ^ (1 / 3 : ℝ) * shapeEdge (|ω| / modelGap σ τ c)
  have hm : D⁻¹ ≤ min 1 τ := le_min (inv_le_one_of_one_le₀ hD) hτ
  have h3 : 2 * (K₀ * ‖θ‖) / ((1 / 11) ^ 2 * min 1 τ) * ‖θ‖ ≤ K₁ * ‖θ‖ ^ 2 := by
    calc _ ≤ 2 * (K₀ * ‖θ‖) / ((1 / 11) ^ 2 * D⁻¹) * ‖θ‖ := by gcongr
      _ = _ := by simp only [K₁]; field_simp; ring
  have h4 : |h * (Ψ' - q * Ψ)| ≤ K₂ * Ψ ^ 2 := by
    rw [abs_mul, abs_of_nonneg hh0]
    calc _ ≤ 12 * (C * D) * (10 ^ 6 * D * Ψ ^ 2) := by gcongr
      _ = _ := by ring
  calc |θ.im - h * q * Ψ| = |(θ.im - h * Ψ') + h * (Ψ' - q * Ψ)| := by congr 1; ring
    _ ≤ K₁ * ‖θ‖ ^ 2 + K₂ * Ψ ^ 2 := (abs_add_le _ _).trans (add_le_add (h1.trans h3) h4)
    _ ≤ (K₁ + K₂) * (‖θ‖ ^ 2 + Ψ ^ 2) := by
      linarith [mul_nonneg hK₁ (sq_nonneg Ψ), mul_nonneg hK₂ (sq_nonneg ‖θ‖)]
    _ ≤ _ := by gcongr; linarith

/-- An approximate root at an edge at which `σ` is bounded below. The parameter `Δ` is any number in
a bounded interval. -/
@[blueprint "lem:edge-long-gap"
  (title := /-- An edge next to a gap that is not short -/)
  (statement := /-- For $C,B\ge1$, $c_0,g>0$ and $K_0\ge0$ there is $K\ge1$ with the following property. Let $c_0\le|\sigma|\le C$, $|\tau|\le C$, $C^{-1}\le c\le C$ and $g\le\Delta\le B$. The factor $k=3\sqrt{c/|\sigma|}\,\Delta^{1/6}$ lies in $[K^{-1},K]$ and, if $\sigma\omega\ge0$, $|\theta|\le1$, $|\theta|\le11\operatorname{Im}\theta$ and $|\theta^2(\sigma+\tau\theta)+c\omega|\le K_0|\theta|^3(|\sigma|+|\theta|)$, then $|\operatorname{Im}\theta-k\Psi|\le K(|\theta|^2+\Psi^2)$ with $\Psi=\Delta^{1/3}\Psi_{\mathrm{edge}}(|\omega|/\Delta)$. -/)
  (proof := /-- Take $k=3\sqrt{c/|\sigma|}\,\Delta^{1/6}$. Use \cref{thm:model-comparison-sqrt} with $\varepsilon=K_0|\theta|$ and \cref{thm:shape-edge-sqrt}. -/)
  (latexEnv := "lemma")]
private theorem exists_long_gap {C B c₀ g K₀ : ℝ} (hC : 1 ≤ C) (hB : 1 ≤ B) (hc₀ : 0 < c₀)
    (hg : 0 < g) (hK₀ : 0 ≤ K₀) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {σ τ c Δ : ℝ}, c₀ ≤ |σ| → |σ| ≤ C → |τ| ≤ C → C⁻¹ ≤ c → c ≤ C → g ≤ Δ →
      Δ ≤ B →
      let k := 3 * √(c / |σ|) * Δ ^ (1 / 6 : ℝ)
      K⁻¹ ≤ k ∧ k ≤ K ∧ ∀ (θ : ℂ) (ω : ℝ), 0 ≤ σ * ω → ‖θ‖ ≤ 1 →
        ‖θ‖ ≤ 11 * θ.im →
        ‖θ ^ 2 * (σ + τ * θ) + c * ω‖ ≤ K₀ * ‖θ‖ * (‖θ‖ ^ 2 * (|σ| + ‖θ‖)) →
        |θ.im - k * (Δ ^ (1 / 3 : ℝ) * shapeEdge (|ω| / Δ))| ≤
          K * (‖θ‖ ^ 2 + (Δ ^ (1 / 3 : ℝ) * shapeEdge (|ω| / Δ)) ^ 2) := by
  have hC0 : 0 < C := by linarith
  have hB0 : 0 < B := by linarith
  set p := g ^ (1 / 6 : ℝ)
  have hp : 0 < p := by positivity
  set E := 1 + C / c₀
  have hE : 0 < E := by positivity
  set K₁ := (2 * C * K₀ + C) * 11 / c₀
  have hK₁ : 0 ≤ K₁ := by positivity
  have hK₂ : 0 ≤ 7000 * E * p⁻¹ := by positivity
  have hK₃ : 0 ≤ C * p⁻¹ := by positivity
  have hK₄ : 0 ≤ 3 * E * B := by positivity
  refine ⟨1 + C * p⁻¹ + 3 * E * B + K₁ + 7000 * E * p⁻¹, by linarith, ?_⟩
  intro σ τ c Δ hσ hσC hτ hc hcC hΔ hΔB
  have hσ0 : 0 < |σ| := hc₀.trans_le hσ
  have hc0 : 0 < c := (inv_pos.2 hC0).trans_le hc
  have hΔ0 : 0 < Δ := hg.trans_le hΔ
  have hk0 : 0 ≤ c / |σ| := by positivity
  have hk1 : C⁻¹ ≤ √(c / |σ|) := by
    refine Real.le_sqrt_of_sq_le ?_
    calc C⁻¹ ^ 2 = C⁻¹ / C := by field_simp
      _ ≤ _ := by gcongr
  have hk2 : √(c / |σ|) ≤ E := by
    refine Real.sqrt_le_iff.2 ⟨hE.le, ?_⟩
    have h1 : c / |σ| ≤ C / c₀ := by gcongr
    have h2 : 0 ≤ C / c₀ := by positivity
    simp only [E]
    nlinarith
  have hq1 : p ≤ Δ ^ (1 / 6 : ℝ) := by simp only [p]; gcongr
  have hq2 : Δ ^ (1 / 6 : ℝ) ≤ B := by
    calc Δ ^ (1 / 6 : ℝ) ≤ B ^ (1 / 6 : ℝ) := by gcongr
      _ ≤ B := Real.rpow_le_self_of_one_le hB (by norm_num)
  refine ⟨?_, ?_, fun θ ω hω hθ1 hθ herr ↦ ?_⟩
  · calc _ ≤ (C * p⁻¹)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = 1 * C⁻¹ * p := by rw [mul_inv, inv_inv, one_mul]
      _ ≤ _ := by gcongr; norm_num
  · calc _ ≤ 3 * E * B := by gcongr
      _ ≤ _ := by linarith
  have h1 := abs_im_sub_sqrt_le (abs_pos.1 hσ0) hc0 hω (show (0 : ℝ) < 1 / 11 by norm_num)
    (by linarith) herr
  have h2 := abs_sqrt_sub_shapeEdge_le hΔ0 hk0 (abs_nonneg ω)
  rw [div_mul_eq_mul_div] at h2
  set Ψ := Δ ^ (1 / 3 : ℝ) * shapeEdge (|ω| / Δ)
  have h3 : (K₀ * ‖θ‖ * (|σ| + ‖θ‖) + |τ| * ‖θ‖) / (1 / 11 * |σ|) * ‖θ‖ ≤ K₁ * ‖θ‖ ^ 2 := by
    calc _ ≤ (K₀ * ‖θ‖ * (C + C) + C * ‖θ‖) / (1 / 11 * c₀) * ‖θ‖ := by
          gcongr
          exact hθ1.trans hC
      _ = _ := by simp only [K₁]; field_simp; ring
  have h4 : 7000 * √(c / |σ|) * (Δ ^ (1 / 6 : ℝ))⁻¹ * Ψ ^ 2 ≤ 7000 * E * p⁻¹ * Ψ ^ 2 := by gcongr
  calc _ = |(θ.im - √(c * |ω| / |σ|)) +
        (√(c * |ω| / |σ|) - 3 * √(c / |σ|) * Δ ^ (1 / 6 : ℝ) * Ψ)| := by congr 1; ring
    _ ≤ K₁ * ‖θ‖ ^ 2 + 7000 * E * p⁻¹ * Ψ ^ 2 :=
      (abs_add_le _ _).trans (add_le_add (h1.trans h3) (h2.trans h4))
    _ ≤ (K₁ + 7000 * E * p⁻¹) * (‖θ‖ ^ 2 + Ψ ^ 2) := by
      linarith [mul_nonneg hK₁ (sq_nonneg Ψ), mul_nonneg hK₂ (sq_nonneg ‖θ‖)]
    _ ≤ _ := by gcongr; linarith

/-! ### Cubic branches -/

namespace IsBranch

/-- A cubic branch with `α = 0` on the side of the support. -/
@[blueprint "lem:edge-model-error"
  (title := /-- The model equation at an edge -/)
  (statement := /-- For every $C$ there are $\delta_0>0$ and $K\ge1$ with the following property. Let $\Theta$ be a cubic branch with constant $C$ and $\alpha=0$, \cref{def:cubic-branch}, let $\omega\in\mathbb R$, $\sigma\omega\ge0$ and $|\omega|\le\min(\delta,\delta_0)$, and let $\theta=\Theta(\omega)$. Then $|\theta|\le1$, $|\theta|\le11\operatorname{Im}\theta$, $|\theta|\le K\frac{|\omega|^{1/2}}{(|\sigma|^3+|\omega|)^{1/6}}$, $|\omega|\le K|\theta|^2$ and $|\theta^2(\sigma+\tau\theta)+c\omega|\le K|\theta|^3(|\sigma|+|\theta|)$. -/)
  (proof := /-- The cone is \cref{prop:cubic-cone}, the upper bound is \cref{thm:cubic-edge-upper}, and the last two bounds are \cref{prop:cubic-branch-error}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_edge_model (C : ℝ) : ∃ δ₀ K : ℝ, 0 < δ₀ ∧ 1 ≤ K ∧
    ∀ {Θ : ℂ → ℂ} {σ τ c δ : ℝ}, IsBranch Θ 0 σ τ c δ C → ∀ ω : ℝ, 0 ≤ σ * ω → |ω| ≤ δ →
      |ω| ≤ δ₀ → ‖Θ ω‖ ≤ 1 ∧ ‖Θ ω‖ ≤ 11 * (Θ ω).im ∧ ‖Θ ω‖ ≤ K * edgeSize (|σ| ^ 3) |ω| ∧
        |ω| ≤ K * ‖Θ ω‖ ^ 2 ∧
        ‖Θ ω ^ 2 * (σ + τ * Θ ω) + c * ω‖ ≤ K * ‖Θ ω‖ * (‖Θ ω‖ ^ 2 * (|σ| + ‖Θ ω‖)) := by
  rcases lt_or_ge C 1 with hC | hC
  · exact ⟨1, 1, one_pos, le_rfl, fun h ↦ absurd h.one_le (not_le.2 hC)⟩
  obtain ⟨δ₁, hδ₁, hcone⟩ := exists_forall_cone C
  obtain ⟨δ₂, K₂, hδ₂, hK₂, hup⟩ := exists_forall_norm_le_edgeSize C
  have hC0 : 0 < C := by linarith
  have hC3 := one_le_pow₀ hC (n := 3)
  have hC6 : 0 < C ^ 6 := by positivity
  refine ⟨min δ₁ δ₂, 1 + K₂ + 12 * C ^ 3 + 91 * C ^ 6, by positivity, by linarith, ?_⟩
  intro Θ σ τ c δ h ω hσω hω hω₀
  have hn : ‖(ω : ℂ)‖ = |ω| := by rw [norm_real, Real.norm_eq_abs]
  have hω1 := hω₀.trans (min_le_left _ _)
  have hω2 := hω₀.trans (min_le_right _ _)
  rw [← hn] at hω hω1 hω2
  have him : 0 ≤ (ω : ℂ).im := by simp
  obtain ⟨c1, c2⟩ := hcone h hδ₁.le ω him hω hω1
  obtain ⟨c3, -⟩ := c2 (.inl (by rwa [ofReal_re]))
  have hu := hup h ω him hω hω2
  have hinv : C⁻¹ ^ 4 ≤ C⁻¹ ^ 2 :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hC) (by norm_num)
  have hs : 2 * C ^ 2 * (‖Θ ω‖ + 0 + ‖(ω : ℂ)‖) ≤ 1 := by
    calc _ ≤ 2 * C ^ 2 * (C⁻¹ ^ 2 / 10 ^ 5) := by gcongr; exact c1.trans (by gcongr)
      _ = 2 / 10 ^ 5 := by field_simp
      _ ≤ 1 := by norm_num
  obtain ⟨h1, e, he, h2⟩ := h.exists_norm_error_le him hω hs
  simp only [ofReal_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add] at h1 he h2 hs c3
  have hθ0 := norm_nonneg (Θ ω)
  have hθ1 : ‖Θ ω‖ ≤ 1 := by nlinarith [norm_nonneg (ω : ℂ), one_le_pow₀ hC (n := 2)]
  have hσC := h.abs_sigma_le
  set N := ‖Θ ω‖
  set Q := N * N * (|σ| + N) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hw : ‖(ω : ℂ)‖ ≤ 12 * C ^ 3 * N ^ 2 := by
    calc _ ≤ 6 * C ^ 2 * (N * N * (C + C)) := h1.trans (by
          simp only [hQ]; gcongr; exact hθ1.trans hC)
      _ = _ := by ring
  have hw' : N + ‖(ω : ℂ)‖ ≤ 13 * C ^ 3 * N := by
    have h3 : N ^ 2 ≤ N := pow_le_of_le_one hθ0 hθ1 two_ne_zero
    nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ C ^ 3 by positivity)]
  refine ⟨hθ1, ?_, ?_, ?_, ?_⟩
  · have h3 := norm_le_abs_re_add_abs_im (Θ ω)
    rw [abs_of_nonneg ((zero_add _).symm.trans_ge (h.im_nonneg ω him hω))] at h3
    linarith
  · rw [hn] at hu
    refine hu.trans (mul_le_mul_of_nonneg_right ?_
      (edgeSize_nonneg_and_pow (by positivity) (abs_nonneg ω)).1)
    linarith
  · rw [← hn]
    exact hw.trans (by gcongr; linarith)
  · have e1 : Θ ω ^ 2 * (σ + τ * Θ ω) + c * ω = e := by linear_combination he
    rw [e1]
    calc ‖e‖ ≤ 7 * C ^ 3 * (13 * C ^ 3 * N) * Q := h2.trans (by gcongr)
      _ = 91 * C ^ 6 * N * (N ^ 2 * (|σ| + N)) := by rw [hQ]; ring
      _ ≤ _ := by gcongr; linarith

/-- **The shape of a cubic branch at an edge.** Let `Δ` be a number of the order of at most
`|σ| ^ 3` that is close to the gap of the model cubic if it is small. Then `Im Θ` is a multiple of
`Δ ^ (1 / 3) * shapeEdge (|ω| / Δ)` on the side `0 ≤ σ ω` of the edge, up to a quadratic error. The
factor is `3 * √(c / |σ|) * Δ ^ (1 / 6)` for every gap length. -/
@[blueprint "thm:cubic-branch-shape-edge"
  (title := /-- The shape of a cubic branch at an edge -/)
  (statement := /-- For all $C$, $D,G,B\ge1$ and $g>0$ there are $\delta_0>0$ and $K\ge1$ with the following property. Let $\Theta$ be a cubic branch with constant $C$ and $\alpha=0$ on the half-disc of radius $\delta$, \cref{def:cubic-branch}. Let $0<\Delta\le\min(B,G|\sigma|^3)$, and suppose that $\Delta\ge g$, or that $\tau\ge D^{-1}$, $D\Delta^{1/3}\le\frac14$ and $|\hat\Delta-\Delta|\le D\Delta^{4/3}$ for the model gap $\hat\Delta$ of \cref{def:model-gap}. The factor $k=3\sqrt{c/|\sigma|}\,\Delta^{1/6}$ lies in $[K^{-1},K]$ and for all real $\omega$ with $\sigma\omega\ge0$ and $|\omega|\le\min(\delta,\delta_0)$, with $\Psi=\Delta^{1/3}\Psi_{\mathrm{edge}}(|\omega|/\Delta)$, \cref{def:shape-edge}, $|\Theta(\omega)|\le K\Psi$, $|\omega|\le K|\Theta(\omega)|^2$ and $|\operatorname{Im}\Theta(\omega)-k\Psi|\le K(|\Theta(\omega)|^2+\Psi^2)$. -/)
  (proof := /-- The model equation holds up to the error of \cref{lem:edge-model-error}. The first bound is \cref{lem:edge-size-le-shape-edge}. If $\Delta\ge g$, then $|\sigma|\ge\frac g{GC^2}$, and \cref{lem:edge-long-gap} applies. Otherwise use \cref{lem:edge-short-gap}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_im_sub_shapeEdge_le (C : ℝ) {D G B g : ℝ} (hD : 1 ≤ D)
    (hG : 1 ≤ G) (hB : 1 ≤ B) (hg : 0 < g) : ∃ δ₀ K : ℝ, 0 < δ₀ ∧ 1 ≤ K ∧
    ∀ {Θ : ℂ → ℂ} {σ τ c δ Δ : ℝ}, IsBranch Θ 0 σ τ c δ C → 0 < Δ → Δ ≤ B →
      Δ ≤ G * |σ| ^ 3 →
      (g ≤ Δ ∨ D⁻¹ ≤ τ ∧ D * Δ ^ (1 / 3 : ℝ) ≤ 1 / 4 ∧
        |modelGap σ τ c - Δ| ≤ D * Δ ^ (4 / 3 : ℝ)) →
      let k := 3 * √(c / |σ|) * Δ ^ (1 / 6 : ℝ)
      K⁻¹ ≤ k ∧ k ≤ K ∧ ∀ ω : ℝ, 0 ≤ σ * ω → |ω| ≤ δ → |ω| ≤ δ₀ →
        ‖Θ ω‖ ≤ K * (Δ ^ (1 / 3 : ℝ) * shapeEdge (|ω| / Δ)) ∧ |ω| ≤ K * ‖Θ ω‖ ^ 2 ∧
        |(Θ ω).im - k * (Δ ^ (1 / 3 : ℝ) * shapeEdge (|ω| / Δ))| ≤
          K * (‖Θ ω‖ ^ 2 + (Δ ^ (1 / 3 : ℝ) * shapeEdge (|ω| / Δ)) ^ 2) := by
  rcases lt_or_ge C 1 with hC | hC
  · exact ⟨1, 1, one_pos, le_rfl, fun h ↦ absurd h.one_le (not_le.2 hC)⟩
  have hC0 : 0 < C := by linarith
  have hG0 : 0 < G := by linarith
  obtain ⟨δ₀, K₀, hδ₀, hK₀, hmod⟩ := exists_forall_edge_model C
  have hK₀0 : 0 < K₀ := by linarith
  obtain ⟨K₁, hK₁, hshort⟩ := exists_short_gap hC hD hK₀0.le
  obtain ⟨K₂, hK₂, hlong⟩ :=
    exists_long_gap (c₀ := g / (G * C ^ 2)) hC hB (by positivity) hg hK₀0.le
  have hKG : 0 < K₀ * (19 * G) := by positivity
  refine ⟨δ₀, K₀ + K₀ * (19 * G) + K₁ + K₂, hδ₀, by linarith, ?_⟩
  intro Θ σ τ c δ Δ h hΔ hΔB hΔσ hcase
  have hσ0 : 0 < |σ| := by
    refine (abs_nonneg σ).lt_of_ne fun h0 ↦ ?_
    rw [← h0, zero_pow three_ne_zero, mul_zero] at hΔσ
    linarith
  let k := 3 * √(c / |σ|) * Δ ^ (1 / 6 : ℝ)
  obtain ⟨K', hK'1, hK', hk1, hk2, hk⟩ : ∃ K' : ℝ, 1 ≤ K' ∧
      K' ≤ K₀ + K₀ * (19 * G) + K₁ + K₂ ∧ K'⁻¹ ≤ k ∧ k ≤ K' ∧
        ∀ (θ : ℂ) (ω : ℝ), 0 ≤ σ * ω → ‖θ‖ ≤ 1 → ‖θ‖ ≤ 11 * θ.im →
        ‖θ ^ 2 * (σ + τ * θ) + c * ω‖ ≤ K₀ * ‖θ‖ * (‖θ‖ ^ 2 * (|σ| + ‖θ‖)) →
        |θ.im - k * (Δ ^ (1 / 3 : ℝ) * shapeEdge (|ω| / Δ))| ≤
          K' * (‖θ‖ ^ 2 + (Δ ^ (1 / 3 : ℝ) * shapeEdge (|ω| / Δ)) ^ 2) := by
    rcases hcase with hc | ⟨hτ, hDΔ, hgap⟩
    · refine ⟨K₂, hK₂, by linarith, hlong ?_ h.abs_sigma_le h.abs_tau_le h.inv_le_c h.c_le hc hΔB⟩
      rw [div_le_iff₀ (by positivity)]
      calc g ≤ G * |σ| ^ 3 := hc.trans hΔσ
        _ = |σ| * (G * |σ| ^ 2) := by ring
        _ ≤ _ := by gcongr; exact h.abs_sigma_le
    · obtain ⟨hk1, hk2, hk⟩ := hshort (abs_pos.1 hσ0) hτ ((le_abs_self τ).trans h.abs_tau_le)
        h.inv_le_c h.c_le hΔ hDΔ hgap
      exact ⟨K₁, hK₁, by linarith, hk1, hk2, fun θ ω h1 _ ↦ hk θ ω h1⟩
  refine ⟨(inv_anti₀ (by linarith) hK').trans hk1, hk2.trans hK', fun ω hσω hω hω₀ ↦ ?_⟩
  obtain ⟨m1, m2, m3, m4, m5⟩ := hmod h ω hσω hω hω₀
  have hΨ : 0 ≤ Δ ^ (1 / 3 : ℝ) * shapeEdge (|ω| / Δ) :=
    mul_nonneg (by positivity) (shapeEdge_nonneg (by positivity))
  refine ⟨?_, m4.trans (by gcongr; linarith), (hk _ ω hσω m1 m2 m5).trans (by gcongr)⟩
  calc _ ≤ K₀ * (19 * G * (Δ ^ (1 / 3 : ℝ) * shapeEdge (|ω| / Δ))) := m3.trans (by
        gcongr; exact edgeSize_le_shapeEdge hΔ (abs_nonneg ω) hG (by positivity) hΔσ)
    _ = K₀ * (19 * G) * (Δ ^ (1 / 3 : ℝ) * shapeEdge (|ω| / Δ)) := by ring
    _ ≤ _ := by gcongr; linarith

end IsBranch

end CubicEquation

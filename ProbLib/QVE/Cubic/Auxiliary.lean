/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Cubic.Perron
public import ProbLib.QVE.ScaledKernel

import Architect

/-!
# Real coefficients of the cubic equation

`QVE.exists_forall_cubic_auxiliary` bounds the solution on the Perron complement and proves
nonnegativity of the quadratic form defining `QVE.cubicPsi`. The coefficient `QVE.cubicSigma`
uses `Re m / ‖m‖` in place of `sign (Re m)` so the phase varies continuously away from zeros.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Section 8.1 and equation (8.12).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal

namespace QVE

universe u

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]

/-- Choose a bounded measurable `t` orthogonal to `f` with `t - F t = c f² - (∫ c f³) f`,
or return zero if none exists. On a probability space, for a profile of operator norm at most one
with Perron function `f` and measurable `c` satisfying `|c| ≤ 1`, `exists_forall_cubic_auxiliary`
gives existence.
`IsPerronFunction.cubicAuxiliary_eq` identifies any such solution with this choice. -/
@[blueprint "def:cubic-auxiliary"
  (title := /-- The auxiliary function -/)
  (statement := /-- For $k\colon X\times X\to\mathbb R$ and $f,c\colon X\to\mathbb R$ let $t$ be a bounded measurable function with $\int ft\,d\pi=0$ and $t-\int k(\cdot,y)t(y)\,\pi(dy)=cf^2-\sigma f$, $\sigma=\int cf^3\,d\pi$. If there is none, let $t=0$. -/)]
def cubicAuxiliary {X : Type*} [MeasurableSpace X] (π : Measure X) (k : X → X → ℝ)
    (f c : X → ℝ) : X → ℝ := by
  classical
  exact if h : ∃ t : X → ℝ, Measurable t ∧ (∃ B, ∀ x, |t x| ≤ B) ∧ ∫ x, f x * t x ∂π = 0 ∧
      ∀ x, t x - ∫ y, k x y * t y ∂π = c x * f x ^ 2 - (∫ x, c x * f x ^ 3 ∂π) * f x then
    h.choose
  else 0

/-- The integral of `(Re m / ‖m‖) f³`, zero if the integrand is not integrable. -/
@[blueprint "def:qve-cubic-sigma"
  (title := /-- The coefficient of the quadratic term -/)
  (statement := /-- For $m\colon X\to\mathbb C$ and $f\colon X\to\mathbb R$ let $\sigma=\int\frac{\operatorname{Re}m}{|m|}f^3\,d\pi$. -/)]
def cubicSigma {X : Type*} [MeasurableSpace X] (π : Measure X) (m : X → ℂ) (f : X → ℝ) : ℝ :=
  ∫ x, (m x).re / ‖m x‖ * f x ^ 3 ∂π

/-- The combination `2 ∫ c f² t - ∫ c² f⁴ + σ²` with `c = Re m / ‖m‖` and `t = cubicAuxiliary`.
It is nonnegative under the hypotheses of `exists_forall_cubic_auxiliary` for the scaled kernel.
The formula uses Lean's zero values for division by zero and nonintegrable integrals. -/
@[blueprint "def:qve-cubic-psi"
  (title := /-- The quadratic form $\psi$ -/)
  (statement := /-- For $S\colon X\times X\to\mathbb R$, $m\colon X\to\mathbb C$ and $f\colon X\to\mathbb R$ let $c=\operatorname{Re}m/|m|$, let $t$ be the auxiliary function, \cref{def:cubic-auxiliary}, of $S^{(|m|)}$, \cref{def:scaled-kernel}, and let $\psi=2\int cf^2t\,d\pi-\int c^2f^4\,d\pi+\sigma^2$, \cref{def:qve-cubic-sigma}. -/)]
def cubicPsi {X : Type*} [MeasurableSpace X] (π : Measure X) (S : X → X → ℝ) (m : X → ℂ)
    (f : X → ℝ) : ℝ :=
  2 * ∫ x, (m x).re / ‖m x‖ * f x ^ 2 *
      cubicAuxiliary π (scaledKernel S fun x ↦ ‖m x‖) f (fun x ↦ (m x).re / ‖m x‖) x ∂π -
    ∫ x, ((m x).re / ‖m x‖) ^ 2 * f x ^ 4 ∂π + cubicSigma π m f ^ 2

/-! ## The equation on the Perron complement -/

/-- The part of `c f²` that is orthogonal to the Perron function. -/
@[blueprint "lem:cubic-projection"
  (title := /-- Projection of $cf^2$ -/)
  (statement := /-- Let $f$ be a Perron function with constant $C$, \cref{def:perron-function}, $c\colon X\to[-1,1]$ measurable, $\sigma=\int cf^3\,d\pi$ and $y=cf^2-\sigma f$. Then $y$ is measurable, $|y|\le C^2+C^4$, $\int fy\,d\pi=0$, $\int y^2\,d\pi=\int c^2f^4\,d\pi-\sigma^2$ and $\int c^2\,d\pi\le C^4\int c^2f^4\,d\pi$. -/)
  (proof := /-- Use $\int f^2=1$ and $Cf\ge1$. -/)
  (latexEnv := "lemma")]
private theorem cubic_projection {k : X → X → ℝ} {f c : X → ℝ} {C : ℝ}
    (h : IsPerronFunction π k f C) (hcm : Measurable c) (hc : ∀ x, |c x| ≤ 1) {σ : ℝ}
    (hσ : σ = ∫ x, c x * f x ^ 3 ∂π) :
    (Measurable fun x ↦ c x * f x ^ 2 - σ * f x) ∧
      (∀ x, |c x * f x ^ 2 - σ * f x| ≤ C ^ 2 + C ^ 4) ∧
      ∫ x, f x * (c x * f x ^ 2 - σ * f x) ∂π = 0 ∧
      ∫ x, (c x * f x ^ 2 - σ * f x) ^ 2 ∂π = ∫ x, c x ^ 2 * f x ^ 4 ∂π - σ ^ 2 ∧
      ∫ x, c x ^ 2 ∂π ≤ C ^ 4 * ∫ x, c x ^ 2 * f x ^ 4 ∂π := by
  have hC0 : 0 < C := by linarith [h.one_le]
  have hfn (x) : ‖f x‖ ≤ C := by simpa using (h.pos_and_norm_le x).2
  have hfp (n : ℕ) (x) : ‖f x ^ n‖ ≤ C ^ n := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hfn x) n
  have hfm := h.measurable
  have b3 (x) : ‖c x * f x ^ 3‖ ≤ 1 * C ^ 3 := norm_mul_le_of_le (hc x) (hfp 3 x)
  have i3 : Integrable (fun x ↦ c x * f x ^ 3) π :=
    .of_bound (hcm.mul (hfm.pow_const 3)).aestronglyMeasurable _ (.of_forall b3)
  have i2 := (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).1 h.memLp
  have i4 : Integrable (fun x ↦ c x ^ 2 * f x ^ 4) π := by
    refine .of_bound ((hcm.pow_const 2).mul (hfm.pow_const 4)).aestronglyMeasurable (1 ^ 2 * C ^ 4)
      (.of_forall fun x ↦ norm_mul_le_of_le ?_ (hfp 4 x))
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hc x) 2
  have hσC : ‖σ‖ ≤ 1 * C ^ 3 := by
    simpa [hσ] using norm_integral_le_of_norm_le_const (μ := π) (.of_forall b3)
  refine ⟨(hcm.mul (hfm.pow_const 2)).sub (hfm.const_mul σ), fun x ↦ ?_, ?_, ?_, ?_⟩
  · calc _ ≤ ‖c x * f x ^ 2‖ + ‖σ * f x‖ := norm_sub_le (c x * f x ^ 2) (σ * f x)
      _ ≤ 1 * C ^ 2 + 1 * C ^ 3 * C :=
        add_le_add (norm_mul_le_of_le (hc x) (hfp 2 x)) (norm_mul_le_of_le hσC (hfn x))
      _ = _ := by ring
  · calc _ = ∫ x, (c x * f x ^ 3 - σ * f x ^ 2) ∂π :=
          integral_congr_ae (.of_forall fun x ↦ by ring)
      _ = 0 := by
          rw [integral_sub i3 (i2.const_mul σ), integral_const_mul, h.integral_sq, ← hσ]; ring
  · have i7 : Integrable (fun x ↦ c x ^ 2 * f x ^ 4 - 2 * σ * (c x * f x ^ 3)) π :=
      i4.sub (i3.const_mul _)
    calc _ = ∫ x, (c x ^ 2 * f x ^ 4 - 2 * σ * (c x * f x ^ 3) + σ ^ 2 * f x ^ 2) ∂π :=
          integral_congr_ae (.of_forall fun x ↦ by ring)
      _ = _ := by
          rw [integral_add i7 (i2.const_mul _), integral_sub i4 (i3.const_mul _),
            integral_const_mul, integral_const_mul, h.integral_sq, ← hσ]
          ring
  · rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _) (i4.const_mul _)
      (.of_forall fun x ↦ ?_)
    have h3 : 1 ≤ C * f x := (inv_le_iff_one_le_mul₀' hC0).1 (h.inv_le x)
    calc c x ^ 2 ≤ c x ^ 2 * (C * f x) ^ 4 :=
          le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h3)
      _ = _ := by ring

/-- Any bounded measurable solution orthogonal to `f` agrees with the chosen function. -/
@[blueprint "lem:cubic-auxiliary-unique"
  (title := /-- Uniqueness of the auxiliary function -/)
  (statement := /-- On a probability space let $k$ be a profile, \cref{def:qve-profile}, with norm at most one and Perron function $f$, \cref{def:perron-function}. A bounded measurable function $t$ with $\int ft\,d\pi=0$ and $t-\int k(\cdot,y)t(y)\,\pi(dy)=cf^2-\sigma f$ is the function of \cref{def:cubic-auxiliary}. -/)
  (proof := /-- The difference of two solutions is orthogonal to $f$ and fixed by the operator. It vanishes by \cref{prop:perron-complement-inverse}. -/)
  (latexEnv := "lemma")]
theorem IsPerronFunction.cubicAuxiliary_eq {k : X → X → ℝ} {f c t : X → ℝ} {C : ℝ} {N : ℝ≥0}
    (h : IsPerronFunction π k f C) (hk : IsProfile π k N) (hle : ‖integralOperator ℝ π k‖ ≤ 1)
    (htm : Measurable t) (htb : ∃ B, ∀ x, |t x| ≤ B) (hto : ∫ x, f x * t x ∂π = 0)
    (hte : ∀ x, t x - ∫ y, k x y * t y ∂π =
      c x * f x ^ 2 - (∫ x, c x * f x ^ 3 ∂π) * f x) : cubicAuxiliary π k f c = t := by
  have hex : ∃ t : X → ℝ, Measurable t ∧ (∃ B, ∀ x, |t x| ≤ B) ∧ ∫ x, f x * t x ∂π = 0 ∧
      ∀ x, t x - ∫ y, k x y * t y ∂π = c x * f x ^ 2 - (∫ x, c x * f x ^ 3 ∂π) * f x :=
    ⟨t, htm, htb, hto, hte⟩
  rw [cubicAuxiliary, dite_eq_left hex]
  obtain ⟨hsm, ⟨B', hsb⟩, hso, hse⟩ := hex.choose_spec
  set s := hex.choose
  obtain ⟨B, hB⟩ := htb
  have hsL : MemLp s 2 π := .of_bound hsm.aestronglyMeasurable B' (.of_forall hsb)
  have htL : MemLp t 2 π := .of_bound htm.aestronglyMeasurable B (.of_forall hB)
  have hi {u : X → ℝ} (hu : MemLp u 2 π) : Integrable (fun x ↦ f x * u x) π :=
    memLp_one_iff_integrable.1 (h.memLp.fun_mul hu)
  have hki {u : X → ℝ} (hu : MemLp u 2 π) (x) : Integrable (fun y ↦ k x y * u y) π :=
    hk.toHasL2Rows.integrable_smul hu x
  funext x
  have hdiff := h.norm_le_of_sub_eq hk hle (t := fun x ↦ ((s x - t x : ℝ) : ℂ))
    (measurable_ofReal.comp (hsm.sub htm)) ⟨B' + B, fun x ↦ by
      rw [norm_real]; exact norm_sub_le_of_le (hsb x) (hB x)⟩ (a := 0) (W := 0) ?_ (fun x ↦ ?_) x
  · rw [mul_zero, norm_real, norm_le_zero_iff] at hdiff
    exact sub_eq_zero.1 hdiff
  · have h1 : ∫ x, f x * (s x - t x) ∂π = 0 := by
      simp only [mul_sub]
      rw [integral_sub (hi hsL) (hi htL), hso, hto, sub_zero]
    rw [← ofReal_zero, ← h1, ← integral_complex_ofReal]
    simp only [ofReal_mul]
  · have h1 : ∫ y, k x y * (s y - t y) ∂π = s x - t x := by
      simp only [mul_sub]
      rw [integral_sub (hki hsL x) (hki htL x)]
      linarith [hse x, hte x]
    simp only [integralTransform, real_smul, ← ofReal_mul, integral_complex_ofReal, h1]
    simp

/-- Bounds for the auxiliary function and the numbers `σ`, `ψ`. -/
@[blueprint "lem:cubic-auxiliary-bounds"
  (title := /-- The auxiliary function and the coefficients -/)
  (statement := /-- For all $N,C$ there is $K\ge1$ with the following property. On a probability space let $k$ be a profile with bound $N$, \cref{def:qve-profile}, with Perron function $f$ with constant $C$, \cref{def:perron-function}, and operator norm $\lambda\le1$, and let $c\colon X\to[-1,1]$ be measurable. With $\sigma=\int cf^3\,d\pi$ the function $t$ of \cref{def:cubic-auxiliary} and some $\psi\ge0$ satisfy $|t|\le K$, $\int ft\,d\pi=0$, $t-Tt=cf^2-\sigma f$, $2\int cf^2t\,d\pi=\psi+\int c^2f^4\,d\pi-\sigma^2$, $\psi\le K$ and $\int c^2\,d\pi\le K(\psi+\sigma^2)$. -/)
  (proof := /-- The function $y=cf^2-\sigma f$ is orthogonal to $f$, \cref{lem:cubic-projection}. By \cref{prop:perron-real-solution,lem:cubic-auxiliary-unique}, $t$ is bounded and solves its equation. Let $\psi=2\int yt-\int y^2$. By \cref{prop:perron-quadratic-form}, $\int y^2\le4C\psi$. Use the last two assertions of \cref{lem:cubic-projection}. -/)
  (latexEnv := "lemma")]
theorem exists_forall_cubic_auxiliary (N : ℝ≥0) (C : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {k : X → X → ℝ} {f c : X → ℝ}, IsProfile π k N → IsPerronFunction π k f C →
      ‖integralOperator ℝ π k‖ ≤ 1 → Measurable c → (∀ x, |c x| ≤ 1) →
      ∃ ψ : ℝ, Measurable (cubicAuxiliary π k f c) ∧ (∀ x, |cubicAuxiliary π k f c x| ≤ K) ∧
        ∫ x, f x * cubicAuxiliary π k f c x ∂π = 0 ∧
        (∀ x, cubicAuxiliary π k f c x - ∫ y, k x y * cubicAuxiliary π k f c y ∂π =
          c x * f x ^ 2 - (∫ x, c x * f x ^ 3 ∂π) * f x) ∧
        2 * ∫ x, c x * f x ^ 2 * cubicAuxiliary π k f c x ∂π =
          ψ + ∫ x, c x ^ 2 * f x ^ 4 ∂π - (∫ x, c x * f x ^ 3 ∂π) ^ 2 ∧
        0 ≤ ψ ∧ ψ ≤ K ∧ ∫ x, c x ^ 2 ∂π ≤ K * (ψ + (∫ x, c x * f x ^ 3 ∂π) ^ 2) := by
  set K₀ := (1 + (N + |C| ^ 3) * |C|) * (|C| ^ 2 + |C| ^ 4) with hK₀
  have hp : 0 ≤ K₀ ∧ 0 ≤ 2 * |C| ^ 2 * K₀ ∧ 0 ≤ (4 * |C| + 1) * |C| ^ 4 :=
    ⟨by positivity, by positivity, by positivity⟩
  refine ⟨1 + K₀ + 2 * |C| ^ 2 * K₀ + (4 * |C| + 1) * |C| ^ 4, by linarith, ?_⟩
  intro X _ π _ k f c hk h hle hcm hc
  have hCa : |C| = C := abs_of_nonneg (by linarith [h.one_le])
  have hC0 : 0 < C := by linarith [h.one_le]
  rw [hCa] at hK₀ hp ⊢
  set σ := ∫ x, c x * f x ^ 3 ∂π with hσ
  obtain ⟨hym, hyb, hyo, e2, h2⟩ := cubic_projection h hcm hc hσ
  obtain ⟨t, htm, htb, hto, hte⟩ := h.exists_real_solution hk hle hym hyb hyo
  rw [← hK₀] at htb
  rw [h.cubicAuxiliary_eq hk hle htm ⟨_, htb⟩ hto hte]
  have hq := h.integral_sq_le hk hle htm htb hto hte
  have hfn (x) : ‖f x‖ ≤ C := by simpa using (h.pos_and_norm_le x).2
  have b6 (x) : ‖c x * f x ^ 2 * t x‖ ≤ 1 * C ^ 2 * K₀ := by
    refine norm_mul_le_of_le (norm_mul_le_of_le (hc x) ?_) (htb x)
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hfn x) 2
  have i5 : Integrable (fun x ↦ f x * t x) π :=
    .of_bound (h.measurable.mul htm).aestronglyMeasurable _ (.of_forall fun x ↦
      norm_mul_le_of_le (hfn x) (htb x))
  have i6 : Integrable (fun x ↦ c x * f x ^ 2 * t x) π :=
    .of_bound ((hcm.mul (h.measurable.pow_const 2)).mul htm).aestronglyMeasurable _ (.of_forall b6)
  have e1 : ∫ x, (c x * f x ^ 2 - σ * f x) * t x ∂π = ∫ x, c x * f x ^ 2 * t x ∂π := by
    calc _ = ∫ x, (c x * f x ^ 2 * t x - σ * (f x * t x)) ∂π :=
          integral_congr_ae (.of_forall fun x ↦ by ring)
      _ = _ := by rw [integral_sub i6 (i5.const_mul σ), integral_const_mul, hto]; ring
  have hA : 0 ≤ ∫ x, c x ^ 2 * f x ^ 4 ∂π - σ ^ 2 := e2 ▸ integral_nonneg fun x ↦ sq_nonneg _
  rw [e1, e2] at hq
  have hψ : 0 ≤ 2 * ∫ x, c x * f x ^ 2 * t x ∂π - (∫ x, c x ^ 2 * f x ^ 4 ∂π - σ ^ 2) :=
    nonneg_of_mul_nonneg_right (hA.trans hq) (by positivity)
  have h1 : ∫ x, c x * f x ^ 2 * t x ∂π ≤ C ^ 2 * K₀ := by
    refine (le_abs_self _).trans ?_
    simpa using norm_integral_le_of_norm_le_const (μ := π) (.of_forall b6)
  refine ⟨_, htm, fun x ↦ (htb x).trans (by linarith), hto, hte, by ring, hψ, by linarith, ?_⟩
  set ψ := 2 * ∫ x, c x * f x ^ 2 * t x ∂π - (∫ x, c x ^ 2 * f x ^ 4 ∂π - σ ^ 2)
  calc _ ≤ C ^ 4 * (4 * C * ψ + σ ^ 2) := h2.trans (by gcongr; linarith)
    _ ≤ C ^ 4 * ((4 * C + 1) * (ψ + σ ^ 2)) := by
        gcongr
        nlinarith [mul_nonneg hC0.le (sq_nonneg σ)]
    _ = (4 * C + 1) * C ^ 4 * (ψ + σ ^ 2) := by ring
    _ ≤ _ := by gcongr; linarith

end QVE

end

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.EdgeSize
public import ProbLib.QVE.Cubic.Regularity

import Architect
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import ProbLib.Analysis.Cubic.CubeRoot
import ProbLib.Analysis.Stieltjes.Basic
import ProbLib.QVE.Cubic.UpperHalfPlane
import ProbLib.QVE.Regularity.Density
import ProbLib.QVE.Shape.Edge
import ProbLib.QVE.Shape.LinearResponse

/-!
# Shape data of the density of states

The results on the gaps and on the intervals of the support use only a few properties of the average
`V` of the imaginary part of the extended solution, of the coefficient `σ` and of the density of states.
The structure `QVE.IsShapeData` collects them, with one constant and one radius.

## Main definitions

* `QVE.IsShapeData`

## Main statements

* `QVE.exists_forall_isShapeData`: the properties hold for a bounded solution.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.6 and Section 9.
-/

@[expose] public section

open CubicEquation MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal

namespace QVE

universe u

/-- Properties of a function `V` on the closed upper half-plane, a coefficient `σ` and a measure `μ` on the
line with density comparable to `V`. The values of `V` and `σ` at points with negative imaginary part do not
matter. -/
-- leanbrowse: supporting = shape data
@[blueprint "def:shape-data"
  (title := /-- Shape data -/)
  (statement := /-- Let $V,\sigma$ be real functions on the closed upper half-plane, $\mu$ a measure on $\mathbb R$, $0<\delta\le1$ and $C\ge1$. They are shape data if the following holds. The support of $\mu$ is a nonempty subset of $[-C,C]$, $0\le V\le C$, $V(z)>0$ if $\operatorname{Im}z>0$, $V=0$ on $\mathbb R\setminus\operatorname{supp}\mu$, and $|V(z)-V(w)|\le C|z-w|^{1/3}$. If $t\in\operatorname{supp}\mu$ then $|\sigma(t)|\le C$, and if moreover $|z-t|\le1$ then $|\sigma(z)-\sigma(t)|\le C|z-t|^{1/3}$. If $e\in\operatorname{supp}\mu$ and $V(e)=0$ then for $|w|\le\delta$, with $\Psi$ of \cref{def:edge-size} for $\Delta=|\sigma(e)|^3$, $V(e+w)\le C\Psi(|w|)$, and $V(e+w)\ge C^{-1}\Psi(|w|)$ if $\sigma(e)\operatorname{Re}w\ge0$ or $C|\sigma(e)|^3\le|w|$. If $t\in\operatorname{supp}\mu$, $V(t)\le\delta$, $|w|\le\delta$, and $\sigma(t)\operatorname{Re}w\ge0$ or $C|\sigma(t)|^3\le|w|$, then $V(t+w)\ge C^{-1}(V(t)+\Psi(|w|))$ with $\Psi$ for $\Delta=|\sigma(t)|^3$. If $0<V(t)\le\delta$ and $|\sigma(t)|\ge C\,V(t)^2$, then for all real $s$ close to $0$ and $i\in\{1,-1\}$ with $i\sigma(t)s\ge0$, $|\sigma(t)||s|\le C\,i(V(t+s)-V(t))\,V(t)(|\sigma(t)|+V(t))^2$. If $0\le p\le\frac12$, $V(t)\le B|t-z|^p$ for real $t$, and $|t-z|\ge d>0$ whenever $V(t)\ne0$, then $V(z)\le CB\,d^{p-1}\operatorname{Im}z$. If $V\ge b\ge0$ on $[s,t]$ then $\mu([s,t])\ge C^{-1}b(t-s)$. -/)]
structure IsShapeData (V σ : ℂ → ℝ) (μ : Measure ℝ) (δ C : ℝ) : Prop where
  /-- The radius is positive. -/
  delta_pos : 0 < δ
  /-- The radius is at most one. -/
  delta_le_one : δ ≤ 1
  /-- The constant is at least one. -/
  one_le : 1 ≤ C
  /-- The support is bounded. -/
  support_subset : μ.support ⊆ Icc (-C) C
  /-- The support is not empty. -/
  support_nonempty : μ.support.Nonempty
  /-- The function is non-negative. -/
  nonneg : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ V z
  /-- The function is positive in the open half-plane. -/
  pos : ∀ z : ℂ, 0 < z.im → 0 < V z
  /-- The function is bounded. -/
  le : ∀ z : ℂ, 0 ≤ z.im → V z ≤ C
  /-- The function vanishes outside the support. -/
  eq_zero : ∀ t : ℝ, t ∉ μ.support → V t = 0
  /-- The function is Hölder continuous. -/
  abs_sub_le : ∀ z w : ℂ, 0 ≤ z.im → 0 ≤ w.im → |V z - V w| ≤ C * ‖z - w‖ ^ (3⁻¹ : ℝ)
  /-- The coefficient is bounded on the support. -/
  abs_sigma_le : ∀ t : ℝ, t ∈ μ.support → |σ t| ≤ C
  /-- The coefficient is Hölder continuous near the support. -/
  abs_sigma_sub_le : ∀ t : ℝ, t ∈ μ.support → ∀ z : ℂ, 0 ≤ z.im → ‖z - t‖ ≤ 1 →
    |σ z - σ t| ≤ C * ‖z - t‖ ^ (3⁻¹ : ℝ)
  /-- The two bounds at an edge. -/
  edge : ∀ e : ℝ, e ∈ μ.support → V e = 0 → ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ δ →
    V (e + w) ≤ C * edgeSize (|σ e| ^ 3) ‖w‖ ∧
      (0 ≤ σ e * w.re ∨ C * |σ e| ^ 3 ≤ ‖w‖ → C⁻¹ * edgeSize (|σ e| ^ 3) ‖w‖ ≤ V (e + w))
  /-- The lower bound at a point of small density. -/
  le_add : ∀ t : ℝ, t ∈ μ.support → V t ≤ δ → ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ δ →
    (0 ≤ σ t * w.re ∨ C * |σ t| ^ 3 ≤ ‖w‖) →
      C⁻¹ * (V t + edgeSize (|σ t| ^ 3) ‖w‖) ≤ V (t + w)
  /-- The slope at a point of small density. -/
  slope : ∀ t : ℝ, 0 < V t → V t ≤ δ → C * V t ^ 2 ≤ |σ t| → ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ s i : ℝ,
    |s| < ω₀ → i = 1 ∨ i = -1 → 0 ≤ i * (σ t * s) →
      |σ t| * |s| ≤ C * (i * (V (t + s) - V t) * (V t * (|σ t| + V t) ^ 2))
  /-- The Poisson integral outside the support. -/
  poisson_le : ∀ (p B d : ℝ) (z : ℂ), 0 < z.im → 0 ≤ p → p ≤ 1 / 2 → 0 ≤ B → 0 < d →
    (∀ t : ℝ, V t ≤ B * ‖(t : ℂ) - z‖ ^ p) → (∀ t : ℝ, V t ≠ 0 → d ≤ ‖(t : ℂ) - z‖) →
    V z ≤ C * (B * (z.im * d ^ (p - 1)))
  /-- The measure of an interval. -/
  le_measureReal : ∀ s t b : ℝ, s ≤ t → 0 ≤ b → (∀ r ∈ Icc s t, b ≤ V r) →
    C⁻¹ * (b * (t - s)) ≤ μ.real (Icc s t)

/-- The integral of `(d + |t - x|) ^ (p - 2)`. -/
@[blueprint "lem:integral-shifted-power"
  (title := /-- A power integral on the line -/)
  (statement := /-- If $d>0$ and $p<1$, then $t\mapsto(d+|t-x|)^{p-2}$ is integrable with integral $\frac{2d^{p-1}}{1-p}$. -/)
  (proof := /-- Translate, and integrate over $(0,\infty)$ twice. -/)
  (latexEnv := "lemma")]
private theorem integrable_and_integral_rpow_abs {d p : ℝ} (hd : 0 < d) (hp : p < 1) (x : ℝ) :
    Integrable (fun t : ℝ ↦ (d + |t - x|) ^ (p - 2)) ∧
      ∫ t : ℝ, (d + |t - x|) ^ (p - 2) = 2 * (d ^ (p - 1) / (1 - p)) := by
  have h1 : ∫ t : ℝ, (d + |t - x|) ^ (p - 2) = 2 * (d ^ (p - 1) / (1 - p)) := by
    rw [integral_sub_right_eq_self (fun t : ℝ ↦ (d + |t|) ^ (p - 2)) x,
      integral_comp_abs (f := fun t ↦ (d + t) ^ (p - 2))]
    have h2 := (measurePreserving_add_left (volume : Measure ℝ) d).setIntegral_preimage_emb
      (measurableEmbedding_addLeft d) (fun t : ℝ ↦ t ^ (p - 2)) (Ioi d)
    rw [preimage_const_add_Ioi, sub_self] at h2
    rw [h2, integral_Ioi_rpow_of_lt (by linarith) hd, show p - 2 + 1 = p - 1 by ring,
      show (1 : ℝ) - p = -(p - 1) by ring, div_neg, neg_div]
  exact ⟨.of_integral_ne_zero (by
    rw [h1]
    have : 0 < 1 - p := by linarith
    positivity), h1⟩

/-- The Poisson integral of a density that vanishes near `z` and has a power bound. -/
@[blueprint "lem:poisson-power-bound"
  (title := /-- A Poisson integral with a power bound -/)
  (statement := /-- Let $\operatorname{Im}z>0$, $0\le p\le\frac12$, $B\ge0$, $d>0$, and let $f\ge0$ be measurable with $f(t)\le B|t-z|^p$ for all $t$ and $|t-z|\ge d$ where $f(t)\ne0$. Then the Poisson integral at $z$ of the measure with density $\pi^{-1}f$ is at most $16B\operatorname{Im}(z)\,d^{p-1}$. -/)
  (proof := /-- Where $f\ne0$ one has $|t-z|\ge\frac12(d+|t-\operatorname{Re}z|)$. Use \cref{lem:integral-shifted-power}. -/)
  (latexEnv := "lemma")]
private theorem integral_poisson_withDensity_le {f : ℝ → ℝ} (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    {p B d : ℝ} {z : ℂ} (hz : 0 < z.im) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hB : 0 ≤ B) (hd : 0 < d)
    (h : ∀ t : ℝ, f t ≤ B * ‖(t : ℂ) - z‖ ^ p) (h0 : ∀ t : ℝ, f t ≠ 0 → d ≤ ‖(t : ℂ) - z‖) :
    ∫ t, z.im / ((t - z.re) ^ 2 + z.im ^ 2)
        ∂(volume.withDensity fun t ↦ ENNReal.ofReal (Real.pi⁻¹ * f t)) ≤
      16 * (B * (z.im * d ^ (p - 1))) := by
  have hπ : (0 : ℝ) < Real.pi⁻¹ := inv_pos.2 Real.pi_pos
  have hπ1 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  obtain ⟨hi, he⟩ := integrable_and_integral_rpow_abs hd (show p < 1 by linarith) z.re
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _ ↦ by simp)]
  have hpt (t : ℝ) : (ENNReal.ofReal (Real.pi⁻¹ * f t)).toReal •
      (z.im / ((t - z.re) ^ 2 + z.im ^ 2)) ≤ 4 * B * z.im * (d + |t - z.re|) ^ (p - 2) := by
    rw [ENNReal.toReal_ofReal (mul_nonneg hπ.le (hf0 t)), smul_eq_mul]
    have hr : 0 < d + |t - z.re| := by positivity
    rcases eq_or_ne (f t) 0 with h1 | h1
    · rw [h1, mul_zero, zero_mul]; positivity
    set n := ‖(t : ℂ) - z‖
    have hn : d ≤ n := h0 t h1
    have hn0 : 0 < n := hd.trans_le hn
    have hn2 : (t - z.re) ^ 2 + z.im ^ 2 = n ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
    have hn3 : |t - z.re| ≤ n := by simpa using abs_re_le_norm ((t : ℂ) - z)
    have h2 : n ^ (p - 2) ≤ 4 * (d + |t - z.re|) ^ (p - 2) := by
      calc n ^ (p - 2) ≤ (2⁻¹ * (d + |t - z.re|)) ^ (p - 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = 2⁻¹ ^ (p - 2) * (d + |t - z.re|) ^ (p - 2) := Real.mul_rpow (by norm_num) hr.le
        _ ≤ 4 * (d + |t - z.re|) ^ (p - 2) := by
          gcongr
          rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
          calc (2 : ℝ) ^ (-(p - 2)) ≤ 2 ^ ((2 : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
            _ = 4 := by rw [Real.rpow_natCast]; norm_num
    calc Real.pi⁻¹ * f t * (z.im / ((t - z.re) ^ 2 + z.im ^ 2))
        ≤ 1 * (B * n ^ p) * (z.im / n ^ 2) := by
          rw [hn2]
          exact mul_le_mul_of_nonneg_right (mul_le_mul hπ1 (h t) (hf0 t) zero_le_one)
            (by positivity)
      _ = B * z.im * n ^ (p - 2) := by rw [Real.rpow_sub hn0, Real.rpow_two]; ring
      _ ≤ B * z.im * (4 * (d + |t - z.re|) ^ (p - 2)) := by gcongr
      _ = _ := by ring
  refine (integral_mono_of_nonneg (.of_forall fun t ↦ ?_) (hi.const_mul _)
    (.of_forall hpt)).trans ?_
  · exact smul_nonneg ENNReal.toReal_nonneg (by positivity)
  rw [integral_const_mul, he]
  have h3 : d ^ (p - 1) / (1 - p) ≤ 2 * d ^ (p - 1) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 < d ^ (p - 1) := by positivity
    nlinarith
  calc _ ≤ 4 * B * z.im * (2 * (2 * d ^ (p - 1))) := by gcongr
    _ = _ := by ring

/-- Two-sided bounds, the lower one under a condition, hold with every larger constant. -/
@[blueprint "lem:two-sided-larger-constant"
  (title := /-- Two-sided bounds with a larger constant -/)
  (statement := /-- Let $1\le C'\le C$, $e,q\ge0$, and let $p$ be a statement. If $v\le C'e$, and $e\le C'v$ whenever $p$ or $C'q\le r$, then the same holds with $C$ in place of $C'$. -/)
  (proof := /-- Clear. -/)
  (latexEnv := "lemma")]
private theorem two_sided_mono {C' C e q r v : ℝ} {p : Prop} (h1 : 1 ≤ C') (hC : C' ≤ C)
    (he : 0 ≤ e) (hq : 0 ≤ q) (h : v ≤ C' * e ∧ (p ∨ C' * q ≤ r → C'⁻¹ * e ≤ v)) :
    v ≤ C * e ∧ (p ∨ C * q ≤ r → C⁻¹ * e ≤ v) := by
  refine ⟨h.1.trans (by gcongr), fun h4 ↦ le_trans ?_ (h.2 (h4.imp_right fun h5 ↦
    le_trans (by gcongr) h5))⟩
  gcongr

/-- An upper bound of a nonnegative number holds with every larger constant. -/
@[blueprint "lem:upper-larger-constant"
  (title := /-- An upper bound with a larger constant -/)
  (statement := /-- Let $a\ge0$ and $0<c\le c^\prime$. If $a\le cx$, then $a\le c^\prime x$. -/)
  (proof := /-- Here $x\ge0$. -/)
  (latexEnv := "lemma")]
private theorem le_mul_of_le_mul {a x c c' : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hcc : c ≤ c')
    (h : a ≤ c * x) : a ≤ c' * x :=
  h.trans (mul_le_mul_of_nonneg_right hcc ((mul_nonneg_iff_of_pos_left hc).1 (ha.trans h)))

section Bounded

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
  {S : X → X → ℝ} {M : ℝ≥0} {a : X → ℝ} {A Φ C₁ : ℝ} {ρ : ℝ≥0∞} {L : ℕ}

/-- The extended solution at a point is a Poisson integral of its boundary values. -/
@[blueprint "lem:extended-solution-poisson"
  (title := /-- The solution as a Poisson integral -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Then for $\operatorname{Im}z>0$ the imaginary part of $\hat m_x(z)$, \cref{def:qve-extended-solution}, is the Poisson integral at $z$ of the measure with density $\pi^{-1}\operatorname{Im}\hat m_x$ on the line. -/)
  (proof := /-- Use \cref{thm:qve-density-extended,lem:stieltjes-im}. The Stieltjes representation is \cref{thm:qve-representation}, with \cref{lem:profile-kernel-finite,lem:qve-extended-solution-eq}. -/)
  (latexEnv := "lemma")]
private theorem im_extendedSolution_eq_integral (hQ : HasBoundedSolution π S a M A ρ L Φ) (x : X)
    {z : ℂ} (hz : 0 < z.im) :
    (extendedSolution (profileKernel π S) a z x).im =
      ∫ t, z.im / ((t - z.re) ^ 2 + z.im ^ 2) ∂(volume.withDensity fun t : ℝ ↦
        ENNReal.ofReal (Real.pi⁻¹ * (extendedSolution (profileKernel π S) a t x).im)) := by
  have := hQ.isProfile.isFiniteKernel
  have hx := spectralMeasure_eq_withDensity_spectralDensity hQ x
  simp only [spectralDensity] at hx
  rw [← hx,
    ← im_resolventTransform, resolventTransform_spectralMeasure hQ.measurable hz,
    extendedSolution_of_im_pos hQ.measurable hz]

/-- The density of states of an interval on which the solution is bounded below. -/
@[blueprint "lem:density-of-states-lower"
  (title := /-- The mass of an interval -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Suppose that $\operatorname{Im}\hat m_x(z)$ and $V(z)=\int\operatorname{Im}\hat m(z)\,d\pi$ are comparable with constant $C_1\ge1$ for $\operatorname{Im}z\ge0$. If $V\ge b\ge0$ on $[s,t]$, then the density of states, \cref{def:density-of-states}, of $[s,t]$ is at least $\frac{b(t-s)}{4C_1}$. -/)
  (proof := /-- The density of the spectral measure at $x$ is $\pi^{-1}\operatorname{Im}\hat m_x$ by \cref{thm:qve-density-extended}, and it is at least $\frac b{4C_1}$ on $[s,t]$. -/)
  (latexEnv := "lemma")]
private theorem le_measureReal_densityOfStates (hQ : HasBoundedSolution π S a M A ρ L Φ)
    (hC₁ : 1 ≤ C₁) (hbd : ∀ {z : ℂ}, 0 ≤ z.im → ∀ x,
      1 ≤ C₁ * ((1 + ‖z‖) * ‖extendedSolution (profileKernel π S) a z x‖) ∧
      (1 + ‖z‖) * ‖extendedSolution (profileKernel π S) a z x‖ ≤ C₁ ∧
      ∫ y, (extendedSolution (profileKernel π S) a z y).im ∂π ≤
        C₁ * (extendedSolution (profileKernel π S) a z x).im ∧
      (extendedSolution (profileKernel π S) a z x).im ≤
        C₁ * ∫ y, (extendedSolution (profileKernel π S) a z y).im ∂π)
    {s t b : ℝ} (hb0 : 0 ≤ b)
    (h : ∀ r ∈ Icc s t, b ≤ ∫ x, (extendedSolution (profileKernel π S) a r x).im ∂π) :
    (4 * C₁)⁻¹ * (b * (t - s)) ≤ (densityOfStates (profileKernel π S) a π).real (Icc s t) := by
  have hC0 : 0 < C₁ := by linarith
  have h1 : ENNReal.ofReal ((4 * C₁)⁻¹ * (b * (t - s))) ≤
      densityOfStates (profileKernel π S) a π (Icc s t) := by
    rw [densityOfStates, Measure.bind_apply measurableSet_Icc (Kernel.aemeasurable _)]
    calc ENNReal.ofReal ((4 * C₁)⁻¹ * (b * (t - s)))
        = ∫⁻ _ : X, ENNReal.ofReal ((4 * C₁)⁻¹ * (b * (t - s))) ∂π := by simp
      _ ≤ _ := lintegral_mono fun x ↦ ?_
    rw [spectralMeasure_eq_withDensity_spectralDensity hQ x,
      withDensity_apply _ measurableSet_Icc]
    calc ENNReal.ofReal ((4 * C₁)⁻¹ * (b * (t - s)))
        = ∫⁻ _ in Icc s t, ENNReal.ofReal ((4 * C₁)⁻¹ * b) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ _ := setLIntegral_mono' measurableSet_Icc fun r hr ↦ ENNReal.ofReal_le_ofReal ?_
    have h2 : C₁⁻¹ * b ≤ (extendedSolution (profileKernel π S) a r x).im := by
      rw [inv_mul_le_iff₀ hC0]
      exact (h r hr).trans (hbd (z := r) (by simp) x).2.2.1
    calc (4 * C₁)⁻¹ * b = 4⁻¹ * (C₁⁻¹ * b) := by rw [mul_inv]; ring
      _ ≤ _ := mul_le_mul (inv_anti₀ Real.pi_pos Real.pi_le_four) h2 (by positivity) (by positivity)
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h1

/-- The average of the imaginary part is at most the bound of the solution. -/
@[blueprint "lem:average-im-bounded"
  (title := /-- The average of the imaginary part is bounded -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Then $\int\operatorname{Im}\hat m(z)\,d\pi\le|\Phi|$ for $\operatorname{Im}z\ge0$, \cref{def:qve-extended-solution}. -/)
  (proof := /-- The extended solution has the same bound. The extended solution solves the equation and is integrable, \cref{thm:qve-extended-solves,lem:qve-perturbed-integrable}. -/)
  (latexEnv := "lemma")]
private theorem integral_im_le_abs (hQ : HasBoundedSolution π S a M A ρ L Φ)
    {z : ℂ} (hz : 0 ≤ z.im) :
    ∫ x, (extendedSolution (profileKernel π S) a z x).im ∂π ≤ |Φ| := by
  have hm := isBoundedSolution_extendedSolution hQ trivial hz
  calc ∫ x, (extendedSolution (profileKernel π S) a z x).im ∂π ≤ ∫ _, Φ ∂π :=
        integral_mono (hm.integrable π).im (integrable_const _) fun x ↦
          ((le_abs_self _).trans (abs_im_le_norm _)).trans (hm.norm_le x)
    _ = Φ := by simp
    _ ≤ |Φ| := le_abs_self Φ

/-- The support of the density of states is bounded. -/
-- leanbrowse: supporting = shape data
@[blueprint "lem:density-of-states-support-interval"
  (title := /-- The support is bounded -/)
  (statement := /-- Let $S$ be a profile with bound $M$, \cref{def:qve-profile}, and let $a$ be measurable with $|a|\le A$. The support of the density of states, \cref{def:density-of-states}, is contained in $[-R,R]$ for $R=|A|+2\sqrt M$. -/)
  (proof := /-- This is \cref{cor:density-of-states-support}. The mass of the kernel is bounded by \cref{lem:profile-kernel-finite,lem:profile-kernel-mass}. -/)
  (latexEnv := "lemma")]
theorem support_densityOfStates_subset (hS : IsProfile π S M) (ham : Measurable a)
    (ha : ∀ x, |a x| ≤ A) : (densityOfStates (profileKernel π S) a π).support ⊆
      Icc (-(|A| + 2 * √M)) (|A| + 2 * √M) := by
  have := hS.isFiniteKernel
  refine Measure.support_subset_of_isClosed isClosed_Icc (mem_ae_iff.mpr ?_)
  exact densityOfStates_compl_Icc ham (fun x ↦ (ha x).trans (le_abs_self A))
    (fun x ↦ ENNReal.toReal_le_coe_of_le_coe (hS.profileKernel_univ_le x)) π

/-- The Poisson integral of the average of the imaginary part. -/
@[blueprint "lem:average-im-poisson"
  (title := /-- The average outside the support -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Suppose that $\operatorname{Im}\hat m_x(z)$ and $V(z)=\int\operatorname{Im}\hat m(z)\,d\pi$ are comparable with constant $C_1\ge1$ for $\operatorname{Im}z\ge0$. Let $\operatorname{Im}z>0$, $0\le p\le\frac12$, $B\ge0$, $d>0$, $V(t)\le B|t-z|^p$ for all real $t$ and $|t-z|\ge d$ where $V(t)\ne0$. Then $V(z)\le16C_1^2B\operatorname{Im}(z)\,d^{p-1}$. -/)
  (proof := /-- Apply \cref{lem:poisson-power-bound} to $\operatorname{Im}\hat m_x$ for one $x$, with \cref{lem:extended-solution-poisson}. The extended solution solves the equation by \cref{thm:qve-extended-solves}, and it is continuous by \cref{thm:qve-extended-holder}. -/)
  (latexEnv := "lemma")]
private theorem integral_im_le_of_le_rpow (hQ : HasBoundedSolution π S a M A ρ L Φ)
    (hC₁ : 1 ≤ C₁) (hbd : ∀ {z : ℂ}, 0 ≤ z.im → ∀ x,
      1 ≤ C₁ * ((1 + ‖z‖) * ‖extendedSolution (profileKernel π S) a z x‖) ∧
      (1 + ‖z‖) * ‖extendedSolution (profileKernel π S) a z x‖ ≤ C₁ ∧
      ∫ y, (extendedSolution (profileKernel π S) a z y).im ∂π ≤
        C₁ * (extendedSolution (profileKernel π S) a z x).im ∧
      (extendedSolution (profileKernel π S) a z x).im ≤
        C₁ * ∫ y, (extendedSolution (profileKernel π S) a z y).im ∂π)
    {p B d : ℝ} {z : ℂ} (hz : 0 < z.im) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hB : 0 ≤ B) (hd : 0 < d)
    (h : ∀ t : ℝ, ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π ≤ B * ‖(t : ℂ) - z‖ ^ p)
    (h0 : ∀ t : ℝ, ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π ≠ 0 →
      d ≤ ‖(t : ℂ) - z‖) :
    ∫ x, (extendedSolution (profileKernel π S) a z x).im ∂π ≤
      16 * C₁ ^ 2 * (B * (z.im * d ^ (p - 1))) := by
  obtain ⟨x₀⟩ : Nonempty X := π.nonempty_of_neZero
  have hm {z : ℂ} (hz : 0 ≤ z.im) := isBoundedSolution_extendedSolution hQ trivial hz
  obtain ⟨H, hH⟩ := exists_forall_holderOnWith_extendedSolution M A Φ ρ L
  have hu : Measurable fun t : ℝ ↦ (extendedSolution (profileKernel π S) a t x₀).im :=
    (continuous_im.comp_continuousOn ((hH hQ x₀).continuousOn (by positivity))
      |>.comp_continuous continuous_ofReal fun t ↦ by simp).measurable
  have h1 (t : ℝ) := (hbd (z := t) (by simp) x₀).2.2
  have h2 := integral_poisson_withDensity_le hu (fun t ↦ (hm (z := t) (by simp)).im_nonneg x₀)
    hz hp0 hp1 (show 0 ≤ C₁ * B by positivity) hd
    (fun t ↦ (h1 t).2.trans (by rw [mul_assoc]; gcongr; exact h t))
    fun t ht ↦ h0 t fun h3 ↦ ht (le_antisymm ((h1 t).2.trans (by rw [h3, mul_zero]))
      ((hm (z := t) (by simp)).im_nonneg x₀))
  rw [← im_extendedSolution_eq_integral hQ x₀ hz] at h2
  calc _ ≤ C₁ * (16 * (C₁ * B * (z.im * d ^ (p - 1)))) :=
        (hbd hz.le x₀).2.2.1.trans (by gcongr)
    _ = 16 * C₁ ^ 2 * (B * (z.im * d ^ (p - 1))) := by ring

end Bounded

/-- **Shape data of a bounded solution.** The constants depend only on the parameters of the
equation. -/
-- leanbrowse: supporting = shape data
@[blueprint "thm:shape-data-exists"
  (title := /-- Shape data of a bounded solution -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there are $\delta>0$ and $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Then $V(z)=\int\operatorname{Im}\hat m(z)\,d\pi$, \cref{def:qve-extended-solution}, the function $\sigma$ of \cref{def:shape-sigma} and the density of states, \cref{def:density-of-states}, are shape data with $\delta$ and $C$, \cref{def:shape-data}. -/)
  (proof := /-- The support is bounded by \cref{lem:density-of-states-support-interval}, and $V$ and $\sigma$ by \cref{lem:average-im-bounded,lem:shape-sigma-bounded}. The bounds near edges and points of small density are \cref{thm:solution-near-edge,thm:solution-lower-bound,thm:density-slope}, with a larger constant by \cref{lem:two-sided-larger-constant,lem:upper-larger-constant}. The Hölder bounds are \cref{thm:qve-extended-holder,lem:qve-average-holder,thm:saturated-holder}, and $V=0$ outside the support by \cref{prop:density-of-states-support}. By \cref{prop:qve-bounds}, $V$ is comparable to $\operatorname{Im}\hat m_x$, so that the last two properties are \cref{lem:average-im-poisson,lem:density-of-states-lower}. In the open half-plane $V>0$ by \cref{thm:qve-solution-spec,lem:qve-extended-solution-eq,lem:qve-solution-average-pos,lem:profile-kernel-finite}. On the line $\operatorname{Im}\hat m\ge0$ by \cref{thm:qve-extended-solves}. The function $\Psi$ is non-negative by \cref{lem:edge-size-pow}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_isShapeData (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      IsShapeData (fun z ↦ ∫ x, (extendedSolution (profileKernel π S) a z x).im ∂π)
        (shapeSigma π S a) (densityOfStates (profileKernel π S) a π) δ C := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_forall_isBoundedSolution_bounds.{u} M A Φ ρ L
  obtain ⟨H, hH⟩ := exists_forall_holderOnWith_extendedSolution.{u} M A Φ ρ L
  set R := |A| + 2 * √M
  have hR : 0 ≤ R := by positivity
  obtain ⟨δ₂, C₂, hδ₂, hC₂, hedge⟩ := exists_forall_integral_im_comparable_edge.{u} M A Φ R ρ L
  obtain ⟨ε₃, δ₃, C₃, hε₃, hδ₃, hC₃, hlow⟩ := exists_forall_le_integral_im.{u} M A Φ R ρ L
  obtain ⟨ε₅, C₅, hε₅, hC₅, hslope⟩ := exists_forall_slope.{u} M A Φ R ρ L
  obtain ⟨C₄, hC₄, hsig⟩ := exists_forall_abs_saturated_sub_le.{u} M A Φ (R + 1) ρ L
  obtain ⟨C₆, hC₆, hsb⟩ := exists_forall_abs_shapeSigma_le.{u} M A Φ R ρ L
  obtain ⟨hH0, hC₁0, hΦ⟩ : 0 ≤ (H : ℝ) ∧ 0 ≤ C₁ ^ 2 ∧ 0 ≤ |Φ| := by simp [sq_nonneg]
  -- Take a common radius for the edge, small-density and slope estimates.
  set C := 16 * C₁ ^ 2 + 4 * C₁ + H + |Φ| + R + C₂ + C₃ + C₄ + C₅ + C₆
  set δ := min (min 1 δ₂) (min (min ε₃ ε₅) δ₃)
  have hd : δ ≤ min (min 1 δ₂) (min (min ε₃ ε₅) δ₃) := le_rfl
  simp only [le_min_iff] at hd
  obtain ⟨⟨hd1, hdEdge⟩, ⟨⟨hdLow, hdSlope⟩, hdStep⟩⟩ := hd
  refine ⟨δ, C, by positivity, by linarith,
    fun {X _ π _ S a} hQ ↦ ?_⟩
  have := hQ.isProfile.isFiniteKernel
  have hsub := support_densityOfStates_subset hQ.isProfile hQ.measurable hQ.abs_le
  have hn {t : ℝ} (ht : t ∈ (densityOfStates (profileKernel π S) a π).support) : ‖(t : ℂ)‖ ≤ R :=
    (norm_real t).trans_le (abs_le.2 (hsub ht))
  have hm {z : ℂ} (hz : 0 ≤ z.im) := isBoundedSolution_extendedSolution hQ trivial hz
  have hV (z : ℂ) (hz : 0 ≤ z.im) :
      0 ≤ ∫ x, (extendedSolution (profileKernel π S) a z x).im ∂π :=
    integral_nonneg (hm hz).im_nonneg
  exact {
    delta_pos := by positivity
    delta_le_one := hd1
    one_le := by linarith
    support_subset := hsub.trans (Icc_subset_Icc (by linarith) (by linarith))
    support_nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)
    nonneg := hV
    le z hz := (integral_im_le_abs hQ hz).trans (by linarith)
    abs_sigma_le t ht := (hsb hQ t trivial (by simp) (hn ht)).trans (by linarith)
    pos z hz := by
      rw [extendedSolution_of_im_pos hQ.measurable hz]
      exact (isSolution_solution (profileKernel π S) hQ.measurable hz).integral_im_pos π
    eq_zero t ht := by
      rw [support_densityOfStates_eq_closure hQ] at ht
      exact le_antisymm (not_lt.1 fun h ↦ ht (subset_closure h)) (hV t (by simp))
    abs_sub_le z w hz hw := by
      have h3 := (holderOnWith_integral_im_extendedSolution hQ
        (hH hQ)).dist_le ⟨trivial, hz⟩ ⟨trivial, hw⟩
      rw [Real.dist_eq, dist_eq_norm] at h3
      exact h3.trans (by simp only [NNReal.coe_inv, NNReal.coe_ofNat]; gcongr; linarith)
    abs_sigma_sub_le t ht z hz hzt := by
      have h3 : ‖z‖ ≤ R + 1 := by linarith [norm_sub_norm_le z t, hn ht]
      exact (hsig hQ z t trivial trivial hz (by simp) h3 (by linarith [hn ht])).2.2.trans
        (by gcongr; linarith)
    edge e he hve w hw hwδ := by
      exact two_sided_mono hC₂ (by linarith) (edgeSize_nonneg_and_pow (by positivity)
        (norm_nonneg w)).1 (by positivity) (hedge hQ e (abs_le.2 (hsub he)) he hve w hw
          (hwδ.trans hdEdge))
    le_add t ht htδ w hw hwδ hor := by
      have hσ3 : 0 ≤ |shapeSigma π S a t| ^ 3 := by positivity
      refine le_trans ?_ (hlow hQ t (abs_le.2 (hsub ht)) ht
        (htδ.trans hdLow) w hw (hwδ.trans hdStep)
        (hor.imp_right fun h ↦ (mul_le_mul_of_nonneg_right (by linarith) hσ3).trans h))
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith))
        (add_nonneg (hV t (by simp)) (edgeSize_nonneg_and_pow hσ3 (norm_nonneg w)).1)
    slope t ht htδ hσ := by
      have hts := (support_densityOfStates_eq_closure hQ).ge (subset_closure ht)
      obtain ⟨ω₀, hω₀, h1⟩ := hslope hQ t (abs_le.2 (hsub hts)) ht
        (htδ.trans hdSlope)
        ((mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans hσ)
      exact ⟨ω₀, hω₀, fun s i hs hi his ↦ le_mul_of_le_mul (by positivity) (by linarith)
        (by linarith) (h1 s i hs hi his)⟩
    poisson_le p B d z hz hp0 hp1 hB hd h h0 := by
      exact (integral_im_le_of_le_rpow hQ hC₁
        (fun hz ↦ hbd hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le (hm hz)) hz hp0
        hp1 hB hd h h0).trans (by gcongr; linarith)
    le_measureReal s t b hst hb0 h := by
      refine le_trans ?_ (le_measureReal_densityOfStates hQ hC₁
        (fun hz ↦ hbd hQ.isProfile hQ.isUniformlyPrimitive hQ.abs_le (hm hz)) hb0 h)
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith))
        (mul_nonneg hb0 (by linarith))
  }

namespace IsShapeData

variable {V σ : ℂ → ℝ} {μ : Measure ℝ} {δ C : ℝ}

/-- The function is continuous on the line. -/
-- leanbrowse: supporting = shape data
@[blueprint "lem:shape-data-continuous"
  (title := /-- Continuity on the line -/)
  (statement := /-- For shape data, \cref{def:shape-data}, the restriction of $V$ to $\mathbb R$ is continuous. -/)
  (proof := /-- It has a Hölder bound at every point. Use \cref{lem:continuous-of-cube-root}. -/)
  (latexEnv := "lemma")]
theorem continuous (h : IsShapeData V σ μ δ C) : Continuous fun t : ℝ ↦ V t := by
  refine continuous_iff_continuousAt.2 fun t ↦ (continuousWithinAt_univ _ _).1
    (continuousWithinAt_of_norm_sub_le (C := C) (.of_forall fun s ↦ ?_))
  have := h.abs_sub_le s t (by simp) (by simp)
  rwa [← ofReal_sub, norm_real] at this

/-- The coefficient is continuous on the support. -/
-- leanbrowse: supporting = shape data
@[blueprint "lem:shape-data-sigma-continuous"
  (title := /-- Continuity of the coefficient on the support -/)
  (statement := /-- For shape data, \cref{def:shape-data}, the restriction of $\sigma$ to $\operatorname{supp}\mu$ is continuous. -/)
  (proof := /-- It has a Hölder bound at every point of the support. Use \cref{lem:continuous-of-cube-root}. -/)
  (latexEnv := "lemma")]
theorem continuousOn_sigma (h : IsShapeData V σ μ δ C) :
    ContinuousOn (fun t : ℝ ↦ σ t) μ.support := by
  refine fun t ht ↦ ContinuousAt.continuousWithinAt ((continuousWithinAt_univ _ _).1
    (continuousWithinAt_of_norm_sub_le (C := C) ?_))
  rw [nhdsWithin_univ]
  filter_upwards [Metric.closedBall_mem_nhds t one_pos] with s hs
  have h1 : ‖(s : ℂ) - t‖ ≤ 1 := by rwa [← ofReal_sub, norm_real, ← dist_eq_norm]
  have := h.abs_sigma_sub_le t ht s (by simp) h1
  rwa [← ofReal_sub, norm_real] at this

/-- **A short gap next to an edge.** If the function vanishes at `e` and at `e + s`, then `s` has the sign
opposite to `σ e`, and `|s|` is less than a multiple of `|σ e| ^ 3`. In particular there is no such `s` if
`σ e = 0`. -/
-- leanbrowse: supporting = shape data
@[blueprint "lem:shape-data-short-gap"
  (title := /-- Position of a zero next to an edge -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $e\in\operatorname{supp}\mu$, $V(e)=V(e+s)=0$ and $0<|s|\le\delta$. Then $\sigma(e)s<0$ and $|s|<C|\sigma(e)|^3$. -/)
  (proof := /-- Otherwise $V(e+s)\ge C^{-1}\Psi(|s|)>0$ with the function of \cref{def:edge-size}. -/)
  (latexEnv := "lemma")]
theorem sigma_mul_neg_and_abs_lt (h : IsShapeData V σ μ δ C) {e s : ℝ} (he : e ∈ μ.support)
    (hv : V e = 0) (hs0 : s ≠ 0) (hsδ : |s| ≤ δ) (hs : V (e + s) = 0) :
    σ e * s < 0 ∧ |s| < C * |σ e| ^ 3 := by
  have hn : ‖(s : ℂ)‖ = |s| := norm_real s
  have h1 := (h.edge e he hv s (by simp) (hn.trans_le hsδ)).2
  rw [hs, hn, ofReal_re] at h1
  by_contra! hc
  have hs' := abs_pos.2 hs0
  have h2 := h1 (by
    rcases lt_or_ge (σ e * s) 0 with h3 | h3
    · exact .inr (hc h3)
    · exact .inl h3)
  refine absurd h2 (not_le.2 (mul_pos (inv_pos.2 (by linarith [h.one_le])) ?_))
  rw [edgeSize]
  positivity

/-- Points at which the function is not zero belong to the support. -/
-- leanbrowse: supporting = shape data
@[blueprint "lem:shape-data-mem-support"
  (title := /-- Points of the support -/)
  (statement := /-- For shape data, \cref{def:shape-data}, $V(t)\ne0$ implies $t\in\operatorname{supp}\mu$. -/)
  (proof := /-- Clear. -/)
  (latexEnv := "lemma")]
theorem mem_of_ne_zero (h : IsShapeData V σ μ δ C) {t : ℝ} (ht : V t ≠ 0) :
    t ∈ μ.support := not_not.1 fun h1 ↦ ht (h.eq_zero t h1)

/-- The support next to an edge, on the side given by the sign of `σ`. -/
-- leanbrowse: supporting = shape data
@[blueprint "lem:shape-data-side"
  (title := /-- The support next to an edge -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $e\in\operatorname{supp}\mu$, $V(e)=0$, $|s|\le\delta$ and $\sigma(e)s\ge0$. Then $e+s\in\operatorname{supp}\mu$. -/)
  (proof := /-- Otherwise $V(e+s)=0$, which contradicts \cref{lem:shape-data-short-gap}. Use \cref{lem:shape-data-mem-support}. -/)
  (latexEnv := "lemma")]
theorem add_mem_support (h : IsShapeData V σ μ δ C) {e s : ℝ} (he : e ∈ μ.support)
    (hv : V e = 0) (hs : |s| ≤ δ) (hσ : 0 ≤ σ e * s) : e + s ∈ μ.support := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rwa [add_zero]
  refine h.mem_of_ne_zero fun h1 ↦ ?_
  exact absurd (h.sigma_mul_neg_and_abs_lt he hv hs0 hs (by exact_mod_cast h1)).1 (not_lt.2 hσ)

end IsShapeData

end QVE

end

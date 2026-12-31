/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Shape.SolutionBranch

import Architect
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The solution in terms of the bad component

Near a real point of small density the changes in all components have the same
leading shape up to positive factors. We project the increment onto the Perron
direction and bound the remainder. Taking imaginary parts transfers the expansion
to the densities.

## Main statements

* `QVE.exists_forall_norm_extendedSolution_sub_le`: the expansion, uniformly in `x`.
* `QVE.exists_forall_abs_im_sub_mul_le`: from the shape of `Θ` to the shape of the density.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Proposition 8.2 and Chapter 9.
-/

public section

open MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal

namespace QVE

universe u

/-- **The solution in terms of the bad component.** The constants depend only on the parameters of the
equation, and the bound holds for all `x`. -/
@[blueprint "thm:solution-component-expansion"
  (title := /-- The solution in terms of the bad component -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there are $\varepsilon,\delta>0$ and $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $\tau_0\in[-R,R]$ with $\int\operatorname{Im}\hat m(\tau_0)\,d\pi\le\varepsilon$, \cref{def:qve-extended-solution}. Let $f$ be the function of \cref{def:saturated-perron} at $\tau_0$, $\alpha$ the number of \cref{def:qve-cubic-alpha} and $\Theta$ the function of \cref{def:shape-component}. Then $C^{-1}\le|\hat m_x(\tau_0)|f_x\le C$ for all $x$, and for $\operatorname{Im}w\ge0$, $|w|\le\delta$ and all $x$, \[\bigl|\hat m_x(\tau_0+w)-\hat m_x(\tau_0)-\Theta(w)|\hat m_x(\tau_0)|f_x\bigr|\le C\bigl(|\Theta(w)|^2+\alpha|\Theta(w)|+|w|\bigr).\] -/)
  (proof := /-- By \cref{thm:qve-extended-solves,lem:qve-shifted-parameter}, $\hat m(\tau_0+w)$ solves the equation at $\tau_0$ with the constant error $w$, and it is close to $\hat m(\tau_0)$ by \cref{thm:qve-extended-holder,lem:cube-root-small}. Use the cubic expansion of \cref{thm:qve-cubic-expansion-boundary}, \cref{def:qve-cubic-expansion}, and $|b-f|\le C\alpha$ for the bad direction $b$. The bounds of the factor are \cref{prop:saturated-perron-uniform}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_extendedSolution_sub_le (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ ε δ C : ℝ, 0 < ε ∧ 0 < δ ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ τ₀ : ℝ, |τ₀| ≤ R → ∫ x, (extendedSolution (profileKernel π S) a τ₀ x).im ∂π ≤ ε →
        (∀ x, C⁻¹ ≤ ‖extendedSolution (profileKernel π S) a τ₀ x‖ * saturatedPerron π S a τ₀ x ∧
          ‖extendedSolution (profileKernel π S) a τ₀ x‖ * saturatedPerron π S a τ₀ x ≤ C) ∧
        ∀ w : ℂ, 0 ≤ w.im → ‖w‖ ≤ δ → ∀ x,
          ‖extendedSolution (profileKernel π S) a (τ₀ + w) x -
              extendedSolution (profileKernel π S) a τ₀ x - shapeComponent π S a τ₀ w *
                (‖extendedSolution (profileKernel π S) a τ₀ x‖ * saturatedPerron π S a τ₀ x)‖ ≤
            C * (‖shapeComponent π S a τ₀ w‖ ^ 2 +
              cubicAlpha π (extendedSolution (profileKernel π S) a τ₀) (saturatedPerron π S a τ₀) *
                ‖shapeComponent π S a τ₀ w‖ + ‖w‖) := by
  obtain ⟨ε, C₀, hε, hC₀, hex⟩ :=
    exists_forall_isCubicExpansion_extendedSolution.{u} M A Φ R ρ L
  obtain ⟨C₁, hC₁, hpf⟩ := exists_forall_isPerronFunction_saturatedPerron.{u} M A Φ R ρ L
  obtain ⟨H, hH⟩ := exists_forall_holderOnWith_extendedSolution.{u} M A Φ ρ L
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := exists_forall_mul_rpow_le H (inv_pos.2 (zero_lt_one.trans_le hC₀))
  have hC₀0 : 0 < C₀ := by linarith
  have hC₁0 : 0 < C₁ := by linarith
  have hΦC : 0 ≤ |Φ| * C₁ := by positivity
  have hΦC₀ : 0 ≤ |Φ| * C₀ := by positivity
  refine ⟨ε, δ, C₀ + C₁ ^ 2 + |Φ| * C₁ + |Φ| * C₀, hε, hδ0, by nlinarith, ?_⟩
  intro X _ π _ S a hQ τ₀ hτR hv
  have hτR' : ‖(τ₀ : ℂ)‖ ≤ R := by rwa [norm_real, Real.norm_eq_abs]
  obtain ⟨b, t, μ₁, μ₂, μ₃, h⟩ := hex hQ τ₀ trivial (by simp) hτR' hv
  obtain ⟨hc, hf⟩ := hpf hQ τ₀ trivial (by simp) hτR'
  have hm := isBoundedSolution_extendedSolution hQ trivial (z := τ₀) (by simp)
  have hΦ (x) := (hm.norm_le x).trans (le_abs_self Φ)
  refine ⟨fun x ↦ ⟨?_, ?_⟩, fun w hw hwδ x ↦ ?_⟩
  · calc (C₀ + C₁ ^ 2 + |Φ| * C₁ + |Φ| * C₀)⁻¹ ≤ (C₁ ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith)
      _ = C₁⁻¹ * C₁⁻¹ := by rw [sq, mul_inv]
      _ ≤ _ := mul_le_mul (hc x) (hf.inv_le x) (by positivity) (norm_nonneg _)
  · refine (mul_le_mul (hΦ x) (hf.le x) ((inv_pos.2 hC₁0).le.trans (hf.inv_le x))
      (abs_nonneg Φ)).trans ?_
    linarith [sq_nonneg C₁]
  set m := extendedSolution (profileKernel π S) a τ₀
  set f := saturatedPerron π S a τ₀
  set g := extendedSolution (profileKernel π S) a (τ₀ + w)
  have hg : IsBoundedSolution (profileKernel π S) a Φ (τ₀ + w) g :=
    isBoundedSolution_extendedSolution hQ trivial (by simpa using hw)
  have hgm (y) : ‖g y - m y‖ ≤ C₀⁻¹ := by
    have := (hH hQ y).dist_le (x := τ₀ + w) (y := τ₀) (by simpa using hw) (by simp)
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at this
    exact this.trans (hδ _ (norm_nonneg w) hwδ)
  have h1 := (h.norm_sub_le g (fun _ ↦ w) ‖w‖ hg.toIsPerturbedSolution.of_add (hwδ.trans hδ1)
    (fun _ ↦ le_rfl) hgm x).2
  rw [shapeComponent]
  change _ ≤ _ * (‖badComponent π m f (g - m)‖ ^ 2 + cubicAlpha π m f *
    ‖badComponent π m f (g - m)‖ + ‖w‖)
  change ‖g x - m x - badComponent π m f (g - m) * _‖ ≤ _
  set θ := badComponent π m f (g - m)
  have hα : 0 ≤ C₀ * cubicAlpha π m f := (norm_nonneg _).trans (h.norm_b_sub_le x)
  have hα0 : 0 ≤ cubicAlpha π m f := nonneg_of_mul_nonneg_right hα hC₀0
  have h2 : ‖θ * (‖m x‖ * b x) - θ * (‖m x‖ * f x)‖ ≤
      ‖θ‖ * (|Φ| * (C₀ * cubicAlpha π m f)) := by
    rw [← mul_sub, ← mul_sub]
    refine norm_mul_le_of_le le_rfl (norm_mul_le_of_le ?_ (h.norm_b_sub_le x))
    rw [norm_real, norm_norm]
    exact hΦ x
  have e : g x - m x - θ * (‖m x‖ * f x) = (g x - m x - θ * (‖m x‖ * b x)) +
      (θ * (‖m x‖ * b x) - θ * (‖m x‖ * f x)) := by ring
  rw [e]
  refine (norm_add_le_of_le h1 h2).trans ?_
  have h3 : 0 ≤ cubicAlpha π m f * ‖θ‖ := by positivity
  have h4 : 0 ≤ (C₁ ^ 2 + |Φ| * C₁) * (‖θ‖ ^ 2 + cubicAlpha π m f * ‖θ‖ + ‖w‖) := by positivity
  have h5 : 0 ≤ |Φ| * C₀ * (‖θ‖ ^ 2 + ‖w‖) := by positivity
  have h6 := mul_nonneg hC₀0.le h3
  linarith

/-- Near the base point the expansion of the solution and the shape of the branch give the shape of the
density. The hypotheses are the bounds of the two theorems for one `x`. -/
@[blueprint "lem:density-shape-near"
  (title := /-- From the branch to the density near a base point -/)
  (statement := /-- Let $C,K\ge1$ and $\theta,g,m\in\mathbb C$, and let $\alpha,\Psi\ge0$, $0\le u\le C$, real $k,v,s,D$ with $\alpha\le Dv$, $R=|\theta|+\alpha\le K(\alpha+\Psi)$, $s\le KR^2$, $|\operatorname{Im}\theta-k\Psi|\le K(R^2+\Psi^2)$ and $|g-m-\theta u|\le C(|\theta|^2+\alpha|\theta|+s)$. Then $|\operatorname{Im}g-\operatorname{Im}m-ku\Psi|\le8CK^3(1+D^2)(v^2+\Psi^2)$. -/)
  (proof := /-- The left side is at most $C(R^2+KR^2)+CK(R^2+\Psi^2)\le CK(3R^2+\Psi^2)$, and $R^2\le2K^2(\alpha^2+\Psi^2)$. -/)
  (latexEnv := "lemma")]
private theorem near_bound {C K : ℝ} (hC : 1 ≤ C) (hK : 1 ≤ K) {θ g m : ℂ} {n f k α Ψ v s D : ℝ}
    (hα : 0 ≤ α) (hf : 0 ≤ n * f) (huC : n * f ≤ C)
    (hαv : α ≤ D * v)
    (h1 : ‖θ‖ + α ≤ K * (α + Ψ)) (h2 : s ≤ K * (‖θ‖ + α) ^ 2)
    (h3 : |θ.im - k * Ψ| ≤ K * ((‖θ‖ + α) ^ 2 + Ψ ^ 2))
    (h4 : ‖g - m - θ * (n * f)‖ ≤ C * (‖θ‖ ^ 2 + α * ‖θ‖ + s)) :
    |g.im - m.im - k * (n * f) * Ψ| ≤ 4 * C * K * (2 * K ^ 2 * (1 + D ^ 2)) * (v ^ 2 + Ψ ^ 2) := by
  have hK0 : 0 < K := by linarith
  have hu := norm_nonneg θ
  have h5 := (abs_im_le_norm _).trans h4
  have e : (g - m - θ * (n * f)).im = g.im - m.im - θ.im * (n * f) := by
    rw [← ofReal_mul, sub_im, sub_im, im_mul_ofReal]
  rw [e] at h5
  set R := ‖θ‖ + α
  have h6 : ‖θ‖ ^ 2 + α * ‖θ‖ + s ≤ 2 * K * R ^ 2 := by
    have : ‖θ‖ ^ 2 + α * ‖θ‖ ≤ R ^ 2 := by nlinarith
    nlinarith [sq_nonneg R]
  have h7 : R ^ 2 ≤ 2 * K ^ 2 * (1 + D ^ 2) * (v ^ 2 + Ψ ^ 2) := by
    calc R ^ 2 ≤ (K * (α + Ψ)) ^ 2 := by gcongr
      _ ≤ K ^ 2 * (2 * (α ^ 2 + Ψ ^ 2)) := by
        rw [mul_pow]
        gcongr
        exact add_sq_le
      _ ≤ K ^ 2 * (2 * ((D * v) ^ 2 + Ψ ^ 2)) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ K ^ 2 * (v ^ 2 + D ^ 2 * Ψ ^ 2) := by positivity
        linarith
  have h8 : g.im - m.im - k * (n * f) * Ψ =
      (g.im - m.im - θ.im * (n * f)) + (n * f) * (θ.im - k * Ψ) := by ring
  calc _ ≤ C * (2 * K * R ^ 2) + C * (K * (R ^ 2 + Ψ ^ 2)) := by
        rw [h8]
        refine (abs_add_le _ _).trans (add_le_add (h5.trans (by gcongr)) ?_)
        rw [abs_mul, abs_of_nonneg hf]
        gcongr
    _ = C * K * (3 * R ^ 2 + Ψ ^ 2) := by ring
    _ ≤ C * K * (4 * (2 * K ^ 2 * (1 + D ^ 2) * (v ^ 2 + Ψ ^ 2))) := by
        gcongr
        have h9 : 1 ≤ 2 * K ^ 2 * (1 + D ^ 2) := by nlinarith [one_le_pow₀ hK (n := 2), sq_nonneg D]
        have := le_mul_of_one_le_left (show 0 ≤ v ^ 2 + Ψ ^ 2 by positivity) h9
        linarith [sq_nonneg v]
    _ = _ := by ring

/-- Away from the base point the shape function of a minimum is not small, and any bounded function is
an error term. -/
@[blueprint "lem:shape-far-error"
  (title := /-- Large distances -/)
  (statement := /-- Let $0<q\le\Psi$, $|x|\le2B$ and $0\le h\le C$. Then $|x-h\Psi|\le\bigl(\frac{2B}{q^2}+\frac Cq\bigr)\Psi^2$. -/)
  (proof := /-- $1\le\Psi/q$. -/)
  (latexEnv := "lemma")]
private theorem abs_sub_mul_le_of_le {q Ψ x B h C : ℝ} (hq : 0 < q) (hΨ : q ≤ Ψ) (hx : |x| ≤ 2 * B)
    (hh : 0 ≤ h) (hhC : h ≤ C) : |x - h * Ψ| ≤ (2 * B / q ^ 2 + C / q) * Ψ ^ 2 := by
  have hΨ0 : 0 < Ψ := hq.trans_le hΨ
  have hB : 0 ≤ 2 * B := (abs_nonneg x).trans hx
  have h1 : 1 ≤ Ψ / q := (one_le_div hq).2 hΨ
  calc |x - h * Ψ| ≤ |x| + |h * Ψ| := abs_sub _ _
    _ ≤ 2 * B * 1 + C * Ψ * 1 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ h * Ψ), mul_one, mul_one]
      gcongr
    _ ≤ 2 * B * (Ψ / q) ^ 2 + C * Ψ * (Ψ / q) := by
      have := hh.trans hhC
      gcongr
      exact one_le_pow₀ h1
    _ = _ := by field_simp

/-- **From the shape of the component to the shape of the density.** Let `Ψ` describe the imaginary part
of the component `Θ` on a set `I` of real numbers: `Im Θ(ω)` is `k Ψ(ω)` up to a quadratic error for
`|ω| ≤ d`, and `Ψ` is bounded below for `|ω| > d`. Then `Ψ` describes the density at every `x`, up to a
factor `h x` that is bounded from both sides and does not depend on `ω`. -/
@[blueprint "thm:density-shape-transfer"
  (title := /-- From the component to the density -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there are $\varepsilon,\delta>0$ such that for all $K\ge1$, $0<d\le\delta$ and $q>0$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $v_x(\tau)=\operatorname{Im}\hat m_x(\tau)$, \cref{def:qve-extended-solution}. Let $\tau_0\in[-R,R]$ be in the support of the density of states, \cref{def:density-of-states}, with $\int v_x(\tau_0)\,\pi(dx)\le\varepsilon$, and let $\alpha$ and $\Theta$ be as in \cref{def:qve-cubic-alpha,def:shape-component}. Let $k\in[K^{-1},K]$, $I\subset\mathbb R$ and $\Psi\colon\mathbb R\to\mathbb R$. For $\omega\in I$ with $|\omega|\le d$ and $N=|\Theta(\omega)|+\alpha$ suppose that $N\le K(\alpha+\Psi(\omega))$, $|\omega|\le KN^2$ and $|\operatorname{Im}\Theta(\omega)-k\Psi(\omega)|\le K(N^2+\Psi(\omega)^2)$. For $\omega\in I$ with $|\omega|>d$ suppose that $\Psi(\omega)\ge q$. Then there is $h\colon X\to[C^{-1},C]$ with $|v_x(\tau_0+\omega)-v_x(\tau_0)-h_x\Psi(\omega)|\le C(v_x(\tau_0)^2+\Psi(\omega)^2)$ for all $x\in X$ and $\omega\in I$. -/)
  (proof := /-- Let $h_x=k|\hat m_x(\tau_0)|f_x$. The number $\alpha$ is at most a multiple of $v_x(\tau_0)$ by \cref{thm:solution-cubic-branch,thm:qve-density-comparable}. For $|\omega|\le d$ use \cref{thm:solution-component-expansion,lem:density-shape-near}, and for $|\omega|>d$ use \cref{thm:qve-extended-solves,lem:shape-far-error}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_im_sub_mul_le (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ K d q : ℝ, 1 ≤ K → 0 < d → d ≤ δ → 0 < q → ∃ C : ℝ, 1 ≤ C ∧
      ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ τ₀ : ℝ, |τ₀| ≤ R → τ₀ ∈ (densityOfStates (profileKernel π S) a π).support →
        ∫ x, (extendedSolution (profileKernel π S) a τ₀ x).im ∂π ≤ ε →
        let α := cubicAlpha π (extendedSolution (profileKernel π S) a τ₀) (saturatedPerron π S a τ₀)
        let N := fun ω : ℝ ↦ ‖shapeComponent π S a τ₀ ω‖ + α
        ∀ (k : ℝ) (Ψ : ℝ → ℝ) (I : Set ℝ), K⁻¹ ≤ k → k ≤ K →
        (∀ ω ∈ I, |ω| ≤ d → N ω ≤ K * (α + Ψ ω) ∧ |ω| ≤ K * N ω ^ 2 ∧
          |(shapeComponent π S a τ₀ ω).im - k * Ψ ω| ≤ K * (N ω ^ 2 + Ψ ω ^ 2)) →
        (∀ ω ∈ I, d < |ω| → q ≤ Ψ ω) →
        ∃ h : X → ℝ, (∀ x, C⁻¹ ≤ h x ∧ h x ≤ C) ∧ ∀ x, ∀ ω ∈ I,
          |(extendedSolution (profileKernel π S) a (τ₀ + ω) x).im -
              (extendedSolution (profileKernel π S) a τ₀ x).im - h x * Ψ ω| ≤
            C * ((extendedSolution (profileKernel π S) a τ₀ x).im ^ 2 + Ψ ω ^ 2) := by
  obtain ⟨ε₁, δ₁, C₁, hε₁, hδ₁, hC₁, hbr⟩ :=
    exists_forall_isBranch_shapeComponent.{u} M A Φ R ρ L
  obtain ⟨ε₂, δ₂, C₂, hε₂, hδ₂, hC₂, hexp⟩ :=
    exists_forall_norm_extendedSolution_sub_le.{u} M A Φ R ρ L
  obtain ⟨C₃, hC₃, hcomp⟩ := exists_forall_im_extendedSolution_le.{u} M A Φ ρ L
  refine ⟨min ε₁ ε₂, δ₂, by positivity, hδ₂, fun K d q hK hd hdδ hq ↦ ?_⟩
  have hC₂0 : 0 < C₂ := by linarith
  have hK0 : 0 < K := by linarith
  set B₁ := 4 * C₂ * K * (2 * K ^ 2 * (1 + (C₁ * C₃) ^ 2))
  set B₂ := 2 * |Φ| / q ^ 2 + K * C₂ / q
  have hB₁ : 0 ≤ B₁ := by positivity
  have hB₂ : 0 ≤ B₂ := by positivity
  have hKC : 1 ≤ K * C₂ := one_le_mul_of_one_le_of_one_le hK hC₂
  refine ⟨K * C₂ + B₁ + B₂, by linarith, ?_⟩
  intro X _ π _ S a hQ τ₀ hτR hτs hv α N k Ψ I hk1 hk2 hnear hfar
  obtain ⟨h, hcmp⟩ := hbr hQ τ₀ hτR hτs (hv.trans (min_le_left _ _))
  obtain ⟨hfac, hex⟩ := hexp hQ τ₀ hτR (hv.trans (min_le_right _ _))
  have hbd (z : ℂ) (hz : 0 ≤ z.im) := isBoundedSolution_extendedSolution hQ trivial hz
  have hm := hbd τ₀ (by simp)
  have hk0 : 0 < k := (inv_pos.2 hK0).trans_le hk1
  have hαv (x : X) : α ≤ C₁ * C₃ * (extendedSolution (profileKernel π S) a τ₀ x).im := by
    have h1 := (hcmp 0 le_rfl).2
    rw [add_zero, h.map_zero, zero_im, add_zero] at h1
    have h2 := integral_mono_of_nonneg (.of_forall hm.im_nonneg) (integrable_const _)
      (.of_forall fun y ↦ hcomp hQ τ₀ (by simp) y x) (μ := π)
    rw [integral_const, probReal_univ, one_smul] at h2
    calc α ≤ C₁ * (C₃ * _) := h1.trans (by gcongr)
      _ = _ := by ring
  have hf0 (x : X) := (inv_pos.2 hC₂0).le.trans (hfac x).1
  have hh (x : X) := mul_le_mul hk2 (hfac x).2 (hf0 x) hK0.le
  refine ⟨fun x ↦ k * (‖extendedSolution (profileKernel π S) a τ₀ x‖ * saturatedPerron π S a τ₀ x),
    fun x ↦ ⟨?_, (hh x).trans (by linarith)⟩, fun x ω hωI ↦ ?_⟩
  · calc (K * C₂ + B₁ + B₂)⁻¹ ≤ (K * C₂)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = K⁻¹ * C₂⁻¹ := by rw [mul_inv]
      _ ≤ _ := mul_le_mul hk1 (hfac x).1 (by positivity) hk0.le
  rcases le_or_gt |ω| d with hω | hω
  · obtain ⟨g1, g2, g3⟩ := hnear ω hωI hω
    have hn : ‖(ω : ℂ)‖ = |ω| := by rw [norm_real, Real.norm_eq_abs]
    have g4 := hex ω (by simp) (hn.trans_le (hω.trans hdδ)) x
    rw [hn] at g4
    exact (near_bound hC₂ hK h.alpha_nonneg (hf0 x) (hfac x).2 (hαv x) g1 g2 g3 g4).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have h3 := (abs_im_le_norm _).trans ((hbd (τ₀ + ω) (by simp)).norm_le x)
    have h4 := (abs_im_le_norm _).trans (hm.norm_le x)
    have h5 := (abs_sub _ _).trans ((add_le_add h3 h4).trans
      (show Φ + Φ ≤ 2 * |Φ| by linarith [le_abs_self Φ]))
    refine (abs_sub_mul_le_of_le hq (hfar ω hωI hω) h5 (mul_nonneg hk0.le (hf0 x)) (hh x)).trans ?_
    exact mul_le_mul (by linarith) (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
      (by linarith)

end QVE

end

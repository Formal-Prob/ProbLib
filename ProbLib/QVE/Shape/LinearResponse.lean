/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Cubic.Regularity

import Architect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import ProbLib.Analysis.Cubic.LinearResponse
import ProbLib.QVE.Shape.SolutionBranch

/-!
# The slope of the density at a point of small density

Let the density `V` be positive and small at a real point `t`, and let `σ = σ(t)`. If `|σ|` is at least a
large multiple of `V(t)²`, then close to `t` the density increases in the direction of the sign of `σ`, and
its difference quotient is at least a multiple of `|σ| / (V (|σ| + V)²)`. In particular `t` is not a local
minimum. The statement is a bound for finite differences at one point, so no differentiability of the
density is used.

At the level of the cubic equation, `Θ (2iα (σ + iατ)) = -c s + error` for the branch `Θ` at a small real
`s`. The imaginary part of `-c s / (2iα (σ + iατ))` has the sign of `σ s`.

## Main statements

* `QVE.exists_forall_slope`: the slope of the average of the imaginary part of the solution.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Chapter 9. The proof is different from the one in the paper.
-/

public section

noncomputable section

open CubicEquation MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal

namespace QVE

universe u

/-- Passage from the branch to the density, in real variables. Here `d` is the increment of the
density, `y` and `x` are the imaginary part and the norm of the branch, multiplied by a sign, and
`r = |s|`. -/
@[blueprint "lem:slope-transfer"
  (title := /-- From the branch to the density for differences -/)
  (statement := /-- Let $K\ge1$, $0<\alpha\le(16K^6)^{-1}$, $\alpha\le Kv$, $0\le\sigma\le K$ and $N=\sigma+\alpha$. Let $r\ge0$, $0\le x\le\alpha$, $\alpha Nx\le Kr$, $c\ge K^{-1}$ and $d\ge cy-K(\alpha x+x^2+r)$. Suppose that $K\alpha N\le\sigma$ implies $\sigma r\le Ky\alpha N^2$. If $16K^8v^2\le\sigma$, then $\sigma r\le 2K^5dv(\sigma+v)^2$. -/)
  (proof := /-- By the hypotheses $\alpha^2\le K^2v^2\le\frac{\sigma}{16K^6}$, so $8K^4\alpha N\le\sigma$. Multiply the lower bound for $d$ by $\alpha N^2$. The error terms are at most $K(2K+2K)\alpha Nr$. Finally $\alpha N^2\le K^3v(\sigma+v)^2$. -/)
  (latexEnv := "lemma")]
private theorem slope_transfer {K α v σ r x y c d : ℝ} (hK : 1 ≤ K) (hα0 : 0 < α)
    (hα : α ≤ (16 * K ^ 6)⁻¹) (hαv : α ≤ K * v) (hσ0 : 0 ≤ σ) (hσK : σ ≤ K) (hr : 0 ≤ r)
    (hx0 : 0 ≤ x) (hx : x ≤ α) (hxN : x * (α * (σ + α)) ≤ K * r) (hc : K⁻¹ ≤ c)
    (hd : c * y - K * (α * x + x ^ 2 + r) ≤ d)
    (hy : K * (α * (σ + α)) ≤ σ → σ * r ≤ K * (y * (α * (σ + α) ^ 2)))
    (hσ : 16 * K ^ 8 * v ^ 2 ≤ σ) : σ * r ≤ 2 * K ^ 5 * (d * (v * (σ + v) ^ 2)) := by
  have hK0 : 0 < K := by linarith
  set N := σ + α with hN
  have hN0 : 0 < N := by positivity
  have hKv : 0 ≤ K * v := hα0.le.trans hαv
  have h1 : 16 * K ^ 6 * (α * N) ≤ 2 * σ := by
    have h2 : 16 * K ^ 6 * α * σ ≤ 1 * σ := by
      gcongr
      calc _ ≤ 16 * K ^ 6 * (16 * K ^ 6)⁻¹ := by gcongr
        _ = 1 := by field_simp
    have h3 : 16 * K ^ 6 * (α * α) ≤ 16 * K ^ 6 * (K * v * (K * v)) := by gcongr
    calc _ = 16 * K ^ 6 * α * σ + 16 * K ^ 6 * (α * α) := by rw [hN]; ring
      _ ≤ 1 * σ + 16 * K ^ 8 * v ^ 2 := by linarith
      _ ≤ _ := by linarith
  have h2 : 8 * K ^ 4 * (α * N) ≤ σ := by
    have : K ^ 4 * (α * N) ≤ K ^ 6 * (α * N) := by gcongr; norm_num
    linarith
  have h3 := hy (by
    have : K ^ 1 * (α * N) ≤ K ^ 4 * (α * N) := by gcongr; norm_num
    have : 0 ≤ K ^ 4 * (α * N) := by positivity
    linarith)
  have hNK : N ≤ 2 * K := by
    have : α ≤ 1 := hα.trans (inv_le_one_of_one_le₀ (by linarith [one_le_pow₀ hK (n := 6)]))
    linarith
  have h4 : σ * r ≤ K ^ 2 * (c * y * (α * N ^ 2)) := by
    have hy0 := (mul_nonneg_iff_of_pos_left hK0).1 (le_trans (by positivity) h3)
    calc σ * r ≤ K ^ 2 * (K⁻¹ * (y * (α * N ^ 2))) := by
          rwa [show K ^ 2 * (K⁻¹ * (y * (α * N ^ 2))) = K * (y * (α * N ^ 2)) by field_simp]
      _ ≤ K ^ 2 * (c * (y * (α * N ^ 2))) := by gcongr
      _ = _ := by ring
  have h5 : K * (α * x + x ^ 2 + r) * (α * N ^ 2) ≤ 4 * K ^ 2 * (α * N) * r := by
    have h6 : (α * x + x ^ 2) * (α * N ^ 2) ≤ 2 * (α * N) * (K * r) := by
      calc _ ≤ (α * x + α * x) * (α * N ^ 2) := by gcongr; rw [sq]; gcongr
        _ = 2 * (α * N) * (x * (α * N)) := by ring
        _ ≤ _ := by gcongr
    have h7 : r * (α * N ^ 2) ≤ 2 * K * (α * N) * r := by
      calc _ = N * (α * N) * r := by ring
        _ ≤ _ := by gcongr
    have h8 := mul_le_mul_of_nonneg_left (add_le_add h6 h7) hK0.le
    linarith
  have h9 : σ * r ≤ 2 * K ^ 2 * (d * (α * N ^ 2)) := by
    have h10 := mul_le_mul_of_nonneg_right hd (show 0 ≤ α * N ^ 2 by positivity)
    have h11 := mul_le_mul_of_nonneg_left (show c * y * (α * N ^ 2) ≤
      d * (α * N ^ 2) + 4 * K ^ 2 * (α * N) * r by linarith) (show 0 ≤ K ^ 2 by positivity)
    have h12 := mul_le_mul_of_nonneg_right h2 hr
    linarith
  have hd0 : 0 ≤ d := by
    have h10 : 0 ≤ d * (α * N ^ 2) := (mul_nonneg_iff_of_pos_left
      (show 0 < 2 * K ^ 2 by positivity)).1 (le_trans (by positivity) h9)
    exact (mul_nonneg_iff_of_pos_right (by positivity)).1 h10
  have hv0 : 0 ≤ v := (mul_nonneg_iff_of_pos_left hK0).1 (hα0.le.trans hαv)
  have h10 : α * N ^ 2 ≤ K * v * (K * (σ + v)) ^ 2 := by
    gcongr
    linarith [le_mul_of_one_le_left hσ0 hK]
  calc σ * r ≤ 2 * K ^ 2 * (d * (K * v * (K * (σ + v)) ^ 2)) := h9.trans (by gcongr)
    _ = _ := by ring

/-- **The slope of the density.** Let the average `V` of the imaginary part be positive and small at `τ₀` and
let `|σ| ≥ K V²`. Then close to `τ₀` the function `V` is larger than `V(τ₀)` on the side of the sign of `σ`
and smaller on the other side, with a lower bound for the difference quotient. The size of the
neighbourhood depends on the solution. -/
@[blueprint "thm:density-slope"
  (title := /-- The slope of the density -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there are $\varepsilon>0$ and $K\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. For $\operatorname{Im}z\ge0$ let $V(z)=\int\operatorname{Im}\hat m(z)\,d\pi$, \cref{def:qve-extended-solution}. Let $\tau_0\in[-R,R]$, $v=V(\tau_0)$, $\sigma=\sigma(\tau_0)$, \cref{def:shape-sigma}, $0<v\le\varepsilon$ and $|\sigma|\ge Kv^2$. There is $\omega_0>0$ such that $|\sigma||s|\le K\,i(V(\tau_0+s)-v)\,v(|\sigma|+v)^2$ for all real $s$ with $|s|<\omega_0$ and $i\in\{1,-1\}$ with $i\sigma s\ge0$. -/)
  (proof := /-- The point $\tau_0$ is in the support by \cref{prop:density-of-states-support}. Apply \cref{prop:linear-response} to the branch of \cref{thm:solution-cubic-branch}. By \cref{prop:solution-increment} the increment of $V$ is $c\operatorname{Im}\Theta(s)$ up to an error, and \cref{lem:slope-transfer} gives the claim. -/)
  (latexEnv := "theorem")]
theorem exists_forall_slope (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ ε K : ℝ, 0 < ε ∧ 1 ≤ K ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ τ₀ : ℝ, |τ₀| ≤ R → 0 < ∫ x, (extendedSolution (profileKernel π S) a τ₀ x).im ∂π →
        ∫ x, (extendedSolution (profileKernel π S) a τ₀ x).im ∂π ≤ ε →
        K * (∫ x, (extendedSolution (profileKernel π S) a τ₀ x).im ∂π) ^ 2 ≤
          |shapeSigma π S a τ₀| →
        ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ s i : ℝ, |s| < ω₀ → i = 1 ∨ i = -1 →
          0 ≤ i * (shapeSigma π S a τ₀ * s) →
          |shapeSigma π S a τ₀| * |s| ≤
            K * (i * (∫ x, (extendedSolution (profileKernel π S) a (τ₀ + s) x).im ∂π -
                ∫ x, (extendedSolution (profileKernel π S) a τ₀ x).im ∂π) *
              ((∫ x, (extendedSolution (profileKernel π S) a τ₀ x).im ∂π) *
                (|shapeSigma π S a τ₀| +
                  ∫ x, (extendedSolution (profileKernel π S) a τ₀ x).im ∂π) ^ 2)) := by
  obtain ⟨ε₁, δ₁, C, hε₁, hδ₁, hC, hbr⟩ :=
    exists_forall_isBranch_shapeComponent.{u} M A Φ R ρ L
  obtain ⟨ε₂, δ₂, C₂, hε₂, hδ₂, hC₂, hinc⟩ := exists_forall_abs_integral_im_sub_le.{u} M A Φ R ρ L
  obtain ⟨α₀, K₀, hα₀, hK₀, hlin⟩ := IsBranch.exists_forall_linear_response C
  have hC0 : 0 < C := by linarith
  obtain ⟨K, hK, h1K, h2K, h3K⟩ : ∃ K : ℝ, 1 ≤ K ∧ C ≤ K ∧ C₂ ≤ K ∧ K₀ ≤ K :=
    ⟨C + C₂ + K₀, by linarith, by linarith, by linarith, by linarith⟩
  have hK0 : 0 < K := by linarith
  refine ⟨min (min ε₁ ε₂) (min α₀ (16 * K ^ 6)⁻¹ / C), 16 * K ^ 8, by positivity,
    by linarith [one_le_pow₀ hK (n := 8)], ?_⟩
  intro X _ π _ S a hQ τ₀ hτR hv0 hv hσ
  have hτs : τ₀ ∈ (densityOfStates (profileKernel π S) a π).support := by
    rw [support_densityOfStates_eq_closure hQ]
    exact subset_closure hv0
  obtain ⟨h, hcmp⟩ := hbr hQ τ₀ hτR hτs
    (hv.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hinc' := hinc hQ τ₀ hτR
    (hv.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨h1, h2⟩ := hcmp 0 le_rfl
  rw [add_zero, h.map_zero, zero_im, add_zero] at h1 h2
  set α := cubicAlpha π (extendedSolution (profileKernel π S) a τ₀) (saturatedPerron π S a τ₀)
  set v := ∫ x, (extendedSolution (profileKernel π S) a τ₀ x).im ∂π
  set σ := shapeSigma π S a τ₀
  have hα : 0 < α := (pos_iff_pos_of_mul_pos (hv0.trans_le h1)).1 hC0
  have hα' : α ≤ min α₀ (16 * K ^ 6)⁻¹ := h2.trans (by
    rw [mul_comm, ← le_div_iff₀ hC0]; exact hv.trans (min_le_right _ _))
  obtain ⟨ω₀, hω₀, hlin'⟩ := hlin h hδ₁ hα (hα'.trans (min_le_left _ _))
  refine ⟨min ω₀ δ₂, by positivity, fun s i hs hi his ↦ ?_⟩
  obtain ⟨h3, h4, h5⟩ := hlin' s (hs.trans_le (min_le_left _ _))
  have hn : ‖(s : ℂ)‖ = |s| := norm_real s
  have h6 := hinc' s (by simp) (hn.trans_le (hs.le.trans (min_le_right _ _)))
  set c := ∫ x, ‖extendedSolution (profileKernel π S) a τ₀ x‖ * saturatedPerron π S a τ₀ x ∂π
  set V := ∫ x, (extendedSolution (profileKernel π S) a (τ₀ + s) x).im ∂π
  set θ := shapeComponent π S a τ₀ s
  have hs0 := abs_nonneg s
  have hd : c * (i * θ.im) - K * (α * ‖θ‖ + ‖θ‖ ^ 2 + |s|) ≤ i * (V - v) := by
    have h7 : C₂ * (α * ‖θ‖ + ‖θ‖ ^ 2 + |s|) ≤ K * (α * ‖θ‖ + ‖θ‖ ^ 2 + |s|) := by gcongr
    rw [hn] at h6
    have h8 := abs_le.1 (h6.trans h7)
    rcases hi with rfl | rfl <;> linarith [h8.1, h8.2]
  have h7 := slope_transfer hK hα (hα'.trans (min_le_right _ _)) (h2.trans (by gcongr))
    (abs_nonneg σ) (h.abs_sigma_le.trans h1K) hs0 (norm_nonneg θ) h3 (h4.trans (by gcongr))
    ((inv_anti₀ hC0 h1K).trans h.inv_le_c) hd (fun h8 ↦ ?_) hσ
  · refine h7.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · have : K ^ 5 ≤ K ^ 8 := pow_le_pow_right₀ hK (by norm_num)
      linarith [show 0 ≤ K ^ 8 by positivity]
    · exact (mul_nonneg_iff_of_pos_left (show 0 < 2 * K ^ 5 by positivity)).1
        (le_trans (by positivity) h7)
  · have h9 := h5 i hi his (le_trans (by gcongr) h8)
    refine h9.trans (mul_le_mul_of_nonneg_right h3K ?_)
    exact (mul_nonneg_iff_of_pos_left (show 0 < K₀ by linarith)).1 (le_trans (by positivity) h9)

end QVE

end

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import ProbLib.LinearAlgebra.Resolvent.Basic

import Architect
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import ProbLib.LinearAlgebra.Resolvent.Measurable

/-!
# Cauchy estimate for the expected Green function

The square of the Green function is its derivative in the spectral parameter. An estimate for
`𝔼 ∑ a, β a * G a a` on a circle therefore gives one for `𝔼 ∑ a, β a * (G * G) a a` in its centre.

## Main statements

* `RandomMatrix.norm_integral_sum_mul_greenFunction_sq_le`: the estimate, for any random Hermitian
  matrix.

## Tags

random matrix, Green function, Cauchy estimate
-/

public section

open MeasureTheory Matrix

namespace RandomMatrix

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {z : ℂ}

open scoped Matrix.Norms.L2Operator in
/-- **Derivative in the spectral parameter.** An estimate for `𝔼 ⟨G B⟩` on a circle gives one for
`𝔼 ⟨G ^ 2 B⟩` in the centre, by Cauchy's formula. The constant `c` may be any approximation. -/
-- leanbrowse: supporting = cauchy estimate
@[blueprint "lem:expected-derivative-cauchy"
  (title := /-- Cauchy estimate for the expected derivative -/)
  (statement := /-- Let $H$ be a random Hermitian matrix, $\eta=\operatorname{Im}z>0$, $\beta\in\mathbb C^N$ and $c\in\mathbb C$. If $|\mathbb E\sum_a\beta_aG_{aa}(w)-c|\le e$ for $|w-z|=\eta/2$, then $|\mathbb E\sum_a\beta_a(G^2)_{aa}(z)|\le\frac{2e}\eta$. Here $G$ is the Green function of \cref{def:green-function}. -/)
  (proof := /-- $G^2$ is the derivative of $G$ in $z$. Exchange derivative and expectation, with \cref{prop:green-norm}, and apply the Cauchy estimate on the circle. -/)
  (latexEnv := "lemma")]
theorem norm_integral_sum_mul_greenFunction_sq_le {H : Ω → Matrix n n ℂ} [IsFiniteMeasure P]
    (hH : ∀ ω, (H ω).IsHermitian) (hHm : Measurable H) (hz : 0 < z.im) {β : n → ℂ} {c : ℂ} {e : ℝ}
    (h : ∀ w ∈ Metric.sphere z (z.im / 2),
      ‖∫ ω, ∑ a, β a * greenFunction (H ω) w a a ∂P - c‖ ≤ e) :
    ‖∫ ω, ∑ a, β a * (greenFunction (H ω) z * greenFunction (H ω) z) a a ∂P‖ ≤
      e / (z.im / 2) := by
  have hρ : 0 < z.im / 2 := half_pos hz
  have him {x w : ℂ} (hx : x ∈ Metric.closedBall w (w.im / 2)) : w.im / 2 ≤ x.im := by
    have := (Complex.abs_im_le_norm (x - w)).trans (mem_closedBall_iff_norm.1 hx)
    rw [Complex.sub_im] at this
    linarith [neg_abs_le (x.im - w.im)]
  have hd {w : ℂ} (hw : 0 < w.im) : HasDerivAt
      (fun x ↦ ∫ ω, ∑ a, β a * greenFunction (H ω) x a a ∂P)
      (∫ ω, ∑ a, β a * (greenFunction (H ω) w * greenFunction (H ω) w) a a ∂P) w := by
    have hm (x : ℂ) (a : n) : Measurable fun ω ↦ greenFunction (H ω) x a a :=
      Matrix.measurable_apply.comp (hHm.greenFunction measurable_const)
    have hm' (a : n) : Measurable fun ω ↦
        (greenFunction (H ω) w * greenFunction (H ω) w) a a := by
      simp only [Matrix.mul_apply]
      exact Finset.measurable_fun_sum _ fun b _ ↦
        (Matrix.measurable_apply.comp (hHm.greenFunction measurable_const)).mul
          (Matrix.measurable_apply.comp (hHm.greenFunction measurable_const))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x ω ↦ ∑ a, β a * greenFunction (H ω) x a a)
      (F' := fun x ω ↦ ∑ a, β a * (greenFunction (H ω) x * greenFunction (H ω) x) a a)
      (bound := fun _ ↦ ∑ a, ‖β a‖ * ((w.im / 2)⁻¹ * (w.im / 2)⁻¹))
      (Metric.ball_mem_nhds w (half_pos hw))
      (.of_forall fun x ↦ (Finset.measurable_fun_sum _ fun a _ ↦
        (hm x a).const_mul _).aestronglyMeasurable)
      ?_ (Finset.measurable_fun_sum _ fun a _ ↦ (hm' a).const_mul _).aestronglyMeasurable
      (ae_of_all _ fun ω x hx ↦ ?_) (integrable_const _) (ae_of_all _ fun ω x hx ↦ ?_)).2
    · refine integrable_finsetSum _ fun a _ ↦ Integrable.const_mul ?_ _
      exact .of_bound (hm w a).aestronglyMeasurable |w.im|⁻¹
        (ae_of_all _ fun ω ↦ (hH ω).norm_greenFunction_apply_le hw.ne' a a)
    · have hx' := him (Metric.ball_subset_closedBall hx)
      have hx0 : 0 < x.im := (half_pos hw).trans_le hx'
      refine norm_sum_le_of_le _ fun a _ ↦ ?_
      rw [norm_mul]
      gcongr
      refine (norm_apply_le_l2_opNorm _ a a).trans ((norm_mul_le _ _).trans ?_)
      have h₁ : ‖greenFunction (H ω) x‖ ≤ (w.im / 2)⁻¹ :=
        ((hH ω).norm_greenFunction_le hx0.ne').trans (by rw [abs_of_pos hx0]; gcongr)
      gcongr
    · have hx0 : 0 < x.im := (half_pos hw).trans_le (him (Metric.ball_subset_closedBall hx))
      exact .fun_sum fun a _ ↦
        (hasDerivAt_greenFunction_apply ((hH ω).isUnit_sub_smul_one hx0.ne') a a).const_mul _
  have hc : DiffContOnCl ℂ (fun x ↦ ∫ ω, ∑ a, β a * greenFunction (H ω) x a a ∂P - c)
      (Metric.ball z (z.im / 2)) := by
    refine DifferentiableOn.diffContOnCl fun x hx ↦ ?_
    rw [closure_ball z hρ.ne'] at hx
    exact ((hd (hρ.trans_le (him hx))).sub_const c).differentiableAt.differentiableWithinAt
  have key := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ hc h
  rwa [((hd hz).sub_const c).deriv] at key

end RandomMatrix

end

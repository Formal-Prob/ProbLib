/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import Architect
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The imaginary part of a holomorphic function on the real axis

Let `f` be holomorphic on a disc around a real point `t`. The imaginary part of `f` on the real axis
is real analytic at `t`, and Cauchy's estimates bound its derivatives.

## Main statements

* `Complex.analyticAt_im_comp_ofReal`: analyticity.
* `Complex.abs_iteratedDeriv_im_comp_ofReal_le`: Cauchy's estimates.

## Tags

Cauchy estimate, real analytic function
-/

public section

open Filter Metric Set
open scoped Nat Topology

namespace Complex

/-- The imaginary part of a holomorphic function is real analytic on the real axis. -/
@[blueprint "lem:im-holomorphic-real-analytic"
  (title := /-- The imaginary part is real analytic -/)
  (statement := /-- Let $f$ be holomorphic on an open set $U\subseteq\mathbb C$ and $t\in U\cap\mathbb R$. The function $s\mapsto\operatorname{Im}f(s)$ on $\mathbb R$ is real analytic at $t$. -/)
  (proof := /-- $f$ is analytic at $t$, and the inclusion of $\mathbb R$ and the imaginary part are real linear. -/)
  (latexEnv := "lemma")]
theorem analyticAt_im_comp_ofReal {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {t : ℝ} (ht : (t : ℂ) ∈ U) :
    AnalyticAt ℝ (fun s : ℝ ↦ (f s).im) t := by
  have h₁ : AnalyticAt ℝ f (t : ℂ) := (hf.analyticAt (hU.mem_nhds ht)).restrictScalars
  exact (imCLM.analyticAt _).comp (h₁.comp (ofRealCLM.analyticAt t))

/-- The derivatives of the imaginary part on the real axis are those of the function. -/
@[blueprint "lem:im-holomorphic-derivatives"
  (title := /-- Derivatives of the imaginary part -/)
  (statement := /-- In the situation of \cref{lem:im-holomorphic-real-analytic}, $\frac{d^k}{ds^k}\operatorname{Im}f(s)\big|_{s=t}=\operatorname{Im}f^{(k)}(t)$ for all $k$. -/)
  (proof := /-- Induction on $k$. The identity holds at all real points of $U$. -/)
  (latexEnv := "lemma")]
theorem iteratedDeriv_im_comp_ofReal {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (k : ℕ) {t : ℝ} (ht : (t : ℂ) ∈ U) :
    iteratedDeriv k (fun s : ℝ ↦ (f s).im) t = (iteratedDeriv k f t).im := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have h₁ : ∀ᶠ s : ℝ in 𝓝 t, (s : ℂ) ∈ U :=
      continuous_ofReal.continuousAt.eventually_mem (hU.mem_nhds ht)
    have h₂ : iteratedDeriv k (fun s : ℝ ↦ (f s).im) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (iteratedDeriv k f s).im := h₁.mono fun s hs ↦ ih hs
    have h₃ : DifferentiableAt ℂ (iteratedDeriv k f) (t : ℂ) := by
      rw [iteratedDeriv_eq_iterate]
      exact ((hf.analyticOnNhd hU).iterated_deriv k t ht).differentiableAt
    rw [iteratedDeriv_succ, iteratedDeriv_succ, h₂.deriv_eq]
    exact (imCLM.hasFDerivAt.comp_hasDerivAt t h₃.hasDerivAt.comp_ofReal).deriv

/-- **Cauchy's estimates for the imaginary part on the real axis.** -/
@[blueprint "lem:im-holomorphic-cauchy"
  (title := /-- Cauchy's estimates on the real axis -/)
  (statement := /-- Let $f$ be holomorphic with $|f|\le B$ on the disc of radius $R>0$ around $t\in\mathbb R$. Then $\big|\frac{d^k}{ds^k}\operatorname{Im}f(s)\big|_{s=t}\big|\le k!\,B\,R^{-k}$ for all $k$. -/)
  (proof := /-- By \cref{lem:im-holomorphic-derivatives} the left side is at most $|f^{(k)}(t)|$. Apply Cauchy's estimate on the circles of radius $R'<R$ and let $R'\to R$. -/)
  (latexEnv := "lemma")]
theorem abs_iteratedDeriv_im_comp_ofReal_le {f : ℂ → ℂ} {t R B : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball t R)) (hB : ∀ z ∈ ball (t : ℂ) R, ‖f z‖ ≤ B) (k : ℕ) :
    |iteratedDeriv k (fun s : ℝ ↦ (f s).im) t| ≤ k ! * B / R ^ k := by
  rw [iteratedDeriv_im_comp_ofReal isOpen_ball hf k (mem_ball_self hR)]
  refine (abs_im_le_norm _).trans ?_
  have hlim : Tendsto (fun R' : ℝ ↦ k ! * B / R' ^ k) (𝓝[<] R) (𝓝 (k ! * B / R ^ k)) :=
    ((tendsto_const_nhds.div (tendsto_id.pow k) (pow_pos hR k).ne')).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hR] with R' hR'
  have hs : closedBall (t : ℂ) R' ⊆ ball (t : ℂ) R := closedBall_subset_ball hR'.2
  exact norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR'.1
    (hf.diffContOnCl_ball hs) fun z hz ↦ hB z (hs (sphere_subset_closedBall hz))

end Complex

end

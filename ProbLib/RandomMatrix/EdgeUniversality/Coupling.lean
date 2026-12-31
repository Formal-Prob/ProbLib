/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.RandomMatrix.EdgeUniversality.Defs
public import ProbLib.RandomMatrix.Model.GaussianEnsemble

import Architect
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import ProbLib.Analysis.PowerScales
import ProbLib.LinearAlgebra.DiagonalPerturbation
import ProbLib.LinearAlgebra.EigenvaluePath
import ProbLib.LinearAlgebra.HellmannFeynman
import ProbLib.RandomMatrix.EdgeUniversality.Energy
import ProbLib.RandomMatrix.EdgeUniversality.Segment
import ProbLib.RandomMatrix.EdgeUniversality.Velocity

/-!
# Coupling two spectra at the right edge

Join the spectra by a line and add the same Gaussian matrix throughout. Centre each ordered
eigenvalue at the moving critical value and clip it to the resolvent window. Whenever the
clipped label moves, its velocity comes from an eigenvector in that window. Integrating
the velocity bound compares the endpoints without locating the label along the line.

## Main statements

* `RandomMatrix.exists_forall_integral_clippedEdge_sub_le` compares each label in mean,
  with the same threshold for all labels.

## Main definitions

* `RandomMatrix.clippedEdge` is the centred and clipped eigenvalue.

## Tags

random matrix, edge, eigenvalue, coupling
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Filter Set Topology
open scoped ENNReal

namespace RandomMatrix

/-! ### Clipping a moving label -/

/-- The ordered eigenvalue after adding `√t • U`, centred at `E` and clipped to
`[-edgeHeight N, edgeHeight N]`. For `t ≤ 0` the perturbation vanishes. For `N = 0`
there is no label. -/
@[blueprint "def:clipped-edge"
  (title := /-- A clipped label -/)
  (statement := /-- For $\eta$ from \cref{def:edge-height}, clip $\lambda_j(\operatorname{diag}V+\sqrt t\,U)-E$ to $[-\eta,\eta]$, using the ordering of \cref{def:sorted-eigenvalues}. -/)]
def clippedEdge {N : ℕ} (V : Fin N → ℝ) (t E : ℝ) (U : Matrix (Fin N) (Fin N) ℂ)
    (j : Fin (Fintype.card (Fin N))) : ℝ :=
  let x := (diagonal (fun k ↦ (V k : ℂ)) + √t • U).sortedEigenvalues j - E
  max (-edgeHeight N) (min (edgeHeight N) x)

/-- A nonzero derivative of a clipped path occurs strictly inside the window. -/
@[blueprint "lem:clip-derivative-interior"
  (title := /-- Motion inside the window -/)
  (statement := /-- Let $x$ be continuous at $s$, $\eta\ge0$, and $f=\max(-\eta,\min(\eta,x))$. If $f'(s)\ne0$, then $|x(s)|<\eta$ and $x'(s)=f'(s)$. -/)
  (proof := /-- At either endpoint of the range $f$ has an extremum. In the interior $f$ agrees locally with $x$. -/)
  (latexEnv := "lemma")]
private theorem hasDerivAt_of_clip_deriv_ne_zero {x : ℝ → ℝ} {s η : ℝ} (hx : ContinuousAt x s)
    (hη : 0 ≤ η) :
    let f := fun u ↦ max (-η) (min η (x u))
    deriv f s ≠ 0 → |x s| < η ∧ HasDerivAt x (deriv f s) s := by
  intro f h
  have hlo : -η < x s := by
    by_contra! he
    have hm : IsLocalMin f s := .of_forall fun u ↦ by
      unfold f
      rw [max_eq_left ((min_le_right _ _).trans he)]
      exact le_max_left _ _
    exact h hm.deriv_eq_zero
  have hhi : x s < η := by
    by_contra! he
    have hm : IsLocalMax f s := .of_forall fun u ↦ by
      unfold f
      rw [min_eq_left he, max_eq_right (neg_le_self hη)]
      exact max_le (neg_le_self hη) (min_le_left _ _)
    exact h hm.deriv_eq_zero
  refine ⟨abs_lt.mpr ⟨hlo, hhi⟩,
    (differentiableAt_of_deriv_ne_zero h).hasDerivAt.congr_of_eventuallyEq ?_⟩
  filter_upwards [hx (Ioo_mem_nhds hlo hhi)] with u hu
  exact (show f u = x u by
    unfold f
    rw [min_eq_right hu.2.le, max_eq_right hu.1.le]).symm

/-- A moving clipped label has the centred velocity of a unit eigenvector in the window. -/
@[blueprint "lem:clipped-eigenvalue-velocity"
  (title := /-- Velocity of a clipped eigenvalue -/)
  (statement := /-- Suppose $H$ is a Hermitian path with $H'(s)=\operatorname{diag}D$ and $E'(s)=c$. Let $f$ be $\lambda_j(H)-E$ clipped at $\pm\eta$, $\eta\ge0$, with labels from \cref{def:sorted-eigenvalues}. If $f'(s)\ne0$ then $|\lambda_j(H(s))-E(s)|\le\eta$ and $f'(s)=\sum_k D_k|v_k|^2-c$ for a unit eigenvector $v$ at this label. -/)
  (proof := /-- Recover the derivative of the eigenvalue by \cref{lem:clip-derivative-interior,cor:sorted-eigenvalues-continuous}. Apply \cref{thm:hellmann-feynman} and use \cref{lem:real-diagonal-form}. -/)
  (latexEnv := "lemma")]
private theorem exists_eigenvector_of_clip_deriv_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {H : ℝ → Matrix n n ℂ} {D : n → ℝ} {E : ℝ → ℝ} {s c η : ℝ}
    (hH : ∀ u, (H u).IsHermitian) (hd : HasDerivAt H (diagonal fun k ↦ (D k : ℂ)) s)
    (he : HasDerivAt E c s) (hη : 0 ≤ η) (j : Fin (Fintype.card n)) :
    let l := fun u ↦ (H u).sortedEigenvalues j
    let f := fun u ↦ max (-η) (min η (l u - E u))
    deriv f s ≠ 0 → |l s - E s| ≤ η ∧ ∃ v : n → ℂ, H s *ᵥ v = (l s : ℂ) • v ∧
      ∑ k, ‖v k‖ ^ 2 = 1 ∧ deriv f s = ∑ k, D k * ‖v k‖ ^ 2 - c := by
  intro l f h
  have hc : ContinuousAt H s := HasDerivAt.continuousAt (F := n → n → ℂ) hd
  have hl : ContinuousAt l s :=
    ((continuous_apply j).comp continuous_sortedEigenvalues).continuousAt.comp hc
  obtain ⟨hw, hx⟩ := hasDerivAt_of_clip_deriv_ne_zero (hl.sub he.continuousAt) hη h
  have hdl : HasDerivAt l (deriv f s + c) s := by
    simpa only [sub_add_cancel] using! hx.add he
  obtain ⟨v, hv, heig, hform⟩ := exists_eigenvector_of_hasDerivAt (.of_forall hH) hd hdl
  refine ⟨hw.le, v.ofLp, congrArg WithLp.ofLp heig, ?_, eq_sub_iff_add_eq.mpr ?_⟩
  · rw [← EuclideanSpace.norm_sq_eq, hv, one_pow]
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hform
    exact (congrArg Complex.re hform.symm).trans (re_star_dotProduct_diagonal_mulVec D v.ofLp)

/-! ### Integration along a random path -/

/-- A bound for the mean absolute derivative at each time controls the mean endpoint change. -/
@[blueprint "lem:integrate-random-path"
  (title := /-- Integrating a random velocity -/)
  (statement := /-- Let $X$ be a measurable finite matrix on an s-finite measure space and $f(A,s)$ jointly continuous, with $s\mapsto f(X,s)$ absolutely continuous on $[0,1]$ for every outcome. Suppose at each interior time the absolute derivative is bounded by an integrable function of integral at most $B\ge0$. Then $f(X,1)-f(X,0)$ is integrable with integral of its absolute value at most $B$. -/)
  (proof := /-- Apply the fundamental theorem of calculus on each path. The derivative is jointly measurable, so Tonelli's theorem reduces the bound to the estimate at a fixed time. -/)
  (latexEnv := "lemma")]
private theorem integral_abs_sub_path_le {n Ω : Type*} [Finite n] [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {X : Ω → Matrix n n ℂ} {f : Matrix n n ℂ → ℝ → ℝ}
    {B : ℝ} (hX : Measurable X) (hf : Continuous (Function.uncurry f))
    (hac : ∀ ω, AbsolutelyContinuousOnInterval (f (X ω)) 0 1) (hB : 0 ≤ B)
    (h : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ Ψ : Ω → ℝ, Integrable Ψ P ∧ ∫ ω, Ψ ω ∂P ≤ B ∧
      ∀ ω, |deriv (f (X ω)) s| ≤ Ψ ω) :
    Integrable (fun ω ↦ f (X ω) 1 - f (X ω) 0) P ∧
      ∫ ω, |f (X ω) 1 - f (X ω) 0| ∂P ≤ B := by
  let g := fun ω s ↦ ‖deriv (f (X ω)) s‖ₑ
  have hm : Measurable fun p : Ω × ℝ ↦ (X p.1, p.2) := by fun_prop
  have hg : Measurable (Function.uncurry g) := ((measurable_deriv_with_param hf).comp hm).eNorm
  have htime (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : ∫⁻ ω, g ω s ∂P ≤ ENNReal.ofReal B := by
    obtain ⟨Ψ, hi, hb, hv⟩ := h s hs
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal hb)
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω ↦ (abs_nonneg _).trans (hv ω))]
    refine lintegral_mono fun ω ↦ ?_
    unfold g
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hv ω)
  have hend : ∫⁻ ω, ‖f (X ω) 1 - f (X ω) 0‖ₑ ∂P ≤ ENNReal.ofReal B := by
    calc _ ≤ ∫⁻ ω, (∫⁻ s in Ioo (0 : ℝ) 1, g ω s) ∂P := by
            refine lintegral_mono fun ω ↦ ?_
            rw [← (hac ω).integral_deriv_eq_sub, intervalIntegral.integral_of_le zero_le_one,
              integral_Ioc_eq_integral_Ioo]
            exact eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ ω, g ω s ∂P := lintegral_lintegral_swap hg.aemeasurable
      _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal B :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono htime)
      _ = ENNReal.ofReal B := by simp
  have he (s : ℝ) : Measurable fun ω ↦ f (X ω) s :=
    hf.measurable.comp (hX.prodMk measurable_const)
  have hi : Integrable (fun ω ↦ f (X ω) 1 - f (X ω) 0) P :=
    ⟨((he 1).sub (he 0)).aestronglyMeasurable, hend.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_⟩
  simp only [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_eNorm hi.1]
  exact ENNReal.toReal_le_of_le_ofReal hB hend

/-- A common perturbation contributes nothing to the derivative along the line. -/
@[blueprint "lem:affine-diagonal-derivative"
  (title := /-- The diagonal velocity -/)
  (statement := /-- If $V_s=(1-s)V+sV'$ and $A$ is fixed, then $\operatorname{diag}V_s+A$ has derivative $\operatorname{diag}(V'-V)$. -/)
  (proof := /-- Differentiate the affine coordinates, apply \cref{lem:diagonal-path-derivative} and add the constant matrix. -/)
  (latexEnv := "lemma")]
private theorem hasDerivAt_diagonal_segment {n : Type*} [Finite n] [DecidableEq n]
    (V V' : n → ℝ) (A : Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ diagonal (fun k ↦ (((1 - u) * V k + u * V' k : ℝ) : ℂ)) + A)
      (diagonal fun k ↦ ((V' k - V k : ℝ) : ℂ)) s := by
  let _ := Fintype.ofFinite n
  have h : HasDerivAt (fun u : ℝ ↦ fun i ↦ (1 - u) * V i + u * V' i)
      (fun i ↦ V' i - V i) s := by
    refine hasDerivAt_pi.2 fun i ↦ ?_
    simpa [sub_eq_neg_add] using! (((hasDerivAt_id' s).const_sub 1).mul_const (V i)).add
      ((hasDerivAt_id' s).mul_const (V' i))
  exact HasDerivAt.add_const (F := n → n → ℂ) A (hasDerivAt_diagonal_ofReal h)

/-- Integrate a fixed-time velocity bound along the segment, with a Lipschitz centre. -/
@[blueprint "lem:clipped-segment"
  (title := /-- Integrating the clipped velocity -/)
  (statement := /-- Join $V$ to $V'$ by the line $W_s$ and centre at $E(W_s)$ with $E$ $1$-Lipschitz. Use the same Gaussian matrix of \cref{def:gaussian-ensemble-beta} throughout. Suppose that at each interior time the centre has derivative $c$ and one nonnegative integrable variable of mean at most $B\ge0$ bounds $\big|\sum_k(V'_k-V_k)|v_k|^2-c\big|$ for all unit eigenvectors in the window of \cref{def:clipped-edge}. Then each clipped label changes by at most $B$ in mean absolute value. -/)
  (proof := /-- The entries are affine, so each label is absolutely continuous by \cref{lem:eigenvalue-absolutely-continuous}. Subtraction and clipping preserve absolute continuity. Apply \cref{lem:integrate-random-path,lem:clipped-eigenvalue-velocity,lem:affine-diagonal-derivative} using \cref{cor:sorted-eigenvalues-continuous,lem:gaussian-ensemble-measurable,lem:gaussian-ensemble-probability,lem:gaussian-ensemble-hermitian,lem:real-diagonal-adjoint}. -/)
  (latexEnv := "lemma")]
private theorem integral_clippedEdge_sub_le_of_velocity {N : ℕ} {V V' : Fin N → ℝ} {t β B : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → Matrix (Fin N) (Fin N) ℂ}
    {E : (Fin N → ℝ) → ℝ} (hU : IsGaussianEnsemble U P β) (hE : LipschitzWith 1 E)
    (hB : 0 ≤ B) :
    let W := fun s : ℝ ↦ fun k ↦ (1 - s) * V k + s * V' k
    let H := fun ω s ↦ diagonal (fun k ↦ (W s k : ℂ)) + √t • U ω
    (∀ s ∈ Ioo (0 : ℝ) 1, ∃ c : ℝ, HasDerivAt (E ∘ W) c s ∧
      ∃ Ψ : Ω → ℝ, (∀ ω, 0 ≤ Ψ ω) ∧ Integrable Ψ P ∧ ∫ ω, Ψ ω ∂P ≤ B ∧
        ∀ ω (μ : ℝ) (v : Fin N → ℂ), H ω s *ᵥ v = (μ : ℂ) • v → ∑ k, ‖v k‖ ^ 2 = 1 →
          |μ - E (W s)| ≤ edgeHeight N → |∑ k, (V' - V) k * ‖v k‖ ^ 2 - c| ≤ Ψ ω) →
    ∀ j, ∫ ω, |clippedEdge V t (E V) (U ω) j - clippedEdge V' t (E V') (U ω) j| ∂P ≤ B := by
  intro W H hvel j
  have := hU.isProbabilityMeasure
  let f := fun A s ↦ clippedEdge (W s) t (E (W s)) A j
  have hW : ContDiff ℝ 1 W := by unfold W; fun_prop
  have hf : Continuous (Function.uncurry f) := by
    have hc := hW.continuous
    have hm : Continuous (fun p : Matrix (Fin N) (Fin N) ℂ × ℝ ↦
        diagonal (fun k ↦ (W p.2 k : ℂ)) + √t • p.1) :=
      (Continuous.matrix_diagonal (by fun_prop)).add (by fun_prop)
    have hl := (continuous_apply j).comp (continuous_sortedEigenvalues.comp hm)
    exact continuous_const.max (continuous_const.min
      (hl.sub (hE.continuous.comp (hc.comp continuous_snd))))
  have hH (ω : Ω) (s : ℝ) : (H ω s).IsHermitian :=
    (isHermitian_diagonal_ofReal _).add ((hU.isHermitian ω).smul (star_trivial _))
  have hac (ω : Ω) : AbsolutelyContinuousOnInterval (f (U ω)) 0 1 := by
    have hent (i k : Fin N) : ContDiff ℝ 1 (fun s ↦ H ω s i k) := by
      simp only [H, Matrix.add_apply, diagonal_apply, W]
      split_ifs
      · exact (Complex.ofRealCLM.contDiff.comp
          (by fun_prop : ContDiff ℝ 1 (fun s : ℝ ↦ (1 - s) * V i + s * V' i))).add contDiff_const
      · exact contDiff_const
    have hl := absolutelyContinuousOnInterval_sortedEigenvalues (a := 0) (b := 1)
      (fun s _ ↦ hH ω s) (fun i k ↦ (hent i k).contDiffOn.absolutelyContinuousOnInterval) j
    have he := hE.comp_absolutelyContinuousOnInterval
      (hW.contDiffOn.absolutelyContinuousOnInterval (a := 0) (b := 1))
    exact ((LipschitzWith.id.const_min _).const_max _).comp_absolutelyContinuousOnInterval
      (hl.sub he)
  have bound := integral_abs_sub_path_le (P := P) hU.measurable hf hac hB fun s hs ↦ ?_
  · have h₀ : W 0 = V := by ext; simp [W]
    have h₁ : W 1 = V' := by ext; simp [W]
    simpa only [f, h₀, h₁, abs_sub_comm] using bound.2
  obtain ⟨c, hc, Ψ, hp, hi, hb, hv⟩ := hvel s hs
  refine ⟨Ψ, hi, hb, fun ω ↦ ?_⟩
  by_cases hd : deriv (f (U ω)) s = 0
  · rw [hd, abs_zero]
    exact hp ω
  obtain ⟨hw, v, heig, hv1, heq⟩ := exists_eigenvector_of_clip_deriv_ne_zero (hH ω)
    (hasDerivAt_diagonal_segment V V' (√t • U ω) s) hc
    (show 0 ≤ edgeHeight N by unfold edgeHeight; positivity) j hd
  exact (congrArg abs heq).trans_le (hv ω _ v heig hv1 hw)

/-! ### The edge scales -/

/-- The exponent for the squared velocity is smaller than required by `2 / 3000`. -/
@[blueprint "lem:edge-velocity-rate"
  (title := /-- The velocity scale -/)
  (statement := /-- For fixed $A,L>0$ and $\kappa\in\mathbb R$ and large $N$, let $0\le t\le\kappa N^{-3/10}$ and let $\eta$ be as in \cref{def:edge-height}. Then $4N\eta^2 Lt^3\sqrt\eta\,A N^{502/3000}\le (N^{-2023/3000})^2$. -/)
  (proof := /-- The exponent on the left is $(3000-3880-2700-970+502)/3000=-4048/3000$. Absorb the constant by \cref{lem:smaller-power-negligible}. -/)
  (latexEnv := "lemma")]
private theorem eventually_velocity_rate {A L κ : ℝ} (hA : 0 < A) (hL : 0 < L) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ ∀ t : ℝ, 0 ≤ t → t ≤ κ * (N : ℝ) ^ (-3 / 10 : ℝ) →
      4 * N * edgeHeight N ^ 2 * (L * t ^ 3 * √(edgeHeight N) *
        (A * (N : ℝ) ^ (502 / 3000 : ℝ))) ≤ ((N : ℝ) ^ (-2023 / 3000 : ℝ)) ^ 2 := by
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (Real.eventually_mul_rpow_le (by norm_num : (-4048 / 3000 : ℝ) < -4046 / 3000)
      (4 * L * κ ^ 3 * A))] with N hn h
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  refine ⟨hn, fun t ht ht' ↦ ?_⟩
  unfold edgeHeight
  calc
    _ ≤ 4 * N * ((N : ℝ) ^ (-97 / 150 : ℝ)) ^ 2 *
        (L * (κ * (N : ℝ) ^ (-3 / 10 : ℝ)) ^ 3 * √((N : ℝ) ^ (-97 / 150 : ℝ)) *
          (A * (N : ℝ) ^ (502 / 3000 : ℝ))) := by gcongr
    _ = 4 * L * κ ^ 3 * A * (N : ℝ) ^ (-4048 / 3000 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hN.le, ← Real.rpow_mul_natCast hN.le,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]
      rw [show (-4048 / 3000 : ℝ) = 1 + (-97 / 150) * ↑(2 : ℕ) + (-3 / 10) * ↑(3 : ℕ) +
        (-97 / 150) * (1 / 2) + 502 / 3000 by norm_num]
      simp only [Real.rpow_add hN, Real.rpow_one]
      ring
    _ ≤ (N : ℝ) ^ (-4046 / 3000 : ℝ) := h
    _ = _ := by rw [← Real.rpow_mul_natCast hN.le]; norm_num

/-- **Static coupling at the right edge.** With the same Gaussian perturbation at both
endpoints, each clipped label changes little in mean. The threshold is uniform in the label. -/
@[blueprint "thm:clipped-edge-coupling"
  (title := /-- Coupling two spectra at the right edge -/)
  (statement := /-- Fix $C,\kappa\ge1$. For all sufficiently large $N$, let $V,V'$ be rigid with the same edge and scale as in \cref{def:edge-rigid,def:edge-tolerance}, and take a time from \cref{def:edge-time}. Centre each spectrum at its own critical value from \cref{def:edge-saddle}. With the same $U$ of \cref{def:gaussian-ensemble-beta} at both ends, the two values of \cref{def:clipped-edge} for any given label differ in mean absolute value by at most $N^{-2023/3000}$. -/)
  (proof := /-- Use \cref{thm:edge-regular-segment} along the line. Uniqueness identifies the centre with the Lipschitz selector of \cref{thm:edge-saddle-lipschitz}. Apply \cref{thm:edge-energy,lem:edge-velocity-rate,prop:velocity-window} at each time, then integrate by \cref{lem:clipped-segment}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_integral_clippedEdge_sub_le.{v} (C κ : ℝ) (hC : 1 ≤ C) (hκ : 1 ≤ κ) :
    ∃ N₀ : ℕ, ∀ {N : ℕ} {V V' : Fin N → ℝ} {e γ t ξ ξ' E E' β : ℝ}
      {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → Matrix (Fin N) (Fin N) ℂ},
      N₀ ≤ N → IsEdgeTime N κ t → IsEdgeRigid V e γ C (edgeTolerance N) →
      IsEdgeRigid V' e γ C (edgeTolerance N) → IsEdgeSaddle V t ξ E →
      IsEdgeSaddle V' t ξ' E' → IsGaussianEnsemble U P β →
      ∀ j, ∫ ω, |clippedEdge V t E (U ω) j - clippedEdge V' t E' (U ω) j| ∂P ≤
        (N : ℝ) ^ (-2023 / 3000 : ℝ) := by
  obtain ⟨A, hA, N₁, segment⟩ := exists_forall_regularSaddle_segment C κ hC hκ
  obtain ⟨L, hL, N₂, energy⟩ := exists_forall_integral_edge_energy_le.{v} A κ hA hκ
  obtain ⟨N₃, rate⟩ := eventually_atTop.mp
    (eventually_velocity_rate (κ := κ) (zero_lt_one.trans_le hA) hL)
  refine ⟨max (max N₁ N₂) N₃, ?_⟩
  intro N V V' e γ t ξ ξ' E E' β Ω _ P U hN time hV hV' hs hs' hU
  simp only [max_le_iff] at hN
  obtain ⟨⟨hn₁, hn₂⟩, hn₃⟩ := hN
  obtain ⟨hn, hrate⟩ := rate N hn₃
  have : Nonempty (Fin N) := ⟨⟨0, hn⟩⟩
  have ht : 0 < t := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) time.1)
    (zero_le_one.trans hκ)
  obtain ⟨_, F, -, hF, select⟩ := exists_edgeSaddle_lipschitz hn ht
  rw [((select V).2.1 _ _ hs).2, ((select V').2.1 _ _ hs').2]
  refine integral_clippedEdge_sub_le_of_velocity hU hF (by positivity) ?_
  intro s hso
  let W := fun u : ℝ ↦ fun k ↦ (1 - u) * V k + u * V' k
  obtain ⟨x, y, -, along⟩ := segment hn₁ time hV hV'
  have agree (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : F (W u) = y u :=
    ((select (W u)).2.1 _ _ (along u hu).1.toIsEdgeSaddle).2.symm
  obtain ⟨reg, hd, moment⟩ := along s (Ioo_subset_Icc_self hso)
  refine ⟨edgeDrift (W s) (V' - V) t (x s), hd.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhds hso.1 hso.2] with u hu using agree u (Ioo_subset_Icc_self hu)
  rw [agree s (Ioo_subset_Icc_self hso)]
  have hη : 0 < edgeHeight N := by unfold edgeHeight; positivity
  refine exists_velocity_bound_of_integral_energy_le (V := W s) (D := V' - V)
    (E := y s) (c := edgeDrift (W s) (V' - V) t (x s)) hU ht.le hη (by positivity) ?_
  rw [Fintype.card_fin]
  refine le_trans ?_ (hrate t ht.le time.2)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (energy (D := V' - V) hn₂ time reg hU).trans ?_
  exact mul_le_mul_of_nonneg_left moment (by positivity)

end RandomMatrix

end

end

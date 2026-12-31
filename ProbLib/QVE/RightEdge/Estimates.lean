/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.MatrixStability
public import ProbLib.QVE.RightEdge.Defs

import Architect
import ProbLib.Analysis.Stieltjes.Basic
import ProbLib.Analysis.Stieltjes.ExteriorComparison
import ProbLib.QVE.RightEdge.Comparison
import ProbLib.QVE.RightEdge.EdgeBound
import ProbLib.QVE.RightEdge.Expansion
import ProbLib.QVE.RightEdge.Transverse

/-!
# Uniform estimates at the right edge

One certificate bounds the solution and the stability scales near and above the edge.
The expansion controls a disk around the edge. The exterior transform and the height
estimate extend the bound to a strip. Near the edge the real parts have one sign,
keeping the quadratic coefficient away from zero.

## Main statements

* `RandomMatrix.exists_forall_estimates_of_edgeBound` gives the density expansion and
  the stability scales.

## Tags

quadratic vector equation, right edge, variance matrix
-/

public section

open Finset MeasureTheory ProbabilityTheory Filter Topology

namespace RandomMatrix

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
  {s : Matrix n n ℝ} {C p e Φ : ℝ}
variable [MeasurableSpace n] [DiscreteMeasurableSpace n] {γ A d : ℝ} {z : ℂ}

/-! ### Exterior bounds -/

/-- The edge bound controls the whole exterior, including real points. -/
-- leanbrowse: supporting = exterior integrals
@[blueprint "lem:edge-exterior-bound"
  (title := /-- Exterior bound -/)
  (statement := /-- For a nonempty matrix of \cref{def:variance-profile} with $L=1$, edge of \cref{def:right-edge} and bound of \cref{def:edge-bound}, $\lvert m_i(z)\rvert\le\Phi$ when $\Re z>e$ and $\Im z\ge0$. -/)
  (proof := /-- Compare the kernel of \cref{thm:qve-representation,lem:stieltjes-apply,lem:qve-extended-solution-eq} or the real integral of \cref{lem:right-edge-transform} with the reciprocal at $x\in(e,\Re z)$ using \cref{lem:right-edge-ae,lem:exterior-integrable}. Pass to the limit by \cref{lem:variance-profile-finite-bound,lem:right-edge-continuous,thm:edge-bound-iff}. -/)
  (latexEnv := "lemma")]
theorem EdgeBound.norm_extendedSolution_le (hb : EdgeBound s e Φ) (hs : IsVarianceProfile s C p 1)
    (he : IsRightEdge s e γ) (hz : 0 ≤ z.im) (hre : e < z.re) (i : n) :
    ‖QVE.extendedSolution s.toKernel 0 z i‖ ≤ Φ := by
  have h := hs.isVarianceProfileWithBoundedSolution
  have ha := he.ae_le h i
  refine le_trans ?_ (((edgeBound_iff hs).mp hb).2 i)
  refine ge_of_tendsto (((h.continuous_extendedSolution i).norm.tendsto e).mono_left
    nhdsWithin_le_nhds : Tendsto _ (𝓝[>] e) _) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hre)]
    with x (hx : e < x) (hx' : x < z.re)
  rw [he.extendedSolution_eq_neg_integral h hx, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  rcases hz.eq_or_lt with h0 | hp
  · have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simp [h0.symm])
    conv_lhs => rw [hz']
    rw [he.extendedSolution_eq_neg_integral h hre, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg_of_ae (ha.mono fun y hy ↦
        one_div_nonneg.2 (sub_nonneg.2 (hy.trans hre.le))))]
    exact integral_mono_ae (integrable_one_div_sub ha hre) (integrable_one_div_sub ha hx)
      (ha.mono fun y hy ↦ one_div_le_one_div_of_le (sub_pos.2 (hy.trans_lt hx))
        (sub_le_sub_right hx'.le y))
  rw [QVE.extendedSolution_of_im_pos measurable_zero hp,
    ← QVE.resolventTransform_spectralMeasure measurable_zero hp, resolventTransform_eq_integral_inv]
  refine norm_integral_le_of_norm_le (integrable_one_div_sub ha hx) ?_
  filter_upwards [ha] with y hy
  rw [norm_inv, one_div]
  refine inv_anti₀ (sub_pos.2 (hy.trans_lt hx)) ?_
  rw [norm_sub_rev]
  exact (sub_le_sub_right hx'.le y).trans (by simpa using Complex.re_le_norm (z - y))

/-- Outside a small disk the lower height pays for a short horizontal shift. -/
@[blueprint "lem:edge-strip"
  (title := /-- Thickening the exterior -/)
  (statement := /-- For a nonempty matrix of \cref{def:variance-profile} with $L=1$, edge of \cref{def:right-edge} and bound of \cref{def:edge-bound}, let $d>0$ and $2d\le(r/2)^2$ with $d\le r/2$. If $\lvert m_i\rvert\le\Phi+1$ when $\lvert\Re z-e\rvert+\Im z\le r$ in the open upper half-plane then \cref{def:matrix-solution-bounded-on} holds above $[e-d,\infty)$ with this bound. -/)
  (proof := /-- Use \cref{lem:edge-exterior-bound,lem:qve-extended-solution-eq} to the right. Otherwise outside the disk shift by $2d$ and use \cref{lem:qve-solution-lipschitz-height}. -/)
  (latexEnv := "lemma")]
private theorem strip (hs : IsVarianceProfile s C p 1) (hb : EdgeBound s e Φ)
    (he : IsRightEdge s e γ) {r : ℝ} (hd : 0 < d) (hdr : d ≤ r / 2)
    (hd' : 2 * d ≤ (r / 2) ^ 2)
    (h : ∀ z : ℂ, 0 < z.im → |z.re - e| + z.im ≤ r →
      ∀ i, ‖QVE.solution s.toKernel 0 z i‖ ≤ Φ + 1) :
    SolutionBoundedOn s (Set.Ici (e - d)) (Φ + 1) := by
  have ext (w : ℂ) (hw : 0 < w.im) (hw' : e < w.re) (i) :
      ‖QVE.solution s.toKernel 0 w i‖ ≤ Φ := by
    rw [← QVE.extendedSolution_of_im_pos measurable_zero hw]
    exact hb.norm_extendedSolution_le hs he hw.le hw' i
  intro z hz hy i
  change e - d ≤ z.re at hz
  by_cases ha : e < z.re
  · exact (ext z hy ha i).trans (by linarith)
  by_cases hl : |z.re - e| + z.im ≤ r
  · exact h z hy hl i
  rw [abs_of_nonpos (by linarith : z.re - e ≤ 0)] at hl
  let w := z + ((2 * d : ℝ) : ℂ)
  have hw : w.im = z.im := by simp [w]
  have hw' : 0 < w.im := hw.symm ▸ hy
  refine (norm_le_norm_add_norm_sub' _ (QVE.solution s.toKernel 0 w i)).trans
    (add_le_add (ext w hw' (by simp [w]; linarith) i) ?_)
  refine (QVE.norm_solution_sub_solution_le measurable_zero hy hw' i).trans ?_
  rw [hw, div_le_one (by positivity), ← sq]
  have heq : ‖z - w‖ = 2 * d := by simp [w, abs_of_pos hd]
  exact heq.trans_le (hd'.trans (pow_le_pow_left₀ (by linarith) (by linarith) 2))

/-- Compare the real second moment with the Poisson kernel one height above it. -/
@[blueprint "lem:constant-addition-poisson"
  (title := /-- Exterior Poisson comparison -/)
  (statement := /-- For a probability measure $\mu$ carried by $(-\infty,e]$, put $I_2(x)=\int(x-y)^{-2}d\mu(y)$. For $a>0$, $aI_2(e+a)\le2\Im m(e+a+ia)$. -/)
  (proof := /-- By \cref{lem:stieltjes-im,lem:exterior-deriv} the denominators differ by $a^2$, at most the real squared distance. -/)
  (latexEnv := "lemma")]
private theorem mul_secondMoment_le_im {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (he : ∀ᵐ y ∂μ, y ≤ e) {a : ℝ} (ha : 0 < a) :
    a * (∫ y, 1 / (e + a - y) ^ 2 ∂μ) ≤
      2 * (resolventTransform μ ((e + a : ℝ) + a * Complex.I)).im := by
  rw [im_resolventTransform]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
    zero_add, mul_one, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
    mul_zero, add_zero]
  have hi : Integrable (fun y ↦ a / ((y - (e + a)) ^ 2 + a ^ 2)) μ := by
    refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (a / a ^ 2) ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono_ae
    ((hasDerivAt_integral_one_div_sub he (lt_add_of_pos_right e ha)).1.const_mul _)
    (hi.const_mul _) ?_
  filter_upwards [he] with y hy
  have h : a ≤ e + a - y := by linarith
  have := ha.trans_le h
  rw [sub_sq_comm y, ← mul_div_assoc, ← mul_div_assoc, mul_one, div_le_div_iff₀
    (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le h 2) ha.le]


omit [DecidableEq n] in
/-- A square-root bound in the strip controls every exterior second moment. -/
@[blueprint "lem:constant-addition-upper"
  (title := /-- Upper moment bound -/)
  (statement := /-- For a nonempty matrix and an edge of \cref{def:right-edge}, if $V(z)\le D\sqrt{\Re z-e+\Im z}$ for $\Re z\ge e,\Im z>0$ then for all $a>0$, $\sqrt a I_2(e+a)\le 2D\sqrt2$. -/)
  (proof := /-- Combine \cref{lem:constant-addition-poisson,lem:matrix-average-im-integral,lem:qve-mean-transform} and divide by $\sqrt a$. -/)
  (latexEnv := "lemma")]
private theorem second_moment (he : IsRightEdge s e γ) {D : ℝ}
    (h : ∀ z : ℂ, e ≤ z.re → 0 < z.im → averageIm s z ≤ D * √(|z.re - e| + z.im))
    (a : ℝ) (ha : 0 < a) :
    √a * (∫ y, 1 / (e + a - y) ^ 2 ∂densityOfStates s) ≤ 2 * D * √2 := by
  let w : ℂ := (e + a : ℝ) + a * Complex.I
  have hw : 0 < w.im := by simpa [w] using ha
  have hm : ∀ᵐ y ∂densityOfStates s, y ≤ e := by
    filter_upwards [Measure.support_mem_ae] with y hy using he.isGreatest.2 hy
  have hv := h w (by simp [w, ha.le]) hw
  rw [averageIm_eq_integral s hw,
    ← QVE.im_resolventTransform_densityOfStates measurable_zero _ hw] at hv
  have ht := (mul_secondMoment_le_im hm ha).trans (mul_le_mul_of_nonneg_left hv two_pos.le)
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.2 ha)
  rw [← mul_assoc, Real.mul_self_sqrt ha.le]
  refine ht.trans_eq ?_
  simp only [w, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
    zero_add, mul_one, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
    mul_zero, add_zero, add_sub_cancel_left, abs_of_pos ha, ← two_mul, Real.sqrt_mul two_pos.le]
  ring

omit [DecidableEq n] [Nonempty n] in
/-- The exterior moment bounds the imaginary part at every height. -/
@[blueprint "lem:edge-exterior-im"
  (title := /-- Exterior imaginary part -/)
  (statement := /-- For an edge of \cref{def:right-edge} and $\Re z>e$, $\Im z>0$, $V(z)\le\Im z I_2(\Re z)$ for \cref{def:matrix-average-im}. -/)
  (proof := /-- Drop the squared height in the denominator in \cref{lem:matrix-average-im-integral,lem:qve-mean-transform,lem:stieltjes-im}. Use \cref{lem:exterior-deriv} for integrability. -/)
  (latexEnv := "lemma")]
private theorem exterior_im (he : IsRightEdge s e γ) (hz : 0 < z.im) (hx : e < z.re) :
    averageIm s z ≤ z.im * ∫ y, 1 / (z.re - y) ^ 2 ∂densityOfStates s := by
  have hm : ∀ᵐ y ∂densityOfStates s, y ≤ e := by
    filter_upwards [Measure.support_mem_ae] with y hy using he.isGreatest.2 hy
  rw [averageIm_eq_integral s hz, ← QVE.im_resolventTransform_densityOfStates measurable_zero _ hz,
    im_resolventTransform, ← integral_const_mul]
  refine integral_mono_ae ?_ ((hasDerivAt_integral_one_div_sub hm hx).1.const_mul _) ?_
  · refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (z.im / z.im ^ 2) ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left hz.le (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
  · filter_upwards [hm] with y hy
    have := sub_pos.2 (hy.trans_lt hx)
    rw [← mul_div_assoc, mul_one, sub_sq_comm y]
    exact div_le_div_of_nonneg_left hz.le (by positivity) (le_add_of_nonneg_right (sq_nonneg _))

/-! ### Stability scales -/

/-- Near the edge all terms in the quadratic coefficient have the same sign. -/
@[blueprint "lem:edge-sigma"
  (title := /-- Quadratic coefficient -/)
  (statement := /-- For a nonempty matrix of \cref{def:variance-profile} with $L=1$ and certificate of \cref{def:right-edge-certificate}, if $\Im z>0$ and $\lvert m_i(z)+u_i\rvert\le u_i/3$ then $\lvert\sigma(z)\rvert\ge1/2$ for \cref{def:shape-sigma}. -/)
  (proof := /-- By \cref{lem:variance-profile-finite-bound,lem:matrix-global-profile,lem:perron-norm-le,prop:saturated-perron-uniform,lem:profile-finite,lem:qve-extended-solution-eq} the positive Perron vector has mean square one. Use $2f^3+1\ge3f^2$ and $\Re m_i/\lvert m_i\rvert\le-1/2$ in \cref{def:qve-cubic-sigma}. -/)
  (latexEnv := "lemma")]
private theorem sigma_lower (hs : IsVarianceProfile s C p 1) (c : EdgeCertificate s e)
    (hz : 0 < z.im) (h : ∀ i, ‖QVE.solution s.toKernel 0 z i + c.u i‖ ≤ c.u i / 3) :
    1 / 2 ≤ |QVE.shapeSigma (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 z| := by
  let μ : Measure n := uniformOn Set.univ
  let f := QVE.saturatedPerron μ (fun i j ↦ Fintype.card n * s i j) 0 z
  let m := QVE.solution s.toKernel 0 z
  obtain ⟨_, _, hpf⟩ := QVE.exists_forall_isPerronFunction_saturatedPerron C.toNNReal 0
    (√(Fintype.card n / p)) ‖z‖ (ENNReal.ofReal p) 1
  have hf := (hpf hs.isVarianceProfileWithBoundedSolution.hasBoundedSolution_profile
    z trivial hz.le le_rfl).2
  have hsq : ∫ i, f i ^ 2 ∂μ = 1 := hf.integral_sq
  have hi (i) : (m i).re / ‖m i‖ * f i ^ 3 ≤ (1 - 3 * f i ^ 2) / 4 := by
    have hp : 0 < f i := (hf.pos_and_norm_le i).1
    have hu := c.pos i
    have hr : (m i).re + c.u i ≤ c.u i / 3 := by
      simpa [m] using (Complex.re_le_norm _).trans (h i)
    have hm : ‖m i‖ ≤ c.u i / 3 + c.u i := by
      have ha := norm_sub_le (m i + (c.u i : ℂ)) (c.u i : ℂ)
      rw [add_sub_cancel_right, Complex.norm_real, Real.norm_of_nonneg hu.le] at ha
      exact ha.trans (add_le_add (h i) le_rfl)
    have hn : 0 < ‖m i‖ := lt_of_lt_of_le (by linarith : 0 < -(m i).re)
      ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
    have ht : (m i).re / ‖m i‖ ≤ -(1 / 2) := (div_le_iff₀ hn).2 (by linarith)
    linarith only [mul_le_mul_of_nonneg_right ht (pow_nonneg hp.le 3),
      mul_nonneg (sq_nonneg (f i - 1)) (by positivity : 0 ≤ 2 * f i + 1)]
  rw [QVE.shapeSigma, QVE.cubicSigma, QVE.profileKernel_uniformOn,
    QVE.extendedSolution_of_im_pos measurable_zero hz]
  refine le_trans ?_ (neg_le_abs _)
  have ht := integral_mono (μ := μ) .of_finite .of_finite hi
  rw [integral_div, integral_sub .of_finite .of_finite, integral_const_mul, hsq,
    integral_const, probReal_univ, one_smul] at ht
  change 1 / 2 ≤ -(∫ i, (m i).re / ‖m i‖ * f i ^ 3 ∂μ)
  linarith

omit [DecidableEq n] [Nonempty n] in
/-- In the far part of the strip either the height or the exterior distance is large. -/
@[blueprint "lem:edge-scales"
  (title := /-- Linear and critical scales -/)
  (statement := /-- Let $r>0,d\le r/2$, $D\in\mathbb R$, $A\ge2$, $A\ge D$ and $D\le A^2\sqrt{r/2}$, $\Phi+1\le A^2r/2$. For an edge of \cref{def:right-edge}, assume $\sqrt a I_2(e+a)\le D$, $0<V\le\Phi+1$ and $\lvert\sigma\rvert\ge1/2$ if $\lvert\Re z-e\rvert+\Im z\le r$. Above $[e-d,\infty)$ at positive height, $\omega\ge1/A$ and for $a=\Re z-e>0$, $V\le A\Im z/\sqrt a$, $\sqrt a\le A\,\mathrm{linearScale}(s,z)$. -/)
  (proof := /-- Use \cref{lem:edge-exterior-im} and the nonnegative terms of \cref{def:matrix-linear-scale,def:matrix-critical-scale,def:qve-linear-scale,def:qve-critical-scale,def:cubic-error-linear-size,def:cubic-error-critical-size}. -/)
  (latexEnv := "lemma")]
private theorem scales (he : IsRightEdge s e γ) {D r : ℝ} (hA : 2 ≤ A) (hD : D ≤ A)
    (hd : d ≤ r / 2) (hr : 0 < r) (h₁ : D ≤ A ^ 2 * √(r / 2))
    (h₂ : Φ + 1 ≤ A ^ 2 * (r / 2))
    (hm : ∀ a : ℝ, 0 < a → √a * (∫ y, 1 / (e + a - y) ^ 2 ∂densityOfStates s) ≤ D)
    (hx : e - d ≤ z.re) (hz : 0 < z.im) (hv : 0 < averageIm s z) (hv' : averageIm s z ≤ Φ + 1)
    (hσ : |z.re - e| + z.im ≤ r →
      1 / 2 ≤ |QVE.shapeSigma (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 z|) :
    1 / A ≤ criticalScale s z ∧ (e < z.re →
      averageIm s z ≤ A * z.im / √(z.re - e) ∧ √(z.re - e) ≤ A * linearScale s z) := by
  have hA' : 0 < A := by linarith
  have ext (ha : e < z.re) : √(z.re - e) * averageIm s z ≤ D * z.im := by
    have h := hm _ (sub_pos.2 ha)
    rw [add_sub_cancel] at h
    refine (mul_le_mul_of_nonneg_left (exterior_im he hz ha) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_left_comm, mul_comm D]
    exact mul_le_mul_of_nonneg_left h hz.le
  constructor
  · unfold criticalScale QVE.criticalScale CubicEquation.criticalSize
    change 1 / A ≤ √(z.im / averageIm s z) + averageIm s z + _
    by_cases h : |z.re - e| + z.im ≤ r
    · exact (one_div_le_one_div_of_le two_pos hA).trans ((hσ h).trans
        (le_add_of_nonneg_left (by positivity)))
    refine le_trans ?_ (le_add_of_nonneg_right (abs_nonneg _))
    refine le_trans ?_ (le_add_of_nonneg_right hv.le)
    rw [Real.le_sqrt (by positivity) (by positivity), div_pow, one_pow,
      div_le_div_iff₀ (by positivity) hv, one_mul]
    by_cases hy : r / 2 ≤ z.im
    · exact (hv'.trans h₂).trans (by rw [mul_comm]; gcongr)
    have ha : r / 2 ≤ z.re - e := by grind [abs_le]
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.2 (by positivity : 0 < r / 2))
    refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ha) hv.le).trans ?_
    exact (ext (by linarith)).trans ((mul_le_mul_of_nonneg_right h₁ hz.le).trans_eq (by ring))
  · intro ha
    have ht := (ext ha).trans (mul_le_mul_of_nonneg_right hD hz.le)
    refine ⟨(le_div_iff₀ (Real.sqrt_pos.2 (sub_pos.2 ha))).2 (by rwa [mul_comm]), ?_⟩
    unfold linearScale QVE.linearScale CubicEquation.linearSize
    change _ ≤ A * (z.im / averageIm s z + averageIm s z * (averageIm s z + _))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hA'.le)
    rwa [← mul_div_assoc, le_div_iff₀ hv]


/-- Besides a bound on the strip we get the square-root bound and a sign near the edge. -/
@[blueprint "lem:edge-strip-im"
  (title := /-- Size on the strip -/)
  (statement := /-- For a nonempty matrix of \cref{def:variance-profile} with $L=1$, edge of \cref{def:right-edge} and certificate of \cref{def:right-edge-certificate} bounded by $\Phi$, assume $\lvert m_i+u_i\rvert\le K\sqrt{\lvert z-e\rvert}$ within radius $r>0$ in the open upper half-plane, $K\ge1$, $K\sqrt r\le1/(3(1+\lvert C\rvert))$. For $0<d\le r/2$, $2d\le(r/2)^2$, the strip above $[e-d,\infty)$ has bound $\Phi+1$ and $0<V\le\min(\Phi+1,D\sqrt t)$ for $t=\lvert\Re z-e\rvert+\Im z$, $D=\max(K,(\Phi+1)/\sqrt r)$. For $t\le r$, $\lvert\sigma\rvert\ge1/2$. -/)
  (proof := /-- Use \cref{lem:edge-inverse-upper,lem:edge-strip,lem:edge-sigma} and average using \cref{lem:matrix-average-im-integral,lem:qve-solution-im-pos}. -/)
  (latexEnv := "lemma")]
private theorem strip_bounds (hs : IsVarianceProfile s C p 1) (he : IsRightEdge s e γ)
    (c : EdgeCertificate s e) (hu : ∀ i, c.u i ≤ Φ) {K r : ℝ} (hK : 1 ≤ K)
    (hr : 0 < r) (hd : 0 < d) (hdr : d ≤ r / 2) (hd' : 2 * d ≤ (r / 2) ^ 2)
    (hkr : K * √r ≤ 1 / (3 * (1 + |C|)))
    (h : ∀ z : ℂ, 0 < z.im → ‖z - e‖ ≤ r → ∀ i,
      ‖QVE.solution s.toKernel 0 z i + c.u i‖ ≤ K * √‖z - e‖) :
    SolutionBoundedOn s (Set.Ici (e - d)) (Φ + 1) ∧
    ∀ z : ℂ, e - d ≤ z.re → 0 < z.im →
      0 < averageIm s z ∧ averageIm s z ≤ Φ + 1 ∧
      averageIm s z ≤ max K ((Φ + 1) / √r) * √(|z.re - e| + z.im) ∧
      (|z.re - e| + z.im ≤ r →
        1 / 2 ≤ |QVE.shapeSigma (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j) 0 z|) := by
  have near (w : ℂ) (hw : 0 < w.im) (ht : |w.re - e| + w.im ≤ r) (i) :
      ‖QVE.solution s.toKernel 0 w i + c.u i‖ ≤ K * √(|w.re - e| + w.im) := by
    have hn : ‖w - e‖ ≤ |w.re - e| + w.im := by
      simpa [abs_of_pos hw] using Complex.norm_le_abs_re_add_abs_im (w - e)
    exact (h w hw (hn.trans ht) i).trans (by gcongr)
  have small (t : ℝ) (ht : t ≤ r) : K * √t ≤ 1 / (3 * (1 + |C|)) :=
    le_trans (by gcongr) hkr
  have hb := strip hs ⟨c, hu⟩ he hd hdr hd' (by
    intro w hw ht i
    have h₁ := (near w hw ht i).trans (small _ ht)
    have h₂ := norm_sub_le (QVE.solution s.toKernel 0 w i + c.u i) (c.u i : ℂ)
    rw [add_sub_cancel_right, Complex.norm_real, Real.norm_of_nonneg (c.pos i).le] at h₂
    linarith [hu i, one_div_le_one_div_of_le one_pos
      (by linarith [abs_nonneg C] : (1 : ℝ) ≤ 3 * (1 + |C|))])
  refine ⟨hb, fun w hx hw ↦ ?_⟩
  have hav (a : ℝ) (ha : ∀ i, (QVE.solution s.toKernel 0 w i).im ≤ a) : averageIm s w ≤ a := by
    rw [averageIm_eq_integral s hw]
    simpa using integral_mono (μ := uniformOn Set.univ) .of_finite (integrable_const a) ha
  have hv := hav _ fun i ↦ (Complex.im_le_norm _).trans (hb w hx hw i)
  refine ⟨?_, hv, ?_, fun ht ↦ sigma_lower hs c hw fun i ↦ ?_⟩
  · rw [averageIm_eq_integral s hw]
    exact integral_pos_of_ae_pos .of_finite (.of_forall (QVE.im_solution_pos measurable_zero hw))
  · rcases le_total (|w.re - e| + w.im) r with ht | ht
    · refine le_trans (hav _ fun i ↦ ?_) (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.sqrt_nonneg _))
      simpa using (Complex.im_le_norm _).trans (near w hw ht i)
    · refine hv.trans ((div_le_iff₀ (by positivity)).1 ?_)
      have hΦ := (norm_nonneg _).trans (hb w hx hw (Classical.arbitrary n))
      exact (div_le_div_of_nonneg_left hΦ (by positivity) (Real.sqrt_le_sqrt ht)).trans
        (le_max_right _ _)
  · have h₀ := (c.inv_le_and_le hs i).1.trans (c.inv_le_and_le hs i).2
    refine ((near w hw ht i).trans (small _ ht)).trans ?_
    rw [show 1 / (3 * (1 + |C|)) = (1 + |C|)⁻¹ / 3 by
      rw [mul_comm, ← div_div, one_div]]
    exact div_le_div_of_nonneg_right ((inv_le_comm₀ (by positivity) (c.pos i)).2 h₀)
      (by positivity)

/-- Bounds on the mean cube give bounds on the positive scale. -/
@[blueprint "lem:edge-scale-interval"
  (title := /-- Scale interval -/)
  (statement := /-- If $K\ge1$, $B\in[1/K,K]$, $\gamma>0$ and $\gamma^3 B=1$, then $1/K\le\gamma\le K$. -/)
  (proof := /-- First bound the cube, then compare with one. -/)
  (latexEnv := "lemma")]
private theorem scale_interval {K B : ℝ} (hK : 1 ≤ K) (hg : 0 < γ)
    (heq : γ ^ 3 * B = 1) (hl : 1 / K ≤ B) (hh : B ≤ K) : 1 / K ≤ γ ∧ γ ≤ K := by
  have h₁ : 1 / K ≤ γ ^ 3 := (div_le_iff₀ (by positivity)).2
    (heq.symm.trans_le (mul_le_mul_of_nonneg_left hh (by positivity)))
  have h₂ : γ ^ 3 ≤ K := by
    have h := (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ γ ^ 3)).trans_eq heq
    rwa [← mul_div_assoc, mul_one, div_le_one (by positivity)] at h
  rcases le_total γ 1 with h | h
  · exact ⟨h₁.trans (pow_le_of_le_one hg.le h (by decide)), h.trans hK⟩
  · exact ⟨(one_div_le_one_div_of_le one_pos hK).trans (by simpa using h),
      (le_self_pow₀ h (by decide)).trans h₂⟩

/-! ### Uniform estimates -/

/-- The edge bound gives the expansion, exterior second moment and stability scales in a strip. -/
@[blueprint "thm:edge-estimates"
  (title := /-- Estimates at the right edge -/)
  (statement := /-- Fix $C,p,\Phi$ with $p>0$. Uniformly for nonempty matrices of \cref{def:variance-profile} with $L=1$ satisfying \cref{def:edge-bound}, there are $A\ge1,d>0$ giving \cref{def:matrix-solution-bounded-on} with bound $\Phi+1$ above $[e-d,\infty)$, an edge of \cref{def:right-edge} with $1/A\le\gamma\le A$, density error $\lvert\pi\rho(e-x)-\gamma^{3/2}\sqrt x\rvert\le Ax$ on $[0,d]$, and $\sqrt a I_2(e+a)\le A$ for $a>0$. For $\Re z\ge e-d$ and $\Im z>0$, $\omega\ge1/A$, $V\le A\sqrt{\lvert\Re z-e\rvert+\Im z}$, and if $a=\Re z-e>0$, $V\le A\Im z/\sqrt a$ and $\sqrt a\le A\,\mathrm{linearScale}(s,z)$. -/)
  (proof := /-- Identify the edge using \cref{thm:right-edge-exists,thm:edge-bound-iff}. Apply \cref{lem:edge-weight-normalization,lem:edge-expansion,lem:edge-scale-interval,lem:qve-extended-solution-eq}, shrink the radius and use \cref{lem:edge-strip-im,lem:constant-addition-upper,lem:edge-scales}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_estimates_of_edgeBound.{u} (C p Φ : ℝ) (hp : 0 < p) :
    ∃ A d : ℝ, 1 ≤ A ∧ 0 < d ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [Nonempty n] {s : Matrix n n ℝ}
      {e : ℝ}, IsVarianceProfile s C p 1 → EdgeBound s e Φ →
      SolutionBoundedOn s (Set.Ici (e - d)) (Φ + 1) ∧
      (∃ γ : ℝ, IsRightEdge s e γ ∧ 1 / A ≤ γ ∧ γ ≤ A ∧
        ∀ x ∈ Set.Icc (0 : ℝ) d,
          |Real.pi * QVE.densityAt s.toKernel 0 (uniformOn Set.univ) (e - x) -
            γ ^ (3 / 2 : ℝ) * √x| ≤ A * x) ∧
      (∀ a : ℝ, 0 < a → √a * (∫ y, 1 / (e + a - y) ^ 2 ∂densityOfStates s) ≤ A) ∧
      ∀ z : ℂ, e - d ≤ z.re → 0 < z.im →
        1 / A ≤ criticalScale s z ∧
        averageIm s z ≤ A * √(|z.re - e| + z.im) ∧
        (e < z.re → averageIm s z ≤ A * z.im / √(z.re - e) ∧
          √(z.re - e) ≤ A * linearScale s z) := by
  obtain ⟨K, δ, hK, hδ, expand⟩ := exists_forall_expansion_of_edgeCertificate.{u} C p Φ hp
  let r := min δ ((1 / (3 * (1 + |C|)) / K) ^ 2)
  let d := min (r / 2) ((r / 2) ^ 2 / 2)
  have hr : 0 < r := by unfold r; positivity
  have hd : 0 < d := by unfold d; positivity
  have hdr : d ≤ r / 2 := min_le_left _ _
  have hkr : K * √r ≤ 1 / (3 * (1 + |C|)) := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact Real.sqrt_le_iff.2 ⟨by positivity, min_le_right _ _⟩
  let L := max K ((Φ + 1) / √r)
  let D := 2 * L * √2
  let A := max (max 2 L) (max D (max (D / √(r / 2)) ((Φ + 1) / (r / 2))))
  have hA : 2 ≤ A := le_max_of_le_left (le_max_left _ _)
  have hL : L ≤ A := le_max_of_le_left (le_max_right _ _)
  have hD : D ≤ A := le_max_of_le_right (le_max_left _ _)
  have hKA : K ≤ A := (le_max_left _ _).trans hL
  have hsq : A ≤ A ^ 2 := by nlinarith
  have h₁ : D ≤ A ^ 2 * √(r / 2) := (div_le_iff₀ (by positivity)).1
    ((le_max_of_le_right (le_max_of_le_right (le_max_left _ _))).trans hsq)
  have h₂ : Φ + 1 ≤ A ^ 2 * (r / 2) := (div_le_iff₀ (by positivity)).1
    ((le_max_of_le_right (le_max_of_le_right (le_max_right _ _))).trans hsq)
  refine ⟨A, d, by linarith, hd, ?_⟩
  intro n _ _ _ _ _ s e hs hb
  obtain ⟨b, γ, he⟩ := hs.exists_isRightEdge
  obtain rfl := he.isGreatest.unique ((edgeBound_iff hs).mp hb).1
  obtain ⟨c, hu, hn⟩ := hb.normalized
  obtain ⟨heq, hl, hh, herr, hnear⟩ := expand hs he c hu hn
  obtain ⟨hg, hg'⟩ := scale_interval hK he.pos heq hl hh
  have hrδ : r ≤ δ := min_le_left _ _
  obtain ⟨hstrip, hv⟩ := strip_bounds hs he c hu hK hr hd hdr
    (by linarith [show d ≤ (r / 2) ^ 2 / 2 from min_le_right _ _]) hkr (by
      intro z hz hz'
      rw [← QVE.extendedSolution_of_im_pos measurable_zero hz]
      exact hnear z hz.le (hz'.trans hrδ))
  have hm := second_moment he (D := L) fun z hx hz ↦ (hv z (by linarith) hz).2.2.1
  refine ⟨hstrip, ⟨γ, he, (one_div_le_one_div_of_le (by positivity) hKA).trans hg,
    hg'.trans hKA, fun x hx ↦ (herr x ⟨hx.1, by linarith [hx.2]⟩).trans
      (mul_le_mul_of_nonneg_right hKA hx.1)⟩, fun a ha ↦ (hm a ha).trans hD, ?_⟩
  intro z hx hz
  obtain ⟨hpos, hbound, him, hσ⟩ := hv z hx hz
  obtain ⟨hω, hlin⟩ := scales he hA hD hdr hr h₁ h₂ hm hx hz hpos hbound hσ
  exact ⟨hω, him.trans (mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _)), hlin⟩

end RandomMatrix

end

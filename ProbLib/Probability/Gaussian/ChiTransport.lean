/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Probability.HasLaw
public import ProbLib.Probability.Gaussian.Chi

import Architect
import ProbLib.Analysis.LpNormBound
import ProbLib.Probability.Quantile
import ProbLib.Probability.QuantileTransport
import ProbLib.Probability.UniformIntegrability

/-!
# Coupling of chi variables with normal variables

One normal input generates a chi variable in every dimension by monotone transport.
The limit of the chi distribution functions identifies the pointwise limit of the
shifted transports. Their uniform fourth moment bound gives convergence in mean square.

## Main statements

* `ProbabilityTheory.exists_chi_transport`

## Tags

Tracy–Widom law, stochastic Airy operator, soft edge
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Inverting the chi limit -/

/-- The standard normal CDF increases strictly. -/
@[blueprint "lem:phi-inc"
  (title := /-- Strict increase -/)
  (statement := /-- The standard normal CDF $\Phi$ is strictly increasing. -/)
  (proof := /-- Each interval $(x,y]$ with $x<y$ has positive mass. -/)
  (latexEnv := "lemma")]
private theorem strictMono_normal_cdf : StrictMono (cdf (gaussianReal 0 1)) := by
  intro x y hxy
  by_contra! h
  have h0 := (cdf (gaussianReal 0 1)).measure_Ioc x y
  rw [measure_cdf, ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 h)] at h0
  have hv := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero, sub_nonpos] at hv
  exact hxy.not_ge hv

/-- The shifted chi quantiles converge pointwise at every Gaussian input. -/
@[blueprint "lem:chi-inv"
  (title := /-- Quantile transports $T_d$ from $N(0,1)$ -/)
  (statement := /-- For \cref{def:tw-chi} one can attain $T_d(z)-\sqrt d\to z/\sqrt2$. -/)
  (proof := /-- Invert by \cref{lem:cdf-continuous-at,thm:cdf-map,inst:chi,lem:phi-inc,thm:chi-clt}. -/)
  (latexEnv := "lemma")]
private theorem exists_chi_quantiles :
    ∃ T : ℕ → ℝ → ℝ, (∀ d, Measurable (T d)) ∧
      (∀ d, HasLaw (T d) (chiLaw d) (gaussianReal 0 1)) ∧
      ∀ z, Tendsto (fun d : ℕ ↦ T d z - √d) atTop (𝓝 (z / √2)) := by
  have hc : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.2 fun _ ↦
      continuousAt_cdf (gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp))
  choose T hm hT _ hq using fun d ↦ exists_quantile_transport hc (chiLaw d)
  refine ⟨T, hm, hT, fun z ↦ ?_⟩
  have hs := strictMono_normal_cdf
  have hz : cdf (gaussianReal 0 1) z ∈ Ioo (0 : ℝ) 1 :=
    ⟨(cdf_nonneg _ (z - 1)).trans_lt (hs (by linarith)),
      (hs (show z < z + 1 by linarith)).trans_le (cdf_le_one _ _)⟩
  have he (d : ℕ) (x : ℝ) : T d z - √d ≤ x ↔
      cdf (gaussianReal 0 1) z ≤ cdf (chiLaw d) (√d + x) := by
    rw [sub_le_iff_le_add, add_comm, hq d z hz]
  refine tendsto_order.2 ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hxz := hs ((lt_div_iff₀' (by positivity : 0 < √(2 : ℝ))).1 hx)
    filter_upwards [(tendsto_cdf_chiLaw x).eventually (gt_mem_nhds hxz)] with d hd
    exact lt_of_not_ge fun h ↦ (not_le_of_gt hd) ((he d x).1 h)
  · obtain ⟨y, hy, hyx⟩ := exists_between hx
    have hzy := hs ((div_lt_iff₀' (by positivity : 0 < √(2 : ℝ))).1 hy)
    filter_upwards [(tendsto_cdf_chiLaw y).eventually (lt_mem_nhds hzy)] with d hd
    exact lt_of_le_of_lt ((he d y).2 (le_of_lt hd)) hyx

/-! ### Mean square convergence -/

/-- A fourth moment bound upgrades the pointwise limit to a mean square limit. -/
@[blueprint "lem:chi-l2"
  (title := /-- Mean square limit for $X_d=T_d(Z)-\sqrt d$, $Z\sim N(0,1)$ -/)
  (statement := /-- If $X_d\to Z/\sqrt2$ pointwise with bounded $L^4$ norms, then also in $L^2$. -/)
  (proof := /-- Use Vitali with \cref{lem:ui-higher,lem:moment-norm}. -/)
  (latexEnv := "lemma")]
private theorem chi_mean_square {T : ℕ → ℝ → ℝ} {K : ℝ}
    (hK : ∀ d : ℕ, eLpNorm (fun z ↦ T d z - √d) 4 (gaussianReal 0 1) ≤ ENNReal.ofReal K)
    (ht : ∀ z, Tendsto (fun d : ℕ ↦ T d z - √d) atTop (𝓝 (z / √2))) :
    Tendsto (fun d : ℕ ↦ ∫ z, (T d z - √d - z / √2) ^ 2 ∂gaussianReal 0 1) atTop (𝓝 0) := by
  let f := fun (d : ℕ) (z : ℝ) ↦ T d z - √d
  let g := fun z : ℝ ↦ z / √2
  have hf (d : ℕ) : MemLp (f d) 2 (gaussianReal 0 1) :=
    (memLp_of_eLpNorm_le four_ne_zero (hK d)).mono_exponent (by norm_num)
  have hg : MemLp g 2 (gaussianReal 0 1) := by
    simpa [g, div_eq_mul_inv] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).mul_const (√2)⁻¹
  have hu : UnifIntegrable f 2 (gaussianReal 0 1) :=
    unifIntegrable_of_eLpNorm_le (by norm_num) (by norm_num : (2 : ℝ≥0∞) < 4)
      ENNReal.ofReal_ne_top hK
  have hlim := tendsto_Lp_finite_of_tendsto_ae one_le_two (by norm_num)
    (fun d ↦ (hf d).aestronglyMeasurable) hg hu (ae_of_all _ ht)
  have hr := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).pow 2
  simp only [Function.comp_def, ENNReal.toReal_zero, zero_pow two_ne_zero] at hr
  refine hr.congr fun d ↦ ?_
  have hm : MemLp (f d - g) (↑(2 : ℕ)) (gaussianReal 0 1) := by
    simpa using (hf d).sub hg
  simpa [toReal_eLpNorm, Real.norm_eq_abs, sq_abs, f, g] using
    (lpNorm_natCast_pow (by decide : (2 : ℕ) ≠ 0) hm)

/-- A family of normal-to-chi transports with a common moment bound.
At zero degrees the bias must vanish. -/
@[blueprint "def:tw-transport-data"
  (title := /-- Transport data -/)
  (statement := /-- For a standard normal $Z$, let measurable $T_d$ give $T_d(Z)$ law \cref{def:tw-chi}. Require $X_d=T_d(Z)-\sqrt d\in L^4$, $X_d\to Z/\sqrt2$ in mean square, $E|X_d|^4\le C$, $|EX_d|\le C/\sqrt d$ with $C\ge0$ and zero bias for $d=0$. -/)]
structure IsChiTransport (T : ℕ → ℝ → ℝ) (C : ℝ) : Prop where
  /-- The common bound is nonnegative. -/
  nonneg : 0 ≤ C
  /-- Each coordinate map is measurable. -/
  meas : ∀ d, Measurable (T d)
  /-- Each output has the prescribed chi distribution. -/
  law : ∀ d, HasLaw (T d) (chiLaw d) (gaussianReal 0 1)
  /-- The shifted outputs converge in mean square. -/
  limit : Tendsto (fun d ↦ ∫ z, (T d z - √(d : ℝ) - z / √2) ^ 2 ∂gaussianReal 0 1)
    atTop (𝓝 0)
  /-- Each shifted output has a finite fourth moment. -/
  memLp : ∀ d : ℕ, MemLp (fun z ↦ T d z - √d) 4 (gaussianReal 0 1)
  /-- Uniform bounds on the bias and fourth moment. -/
  moments : ∀ d : ℕ,
    |∫ z, (T d z - √(d : ℝ)) ∂gaussianReal 0 1| ≤ C / √(d : ℝ) ∧
    (∫ z, |T d z - √(d : ℝ)| ^ 4 ∂gaussianReal 0 1) ≤ C

/-- A single standard normal generates chi variables in every dimension.
After shifting by the square root of the dimension they converge in mean square
to the input divided by the square root of two. Their fourth moments stay bounded
and the absolute bias is at most a constant divided by the square root of the dimension. -/
@[blueprint "lem:tw-transport"
  (title := /-- Transport $Z\sim N(0,1)$ to $T_d\sim\chi_d$ with $X=T_d-\sqrt d$ -/)
  (statement := /-- There exist transports and a common bound as in \cref{def:tw-transport-data}. -/)
  (proof := /-- Transport to \cref{def:tw-chi} by \cref{lem:chi-inv}. Use \cref{thm:chi-mom,lem:memlp-of-bound,lem:moment-norm} for the bounds and \cref{lem:chi-l2} for the limit. -/)
  (latexEnv := "lemma")]
theorem exists_chi_transport :
    ∃ T C, IsChiTransport T C := by
  obtain ⟨T, hm, hT, ht⟩ := exists_chi_quantiles
  obtain ⟨K, hK, hb⟩ := chiLaw_moments
  have h4 (d : ℕ) : eLpNorm (fun z ↦ T d z - √d) 4 (gaussianReal 0 1) ≤ ENNReal.ofReal K :=
    (((hT d).identDistrib HasLaw.id).comp
      (u := fun r ↦ r - √d) (by fun_prop)).eLpNorm_eq 4 |>.trans_le (hb d).1
  have hmem (d : ℕ) := memLp_of_eLpNorm_le four_ne_zero (h4 d)
  refine ⟨T, max 1 (K ^ 4), by positivity, hm, hT, chi_mean_square h4 ht, hmem,
    fun d ↦ ⟨?_, ?_⟩⟩
  · have he : (∫ z, T d z - √d ∂gaussianReal 0 1) = ∫ r, r - √d ∂chiLaw d :=
      (hT d).integral_comp (f := fun r ↦ r - √d) (by fun_prop)
    rw [he, (hb d).2.2, abs_div, abs_neg,
      abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
      abs_of_nonneg (by positivity : 0 ≤ 2 * √(d : ℝ)), ← div_div]
    exact div_le_div_of_nonneg_right
      ((div_le_one (by norm_num : (0 : ℝ) < 2)).2 (hb d).2.1 |>.trans (le_max_left _ _))
      (by positivity)
  · have hm4 : MemLp (fun z ↦ T d z - √d) ↑(4 : ℕ) (gaussianReal 0 1) := by
      simpa using hmem d
    refine le_trans ?_ (le_max_right _ _)
    have he := lpNorm_natCast_pow (p := 4) (by decide) hm4
    simp only [Real.norm_eq_abs, Nat.cast_ofNat] at he
    rw [← he]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal hK (h4 d)) 4

end ProbabilityTheory

end

end

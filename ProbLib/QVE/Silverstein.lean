/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import ProbLib.QVE.Measure

import Architect
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import ProbLib.Analysis.Stieltjes.Square
import ProbLib.QVE.UniformStability

/-!
# Silverstein's equation

Let `H` be a probability measure on `[0, M]` and `φ ≥ 0`. For a sample covariance matrix, `H` is the
population spectral distribution, that is, the distribution of the eigenvalues of the population
covariance matrix `Σ`, and `φ = p / N` is the ratio of the dimension to the sample size.
Silverstein's equation

`m (-z + φ ∫ t / (1 + t m) dH(t)) = 1`

has a unique solution with positive imaginary part for `z` in the upper half-plane, and a unique
positive solution for `z = -λ < 0`. The solution is the Stieltjes transform of a probability measure
on `[0, ∞)`, the companion law of `φ` and `H`. This is the limiting spectral distribution of the
`N × N` Gram matrix of the observations. In free probability it is the free compound Poisson
distribution with rate `φ` and jump distribution `H`.

The equation is the quadratic vector equation for the kernel of a block matrix. This kernel lives on
the disjoint union of a point, which stands for the observations, and the line, which stands for the
eigenvalues of `Σ`. If `m` solves Silverstein's equation at `z = w ^ 2`, then `w m` is the first
component of the solution of the quadratic vector equation at `w`. As `w` runs through the upper
half-plane, `w ^ 2` runs through all points outside `[0, ∞)`. In particular the negative half-line,
which is the case of ridge regression, needs no separate argument.

## Main definitions

* `QVE.silversteinKernel`: the kernel.
* `QVE.companionLaw`: the probability measure.

## Main statements

* `QVE.companionLaw_compl_Icc`: the companion law is carried by a bounded interval in `[0, ∞)`.
* `QVE.companionLaw_equation`: its Stieltjes transform solves Silverstein's equation outside
  `[0, ∞)`.
* `QVE.eq_resolventTransform_companionLaw`, `QVE.eq_resolventTransform_companionLaw_of_neg`:
  uniqueness in the upper half-plane and on the negative half-line.
* `QVE.exists_forall_norm_sub_resolventTransform_companionLaw_le`: stability.

## References

* [J. W. Silverstein, Z. D. Bai, *On the empirical distribution of eigenvalues of a class of large
  dimensional random matrices*][silverstein_bai1995]

## Tags

Silverstein equation, Marchenko–Pastur law, sample covariance matrix, free compound Poisson
distribution
-/

@[expose] public section

open Complex MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace QVE

/-- The function `t ↦ t`, cut off to the interval between `0` and the largest point of the support
of `H`. It agrees with `t` almost everywhere if `H` is carried by a bounded subset of `[0, ∞)`. The
cut-off makes the kernel `QVE.silversteinKernel` finite for every finite `H`. -/
@[blueprint "def:silverstein-weight"
  (title := /-- Weight function -/)
  (statement := /-- For a measure $H$ on $\mathbb R$ let $s_H(t)=\max(0,\min(t,b))$ with $b=\sup\operatorname{supp}H$, and $b=0$ if the support is empty or unbounded. -/)]
noncomputable def silversteinWeight (H : Measure ℝ) (t : ℝ) : ℝ :=
  max 0 (min t (sSup H.support))

/-- The kernel on `Unit ⊕ ℝ` for which the quadratic vector equation is Silverstein's equation. From
the point it moves to `t` with intensity `φ t dH(t)`, and from `t` to the point with intensity
`t`. -/
@[blueprint "def:silverstein-kernel"
  (title := /-- Kernel of Silverstein's equation -/)
  (statement := /-- Let $H$ be a finite measure on $\mathbb R$, $\varphi\ge0$, and $s_H$ the weight of \cref{def:silverstein-weight}. On the disjoint union $\{*\}\sqcup\mathbb R$ let $\kappa_*(dt)=\varphi\,s_H(t)\,H(dt)$, a measure on $\mathbb R$, and $\kappa_t=s_H(t)\,\delta_*$ for $t\in\mathbb R$. -/)]
noncomputable def silversteinKernel (φ : ℝ≥0) (H : Measure ℝ) :
    Kernel (Unit ⊕ ℝ) (Unit ⊕ ℝ) where
  toFun := Sum.elim
    (fun _ ↦ (φ • H.withDensity fun t ↦ ENNReal.ofReal (silversteinWeight H t)).map Sum.inr)
    fun t ↦ ENNReal.ofReal (silversteinWeight H t) • Measure.dirac (Sum.inl ())
  measurable' := by
    refine measurable_const.sumElim (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_)
    simp only [_root_.smul_apply, smul_eq_mul]
    unfold silversteinWeight
    fun_prop

variable {φ : ℝ≥0} {H : Measure ℝ} {M : ℝ} {w z m : ℂ}

-- leanbrowse: supporting = Silverstein's equation
@[blueprint "lem:silverstein-weight-nonneg"
  (title := /-- The weight is nonnegative -/)
  (statement := /-- $s_H(t)\ge0$ for the weight of \cref{def:silverstein-weight}. -/)
  (proof := /-- It is a maximum with $0$. -/)
  (latexEnv := "lemma")]
theorem silversteinWeight_nonneg (H : Measure ℝ) (t : ℝ) : 0 ≤ silversteinWeight H t :=
  le_max_left _ _

-- leanbrowse: supporting = Silverstein's equation
@[blueprint "lem:silverstein-weight-measurable"
  (title := /-- The weight is measurable -/)
  (statement := /-- The function $s_H$ of \cref{def:silverstein-weight} is measurable. -/)
  (proof := /-- It is continuous. -/)
  (latexEnv := "lemma")]
theorem measurable_silversteinWeight (H : Measure ℝ) : Measurable (silversteinWeight H) := by
  unfold silversteinWeight
  fun_prop

private theorem support_subset (hH : H (Icc 0 M)ᶜ = 0) : H.support ⊆ Icc 0 M := fun t ht ↦ by
  by_contra h
  exact (H.mem_support_iff_forall t).1 ht _ (isClosed_Icc.isOpen_compl.mem_nhds h) |>.ne' hH

-- leanbrowse: supporting = Silverstein's equation
@[blueprint "lem:silverstein-weight-le"
  (title := /-- Bound for the weight -/)
  (statement := /-- If $H$ is carried by $[0,M]$ with $M\ge0$, then $s_H(t)\le M$ for all $t$. -/)
  (proof := /-- The support of $H$ is a subset of $[0,M]$. -/)
  (latexEnv := "lemma")]
theorem silversteinWeight_le (hM : 0 ≤ M) (hH : H (Icc 0 M)ᶜ = 0) (t : ℝ) :
    silversteinWeight H t ≤ M :=
  max_le hM ((min_le_right _ _).trans (Real.sSup_le (fun _ h ↦ (support_subset hH h).2) hM))

-- leanbrowse: supporting = Silverstein's equation
@[blueprint "lem:silverstein-weight-ae"
  (title := /-- The weight is the identity almost everywhere -/)
  (statement := /-- If $H$ is carried by $[0,M]$, then $s_H(t)=t$ for $H$-almost every $t$. -/)
  (proof := /-- Almost every $t$ lies in the support of $H$, hence $0\le t\le\sup\operatorname{supp}H$. -/)
  (latexEnv := "lemma")]
theorem silversteinWeight_ae_eq (hH : H (Icc 0 M)ᶜ = 0) : ∀ᵐ t ∂H, silversteinWeight H t = t := by
  filter_upwards [H.support_mem_ae] with t ht
  rw [silversteinWeight, min_eq_left (le_csSup ⟨M, fun _ h ↦ (support_subset hH h).2⟩ ht),
    max_eq_right (support_subset hH ht).1]

-- leanbrowse: supporting = Silverstein's equation
@[blueprint "lem:silverstein-kernel-point"
  (title := /-- Integration against the kernel at the point -/)
  (statement := /-- For measurable $f$ and the kernel $\kappa$ of \cref{def:silverstein-kernel}, $\int f\,d\kappa_*=\varphi\int s_H(t)f(t)\,H(dt)$. -/)
  (proof := /-- Change of variables and the density of the measure. -/)
  (latexEnv := "lemma")]
theorem integral_silversteinKernel_inl {f : Unit ⊕ ℝ → ℂ} (hf : Measurable f) :
    ∫ y, f y ∂silversteinKernel φ H (Sum.inl ()) =
      φ * ∫ t, (silversteinWeight H t : ℂ) * f (Sum.inr t) ∂H := by
  have hm := measurable_silversteinWeight H
  change ∫ y, f y ∂(φ • H.withDensity fun t ↦
    ENNReal.ofReal (silversteinWeight H t)).map Sum.inr = _
  rw [integral_map measurable_inr.aemeasurable hf.aestronglyMeasurable,
    integral_smul_nnreal_measure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (by simp)]
  simp [ENNReal.toReal_ofReal (silversteinWeight_nonneg H _), NNReal.smul_def]

-- leanbrowse: supporting = Silverstein's equation
@[blueprint "lem:silverstein-kernel-line"
  (title := /-- Integration against the kernel on the line -/)
  (statement := /-- For measurable $f$ and the kernel $\kappa$ of \cref{def:silverstein-kernel}, $\int f\,d\kappa_t=s_H(t)f(*)$ for $t\in\mathbb R$. -/)
  (proof := /-- $\kappa_t$ is a multiple of a point mass. -/)
  (latexEnv := "lemma")]
theorem integral_silversteinKernel_inr {f : Unit ⊕ ℝ → ℂ} (hf : Measurable f) (t : ℝ) :
    ∫ y, f y ∂silversteinKernel φ H (Sum.inr t) = silversteinWeight H t * f (Sum.inl ()) := by
  change ∫ y, f y ∂(ENNReal.ofReal (silversteinWeight H t) • Measure.dirac (Sum.inl ())) = _
  rw [integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable,
    ENNReal.toReal_ofReal (silversteinWeight_nonneg H _)]
  simp

-- leanbrowse: supporting = Silverstein's equation
@[blueprint "lem:silverstein-kernel-mass"
  (title := /-- Mass of the kernel -/)
  (statement := /-- If $s_H\le C$, then all masses of the kernel of \cref{def:silverstein-kernel} are at most $C\max(1,\varphi H(\mathbb R))$. -/)
  (proof := /-- Integrate the bound for the weight. -/)
  (latexEnv := "lemma")]
theorem silversteinKernel_apply_univ_le {C : ℝ} (hC : ∀ t, silversteinWeight H t ≤ C)
    (x : Unit ⊕ ℝ) : silversteinKernel φ H x univ ≤ ENNReal.ofReal C * max 1 (φ * H univ) := by
  rcases x with _ | t
  · change (φ • H.withDensity fun t ↦ ENNReal.ofReal (silversteinWeight H t)).map Sum.inr univ ≤ _
    rw [Measure.map_apply measurable_inr .univ, preimage_univ, _root_.smul_apply,
      withDensity_apply _ .univ, Measure.restrict_univ]
    refine (mul_le_mul_right (lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (hC t)) _).trans ?_
    rw [lintegral_const, mul_left_comm]
    gcongr
    exact le_max_right _ _
  · change (ENNReal.ofReal (silversteinWeight H t) • Measure.dirac (Sum.inl ())) univ ≤ _
    rw [_root_.smul_apply, measure_univ, smul_eq_mul]
    gcongr
    exacts [hC t, le_max_left _ _]

/-- The kernel is finite. -/
@[blueprint "inst:silverstein-kernel-finite"
  (title := /-- The kernel is finite -/)
  (statement := /-- If $H$ is finite, the kernel of \cref{def:silverstein-kernel} is finite. -/)
  (proof := /-- The weight is bounded. Use \cref{lem:silverstein-kernel-mass}. -/)
  (latexEnv := "lemma")]
instance isFiniteKernel_silversteinKernel (φ : ℝ≥0) (H : Measure ℝ) [IsFiniteMeasure H] :
    IsFiniteKernel (silversteinKernel φ H) :=
  ⟨_, ENNReal.mul_lt_top (ENNReal.ofReal_lt_top) (max_lt ENNReal.one_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top H _))),
    silversteinKernel_apply_univ_le (C := max 0 (sSup H.support))
      fun _ ↦ max_le_max le_rfl (min_le_right _ _)⟩

-- leanbrowse: supporting = Silverstein's equation
@[blueprint "lem:silverstein-kernel-mass-support"
  (title := /-- Mass of the kernel, bounded support -/)
  (statement := /-- If $H$ is a finite measure on $[0,M]$, then all masses of the kernel of \cref{def:silverstein-kernel} are at most $M\max(1,\varphi H(\mathbb R))$. -/)
  (proof := /-- \cref{lem:silverstein-kernel-mass,lem:silverstein-weight-le}. -/)
  (latexEnv := "lemma")]
theorem silversteinKernel_real_univ_le [IsFiniteMeasure H] (hM : 0 ≤ M) (hH : H (Icc 0 M)ᶜ = 0)
    (x : Unit ⊕ ℝ) : (silversteinKernel φ H x).real univ ≤ M * max 1 (φ * H.real univ) := by
  have h : (φ : ℝ≥0∞) * H univ ≠ ∞ := by finiteness
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (max_lt ENNReal.one_lt_top h.lt_top).ne) (silversteinKernel_apply_univ_le
    (silversteinWeight_le hM hH) x)).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, ENNReal.toReal_max (by simp) h]
  simp [measureReal_def]

/-- **The companion law** of an aspect ratio `φ` and a population spectral distribution `H`: the
probability measure on `[0, ∞)` whose Stieltjes transform solves Silverstein's equation. It is the
limiting spectral distribution of the Gram matrix `N⁻¹ X Xᴴ` of `N` observations in dimension `p`,
if `p / N` tends to `φ` and the distribution of the eigenvalues of the population covariance matrix
tends to `H`.

The definition takes the image under `x ↦ x ^ 2` of the measure that the quadratic vector equation
generates at the point `*`. It is a probability measure for all `φ` and `H`, but it has the stated
meaning only if `H` is finite and carried by a bounded subset of `[0, ∞)`. For `φ = 0` or `H = 0` it
is the unit mass at `0`. -/
@[blueprint "def:companion-law"
  (title := /-- Companion law -/)
  (statement := /-- Let $\varphi\ge0$ and let $H$ be a finite measure on $[0,\infty)$ with bounded support. Let $\kappa$ be the kernel of \cref{def:silverstein-kernel} and let $\rho_*$ be the probability measure of \cref{def:qve-spectral-measure} that the quadratic vector equation for $\kappa$ without shift generates at the point $*$. The companion law $\widetilde\mu_{\varphi,H}$ is the image of $\rho_*$ under $x\mapsto x^2$. -/)]
noncomputable def companionLaw (φ : ℝ≥0) (H : Measure ℝ) : Measure ℝ :=
  (spectralMeasure (silversteinKernel φ H) 0 (Sum.inl ())).map (· ^ 2)

/-- The companion law is a probability measure, without any hypothesis. -/
@[blueprint "inst:companion-law-probability"
  (title := /-- The companion law is a probability measure -/)
  (statement := /-- The law of \cref{def:companion-law} is a probability measure. -/)
  (proof := /-- It is an image of a probability measure, \cref{inst:qve-spectral-markov}. -/)
  (latexEnv := "lemma")]
instance isProbabilityMeasure_companionLaw (φ : ℝ≥0) (H : Measure ℝ) :
    IsProbabilityMeasure (companionLaw φ H) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- The companion law is carried by a bounded interval in `[0, ∞)`. -/
@[blueprint "prop:companion-support"
  (title := /-- Support of the companion law -/)
  (statement := /-- If $H$ is a finite measure on $[0,M]$, then the law of \cref{def:companion-law} is carried by $[0,4M\max(1,\varphi H(\mathbb R))]$. -/)
  (proof := /-- Apply \cref{thm:qve-support} with the bound of \cref{lem:silverstein-kernel-mass-support}, and square. -/)
  (latexEnv := "proposition")]
theorem companionLaw_compl_Icc [IsFiniteMeasure H] (hM : 0 ≤ M) (hH : H (Icc 0 M)ᶜ = 0) :
    companionLaw φ H (Icc 0 (4 * (M * max 1 (φ * H.real univ))))ᶜ = 0 := by
  rw [companionLaw, Measure.map_apply (by fun_prop) measurableSet_Icc.compl]
  refine measure_mono_null (fun x hx ↦ ?_) (spectralMeasure_compl_Icc (κ := silversteinKernel φ H)
    (a := 0) (A := 0) measurable_zero (by simp) (silversteinKernel_real_univ_le hM hH) (Sum.inl ()))
  refine fun h ↦ hx ⟨by positivity, ?_⟩
  have h1 := sq_le_sq' (by linarith [h.1]) h.2
  rw [zero_add, mul_pow, Real.sq_sqrt (by positivity)] at h1
  norm_num at h1 ⊢
  exact h1

/-- The transform of the companion law at a square is the solution of the quadratic vector
equation. -/
@[blueprint "lem:companion-qve"
  (title := /-- The companion law and the quadratic vector equation -/)
  (statement := /-- Let $\widetilde m$ be the Stieltjes transform of the law of \cref{def:companion-law} and $\operatorname{Im}w>0$. Then $w\,\widetilde m(w^2)$ is the component at $*$ of the solution of the quadratic vector equation at $w$ for the kernel of \cref{def:silverstein-kernel}. -/)
  (proof := /-- The generated measure is symmetric, so \cref{lem:stieltjes-square} applies. -/)
  (latexEnv := "lemma")]
theorem mul_resolventTransform_companionLaw [IsFiniteMeasure H] (hw : 0 < w.im) :
    w * resolventTransform (companionLaw φ H) (w ^ 2) =
      solution (silversteinKernel φ H) 0 w (Sum.inl ()) := by
  rw [companionLaw, mul_resolventTransform_map_sq (map_neg_spectralMeasure_zero _) hw,
    resolventTransform_spectralMeasure measurable_zero hw]

/-- The vector that corresponds to a solution of Silverstein's equation. -/
private noncomputable def blockVector (H : Measure ℝ) (w m : ℂ) : Unit ⊕ ℝ → ℂ :=
  Sum.elim (fun _ ↦ w * m) fun t ↦ -(w + silversteinWeight H t * (w * m))⁻¹

private theorem im_le_im_add {u : ℂ} (hu : 0 ≤ u.im) (t : ℝ) :
    w.im ≤ (w + silversteinWeight H t * u).im := by
  simpa using mul_nonneg (silversteinWeight_nonneg H t) hu

private theorem measurable_blockVector : Measurable (blockVector H w m) := by
  have := measurable_silversteinWeight H
  exact Measurable.sumElim (by fun_prop) (by fun_prop)

private theorem norm_blockVector_inr_le (hw : 0 < w.im) (hm : 0 ≤ (w * m).im) (t : ℝ) :
    ‖blockVector H w m (Sum.inr t)‖ ≤ w.im⁻¹ := by
  change ‖-(w + silversteinWeight H t * (w * m))⁻¹‖ ≤ _
  rw [norm_neg, norm_inv]
  exact inv_anti₀ hw ((im_le_im_add hm t).trans ((le_abs_self _).trans (abs_im_le_norm _)))

private theorem im_blockVector_inr_pos (hw : 0 < w.im) (hm : 0 ≤ (w * m).im) (t : ℝ) :
    0 < (blockVector H w m (Sum.inr t)).im := by
  have h := hw.trans_le (im_le_im_add (H := H) hm t)
  have h0 : w + silversteinWeight H t * (w * m) ≠ 0 := fun h0 ↦ by simp [h0] at h
  change 0 < (-(w + silversteinWeight H t * (w * m))⁻¹).im
  rw [neg_im, inv_im, neg_div, neg_neg]
  exact div_pos h (normSq_pos.2 h0)

private theorem integral_blockVector (hH : H (Icc 0 M)ᶜ = 0) :
    ∫ y, blockVector H w m y ∂silversteinKernel φ H (Sum.inl ()) =
      -(w⁻¹ * (φ * ∫ t, (t : ℂ) / (1 + t * m) ∂H)) := by
  rw [integral_silversteinKernel_inl measurable_blockVector, mul_left_comm, ← mul_neg]
  congr 1
  rw [← integral_const_mul, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [silversteinWeight_ae_eq hH] with t ht
  change _ * -(w + silversteinWeight H t * (w * m))⁻¹ = _
  rw [ht, show w + t * (w * m) = w * (1 + t * m) by ring, mul_inv]
  ring

private theorem isPerturbedSolution_blockVector (hH : H (Icc 0 M)ᶜ = 0) (hw : 0 < w.im)
    (hm : 0 < (w * m).im) {d : ℂ}
    (h : m⁻¹ = -w ^ 2 + φ * ∫ t, (t : ℂ) / (1 + t * m) ∂H - w * d) :
    IsPerturbedSolution (silversteinKernel φ H) 0 w (Sum.elim (fun _ ↦ d) 0)
      (blockVector H w m) where
  measurable := measurable_blockVector
  bounded := ⟨max ‖w * m‖ w.im⁻¹, by
    rintro (_ | t)
    exacts [le_max_left _ _, (norm_blockVector_inr_le hw hm.le t).trans (le_max_right _ _)]⟩
  ne_zero := by
    rintro (_ | t) h0
    · exact hm.ne' ((congrArg im h0).trans zero_im)
    · exact (im_blockVector_inr_pos hw hm.le t).ne' ((congrArg im h0).trans zero_im)
  neg_inv_eq := by
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    rintro (_ | t)
    · rw [integral_blockVector hH]
      change -(w * m)⁻¹ = w + ((0 : ℝ) : ℂ) + _ + d
      rw [mul_inv, h, ofReal_zero]
      generalize φ * ∫ t, (t : ℂ) / (1 + t * m) ∂H = J
      field_simp
      ring
    · rw [integral_silversteinKernel_inr measurable_blockVector]
      change -(-(w + silversteinWeight H t * (w * m))⁻¹)⁻¹ =
        w + ((0 : ℝ) : ℂ) + silversteinWeight H t * (w * m) + 0
      simp

private theorem isSolution_blockVector (hH : H (Icc 0 M)ᶜ = 0) (hw : 0 < w.im)
    (hm : 0 < (w * m).im) (h : m⁻¹ = -w ^ 2 + φ * ∫ t, (t : ℂ) / (1 + t * m) ∂H) :
    IsSolution (silversteinKernel φ H) 0 w (blockVector H w m) where
  __ := isPerturbedSolution_blockVector (d := 0) hH hw hm (by simpa using h)
  im_pos := by
    rintro (_ | t)
    exacts [hm, im_blockVector_inr_pos hw hm.le t]
  neg_inv_eq x := by
    have h1 := (isPerturbedSolution_blockVector (d := 0) hH hw hm (by simpa using h)).neg_inv_eq x
    rcases x with _ | t <;> simpa using h1

private theorem solution_eq_blockVector [IsFiniteMeasure H] (hw : 0 < w.im) :
    solution (silversteinKernel φ H) 0 w =
      blockVector H w (resolventTransform (companionLaw φ H) (w ^ 2)) := by
  have hsol := isSolution_solution (silversteinKernel φ H) (a := 0) measurable_zero hw
  ext x
  rcases x with _ | t
  · exact (mul_resolventTransform_companionLaw hw).symm
  · have h1 := hsol.neg_inv_eq (Sum.inr t)
    rw [integral_silversteinKernel_inr hsol.measurable, ← mul_resolventTransform_companionLaw hw,
      Pi.zero_apply, ofReal_zero, add_zero] at h1
    change _ = -(_)⁻¹
    rw [← h1, inv_neg, inv_inv, neg_neg]

/-- The transform of the companion law at `w ^ 2` stays in the upper half-plane after multiplication
by `w`. For `w` on the imaginary axis this says that it is positive on the negative half-line. -/
@[blueprint "lem:companion-half-plane"
  (title := /-- Half-plane property -/)
  (statement := /-- If $\operatorname{Im}w>0$, then $\operatorname{Im}(w\,\widetilde m(w^2))>0$ for the Stieltjes transform $\widetilde m$ of the law of \cref{def:companion-law}. -/)
  (proof := /-- By \cref{lem:companion-qve} it is a component of the solution of the quadratic vector equation. -/)
  (latexEnv := "lemma")]
theorem im_mul_resolventTransform_companionLaw_pos [IsFiniteMeasure H] (hw : 0 < w.im) :
    0 < (w * resolventTransform (companionLaw φ H) (w ^ 2)).im := by
  rw [mul_resolventTransform_companionLaw hw]
  exact im_solution_pos measurable_zero hw _

/-- The components of the solution of the quadratic vector equation that belong to the eigenvalues of
the population covariance matrix. -/
-- leanbrowse: supporting = Silverstein's equation
@[blueprint "lem:silverstein-components"
  (title := /-- The other components of the solution -/)
  (statement := /-- Let $\operatorname{Im}w>0$ and let $g$ be the solution of the quadratic vector equation at $w$ for the kernel of \cref{def:silverstein-kernel}. Then $g(t)=-\bigl(w(1+s_H(t)\,\widetilde m(w^2))\bigr)^{-1}$ for $t\in\mathbb R$. -/)
  (proof := /-- The equation at $t$ is $-1/g(t)=w+s_H(t)g(*)$. Use \cref{lem:companion-qve}. -/)
  (latexEnv := "lemma")]
theorem solution_silversteinKernel_inr [IsFiniteMeasure H] (hw : 0 < w.im) (t : ℝ) :
    solution (silversteinKernel φ H) 0 w (Sum.inr t) = -(w * (1 + silversteinWeight H t *
      resolventTransform (companionLaw φ H) (w ^ 2)))⁻¹ := by
  rw [solution_eq_blockVector hw]
  change -(w + silversteinWeight H t * (w * _))⁻¹ = _
  congr 2
  ring

/-- **Silverstein's equation** for the Stieltjes transform of the companion law, at every point
outside `[0, ∞)`. -/
@[blueprint "thm:silverstein-equation"
  (title := /-- Silverstein's equation -/)
  (statement := /-- Let $\varphi\ge0$, let $H$ be a finite measure on $[0,M]$, and let $\widetilde m$ be the Stieltjes transform of the law of \cref{def:companion-law}. For every $z\in\mathbb C\setminus[0,\infty)$, \[\widetilde m(z)\Bigl(-z+\varphi\int\frac{t}{1+t\,\widetilde m(z)}\,H(dt)\Bigr)=1.\] -/)
  (proof := /-- Write $z=w^2$ with $\operatorname{Im}w>0$. The equation at $*$ for the kernel, with the components of \cref{lem:silverstein-components}, is the claim after division by $w$. -/)
  (latexEnv := "theorem")]
theorem companionLaw_equation [IsFiniteMeasure H] (hH : H (Icc 0 M)ᶜ = 0) (hz : -z ∈ slitPlane) :
    resolventTransform (companionLaw φ H) z *
      (-z + φ * ∫ t, (t : ℂ) / (1 + t * resolventTransform (companionLaw φ H) z) ∂H) = 1 := by
  obtain ⟨w, hw, rfl, -⟩ := exists_sq_eq_of_neg_mem_slitPlane hz
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  set m := resolventTransform (companionLaw φ H) (w ^ 2)
  have hsol := isSolution_solution (silversteinKernel φ H) (a := 0) measurable_zero hw
  rw [solution_eq_blockVector hw] at hsol
  have h1 := hsol.neg_inv_eq (Sum.inl ())
  have hm : m ≠ 0 := fun h ↦ by simpa [blockVector, h, m] using hsol.im_pos (Sum.inl ())
  rw [integral_blockVector hH] at h1
  change -(w * m)⁻¹ = w + ((0 : ℝ) : ℂ) + _ at h1
  rw [ofReal_zero, mul_inv] at h1
  change _ = _ + -(w⁻¹ * (φ * ∫ t, (t : ℂ) / (1 + t * m) ∂H)) at h1
  have h2 : m⁻¹ = -w ^ 2 + φ * ∫ t, (t : ℂ) / (1 + t * m) ∂H := by
    generalize φ * ∫ t, (t : ℂ) / (1 + t * m) ∂H = J at h1 ⊢
    linear_combination (-w) * h1 - m⁻¹ * (mul_inv_cancel₀ hw0) + J * (mul_inv_cancel₀ hw0)
  rw [← h2, mul_inv_cancel₀ hm]

/-- Uniqueness, in terms of a square root of the spectral parameter. -/
@[blueprint "lem:silverstein-unique-root"
  (title := /-- Uniqueness in terms of a square root -/)
  (statement := /-- Let $H$ be a finite measure on $[0,M]$ and $\operatorname{Im}w>0$. If $m$ solves the equation of \cref{thm:silverstein-equation} at $z=w^2$ and $\operatorname{Im}(wm)>0$, then $m=\widetilde m(w^2)$. -/)
  (proof := /-- Then $wm$ and $-(w(1+tm))^{-1}$ are the components of a solution of the quadratic vector equation, which is unique by \cref{thm:qve-unique}. Use \cref{lem:companion-qve}. -/)
  (latexEnv := "lemma")]
theorem eq_resolventTransform_companionLaw_of_im_pos [IsFiniteMeasure H] (hH : H (Icc 0 M)ᶜ = 0)
    (hw : 0 < w.im) (hm : 0 < (w * m).im)
    (h : m * (-w ^ 2 + φ * ∫ t, (t : ℂ) / (1 + t * m) ∂H) = 1) :
    m = resolventTransform (companionLaw φ H) (w ^ 2) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have h1 := (isSolution_blockVector hH hw hm (inv_eq_of_mul_eq_one_right h)).eq_solution hw
  exact mul_left_cancel₀ hw0 ((congrFun h1 (Sum.inl ())).trans
    (mul_resolventTransform_companionLaw hw).symm)

/-- **Uniqueness in the upper half-plane.** -/
@[blueprint "thm:silverstein-unique"
  (title := /-- Uniqueness for the Silverstein equation -/)
  (statement := /-- Let $H$ be a finite measure on $[0,M]$ and $\operatorname{Im}z>0$. Then $\widetilde m(z)$ is the only solution $m$ of the equation of \cref{thm:silverstein-equation} with $\operatorname{Im}m>0$. -/)
  (proof := /-- The equation gives $zm=-1+\varphi\int\frac{tm}{1+tm}\,H(dt)$, so $\operatorname{Im}(zm)\ge0$. If $w^2=z$ with $w$ in the open first quadrant, then $\operatorname{Im}(wm)>0$ follows, and \cref{lem:silverstein-unique-root} applies. -/)
  (latexEnv := "theorem")]
theorem eq_resolventTransform_companionLaw [IsFiniteMeasure H] (hH : H (Icc 0 M)ᶜ = 0)
    (hz : 0 < z.im) (hm : 0 < m.im) (h : m * (-z + φ * ∫ t, (t : ℂ) / (1 + t * m) ∂H) = 1) :
    m = resolventTransform (companionLaw φ H) z := by
  obtain ⟨w, hw, rfl, -⟩ := exists_sq_eq_of_neg_mem_slitPlane (z := z)
    (.inr (by simpa using hz.ne'))
  refine eq_resolventTransform_companionLaw_of_im_pos hH hw ?_ h
  have h1 : 0 ≤ (w ^ 2 * m).im := by
    have h2 : w ^ 2 * m = -1 + φ * ∫ t, (t : ℂ) / (1 + t * m) * m ∂H := by
      rw [integral_mul_const]
      linear_combination -h
    rw [h2, add_im, neg_im, one_im, neg_zero, zero_add]
    by_cases hi : Integrable (fun t : ℝ ↦ (t : ℂ) / (1 + t * m) * m) H
    · rw [im_ofReal_mul, ← RCLike.im_eq_complex_im, ← integral_im hi]
      refine mul_nonneg φ.val_nonneg ?_
      refine integral_nonneg_of_ae ?_
      filter_upwards [silversteinWeight_ae_eq hH] with t ht
      have ht0 : 0 ≤ t := ht ▸ silversteinWeight_nonneg H t
      rw [RCLike.im_eq_complex_im, div_mul_eq_mul_div, div_im]
      simp only [Pi.zero_apply, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, add_im, one_im,
        zero_add, mul_re, sub_zero, add_re, one_re]
      rw [← sub_div]
      refine div_nonneg ?_ (normSq_nonneg _)
      nlinarith [mul_nonneg ht0 hm.le]
    · simp [integral_undef hi]
  simp only [pow_two, mul_im, mul_re] at hz h1 ⊢
  have hre : 0 < w.re := by
    by_contra! hc
    nlinarith
  refine pos_of_mul_pos_left (b := w.re) ?_ hre.le
  nlinarith [mul_pos (mul_pos hre hre) hm, mul_pos (mul_pos hw hw) hm]

/-- **Uniqueness on the negative half-line.** -/
@[blueprint "thm:silverstein-unique-neg"
  (title := /-- Uniqueness on the negative half-line -/)
  (statement := /-- Let $H$ be a finite measure on $[0,M]$ and $\lambda>0$. Then $\widetilde m(-\lambda)$ is the only $x>0$ with $x\bigl(\lambda+\varphi\int\frac{t}{1+tx}\,H(dt)\bigr)=1$. -/)
  (proof := /-- Apply \cref{lem:silverstein-unique-root} with $w=i\sqrt\lambda$. -/)
  (latexEnv := "theorem")]
theorem eq_resolventTransform_companionLaw_of_neg [IsFiniteMeasure H] (hH : H (Icc 0 M)ᶜ = 0)
    {lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) (h : x * (lam + φ * ∫ t, t / (1 + t * x) ∂H) = 1) :
    (x : ℂ) = resolventTransform (companionLaw φ H) (-lam : ℂ) := by
  have h1 : ((√lam : ℂ) * I) ^ 2 = -lam := by
    rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt hlam.le]
    ring
  rw [← h1]
  refine eq_resolventTransform_companionLaw_of_im_pos hH (by simpa using hlam)
    (by simpa using mul_pos (Real.sqrt_pos.2 hlam) hx) ?_
  have h2 : ∫ t, (t : ℂ) / (1 + t * x) ∂H = ((∫ t, t / (1 + t * x) ∂H : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    push_cast
    rfl
  rw [h1, h2, neg_neg]
  exact_mod_cast h

/-- The factor `1 + t m` in Silverstein's equation is bounded away from zero. -/
@[blueprint "lem:silverstein-factor"
  (title := /-- Lower bound for the factor -/)
  (statement := /-- If $\operatorname{Im}w>0$, $\operatorname{Im}(wm)\ge0$ and $t\ge0$, then $|w^2(1+tm)|\ge(\operatorname{Im}w)^2$. -/)
  (proof := /-- $w^2(1+tm)=w\,(w+t\,wm)$ and both factors have modulus at least $\operatorname{Im}w$. -/)
  (latexEnv := "lemma")]
theorem sq_im_le_norm_sq_mul_one_add (hw : 0 < w.im) (hm : 0 ≤ (w * m).im) {t : ℝ} (ht : 0 ≤ t) :
    w.im ^ 2 ≤ ‖w ^ 2 * (1 + t * m)‖ := by
  have h1 : w.im ≤ ‖w + t * (w * m)‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _))
    simpa using mul_nonneg ht hm
  have h2 : w.im ≤ ‖w‖ := (le_abs_self _).trans (abs_im_le_norm _)
  rw [show w ^ 2 * (1 + t * m) = w * (w + t * (w * m)) by ring, norm_mul, pow_two]
  gcongr

/-- **Stability of Silverstein's equation.** -/
@[blueprint "thm:silverstein-stability"
  (title := /-- Stability of Silverstein's equation -/)
  (statement := /-- Let $M\ge0$, $\varphi_0,R\in\mathbb R$ and $\eta>0$. There is a constant $K>0$ such that for all $\varphi\ge0$, all finite measures $H$ on $[0,M]$ with $\varphi H(\mathbb R)\le\varphi_0$, all $w$ with $\operatorname{Im}w\ge\eta$ and $|w|\le R$, and all $m$ with $\operatorname{Im}(wm)>0$ and $|wm|\le(\operatorname{Im}w)^{-1}$, \[|m-\widetilde m(w^2)|\le K\,\Bigl|\frac1m+w^2-\varphi\int\frac{t}{1+tm}\,H(dt)\Bigr|.\] -/)
  (proof := /-- The vector with components $wm$ and $-(w(1+tm))^{-1}$ solves the quadratic vector equation up to an error in the component at $*$. Apply \cref{thm:qve-uniform-stability}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_norm_sub_resolventTransform_companionLaw_le {M : ℝ} (hM : 0 ≤ M) (φ₀ R : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (φ : ℝ≥0) (H : Measure ℝ) [IsFiniteMeasure H] (w m : ℂ),
      H (Icc 0 M)ᶜ = 0 →
      φ * H.real univ ≤ φ₀ → η ≤ w.im → ‖w‖ ≤ R → 0 < (w * m).im → ‖w * m‖ ≤ w.im⁻¹ →
        ‖m - resolventTransform (companionLaw φ H) (w ^ 2)‖ ≤
          K * ‖m⁻¹ - (-w ^ 2 + φ * ∫ t, (t : ℂ) / (1 + t * m) ∂H)‖ := by
  obtain ⟨K, hK, h⟩ := exists_forall_norm_sub_solution_le.{0} (M * max 1 φ₀) R hη
  refine ⟨K * (η⁻¹ * η⁻¹), by positivity, fun φ H _ w m hH hφ hw hR hm hm' ↦ ?_⟩
  have hw0 := hη.trans_le hw
  have hwn : η ≤ ‖w‖ := hw.trans ((le_abs_self _).trans (abs_im_le_norm _))
  have hwz : w ≠ 0 := norm_pos_iff.1 (hη.trans_le hwn)
  have hwi : ‖w‖⁻¹ ≤ η⁻¹ := inv_anti₀ hη hwn
  set e := m⁻¹ - (-w ^ 2 + φ * ∫ t, (t : ℂ) / (1 + t * m) ∂H) with he
  have hp := isPerturbedSolution_blockVector (d := -(w⁻¹ * e)) hH hw0 hm (by
    rw [mul_neg, mul_inv_cancel_left₀ hwz, he]
    ring)
  have h1 := h (silversteinKernel φ H) 0 w _ _ (η⁻¹ * ‖e‖) measurable_zero
    (fun x ↦ (silversteinKernel_real_univ_le hM hH x).trans (by gcongr)) hw (by simpa) hp
    (by
      rintro (_ | t)
      exacts [hm.le, (im_blockVector_inr_pos hw0 hm.le t).le])
    (by
      rintro (_ | t)
      exacts [hm', norm_blockVector_inr_le hw0 hm.le t])
    (by
      rintro (_ | t)
      · change ‖-(w⁻¹ * e)‖ ≤ _
        rw [norm_neg, norm_mul, norm_inv]
        gcongr
      · change ‖(0 : ℂ)‖ ≤ _
        rw [norm_zero]
        positivity) (Sum.inl ())
  rw [← mul_resolventTransform_companionLaw hw0] at h1
  change ‖w * m - w * _‖ ≤ _ at h1
  rw [← mul_sub, norm_mul, ← le_inv_mul_iff₀ (norm_pos_iff.2 hwz)] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_right hwi (by positivity)).trans_eq ?_)
  ring

end QVE

end

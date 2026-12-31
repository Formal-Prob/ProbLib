/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import ProbLib.QVE.MarchenkoPastur

import Architect
import ProbLib.Analysis.Stieltjes.Basic
import ProbLib.Analysis.Stieltjes.Boundary

/-!
# The Marchenko–Pastur density

If the population covariance matrix is the identity, then the population spectral distribution is the
point mass `δ₁` and the generalized Marchenko–Pastur law is the classical one. With `φ` the limit of
dimension over sample size, it has the density

`√((b - x) (x - a)) / (2 π φ x)` on `[a, b]`, where `a = (1 - √φ) ^ 2` and `b = (1 + √φ) ^ 2`,

and an atom of mass `1 - 1 / φ` at zero if `φ > 1`. The proof solves the quadratic equation for the
Stieltjes transform and reads off the boundary values.

## Main statements

* `QVE.marchenkoPasturLaw_dirac_one_quadratic`: the quadratic equation for the transform.
* `QVE.marchenkoPasturLaw_dirac_one_singleton_zero`: the atom at zero.
* `QVE.marchenkoPasturLaw_dirac_one`: density and atom.

## References

* [V. A. Marčenko, L. A. Pastur, *Distribution of eigenvalues for some sets of random matrices*]
  [marcenko_pastur1967]

## Tags

Marchenko–Pastur law, density, sample covariance matrix
-/

public section

open Complex Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Real

namespace QVE

variable {φ : ℝ≥0} {z : ℂ}

private theorem dirac_one_compl_Icc : Measure.dirac (1 : ℝ) (Icc 0 1)ᶜ = 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
  simp

/-- The quadratic equation for the transform of the Marchenko–Pastur law. -/
@[blueprint "lem:mp-quadratic"
  (title := /-- Quadratic equation -/)
  (statement := /-- Let $m$ be the Stieltjes transform of $\mu_{\varphi,\delta_1}$, \cref{def:marchenko-pastur}. For $z\in\mathbb C\setminus[0,\infty)$, $\varphi z\,m(z)^2+(z+\varphi-1)\,m(z)+1=0$. -/)
  (proof := /-- \cref{thm:mp-transform} gives $m=-\frac1{z(1+\widetilde m)}$. Insert this into \cref{thm:silverstein-equation}. The factor $1+\widetilde m$ is not zero by \cref{lem:silverstein-factor-lower}. -/)
  (latexEnv := "lemma")]
theorem marchenkoPasturLaw_dirac_one_quadratic (hz : -z ∈ slitPlane) :
    φ * z * resolventTransform (marchenkoPasturLaw φ (.dirac 1)) z ^ 2 +
      (z + φ - 1) * resolventTransform (marchenkoPasturLaw φ (.dirac 1)) z + 1 = 0 := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have h1 := companionLaw_equation (φ := φ) dirac_one_compl_Icc hz
  have h2 := resolventTransform_marchenkoPasturLaw (φ := φ) dirac_one_compl_Icc hz
  obtain ⟨c, hc, hcm⟩ := exists_pos_forall_le_norm_one_add hz
  have h3 := norm_pos_iff.1 (hc.trans_le (hcm (.dirac 1) φ 1 zero_le_one))
  rw [integral_dirac] at h1 h2
  rw [h2]
  set m := resolventTransform (companionLaw φ (.dirac 1)) z
  simp only [ofReal_one, one_mul] at h1 h3 ⊢
  field_simp at h1 ⊢
  linear_combination (-1 : ℂ) * h1

/-- If the squares of complex numbers tend to a real number `d`, then the squares of the imaginary
parts tend to the negative part of `d`. -/
private theorem tendsto_im_sq {ι : Type*} {l : Filter ι} {u : ι → ℂ} {d : ℝ}
    (h : Tendsto (fun i ↦ u i ^ 2) l (𝓝 d)) :
    Tendsto (fun i ↦ (u i).im ^ 2) l (𝓝 (max 0 (-d))) := by
  have h1 : (fun i ↦ (u i).im ^ 2) = fun i ↦ (‖u i ^ 2‖ - (u i ^ 2).re) / 2 := by
    ext i
    rw [norm_pow, ← normSq_eq_norm_sq, normSq_apply, pow_two (u i), mul_re]
    ring
  have h2 := (h.norm.sub ((continuous_re.tendsto _).comp h)).div_const 2
  rw [h1]
  refine h2.trans_eq (congrArg 𝓝 ?_)
  rw [norm_real, Real.norm_eq_abs, ofReal_re]
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg hd, max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos hd, max_eq_right (by linarith)]
    ring

private theorem tendsto_vertical (x : ℝ) :
    Tendsto (fun η : ℝ ↦ (x : ℂ) + η * I) (𝓝[>] 0) (𝓝 x) := by
  have : Continuous fun η : ℝ ↦ (x : ℂ) + η * I := by fun_prop
  simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem neg_discriminant (φ : ℝ≥0) (x : ℝ) :
    ((1 + √φ) ^ 2 - x) * (x - (1 - √φ) ^ 2) = -((x + φ - 1) ^ 2 - 4 * φ * x) := by
  have h : √(φ : ℝ) ^ 2 = φ := Real.sq_sqrt φ.val_nonneg
  linear_combination (-(√(φ : ℝ) ^ 2 + φ - 2) + 2 * x) * h

/-- The boundary values of the transform away from zero, up to a sign. -/
private theorem tendsto_abs_im_transform (φ : ℝ≥0) (x : ℝ) :
    Tendsto (fun η : ℝ ↦ |2 * φ * x *
      (resolventTransform (marchenkoPasturLaw φ (.dirac 1)) (x + η * I)).im|) (𝓝[>] 0)
      (𝓝 √(((1 + √φ) ^ 2 - x) * (x - (1 - √φ) ^ 2))) := by
  set m := fun η : ℝ ↦ resolventTransform (marchenkoPasturLaw φ (.dirac 1)) (x + η * I) with hm
  set u := fun η : ℝ ↦ 2 * φ * (x + η * I) * m η + (x + η * I + φ - 1) with hu
  have hη := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (tendsto_id (x := 𝓝 (0 : ℝ)))
  have h1 : Tendsto (fun η ↦ u η ^ 2) (𝓝[>] 0) (𝓝 (((x + φ - 1) ^ 2 - 4 * φ * x : ℝ) : ℂ)) := by
    have h2 : Tendsto (fun η : ℝ ↦ ((x : ℂ) + η * I + φ - 1) ^ 2 - 4 * φ * (x + η * I)) (𝓝[>] 0)
        (𝓝 (((x : ℂ) + φ - 1) ^ 2 - 4 * φ * x)) :=
      ((((tendsto_vertical x).add_const _).sub_const _).pow 2).sub
        ((tendsto_vertical x).const_mul _)
    push_cast
    refine h2.congr' (eventually_mem_nhdsWithin.mono fun η hη ↦ ?_)
    have h3 := marchenkoPasturLaw_dirac_one_quadratic (φ := φ) (z := x + η * I)
      (.inr (by simpa using (mem_Ioi.1 hη).ne'))
    simp only [hu, hm]
    linear_combination (-4 * φ * (x + η * I)) * h3
  have h4 := (tendsto_im_sq h1).sqrt
  rw [← neg_discriminant] at h4
  have h5 : √(max 0 (((1 + √φ) ^ 2 - x) * (x - (1 - √φ) ^ 2))) =
      √(((1 + √φ) ^ 2 - x) * (x - (1 - √φ) ^ 2)) := by
    rcases le_total 0 (((1 + √(φ : ℝ)) ^ 2 - x) * (x - (1 - √φ) ^ 2)) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, Real.sqrt_eq_zero_of_nonpos h, Real.sqrt_zero]
  simp_rw [h5, Real.sqrt_sq_eq_abs] at h4
  have h6 : Tendsto (fun η : ℝ ↦ 2 * φ * (η * (m η).re) + η) (𝓝[>] 0) (𝓝 0) := by
    have h7 := (continuous_im.tendsto _).comp
      (tendsto_mul_I_mul_resolventTransform_nhdsGT (μ := marchenkoPasturLaw φ (.dirac 1)) x)
    have h8 : Tendsto (fun η : ℝ ↦ η) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa [Function.comp_def, hm] using (h7.const_mul (2 * φ : ℝ)).add h8
  refine tendsto_of_tendsto_of_dist h4 (squeeze_zero (fun _ ↦ dist_nonneg) (fun η ↦ ?_)
    (by simpa using h6.abs))
  rw [Real.dist_eq]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (congrArg abs ?_)
  simp [hu, hm]
  ring

/-- The boundary values of the transform away from zero. -/
private theorem tendsto_im_transform (hφ : φ ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun η : ℝ ↦
      (resolventTransform (marchenkoPasturLaw φ (.dirac 1)) (x + η * I)).im) (𝓝[>] 0)
      (𝓝 (√(((1 + √φ) ^ 2 - x) * (x - (1 - √φ) ^ 2)) / (2 * φ * x))) := by
  have hφ0 : (0 : ℝ) < φ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hφ)
  have h := tendsto_abs_im_transform φ x
  have hne : 2 * φ * x ≠ 0 := by positivity
  suffices h1 : Tendsto (fun η : ℝ ↦ 2 * φ * x *
      (resolventTransform (marchenkoPasturLaw φ (.dirac 1)) (x + η * I)).im) (𝓝[>] 0)
      (𝓝 √(((1 + √φ) ^ 2 - x) * (x - (1 - √φ) ^ 2))) by
    simpa [mul_div_cancel_left₀ _ hne] using h1.div_const (2 * φ * x)
  rcases hx.lt_or_gt with hx | hx
  · have h2 : ((1 + √(φ : ℝ)) ^ 2 - x) * (x - (1 - √(φ : ℝ)) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [sq_nonneg (1 + √(φ : ℝ))])
        (by linarith [sq_nonneg (1 - √(φ : ℝ))])
    rw [Real.sqrt_eq_zero_of_nonpos h2] at h ⊢
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 h
  · refine h.congr' (eventually_mem_nhdsWithin.mono fun η hη ↦ abs_of_nonneg ?_)
    exact mul_nonneg (by positivity) (im_resolventTransform_nonneg (by simpa using hη.le))

/-- The mass of the Marchenko–Pastur law at zero. For `φ = 0` the law is `δ₁`, and the formula with
`0⁻¹ = 0` would be wrong. -/
@[blueprint "prop:mp-atom"
  (title := /-- Atom at zero -/)
  (statement := /-- If $\varphi>0$, then $\mu_{\varphi,\delta_1}(\{0\})=\max(0,1-1/\varphi)$. -/)
  (proof := /-- Let $a$ be the mass at $0$. Then $z\,m(z)\to-a$ as $z\to0$ along the imaginary axis, \cref{prop:stieltjes-atom}, so \cref{lem:mp-quadratic} gives $\varphi a^2=(\varphi-1)a$. By \cref{thm:mp-companion} also $\varphi a\ge\varphi-1$. -/)
  (latexEnv := "proposition")]
theorem marchenkoPasturLaw_dirac_one_singleton_zero (hφ : φ ≠ 0) :
    marchenkoPasturLaw φ (.dirac 1) {0} = ENNReal.ofReal (1 - (φ : ℝ)⁻¹) := by
  have hφ0 : (0 : ℝ) < φ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hφ)
  set μ := marchenkoPasturLaw φ (.dirac 1) with hμ
  set a := μ.real {0} with ha
  have h1 : φ * a ^ 2 - (φ - 1) * a = 0 := by
    have h2 := tendsto_mul_I_mul_resolventTransform_nhdsGT (μ := μ) 0
    have h3 := (((h2.pow 2).const_mul (φ : ℂ)).add ((((tendsto_vertical 0).add_const
      (φ : ℂ)).sub_const 1).mul h2)).add (tendsto_vertical 0)
    have h4 := tendsto_nhds_unique (h3.congr' (f₂ := fun _ ↦ 0)
      (eventually_mem_nhdsWithin.mono fun η hη ↦ ?_)) tendsto_const_nhds
    · rw [← ha] at h4
      have h5 : ((φ * a ^ 2 - (φ - 1) * a : ℝ) : ℂ) = 0 := by
        push_cast
        rw [ofReal_zero] at h4
        linear_combination h4
      exact_mod_cast h5
    · have h5 := marchenkoPasturLaw_dirac_one_quadratic (φ := φ) (z := (0 : ℝ) + η * I)
        (.inr (by simpa using (mem_Ioi.1 hη).ne'))
      rw [← hμ] at h5
      rw [ofReal_zero, zero_add] at h5 ⊢
      linear_combination (η * I) * h5
  have h6 : (φ : ℝ) - 1 ≤ φ * a := by
    have h7 := congrArg (fun ν : Measure ℝ ↦ ν.real {0})
      (companionLaw_add_smul_dirac (φ := φ) dirac_one_compl_Icc)
    have h9 : (companionLaw φ (.dirac 1)).real {0} + φ = φ * a + 1 := by
      have h10 : (φ • μ + Measure.dirac 0).real {0} = φ * a + 1 := by
        rw [measureReal_add_apply, measureReal_nnreal_smul_apply]
        simp [ha]
      rw [← h10]
      simpa [measureReal_add_apply, measureReal_nnreal_smul_apply] using h7
    linarith [measureReal_nonneg (μ := companionLaw φ (.dirac 1)) (s := {0})]
  rw [← ofReal_measureReal (μ := μ), ← ha]
  have h8 : a * (φ * a - (φ - 1)) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h8 with h | h
  · rw [h, ENNReal.ofReal_zero, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos]
    exact (one_le_inv₀ hφ0).2 (by rw [h] at h6; linarith)
  · congr 1
    field_simp
    linarith

/-- **The Marchenko–Pastur law.** The square root of a negative number is `0` in Mathlib, so the density
vanishes outside `[(1 - √φ) ^ 2, (1 + √φ) ^ 2]`, and `ENNReal.ofReal` replaces `1 - φ⁻¹` by `0` for
`φ ≤ 1`. -/
@[blueprint "thm:mp-density"
  (title := /-- Marchenko--Pastur density -/)
  (statement := /-- Let $\varphi>0$, $a=(1-\sqrt\varphi)^2$ and $b=(1+\sqrt\varphi)^2$. Then \[\mu_{\varphi,\delta_1}(dx)=\max(0,1-1/\varphi)\,\delta_0(dx)+\frac{\sqrt{(b-x)(x-a)}}{2\pi\varphi x}\,\mathbf 1_{[a,b]}(x)\,dx.\] -/)
  (proof := /-- By \cref{lem:mp-quadratic} the square of $u=2\varphi z\,m+z+\varphi-1$ is $(z-a)(z-b)$. This gives the limit of $\operatorname{Im}m$ at every real $x\ne0$, and with it the density away from $0$, \cref{thm:stieltjes-density}. The atom is \cref{prop:mp-atom}. -/)
  (latexEnv := "theorem")]
theorem marchenkoPasturLaw_dirac_one (hφ : φ ≠ 0) :
    marchenkoPasturLaw φ (.dirac 1) = ENNReal.ofReal (1 - (φ : ℝ)⁻¹) • Measure.dirac 0 +
      volume.withDensity fun x ↦ ENNReal.ofReal
        (√(((1 + √φ) ^ 2 - x) * (x - (1 - √φ) ^ 2)) / (2 * π * φ * x)) := by
  have hφ0 : (0 : ℝ) < φ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hφ)
  set μ := marchenkoPasturLaw φ (.dirac 1) with hμ
  have h1 := Measure.restrict_eq_withDensity_of_tendsto_im_resolventTransform (μ := μ)
    (s := {(0 : ℝ)}ᶜ) isOpen_compl_singleton
    (g := fun x ↦ √(((1 + √φ) ^ 2 - x) * (x - (1 - √φ) ^ 2)) / (2 * φ * x))
    (.div (by fun_prop) (by fun_prop) fun x hx ↦ mul_ne_zero (by positivity) hx)
    fun x hx ↦ tendsto_im_transform hφ hx
  rw [← Measure.restrict_add_restrict_compl (μ := μ) (measurableSet_singleton 0), h1,
    Measure.restrict_singleton, marchenkoPasturLaw_dirac_one_singleton_zero hφ,
    restrict_compl_singleton]
  congr 2
  ext x
  congr 1
  rw [inv_mul_eq_div, div_div]
  ring_nf

end QVE

end

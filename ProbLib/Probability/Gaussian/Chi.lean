/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import Architect
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.HasLawExists
import ProbLib.Probability.Concentration.LinearMoment
import ProbLib.Probability.Gaussian.IntegrationByParts

/-!
# The chi distribution

The length of a standard Gaussian vector fluctuates on a constant scale about the
square root of its dimension. We bound its bias and fourth moment using the sum of
centered squares. The central limit theorem for that sum gives the limiting distribution
of the fluctuations, which we use to couple chi variables with one normal variable.

## Main statements

* `ProbabilityTheory.tendsto_cdf_chiLaw`
* `ProbabilityTheory.chiLaw_moments`

## Tags

chi distribution, Gaussian, central limit theorem
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-- Law of the length of a standard Gaussian vector. In dimension zero it is a unit mass at zero. -/
@[blueprint "def:tw-chi"
  (title := /-- Chi distribution -/)
  (statement := /-- The law of the length of $d$ independent standard normals. -/)]
def chiLaw (d : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map fun z ↦ √(∑ i, z i ^ 2)

/-! ### Realization by independent normals -/

/-- Every chi law has total mass one. -/
-- leanbrowse: supporting = probability instance
@[blueprint "inst:chi"
  (title := /-- Total mass -/)
  (statement := /-- \cref{def:tw-chi} is a probability law. -/)
  (proof := /-- The norm is measurable. -/)
  (latexEnv := "lemma")]
instance isProbabilityMeasure_chiLaw (d : ℕ) : IsProbabilityMeasure (chiLaw d) :=
  (Measure.isProbabilityMeasure_map_iff
    (show Measurable (fun z : Fin d → ℝ ↦ √(∑ i, z i ^ 2)) from by fun_prop).aemeasurable).2
      inferInstance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ}

/-- The first `d` independent standard normals realize the chi law. -/
@[blueprint "lem:chi-iid"
  (title := /-- Gaussian representation -/)
  (statement := /-- The first $d$ iid standard normals have length of law \cref{def:tw-chi}. -/)
  (proof := /-- Their joint law is the product law. -/)
  (latexEnv := "lemma")]
private theorem iIndepFun.hasLaw_chi (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (d : ℕ) :
    HasLaw (fun ω ↦ √(∑ i ∈ Finset.range d, Z i ω ^ 2)) (chiLaw d) P := by
  simp_rw [Finset.sum_range]
  have h := (hi.precomp (Fin.val_injective (n := d))).hasLaw_pi
    (μ := fun _ ↦ gaussianReal 0 1) (fun i : Fin d ↦ hZ i.val)
  have hm : Measurable (fun z : Fin d → ℝ ↦ √(∑ i, z i ^ 2)) := by fun_prop
  exact (hasLaw_map hm.aemeasurable).fun_comp h

/-! ### Moments of a squared standard normal -/

/-- A standard normal has second moment one. -/
@[blueprint "lem:z2"
  (title := /-- Second moment -/)
  (statement := /-- For $Z$ standard normal, $EZ^2=1$. -/)
  (proof := /-- Use its mean and variance. -/)
  (latexEnv := "lemma")]
private theorem normal_sq :
    (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id] at h
  simpa [integral_id_gaussianReal] using h

/-- Gaussian integration by parts gives the fourth moment. -/
@[blueprint "lem:z4"
  (title := /-- Fourth moment -/)
  (statement := /-- For $Z$ standard normal, $EZ^4=3$. -/)
  (proof := /-- Use \cref{thm:gaussian-ibp-scalar,lem:z2} with $x^3$. -/)
  (latexEnv := "lemma")]
private theorem normal_fourth :
    (∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1) = 3 := by
  have hi (n : ℕ) : Integrable (fun z : ℝ ↦ z ^ n) (gaussianReal 0 1) :=
    integrable_pow_of_mem_interior_integrableExpSet (X := id)
      (by simp [integrableExpSet_id_gaussianReal]) n
  have hd : deriv (fun x : ℝ ↦ x ^ 3) = fun x ↦ 3 * x ^ 2 := by
    ext x
    norm_num [deriv_pow_field]
  have h := integral_sub_smul_gaussianReal 0 1 (f := fun x ↦ x ^ 3)
    (by fun_prop) (hi 3) (by rw [hd]; exact (hi 2).const_mul _)
  rw [hd, integral_const_mul, normal_sq] at h
  simpa [smul_eq_mul, ← pow_succ'] using h

/-- A squared standard normal has finite fourth moment. -/
@[blueprint "lem:z8"
  (title := /-- Eighth moment -/)
  (statement := /-- For $Z$ standard normal, $Z^2\in L^4$. -/)
  (proof := /-- Use the finite eighth moment. -/)
  (latexEnv := "lemma")]
private theorem normal_sq_memLp :
    MemLp (fun z : ℝ ↦ z ^ 2) 4 (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 8).norm_rpow_div (q := 2)
    (.inr two_ne_zero) ENNReal.ofNat_ne_top
  norm_num [Real.norm_eq_abs, sq_abs] at h
  rwa [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, ENNReal.mul_div_cancel_right
    (by norm_num) (by norm_num)] at h

/-- A squared standard normal has variance two. -/
@[blueprint "lem:zvar"
  (title := /-- Variance of the square -/)
  (statement := /-- For $Z$ standard normal, $\mathrm{Var}(Z^2)=2$. -/)
  (proof := /-- Subtract moments using \cref{lem:z8,lem:z2,lem:z4}. -/)
  (latexEnv := "lemma")]
private theorem normal_sq_variance :
    variance (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) = 2 := by
  rw [variance_eq_sub (normal_sq_memLp.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))]
  norm_num [Pi.pow_apply, ← pow_mul, normal_sq, normal_fourth]

/-! ### Moments about the square root of the dimension -/

/-- The squared radius has mean `d` and variance `2d`. -/
@[blueprint "lem:r2"
  (title := /-- Squared radius -/)
  (statement := /-- For $R$ of law \cref{def:tw-chi}, $ER^2=d$, $E(R^2-d)^2=2d$. -/)
  (proof := /-- Add variances by \cref{lem:chi-iid,lem:z8,lem:z2,lem:zvar}. -/)
  (latexEnv := "lemma")]
private theorem chi_sq_moments (d : ℕ) :
    MemLp (fun r ↦ r ^ 2) 2 (chiLaw d) ∧
    (∫ r, r ^ 2 ∂chiLaw d) = d ∧ (∫ r, (r ^ 2 - d) ^ 2 ∂chiLaw d) = 2 * d := by
  obtain ⟨Ω, m, P, Z, -, hZ, hi, hP⟩ := exists_iid ℕ (gaussianReal 0 1)
  let Y := fun i ω ↦ Z i ω ^ 2
  have hY (i : ℕ) : IdentDistrib (Y i) (fun z ↦ z ^ 2) P (gaussianReal 0 1) :=
    ((hZ i).identDistrib HasLaw.id).comp (u := fun z ↦ z ^ 2) (by fun_prop)
  have hm (i : ℕ) : MemLp (Y i) 2 P := (hY i).memLp_iff.2
    (normal_sq_memLp.mono_exponent (by norm_num))
  have hind : iIndepFun Y P := hi.comp (fun _ z ↦ z ^ 2) (by fun_prop)
  have hsum : IdentDistrib (∑ i ∈ Finset.range d, Y i) (fun r ↦ r ^ 2) P (chiLaw d) := by
    have h := ((hi.hasLaw_chi hZ d).identDistrib HasLaw.id).comp
      (u := fun r ↦ r ^ 2) (by fun_prop)
    have he : (fun r : ℝ ↦ r ^ 2) ∘ (fun ω ↦ √(∑ i ∈ Finset.range d, Z i ω ^ 2)) =
        ∑ i ∈ Finset.range d, Y i := by
      ext ω
      simp [Y, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rwa [he] at h
  have hmean : (∫ r, r ^ 2 ∂chiLaw d) = d := by
    rw [← hsum.integral_eq]
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ ↦ (hm i).integrable one_le_two)]
    simp [fun i ↦ (hY i).integral_eq, normal_sq]
  refine ⟨hsum.memLp_iff.1 ?_, hmean, ?_⟩
  · simpa only [← Finset.sum_apply] using memLp_finsetSum (Finset.range d) (fun i _ ↦ hm i)
  · have hv := hsum.variance_eq
    rw [IndepFun.variance_sum (fun i _ ↦ hm i)
      (fun _ _ _ _ h ↦ hind.indepFun h), variance_eq_integral hsum.aemeasurable_snd,
      hmean] at hv
    simpa [fun i ↦ (hY i).variance_eq, normal_sq_variance, mul_comm] using hv.symm

/-- Factoring the difference of squares bounds the error in the radius. -/
@[blueprint "lem:r-diff"
  (title := /-- Difference of radii -/)
  (statement := /-- For $r\ge0,d>0$, $|r-\sqrt d|\le |r^2-d|/\sqrt d$. -/)
  (proof := /-- Use $r+\sqrt d\ge\sqrt d$. -/)
  (latexEnv := "lemma")]
private theorem chi_deviation_le {r : ℝ} (hr : 0 ≤ r) {d : ℕ} (hd : 0 < d) :
    |r - √d| ≤ (√d)⁻¹ * |r ^ 2 - d| := by
  rw [le_inv_mul_iff₀ (by positivity : 0 < √(d : ℝ))]
  calc
    _ ≤ (r + √d) * |r - √d| := by gcongr; linarith
    _ = _ := by
      rw [← abs_of_nonneg (show 0 ≤ r + √d by positivity), ← abs_mul,
        ← sq_sub_sq, Real.sq_sqrt (by positivity)]

/-- The fourth norm of the centered radius is bounded uniformly in dimension. -/
@[blueprint "lem:r4"
  (title := /-- Fourth norm -/)
  (statement := /-- For \cref{def:tw-chi}, $\sup_d\|R-\sqrt d\|_4<\infty$. -/)
  (proof := /-- Use \cref{lem:chi-iid,lem:z8,lem:z2,thm:linear-moment,lem:r-diff}. -/)
  (latexEnv := "lemma")]
private theorem chi_fourth_norm :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℕ,
      eLpNorm (fun r ↦ r - √d) 4 (chiLaw d) ≤ ENNReal.ofReal K := by
  obtain ⟨Ω, m, P, Z, -, hZ, hi, hP⟩ := exists_iid ℕ (gaussianReal 0 1)
  let f := fun z : ℝ ↦ z ^ 2 - 1
  have hf : MemLp f 4 (gaussianReal 0 1) := normal_sq_memLp.sub (memLp_const 1)
  let σ := lpNorm f 4 (gaussianReal 0 1)
  have hσ : 0 ≤ σ := lpNorm_nonneg
  refine ⟨16 * σ, by positivity, fun d ↦ ?_⟩
  have hR := ((hi.hasLaw_chi hZ d).identDistrib HasLaw.id).comp
    (u := fun r ↦ r - √d) (by fun_prop)
  refine (hR.eLpNorm_eq 4).symm.trans_le ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Function.comp_def]
  have hY (i : ℕ) := ((hZ i).identDistrib HasLaw.id).comp (u := f) (by unfold f; fun_prop)
  have h0 (i : ℕ) : (∫ ω, f (Z i ω) ∂P) = 0 := by
    refine (hY i).integral_eq.trans ?_
    change (∫ z, z ^ 2 - 1 ∂gaussianReal 0 1) = 0
    rw [integral_sub (normal_sq_memLp.integrable (by norm_num)) (integrable_const _)]
    simp [normal_sq]
  have hb (i : ℕ) : eLpNorm (fun ω ↦ f (Z i ω)) ↑(2 * 2 : ℕ) P ≤ ENNReal.ofReal σ := by
    norm_num
    exact ((hY i).eLpNorm_eq 4).trans_le (ofReal_lpNorm hf).symm.le
  have h := (hi.comp (fun _ ↦ f) (by unfold f; fun_prop)).eLpNorm_sum_mul_le
    (p := 2) h0 hb (fun _ ↦ 1) (Finset.range d)
  simp only [norm_one, one_pow, one_mul, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hσ] at h
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, Nat.cast_mul, Nat.reducePow,
    show (2 : ℝ≥0∞) * 2 = 4 by norm_num, show (4 : ℝ) ^ 2 = 16 by norm_num] at h
  refine (eLpNorm_mono hR.aemeasurable_fst.aestronglyMeasurable
    (g := (√(d : ℝ))⁻¹ • (fun ω ↦ ∑ i ∈ Finset.range d, f (Z i ω))) ?_).trans ?_
  · intro ω
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (show 0 ≤ (√(d : ℝ))⁻¹ by positivity), f, Finset.sum_sub_distrib]
    have hn : 0 ≤ ∑ i ∈ Finset.range d, Z i ω ^ 2 := by positivity
    have hle := chi_deviation_le (Real.sqrt_nonneg (∑ i ∈ Finset.range d, Z i ω ^ 2)) hd
    rw [Real.sq_sqrt hn] at hle
    simpa using hle
  · rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos (by positivity)]
    refine (mul_le_mul_right h _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp

/-- The deviation from the square root of the dimension has bounded fourth norm.
Its second moment is at most two and determines its bias. -/
@[blueprint "thm:chi-mom"
  (title := /-- Bias and moments of $X=R-\sqrt d$ for $R\sim\chi_d$ -/)
  (statement := /-- \cref{def:tw-chi} gives $\|X\|_4=O(1)$, $EX^2\le2$, $EX=-EX^2/(2\sqrt d)$. -/)
  (proof := /-- Expand $R^2$ and use \cref{lem:r4,lem:r2,lem:r-diff,inst:chi}. -/)
  (latexEnv := "theorem")]
theorem chiLaw_moments :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d : ℕ, eLpNorm (fun r ↦ r - √d) 4 (chiLaw d) ≤ ENNReal.ofReal K ∧
      (∫ r, (r - √d) ^ 2 ∂chiLaw d) ≤ 2 ∧
      (∫ r, r - √d ∂chiLaw d) = -(∫ r, (r - √d) ^ 2 ∂chiLaw d) / (2 * √d) := by
  obtain ⟨K, hK, h⟩ := chi_fourth_norm
  refine ⟨K, hK, fun d ↦ ⟨h d, ?_⟩⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have he : chiLaw 0 = Measure.dirac 0 := by simp [chiLaw]
    simp [he]
  have hd' : 0 < (d : ℝ) := by positivity
  have hm : MemLp (fun r ↦ r - √d) 2 (chiLaw d) :=
    ((memLp_iff_eLpNorm_of_ne_zero four_ne_zero).2
      ((h d).trans_lt ENNReal.ofReal_lt_top)).mono_exponent (by norm_num)
  obtain ⟨h2, hmean, hv⟩ := chi_sq_moments d
  constructor
  · have hr : ∀ᵐ r ∂chiLaw d, 0 ≤ r := by
      unfold chiLaw
      rw [ae_map_iff (Measurable.aemeasurable (by fun_prop)) measurableSet_Ici]
      exact ae_of_all _ fun _ ↦ Real.sqrt_nonneg _
    have hi := ((h2.sub (memLp_const (d : ℝ))).integrable_sq).const_mul (d : ℝ)⁻¹
    calc
      _ ≤ ∫ r, (d : ℝ)⁻¹ * (r ^ 2 - d) ^ 2 ∂chiLaw d := by
        refine integral_mono_ae hm.integrable_sq hi ?_
        filter_upwards [hr] with r hr
        have hle := pow_le_pow_left₀ (abs_nonneg _) (chi_deviation_le hr hd) 2
        rwa [sq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hd'.le] at hle
      _ = 2 := by rw [integral_const_mul, hv]; field_simp
  · have he (r : ℝ) : (r - √d) ^ 2 + 2 * √d * (r - √d) = r ^ 2 - d := by
      nlinarith [Real.sq_sqrt hd'.le]
    have hz := integral_add hm.integrable_sq
      ((hm.integrable one_le_two).const_mul (2 * √d))
    simp only [he] at hz
    rw [integral_sub (h2.integrable one_le_two) (integrable_const _),
      hmean, integral_const_mul] at hz
    simp only [integral_const, probReal_univ, one_smul] at hz
    rw [eq_div_iff (by positivity)]
    linarith

/-! ### The central limit theorem for the radius -/

/-- The standardized sum of independent squared normals has a Gaussian CDF limit. -/
@[blueprint "lem:z-clt"
  (title := /-- CLT for squares -/)
  (statement := /-- For iid $N(0,1)$ the standardized sum of squares has CDF limit $\Phi$. -/)
  (proof := /-- Use \cref{lem:z8,lem:z2,lem:zvar}, the CLT and Portmanteau. -/)
  (latexEnv := "lemma")]
private theorem normal_sq_clt [IsProbabilityMeasure P] (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (x : ℝ) :
    Tendsto (fun d : ℕ ↦ P.real {ω | (√d)⁻¹ *
      ∑ i ∈ Finset.range d, (Z i ω ^ 2 - 1) / √2 ≤ x}) atTop
      (𝓝 (cdf (gaussianReal 0 1) x)) := by
  let f := fun z : ℝ ↦ (z ^ 2 - 1) / √2
  have hs : MemLp (fun z : ℝ ↦ z ^ 2) 2 (gaussianReal 0 1) :=
    normal_sq_memLp.mono_exponent (by norm_num)
  have h0 : (∫ ω, f (Z 0 ω) ∂P) = 0 := by
    refine ((hZ 0).integral_comp (f := f) (by unfold f; fun_prop)).trans ?_
    unfold f
    rw [integral_div, integral_sub (hs.integrable (by norm_num)) (integrable_const _)]
    simp [normal_sq]
  have h1 : (∫ ω, f (Z 0 ω) ^ 2 ∂P) = 1 := by
    refine ((hZ 0).integral_comp (f := fun z ↦ f z ^ 2) (by unfold f; fun_prop)).trans ?_
    simp only [f, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [integral_div, ← normal_sq, ← variance_eq_integral hs.aemeasurable,
      normal_sq_variance]
    norm_num [normal_sq]
  have h := tendstoInDistribution_inv_sqrt_mul_sum (X := fun i ω ↦ f (Z i ω))
    (HasLaw.id (μ := gaussianReal 0 1)) h0 h1
    (hi.comp (fun _ ↦ f) (by unfold f; fun_prop))
    (fun i ↦ ((hZ i).identDistrib (hZ 0)).comp (u := f) (by unfold f; fun_prop))
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    h.tendsto (E := Iic x) (by
      change ((gaussianReal 0 1).map id) _ = 0
      rw [Measure.map_id, frontier_Iic]
      exact gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp))
  rw [cdf_eq_real, measureReal_def]
  apply (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
  convert ht using 1
  · ext d : 1
    exact (Measure.map_apply_of_aemeasurable (h.forall_aemeasurable d) measurableSet_Iic).symm
  · simp

/-- Squaring the radial cutoff gives the threshold for the standardized sum. -/
@[blueprint "lem:r-cut"
  (title := /-- Radial cutoff -/)
  (statement := /-- For $d>0,\sqrt d+x\ge0$, squaring gives cutoff $\sqrt2 x+x^2/\sqrt{2d}$. -/)
  (proof := /-- Expand the square and normalize. -/)
  (latexEnv := "lemma")]
private theorem chi_cutoff {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 ≤ √d + x)
    (z : ℕ → ℝ) :
    √(∑ i ∈ Finset.range d, z i ^ 2) ≤ √d + x ↔
      (√d)⁻¹ * ∑ i ∈ Finset.range d, (z i ^ 2 - 1) / √2 ≤
        √2 * x + (x ^ 2 / √2) / √d := by
  have hd' : 0 < √(d : ℝ) := by positivity
  rw [Real.sqrt_le_left hx, ← Finset.sum_div, Finset.sum_sub_distrib,
    inv_mul_le_iff₀ hd', div_le_iff₀ (by positivity : 0 < √(2 : ℝ))]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [mul_add, mul_div_cancel₀ _ hd'.ne', add_mul, div_mul_cancel₀ _ (by positivity)]
  ring_nf
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  constructor <;> intro h <;> linarith

/-- The chi distribution shifted by the square root of the dimension tends to a
centered normal of variance one half. -/
@[blueprint "thm:chi-clt"
  (title := /-- Chi limit -/)
  (statement := /-- For the CDF $F_d$ of \cref{def:tw-chi}, $F_d(\sqrt d+x)\to\Phi(\sqrt2 x)$. -/)
  (proof := /-- Squeeze from the right by \cref{lem:chi-iid,lem:z-clt,lem:r-cut,inst:chi}. -/)
  (latexEnv := "theorem")]
theorem tendsto_cdf_chiLaw (x : ℝ) :
    Tendsto (fun d : ℕ ↦ cdf (chiLaw d) (√d + x)) atTop
      (𝓝 (cdf (gaussianReal 0 1) (√2 * x))) := by
  obtain ⟨Ω, m, P, Z, -, hZ, hi, hP⟩ := exists_iid ℕ (gaussianReal 0 1)
  let F := fun (d : ℕ) (y : ℝ) ↦ P.real {ω | (√d)⁻¹ *
    ∑ i ∈ Finset.range d, (Z i ω ^ 2 - 1) / √2 ≤ y}
  have hF (d : ℕ) : Monotone (F d) :=
    fun _ _ hab ↦ measureReal_mono fun _ h ↦ le_trans h hab
  have hlim (y : ℝ) : Tendsto (fun d ↦ F d y) atTop (𝓝 (cdf (gaussianReal 0 1) y)) :=
    normal_sq_clt hi hZ y
  have hs : Tendsto (fun d : ℕ ↦ √(d : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  let t := fun d : ℕ ↦ √2 * x + (x ^ 2 / √2) / √d
  have ht : Tendsto t atTop (𝓝 (√2 * x)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := √2 * x)).add
        ((tendsto_const_nhds (x := x ^ 2 / √2)).div_atTop hs)
  suffices Tendsto (fun d ↦ F d (t d)) atTop (𝓝 (cdf (gaussianReal 0 1) (√2 * x))) by
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0, hs.eventually_ge_atTop (-x)] with d hd hx
    rw [cdf_eq_real]
    refine Eq.trans ?_ ((hi.hasLaw_chi hZ d).measureReal_eq
      (p := fun r ↦ r ≤ √d + x) measurableSet_Iic)
    unfold F
    congr 1
    ext ω
    exact (chi_cutoff hd (by linarith : 0 ≤ √d + x) (fun i ↦ Z i ω)).symm
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [(hlim _).eventually (lt_mem_nhds ha)] with d hd
    exact lt_of_lt_of_le hd (hF d (le_add_of_nonneg_right (by positivity)))
  · have hr := ((cdf (gaussianReal 0 1)).right_continuous (√2 * x)).mono Ioi_subset_Ici_self
    obtain ⟨y, hy, hyb⟩ := ((eventually_mem_nhdsWithin).and
      (hr.eventually (gt_mem_nhds hb))).exists
    filter_upwards [ht.eventually (gt_mem_nhds hy),
      (hlim y).eventually (gt_mem_nhds hyb)] with d hd hd'
    exact lt_of_le_of_lt (hF d (le_of_lt hd)) hd'

end ProbabilityTheory

end

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ResolventTransform

import Architect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ProbLib.Analysis.SmoothStep
import ProbLib.Analysis.Stieltjes.HorizontalPairing
import ProbLib.Analysis.Stieltjes.Inversion

/-!
# Comparing two measures through their Stieltjes transforms

Let `μ` and `ν` be finite measures on `ℝ` with Stieltjes transforms `m` and `n`. The masses that
they give to an interval `[a, b]` are close if `m - n` is small on a rectangle above a slightly
larger interval and `Im m` is small above the two endpoints. The bound only involves the transforms
at heights at least `η₁` near `a`, at least `η₂` near `b`, and at least `ε` in between, so it can be
applied to empirical measures.

## Main statements

* `MeasureTheory.exists_abs_measureReal_Icc_sub_le`: the comparison, with a universal constant.
* `MeasureTheory.exists_abs_measureReal_Icc_sub_le_of_le_div`: the form for local laws, where the
  difference of the transforms is at most `δ / Im z`.

## Implementation notes

The proof replaces the Cauchy–Green formula of the reference by a differential equation. For
holomorphic `F` and a real function `f` of compact support put `G_f(y) = ∫ f(x) F(x + iy) dx`. Then
`G_f' = -i G_{f'}`. For `F = m - n` the limit of `Im G_f(y)` as `y → 0⁺` is `π (∫ f dμ - ∫ f dν)` by
Stieltjes inversion. We integrate the equation from `0` to a height between `ε` and `2ε`. Below the
heights `η₁`, `η₂` we use it a second time and use that `y Im m(x + iy)` increases with `y`.

The bound in the reference also contains the masses `μ [a - η₁, a]` and `μ [b, b + η₂]`. They are
at most twice the integrals of `Im m` that already occur, so they are left out here. The masses of
`μ` and `ν` are arbitrary, and there is no upper bound on `ε`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Lemma 5.1

## Tags

Stieltjes transform, Helffer–Sjöstrand formula, counting function
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction Real

namespace MeasureTheory

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {q q' : ℝ → ℝ} {c d : ℝ}

/-! ## Boundary limits -/

/-- The difference of two transforms is holomorphic on the upper half-plane. -/
@[blueprint "lem:difference-holomorphic"
  (title := /-- Difference of two transforms -/)
  (statement := /-- For finite measures $\mu,\nu$ the function $m_\mu-m_\nu$ is holomorphic on the upper half-plane. -/)
  (proof := /-- Both transforms are, by \cref{lem:stieltjes-analytic}. -/)
  (latexEnv := "lemma")]
private theorem differentiableOn_sub_resolventTransform :
    DifferentiableOn ℂ (fun z : ℂ ↦ resolventTransform μ z - resolventTransform ν z)
      {z | 0 < z.im} := by
  have hsub : {z : ℂ | 0 < z.im} ⊆ {z | z.im ≠ 0} := fun z hz ↦ ne_of_gt hz
  exact (analyticOnNhd_resolventTransform.differentiableOn.mono hsub).sub
    (analyticOnNhd_resolventTransform.differentiableOn.mono hsub)

/-- The boundary term of the integration by parts vanishes at the real axis. -/
@[blueprint "lem:pairing-boundary-term"
  (title := /-- Boundary term -/)
  (statement := /-- Let $F=m_\mu-m_\nu$ for finite measures $\mu,\nu$, and let $q$ be continuous and zero outside $[c,d]$. Then $y\operatorname{Re}G_q(y)\to0$ as $y\to0^+$, with $G_q$ as in \cref{def:horizontal-pairing}. -/)
  (proof := /-- By \cref{prop:stieltjes-atom}, $y\operatorname{Re}m_\mu(x+iy)\to0$ for every $x$, and it is bounded by $\mu(\mathbb R)$ by \cref{lem:stieltjes-bound}. The same holds for $\nu$. Apply dominated convergence. The integrands are integrable by \cref{lem:pairing-integrable,lem:difference-holomorphic}. -/)
  (latexEnv := "lemma")]
private theorem tendsto_mul_re_pairing (hq : Continuous q) (hq0 : ∀ x ∉ Icc c d, q x = 0) :
    Tendsto (fun y : ℝ ↦ y * (horizontalPairing
      (fun z ↦ resolventTransform μ z - resolventTransform ν z) q y).re) (𝓝[>] 0) (𝓝 0) := by
  let F := fun z : ℂ ↦ resolventTransform μ z - resolventTransform ν z
  have hlim (ρ : Measure ℝ) [IsFiniteMeasure ρ] (x : ℝ) : Tendsto (fun y : ℝ ↦
      (y : ℂ) * resolventTransform ρ (x + y * I)) (𝓝[>] 0) (𝓝 (ρ.real {x} * I)) := by
    convert (tendsto_mul_I_mul_resolventTransform_nhdsGT (μ := ρ) x).const_mul (-I) using 2
    · linear_combination ((_ : ℂ) * resolventTransform ρ (x + _ * I)) * I_mul_I
    · ring
  have hbd (ρ : Measure ℝ) [IsFiniteMeasure ρ] (x : ℝ) {y : ℝ} (hy : 0 < y) :
      ‖(y : ℂ) * resolventTransform ρ (x + y * I)‖ ≤ ρ.real univ := by
    have h1 := norm_resolventTransform_le (μ := ρ) (z := x + y * I) (by simpa using hy.ne')
    rw [norm_mul, norm_real, Real.norm_of_nonneg hy.le]
    refine (mul_le_mul_of_nonneg_left h1 hy.le).trans_eq ?_
    simp [abs_of_pos hy, hy.ne']
  have h : Tendsto (fun y : ℝ ↦ ∫ x : ℝ, (y : ℂ) * ((q x : ℂ) * F (x + y * I))) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, ((q x * (μ.real {x} - ν.real {x}) : ℝ) : ℂ) * I)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ |q x| * (μ.real univ + ν.real univ)) ?_ ?_ ?_ (.of_forall fun x ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ((integrable_mul_horizontal differentiableOn_sub_resolventTransform.continuousOn hq
        hq0 hy).const_mul _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy
      refine .of_forall fun x ↦ ?_
      rw [mul_left_comm, norm_mul, norm_real, Real.norm_eq_abs, mul_sub]
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add (hbd μ x hy) (hbd ν x hy))
    · exact (hq.abs.mul continuous_const).integrable_of_hasCompactSupport
        ((HasCompactSupport.intro isCompact_Icc hq0).comp_left
          (g := fun t ↦ |t|) abs_zero).mul_right
    · convert ((hlim μ x).sub (hlim ν x)).const_mul (q x : ℂ) using 2
      · simp only [F]
        ring
      · push_cast
        ring
  have h2 := (Complex.continuous_re.tendsto _).comp h
  rw [integral_mul_const, integral_complex_ofReal, re_ofReal_mul, I_re, mul_zero] at h2
  refine h2.congr fun y ↦ ?_
  rw [Function.comp_apply, integral_const_mul, re_ofReal_mul, horizontalPairing]

/-- Stieltjes inversion in terms of the pairing. -/
@[blueprint "lem:pairing-inversion"
  (title := /-- Boundary values of the pairing -/)
  (statement := /-- Let $F=m_\mu-m_\nu$ for finite measures $\mu,\nu$, and let $f$ be continuous and zero outside $[c,d]$. Then $\operatorname{Im}G_f(y)\to\pi(\int f\,d\mu-\int f\,d\nu)$ as $y\to0^+$, with $G_f$ as in \cref{def:horizontal-pairing}. -/)
  (proof := /-- Combine \cref{thm:stieltjes-inversion} for both measures with \cref{lem:pairing-im,lem:difference-holomorphic}. The integrals split by \cref{lem:stieltjes-im-continuous-horizontal}. -/)
  (latexEnv := "lemma")]
private theorem tendsto_im_pairing {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∀ x ∉ Icc c d, f x = 0) :
    Tendsto (fun y : ℝ ↦ (horizontalPairing
      (fun z ↦ resolventTransform μ z - resolventTransform ν z) f y).im) (𝓝[>] 0)
      (𝓝 (π * ((∫ x, f x ∂μ) - ∫ x, f x ∂ν))) := by
  have hfs : HasCompactSupport f := .intro isCompact_Icc hf0
  obtain ⟨B, hB⟩ := hf.bounded_above_of_compact_support hfs
  let g : ℝ →ᵇ ℝ := .ofNormedAddCommGroup f hf B hB
  have h1 := (tendsto_integral_im_resolventTransform_smul (μ := μ) g).sub
    (tendsto_integral_im_resolventTransform_smul (μ := ν) g)
  rw [← smul_sub, smul_eq_mul] at h1
  refine h1.congr' (eventually_mem_nhdsWithin.mono fun y hy ↦ ?_)
  have hi (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      Integrable fun x : ℝ ↦ (resolventTransform ρ (x + y * I)).im • g x :=
    ((continuous_im_resolventTransform_horizontal (mem_Ioi.1 hy).ne').smul
      g.continuous).integrable_of_hasCompactSupport hfs.smul_left
  dsimp only
  rw [im_horizontalPairing differentiableOn_sub_resolventTransform.continuousOn hf hf0 hy,
    ← integral_sub (hi μ) (hi ν)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [sub_im, smul_eq_mul]
  change _ * f x - _ * f x = _
  ring

/-! ## Endpoint estimates -/

/-- The derivative term in the integration by parts at one end. -/
@[blueprint "lem:edge-derivative"
  (title := /-- Derivative term at one end -/)
  (statement := /-- Let $F=m_\mu-m_\nu$, $\eta>0$, $c\le d$, and let $g$ be continuous, zero outside $[c,d]$, with $|g|\le K/\eta^2$. Then $t|\operatorname{Im}G_g(t)|\le\frac K\eta\int_c^d(2\operatorname{Im}m_\mu+|F|)(x+i\eta)\,dx$ for $0<t\le\eta$, with $G_g$ as in \cref{def:horizontal-pairing}. -/)
  (proof := /-- By \cref{lem:pairing-im,lem:integral-bound-support} the left side is at most $\frac K{\eta^2}\int_c^dt(\operatorname{Im}m_\mu+\operatorname{Im}m_\nu)(x+it)\,dx$. Here $t$ may be replaced by $\eta$ by \cref{lem:stieltjes-mul-im-monotone}, and $\operatorname{Im}m_\nu\le\operatorname{Im}m_\mu+|F|$. Here $\operatorname{Im}m_\mu\ge0$ by \cref{lem:stieltjes-im-nonneg}. Holomorphy of $F$ is \cref{lem:difference-holomorphic}, and continuity on lines is \cref{lem:stieltjes-im-continuous-horizontal}. -/)
  (latexEnv := "lemma")]
private theorem abs_mul_im_pairing_le {K η t : ℝ} (hη : 0 < η) (hcd : c ≤ d) (hq : Continuous q)
    (hq0 : ∀ x ∉ Icc c d, q x = 0) (hqK : ∀ x, |q x| ≤ K / η ^ 2) {F : ℂ → ℂ}
    (hFdef : F = fun z ↦ resolventTransform μ z - resolventTransform ν z) (ht0 : 0 < t)
    (ht : t ≤ η) :
    |t * (horizontalPairing F q t).im| ≤
      K / η * (2 * (∫ x in c..d, (resolventTransform μ (x + η * I)).im) +
        ∫ x in c..d, ‖F (x + η * I)‖) := by
  have hF : ContinuousOn F {z | 0 < z.im} :=
    hFdef ▸ differentiableOn_sub_resolventTransform.continuousOn
  have hm : Continuous fun x : ℝ ↦ (resolventTransform μ (x + η * I)).im :=
    continuous_im_resolventTransform_horizontal hη.ne'
  have hFη : Continuous fun x : ℝ ↦ ‖F (x + η * I)‖ :=
    (hF.comp_continuous (by fun_prop) fun x ↦ by simpa using hη).norm
  rw [im_horizontalPairing hF hq hq0 ht0, ← integral_const_mul,
    ← intervalIntegral.integral_const_mul (2 : ℝ), ← intervalIntegral.integral_add
      ((hm.const_mul 2).intervalIntegrable _ _) (hFη.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  refine norm_integral_le_intervalIntegral_of_eq_zero hcd
    (g := fun x : ℝ ↦ t * (q x * (F (x + t * I)).im))
    (h := fun x : ℝ ↦ K / η * (2 * (resolventTransform μ (x + η * I)).im + ‖F (x + η * I)‖))
    (fun x hx ↦ by simp [hq0 x hx]) (fun x _ ↦ ?_) (by fun_prop)
  have hmono (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      t * (resolventTransform ρ (x + t * I)).im ≤ η * (resolventTransform ρ (x + η * I)).im :=
    monotoneOn_mul_im_resolventTransform x (mem_Ici.2 ht0.le) (mem_Ici.2 hη.le) ht
  have hnn (ρ : Measure ℝ) [IsFiniteMeasure ρ] : 0 ≤ t * (resolventTransform ρ (x + t * I)).im :=
    mul_nonneg ht0.le (im_resolventTransform_nonneg (by simpa using ht0.le))
  have h3 : (resolventTransform ν (x + η * I)).im ≤
      (resolventTransform μ (x + η * I)).im + ‖F (x + η * I)‖ := by
    have h := (abs_le.1 (abs_im_le_norm (F (x + η * I)))).1
    simp only [hFdef, sub_im] at h ⊢
    linarith
  have h4 : |t * (F (x + t * I)).im| ≤
      η * (2 * (resolventTransform μ (x + η * I)).im + ‖F (x + η * I)‖) := by
    have h5 := mul_le_mul_of_nonneg_left h3 hη.le
    rw [hFdef, sub_im, mul_sub, abs_le]
    rw [hFdef] at h5
    constructor <;> linarith [hmono μ, hmono ν, hnn μ, hnn ν]
  rw [mul_left_comm, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc _ ≤ K / η ^ 2 * (η * (2 * (resolventTransform μ (x + η * I)).im + ‖F (x + η * I)‖)) :=
        mul_le_mul (hqK x) h4 (abs_nonneg _) ((abs_nonneg _).trans (hqK x))
    _ = _ := by field_simp

/-- The contribution of one end of the interval, at heights at most `η`. -/
@[blueprint "lem:edge-low"
  (title := /-- Low heights at one end -/)
  (statement := /-- Let $F=m_\mu-m_\nu$, let $p$ be a step of width $\eta>0$ at $c$ as in \cref{def:smooth-step}, and let $q=p'$. For $0<y\le\eta$ the integral of $\operatorname{Re}G_q$ over $[y,\eta]$ is at most $2K\int_c^{c+\eta}(\operatorname{Im}m_\mu+|F|)(x+i\eta)\,dx+y|\operatorname{Re}G_q(y)|$ in absolute value, with $G_q$ as in \cref{def:horizontal-pairing}. -/)
  (proof := /-- By \cref{lem:pairing-derivative}, $(t\operatorname{Re}G_q(t))'=\operatorname{Re}G_q(t)+t\operatorname{Im}G_{q'}(t)$. The value at $t=\eta$ is bounded by \cref{lem:pairing-bound} and the second term by \cref{lem:edge-derivative}. Integrability follows from \cref{lem:pairing-continuous,lem:smooth-step-continuous}, holomorphy from \cref{lem:difference-holomorphic}. -/)
  (latexEnv := "lemma")]
private theorem abs_integral_re_pairing_low_le {K η : ℝ} {p q q' : ℝ → ℝ} (hη : 0 < η)
    (h : IsSmoothStep K c η p q q')
    {F : ℂ → ℂ} (hFdef : F = fun z ↦ resolventTransform μ z - resolventTransform ν z)
    {y : ℝ} (hy : 0 < y) (hyη : y ≤ η) :
    |∫ t in y..η, (horizontalPairing F q t).re| ≤
      2 * K * ((∫ x in c..c + η, (resolventTransform μ (x + η * I)).im) +
        ∫ x in c..c + η, ‖F (x + η * I)‖) + |y * (horizontalPairing F q y).re| := by
  have hF : DifferentiableOn ℂ F {z | 0 < z.im} :=
    hFdef ▸ differentiableOn_sub_resolventTransform
  have hcd := le_add_of_nonneg_right (a := c) hη.le
  have hpos {t : ℝ} (ht : t ∈ uIcc y η) : 0 < t := by
    rw [uIcc_of_le hyη] at ht
    exact hy.trans_le ht.1
  have hint1 : IntervalIntegrable (fun t ↦ (horizontalPairing F q t).re) volume y η :=
    (Complex.continuous_re.comp_continuousOn ((continuousOn_horizontalPairing hF.continuousOn hcd
      h.continuous_deriv h.deriv_eq_zero).mono fun t ht ↦ hpos ht)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t ↦ t * (horizontalPairing F q' t).im) volume y η :=
    (continuousOn_id.mul (Complex.continuous_im.comp_continuousOn
      ((continuousOn_horizontalPairing hF.continuousOn hcd h.continuous_deriv2
        h.deriv2_eq_zero).mono fun t ht ↦ hpos ht))).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ t * (horizontalPairing F q t).re)
    (f' := fun t ↦ (horizontalPairing F q t).re + t * (horizontalPairing F q' t).im) (fun t ht ↦ by
      have h1 := hasDerivAt_horizontalPairing hF h.hasDerivAt_deriv h.continuous_deriv2
        h.deriv_eq_zero (hpos ht)
      have h2 := (reCLM.hasFDerivAt (x := horizontalPairing F q t)).comp_hasDerivAt t h1
      have h3 := (hasDerivAt_id t).mul h2
      simpa using! h3) (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hA := (abs_re_le_norm _).trans
    (norm_horizontalPairing_le hF.continuousOn hcd h.deriv_eq_zero h.abs_deriv_le hη)
  have hD {t : ℝ} (ht0 : 0 < t) (ht : t ≤ η) := abs_mul_im_pairing_le (μ := μ) (ν := ν) hη hcd
    h.continuous_deriv2 h.deriv2_eq_zero h.abs_deriv2_le hFdef ht0 ht
  have hB := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := η)
    (f := fun t ↦ t * (horizontalPairing F q' t).im) fun t ht ↦ by
      rw [uIoc_of_le hyη] at ht
      exact hD (hy.trans ht.1) ht.2
  have hM := (abs_nonneg _).trans (hD hη le_rfl)
  set P := ∫ x in c..c + η, (resolventTransform μ (x + η * I)).im
  set Q := ∫ x in c..c + η, ‖F (x + η * I)‖
  replace hA : |η * (horizontalPairing F q η).re| ≤ K * Q := by
    rw [abs_mul, abs_of_pos hη]
    calc _ ≤ η * (K / η * Q) := by gcongr
      _ = K * Q := by field_simp
  replace hB : |∫ t in y..η, t * (horizontalPairing F q' t).im| ≤ K * (2 * P + Q) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hyη)] at hB
    calc _ ≤ K / η * (2 * P + Q) * (η - y) := hB
      _ ≤ K / η * (2 * P + Q) * η := by gcongr; linarith
      _ = _ := by field_simp
  rw [show ∫ t in y..η, (horizontalPairing F q t).re = η * (horizontalPairing F q η).re -
    y * (horizontalPairing F q y).re - ∫ t in y..η, t * (horizontalPairing F q' t).im by linarith]
  calc _ ≤ |η * (horizontalPairing F q η).re| + |y * (horizontalPairing F q y).re| +
        |∫ t in y..η, t * (horizontalPairing F q' t).im| :=
        (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
    _ ≤ _ := by linarith

/-- The error at one end `[c, d]` of the interval: an integral over `[c, d]` of the transform at
height `η` and of the difference `F` of the transforms at heights between `η` and `U`. -/
@[blueprint "def:end-error"
  (title := /-- Error at one end -/)
  (statement := /-- Let $\mathcal E=\int_c^d\bigl(\operatorname{Im}m_\mu(x+i\eta)+|F(x+i\eta)|+\frac1\eta\int_\eta^U|F(x+it)|\,dt\bigr)dx$. -/)]
private noncomputable def endError (μ : Measure ℝ) (F : ℂ → ℂ) (c d η U : ℝ) : ℝ :=
  ∫ x in c..d, ((resolventTransform μ (x + η * I)).im + ‖F (x + η * I)‖ +
    η⁻¹ * ∫ t in η..U, ‖F (x + t * I)‖)

/-- The contribution of one end of the interval. -/
@[blueprint "lem:edge"
  (title := /-- Contribution of one end -/)
  (statement := /-- In the setting of \cref{lem:edge-low}, with $q=p'$ for a step $p$ as in \cref{def:smooth-step} and $G_q$ as in \cref{def:horizontal-pairing}, let $\eta\le T\le U$. Then the integral of $\operatorname{Re}G_q$ over $[y,T]$ is at most $2K\mathcal E+y|\operatorname{Re}G_q(y)|$ in absolute value, with $\mathcal E$ from \cref{def:end-error}. -/)
  (proof := /-- On $[y,\eta]$ use \cref{lem:edge-low}. On $[\eta,T]$ use \cref{lem:pairing-bound} and exchange the integrals with \cref{lem:rectangle-integral}. Integrability follows from \cref{lem:pairing-continuous,lem:smooth-step-continuous,lem:difference-holomorphic,lem:stieltjes-im-continuous-horizontal}. -/)
  (latexEnv := "lemma")]
private theorem abs_integral_re_pairing_full_le {K η T U : ℝ} {p q q' : ℝ → ℝ} (hK : 0 ≤ K)
    (hη : 0 < η) (h : IsSmoothStep K c η p q q')
    {F : ℂ → ℂ} (hFdef : F = fun z ↦ resolventTransform μ z - resolventTransform ν z)
    {y : ℝ} (hy : 0 < y) (hyη : y ≤ η) (hηT : η ≤ T) (hTU : T ≤ U) :
    |∫ t in y..T, (horizontalPairing F q t).re| ≤
      2 * K * endError μ F c (c + η) η U + |y * (horizontalPairing F q y).re| := by
  have hF : ContinuousOn F {z | 0 < z.im} :=
    hFdef ▸ differentiableOn_sub_resolventTransform.continuousOn
  have hcd := le_add_of_nonneg_right (a := c) hη.le
  have hc : ContinuousOn (fun t ↦ (horizontalPairing F q t).re) (Ioi 0) :=
    Complex.continuous_re.comp_continuousOn
      (continuousOn_horizontalPairing hF hcd h.continuous_deriv h.deriv_eq_zero)
  have hint {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
      IntervalIntegrable (fun t ↦ (horizontalPairing F q t).re) volume s t :=
    (hc.mono fun u hu ↦ by
      rw [uIcc_of_le hst] at hu
      exact hs.trans_le hu.1).intervalIntegrable
  obtain ⟨hR1, hR2, hR3⟩ := integral_norm_rectangle hF hη (hηT.trans hTU) c (c + η)
  have hm : Continuous fun x : ℝ ↦ (resolventTransform μ (x + η * I)).im :=
    continuous_im_resolventTransform_horizontal hη.ne'
  have hFη : Continuous fun x : ℝ ↦ ‖F (x + η * I)‖ :=
    (hF.comp_continuous (by fun_prop) fun x ↦ by simpa using hη).norm
  have hlow := abs_integral_re_pairing_low_le (μ := μ) (ν := ν) hη h hFdef hy hyη
  let S : ℝ → ℝ := fun t ↦ ∫ x in c..c + η, ‖F (x + (max t η : ℝ) * I)‖
  have hS0 (t : ℝ) : 0 ≤ S t := intervalIntegral.integral_nonneg hcd fun _ _ ↦ norm_nonneg _
  have hhigh : |∫ t in η..T, (horizontalPairing F q t).re| ≤ K / η * ∫ x in c..c + η, ∫ t in η..U,
      ‖F (x + t * I)‖ := by
    rw [← Real.norm_eq_abs]
    calc _ ≤ ∫ t in η..T, K / η * S t := by
          refine intervalIntegral.norm_integral_le_of_norm_le hηT (.of_forall fun t ht ↦ ?_)
            ((hR2.const_mul (K / η)).intervalIntegrable _ _)
          have h1 := (abs_re_le_norm _).trans
            (norm_horizontalPairing_le hF hcd h.deriv_eq_zero h.abs_deriv_le (hη.trans ht.1))
          simpa only [S, max_eq_left ht.1.le, Real.norm_eq_abs] using h1
      _ ≤ ∫ t in η..U, K / η * S t :=
          intervalIntegral.integral_mono_interval le_rfl hηT hTU
            (.of_forall fun t ↦ mul_nonneg (by positivity) (hS0 t))
            ((hR2.const_mul (K / η)).intervalIntegrable _ _)
      _ = _ := by
          rw [intervalIntegral.integral_const_mul, ← hR3]
          congr 1
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [uIcc_of_le (hηT.trans hTU)] at ht
          simp only [S, max_eq_left ht.1]
  have hR0 : 0 ≤ ∫ x in c..c + η, ∫ t in η..U, ‖F (x + t * I)‖ :=
    intervalIntegral.integral_nonneg hcd fun _ _ ↦
      intervalIntegral.integral_nonneg (hηT.trans hTU) fun _ _ ↦ norm_nonneg _
  have hmF : Continuous fun x : ℝ ↦ (resolventTransform μ (x + η * I)).im + ‖F (x + η * I)‖ :=
    hm.add hFη
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint hy hyη) (hint hη hηT), endError,
    intervalIntegral.integral_add (hmF.intervalIntegrable _ _)
      ((hR1.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_add (hm.intervalIntegrable _ _) (hFη.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  have h1 : K / η * (∫ x in c..c + η, ∫ t in η..U, ‖F (x + t * I)‖) ≤
      2 * K * (η⁻¹ * ∫ x in c..c + η, ∫ t in η..U, ‖F (x + t * I)‖) := by
    rw [div_eq_mul_inv, mul_assoc, mul_assoc 2 K]
    linarith [mul_nonneg hK (mul_nonneg (inv_pos.2 hη).le hR0)]
  refine (abs_add_le _ _).trans ?_
  linarith

/-! ## Cutoff comparison -/

/-- Comparison of the integrals of a smooth cutoff, at one height `T`. -/
@[blueprint "lem:cutoff-comparison"
  (title := /-- Comparison for a smooth cutoff -/)
  (statement := /-- Let $F=m_\mu-m_\nu$ and let $p_1,p_2$ be steps of widths $\eta_1,\eta_2>0$ at $c_1,c_2$ as in \cref{def:smooth-step}, with $c_1+\eta_1\le c_2$. Put $f=p_1-p_2$. If $\eta_1,\eta_2\le T\le U$, then $\pi|\int f\,d\mu-\int f\,d\nu|\le\int_{c_1}^{c_2+\eta_2}|F(x+iT)|\,dx+2K(\mathcal E_1+\mathcal E_2)$, where $\mathcal E_j$ is the error from \cref{def:end-error} on $[c_j,c_j+\eta_j]$ at height $\eta_j$. -/)
  (proof := /-- By \cref{lem:pairing-inversion}, $\operatorname{Im}G_f(y)\to\pi(\int f\,d\mu-\int f\,d\nu)$ as $y\to0^+$, with $G_f$ as in \cref{def:horizontal-pairing}. By \cref{lem:pairing-derivative}, $\operatorname{Im}G_f(y)=\operatorname{Im}G_f(T)+\int_y^T\operatorname{Re}(G_{p_1'}-G_{p_2'})$. Bound the first term by \cref{lem:pairing-bound,lem:step-difference} and the integral by \cref{lem:edge}. The remaining terms $y\operatorname{Re}G_{p_j'}(y)$ vanish as $y\to0^+$ by \cref{lem:pairing-boundary-term}. Regularity comes from \cref{lem:pairing-continuous,lem:pairing-integrable,lem:difference-holomorphic,lem:smooth-step-continuous}. -/)
  (latexEnv := "lemma")]
private theorem abs_integral_sub_le {K c₁ c₂ η₁ η₂ T U : ℝ} (hK : 0 ≤ K) (hη₁ : 0 < η₁)
    (hη₂ : 0 < η₂) (hc : c₁ + η₁ ≤ c₂) (hT₁ : η₁ ≤ T) (hT₂ : η₂ ≤ T) (hTU : T ≤ U)
    {p₁ q₁ q₁' p₂ q₂ q₂' : ℝ → ℝ} (h₁ : IsSmoothStep K c₁ η₁ p₁ q₁ q₁')
    (h₂ : IsSmoothStep K c₂ η₂ p₂ q₂ q₂')
    {F : ℂ → ℂ} (hFdef : F = fun z ↦ resolventTransform μ z - resolventTransform ν z) :
    π * |(∫ x, (p₁ x - p₂ x) ∂μ) - ∫ x, (p₁ x - p₂ x) ∂ν| ≤
      (∫ x in c₁..c₂ + η₂, ‖F (x + T * I)‖) +
        2 * K * (endError μ F c₁ (c₁ + η₁) η₁ U + endError μ F c₂ (c₂ + η₂) η₂ U) := by
  have hF : DifferentiableOn ℂ F {z | 0 < z.im} :=
    hFdef ▸ differentiableOn_sub_resolventTransform
  obtain ⟨hfc, hf01, -, hf0⟩ := h₁.sub h₂ hη₁ hη₂ hc
  let f : ℝ → ℝ := fun x ↦ p₁ x - p₂ x
  have hsub {y : ℝ} (hy : 0 < y) : horizontalPairing F (fun x ↦ q₁ x - q₂ x) y =
      horizontalPairing F q₁ y - horizontalPairing F q₂ y := by
    simp only [horizontalPairing]
    rw [← integral_sub
      (integrable_mul_horizontal hF.continuousOn h₁.continuous_deriv h₁.deriv_eq_zero hy)
      (integrable_mul_horizontal hF.continuousOn h₂.continuous_deriv h₂.deriv_eq_zero hy)]
    exact integral_congr_ae (.of_forall fun x ↦ by push_cast; ring)
  have hlim : Tendsto (fun y ↦ |(horizontalPairing F f y).im|) (𝓝[>] 0)
      (𝓝 (π * |(∫ x, f x ∂μ) - ∫ x, f x ∂ν|)) := by
    have h := (tendsto_im_pairing (μ := μ) (ν := ν) hfc hf0).abs
    rwa [abs_mul, abs_of_pos Real.pi_pos, ← hFdef] at h
  have hzero := ((tendsto_mul_re_pairing (μ := μ) (ν := ν) h₁.continuous_deriv
    h₁.deriv_eq_zero).abs.add (tendsto_mul_re_pairing (μ := μ) (ν := ν) h₂.continuous_deriv
    h₂.deriv_eq_zero).abs).const_add ((∫ x in c₁..c₂ + η₂, ‖F (x + T * I)‖) +
      2 * K * (endError μ F c₁ (c₁ + η₁) η₁ U + endError μ F c₂ (c₂ + η₂) η₂ U))
  rw [abs_zero, add_zero, add_zero] at hzero
  refine le_of_tendsto_of_tendsto hlim hzero ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hη₁ hη₂)] with y hy
  have hy₁ : y ≤ η₁ := hy.2.le.trans (min_le_left _ _)
  have hy₂ : y ≤ η₂ := hy.2.le.trans (min_le_right _ _)
  have hint {p q q' : ℝ → ℝ} {c η : ℝ} (hη : 0 < η) (h : IsSmoothStep K c η p q q') :
      IntervalIntegrable (fun t ↦ (horizontalPairing F q t).re) volume y T :=
    (Complex.continuous_re.comp_continuousOn ((continuousOn_horizontalPairing hF.continuousOn
      (by linarith) h.continuous_deriv h.deriv_eq_zero).mono fun t ht ↦ by
        rw [uIcc_of_le (hy₁.trans hT₁)] at ht
        exact hy.1.trans_le ht.1)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ -(horizontalPairing F f t).im)
    (f' := fun t ↦ (horizontalPairing F q₁ t).re - (horizontalPairing F q₂ t).re) (fun t ht ↦ by
      rw [uIcc_of_le (hy₁.trans hT₁)] at ht
      have ht0 : 0 < t := hy.1.trans_le ht.1
      have h3 := hasDerivAt_horizontalPairing hF
        (fun x ↦ (h₁.hasDerivAt x).sub (h₂.hasDerivAt x))
        (h₁.continuous_deriv.sub h₂.continuous_deriv) hf0 ht0
      rw [hsub ht0] at h3
      have h4 := ((imCLM.hasFDerivAt (x := horizontalPairing F f t)).comp_hasDerivAt t h3).neg
      simpa using! h4) ((hint hη₁ h₁).sub (hint hη₂ h₂))
  rw [intervalIntegral.integral_sub (hint hη₁ h₁) (hint hη₂ h₂)] at hftc
  have hB₁ := abs_integral_re_pairing_full_le (μ := μ) (ν := ν) hK hη₁ h₁ hFdef hy.1 hy₁ hT₁ hTU
  have hB₂ := abs_integral_re_pairing_full_le (μ := μ) (ν := ν) hK hη₂ h₂ hFdef hy.1 hy₂ hT₂ hTU
  have hB₃ := (abs_im_le_norm _).trans (norm_horizontalPairing_le hF.continuousOn (by linarith) hf0
    (fun x ↦ abs_le.2 ⟨by linarith [(hf01 x).1], (hf01 x).2⟩) (hη₁.trans_le hT₁))
  rw [one_mul] at hB₃
  rw [show (horizontalPairing F f y).im = (horizontalPairing F f T).im +
    ((∫ t in y..T, (horizontalPairing F q₁ t).re) - ∫ t in y..T, (horizontalPairing F q₂ t).re) by
    linarith]
  refine (abs_add_le _ _).trans ((add_le_add_right (abs_sub _ _) _).trans ?_)
  subst hFdef
  linarith

/-- Comparison of the integrals of a smooth cutoff, averaged over the height. -/
@[blueprint "lem:cutoff-comparison-average"
  (title := /-- Averaged comparison for a smooth cutoff -/)
  (statement := /-- In the setting of \cref{lem:cutoff-comparison} with steps as in \cref{def:smooth-step}, let $\eta_1,\eta_2\le\varepsilon$ and $U=2\varepsilon$. Then $\pi|\int f\,d\mu-\int f\,d\nu|\le\frac1\varepsilon\int_{c_1}^{c_2+\eta_2}\int_\varepsilon^{2\varepsilon}|F(x+iy)|\,dy\,dx+2K(\mathcal E_1+\mathcal E_2)$, with $\mathcal E_j$ from \cref{def:end-error}. -/)
  (proof := /-- Average \cref{lem:cutoff-comparison} over $T\in[\varepsilon,2\varepsilon]$ and exchange the integrals with \cref{lem:rectangle-integral,lem:difference-holomorphic}. -/)
  (latexEnv := "lemma")]
private theorem abs_integral_sub_le_average {K c₁ c₂ η₁ η₂ ε : ℝ} (hK : 0 ≤ K) (hη₁ : 0 < η₁)
    (hη₂ : 0 < η₂) (hc : c₁ + η₁ ≤ c₂) (hε₁ : η₁ ≤ ε) (hε₂ : η₂ ≤ ε)
    {p₁ q₁ q₁' p₂ q₂ q₂' : ℝ → ℝ} (h₁ : IsSmoothStep K c₁ η₁ p₁ q₁ q₁')
    (h₂ : IsSmoothStep K c₂ η₂ p₂ q₂ q₂')
    {F : ℂ → ℂ} (hFdef : F = fun z ↦ resolventTransform μ z - resolventTransform ν z) :
    π * |(∫ x, (p₁ x - p₂ x) ∂μ) - ∫ x, (p₁ x - p₂ x) ∂ν| ≤
      ε⁻¹ * (∫ x in c₁..c₂ + η₂, ∫ y in ε..2 * ε, ‖F (x + y * I)‖) +
        2 * K * (endError μ F c₁ (c₁ + η₁) η₁ (2 * ε) +
          endError μ F c₂ (c₂ + η₂) η₂ (2 * ε)) := by
  have hε : 0 < ε := hη₁.trans_le hε₁
  have hF : ContinuousOn F {z | 0 < z.im} :=
    hFdef ▸ differentiableOn_sub_resolventTransform.continuousOn
  obtain ⟨-, hR2, hR3⟩ := integral_norm_rectangle hF hε (by linarith : ε ≤ 2 * ε) c₁ (c₂ + η₂)
  set A := π * |(∫ x, (p₁ x - p₂ x) ∂μ) - ∫ x, (p₁ x - p₂ x) ∂ν|
  set R := 2 * K * (endError μ F c₁ (c₁ + η₁) η₁ (2 * ε) + endError μ F c₂ (c₂ + η₂) η₂ (2 * ε))
  have h1 : ∫ _ in ε..2 * ε, (A - R) ≤
      ∫ y in ε..2 * ε, ∫ x in c₁..c₂ + η₂, ‖F (x + (max y ε : ℝ) * I)‖ := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hR2.intervalIntegrable _ _) fun T hT ↦ ?_
    rw [max_eq_left hT.1]
    exact sub_le_iff_le_add.2 (abs_integral_sub_le hK hη₁ hη₂ hc (hε₁.trans hT.1)
      (hε₂.trans hT.1) hT.2 h₁ h₂ hFdef)
  rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * ε - ε = ε by ring,
    intervalIntegral.integral_congr (g := fun y ↦ ∫ x in c₁..c₂ + η₂, ‖F (x + y * I)‖)
      fun y hy ↦ by
        rw [uIcc_of_le (by linarith)] at hy
        simp only [max_eq_left hy.1], hR3] at h1
  rw [← sub_le_iff_le_add, le_inv_mul_iff₀ hε]
  exact h1

/-! ## Interval masses -/

/-- The mass of a short interval is bounded by an integral at the height of its length. -/
@[blueprint "lem:buffer-mass"
  (title := /-- Mass of a short interval -/)
  (statement := /-- Let $\mu$ be a finite measure on $\mathbb R$, $\eta>0$ and $d=c+\eta$. Then $\mu([c,d])\le2\int_c^d\operatorname{Im}m_\mu(x+i\eta)\,dx$. -/)
  (proof := /-- For $x\in[c,d]$ we have $[c,d]\subset[x-\eta,x+\eta]$, so $\mu([c,d])\le2\eta\operatorname{Im}m_\mu(x+i\eta)$ by \cref{prop:stieltjes-mass-interval}. Integrate over $x\in[c,d]$. The integrand is continuous by \cref{lem:stieltjes-im-continuous-horizontal}. -/)
  (latexEnv := "lemma")]
private theorem measureReal_Icc_le_integral_im {η : ℝ} (hη : 0 < η) (hd : d = c + η) :
    μ.real (Icc c d) ≤ 2 * ∫ x in c..d, (resolventTransform μ (x + η * I)).im := by
  have hcd : c ≤ d := by linarith
  have hc : Continuous fun x : ℝ ↦ 2 * η * (resolventTransform μ (x + η * I)).im :=
    continuous_const.mul (continuous_im_resolventTransform_horizontal hη.ne')
  have h1 : ∫ _ in c..d, μ.real (Icc c d) ≤
      ∫ x in c..d, 2 * η * (resolventTransform μ (x + η * I)).im := by
    refine intervalIntegral.integral_mono_on hcd intervalIntegrable_const
      (hc.intervalIntegrable _ _) fun x hx ↦ ?_
    refine (measureReal_mono ?_).trans (measureReal_closedBall_le_mul_im_resolventTransform x hη)
    rw [Real.closedBall_eq_Icc]
    exact Icc_subset_Icc (by linarith [hx.2]) (by linarith [hx.1])
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
    show d - c = η by linarith, mul_comm 2 η, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 hη

/-- The mass at one end is controlled by the error at that end. -/
@[blueprint "lem:end-mass"
  (title := /-- Mass at one end -/)
  (statement := /-- Let $F$ be continuous on the upper half-plane, $0<\eta\le U$, $d=c+\eta$, and let $\rho$ be a finite measure with $\operatorname{Im}m_\rho(x+i\eta)\le\operatorname{Im}m_\mu(x+i\eta)+|F(x+i\eta)|$ for all $x$. Then $\rho([c,d])\le2\mathcal E$ with $\mathcal E$ from \cref{def:end-error}. -/)
  (proof := /-- Combine \cref{lem:buffer-mass} with the assumption. The last term of $\mathcal E$ is non-negative; integrability is \cref{lem:rectangle-integral,lem:stieltjes-im-continuous-horizontal}. -/)
  (latexEnv := "lemma")]
private theorem measureReal_Icc_le_endError {ρ : Measure ℝ} [IsFiniteMeasure ρ] {F : ℂ → ℂ}
    (hF : ContinuousOn F {z | 0 < z.im}) {η U : ℝ} (hη : 0 < η) (hU : η ≤ U) (hd : d = c + η)
    (h : ∀ x : ℝ, (resolventTransform ρ (x + η * I)).im ≤
      (resolventTransform μ (x + η * I)).im + ‖F (x + η * I)‖) :
    ρ.real (Icc c d) ≤ 2 * endError μ F c d η U := by
  have hm (ρ : Measure ℝ) [IsFiniteMeasure ρ] :
      Continuous fun x : ℝ ↦ (resolventTransform ρ (x + η * I)).im :=
    continuous_im_resolventTransform_horizontal hη.ne'
  have hFη : Continuous fun x : ℝ ↦ ‖F (x + η * I)‖ :=
    (hF.comp_continuous (by fun_prop) fun x ↦ by simpa using hη).norm
  refine (measureReal_Icc_le_integral_im hη hd).trans ?_
  gcongr
  refine intervalIntegral.integral_mono_on (by linarith) ((hm ρ).intervalIntegrable _ _)
    ((((hm μ).add hFη).add
      ((integral_norm_rectangle hF hη hU c d).1.const_mul _)).intervalIntegrable _ _)
    fun x _ ↦ (h x).trans (le_add_of_nonneg_right ?_)
  exact mul_nonneg (inv_pos.2 hη).le
    (intervalIntegral.integral_nonneg hU fun _ _ ↦ norm_nonneg _)

/-- The integral of a cutoff compared with the mass of an interval. -/
@[blueprint "lem:cutoff-mass"
  (title := /-- Cutoffs and masses -/)
  (statement := /-- Let $\rho$ be a finite measure on $\mathbb R$, $c\le a\le b\le d$, and let $f\colon\mathbb R\to[0,1]$ be continuous with $f=1$ on $[a,b]$ and $f=0$ outside $[c,d]$. Then $\rho([a,b])\le\int f\,d\rho\le\rho([a,b])+\rho([c,a])+\rho([b,d])$. -/)
  (proof := /-- Compare $f$ with the indicators of $[a,b]$ and $[c,d]=[c,a]\cup[a,b]\cup[b,d]$. -/)
  (latexEnv := "lemma")]
private theorem integral_cutoff_mem_Icc {ρ : Measure ℝ} [IsFiniteMeasure ρ] {a b : ℝ}
    {f : ℝ → ℝ} (hf : Continuous f) (h01 : ∀ x, f x ∈ Icc 0 1) (h1 : ∀ x ∈ Icc a b, f x = 1)
    (h0 : ∀ x ∉ Icc c d, f x = 0) :
    ∫ x, f x ∂ρ ∈ Icc (ρ.real (Icc a b))
      (ρ.real (Icc a b) + ρ.real (Icc c a) + ρ.real (Icc b d)) := by
  have hi : Integrable f ρ := .of_bound hf.aestronglyMeasurable 1 (.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (h01 x).1]
    exact (h01 x).2)
  constructor
  · rw [← integral_indicator_one measurableSet_Icc]
    refine integral_mono ((integrable_const 1).indicator measurableSet_Icc) hi fun x ↦ ?_
    by_cases hx : x ∈ Icc a b
    · simp [hx, h1 x hx]
    · simpa [hx] using (h01 x).1
  · calc ∫ x, f x ∂ρ ≤ ρ.real (Icc c d) := by
          rw [← integral_indicator_one measurableSet_Icc]
          refine integral_mono hi ((integrable_const 1).indicator measurableSet_Icc) fun x ↦ ?_
          by_cases hx : x ∈ Icc c d
          · simpa [hx] using (h01 x).2
          · simp [hx, h0 x hx]
      _ ≤ ρ.real (Icc a b ∪ Icc c a ∪ Icc b d) := by
          refine measureReal_mono fun x hx ↦ ?_
          rcases le_total x a with h | h
          · exact .inl (.inr ⟨hx.1, h⟩)
          · rcases le_total x b with h' | h'
            · exact .inl (.inl ⟨h, h'⟩)
            · exact .inr ⟨h', hx.2⟩
      _ ≤ _ := (measureReal_union_le _ _).trans (by gcongr; exact measureReal_union_le _ _)

/-- **Comparison of two measures through their transforms.** There is a universal constant `C` with
the following property. Let `μ` and `ν` be finite measures on `ℝ` with transforms `m` and `n`, let
`a ≤ b`, and let `η₁`, `η₂` be in `(0, ε]`. Then the masses of `[a, b]` under `μ` and `ν` differ by
at most `C` times the sum of

* the integral over `[a - η₁, a]` of `Im m + |m - n|` at height `η₁` and of the average
  `η₁⁻¹ ∫ |m - n|` over heights between `η₁` and `2 ε`,
* the same quantity on `[b, b + η₂]` with `η₂`,
* `ε⁻¹` times the integral of `|m - n|` over `[a - η₁, b + η₂] × [ε, 2 ε]`.

The total masses may differ, and there is no upper bound on `ε`. The case `a = b` compares atoms. -/
@[blueprint "thm:stieltjes-comparison"
  (title := /-- Comparison of two measures on an interval -/)
  (statement := /-- There is a universal constant $C>0$ such that the following holds. Let $\mu,\nu$ be finite measures on $\mathbb R$, $a\le b$, $0<\eta_1,\eta_2\le\varepsilon$ and $D=|m_\mu-m_\nu|$. Then $|\mu([a,b])-\nu([a,b])|\le C(J_1+J_2+J_3)$, where $J_1=\int_{a-\eta_1}^a\bigl(\operatorname{Im}m_\mu(x+i\eta_1)+D(x+i\eta_1)+\frac1{\eta_1}\int_{\eta_1}^{2\varepsilon}D(x+iy)\,dy\bigr)dx$, $J_2$ is the same integral over $[b,b+\eta_2]$ with $\eta_2$ in place of $\eta_1$, and $J_3=\frac1\varepsilon\int_{a-\eta_1}^{b+\eta_2}\int_\varepsilon^{2\varepsilon}D(x+iy)\,dy\,dx$. -/)
  (proof := /-- Let $f$ be the difference of steps as in \cref{def:smooth-step} on $[a-\eta_1,a]$ and $[b,b+\eta_2]$, which exist by \cref{lem:smooth-step}. By \cref{lem:cutoff-comparison-average}, $|\int f\,d\mu-\int f\,d\nu|$ is bounded by $J_3$ and the errors $J_1,J_2$, see \cref{def:end-error}. By \cref{lem:step-difference,lem:cutoff-mass} this differs from $|\mu([a,b])-\nu([a,b])|$ by at most the masses of $[a-\eta_1,a]$ and $[b,b+\eta_2]$ under $\mu$ and $\nu$. Those are bounded by \cref{lem:end-mass}, since $\operatorname{Im}m_\nu\le\operatorname{Im}m_\mu+D$. Holomorphy is \cref{lem:difference-holomorphic}. -/)
  (latexEnv := "theorem")]
theorem exists_abs_measureReal_Icc_sub_le : ∃ C : ℝ, 0 < C ∧
    ∀ (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b ε η₁ η₂ : ℝ}, a ≤ b →
      0 < η₁ → η₁ ≤ ε → 0 < η₂ → η₂ ≤ ε →
      |μ.real (Icc a b) - ν.real (Icc a b)| ≤ C * (
        (∫ x in (a - η₁)..a, ((resolventTransform μ (x + η₁ * I)).im +
          ‖resolventTransform μ (x + η₁ * I) - resolventTransform ν (x + η₁ * I)‖ +
          η₁⁻¹ * ∫ y in η₁..2 * ε,
            ‖resolventTransform μ (x + y * I) - resolventTransform ν (x + y * I)‖)) +
        (∫ x in b..(b + η₂), ((resolventTransform μ (x + η₂ * I)).im +
          ‖resolventTransform μ (x + η₂ * I) - resolventTransform ν (x + η₂ * I)‖ +
          η₂⁻¹ * ∫ y in η₂..2 * ε,
            ‖resolventTransform μ (x + y * I) - resolventTransform ν (x + y * I)‖)) +
        ε⁻¹ * ∫ x in (a - η₁)..(b + η₂), ∫ y in ε..2 * ε,
          ‖resolventTransform μ (x + y * I) - resolventTransform ν (x + y * I)‖) := by
  obtain ⟨K, hK, hstep⟩ := exists_isSmoothStep
  refine ⟨2 * K + 2, by positivity, fun μ ν _ _ a b ε η₁ η₂ hab hη₁ hε₁ hη₂ hε₂ ↦ ?_⟩
  have hε : 0 < ε := hη₁.trans_le hε₁
  obtain ⟨p₁, q₁, q₁', h₁⟩ := hstep (a - η₁) hη₁
  obtain ⟨p₂, q₂, q₂', h₂⟩ := hstep b hη₂
  let F : ℂ → ℂ := fun z ↦ resolventTransform μ z - resolventTransform ν z
  have hF : ContinuousOn F {z | 0 < z.im} := differentiableOn_sub_resolventTransform.continuousOn
  obtain ⟨hfc, hf01, hf1, hf0⟩ := h₁.sub h₂ hη₁ hη₂ (by linarith)
  have hcut := abs_integral_sub_le_average (μ := μ) (ν := ν) (F := F) hK hη₁ hη₂ (by linarith) hε₁
    hε₂ h₁ h₂ rfl
  rw [sub_add_cancel] at hcut hf1
  set E₁ := endError μ F (a - η₁) a η₁ (2 * ε) with hE₁
  set E₂ := endError μ F b (b + η₂) η₂ (2 * ε) with hE₂
  set J := ∫ x in (a - η₁)..(b + η₂), ∫ y in ε..2 * ε, ‖F (x + y * I)‖ with hJ
  -- The masses at the two ends.
  have hν (x η : ℝ) : (resolventTransform ν (x + η * I)).im ≤
      (resolventTransform μ (x + η * I)).im + ‖F (x + η * I)‖ := by
    have h := (abs_le.1 (abs_im_le_norm (F (x + η * I)))).1
    simp only [F, sub_im] at h ⊢
    linarith
  have hμ (x η : ℝ) : (resolventTransform μ (x + η * I)).im ≤
      (resolventTransform μ (x + η * I)).im + ‖F (x + η * I)‖ :=
    le_add_of_nonneg_right (norm_nonneg _)
  have hμ₁ : μ.real (Icc (a - η₁) a) ≤ 2 * E₁ :=
    measureReal_Icc_le_endError hF hη₁ (by linarith) (by ring) (hμ · η₁)
  have hμ₂ : μ.real (Icc b (b + η₂)) ≤ 2 * E₂ :=
    measureReal_Icc_le_endError hF hη₂ (by linarith) rfl (hμ · η₂)
  have hν₁ : ν.real (Icc (a - η₁) a) ≤ 2 * E₁ :=
    measureReal_Icc_le_endError hF hη₁ (by linarith) (by ring) (hν · η₁)
  have hν₂ : ν.real (Icc b (b + η₂)) ≤ 2 * E₂ :=
    measureReal_Icc_le_endError hF hη₂ (by linarith) rfl (hν · η₂)
  have hfμ := integral_cutoff_mem_Icc (ρ := μ) hfc hf01 hf1 hf0
  have hfν := integral_cutoff_mem_Icc (ρ := ν) hfc hf01 hf1 hf0
  have hJ0 : 0 ≤ ε⁻¹ * J := mul_nonneg (inv_pos.2 hε).le
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _)
  have hD : |(∫ x, (p₁ x - p₂ x) ∂μ) - ∫ x, (p₁ x - p₂ x) ∂ν| ≤
      ε⁻¹ * J + 2 * K * (E₁ + E₂) :=
    (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi])).trans hcut
  have h3 : 0 ≤ K * (ε⁻¹ * J) := mul_nonneg hK hJ0
  obtain ⟨hlo, hhi⟩ := abs_le.1 hD
  change |μ.real (Icc a b) - ν.real (Icc a b)| ≤ (2 * K + 2) * (E₁ + E₂ + ε⁻¹ * J)
  rw [abs_le]
  constructor <;> linarith [hfμ.1, hfμ.2, hfν.1, hfν.2]

/-- **Comparison from a local law.** There is a universal constant `C` with the following property.
Let `a ≤ b` and `0 < η ≤ ε`. If `Im m ≤ M` at height `η` and `|m - n| ≤ δ / y` at all heights `y`
between `η` and `2 ε`, both above `[a - η, b + η]`, then the masses of `[a, b]` differ by at most
`C (M η + δ (1 + log (2 ε / η)) + δ (b - a + 2 η) / ε)`. -/
@[blueprint "cor:stieltjes-comparison-local"
  (title := /-- Comparison from a local law -/)
  (statement := /-- There is a universal constant $C>0$ such that the following holds. Let $\mu,\nu$ be finite measures on $\mathbb R$, $a\le b$, $0<\eta\le\varepsilon$ and $M,\delta\ge0$. Suppose that $\operatorname{Im}m_\mu(x+i\eta)\le M$ and $|m_\mu(x+iy)-m_\nu(x+iy)|\le\delta/y$ for all $x\in[a-\eta,b+\eta]$ and $y\in[\eta,2\varepsilon]$. Then $|\mu([a,b])-\nu([a,b])|\le C\bigl(M\eta+\delta(1+\log\frac{2\varepsilon}\eta)+\delta\,\frac{b-a+2\eta}\varepsilon\bigr)$. -/)
  (proof := /-- Insert the bounds in \cref{thm:stieltjes-comparison} with $\eta_1=\eta_2=\eta$ and use $\int_s^{2\varepsilon}\frac{dy}y=\log\frac{2\varepsilon}s$. Here $\operatorname{Im}m_\mu\ge0$ by \cref{lem:stieltjes-im-nonneg}. -/)
  (latexEnv := "corollary")]
theorem exists_abs_measureReal_Icc_sub_le_of_le_div : ∃ C : ℝ, 0 < C ∧
    ∀ (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {a b ε η M δ : ℝ}, a ≤ b →
      0 < η → η ≤ ε → 0 ≤ M → 0 ≤ δ →
      (∀ x ∈ Icc (a - η) (b + η), (resolventTransform μ (x + η * I)).im ≤ M) →
      (∀ x ∈ Icc (a - η) (b + η), ∀ y ∈ Icc η (2 * ε),
        ‖resolventTransform μ (x + y * I) - resolventTransform ν (x + y * I)‖ ≤ δ / y) →
      |μ.real (Icc a b) - ν.real (Icc a b)| ≤
        C * (M * η + δ * (1 + Real.log (2 * ε / η)) + δ * (b - a + 2 * η) / ε) := by
  obtain ⟨C, hC, h⟩ := exists_abs_measureReal_Icc_sub_le
  refine ⟨2 * C, by positivity, fun μ ν _ _ a b ε η M δ hab hη hηε hM hδ hm hD ↦ ?_⟩
  have hε : 0 < ε := hη.trans_le hηε
  have inner {s x : ℝ} (hs : η ≤ s) (hsε : s ≤ 2 * ε) (hx : x ∈ Icc (a - η) (b + η)) :
      ‖∫ y in s..2 * ε, ‖resolventTransform μ (x + y * I) - resolventTransform ν (x + y * I)‖‖ ≤
        δ * Real.log (2 * ε / s) := by
    have hs0 := hη.trans_le hs
    calc _ ≤ ∫ y in s..2 * ε, δ * y⁻¹ := by
          refine intervalIntegral.norm_integral_le_of_norm_le hsε (.of_forall fun y hy ↦ ?_) ?_
          · rw [norm_norm]; exact hD x hx y ⟨hs.trans hy.1.le, hy.2⟩
          · exact (intervalIntegral.intervalIntegrable_inv (fun y hy ↦ by
              rw [uIcc_of_le hsε] at hy; exact (hs0.trans_le hy.1).ne') continuousOn_id).const_mul _
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hs0 (by linarith)]
  have hlog : 0 ≤ Real.log (2 * ε / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  have edge {c d : ℝ} (hcd : d = c + η) (hc : a - η ≤ c) (hd : d ≤ b + η) :
      (∫ x in c..d, ((resolventTransform μ (x + η * I)).im +
        ‖resolventTransform μ (x + η * I) - resolventTransform ν (x + η * I)‖ +
        η⁻¹ * ∫ y in η..2 * ε,
          ‖resolventTransform μ (x + y * I) - resolventTransform ν (x + y * I)‖)) ≤
      M * η + δ * (1 + Real.log (2 * ε / η)) := by
    refine (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const
      (C := M + δ / η + η⁻¹ * (δ * Real.log (2 * ε / η))) fun x hx ↦ ?_).trans_eq ?_)
    · rw [uIoc_of_le (by linarith)] at hx
      have hx' : x ∈ Icc (a - η) (b + η) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine (norm_add₃_le).trans (add_le_add_three ?_ ?_ ?_)
      · rw [Real.norm_of_nonneg (im_resolventTransform_nonneg (by simpa using hη.le))]
        exact hm x hx'
      · rw [norm_norm]; exact hD x hx' η ⟨le_rfl, by linarith⟩
      · rw [norm_mul, Real.norm_of_nonneg (inv_pos.2 hη).le]
        gcongr
        exact inner le_rfl (by linarith) hx'
    · rw [hcd, add_sub_cancel_left, abs_of_pos hη]; field_simp; ring
  have mid : (∫ x in (a - η)..(b + η), ∫ y in ε..2 * ε,
      ‖resolventTransform μ (x + y * I) - resolventTransform ν (x + y * I)‖) ≤
      δ * (b - a + 2 * η) := by
    refine (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const
      (C := δ) fun x hx ↦ ?_).trans_eq ?_)
    · rw [uIoc_of_le (by linarith)] at hx
      refine (inner hηε (by linarith) ⟨hx.1.le, hx.2⟩).trans (mul_le_of_le_one_right hδ ?_)
      rw [mul_div_cancel_right₀ _ hε.ne']
      linarith [Real.log_two_lt_d9]
    · rw [abs_of_nonneg (by linarith)]; ring
  have e1 := edge (c := a - η) (d := a) (by ring) le_rfl (by linarith)
  have e2 := edge (c := b) (d := b + η) rfl (by linarith) le_rfl
  refine (h μ ν hab hη hηε hη hηε).trans ?_
  have e3 : ε⁻¹ * (∫ x in (a - η)..(b + η), ∫ y in ε..2 * ε,
      ‖resolventTransform μ (x + y * I) - resolventTransform ν (x + y * I)‖) ≤
      δ * (b - a + 2 * η) / ε := by
    rw [div_eq_inv_mul]; gcongr
  have h0 : 0 ≤ δ * (b - a + 2 * η) / ε := div_nonneg (mul_nonneg hδ (by linarith)) hε.le
  calc _ ≤ C * ((M * η + δ * (1 + Real.log (2 * ε / η))) + (M * η + δ * (1 + Real.log (2 * ε / η)))
        + δ * (b - a + 2 * η) / ε) := by gcongr
    _ ≤ _ := by nlinarith

end MeasureTheory

end

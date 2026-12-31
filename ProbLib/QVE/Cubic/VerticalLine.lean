/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Cubic.ErrorScale
public import ProbLib.QVE.Cubic.Regularity

import Architect
import ProbLib.Analysis.Stieltjes.Basic
import ProbLib.QVE.Cubic.Stability

/-!
# The solution along vertical lines

Suppose the solution is bounded above a set of energies. In a bounded disc the average
imaginary part increases up to a constant on each such vertical line, including its real
endpoint. We compare heights by treating a vertical shift as an error in the equation.
When the upper value is small, continuity and the cubic equation exclude a band of values
of the projected difference. The comparison also controls the linear and critical scales.

## Main definitions

* `QVE.averageIm`: the number `v(z)`.
* `QVE.linearScale`, `QVE.criticalScale`: the numbers `A(z)` and `ω(z)`.

## Main statements

* `QVE.exists_forall_averageIm_le`: `v` is increasing on vertical lines up to a constant.
* `QVE.exists_forall_scales_le`: the same for `A`, `ω` and `A / ω`.
* `QVE.averageIm_div_im_le`: `v(z) / Im z` is decreasing on vertical lines.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Proposition 4.3

## Tags

quadratic vector equation, cubic equation, density of states
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal NNReal Topology

namespace QVE

universe u

section Def

variable {X : Type*} [MeasurableSpace X]

/-- The average of the imaginary part of the extended solution at `z`. In the upper half-plane it is `π`
times the Poisson extension of the density of states. -/
@[blueprint "def:qve-average-im"
  (title := /-- The average of the imaginary part -/)
  (statement := /-- Let $\hat m(z)$ be the extended solution, \cref{def:qve-extended-solution}, for the kernel of a real function $S$ and $a\colon X\to\mathbb R$. Put $v(z)=\int\operatorname{Im}\hat m(z)\,d\pi$. -/)]
def averageIm (π : Measure X) [SFinite π] (S : X → X → ℝ) (a : X → ℝ) (z : ℂ) : ℝ :=
  ∫ x, (extendedSolution (profileKernel π S) a z x).im ∂π

/-- The size `Im z / v + v (v + |σ|)` of the linear coefficient of the cubic equation at `z`. If
`v(z) = 0`, the first term is `0`; in the upper half-plane `v` is positive. -/
@[blueprint "def:qve-linear-scale"
  (title := /-- The linear scale -/)
  (statement := /-- With $v(z)$ from \cref{def:qve-average-im} and $\sigma(z)$ from \cref{def:shape-sigma} let $A(z)=\frac{\operatorname{Im}z}{v}+v(v+|\sigma|)$, the number of \cref{def:cubic-error-linear-size}. -/)]
def linearScale (π : Measure X) [SFinite π] (S : X → X → ℝ) (a : X → ℝ) (z : ℂ) : ℝ :=
  CubicEquation.linearSize (z.im / averageIm π S a z) (averageIm π S a z) |shapeSigma π S a z|

/-- The critical size `√(Im z / v) + v + |σ|` of the cubic equation at `z`. If `v(z) = 0`, the first term
is `0`; in the upper half-plane `v` is positive. -/
@[blueprint "def:qve-critical-scale"
  (title := /-- The critical scale -/)
  (statement := /-- With $v(z)$ from \cref{def:qve-average-im} and $\sigma(z)$ from \cref{def:shape-sigma} let $\omega(z)=\sqrt{\operatorname{Im}z/v}+v+|\sigma|$, the number of \cref{def:cubic-error-critical-size}. -/)]
def criticalScale (π : Measure X) [SFinite π] (S : X → X → ℝ) (a : X → ℝ) (z : ℂ) : ℝ :=
  CubicEquation.criticalSize (z.im / averageIm π S a z) (averageIm π S a z) |shapeSigma π S a z|

end Def

variable {X : Type*} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
  {S : X → X → ℝ} {M : ℝ≥0} {a : X → ℝ} {A Φ : ℝ} {ρ : ℝ≥0∞} {L : ℕ} {z w : ℂ}

/-- The ratio `v(z) / Im z` decreases on vertical lines. -/
@[blueprint "lem:qve-average-im-div"
  (title := /-- The average of the imaginary part divided by the height -/)
  (statement := /-- Let $S$ be a profile, \cref{def:qve-profile}, and $a$ measurable. If $\operatorname{Re}z=\operatorname{Re}w$ and $0<\operatorname{Im}z\le\operatorname{Im}w$, then $\frac{v(w)}{\operatorname{Im}w}\le\frac{v(z)}{\operatorname{Im}z}$, \cref{def:qve-average-im}. -/)
  (proof := /-- $v$ is the imaginary part of the transform of the density of states, \cref{lem:qve-mean-transform}. Use \cref{lem:stieltjes-im-div-antitone}. -/)
  (latexEnv := "lemma")]
theorem averageIm_div_im_le (hS : IsProfile π S M) (ha : Measurable a) (hz : 0 < z.im)
    (hre : z.re = w.re) (him : z.im ≤ w.im) :
    averageIm π S a w / w.im ≤ averageIm π S a z / z.im := by
  have := hS.isFiniteKernel
  have e {z : ℂ} (hz : 0 < z.im) : averageIm π S a z =
      (resolventTransform (densityOfStates (profileKernel π S) a π) (z.re + z.im * I)).im := by
    rw [re_add_im, im_resolventTransform_densityOfStates ha π hz, averageIm,
      extendedSolution_of_im_pos ha hz]
  rw [e hz, e (hz.trans_le him), hre]
  exact MeasureTheory.antitoneOn_im_resolventTransform_div w.re hz (hz.trans_le him) him

/-- Elementary bounds of the average of the imaginary part on bounded sets. -/
@[blueprint "lem:qve-average-im-bounds"
  (title := /-- Bounds of the average of the imaginary part -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-lines}. All spectral parameters below have real part in $J$. If $\operatorname{Im}z\ge0$ and $|z|\le R$, then $\operatorname{Im}z\le Cv(z)$ and $0\le v(z)\le C$, \cref{def:qve-average-im}. -/)
  (proof := /-- By \cref{thm:qve-extended-solves,prop:saturated-perron-uniform} $|\hat m(z)|\ge c$. Now use \cref{lem:profile-kernel-finite,lem:qve-bounded-im-lower}. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = elementary bounds
theorem exists_forall_im_le_mul_averageIm (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {J : Set ℝ},
      HasBoundedSolutionOn π S a M A ρ L Φ J →
      ∀ z : ℂ, z.re ∈ J → 0 ≤ z.im → ‖z‖ ≤ R →
        z.im ≤ C * averageIm π S a z ∧ 0 ≤ averageIm π S a z ∧ averageIm π S a z ≤ C := by
  obtain ⟨C₁, hC₁, hpf⟩ := exists_forall_isPerronFunction_saturatedPerron.{u} M A Φ R ρ L
  refine ⟨C₁ ^ 2 + |Φ|, by nlinarith [abs_nonneg Φ], ?_⟩
  intro X _ π _ S a J hQ z hj hz hzR
  have := hQ.isProfile.isFiniteKernel
  have hm := isBoundedSolution_extendedSolution hQ hj hz
  have hc := (hpf hQ z hj hz hzR).1
  have hi : Integrable (fun x ↦ (extendedSolution (profileKernel π S) a z x).im) π :=
    (Integrable.of_bound hm.measurable.aestronglyMeasurable Φ (.of_forall hm.norm_le)).im
  have h0 : 0 ≤ averageIm π S a z := integral_nonneg hm.im_nonneg
  refine ⟨?_, h0, ?_⟩
  · have h1 : C₁⁻¹ ^ 2 * z.im ≤ averageIm π S a z := by
      have := integral_mono (μ := π) (integrable_const (C₁⁻¹ ^ 2 * z.im)) hi
        fun x ↦ (hm.sq_mul_le_im (by positivity) hc x).1
      rwa [integral_const, probReal_univ, one_smul] at this
    calc z.im = C₁ ^ 2 * (C₁⁻¹ ^ 2 * z.im) := by field_simp
      _ ≤ C₁ ^ 2 * averageIm π S a z := by gcongr
      _ ≤ _ := by gcongr; linarith [abs_nonneg Φ]
  · have h1 := integral_mono (μ := π) hi (integrable_const Φ)
      fun x ↦ (Complex.im_le_norm _).trans (hm.norm_le x)
    have h2 : averageIm π S a z ≤ Φ := by
      rwa [integral_const, probReal_univ, one_smul] at h1
    nlinarith [le_abs_self Φ, sq_nonneg C₁]

/-- One of three scales `T u`, `T² u`, `T³ u` is in one of the three regimes. -/
@[blueprint "lem:cubic-admissible-scale"
  (title := /-- An admissible scale -/)
  (statement := /-- Let $q,\omega\in\mathbb R$, $u\ge0$, $K\ge1$ and $T\ge K^2$. There is $t\in[Tu,T^3u]$ such that $Kt\le q$, or $Kq\le t$ and $Kt\le\omega$, or $K\omega\le t$. -/)
  (proof := /-- One of $Tu,T^2u,T^3u$ works. If $KTu>q$, then $Kq\le T^2u$. If also $KT^2u>\omega$, then $K\omega\le T^3u$. -/)
  (latexEnv := "lemma")]
private theorem exists_admissible_scale {q w u K T : ℝ} (hu : 0 ≤ u) (hK : 1 ≤ K)
    (hT : K ^ 2 ≤ T) : ∃ t, T * u ≤ t ∧ t ≤ T ^ 3 * u ∧
      (K * t ≤ q ∨ (K * q ≤ t ∧ K * t ≤ w) ∨ K * w ≤ t) := by
  have hT1 : 1 ≤ T := (one_le_pow₀ hK).trans hT
  have h12 : T * u ≤ T ^ 2 * u := by gcongr; exact le_self_pow₀ hT1 two_ne_zero
  have h23 : T ^ 2 * u ≤ T ^ 3 * u := by gcongr; norm_num
  by_cases h1 : K * (T * u) ≤ q
  · exact ⟨_, le_rfl, h12.trans h23, .inl h1⟩
  by_cases h2 : K * (T ^ 2 * u) ≤ w
  · refine ⟨_, h12, h23, .inr (.inl ⟨?_, h2⟩)⟩
    calc K * q ≤ K * (K * (T * u)) := by gcongr; exact (not_le.1 h1).le
      _ = K ^ 2 * (T * u) := by ring
      _ ≤ T * (T * u) := by gcongr
      _ = _ := by ring
  · refine ⟨_, h12.trans h23, le_rfl, .inr (.inr ?_)⟩
    calc K * w ≤ K * (K * (T ^ 2 * u)) := by gcongr; exact (not_le.1 h2).le
      _ = K ^ 2 * (T ^ 2 * u) := by ring
      _ ≤ T * (T ^ 2 * u) := by gcongr
      _ = _ := by ring

/-- The bad component at `w` depends continuously on the solution along a vertical segment. -/
@[blueprint "lem:qve-bad-component-vertical-continuous"
  (title := /-- Continuity of the bad component along a vertical segment -/)
  (statement := /-- Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-lines}. All spectral parameters below have real part in $J$. Let $f$ be a Perron function with constant $C$, \cref{def:perron-function}, and let $m$ be measurable with $C^{-1}\le |m|\le\Phi$. For $\tau\in J$ the function $s\mapsto\Theta(\hat m(\tau+is)-m)$, \cref{def:qve-bad-component}, is continuous on $[0,\infty)$. -/)
  (proof := /-- Use dominated convergence with \cref{thm:qve-extended-holder,thm:qve-extended-solves,lem:perron-norm-le}. -/)
  (latexEnv := "lemma")]
private theorem continuousOn_badComponent_vertical {J : Set ℝ}
    (hQ : HasBoundedSolutionOn π S a M A ρ L Φ J)
    {k : X → X → ℝ} {f : X → ℝ} {C : ℝ} (hf : IsPerronFunction π k f C) {m : X → ℂ}
    (hm : Measurable m) (hmc : ∀ x, C⁻¹ ≤ ‖m x‖) (hmΦ : ∀ x, ‖m x‖ ≤ Φ) {τ : ℝ}
    (hj : τ ∈ J) :
    ContinuousOn (fun s : ℝ ↦ badComponent π m f
      (extendedSolution (profileKernel π S) a (τ + s * I) - m)) (Ici 0) := by
  obtain ⟨H, hH⟩ := exists_forall_holderOnWith_extendedSolution M A Φ ρ L
  have hC : 0 < C := by linarith [hf.one_le]
  have him (s : ℝ) : ((τ : ℂ) + s * I).im = s := by simp
  have hms {s : ℝ} (hs : 0 ≤ s) := isBoundedSolution_extendedSolution hQ
    (z := τ + s * I) (by simpa using hj) (by rwa [him])
  refine continuousOn_of_dominated (bound := fun _ ↦ C / C⁻¹ * (Φ + Φ)) (fun s hs ↦ ?_)
    (fun s hs ↦ .of_forall fun x ↦ ?_) (integrable_const _) (.of_forall fun x ↦ ?_)
  · exact ((measurable_ofReal.comp (hf.measurable.div hm.norm)).mul
      ((hms hs).measurable.sub hm)).aestronglyMeasurable
  · refine norm_mul_le_of_le ?_ (norm_sub_le_of_le ((hms hs).norm_le x) (hmΦ x))
    rw [norm_real, norm_div, norm_norm, Real.norm_of_nonneg (hf.pos_and_norm_le x).1.le]
    exact div_le_div₀ hC.le (hf.le x) (inv_pos.2 hC) (hmc x)
  · refine continuousOn_const.mul (ContinuousOn.sub ?_ continuousOn_const)
    exact ((hH hQ x).continuousOn (by positivity)).comp (by fun_prop)
      fun s hs ↦ ⟨by simpa using hj, by rw [him]; exact hs⟩

/-- The Hölder estimate controls the whole segment down to height zero. -/
@[blueprint "lem:qve-vertical-holder"
  (title := /-- Variation along a segment -/)
  (statement := /-- If $\hat m$ of \cref{def:qve-extended-solution} is $1/3$-Hölder with constant $H$ above $J$ including the endpoints, its increment from $\tau+is$ to $\tau+i\eta$ is at most $r$ for $\tau\in J$, $0\le s\le\eta\le q$ and $Hq^{1/3}\le r$. -/)
  (proof := /-- The distance is $\eta-s\le q$. -/)
  (latexEnv := "lemma")]
private theorem norm_extendedSolution_vertical_sub_le {κ : Kernel X X} {H : ℝ≥0}
    {J : Set ℝ} {τ : ℝ} (hj : τ ∈ J)
    (hH : ∀ x, HolderOnWith H 3⁻¹ (fun z ↦ extendedSolution κ a z x) {z | z.re ∈ J ∧ 0 ≤ z.im})
    {r q s η : ℝ} (hr : (H : ℝ) * q ^ (3⁻¹ : ℝ) ≤ r) (hs : s ∈ Icc 0 η) (hη : η ≤ q) (x : X) :
    ‖extendedSolution κ a (τ + s * I) x - extendedSolution κ a (τ + η * I) x‖ ≤ r := by
  have him (s : ℝ) : ((τ : ℂ) + s * I).im = s := by simp
  have h1 := (hH x).dist_le (x := τ + s * I) (y := τ + η * I)
    ⟨by simpa using hj, by rw [him]; exact hs.1⟩
    ⟨by simpa using hj, by rw [him]; exact hs.1.trans hs.2⟩
  rw [dist_eq_norm, dist_eq_norm] at h1
  refine h1.trans (le_trans ?_ hr)
  have h2 : ‖(τ + s * I : ℂ) - (τ + η * I)‖ ≤ q := by
    have : (τ + s * I : ℂ) - (τ + η * I) = (s - η : ℝ) * I := by push_cast; ring
    rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) h2 (by positivity)) H.coe_nonneg

/-- Collection of the constants in `QVE.exists_forall_averageIm_le_of_small`. -/
@[blueprint "lem:qve-vertical-constants"
  (title := /-- From projected to average bounds -/)
  (statement := /-- If $C,T,v,t,\alpha\ge0$, $t\le T\alpha$, $\alpha\le C^2v$ and $u\le C\Phi(t+\alpha)$, then $u\le(C\lvert\Phi\rvert(T+1)C^2+1)v$. -/)
  (proof := /-- Bound $t+\alpha$ by $(T+1)C^2v$. -/)
  (latexEnv := "lemma")]
private theorem average_le_of_le {C T t α v u Φ : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T) (hv : 0 ≤ v)
    (ht : t ≤ T * α) (hα : α ≤ C ^ 2 * v) (hu : u ≤ C * Φ * (t + α)) (ht0 : 0 ≤ t) (hα0 : 0 ≤ α) :
    u ≤ (C * |Φ| * ((T + 1) * C ^ 2) + 1) * v := by
  have h1 : t + α ≤ (T + 1) * (C ^ 2 * v) := by
    have : T * α ≤ T * (C ^ 2 * v) := by gcongr
    linarith
  calc u ≤ C * Φ * (t + α) := hu
    _ ≤ C * |Φ| * ((T + 1) * (C ^ 2 * v)) := by
      have : C * Φ ≤ C * |Φ| := by gcongr; exact le_abs_self Φ
      gcongr
    _ ≤ _ := by linarith

/-- A scale in one of the three regimes of the cubic equation, comparable to `α`. -/
@[blueprint "lem:cubic-admissible-regime"
  (title := /-- An admissible scale in terms of the coefficients -/)
  (statement := /-- Let $\beta,s\ge0$, $\alpha>0$, $K\ge1$, $T\ge16K^2$, and let $A=\beta+\alpha(\alpha+s)$, \cref{def:cubic-error-linear-size}, and $B=\alpha+s$. There is $t\in[T\alpha,T^3\alpha]$ such that $KBt\le A$ and $Kt^2\le A$, or $KA\le Bt$ and $Kt\le B$, or $KA\le t^2$ and $KB\le t$. -/)
  (proof := /-- Apply \cref{lem:cubic-admissible-scale} to $q=A/\omega$ and $\omega$, and then \cref{lem:cubic-regime-of-critical}. -/)
  (latexEnv := "lemma")]
private theorem exists_admissible_regime {α β s K T : ℝ} (hβ : 0 ≤ β) (hα : 0 < α) (hs : 0 ≤ s)
    (hK : 1 ≤ K) (hT : (4 * K) ^ 2 ≤ T) : ∃ t, T * α ≤ t ∧ t ≤ T ^ 3 * α ∧
      ((K * ((α + s) * t) ≤ CubicEquation.linearSize β α s ∧
          K * t ^ 2 ≤ CubicEquation.linearSize β α s) ∨
        (K * CubicEquation.linearSize β α s ≤ (α + s) * t ∧ K * t ≤ α + s) ∨
        (K * CubicEquation.linearSize β α s ≤ t ^ 2 ∧ K * (α + s) ≤ t)) := by
  have hω : 0 < CubicEquation.criticalSize β α s := by
    have := Real.sqrt_nonneg β
    simp only [CubicEquation.criticalSize]; linarith
  obtain ⟨t, ht₁, ht₂, h⟩ := exists_admissible_scale
    (q := CubicEquation.linearSize β α s / CubicEquation.criticalSize β α s)
    (w := CubicEquation.criticalSize β α s) hα.le (by linarith : 1 ≤ 4 * K) hT
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  refine ⟨t, ht₁, ht₂, CubicEquation.regime_of_criticalSize (C := 1) hβ hα hs le_rfl hK
    (by rw [one_mul]) (by rw [one_mul]) (by rw [one_mul]) (by rw [one_mul])
    (le_trans (by positivity) ht₁) le_rfl ?_⟩
  rw [one_pow, mul_one]
  refine h.imp (fun h1 ↦ ?_) (Or.imp (fun h1 ↦ ⟨?_, h1.2⟩) id)
  · rwa [le_div_iff₀ hω, mul_assoc] at h1
  · have h2 := h1.1
    rwa [mul_div_assoc', div_le_iff₀ hω] at h2

/-- Near a point of small density there is a value that the bad component does not take for shifted
solutions. -/
@[blueprint "lem:qve-forbidden-value"
  (title := /-- A forbidden value for shifted solutions -/)
  (statement := /-- For $C\ge1$, $c_0>0$ and $\Phi$ there are $\varepsilon,r>0$ and $T\ge1$ with the following property. Consider a cubic expansion with constant $C$ of a function $m$ with $c_0\le|m|\le\Phi$ at a point $z$ with $0<\operatorname{Im}z\le1$, \cref{def:qve-cubic-expansion}, and let $\alpha\le\varepsilon$, \cref{def:qve-cubic-alpha}. There is $t\in(0,T\alpha]$ such that $|\Theta(g-m)|\ne t$ for every solution $g$ at $z$ with a constant error $w$, $|w|\le\operatorname{Im}z$, and $|g-m|\le r$. -/)
  (proof := /-- The error in the cubic equation is at most $F\operatorname{Im}z\le FCA\alpha$, where $A$ is the size of the linear coefficient. Take $t$ from \cref{lem:cubic-admissible-regime}. If its constant $T$ is large, then $At\ge TA\alpha$ dominates the error. Now use \cref{thm:qve-cubic-band} with $\ell=h=t$. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_forbidden_value {C c₀ : ℝ} (Φ : ℝ) (hC : 1 ≤ C) (hc₀ : 0 < c₀) :
    ∃ ε r T : ℝ, 0 < ε ∧ 0 < r ∧ 1 ≤ T ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {z : ℂ} {m : X → ℂ} {f : X → ℝ}
      {b t : X → ℂ} {μ₁ μ₂ μ₃ : ℂ}, IsCubicExpansion π S a z m f b t μ₁ μ₂ μ₃ C →
      (∀ x, c₀ ≤ ‖m x‖) → (∀ x, ‖m x‖ ≤ Φ) → cubicAlpha π m f ≤ ε → 0 < z.im → z.im ≤ 1 →
      ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ T * cubicAlpha π m f ∧ ∀ (g : X → ℂ) (w : ℂ),
        IsPerturbedSolution (profileKernel π S) a z (fun _ ↦ w) g → ‖w‖ ≤ z.im →
        (∀ x, ‖g x - m x‖ ≤ r) → ‖badComponent π m f (g - m)‖ ≠ t₀ := by
  obtain ⟨ε, r, K, hε, hr, hK, hband⟩ := exists_forall_norm_badComponent_notMem_Icc.{u} hC hc₀
  set F := 1 + |Φ| * C + C
  have hF : 0 < F := by positivity
  have hG : 0 < K * F * C := by positivity
  set T := (4 * K) ^ 2 + 2 * (K * F * C) with hTdef
  have hT1 : 1 ≤ T := by nlinarith
  refine ⟨ε, r, T ^ 3, hε, hr, one_le_pow₀ hT1, ?_⟩
  intro X _ π _ S a z m f b t μ₁ μ₂ μ₃ h hm hmΦ hαε hz hz1
  have hα0 := h.cubicAlpha_nonneg
  have hβ := h.beta_nonneg
  have hzα := h.im_le
  have hB0 := h.size_bounds.2.1
  have hβα : 0 < cubicBeta π S m * cubicAlpha π m f :=
    pos_of_mul_pos_right (hz.trans_le hzα) (by linarith)
  have hα : 0 < cubicAlpha π m f :=
    hα0.lt_of_ne fun h0 ↦ by rw [← h0, mul_zero] at hβα; exact hβα.false
  have eA : CubicEquation.linearSize (cubicBeta π S m) (cubicAlpha π m f) |cubicSigma π m f| =
      cubicLinearSize π S m f := by
    simp only [CubicEquation.linearSize, cubicLinearSize]
  obtain ⟨t₀, ht₁, ht₂, hreg⟩ := exists_admissible_regime hβ hα (abs_nonneg (cubicSigma π m f)) hK
    (T := T) (by linarith)
  rw [eA] at hreg
  have hβA : cubicBeta π S m ≤ cubicLinearSize π S m f := by
    rw [← eA]; exact le_add_of_nonneg_right (by positivity)
  have hA0 : 0 < cubicLinearSize π S m f := (pos_of_mul_pos_left hβα hα0).trans_le hβA
  have ht₀ : 0 < t₀ := (by positivity : 0 < T * cubicAlpha π m f).trans_le ht₁
  refine ⟨t₀, ht₀, ht₂, fun g w hg hw hgm heq ↦ ?_⟩
  refine hband h hm hαε hg hz1 (fun _ ↦ hw) hgm ht₀.le hreg ?_ ⟨heq.ge, heq.le⟩
  have hint {φ : X → ℂ} {B : ℝ} (hφ : ∀ x, ‖φ x‖ ≤ B) : ‖∫ x, φ x * w ∂π‖ ≤ B * z.im := by
    have := norm_integral_le_of_norm_le_const (μ := π)
      (.of_forall fun x ↦ norm_mul_le_of_le (hφ x) hw)
    rwa [probReal_univ, mul_one] at this
  have i1 := hint (φ := fun x ↦ ‖m x‖ * b x) (B := |Φ| * C) fun x ↦ norm_mul_le_of_le
    ((norm_real _).trans_le ((norm_norm _).trans_le ((hmΦ x).trans (le_abs_self Φ))))
    (h.norm_b_le x)
  have i2 := hint h.norm_t_le
  have i3 : z.im ^ 2 ≤ z.im := by nlinarith
  have i4 : z.im ≤ C * (cubicLinearSize π S m f * cubicAlpha π m f) :=
    hzα.trans (by gcongr)
  have i5 : 0 < cubicLinearSize π S m f * cubicAlpha π m f := by positivity
  have i6 : 0 ≤ t₀ ^ 3 + cubicQuadraticSize π m f * t₀ ^ 2 := by positivity
  have i7 : K * F * C < T := by nlinarith [sq_nonneg (4 * K)]
  have i8 := mul_le_mul_of_nonneg_left ht₁ hA0.le
  calc _ ≤ K * (F * z.im) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        simp only [F]; linarith
    _ ≤ K * (F * (C * (cubicLinearSize π S m f * cubicAlpha π m f))) := by gcongr
    _ = K * F * C * (cubicLinearSize π S m f * cubicAlpha π m f) := by ring
    _ < T * (cubicLinearSize π S m f * cubicAlpha π m f) := mul_lt_mul_of_pos_right i7 i5
    _ = cubicLinearSize π S m f * (T * cubicAlpha π m f) := by ring
    _ ≤ _ := by linarith

/-- The average of the imaginary part of `g` is bounded by the bad component of `g - m`. -/
@[blueprint "lem:qve-average-im-bad-component"
  (title := /-- The average and the bad component of a difference -/)
  (statement := /-- Let $f$ be a Perron function with constant $C$, \cref{def:perron-function}, on a probability space, let $m,g$ be measurable with $C^{-1}\le|m|\le\Phi$, $|g|\le\Phi$, $\operatorname{Im}g\ge0$. If $|\Theta(g-m)|\le t$, \cref{def:qve-bad-component}, then $\int\operatorname{Im}g\,d\pi\le C\Phi(t+\alpha)$, \cref{def:qve-cubic-alpha}. -/)
  (proof := /-- $\operatorname{Im}\Theta(g)\le t+\alpha$ by linearity and \cref{lem:perron-norm-le}. Now use \cref{lem:bad-component-comparable}. -/)
  (latexEnv := "lemma")]
private theorem IsPerronFunction.integral_im_le {k : X → X → ℝ} {f : X → ℝ} {C : ℝ}
    (hf : IsPerronFunction π k f C) {m g : X → ℂ} (hm : Measurable m) (hmc : ∀ x, C⁻¹ ≤ ‖m x‖)
    (hmΦ : ∀ x, ‖m x‖ ≤ Φ) (hg : Measurable g) (hgΦ : ∀ x, ‖g x‖ ≤ Φ) (hg0 : ∀ x, 0 ≤ (g x).im)
    {t : ℝ} (ht : ‖badComponent π m f (g - m)‖ ≤ t) :
    ∫ x, (g x).im ∂π ≤ C * Φ * (t + cubicAlpha π m f) := by
  have hC : 0 < C := by linarith [hf.one_le]
  have hΦ : 0 ≤ Φ := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
    exact (norm_nonneg _).trans (hmΦ x)
  have hi {g : X → ℂ} (hg : Measurable g) (hgΦ : ∀ x, ‖g x‖ ≤ Φ) :
      Integrable (fun x ↦ ((f x / ‖m x‖ : ℝ) : ℂ) * g x) π := by
    refine .of_bound ((measurable_ofReal.comp (hf.measurable.div hm.norm)).mul
      hg).aestronglyMeasurable (C / C⁻¹ * Φ) (.of_forall fun x ↦ norm_mul_le_of_le ?_ (hgΦ x))
    rw [norm_real, norm_div, norm_norm, Real.norm_of_nonneg (hf.pos_and_norm_le x).1.le]
    exact div_le_div₀ hC.le (hf.le x) (inv_pos.2 hC) (hmc x)
  have e : badComponent π m f g = badComponent π m f (g - m) + badComponent π m f m := by
    rw [badComponent, badComponent, badComponent, ← sub_eq_iff_eq_add, ← integral_sub (hi hg hgΦ)
      (hi hm hmΦ)]
    simp only [Pi.sub_apply, mul_sub]
  refine (hf.im_badComponent_comparable hm hmc hmΦ hg hgΦ hg0).1.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [e, add_im]
  exact add_le_add ((Complex.im_le_norm _).trans ht) le_rfl

/-- A small upper value controls every lower value, including the boundary value. -/
@[blueprint "lem:qve-average-im-vertical-small"
  (title := /-- Vertical monotonicity near a point of small density -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there are $\varepsilon>0$ and $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-lines}. All spectral parameters below have real part in $J$. If $\tau\in J$, $0\le\eta\le\eta'$, $0<\eta'$, $|\tau+i\eta'|\le R$ and $v(\tau+i\eta')\le\varepsilon$, then $v(\tau+i\eta)\le Cv(\tau+i\eta')$, \cref{def:qve-average-im}. -/)
  (proof := /-- Let $w=\tau+i\eta'$. For $0\le s\le\eta'$ the function $\hat m(\tau+is)$ solves the equation at $w$ with the constant error $i(s-\eta')$. Use \cref{thm:qve-extended-solves,lem:qve-shifted-parameter}. By \cref{thm:qve-extended-holder,lem:qve-vertical-holder} $|\hat m(\tau+is)-\hat m(w)|\le H\eta'^{1/3}$, which is small since $\eta'\le Cv(w)\le C\varepsilon$ by \cref{lem:qve-average-im-bounds}. Take the Perron bounds and expansion at $w$ from \cref{prop:saturated-perron-uniform} and \cref{thm:qve-cubic-expansion-boundary,lem:qve-cubic-alpha-nonneg}. By \cref{lem:qve-forbidden-value} there is $t\le T\alpha$ with $|\Theta(\hat m(\tau+is)-\hat m(w))|\ne t$ for all $s\in[0,\eta']$. This function of $s$ is continuous, \cref{lem:qve-bad-component-vertical-continuous}, and vanishes at $s=\eta'$, so it is less than $t$. Conclude with \cref{lem:qve-average-im-bad-component,lem:bad-component-comparable,lem:qve-vertical-constants}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_averageIm_le_of_small (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ} {J : Set ℝ},
      HasBoundedSolutionOn π S a M A ρ L Φ J →
      ∀ τ η η' : ℝ, τ ∈ J → 0 ≤ η → η ≤ η' → 0 < η' → ‖(τ + η' * I : ℂ)‖ ≤ R →
        averageIm π S a (τ + η' * I) ≤ ε →
        averageIm π S a (τ + η * I) ≤ C * averageIm π S a (τ + η' * I) := by
  obtain ⟨C₁, hC₁, hpf⟩ := exists_forall_isPerronFunction_saturatedPerron.{u} M A Φ R ρ L
  obtain ⟨C₂, hC₂, hav⟩ := exists_forall_im_le_mul_averageIm.{u} M A Φ R ρ L
  obtain ⟨ε₁, C₃, hε₁, hC₃, hex⟩ :=
    exists_forall_isCubicExpansion_extendedSolution.{u} M A Φ R ρ L
  obtain ⟨H, hH⟩ := exists_forall_holderOnWith_extendedSolution.{u} M A Φ ρ L
  have hC₁0 : 0 < C₁ := by linarith
  obtain ⟨ε₂, r, T, hε₂, hr, hT, hforb⟩ :=
    exists_forall_forbidden_value.{u} Φ hC₃ (inv_pos.2 hC₁0)
  obtain ⟨κ, hκ, hκr⟩ : ∃ κ : ℝ, 0 < κ ∧ (H : ℝ) * κ ^ (3⁻¹ : ℝ) ≤ r := by
    refine ⟨(r / (H + 1)) ^ 3, by positivity, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [H.coe_nonneg]
  have hC₀ : 0 ≤ C₁ * |Φ| * ((T + 1) * C₁ ^ 2) := by positivity
  refine ⟨min (min ε₁ (ε₂ / C₁ ^ 2)) (min 1 κ / C₂), C₁ * |Φ| * ((T + 1) * C₁ ^ 2) + 1,
    by positivity, by linarith, ?_⟩
  intro X _ π _ S a J hQ τ η η' hj hη hηη' hη' hR hv
  have him (s : ℝ) : ((τ : ℂ) + s * I).im = s := by simp
  have hms {s : ℝ} (hs : 0 ≤ s) := isBoundedSolution_extendedSolution hQ
    (z := τ + s * I) (by simpa using hj) (by rwa [him])
  have hw0 : 0 ≤ ((τ : ℂ) + η' * I).im := by rw [him]; exact hη'.le
  obtain ⟨hηv, hv0, -⟩ := hav hQ _ (by simpa using hj) hw0 hR
  have hη1 : η' ≤ min 1 κ := by
    rw [him] at hηv
    have := hv.trans (min_le_right _ _)
    rw [le_div_iff₀' (by linarith)] at this
    exact hηv.trans this
  obtain ⟨b, t, μ₁, μ₂, μ₃, h⟩ := hex hQ _ (by simpa using hj) hw0 hR
    (hv.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨hmc, hf⟩ := hpf hQ _ (by simpa using hj) hw0 hR
  have hmw := hms hη'.le
  have hαv := (hf.im_badComponent_comparable hmw.measurable hmc hmw.norm_le hmw.measurable
    hmw.norm_le hmw.im_nonneg).2
  have hαε := hαv.trans ((le_div_iff₀' (by positivity)).1
    (hv.trans ((min_le_left _ _).trans (min_le_right _ _))))
  obtain ⟨t₀, ht₀, htα, hne⟩ := hforb h hmc hmw.norm_le hαε (by rwa [him])
    (by rw [him]; exact hη1.trans (min_le_left _ _))
  have hne' (s : ℝ) (hs : s ∈ Icc 0 η') := hne _ ((s - η' : ℝ) * I)
    (.of_add (by convert (hms hs.1).toIsPerturbedSolution using 1; push_cast; ring))
    (by
      rw [him, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hs.1, hs.2])
    (norm_extendedSolution_vertical_sub_le hj (hH hQ) hκr hs
      (hη1.trans (min_le_right _ _)))
  have hlt : ‖badComponent π (extendedSolution (profileKernel π S) a (τ + η' * I))
      (saturatedPerron π S a (τ + η' * I)) (extendedSolution (profileKernel π S) a (τ + η * I) -
        extendedSolution (profileKernel π S) a (τ + η' * I))‖ < t₀ := by
    by_contra! hge
    have hcont := ((continuousOn_badComponent_vertical hQ hf hmw.measurable hmc
      hmw.norm_le hj).mono (t := Icc η η') fun s (hs : s ∈ Icc η η') ↦ hη.trans hs.1).norm
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' hηη' hcont ⟨by
      simp only [sub_self, badComponent, Pi.zero_apply, mul_zero, integral_zero, norm_zero]
      exact ht₀.le, hge⟩
    exact hne' s ⟨hη.trans hs.1, hs.2⟩ hs'
  have h1 := hf.integral_im_le hmw.measurable hmc hmw.norm_le (hms hη).measurable
    (hms hη).norm_le (hms hη).im_nonneg hlt.le
  exact average_le_of_le hC₁0.le (by linarith) hv0 htα hαv h1 ht₀.le h.cubicAlpha_nonneg

/-- The norm increases on a vertical ray. -/
@[blueprint "lem:qve-vertical-norm"
  (title := /-- The norm increases on a vertical ray -/)
  (statement := /-- For fixed real part the complex norm increases with nonnegative height. -/)
  (proof := /-- Compare squared norms. -/)
  (latexEnv := "lemma")]
private theorem norm_le_norm_of_im_le {z w : ℂ} (hre : z.re = w.re) (hz : 0 ≤ z.im)
    (him : z.im ≤ w.im) : ‖z‖ ≤ ‖w‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [normSq_apply, normSq_apply, hre]
  nlinarith

/-- **The average of the imaginary part increases on vertical lines** inside the disc of radius `R`, up to a
constant that depends only on `R` and the parameters of the equation. The restriction is necessary, since the
average decays like `1 / Im z`. -/
@[blueprint "thm:qve-average-im-vertical"
  (title := /-- Vertical monotonicity of the density -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-lines}. All spectral parameters below have real part in $J$. If $\operatorname{Re}z=\operatorname{Re}w$, $0\le\operatorname{Im}z\le\operatorname{Im}w$ and $|w|\le R$, then $v(z)\le Cv(w)$, \cref{def:qve-average-im}. -/)
  (proof := /-- Use \cref{lem:qve-vertical-norm}. At zero upper height the points agree. Otherwise if $v(w)\le\varepsilon$, use \cref{lem:qve-average-im-vertical-small}. Otherwise $v(z)\le C\le\frac C\varepsilon v(w)$ by \cref{lem:qve-average-im-bounds}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_averageIm_le (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {J : Set ℝ},
      HasBoundedSolutionOn π S a M A ρ L Φ J →
      ∀ z w : ℂ, z.re ∈ J → 0 ≤ z.im → z.re = w.re → z.im ≤ w.im → ‖w‖ ≤ R →
        averageIm π S a z ≤ C * averageIm π S a w := by
  obtain ⟨ε, C₁, hε, hC₁, h1⟩ := exists_forall_averageIm_le_of_small.{u} M A Φ R ρ L
  obtain ⟨C₂, hC₂, h2⟩ := exists_forall_im_le_mul_averageIm.{u} M A Φ R ρ L
  refine ⟨C₁ + C₂ / ε, by linarith [show 0 ≤ C₂ / ε by positivity], ?_⟩
  intro X _ π _ S a J hQ z w hj hz hre him hR
  have hk : w.re ∈ J := hre ▸ hj
  have hw := hz.trans him
  obtain ⟨-, hw0, -⟩ := h2 hQ w hk hw hR
  have hz1 := (h2 hQ z hj hz ((norm_le_norm_of_im_le hre hz him).trans hR)).2.2
  have hC₂ε : 0 ≤ C₂ / ε := by positivity
  rcases hw.eq_or_lt with h0 | h0
  · have : z = w := Complex.ext hre (by linarith)
    rw [this]
    exact le_mul_of_one_le_left hw0 (by linarith)
  rcases le_or_gt (averageIm π S a w) ε with hv | hv
  · have e1 : (w.re + z.im * I : ℂ) = z := by rw [← hre, re_add_im]
    have e2 : (w.re + w.im * I : ℂ) = w := re_add_im w
    have := h1 hQ w.re z.im w.im hk hz him h0 (by rwa [e2]) (by rwa [e2])
    rw [e1, e2] at this
    refine this.trans ?_
    gcongr
    linarith
  · calc averageIm π S a z ≤ C₂ / ε * ε := by rw [div_mul_cancel₀ _ hε.ne']; exact hz1
      _ ≤ C₂ / ε * averageIm π S a w := by gcongr
      _ ≤ _ := by gcongr; linarith

/-- **The sizes of the cubic equation increase on vertical lines** inside the disc of radius `R`, up to a
constant that depends only on `R` and the parameters of the equation. -/
@[blueprint "thm:qve-scales-vertical"
  (title := /-- Vertical monotonicity of the scales -/)
  (statement := /-- For all $M,A,\Phi,R,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-lines}. All spectral parameters below have real part in $J$. If $\operatorname{Re}z=\operatorname{Re}w$, $0<\operatorname{Im}z\le\operatorname{Im}w$ and $|w|\le R$, then $A(z)\le CA(w)$, $\omega(z)\le C\omega(w)$ and $\frac{A(z)}{\omega(z)}\le C\frac{A(w)}{\omega(w)}$, \cref{def:qve-linear-scale,def:qve-critical-scale}. -/)
  (proof := /-- The ratio $\operatorname{Im}z/v(z)$ increases by \cref{lem:qve-average-im-div}, $v$ increases up to a constant by \cref{thm:qve-average-im-vertical}, and $|\sigma(z)-\sigma(w)|\le C|z-w|^{1/3}$ by \cref{thm:saturated-holder}, where $|z-w|\le\operatorname{Im}w$. Now use \cref{lem:cubic-sizes-monotone}; positivity of $v$ follows from \cref{lem:qve-vertical-norm,lem:qve-average-im-bounds}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_scales_le (M : ℝ≥0) (A Φ R : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ} {J : Set ℝ},
      HasBoundedSolutionOn π S a M A ρ L Φ J →
      ∀ z w : ℂ, z.re ∈ J → 0 < z.im → z.re = w.re → z.im ≤ w.im → ‖w‖ ≤ R →
        linearScale π S a z ≤ C * linearScale π S a w ∧
        criticalScale π S a z ≤ C * criticalScale π S a w ∧
        linearScale π S a z / criticalScale π S a z ≤
          C * (linearScale π S a w / criticalScale π S a w) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_forall_averageIm_le.{u} M A Φ R ρ L
  obtain ⟨C₂, hC₂, h2⟩ := exists_forall_im_le_mul_averageIm.{u} M A Φ R ρ L
  obtain ⟨C₃, hC₃, h3⟩ := exists_forall_abs_saturated_sub_le.{u} M A Φ R ρ L
  set C := C₁ + C₃
  have hC : 1 ≤ C := by simp only [C]; linarith
  refine ⟨8 * C ^ 2, by nlinarith, ?_⟩
  intro X _ π _ S a J hQ z w hj hz hre him hR
  have hk : w.re ∈ J := hre ▸ hj
  have hw := hz.trans_le him
  have hzR := (norm_le_norm_of_im_le hre hz.le him).trans hR
  have hpos {u : ℂ} (huJ : u.re ∈ J) (hu : 0 < u.im) (huR : ‖u‖ ≤ R) : 0 < averageIm π S a u := by
    have := hu.trans_le (h2 hQ u huJ hu.le huR).1
    exact pos_of_mul_pos_right this (by linarith)
  have hvz := hpos hj hz hzR
  have hvw := hpos hk hw hR
  have hzw : ‖z - w‖ ≤ w.im := by
    have : z - w = ((z.im - w.im : ℝ) : ℂ) * I := by
      refine Complex.ext ?_ ?_ <;> simp [hre]
    rw [this, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine CubicEquation.sizes_le_of_close (h := ‖z - w‖ ^ (3⁻¹ : ℝ)) hC (by positivity) ?_ hvz ?_
    (abs_nonneg _) (abs_nonneg _) (by positivity) ?_ ?_
  · have := averageIm_div_im_le (π := π) hQ.isProfile hQ.measurable hz hre him
    rw [div_le_div_iff₀ hw hz] at this
    rw [div_le_div_iff₀ hvz hvw]
    linarith
  · refine (h1 hQ z w hj hz.le hre him hR).trans ?_
    gcongr
    simp only [C]; linarith
  · refine (abs_abs_sub_abs_le _ _).trans
      ((h3 hQ z w hj hk hz.le hw.le hzR hR).2.2.trans ?_)
    gcongr
    simp only [C]; linarith
  · rw [div_mul_cancel₀ _ hvw.ne', ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
    exact hzw

end QVE

end

end

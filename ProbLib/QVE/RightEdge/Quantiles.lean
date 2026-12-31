/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.RightEdge.Comparison

import Architect
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import ProbLib.Probability.Kernel.MatrixReversible
import ProbLib.Probability.Quantile
import ProbLib.QVE.Cubic.Regularity
import ProbLib.QVE.Regularity.Density
import ProbLib.QVE.RightEdge.Estimates

/-!
# Quantiles at the right edge

Integration gives the leading term of the upper tail and a quadratic remainder.
A secant bound inverts this estimate even for the last quantile, where the density vanishes.
The same local expansion bounds the mass between any two depths from below.

## Main statements

* `RandomMatrix.exists_forall_rightEdge_quantile_of_tail` locates quantiles in any prescribed
  neighbourhood of positive radius for sufficiently small nonnegative tail mass.

## Tags

quadratic vector equation, density of states, right edge
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix Topology

namespace RandomMatrix

open Set

variable {n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace n]
  [DiscreteMeasurableSpace n] [Nonempty n] {s : Matrix n n ℝ} {C p Φ e γ : ℝ} {L : ℕ}

/-! ### Upper tail mass -/

/-- The boundary density is continuous, nonnegative and represents the measure. -/
-- leanbrowse: supporting = integration against the density of states
@[blueprint "lem:right-edge-density"
  (title := /-- Density of the matrix measure -/)
  (statement := /-- In positive dimension under \cref{def:matrix-bounded-solution}, the function in \cref{def:qve-density-at} is a continuous nonnegative density of the measure in \cref{def:matrix-density-of-states}. -/)
  (proof := /-- Use \cref{lem:right-edge-continuous,lem:right-edge-boundary} in the finite average and apply \cref{thm:qve-density-of-states-density,lem:matrix-global-profile,lem:profile-finite,lem:integral-uniform}. -/)
  (latexEnv := "lemma")]
theorem IsVarianceProfileWithBoundedSolution.densityOfStates_eq_withDensity
    (hs : IsVarianceProfileWithBoundedSolution s C p L Φ) :
    let ρ := QVE.densityAt s.toKernel 0 (uniformOn univ)
    Continuous ρ ∧ (∀ x, 0 ≤ ρ x) ∧ densityOfStates s = volume.withDensity
      (fun x ↦ ENNReal.ofReal (ρ x)) := by
  refine ⟨?_, fun x ↦ mul_nonneg (by positivity)
    (integral_nonneg (hs.isBoundedSolution_extendedSolution x).im_nonneg), ?_⟩
  · unfold QVE.densityAt
    simp only [integral_uniformOn_univ, smul_eq_mul]
    exact continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      Complex.continuous_im.comp (hs.continuous_extendedSolution i)))
  · simpa only [QVE.profileKernel_uniformOn] using
      QVE.densityOfStates_eq_withDensity_densityAt hs.hasBoundedSolution_profile

/-- The interval from depth x up to the edge contains the entire upper tail. -/
@[blueprint "lem:right-edge-depth-integral"
  (title := /-- Tail integral in depth coordinates -/)
  (statement := /-- In positive dimension under \cref{def:matrix-bounded-solution,def:right-edge}, $1-F(e-x)=\int_0^x\rho(e-y)\,dy$ for $x\ge0$. -/)
  (proof := /-- The measure above the edge vanishes. Use \cref{lem:right-edge-density} and reflect the interval. -/)
  (latexEnv := "lemma")]
private theorem tail_eq_integral (hs : IsVarianceProfileWithBoundedSolution s C p L Φ)
    (he : IsRightEdge s e γ) {x : ℝ} (hx : 0 ≤ x) :
    1 - (densityOfStates s).real (Iic (e - x)) =
      ∫ y in (0 : ℝ)..x, QVE.densityAt s.toKernel 0 (uniformOn univ) (e - y) := by
  obtain ⟨hc, hn, hρ⟩ := hs.densityOfStates_eq_withDensity
  have h := probReal_add_probReal_compl (μ := densityOfStates s)
    (measurableSet_Iic (a := e - x))
  rw [compl_Iic, measureReal_congr (t := Ioc (e - x) e) (s := Ioi (e - x))
    (μ := densityOfStates s) (by
      filter_upwards [Measure.support_mem_ae] with y hy
      exact ⟨fun h ↦ ⟨h, he.isGreatest.2 hy⟩, fun h ↦ h.1⟩)] at h
  rw [sub_eq_of_eq_add' h.symm, intervalIntegral.integral_comp_sub_left, sub_zero,
    intervalIntegral.integral_of_le (sub_le_self e hx), hρ, measureReal_def,
    withDensity_apply _ measurableSet_Ioc, integral_eq_lintegral_of_nonneg_ae
      (.of_forall hn) hc.aestronglyMeasurable]

/-- The primitive of the square root vanishes at zero. -/
@[blueprint "lem:right-edge-integral-sqrt"
  (title := /-- Integrated square root -/)
  (statement := /-- For $x\ge0$, $\int_0^x\sqrt y\,dy=2x\sqrt x/3$. -/)
  (proof := /-- Integrate the power $1/2$. -/)
  (latexEnv := "lemma")]
private theorem integral_sqrt_depth {x : ℝ} (hx : 0 ≤ x) :
    (∫ y in (0 : ℝ)..x, √y) = √x * x / (3 / 2) := by
  simp_rw [Real.sqrt_eq_rpow]
  rw [integral_rpow (.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero,
    Real.rpow_add_one' hx (by norm_num)]
  norm_num

/-- Integrating a square-root expansion gives a quadratic error in the tail mass. -/
@[blueprint "lem:right-edge-mass"
  (title := /-- Integrated expansion -/)
  (statement := /-- In positive dimension under \cref{def:matrix-bounded-solution,def:right-edge} and $|\pi\rho(e-y)-\gamma^{3/2}\sqrt y|\le Ay$ on $[0,x]$, $\lvert(3\pi/2)(1-F(e-x))-\gamma^{3/2}x\sqrt x\rvert\le Ax^2$ for $x\ge0$. -/)
  (proof := /-- In \cref{lem:right-edge-depth-integral} use \cref{lem:right-edge-integral-sqrt} and bound the integral of the remainder by $Ax^2/2$. -/)
  (latexEnv := "lemma")]
private theorem abs_tail_sub_le (hs : IsVarianceProfileWithBoundedSolution s C p L Φ)
    (he : IsRightEdge s e γ) {A r : ℝ} (herr : ∀ x ∈ Icc (0 : ℝ) r,
      |Real.pi * QVE.densityAt s.toKernel 0 (uniformOn univ) (e - x) -
        γ ^ (3 / 2 : ℝ) * √x| ≤ A * x) (x : ℝ) (hx : 0 ≤ x) (hxr : x ≤ r) :
    |3 * Real.pi / 2 * (1 - (densityOfStates s).real (Iic (e - x))) -
      γ ^ (3 / 2 : ℝ) * (x * √x)| ≤ A * x ^ 2 := by
  let ρ := QVE.densityAt s.toKernel 0 (uniformOn univ)
  have hc : Continuous (fun y ↦ Real.pi * ρ (e - y)) :=
    continuous_const.mul
      (hs.densityOfStates_eq_withDensity.1.comp (continuous_const.sub continuous_id))
  have hd : Continuous (fun y ↦ γ ^ (3 / 2 : ℝ) * √y) :=
    continuous_const.mul Real.continuous_sqrt
  have hi := intervalIntegral.integral_mono_on (μ := volume) hx
    ((hc.sub hd).abs.intervalIntegrable 0 x) (g := fun y ↦ A * y)
    ((continuous_const.mul continuous_id').intervalIntegrable 0 x)
    (fun y hy ↦ herr y ⟨hy.1, hy.2.trans hxr⟩)
  have h := (intervalIntegral.abs_integral_le_integral_abs hx).trans hi
  simp only [Pi.sub_apply] at h
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id] at h
  rw [integral_sqrt_depth hx, abs_le] at h
  rw [tail_eq_integral hs he hx, abs_le]
  unfold ρ at h
  constructor <;> linarith

/-! ### Inverting the expansion -/

/-- A secant of the three-halves power dominates the square root of the first endpoint. -/
-- leanbrowse: supporting = inversion of three-halves powers
@[blueprint "lem:right-edge-secant"
  (title := /-- Secant bound -/)
  (statement := /-- For real $x$ (with $\sqrt x=0$ if $x<0$) and $y\ge0$, $\sqrt x\lvert x-y\rvert\le\lvert x\sqrt x-y\sqrt y\rvert$. -/)
  (proof := /-- Order the two points and use monotonicity of the square root on the term multiplied by $y$. -/)
  (latexEnv := "lemma")]
theorem sqrt_mul_abs_sub_le {x y : ℝ} (hy : 0 ≤ y) :
    √x * |x - y| ≤ |x * √x - y * √y| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hy])
      (neg_le_abs _)
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hy])
      (le_abs_self _)

/-- A quadratic error in mass costs only a linear error in the tail probability. -/
@[blueprint "lem:right-edge-inverse"
  (title := /-- Inversion of the tail -/)
  (statement := /-- Let $x,u\ge0$, $\gamma,c,A>0$, $c\le\gamma^{3/2}$, $cx\sqrt x\le Bu$ and $\lvert Bu-\gamma^{3/2}x\sqrt x\rvert\le Ax^2$ with $B>0$. Then $\lvert x-(Bu)^{2/3}/\gamma\rvert\le ABu/c^2$. -/)
  (proof := /-- Apply \cref{lem:right-edge-secant} and cancel $\sqrt x$ when $x>0$. -/)
  (latexEnv := "lemma")]
private theorem quantile_error {x u A B c : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hγ : 0 < γ) (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (hcg : c ≤ γ ^ (3 / 2 : ℝ))
    (hl : c * (x * √x) ≤ B * u)
    (herr : |B * u - γ ^ (3 / 2 : ℝ) * (x * √x)| ≤ A * x ^ 2) :
    |x - (B * u) ^ (2 / 3 : ℝ) / γ| ≤ A * B / c ^ 2 * u := by
  let y := (B * u) ^ (2 / 3 : ℝ) / γ
  have hy : 0 ≤ y := by unfold y; positivity
  have heq : γ ^ (3 / 2 : ℝ) * (y * √y) = B * u := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hy (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0),
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, ← Real.mul_rpow hγ.le hy]
    unfold y
    rw [mul_div_cancel₀ _ hγ.ne', ← Real.rpow_mul (by positivity),
      show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]
  rcases hx.eq_or_lt with h | h
  · subst x
    have hz : B * u = 0 := by simpa only [Real.sqrt_zero, mul_zero, sub_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, abs_nonpos_iff] using herr
    rw [hz, Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), zero_div, sub_zero, abs_zero]
    positivity
  have hsec : c * (√x * |x - y|) ≤ A * x ^ 2 := by
    refine (mul_le_mul hcg (sqrt_mul_abs_sub_le hy) (by positivity) (by positivity)).trans ?_
    rw [← abs_of_pos (Real.rpow_pos_of_pos hγ (3 / 2 : ℝ)), ← abs_mul, mul_sub, heq, abs_sub_comm]
    exact herr
  have hupp : c * |x - y| ≤ A * (x * √x) := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.2 h)
    calc
      _ = c * (√x * |x - y|) := by ring
      _ ≤ A * x ^ 2 := hsec
      _ = _ := by linear_combination -A * x * Real.sq_sqrt hx
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  calc
    _ = c * (c * |x - y|) := by ring
    _ ≤ c * (A * (x * √x)) := by gcongr
    _ = A * (c * (x * √x)) := by ring
    _ ≤ A * (B * u) := by gcongr
    _ = _ := by field_simp

/-! ### Uniform estimates from a local expansion -/

/-- The mass between two depths controls their distance times the larger square root. -/
@[blueprint "lem:right-edge-mass-secant"
  (title := /-- Mass between depths -/)
  (statement := /-- Under \cref{def:matrix-bounded-solution,def:right-edge}, if $\pi\rho(e-t)\ge c\sqrt t$ for $0\le t\le d$ with $c>0$, then for $0\le x\le y\le d$, $c\sqrt y(y-x)\le(3\pi/2)(F(e-x)-F(e-y))$. -/)
  (proof := /-- Subtract \cref{lem:right-edge-depth-integral} at the endpoints and apply \cref{lem:right-edge-integral-sqrt}. -/)
  (latexEnv := "lemma")]
private theorem depth_mass_le (hs : IsVarianceProfileWithBoundedSolution s C p L Φ)
    (he : IsRightEdge s e γ) {c d x y : ℝ} (hc : 0 < c)
    (hl : ∀ t ∈ Icc (0 : ℝ) d,
      c * √t ≤ Real.pi * QVE.densityAt s.toKernel 0 (uniformOn univ) (e - t))
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ d) :
    c * √y * (y - x) ≤ 3 * Real.pi / 2 *
      ((densityOfStates s).real (Iic (e - x)) - (densityOfStates s).real (Iic (e - y))) := by
  let ρ := fun t ↦ QVE.densityAt s.toKernel 0 (uniformOn univ) (e - t)
  have hρ : Continuous ρ :=
    hs.densityOfStates_eq_withDensity.1.comp (continuous_const.sub continuous_id)
  have h := intervalIntegral.integral_mono_on (μ := volume) hxy
    ((continuous_const.mul Real.continuous_sqrt).intervalIntegrable x y)
    ((continuous_const.mul hρ).intervalIntegrable x y)
    (fun t ht ↦ hl t ⟨hx.trans ht.1, ht.2.trans hy⟩)
  simp only [Pi.mul_apply] at h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_interval_sub_left (Real.continuous_sqrt.intervalIntegrable 0 y)
      (Real.continuous_sqrt.intervalIntegrable 0 x),
    ← intervalIntegral.integral_interval_sub_left (hρ.intervalIntegrable 0 y)
      (hρ.intervalIntegrable 0 x), integral_sqrt_depth hx, integral_sqrt_depth (hx.trans hxy)] at h
  unfold ρ at h
  rw [← tail_eq_integral hs he hx, ← tail_eq_integral hs he (hx.trans hxy)] at h
  linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) (mul_nonneg hc.le hx)]

/-- A local expansion gives uniform tail and interval estimates in a smaller window. -/
-- leanbrowse: supporting = inversion at an edge
@[blueprint "lem:right-edge-local-tail"
  (title := /-- Tail from a local expansion -/)
  (statement := /-- For $A\ge1,r>0$ there are $c,d>0$, $d\le r$, uniform in positive dimension under \cref{def:matrix-bounded-solution,def:right-edge} with any solution bound. If $\gamma\ge1/A$ and $|\pi\rho(e-x)-\gamma^{3/2}\sqrt x|\le Ax$ on $[0,r]$, then $[e-d,e]$ lies in the support, $c\le\gamma^{3/2}$ and $U(x)=(3\pi/2)(1-F(e-x))$ satisfies $|U(x)-\gamma^{3/2}x\sqrt x|\le Ax^2$ and $U(y)-U(x)\ge c\sqrt y(y-x)$ for $0\le x\le y\le d$. -/)
  (proof := /-- Choose $A\sqrt d$ at most half the lower coefficient. Use \cref{prop:density-of-states-support,lem:matrix-bounded-solution-profile,lem:right-edge-mass-secant,lem:right-edge-mass}. -/)
  (latexEnv := "lemma")]
theorem exists_forall_rightEdge_tail_of_expansion.{u} {A r : ℝ} (hA : 1 ≤ A) (hr : 0 < r) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ d ≤ r ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [Nonempty n] {s : Matrix n n ℝ}
      {C p Φ b g : ℝ} {L : ℕ}, IsVarianceProfileWithBoundedSolution s C p L Φ →
      IsRightEdge s b g → 1 / A ≤ g →
      (∀ x ∈ Icc (0 : ℝ) r, |Real.pi * QVE.densityAt s.toKernel 0 (uniformOn univ) (b - x) -
        g ^ (3 / 2 : ℝ) * √x| ≤ A * x) →
      Icc (b - d) b ⊆ (densityOfStates s).support ∧ c ≤ g ^ (3 / 2 : ℝ) ∧
      (∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ d → c * √y * (y - x) ≤ 3 * Real.pi / 2 *
        ((densityOfStates s).real (Iic (b - x)) - (densityOfStates s).real (Iic (b - y)))) ∧
      ∀ x ∈ Icc (0 : ℝ) d, let U := 3 * Real.pi / 2 * (1 - (densityOfStates s).real (Iic (b - x)))
        c * (x * √x) ≤ U ∧ |U - g ^ (3 / 2 : ℝ) * (x * √x)| ≤ A * x ^ 2 := by
  let c := (1 / A) ^ (3 / 2 : ℝ) / 2
  let d := min r ((c / A) ^ 2)
  have hc : 0 < c := by unfold c; positivity
  have hd : d ≤ r := min_le_left _ _
  refine ⟨c, d, hc, by unfold d; positivity, hd, ?_⟩
  intro n _ _ _ _ _ s C p Φ b g L hs he hg herr
  have hlow : 2 * c ≤ g ^ (3 / 2 : ℝ) := by
    unfold c
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact Real.rpow_le_rpow (by positivity) hg (by norm_num)
  have lower (x : ℝ) (hx : x ∈ Icc (0 : ℝ) d) :
      c * √x ≤ Real.pi * QVE.densityAt s.toKernel 0 (uniformOn univ) (b - x) := by
    have hsmall : √x * A ≤ c := (le_div_iff₀ (by positivity)).mp
      ((Real.sqrt_le_iff).mpr ⟨by positivity, hx.2.trans (min_le_right _ _)⟩)
    have h := mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg x)
    rw [← mul_assoc, Real.mul_self_sqrt hx.1] at h
    linarith [(abs_le.mp (herr x ⟨hx.1, hx.2.trans hd⟩)).1,
      mul_le_mul_of_nonneg_right hlow (Real.sqrt_nonneg x)]
  have mass := fun x y ↦ depth_mass_le hs he (x := x) (y := y) hc lower
  refine ⟨?_, by linarith, mass, fun x hx ↦ ⟨?_, abs_tail_sub_le hs he herr x hx.1
    (hx.2.trans hd)⟩⟩
  · rintro y ⟨hlo, hhi⟩
    rcases hhi.eq_or_lt with rfl | hy
    · exact he.isGreatest.1
    have hx := sub_pos.2 hy
    have hpos := (mul_pos hc (Real.sqrt_pos.mpr hx)).trans_le (lower (b - y) ⟨hx.le, by linarith⟩)
    rw [sub_sub_cancel, QVE.densityAt, mul_inv_cancel_left₀ Real.pi_ne_zero] at hpos
    have hsupport := QVE.support_densityOfStates_eq_closure hs.hasBoundedSolution_profile
    rw [QVE.profileKernel_uniformOn] at hsupport
    unfold densityOfStates
    rw [hsupport]
    exact subset_closure hpos
  have ht := tail_eq_integral hs he le_rfl
  simp only [sub_zero, intervalIntegral.integral_same] at ht
  have h := mass 0 x le_rfl hx.1 hx.2
  rw [sub_zero, sub_zero, ← sub_eq_zero.mp ht] at h
  linarith

/-- A uniform support interval, a lower bound on its mass and the integrated expansion. -/
-- leanbrowse: supporting = tail estimates for quantiles and exterior transforms
@[blueprint "lem:right-edge-tail"
  (title := /-- Mass near the edge -/)
  (statement := /-- For $C,p,\Phi$ with $p>0$ there are $A,c,d>0$ such that for every nonempty model of \cref{def:variance-profile,def:edge-bound,def:right-edge} with $L=1$, $\lvert e\rvert\le2\sqrt C$, $[e-d,e]\subseteq\operatorname{supp}\sigma$, $c\le\gamma^{3/2}$ and for $0\le x\le d$, $U=(3\pi/2)(1-F(e-x))$ satisfies $U\ge cx\sqrt x$ and $\lvert U-\gamma^{3/2}x\sqrt x\rvert\le Ax^2$. -/)
  (proof := /-- Use \cref{thm:edge-estimates,lem:variance-profile-finite-bound,prop:right-edge-unique,lem:right-edge-local-tail}. The location follows from \cref{lem:flat-row-sum,lem:matrix-density-of-states-support}. -/)
  (latexEnv := "lemma")]
theorem exists_forall_rightEdge_tail.{u} (C p Φ : ℝ) (hp : 0 < p) :
    ∃ A c d : ℝ, 0 < A ∧ 0 < c ∧ 0 < d ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [Nonempty n] {s : Matrix n n ℝ} {e γ : ℝ},
      IsVarianceProfile s C p 1 → EdgeBound s e Φ → IsRightEdge s e γ →
      |e| ≤ 2 * √C ∧ Icc (e - d) e ⊆ (densityOfStates s).support ∧ c ≤ γ ^ (3 / 2 : ℝ) ∧
      ∀ x ∈ Icc (0 : ℝ) d, let U := 3 * Real.pi / 2 * (1 - (densityOfStates s).real (Iic (e - x)))
        c * (x * √x) ≤ U ∧ |U - γ ^ (3 / 2 : ℝ) * (x * √x)| ≤ A * x ^ 2 := by
  obtain ⟨A, δ, hA, hδ, h⟩ := exists_forall_estimates_of_edgeBound.{u} C p Φ hp
  obtain ⟨c, d, hc, hd, -, tail⟩ := exists_forall_rightEdge_tail_of_expansion.{u} hA hδ
  refine ⟨A, c, d, by positivity, hc, hd, ?_⟩
  intro n _ _ _ _ _ s e γ hs hbound he
  obtain ⟨_, hb, hg, -, herr⟩ := (h hs hbound).2.1
  obtain ⟨-, rfl⟩ := he.unique hb
  obtain ⟨hsub, hγ, -, hm⟩ := tail hs.isVarianceProfileWithBoundedSolution he hg herr
  have hsupp := Measure.support_subset_of_isClosed isClosed_Icc
    (mem_ae_iff.2 (densityOfStates_compl_Icc_of_sum_le hs.nonneg hs.isFlat.sum_le))
  exact ⟨abs_le.2 (hsupp he.isGreatest.1), hsub, hγ, hm⟩

/-- Quantiles near the top, including tail probability zero, in a prescribed edge interval. -/
@[blueprint "thm:right-edge-quantile"
  (title := /-- Quantiles at the right edge -/)
  (statement := /-- For $A,c,d,\delta>0$, uniformly under \cref{def:matrix-bounded-solution,def:right-edge} in positive dimension with $c\le\gamma^{3/2}$, $cx\sqrt x\le U=(3\pi/2)(1-F(e-x))$, $|U-\gamma^{3/2}x\sqrt x|\le Ax^2$ on $[0,d]$, there is $K>0$ such that every sufficiently small $u\ge0$ admits $\tau\in[e-\delta,e]$ with $F(\tau)=1-u$ and $\lvert e-\tau-(3\pi u/2)^{2/3}/\gamma\rvert\le Ku$. -/)
  (proof := /-- Use the mass bound at a fixed depth and \cref{lem:right-edge-depth-integral} at zero, then \cref{lem:exists-quantile} since \cref{lem:right-edge-density} excludes atoms. Apply \cref{lem:right-edge-inverse}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_rightEdge_quantile_of_tail.{u} {A c d δ : ℝ}
    (hA : 0 < A) (hc : 0 < c) (hd : 0 < d) (hδ : 0 < δ) :
    ∃ K u₀ : ℝ, 0 < K ∧ 0 < u₀ ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [Nonempty n] {s : Matrix n n ℝ}
      {C p Φ e γ u : ℝ} {L : ℕ}, IsVarianceProfileWithBoundedSolution s C p L Φ →
      IsRightEdge s e γ → c ≤ γ ^ (3 / 2 : ℝ) →
      (∀ x ∈ Icc (0 : ℝ) d, let U := 3 * Real.pi / 2 * (1 - (densityOfStates s).real (Iic (e - x)))
        c * (x * √x) ≤ U ∧ |U - γ ^ (3 / 2 : ℝ) * (x * √x)| ≤ A * x ^ 2) →
      u ∈ Icc 0 u₀ →
      ∃ τ ∈ Icc (e - δ) e, (densityOfStates s).real (Iic τ) = 1 - u ∧
        |e - τ - (3 * Real.pi / 2 * u) ^ (2 / 3 : ℝ) / γ| ≤ K * u := by
  let B := 3 * Real.pi / 2
  let a := min d δ
  have ha : 0 < a := lt_min hd hδ
  have hB : 0 < B := by unfold B; positivity
  refine ⟨A * B / c ^ 2, c * (a * √a) / B, by positivity, by positivity, ?_⟩
  intro n _ _ _ _ _ s C p Φ e γ u L hs he hg hm hu
  have hlo := (le_div_iff₀ hB).1 hu.2
  rw [mul_comm u] at hlo
  have hl := le_of_mul_le_mul_left (hlo.trans (hm a ⟨ha.le, min_le_left _ _⟩).1) hB
  have ht := tail_eq_integral hs he le_rfl
  simp only [sub_zero, intervalIntegral.integral_same] at ht
  obtain ⟨τ, hτ, hF⟩ := exists_measureReal_Iic_eq (ν := densityOfStates s) (q := 1 - u)
    (sub_le_self e ha.le) (fun x _ ↦ by rw [hs.densityOfStates_eq_withDensity.2.2]; simp)
    (by linarith) (by linarith [hu.1])
  have hx : e - τ ∈ Icc (0 : ℝ) d :=
    ⟨sub_nonneg.2 hτ.2, by linarith [hτ.1, show a ≤ d from min_le_left _ _]⟩
  have hm' := hm _ hx
  simp only [sub_sub_cancel, hF] at hm'
  exact ⟨τ, ⟨(sub_le_sub_left (min_le_right d δ) e).trans hτ.1, hτ.2⟩, hF,
    quantile_error hx.1 hu.1 he.pos hA hB hc hg hm'.1 hm'.2⟩

end RandomMatrix

end

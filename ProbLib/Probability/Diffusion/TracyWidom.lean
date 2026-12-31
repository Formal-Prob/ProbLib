/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Analysis.Airy.Defs
public import ProbLib.Probability.Diffusion.WienerReal

import Architect
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import ProbLib.Analysis.Airy.Levels
import ProbLib.Analysis.Airy.SmoothCore
import ProbLib.Probability.Diffusion.BrownianGrowth

/-!
# The Tracy–Widom laws

For β > 0 we use the Dirichlet stochastic Airy form of Ramírez, Rider and Virág,
*Beta ensembles, stochastic Airy spectrum, and a diffusion* (2011).
With `Y = 2B/√β`, integration by parts pairs white noise with `f²` as `−4 ∫ B f f′ / √β`.
Negating the first `m` bottom-up levels gives descending points whose first marginal
for `m ≥ 1` is the Tracy–Widom law in that variational description.

Lean proves equality of the polygon and smooth cuts in `Airy.below_eq_smooth`, while
completion uses the density argument outlined in `ProbLib.Analysis.Airy.Defs`.
For example, `Y(x) = −x²` gives unbounded-below cuts by translating disjoint tents, hence
level zero by convention, whereas Brownian growth gives lower bounds almost surely.
We prove measurability and positive probability above every threshold for each coordinate
by combining a bounded Brownian bridge with an independent, sufficiently negative endpoint.
The formulas of Tracy and Widom with the Painlevé function or the Airy kernel are not proved.

## References

* [J. Ramírez, B. Rider, B. Virág, *Beta ensembles, stochastic Airy spectrum, and a diffusion*]

## Tags

Tracy–Widom law, stochastic Airy operator, soft edge
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-! ### The joint law -/

/-- Negatives of the first `m` stochastic Airy levels, starting at the bottom.
For nonpositive `β` the noise vanishes, and `m = 0` gives the empty tuple. -/
@[blueprint "def:tw-points"
  (title := /-- Stochastic Airy points -/)
  (statement := /-- Negate the first $m$ levels of \cref{def:tw-level} at $Y=2b/\sqrt\beta$. -/)]
def airyPoints (β : ℝ) (m : ℕ) (b : C(ℝ≥0, ℝ)) (j : Fin m) : ℝ :=
  -Airy.level (fun x ↦ 2 / √β * b x.toNNReal) j.val

/-- The joint law of the first `m` Airy points. For `m = 0` it is the unit mass on the
empty tuple, and for nonpositive `β` it is deterministic. -/
@[blueprint "def:tw-law"
  (title := /-- Joint Tracy--Widom law -/)
  (statement := /-- For $\beta>0$ and $m\in\mathbb N$ this is the law on $\mathbb R^m$ of the negatives of the first $m$ levels, \cref{def:tw-level,def:tw-points}, of the Airy form for the path $2B/\sqrt\beta$, where $B$ has the law of Brownian motion, \cref{def:tw-wiener}. -/)]
def tracyWidom (β : ℝ) (m : ℕ) : Measure (Fin m → ℝ) :=
  wienerReal.map (airyPoints β m)

/-- Every path measure with Brownian coordinates gives the same joint Airy law. -/
@[blueprint "lem:tw-map"
  (title := /-- Independence of the path measure -/)
  (statement := /-- Under Brownian coordinates \cref{def:tw-points} has law \cref{def:tw-law}. -/)
  (proof := /-- Identify the path measure with \cref{def:tw-wiener} by \cref{lem:tw-unique}. -/)
  (latexEnv := "lemma")]
private theorem IsBrownianReal.map_airyPoints_eq_tracyWidom {W : Measure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t (b : C(ℝ≥0, ℝ)) ↦ b t) W) (β : ℝ) (m : ℕ) :
    W.map (airyPoints β m) = tracyWidom β m := by
  rw [isBrownianReal_iff_eq_wienerReal.mp hW]
  rfl

/-- The vector of Airy points is Borel measurable even on exceptional paths. -/
@[blueprint "lem:tw-borel"
  (title := /-- Measurable Airy points -/)
  (statement := /-- The map in \cref{def:tw-points} is Borel. -/)
  (proof := /-- Apply \cref{lem:tw-measurable} to each \cref{def:tw-level}. -/)
  (latexEnv := "lemma")]
theorem measurable_airyPoints (β : ℝ) (m : ℕ) : Measurable (airyPoints β m) :=
  Measurable.of_eval fun j ↦ (Airy.measurable_level (2 / √β) j.val).neg

/-- The soft-edge law has mass one. -/
@[blueprint "lem:tw-prob"
  (title := /-- Mass of the edge law -/)
  (statement := /-- The law in \cref{def:tw-law} has mass one. -/)
  (proof := /-- Push \cref{def:tw-wiener,lem:tw-wiener-prob} forward along \cref{def:tw-points,lem:tw-borel}. -/)
  (latexEnv := "lemma")]
instance isProbabilityMeasure_tracyWidom (β : ℝ) (m : ℕ) :
    IsProbabilityMeasure (tracyWidom β m) := by
  exact (Measure.isProbabilityMeasure_map_iff (measurable_airyPoints β m).aemeasurable).2
    inferInstance

/-! ### The bridge and the endpoint -/

/-- A bounded bridge can accompany an arbitrarily negative endpoint slope. -/
@[blueprint "lem:tw-bridge-slope"
  (title := /-- The bridge $U$ on $[0,R]$ for $R>0$ -/)
  (statement := /-- $\exists D\forall a,P(\|U\|_\infty\le D,B_R<aR)>0$ in \cref{def:tw-wiener}. -/)
  (proof := /-- Use \cref{lem:tw-brownian-coordinate,lem:tw-wiener-prob,lem:tw-bridge} and continuity. -/)
  (latexEnv := "lemma")]
private theorem exists_bridge_bound_for_all_slopes {R : ℝ≥0} (hR : 0 < R) :
    ∃ D : ℝ, ∀ a : ℝ, 0 < wienerReal {b | b R / R < a ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ R → |b x.toNNReal - x * (b R / R)| ≤ D} := by
  have hB := isPreBrownianReal_wienerReal
  have : CompactSpace (Set.Iic R) :=
    isCompact_iff_compactSpace.mp (by rw [← Set.Icc_bot]; exact isCompact_Icc)
  let U (b : C(ℝ≥0, ℝ)) (t : Set.Iic R) := b t - (t.val : ℝ) / R * b R
  have hu (b) : Continuous (U b) := by unfold U; fun_prop
  let q := TopologicalSpace.denseSeq (Set.Iic R)
  let E (n : ℕ) := {f : Set.Iic R → ℝ | ∀ i, |f (q i)| ≤ n}
  have hm (n) : MeasurableSet (E n) := by
    unfold E
    rw [Set.ofPred_forall]
    exact .iInter fun i ↦ measurableSet_le (by fun_prop) measurable_const
  have hpos : ∃ n, 0 < wienerReal (U ⁻¹' E n) := by
    by_contra! hn
    have hz := measure_iUnion_null (fun n ↦ nonpos_iff_eq_zero.mp (hn n))
    have hall : (⋃ n, U ⁻¹' E n) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro b
      obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn (hu b).continuousOn
      obtain ⟨n, hn⟩ := exists_nat_gt D
      exact Set.mem_iUnion.mpr ⟨n, fun i ↦ by
        simpa using (hD (q i) trivial).trans hn.le⟩
    simp [hall] at hz
  obtain ⟨n, hn⟩ := hpos
  refine ⟨n, fun a ↦ ?_⟩
  have hz : 0 < wienerReal ((fun b : C(ℝ≥0, ℝ) ↦ b R) ⁻¹' Set.Iio (a * R)) := by
    change 0 < wienerReal {b | b R < a * R}
    rw [(hB.hasLaw_eval R).measure_eq measurableSet_Iio]
    exact pos_of_ne_zero fun h ↦
      (isOpen_Iio.measure_pos volume Set.nonempty_Iio).ne'
        (gaussianReal_absolutelyContinuous' 0 hR.ne' h)
  have hi := (hB.indepFun_bridge hR).measure_inter_preimage_eq_mul
    (E n) _ (hm n) (measurableSet_Iio (a := a * R))
  refine lt_of_lt_of_le (lt_of_lt_of_eq (ENNReal.mul_pos hn.ne' hz.ne') hi.symm) (measure_mono ?_)
  rintro b ⟨hb, hba⟩
  refine ⟨(div_lt_iff₀ (by positivity : (0 : ℝ) < R)).mpr hba, fun x hx hxR ↦ ?_⟩
  have hall : ∀ t, |U b t| ≤ n := fun t ↦
    (TopologicalSpace.denseRange_denseSeq (Set.Iic R)).induction_on t
      (isClosed_le (hu b).abs continuous_const) hb
  have h := hall ⟨x.toNNReal, Real.toNNReal_le_iff_le_coe.mpr hxR⟩
  simpa [U, Real.coe_toNNReal _ hx, div_mul_eq_mul_div, ← mul_div_assoc] using h

/-! ### Comparison with a linear path -/

open Airy
open scoped ContDiff

/-- A path within D of a line of slope z costs at most twice the free energy plus a mass term. -/
@[blueprint "lem:tw-line"
  (title := /-- Continuous $Y$ within $D$ of $zx$ where $x>0$, $f(x)\ne0$, $f\in C_c^1$ -/)
  (statement := /-- For \cref{def:tw-energy,def:tw-mass}, $Q_Y\le2Q_0+(D^2+z)M$. -/)
  (proof := /-- Add $z(xf^2)'$, whose integral vanishes, and complete a square. -/)
  (latexEnv := "lemma")]
private theorem energy_le_of_near_line {Y f : ℝ → ℝ} (hY : Continuous Y)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) {D z : ℝ}
    (h : ∀ x : ℝ, 0 < x → f x ≠ 0 → |Y x - x * z| ≤ D) :
    energy Y f ≤ 2 * energy (fun _ ↦ 0) f + (D ^ 2 + z) * mass f := by
  let g (x : ℝ) := x * f x ^ 2
  have hg : ContDiff ℝ 1 g := contDiff_id.mul (hf.pow 2)
  have hsq : HasCompactSupport (fun x ↦ f x ^ 2) := by
    simp only [sq]
    exact hc.mul_left (f := f)
  have hgc : HasCompactSupport g := hsq.mul_left (f := id)
  have hz : ∫ x in Set.Ioi 0, deriv g x = 0 := by
    rw [hgc.integral_Ioi_deriv_eq hg]
    simp [g]
  let K (x : ℝ) := deriv f x ^ 2 + x * f x ^ 2
  let L (x : ℝ) := 2 * Y x * f x * deriv f x
  have hf' := hf.continuous_deriv le_rfl
  have hK : IntegrableOn K (Set.Ioi 0) := by
    have hkc : HasCompactSupport K := by
      apply HasCompactSupport.add _ hgc
      simp only [sq]
      exact hc.deriv.mul_left (f := deriv f)
    exact (((hf'.pow 2).add hg.continuous).integrable_of_hasCompactSupport hkc).integrableOn
  have hL : IntegrableOn L (Set.Ioi 0) := by
    have hlc : HasCompactSupport L := hc.deriv.mul_left (f := fun x ↦ 2 * Y x * f x)
    have hl : Continuous L := ((continuous_const.mul hY).mul hf.continuous).mul hf'
    exact (hl.integrable_of_hasCompactSupport hlc).integrableOn
  have hd : IntegrableOn (deriv g) (Set.Ioi 0) :=
    ((hg.continuous_deriv le_rfl).integrable_of_hasCompactSupport hgc.deriv).integrableOn
  have hm : IntegrableOn (fun x ↦ f x ^ 2) (Set.Ioi 0) :=
    ((hf.continuous.pow 2).integrable_of_hasCompactSupport hsq).integrableOn
  calc
    energy Y f = ∫ x in Set.Ioi 0, (K x - L x) + z * deriv g x := by
      rw [integral_add _ (hd.const_mul z), integral_const_mul, hz, mul_zero, add_zero]
      · rfl
      · exact hK.sub hL
    _ ≤ ∫ x in Set.Ioi 0, 2 * K x + (D ^ 2 + z) * f x ^ 2 := by
      refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi ?_
      · exact (hK.sub hL).add (hd.const_mul z)
      · exact (hK.const_mul 2).add (hm.const_mul (D ^ 2 + z))
      intro x hx
      have hdg := (hasDerivAt_id' x).mul (((hf.differentiable one_ne_zero x).hasDerivAt).pow 2)
      rw [show deriv g x = _ from hdg.deriv]
      have err : ((Y x - x * z) * f x) ^ 2 ≤ D ^ 2 * f x ^ 2 := by
        rw [mul_pow]
        by_cases hfx : f x = 0
        · simp [hfx]
        exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((h x hx hfx).trans (le_abs_self _)))
          (sq_nonneg _)
      norm_num [K, L]
      linarith only [err, sq_nonneg (deriv f x + (Y x - x * z) * f x),
        mul_nonneg (show 0 ≤ x from le_of_lt hx) (sq_nonneg (f x))]
    _ = 2 * energy (fun _ ↦ 0) f + (D ^ 2 + z) * mass f := by
      rw [integral_add (hK.const_mul 2) (hm.const_mul _), integral_const_mul, integral_const_mul]
      simp [K, energy, mass]

/-- A single bounded interval suffices for trial spaces at any prescribed index. -/
@[blueprint "lem:tw-trial"
  (title := /-- For each $k$ some $R>0,C$ work for continuous $Y$ within $D$ of $zx$ on $[0,R]$ -/)
  (statement := /-- Every $a\ge2C+D^2+z$ belongs to the cut in \cref{def:tw-below}. -/)
  (proof := /-- Choose smooth tests just above the free level by \cref{def:tw-level,lem:tw-cut,lem:tw-smooth}. Apply \cref{lem:tw-line} to each combination and use nonnegative mass (\cref{def:tw-combine,def:tw-energy,def:tw-mass}). -/)
  (latexEnv := "lemma")]
private theorem exists_interval_for_cut (k : ℕ) :
    ∃ R : ℝ≥0, 0 < R ∧ ∃ C : ℝ, ∀ {Y : ℝ → ℝ} {D z a : ℝ}, Continuous Y →
      (∀ x : ℝ, 0 ≤ x → x ≤ R → |Y x - x * z| ≤ D) →
      2 * C + D ^ 2 + z ≤ a → a ∈ below Y k := by
  let C := level (fun _ ↦ 0) k + 1
  have hfree : C ∈ below (fun _ ↦ 0) k := by
    rw [below_eq_Ioi continuous_const (A := 0) (by intro x y _ _ _; simp)]
    exact lt_add_one _
  rw [below_eq_smooth continuous_const] at hfree
  obtain ⟨f, hf, hq⟩ := hfree
  have hK := isCompact_iUnion (fun i ↦ show IsCompact (tsupport (f i)) from (hf i).2.1)
  obtain ⟨r, hr⟩ := hK.bddAbove
  let R := r.toNNReal + 1
  refine ⟨R, by unfold R; positivity, C, ?_⟩
  intro Y D z a hY hline ha
  rw [below_eq_smooth hY]
  refine ⟨f, hf, fun c hc ↦ ?_⟩
  have hs : Function.support (combine f c) ⊆ ⋃ i, tsupport (f i) := by
    intro x hx
    by_contra hn
    apply hx
    exact Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ <| by
      by_contra hi
      exact hn (Set.mem_iUnion.mpr ⟨i, subset_tsupport (f i) hi⟩)
  have hd : ContDiff ℝ 1 (combine f c) :=
    ContDiff.sum fun i _ ↦ contDiff_const.mul ((hf i).1.of_le (by simp))
  have hrR : r ≤ R := (Real.le_coe_toNNReal _).trans
    (NNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le_one))
  have hb := energy_le_of_near_line (D := D) (z := z) hY hd
    (.of_support_subset_isCompact hK hs) fun x hx hfx ↦
      hline x hx.le ((hr (hs hfx)).trans hrR)
  have hM : 0 ≤ mass (combine f c) := integral_nonneg fun _ ↦ sq_nonneg _
  linarith only [hb, hq c hc, mul_le_mul_of_nonneg_right ha hM]

/-! ### Upper support -/

/-- For positive `β`, every coordinate has unbounded upper support. -/
@[blueprint "lem:tw-ray-positive"
  (title := /-- Unbounded upper support for $\beta>0$ -/)
  (statement := /-- Under \cref{def:tw-law}, $P(X_j>t)>0$ for every $j<m$ and real $t$. -/)
  (proof := /-- Use \cref{lem:tw-borel} on \cref{def:tw-wiener,def:tw-points}. By \cref{lem:tw-bridge-slope,lem:tw-trial}, $-t$ lies in \cref{def:tw-below} with positive probability. Apply \cref{lem:tw-cut} to \cref{def:tw-level} on the growth event of \cref{def:tw-growth,lem:tw-ae-growth}. -/)
  (latexEnv := "lemma")]
theorem tracyWidom_setOf_lt_pos {β : ℝ} (hβ : 0 < β) {m : ℕ} (j : Fin m) (t : ℝ) :
    0 < tracyWidom β m {x | t < x j} := by
  let s := 2 / √β
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨R, hR, C, hcut⟩ := exists_interval_for_cut j.val
  obtain ⟨D, hD⟩ := exists_bridge_bound_for_all_slopes hR
  rw [tracyWidom, Measure.map_apply (measurable_airyPoints β m)
    (measurableSet_lt measurable_const (measurable_pi_apply j))]
  refine lt_of_lt_of_le (hD ((-t - (2 * C + (s * D) ^ 2)) / s)) (measure_mono_ae ?_)
  filter_upwards [ae_growth_wienerReal] with b hb
  rintro ⟨hz, hline⟩
  obtain ⟨A, hA⟩ := hb.2
  let Y (x : ℝ) := s * b x.toNNReal
  have hY : Continuous Y := continuous_const.mul (b.continuous.comp continuous_real_toNNReal)
  have hg : Growth (s ^ 3 * A) Y := by
    intro x y hx hy hxy
    unfold Y
    rw [← mul_sub, abs_mul, abs_of_pos hs, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA x y hx hy hxy) (by positivity)
  change t < -level Y j.val
  rw [← neg_lt_neg_iff, neg_neg]
  change -t ∈ Set.Ioi (level Y j.val)
  rw [← below_eq_Ioi hY hg]
  apply hcut (D := s * D) (z := s * (b R / R)) hY
  · intro x hx hxR
    unfold Y
    rw [mul_left_comm x s, ← mul_sub, abs_mul, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (hline x hx hxR) hs.le
  · linarith only [(lt_div_iff₀ hs).mp hz]

end ProbabilityTheory

end

end

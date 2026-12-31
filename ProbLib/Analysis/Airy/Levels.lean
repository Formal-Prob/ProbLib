/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import ProbLib.Analysis.Airy.Forms

import Architect
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Normed.Module.FiniteDimension
import ProbLib.Analysis.Airy.Noise

/-!
# Variational levels and their strict cuts

The strict cut is a nonempty open upper set for every continuous potential path.
Nodal tests give upper witnesses and the noise bound gives a lower bound under growth.
The cuts are also open in the path. Detecting unbounded cuts at negative integers
therefore gives measurability even on exceptional paths.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace Airy

variable {Y : ℝ → ℝ} {k : ℕ}

/-! ## Upper witnesses -/

/-- A family of nodal polygons has positive mass on every nonzero trial vector. -/
@[blueprint "lem:tw-nodal"
  (title := /-- Independent polygons -/)
  (statement := /-- In every dimension there are tests in \cref{def:tw-test} whose combinations have positive mass for every nonzero coefficient vector (\cref{def:tw-combine,def:tw-mass}). -/)
  (proof := /-- Use nodes in \cref{lem:tw-grid-test,lem:tw-grid-node,lem:tw-sum,lem:tw-pos} (\cref{def:tw-grid}). -/)
  (latexEnv := "lemma")]
private lemma exists_independent_tests (d : ℕ) :
    ∃ f : Fin d → ℝ → ℝ, (∀ i, IsTest (f i)) ∧ ∀ c, c ≠ 0 → 0 < mass (combine f c) := by
  classical
  let a (i : Fin d) : ℝ := i.val + 1
  let u (i : Fin d) (x : ℝ) := if x = a i then (1 : ℝ) else 0
  have hn (i j : Fin d) : grid 1 (u i) (a j) = u i (a j) := by
    simpa [a] using grid_node one_pos (u i) (j.val + 1)
  have hf (i) : IsTest (grid 1 (u i)) := by
    apply (grid_isTest one_pos (u i) (R := a i + 1) ?_ ?_).1
    · intro x hx
      have h : x < a i := hx.trans_lt (by unfold a; positivity)
      simp [u, h.ne]
    · intro x hx
      have h : x ≠ a i := by linarith
      simp [u, h]
  refine ⟨_, hf, fun c hc ↦ (IsTest.combine hf c).mass_pos fun he ↦ hc ?_⟩
  funext j
  have h := congrFun he (a j)
  simp only [combine, hn, u, a, add_left_inj, Nat.cast_inj, Fin.val_inj,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  exact h

/-- Every index has a finite upper witness, even without a growth bound. -/
@[blueprint "lem:tw-nonempty"
  (title := /-- Upper witnesses -/)
  (statement := /-- For continuous paths, \cref{def:tw-below} is nonempty at every index. -/)
  (proof := /-- Choose independent tests by \cref{lem:tw-nodal}. Express the energy and mass of combinations as quadratic forms by \cref{lem:tw-lip,lem:tw-Q,lem:tw-M} and bound the quotient on the sphere by \cref{lem:tw-unit} (\cref{def:tw-combine,def:tw-energy,def:tw-energy-array,def:tw-mass,def:tw-mass-array,def:tw-quad,def:tw-test}). -/)
  (latexEnv := "lemma")]
private lemma below_nonempty (hY : Continuous Y) (k : ℕ) : (below Y k).Nonempty := by
  obtain ⟨f, hf, hi⟩ := exists_independent_tests (k + 1)
  have hm := mass_combine (fun i ↦ (hf i).1) (fun i ↦ (hf i).2.1)
  have he := energy_combine hY.locallyIntegrable (fun i ↦ (hf i).2.1) (fun i ↦ (hf i).lipschitz)
  have hp (c) (hc : c ∈ sphere (0 : Fin (k + 1) → ℝ) 1) : 0 < quad (massMatrix f) c := by
    rw [← hm]
    exact hi c (by rintro rfl; simp at hc)
  have cont (M : Fin (k + 1) → Fin (k + 1) → ℝ) : Continuous (quad M) := by
    unfold quad
    fun_prop
  obtain ⟨B, hb⟩ := (isCompact_sphere _ _).bddAbove_image
    ((cont (energyMatrix Y f)).continuousOn.div (cont (massMatrix f)).continuousOn
      (fun c hc ↦ (hp c hc).ne'))
  refine ⟨B + 1, f, hf, fun c hc ↦ ?_⟩
  rw [hm, he]
  refine quad_lt_of_sphere (fun v hv ↦ ?_) c hc
  exact (div_lt_iff₀ (hp v hv)).mp ((hb (mem_image_of_mem _ hv)).trans_lt (by linarith))

/-- Increasing a strict threshold preserves every witness. -/
@[blueprint "lem:tw-upper"
  (title := /-- Upper cuts -/)
  (statement := /-- The sets in \cref{def:tw-below} are upper sets. -/)
  (proof := /-- For each test combination the energy stays fixed and the mass is nonnegative (\cref{def:tw-combine,def:tw-energy,def:tw-mass,def:tw-test}). -/)
  (latexEnv := "lemma")]
private lemma isUpperSet_below (Y : ℝ → ℝ) (k : ℕ) : IsUpperSet (below Y k) := by
  rintro a b hab ⟨f, hf, h⟩
  exact ⟨f, hf, fun c hc ↦ (h c hc).trans_le
    (mul_le_mul_of_nonneg_right hab (integral_nonneg fun _ ↦ sq_nonneg _))⟩

/-! ## Open cuts -/

/-- Joint continuity of a family of paths makes every energy entry continuous. -/
@[blueprint "lem:tw-Econt"
  (title := /-- Dependence on the path -/)
  (statement := /-- For fixed tests of \cref{def:tw-test}, jointly continuous paths give continuous entries in \cref{def:tw-energy-array}. -/)
  (proof := /-- Integrate on the support via \cref{lem:tw-lip,lem:tw-weighted,lem:tw-entry-int}. -/)
  (latexEnv := "lemma")]
private lemma continuous_energyMatrix {X : Type*} [TopologicalSpace X] {V : X → ℝ → ℝ}
    (hv : Continuous (Function.uncurry V)) {d : ℕ} {f : Fin d → ℝ → ℝ}
    (hf : ∀ i, IsTest (f i)) : Continuous fun p ↦ energyMatrix (V p) f := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  obtain ⟨K, hl⟩ := (hf i).lipschitz
  obtain ⟨L, hr⟩ := (hf j).lipschitz
  let w (p : X) (x : ℝ) := 2 * V p x * f i x
  have hw : Continuous (Function.uncurry w) :=
    (continuous_const.mul hv).mul ((hf i).1.comp continuous_snd)
  have hi : IntegrableOn (deriv (f j)) (tsupport (f i)) (volume.restrict (Ioi 0)) :=
    Measure.integrableOn_of_bounded (hf i).2.1.isCompact.measure_lt_top.ne
      (measurable_deriv _).aestronglyMeasurable (M := L)
      (ae_of_all _ fun _ ↦ norm_deriv_le_of_lipschitz hr)
  have hn : Continuous fun p ↦ ∫ x in Ioi (0 : ℝ), deriv (f j) x * w p x := by
    apply continuousOn_univ.mp
    exact continuousOn_integral_bilinear_of_locally_integrable_of_compact_support
      (ContinuousLinearMap.lsmul ℝ ℝ) (hf i).2.1.isCompact hw.continuousOn
      (fun _ x _ hx ↦ by simp [w, image_eq_zero_of_notMem_tsupport hx]) hi
  let g (x : ℝ) := deriv (f i) x * deriv (f j) x + x * f i x * f j x
  have hg : Integrable g := by
    simpa [g] using integrable_energy_entry (continuous_const (y := (0 : ℝ))).locallyIntegrable
      (hf i).2.1 hl hr
  refine (continuous_const (y := ∫ x in Ioi (0 : ℝ), g x) |>.sub hn).congr ?_
  intro p
  have hc : Continuous (fun x ↦ 2 * V p x) :=
    continuous_const.mul (hv.comp (continuous_const.prodMk continuous_id))
  have hw' := integrable_mul_deriv (hc.locallyIntegrable (μ := volume.restrict (Ioi 0)))
    (hf i).1 (hf i).2.1 hr
  change (∫ x in Ioi (0 : ℝ), g x) - (∫ x in Ioi (0 : ℝ), deriv (f j) x * w p x) = _
  simp_rw [mul_comm (deriv (f j) _) (w p _)]
  exact (integral_sub hg.integrableOn hw').symm

/-- A strict cut is open simultaneously in any continuous path parameter and threshold. -/
@[blueprint "lem:tw-cut-open"
  (title := /-- Openness of cuts -/)
  (statement := /-- For continuous $V(p,x),t(p)$ the cut condition on $p$ is open (\cref{def:tw-below}). -/)
  (proof := /-- For fixed tests, express energy and mass by \cref{lem:tw-lip,lem:tw-Q,lem:tw-M}. Apply \cref{lem:tw-open,lem:tw-Econt} and take the union over families (\cref{def:tw-combine,def:tw-energy,def:tw-energy-array,def:tw-mass,def:tw-mass-array,def:tw-quad,def:tw-test}). -/)
  (latexEnv := "lemma")]
private lemma isOpen_below {X : Type*} [TopologicalSpace X] {V : X → ℝ → ℝ} {t : X → ℝ}
    (hv : Continuous (Function.uncurry V)) (ht : Continuous t) (k : ℕ) :
    IsOpen {p | t p ∈ below (V p) k} := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨f, hf, h⟩
  have he (q : X) := energy_combine (Y := V q)
    (show Continuous (V q) from hv.comp (continuous_const.prodMk continuous_id)).locallyIntegrable
    (fun i ↦ (hf i).2.1) (fun i ↦ (hf i).lipschitz)
  have hm := mass_combine (fun i ↦ (hf i).1) (fun i ↦ (hf i).2.1)
  refine ⟨_, ?_, isOpen_quad_lt (continuous_energyMatrix hv hf)
    (continuous_const (y := massMatrix f)) ht, ?_⟩
  · intro q hq
    exact ⟨f, hf, fun c hc ↦ by rw [he q, hm]; exact hq c hc⟩
  · exact fun c hc ↦ by simpa only [he p, hm] using h c hc

/-! ## Real infima -/

/-- Whenever the cut is bounded below, its infimum is its excluded left endpoint. -/
@[blueprint "lem:tw-finite-cut"
  (title := /-- Finite lower endpoint -/)
  (statement := /-- For continuous $Y$ a bounded-below cut is the open ray above its infimum (\cref{def:tw-below,def:tw-level}). -/)
  (proof := /-- Use \cref{lem:tw-cut-open,lem:tw-upper,lem:tw-nonempty} and the infimum. -/)
  (latexEnv := "lemma")]
private lemma below_eq_Ioi_of_bddBelow (hY : Continuous Y) (hb : BddBelow (below Y k)) :
    below Y k = Ioi (level Y k) := by
  have ho : IsOpen (below Y k) :=
    isOpen_below (V := fun _ : ℝ ↦ Y) (hY.comp continuous_snd) continuous_id k
  ext t
  constructor
  · intro ht
    obtain ⟨a, b, ⟨ha, hb'⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds ht)
    obtain ⟨u, hau, hut⟩ := exists_between ha
    exact (csInf_le hb (hs ⟨hau, hut.trans hb'⟩)).trans_lt hut
  · intro ht
    obtain ⟨u, hu, hut⟩ := exists_lt_of_csInf_lt (below_nonempty hY k) ht
    exact (isUpperSet_below Y k).Ioi_subset hu hut

/-- A uniform lower form bound gives a lower bound on every strict cut. -/
@[blueprint "lem:tw-cut-bound"
  (title := /-- Coercivity -/)
  (statement := /-- For measurable $Y$ with \cref{def:tw-growth}, every cut in \cref{def:tw-below} is bounded below. -/)
  (proof := /-- Use \cref{lem:tw-noise,lem:tw-split,lem:tw-local,lem:tw-sum} on a nonzero coefficient vector (\cref{def:tw-combine,def:tw-energy,def:tw-mass,def:tw-test}). -/)
  (latexEnv := "lemma")]
private lemma bddBelow_below {A : ℝ} (hm : Measurable Y) (hA : Growth A Y) (k : ℕ) :
    BddBelow (below Y k) := by
  obtain ⟨C, _, hc⟩ := exists_noise_bound A (1 / 2) (by norm_num)
  refine ⟨-C, ?_⟩
  rintro t ⟨f, hf, h⟩
  let g := combine f 1
  have hg : IsTest g := IsTest.combine hf 1
  have ht : energy Y g < t * mass g := h 1 one_ne_zero
  have hn := (le_abs_self _).trans (hc hm hA hg)
  have he : energy Y g = energy (fun _ ↦ 0) g -
      ∫ x in Ioi (0 : ℝ), 2 * Y x * g x * deriv g x := by
    exact hg.energy_eq_sub (hA.locallyIntegrable hm)
  have hp : 0 ≤ energy (fun _ ↦ 0) g := by
    simp only [energy, mul_zero, zero_mul, sub_zero]
    exact integral_nonneg_of_ae (ae_restrict_mem measurableSet_Ioi |>.mono fun x hx ↦
      add_nonneg (sq_nonneg _) (mul_nonneg hx.le (sq_nonneg _)))
  have hm' : 0 ≤ mass g := integral_nonneg fun _ ↦ sq_nonneg _
  by_contra! hlt
  linarith [mul_le_mul_of_nonneg_right hlt.le hm']

/-- For continuous paths of controlled growth the strict cut detects the level exactly. -/
@[blueprint "lem:tw-cut"
  (title := /-- Finiteness of the levels -/)
  (statement := /-- For continuous $Y$ with \cref{def:tw-growth}, the cut \cref{def:tw-below} is the open ray above \cref{def:tw-level}. -/)
  (proof := /-- Apply \cref{lem:tw-finite-cut,lem:tw-cut-bound}. -/)
  (latexEnv := "lemma")]
theorem below_eq_Ioi {Y : ℝ → ℝ} {A : ℝ} (hY : Continuous Y) (hA : Growth A Y)
    (k : ℕ) : below Y k = Set.Ioi (level Y k) :=
  below_eq_Ioi_of_bddBelow hY (bddBelow_below hY.measurable hA k)

/-- Dropping trial functions preserves the strict bound. -/
@[blueprint "lem:tw-cut-anti"
  (title := /-- Nested cuts -/)
  (statement := /-- The cuts in \cref{def:tw-below} decrease with the index. -/)
  (proof := /-- Extend each coefficient vector by zeros, preserving the energy and mass of the combination (\cref{def:tw-combine,def:tw-energy,def:tw-mass,def:tw-test}). -/)
  (latexEnv := "lemma")]
private lemma antitone_below (Y : ℝ → ℝ) : Antitone (below Y) := by
  apply antitone_nat_of_succ_le
  rintro k t ⟨f, hf, h⟩
  refine ⟨fun i ↦ f i.castSucc, fun i ↦ hf _, fun c hc ↦ ?_⟩
  let v : Fin (k + 2) → ℝ := Fin.snoc c 0
  have hv : v ≠ 0 := by
    intro he
    apply hc
    funext i
    simpa [v] using congrFun he i.castSucc
  have he : combine f v = combine (fun i ↦ f i.castSucc) c := by
    funext x
    rw [combine, Fin.sum_univ_castSucc]
    simp [v, combine]
  simpa only [he] using h v hv

/-- Levels increase between any two indices for which the lower cut is bounded below
and the higher cut is nonempty. -/
@[blueprint "lem:tw-level-mono"
  (title := /-- Ordering of finite levels -/)
  (statement := /-- If $k\le l$, the $k$-cut is bounded below and the $l$-cut is nonempty, then $\Lambda_k\le\Lambda_l$ (\cref{def:tw-below,def:tw-level}). -/)
  (proof := /-- Apply infimum monotonicity to \cref{lem:tw-cut-anti}. -/)
  (latexEnv := "lemma")]
private theorem level_le_level {l : ℕ} (hkl : k ≤ l) (hb : BddBelow (below Y k))
    (hne : (below Y l).Nonempty) : level Y k ≤ level Y l :=
  csInf_le_csInf hb hne (antitone_below Y hkl)

/-! ## Exceptional paths -/

/-- An unbounded upper set contains every negative integer, and conversely. -/
@[blueprint "lem:tw-unbounded"
  (title := /-- Detection at integers -/)
  (statement := /-- The cut has no lower bound iff it contains all $-n$ for natural $n$ (\cref{def:tw-below}). -/)
  (proof := /-- Use \cref{lem:tw-upper} and the Archimedean property. -/)
  (latexEnv := "lemma")]
private lemma unbounded_iff (Y : ℝ → ℝ) (k : ℕ) :
    ¬ BddBelow (below Y k) ↔ ∀ n : ℕ, -(n : ℝ) ∈ below Y k := by
  rw [not_bddBelow_iff]
  constructor
  · intro h n
    obtain ⟨t, ht, hlt⟩ := h (-n)
    exact (isUpperSet_below Y k).Ioi_subset ht hlt
  · intro h x
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    exact ⟨-n, h n, by linarith⟩

/-- Measurability includes paths where the real infimum convention gives zero. -/
@[blueprint "lem:tw-measurable"
  (title := /-- Measurable levels -/)
  (statement := /-- For a fixed scale and index, \cref{def:tw-level} of the scaled continuous path is Borel. -/)
  (proof := /-- Split via \cref{lem:tw-cut-open,lem:tw-unbounded,lem:tw-finite-cut} (\cref{def:tw-below}). -/)
  (latexEnv := "lemma")]
theorem measurable_level (s : ℝ) (k : ℕ) :
    Measurable fun b : C(ℝ≥0, ℝ) ↦ level (fun x ↦ s * b x.toNNReal) k := by
  let V (b : C(ℝ≥0, ℝ)) (x : ℝ) := s * b x.toNNReal
  have hv : Continuous (Function.uncurry V) :=
    continuous_const.mul (continuous_fst.eval (continuous_real_toNNReal.comp continuous_snd))
  have hu (t : ℝ) : MeasurableSet {b | t ∈ below (V b) k} :=
    (isOpen_below hv continuous_const k).measurableSet
  let D := {b | ¬ BddBelow (below (V b) k)}
  have hd : MeasurableSet D := by
    have he : D = ⋂ n : ℕ, {b | -(n : ℝ) ∈ below (V b) k} := by
      ext b
      simp only [D, mem_ofPred_eq, unbounded_iff, mem_iInter]
    rw [he]
    exact MeasurableSet.iInter fun n ↦ hu _
  apply measurable_of_Iio
  intro t
  have he : (fun b ↦ level (V b) k) ⁻¹' Iio t =
      ({b | t ∈ below (V b) k} \ D) ∪ (D ∩ {b | (0 : ℝ) < t}) := by
    ext b
    by_cases h : BddBelow (below (V b) k)
    · have hc : Continuous (V b) := hv.comp (continuous_const.prodMk continuous_id)
      simp [D, below_eq_Ioi_of_bddBelow hc h, bddBelow_Ioi]
    · have hz : level (V b) k = 0 := Real.sInf_of_not_bddBelow h
      simp [D, h, hz]
  change MeasurableSet ((fun b ↦ level (V b) k) ⁻¹' Iio t)
  rw [he]
  exact ((hu t).diff hd).union (hd.inter (by by_cases h : 0 < t <;> simp [h]))

end Airy

end

end

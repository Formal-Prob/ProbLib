/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Operator.Airy.Comparison

import Architect
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sampling a finite polygon family

Sample each test at the interior nodes and join the samples by chords.
Off the finitely many knots the chord eventually agrees locally with the test.
Uniform slope bounds give dominated convergence even when the coefficients vary.
Compactness of the coefficient sphere then preserves a strict trial inequality.

## Tags

Tracy–Widom law, stochastic Airy operator, soft edge
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Airy

variable {d N : ℕ} {f : Fin d → ℝ → ℝ} {S : ℝ}

/-! ## Common support and slopes -/

/-- Take the interior values at grid points. The vector is empty at size zero. -/
-- leanbrowse: supporting = Sampling
@[blueprint "def:tw-sample"
  (title := /-- Sampling -/)
  (statement := /-- Sample at $(i+1)h$ for $i<N$ with \cref{def:tw-mesh}. -/)]
def sample (N : ℕ) (g : ℝ → ℝ) (i : Fin N) : ℝ := g ((↑(i.val + 1 : ℕ) : ℝ) * mesh N)

/-- A finite family of tests has a common positive support radius. -/
@[blueprint "lem:tw-support"
  (title := /-- Support radius -/)
  (statement := /-- For finitely many \cref{def:tw-test} all \cref{def:tw-combine} vanish past some $S>0$. -/)
  (proof := /-- Bound the finite union of the supports. -/)
  (latexEnv := "lemma")]
private theorem support_radius (hf : ∀ i, IsTest (f i)) :
    ∃ S : ℝ, 0 < S ∧ ∀ c x, S < x → combine f c x = 0 := by
  obtain ⟨R, hR⟩ := (isCompact_iUnion (fun i ↦ (hf i).2.1.isCompact)).bddAbove
  refine ⟨|R| + 1, by positivity, fun c x hx ↦ Finset.sum_eq_zero fun i _ ↦ ?_⟩
  have hi : x ∉ tsupport (f i) := fun h ↦
    (not_le.mpr hx) ((hR (mem_iUnion.mpr ⟨i, h⟩)).trans (by linarith [le_abs_self R]))
  rw [image_eq_zero_of_notMem_tsupport hi, mul_zero]

/-- Between common knots every trial is affine, with slope continuous in its coefficients. -/
@[blueprint "lem:tw-affine-family"
  (title := /-- Common knots -/)
  (statement := /-- A finite family of \cref{def:tw-test} has a finite knot set outside which \cref{def:tw-combine} is affine on each interval with continuously varying slope and intercept. -/)
  (proof := /-- Take the union and sum the affine coefficients. -/)
  (latexEnv := "lemma")]
private theorem affine_family (hf : ∀ i, IsTest (f i)) :
    ∃ s : Finset ℝ, ∀ a b : ℝ, a < b → (∀ x ∈ Ioo a b, x ∉ s) →
      ∃ p q : (Fin d → ℝ) → ℝ, Continuous p ∧ Continuous q ∧
        ∀ c x, x ∈ Icc a b → combine f c x = p c * x + q c := by
  classical
  choose s hs using fun i ↦ (hf i).2.2.2
  refine ⟨Finset.univ.biUnion s, fun a b hab hk ↦ ?_⟩
  choose p q hp using fun i ↦ hs i a b hab (fun x hx hi ↦
    hk x hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩))
  refine ⟨fun c ↦ ∑ i, c i * p i, fun c ↦ ∑ i, c i * q i, by fun_prop, by fun_prop,
    fun c x hx ↦ ?_⟩
  simp only [combine, fun i ↦ hp i x hx, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

/-- On a fixed interval trial functions with unit coefficients have a common slope bound. -/
@[blueprint "lem:tw-slope"
  (title := /-- Common slope bound -/)
  (statement := /-- On $[a,b]$ a family \cref{def:tw-combine} affine between finitely many knots with slopes continuous in the coefficients is uniformly Lipschitz on the coefficient sphere. -/)
  (proof := /-- Induct on the knots, splitting the interval at an interior knot and adding the two estimates. -/)
  (latexEnv := "lemma")]
private theorem slope_bound (s : Finset ℝ) {a b : ℝ}
    (ha : ∀ l r : ℝ, a ≤ l → r ≤ b → l < r → (∀ x ∈ Ioo l r, x ∉ s) →
      ∃ p q : (Fin d → ℝ) → ℝ, Continuous p ∧ Continuous q ∧
        ∀ c x, x ∈ Icc l r → combine f c x = p c * x + q c) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ c : Fin d → ℝ, ‖c‖ = 1 → ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      |combine f c y - combine f c x| ≤ L * (y - x) := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty =>
    by_cases hab : a < b
    · obtain ⟨p, q, hp, _, he⟩ := ha a b le_rfl le_rfl hab (by simp)
      obtain ⟨L, hL⟩ := (isCompact_sphere (0 : Fin d → ℝ) 1).exists_bound_of_continuousOn
        hp.continuousOn
      refine ⟨|L|, abs_nonneg _, fun c hc x y hx hxy hy ↦ ?_⟩
      have hl := hL c (by simpa [Metric.mem_sphere])
      rw [he c y ⟨hx.trans hxy, hy⟩, he c x ⟨hx, hxy.trans hy⟩, add_sub_add_right_eq_sub,
        ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _ ▸ hl : |p c| ≤ L).trans
        (le_abs_self L)) (sub_nonneg.mpr hxy)
    exact ⟨0, le_rfl, fun c _ x y hx hxy hy ↦ by rw [show y = x by linarith]; simp⟩
  | @insert t s _ ih =>
    have sub (l r : ℝ) (hl : a ≤ l) (hr : r ≤ b) (ht : r ≤ t ∨ t ≤ l) :=
      ih (a := l) (b := r) fun x y hx hy hxy hk ↦ ha x y (hl.trans hx) (hy.trans hr) hxy
        fun z hz h ↦ (Finset.mem_insert.mp h).elim (fun hzt ↦ by
          rcases ht with h | h <;> linarith [hz.1, hz.2]) (hk z hz)
    by_cases hta : t ≤ a
    · exact sub a b le_rfl le_rfl (.inr hta)
    by_cases htb : b ≤ t
    · exact sub a b le_rfl le_rfl (.inl htb)
    obtain ⟨L, hl, hL⟩ := sub a t le_rfl (by linarith) (.inl le_rfl)
    obtain ⟨R, hr, hR⟩ := sub t b (by linarith) le_rfl (.inr le_rfl)
    refine ⟨L + R, by positivity, fun c hc x y hx hxy hy ↦ ?_⟩
    by_cases hyt : y ≤ t
    · exact (hL c hc x y hx hxy hyt).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr) (sub_nonneg.mpr hxy))
    by_cases htx : t ≤ x
    · exact (hR c hc x y htx hxy hy).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hl) (sub_nonneg.mpr hxy))
    refine (abs_sub_le _ (combine f c t) _).trans ?_
    have xt := (not_le.mp htx).le
    have ty := (not_le.mp hyt).le
    linarith only [hR c hc t y le_rfl ty hy, hL c hc x t hx xt le_rfl,
      mul_nonneg hl (sub_nonneg.mpr ty), mul_nonneg hr (sub_nonneg.mpr xt)]

/-! ## Chords of samples -/

/-- The padded samples agree with the trial even after the grid. -/
@[blueprint "lem:tw-sample-node"
  (title := /-- Sample extension -/)
  (statement := /-- If $Nh>S$, \cref{def:tw-combine} of \cref{def:tw-test} vanishes past $S$ and $h>0$, \cref{def:tw-node} of \cref{def:tw-sample} gives the test value at every node (\cref{def:tw-mesh}). -/)
  (proof := /-- At zero use the boundary condition, and past the grid use the support condition. -/)
  (latexEnv := "lemma")]
private theorem sample_node (hf : ∀ i, IsTest (f i)) (hh : 0 < mesh N)
    (hS : S < N * mesh N) (hs : ∀ c x, S < x → combine f c x = 0)
    (c : Fin d → ℝ) (i : ℕ) :
    node (sample N (combine f c)) i = combine f c (i * mesh N) := by
  cases i with
  | zero => simp [node, combine, fun j ↦ (hf j).2.2.1 0 le_rfl]
  | succ i =>
    by_cases hi : i < N
    · simp [node, hi, sample]
    have hle : N ≤ i + 1 := by omega
    rw [node, dite_eq_right hi, hs c _ (hS.trans_le (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hle) hh.le))]

/-- Almost every positive point avoids the nodes at every size. -/
@[blueprint "lem:tw-open-cells"
  (title := /-- Almost every point -/)
  (statement := /-- For almost every positive $x$, whenever $x<Nh$ and $h>0$ it lies inside some cell of \cref{def:tw-mesh}. -/)
  (proof := /-- Exclude the countably many nodes and take the floor of $x/h$. -/)
  (latexEnv := "lemma")]
private theorem open_cells :
    ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), ∀ N : ℕ, 0 < mesh N → x < N * mesh N →
      ∃ i ≤ N, x ∈ Ioo (i * mesh N) (i * mesh N + mesh N) := by
  have avoid : ∀ᵐ x : ℝ ∂volume, ∀ n i : ℕ, x ≠ i * mesh n := by
    refine ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun i ↦ ?_
    simp [ae_iff]
  filter_upwards [ae_restrict_of_ae avoid, ae_restrict_mem measurableSet_Ioi] with x hx hx'
  intro n hh hn
  have hx0 := div_nonneg (le_of_lt hx') hh.le
  let i := ⌊x / mesh n⌋₊
  have hi : i < n := (Nat.floor_lt hx0).mpr ((div_lt_iff₀ hh).mpr hn)
  refine ⟨i, hi.le, lt_of_le_of_ne ((le_div_iff₀ hh).mp (Nat.floor_le hx0)) (hx n i).symm, ?_⟩
  simpa [i, add_mul] using (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x / mesh n))

/-- For convergent coefficients, sampled chords and their derivatives converge almost everywhere. -/
@[blueprint "lem:tw-sample-conv"
  (title := /-- Pointwise convergence -/)
  (statement := /-- For a finite test family, diverging sizes and convergent coefficients, \cref{def:tw-chord} of \cref{def:tw-sample} converges with derivative almost everywhere to the limiting \cref{def:tw-combine} (\cref{def:tw-mesh,def:tw-test}). -/)
  (proof := /-- Away from \cref{lem:tw-affine-family} knots apply \cref{lem:tw-open-cells,lem:tw-sample-node,lem:tw-chord-cell,lem:tw-chord-deriv,lem:tw-mesh-limit,lem:tw-grid-limit,lem:tw-mesh-pos} (\cref{def:tw-node}). -/)
  (latexEnv := "lemma")]
private theorem sample_conv (hf : ∀ i, IsTest (f i))
    (hs : ∀ c x, S < x → combine f c x = 0)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {c : ℕ → Fin d → ℝ} {v : Fin d → ℝ} (hc : Tendsto c atTop (𝓝 v)) :
    let g := fun l ↦ chord (mesh (N l)) (sample (N l) (combine f (c l)))
    ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0),
      Tendsto (fun l ↦ g l x) atTop (𝓝 (combine f v x)) ∧
      Tendsto (fun l ↦ deriv (g l) x) atTop (𝓝 (deriv (combine f v) x)) := by
  intro g
  obtain ⟨s, ha⟩ := affine_family hf
  have avoid : ∀ᵐ x : ℝ ∂volume, x ∉ (s : Set ℝ) := by
    simpa [ae_iff] using s.finite_toSet.measure_zero volume
  filter_upwards [open_cells, ae_restrict_of_ae avoid] with x hx ht
  obtain ⟨ε, he, hsub⟩ := Metric.mem_nhds_iff.mp (s.finite_toSet.isClosed.isOpen_compl.mem_nhds ht)
  obtain ⟨p, q, hp, hq, hline⟩ := ha (x - ε) (x + ε) (by linarith) fun y hy ↦
    hsub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have hd : deriv (combine f v) x = p v := by
    have h := ((hasDerivAt_id' x).const_mul (p v)).add_const (q v)
    rw [mul_one] at h
    exact (h.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds (show x - ε < x by linarith) (show x < x + ε by linarith)]
        with y hy using hline v y (Ioo_subset_Icc_self hy))).deriv
  have hsame : ∀ᶠ l in atTop, g l x = p (c l) * x + q (c l) ∧ deriv (g l) x = p (c l) := by
    filter_upwards [hN.eventually (eventually_gt_atTop 0),
      (tendsto_mesh.comp hN).eventually (gt_mem_nhds he),
      (tendsto_mul_mesh_atTop.comp hN).eventually (eventually_gt_atTop (max S x))] with l hn hl hr
    have hh := mesh_pos hn
    change mesh (N l) < ε at hl
    change max S x < (N l : ℝ) * mesh (N l) at hr
    obtain ⟨i, hi, hi'⟩ := hx _ hh ((max_lt_iff.mp hr).2)
    have hn' := sample_node hf hh ((max_lt_iff.mp hr).1) hs (c l)
    have hleft : (i : ℝ) * mesh (N l) ∈ Icc (x - ε) (x + ε) :=
      ⟨by linarith [hi'.2], by linarith [hi'.1]⟩
    have hright : (↑(i + 1 : ℕ) : ℝ) * mesh (N l) ∈ Icc (x - ε) (x + ε) := by
      push_cast
      constructor <;> linarith [hi'.1, hi'.2]
    unfold g
    rw [chord_deriv hh _ i hi', chord_cell hh _ i (Ioo_subset_Icc_self hi'),
      hn', hn', hline _ _ hleft, hline _ _ hright]
    push_cast
    constructor <;> field_simp <;> ring
  rw [hd, hline v x ⟨by linarith, by linarith⟩]
  have htend := (hp.tendsto v).comp hc
  exact ⟨((htend.mul_const x).add ((hq.tendsto v).comp hc)).congr'
    (hsame.mono fun _ h ↦ h.1.symm), htend.congr' (hsame.mono fun _ h ↦ h.2.symm)⟩

/-- Interpolation enlarges support by at most one mesh. -/
@[blueprint "lem:tw-supported-below-chord"
  (title := /-- Interpolated support -/)
  (statement := /-- Under \cref{def:tw-supported-below}, if $0<h\le1$ then \cref{def:tw-chord} and its derivative vanish after $S+1$ (\cref{def:tw-mesh}). -/)
  (proof := /-- The test of \cref{def:tw-test} from \cref{lem:tw-chord-support} vanishes on a neighborhood. -/)
  (latexEnv := "lemma")]
private theorem chord_eq_zero_and_deriv_eq_zero_of_isSupportedBelow (hh : 0 < mesh N)
    (h1 : mesh N ≤ 1) {u : Fin N → ℝ} (hu : IsSupportedBelow S u) {x : ℝ} (hx : S + 1 < x) :
    chord (mesh N) u x = 0 ∧ deriv (chord (mesh N) u) x = 0 := by
  have he : chord (mesh N) u =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    change S + 1 < y at hy
    exact (chord_support hh hu).2 y (by linarith)
  exact ⟨he.eq_of_nhds, by rw [he.deriv_eq]; simp⟩

/-- Sampled unit trials and slopes are uniformly bounded with common bounded support. -/
@[blueprint "lem:tw-sample-bounds"
  (title := /-- Uniform domination -/)
  (statement := /-- For positive radius $S$, trials supported through $S$, $0<h\le1$ and $Nh>S+1$, sampled chords and slopes are uniformly bounded almost everywhere for unit coefficients and vanish after $S+1$ (\cref{def:tw-mesh,def:tw-test,def:tw-combine,def:tw-chord,def:tw-sample}). -/)
  (proof := /-- Bound the difference quotients by the common slope bound and use the value at zero. Apply \cref{lem:tw-affine-family,lem:tw-slope,lem:tw-supported-below-chord,lem:tw-sample-node,lem:tw-open-cells,lem:tw-chord-cell,lem:tw-chord-deriv} (\cref{def:tw-node}). -/)
  (latexEnv := "lemma")]
private theorem sample_bounds (hf : ∀ i, IsTest (f i)) (hS : 0 < S)
    (hs : ∀ c x, S < x → combine f c x = 0) :
    ∃ B : ℝ, ∀ {N : ℕ}, 0 < mesh N → mesh N ≤ 1 → S + 1 < N * mesh N →
      ∀ c : Fin d → ℝ, ‖c‖ = 1 →
      let g := chord (mesh N) (sample N (combine f c))
      ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0),
        (x ≤ S + 1 → |g x| ≤ B ∧ |deriv g x| ≤ B) ∧
        (S + 1 < x → g x = 0 ∧ deriv g x = 0) := by
  obtain ⟨s, ha⟩ := affine_family hf
  obtain ⟨L, hl, hL⟩ := slope_bound (f := f) (a := 0) (b := S + 2) s fun a b _ _ ↦ ha a b
  refine ⟨L * (S + 2), fun {n} hh h1 hn c hc ↦ ?_⟩
  intro g
  have hv := sample_node hf hh (by linarith : S < n * mesh n) hs c
  filter_upwards [open_cells] with x hx
  refine ⟨fun h ↦ ?_, fun ht ↦
    chord_eq_zero_and_deriv_eq_zero_of_isSupportedBelow hh h1
      (fun i hi ↦ (hv i).trans (hs c _ hi)) ht⟩
  obtain ⟨i, hi, hi'⟩ := hx n hh (h.trans_lt hn)
  let a := i * mesh n
  have h0 : 0 ≤ a := by unfold a; positivity
  have hx' : x ∈ Ioo a (a + mesh n) := hi'
  have hu : a + mesh n ≤ S + 2 := by linarith [hx'.1]
  have hv0 := hL c hc 0 a le_rfl h0 (by linarith)
  have hz : combine f c 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [(hf i).2.2.1 _ le_rfl, mul_zero]
  rw [hz, sub_zero, sub_zero] at hv0
  have hd : |(combine f c (a + mesh n) - combine f c a) / mesh n| ≤ L := by
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    simpa using hL c hc a (a + mesh n) h0 (by linarith) hu
  have hn' : (↑(i + 1 : ℕ) : ℝ) * mesh n = a + mesh n := by unfold a; push_cast; ring
  unfold g
  rw [chord_deriv hh _ i hi', chord_cell hh _ i (Ioo_subset_Icc_self hi'), hv, hv, hn']
  refine ⟨(abs_add_le _ _).trans ?_, hd.trans (by nlinarith)⟩
  rw [abs_mul, abs_of_pos (sub_pos.mpr hi'.1)]
  exact (add_le_add hv0 (mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hx'.1.le))).trans
    (by nlinarith)

/-! ## Convergence on the coefficient sphere -/

/-- Integrals of continuous densities converge along sampled unit trials. -/
@[blueprint "lem:tw-sample-integral"
  (title := /-- Convergence of local functionals -/)
  (statement := /-- With convergent unit coefficients, diverging sizes and a continuous density vanishing at zero value and slope, the half-line integral on the sampled test chords converges to that on the limiting trial (\cref{def:tw-mesh,def:tw-test,def:tw-combine,def:tw-chord,def:tw-sample}). -/)
  (proof := /-- Apply dominated convergence using \cref{lem:tw-sample-bounds,lem:tw-sample-conv,lem:tw-support,lem:tw-chord-test,lem:tw-mesh-pos,lem:tw-mesh-limit,lem:tw-grid-limit}. -/)
  (latexEnv := "lemma")]
private theorem sample_integral (hf : ∀ i, IsTest (f i))
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {c : ℕ → Fin d → ℝ} {v : Fin d → ℝ} (hc : Tendsto c atTop (𝓝 v)) (h1 : ∀ l, ‖c l‖ = 1)
    (F : ℝ × ℝ × ℝ → ℝ) (hF : Continuous F) (hz : ∀ x, F (x, 0, 0) = 0) :
    let g := fun l ↦ chord (mesh (N l)) (sample (N l) (combine f (c l)))
    Tendsto (fun l ↦ ∫ x in Ioi (0 : ℝ), F (x, g l x, deriv (g l) x)) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), F (x, combine f v x, deriv (combine f v) x))) := by
  intro g
  obtain ⟨S, hS, hs⟩ := support_radius hf
  obtain ⟨B, hb⟩ := sample_bounds hf hS hs
  obtain ⟨D, hd⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := S + 1) |>.prod
    ((isCompact_Icc (a := -B) (b := B)).prod (isCompact_Icc (a := -B) (b := B))))
      |>.exists_bound_of_continuousOn hF.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (Ioc 0 (S + 1) |>.indicator (fun _ ↦ D))
  · filter_upwards [hN.eventually (eventually_gt_atTop 0)] with l hl
    have hm : Measurable (g l) := (chord_test (mesh_pos hl) _).1.1.measurable
    apply Measurable.aestronglyMeasurable
    exact hF.measurable.comp (measurable_id.prodMk (hm.prodMk (measurable_deriv _)))
  · filter_upwards [hN.eventually (eventually_gt_atTop 0),
      (tendsto_mesh.comp hN).eventually (gt_mem_nhds zero_lt_one),
      (tendsto_mul_mesh_atTop.comp hN).eventually (eventually_gt_atTop (S + 1))] with l hl hh hn
    filter_upwards [hb (mesh_pos hl) hh.le hn _ (h1 l), ae_restrict_mem measurableSet_Ioi]
      with x hx hx'
    by_cases h : x ≤ S + 1
    · rw [indicator_of_mem (show x ∈ Ioc 0 (S + 1) from ⟨hx', h⟩)]
      exact hd _ ⟨⟨le_of_lt hx', h⟩, abs_le.mp (hx.1 h).1, abs_le.mp (hx.1 h).2⟩
    · obtain ⟨hu, hv⟩ := hx.2 (not_le.mp h)
      simp only [g, hu, hv, hz, norm_zero, indicator_of_notMem
        (show x ∉ Ioc 0 (S + 1) from fun h' ↦ h h'.2), le_refl]
  · apply Integrable.mono_measure _ Measure.restrict_le_self
    exact (integrableOn_const (by simp : volume (Ioc 0 (S + 1)) ≠ ⊤)).integrable_indicator
      measurableSet_Ioc
  · filter_upwards [sample_conv hf hs hN hc] with x hx
    exact (hF.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (hx.1.prodMk_nhds hx.2))

/-- A strict trial family retains its bound on all sampled unit combinations eventually. -/
@[blueprint "lem:tw-sample-strict"
  (title := /-- Preservation of strict trials -/)
  (statement := /-- For diverging sizes, continuous path and a fixed strict test family, eventually every unit combination of sampled chords satisfies the same strict energy bound (\cref{def:tw-mesh,def:tw-energy,def:tw-mass,def:tw-test,def:tw-combine,def:tw-chord,def:tw-sample}). -/)
  (proof := /-- Otherwise take a convergent subsequence on the sphere and pass to the limit twice by \cref{lem:tw-sample-integral}. -/)
  (latexEnv := "lemma")]
private theorem sample_strict {N : ℕ → ℕ} {Y : ℝ → ℝ} {a : ℝ}
    (hN : Tendsto N atTop atTop) (hY : Continuous Y) (hf : ∀ i, IsTest (f i))
    (ht : ∀ c, c ≠ 0 → energy Y (combine f c) < a * mass (combine f c)) :
    ∀ᶠ l in atTop, ∀ c : Fin d → ℝ, ‖c‖ = 1 →
      let g := chord (mesh (N l)) (sample (N l) (combine f c))
      energy Y g < a * mass g := by
  by_contra h
  have bad := frequently_atTop.mp (not_eventually.mp h)
  push Not at bad
  choose n hn c hc hbad using bad
  have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hunit (l : ℕ) : c l ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
    simpa [Metric.mem_sphere] using hc l
  obtain ⟨v, hv, φ, hφ, hv'⟩ := (isCompact_sphere _ _).tendsto_subseq hunit
  have hv0 : v ≠ 0 := by
    intro he
    simp [he] at hv
  have hseq := hN.comp (hn'.comp hφ.tendsto_atTop)
  have hconv := sample_integral hf hseq hv' (fun l ↦ hc (φ l))
  have hm := hconv (fun p ↦ p.2.1 ^ 2) (by fun_prop) (by simp)
  have he := hconv (fun p ↦ p.2.2 ^ 2 + p.1 * p.2.1 ^ 2 -
    2 * Y p.1 * p.2.1 * p.2.2) (by fun_prop) (by simp)
  exact (not_le.mpr (ht v hv0)) (le_of_tendsto_of_tendsto (hm.const_mul a) he
    (.of_forall fun l ↦ le_of_not_gt (hbad (φ l))))

/-- A continuous strict trial yields an eventual strict discrete trial at any higher threshold. -/
-- leanbrowse: supporting = Sampling trial spaces
@[blueprint "lem:tw-sample-upper"
  (title := /-- Sampling trial spaces -/)
  (statement := /-- For diverging controlled sizes with locally uniform convergence of the noise paths to continuous $Y$, a witness at $a<b$ eventually gives a strict lattice bound at $b$ for unit coefficients (\cref{def:tw-energy,def:tw-lattice-form,def:tw-mass,def:tw-noise-path,def:tw-controlled,def:tw-test,def:tw-combine,def:tw-row,def:tw-mass-grid,def:tw-sample}). -/)
  (proof := /-- Transfer the strict bound on the common support using \cref{lem:tw-sample-strict,lem:tw-transfer,lem:tw-support,lem:tw-sample-node,lem:tw-mesh-pos,lem:tw-grid-limit} (\cref{def:tw-mesh,def:tw-supported-below,def:tw-node,def:tw-chord}). -/)
  (latexEnv := "lemma")]
theorem sample_upper {N : ℕ → ℕ} {r : ∀ l, JacobiRow (N l)} {Y : ℝ → ℝ} {A a b : ℝ}
    (hN : Tendsto N atTop atTop) (hY : Continuous Y)
    (hloc : ∀ R : ℝ, 0 < R →
      TendstoUniformlyOn (fun l ↦ noisePath (r l)) Y atTop (Set.Icc 0 R))
    (hctl : ∀ l, Controlled A (r l))
    (hf : ∀ i, IsTest (f i)) (ht : ∀ c, c ≠ 0 → energy Y (combine f c) < a * mass (combine f c))
    (hab : a < b) :
    ∀ᶠ l in atTop, ∀ c : Fin d → ℝ, ‖c‖ = 1 →
      let u := sample (N l) (combine f c)
      latticeForm (r l) u < b * gridMass u := by
  obtain ⟨S, hS, hs⟩ := support_radius hf
  filter_upwards [sample_strict hN hY hf ht, eventually_strict_form_bounds hN hY hloc hctl hS hab,
    hN.eventually (eventually_gt_atTop 0),
    (tendsto_mul_mesh_atTop.comp hN).eventually (eventually_gt_atTop S)] with l h hl hn hg
  intro c hc u
  have hu : IsSupportedBelow S u := fun i hi ↦
    (sample_node hf (mesh_pos hn) hg hs c i).trans (hs c _ hi)
  exact (hl u hu).1 (h c hc)

end Airy

end

end

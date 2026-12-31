/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.MatrixStability
public import ProbLib.QVE.VarianceMatrix

import Architect
import ProbLib.QVE.Analytic
import ProbLib.QVE.Regularity.Holder

/-!
# Bounds for the solution from the variance profile

A sufficiently small change in the rows of a variance matrix preserves a global
solution bound up to an increase of one. At positive height we compare two solutions
using the smaller entry in each position. An upward translation then allows a Hölder
estimate at a first contact.

## Main statements

* `RandomMatrix.exists_forall_solutionBoundedBy_of_row_distance` transfers a bound
  to a nearby profile and compares the solutions.

## Tags

quadratic vector equation, density of states, right edge
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix Topology

namespace RandomMatrix

open Set
open scoped NNReal

/-! ### Comparison at positive height -/

variable {n : Type*} [Fintype n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
  {s s' : Matrix n n ℝ} {m m' : n → ℂ} {M r : ℝ} {z : ℂ}

/-- The smaller entry pays for the difference of the two components. -/
@[blueprint "lem:profile-entry"
  (title := /-- Comparison of two entries -/)
  (statement := /-- For $a,b\ge0$ and $\lvert u\rvert,\lvert v\rvert\le M$, $\lvert au-bv\rvert\le\sqrt a\sqrt b\lvert u-v\rvert+\lvert a-b\rvert M$. -/)
  (proof := /-- Split off the smaller coefficient and apply the triangle inequality. -/)
  (latexEnv := "lemma")]
private theorem norm_smul_sub_le {a b : ℝ} {u v : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖a • u - b • v‖ ≤ √a * √b * ‖u - v‖ + |a - b| * M := by
  wlog h : a ≤ b generalizing a b u v
  · rw [norm_sub_rev, norm_sub_rev u, abs_sub_comm, mul_comm (√a)]
    exact this hb ha hv hu (le_of_not_ge h)
  rw [show a • u - b • v = a • (u - v) + (a - b) • v by rw [smul_sub, sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_eq_abs]
  have hle : a ≤ √a * √b := (Real.mul_self_sqrt ha).symm.trans_le
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _))
  gcongr

/-- Adding the height increases the geometric mean by at least that height. -/
@[blueprint "lem:profile-geometric"
  (title := /-- Gain from the height -/)
  (statement := /-- For nonnegative $a,b,y$, $\sqrt a\sqrt b+y\le\sqrt{y+a}\sqrt{y+b}$. -/)
  (proof := /-- Square and use $2\sqrt a\sqrt b\le a+b$. -/)
  (latexEnv := "lemma")]
private theorem add_le_sqrt_mul_sqrt {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y) :
    √a * √b + y ≤ √(y + a) * √(y + b) := by
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), add_sq, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have h : 2 * √a * √b ≤ a + b := by
    nlinarith [sq_nonneg (√a - √b), Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith [mul_le_mul_of_nonneg_right h hy]

/-- Cauchy–Schwarz in one row, with the discrepancy charged to the row distance. -/
@[blueprint "lem:profile-row"
  (title := /-- Row estimate -/)
  (statement := /-- Let $s,s'$ be nonnegative with absolute row differences at most $r$. Suppose $m,m'$ solve \cref{def:qve-solution} with zero shift at the same parameter and have positive imaginary parts $v,v'$, norms at most $M$, and $\lvert m_j-m'_j\rvert\le L\sqrt{v_j}\sqrt{v'_j}$ with $L\ge0$. Then $\lvert(sm)_i-(s'm')_i\rvert\le L\sqrt{(sv)_i}\sqrt{(s'v')_i}+rM$. -/)
  (proof := /-- Sum \cref{lem:profile-entry} and apply Cauchy--Schwarz. -/)
  (latexEnv := "lemma")]
private theorem norm_row_sub_le (hs : ∀ i j, 0 ≤ s i j) (hs' : ∀ i j, 0 ≤ s' i j)
    (hr : ∀ i, ∑ j, |s i j - s' i j| ≤ r) (hm : QVE.IsSolution s.toKernel 0 z m)
    (hm' : QVE.IsSolution s'.toKernel 0 z m') (hb : ∀ i, ‖m i‖ ≤ M) (hb' : ∀ i, ‖m' i‖ ≤ M)
    {L : ℝ} (hL : 0 ≤ L) (hd : ∀ j, ‖m j - m' j‖ ≤ L * (√(m j).im * √(m' j).im)) (i : n) :
    ‖(∫ j, m j ∂s.toKernel i) - ∫ j, m' j ∂s'.toKernel i‖ ≤
      L * (√(∫ j, (m j).im ∂s.toKernel i) * √(∫ j, (m' j).im ∂s'.toKernel i)) + r * M := by
  have hM := (norm_nonneg _).trans (hb i)
  simp only [Matrix.integral_toKernel hs, Matrix.integral_toKernel hs', smul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  have hcs := Real.sum_sqrt_mul_sqrt_le Finset.univ
    (fun j ↦ mul_nonneg (hs i j) (hm.im_pos j).le)
    (fun j ↦ mul_nonneg (hs' i j) (hm'.im_pos j).le)
  refine (norm_sum_le _ _).trans (le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left hcs hL) (mul_le_mul_of_nonneg_right (hr i) hM)))
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ (norm_smul_sub_le (hs i j) (hs' i j) (hb j) (hb' j)).trans ?_
  rw [Real.sqrt_mul (hs i j), Real.sqrt_mul (hs' i j)]
  refine add_le_add (le_trans (mul_le_mul_of_nonneg_left (hd j) (by positivity)) ?_) le_rfl
  exact le_of_eq (by ring)

/-- The maximum normalized difference is controlled by the inverse height. -/
@[blueprint "lem:profile-height"
  (title := /-- Comparison above the real line -/)
  (statement := /-- In positive dimension for nonnegative matrices with absolute row differences at most $r$, zero-shift solutions of \cref{def:qve-solution} at the same parameter of height $y>0$ bounded by $M$ satisfy $\lvert m_i-m'_i\rvert y\le rM^2$. -/)
  (proof := /-- Maximise the difference divided by the geometric mean of imaginary parts. Subtract the equations and combine \cref{lem:profile-row,lem:qve-im-eq,lem:profile-geometric} at the maximum. -/)
  (latexEnv := "lemma")]
private theorem norm_sub_mul_im_le [Nonempty n] (hs : ∀ i j, 0 ≤ s i j)
    (hs' : ∀ i j, 0 ≤ s' i j) (hr : ∀ i, ∑ j, |s i j - s' i j| ≤ r)
    (hm : QVE.IsSolution s.toKernel 0 z m) (hm' : QVE.IsSolution s'.toKernel 0 z m')
    (hz : 0 < z.im) (hb : ∀ i, ‖m i‖ ≤ M) (hb' : ∀ i, ‖m' i‖ ≤ M) (k : n) :
    ‖m k - m' k‖ * z.im ≤ r * M ^ 2 := by
  let w := fun j ↦ √(m j).im * √(m' j).im
  have hw (j) : 0 < w j :=
    mul_pos (Real.sqrt_pos.2 (hm.im_pos j)) (Real.sqrt_pos.2 (hm'.im_pos j))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j ↦ ‖m j - m' j‖ / w j) Finset.univ_nonempty
  let L := ‖m i - m' i‖ / w i
  have hL : 0 ≤ L := div_nonneg (norm_nonneg _) (hw i).le
  have hd (j) : ‖m j - m' j‖ ≤ L * w j := (div_le_iff₀ (hw j)).1 (hi j (Finset.mem_univ _))
  let a := ∫ j, (m j).im ∂s.toKernel i
  let b := ∫ j, (m' j).im ∂s'.toKernel i
  have ha : 0 ≤ a := integral_nonneg fun j ↦ (hm.im_pos j).le
  have hb₀ : 0 ≤ b := integral_nonneg fun j ↦ (hm'.im_pos j).le
  have hne := hm.isPerturbedSolution.ne_zero i
  have hne' := hm'.isPerturbedSolution.ne_zero i
  have heq : L * (√(z.im + a) * √(z.im + b)) =
      ‖(∫ j, m j ∂s.toKernel i) - ∫ j, m' j ∂s'.toKernel i‖ := by
    have he : (∫ j, m j ∂s.toKernel i) - ∫ j, m' j ∂s'.toKernel i =
        (m i - m' i) / (m i * m' i) := by
      have h := congrArg₂ (· - ·) (hm.neg_inv_eq i) (hm'.neg_inv_eq i)
      rw [add_sub_add_left_eq_sub] at h
      rw [← h]
      field_simp
      ring
    rw [he, norm_div, norm_mul]
    unfold L w a b
    rw [hm.im_eq i, hm'.im_eq i, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    change _ / (‖m i‖ * √(z.im + a) * (‖m' i‖ * √(z.im + b))) *
      (√(z.im + a) * √(z.im + b)) = _
    have := norm_pos_iff.2 hne
    have := norm_pos_iff.2 hne'
    field_simp
  have hrow := norm_row_sub_le hs hs' hr hm hm' hb hb' hL hd i
  rw [← heq] at hrow
  have hgain : L * z.im ≤ r * M := by
    have h := mul_le_mul_of_nonneg_left (add_le_sqrt_mul_sqrt ha hb₀ hz.le) hL
    unfold a b at *
    linarith
  have hM := (norm_nonneg _).trans (hb k)
  have hwM : w k ≤ M := by
    refine le_trans (b := √M * √M) ?_ (Real.mul_self_sqrt hM).le
    exact mul_le_mul (Real.sqrt_le_sqrt ((Complex.im_le_norm _).trans (hb k)))
      (Real.sqrt_le_sqrt ((Complex.im_le_norm _).trans (hb' k))) (by positivity) (by positivity)
  calc
    _ ≤ L * M * z.im := by gcongr; exact (hd k).trans (by gcongr)
    _ = L * z.im * M := by ring
    _ ≤ r * M * M := mul_le_mul_of_nonneg_right hgain hM
    _ = _ := by ring

/-! ### Descent along vertical rays -/

/-- A strict improvement at the foot of every bounded ray excludes first contact. -/
@[blueprint "lem:profile-contact"
  (title := /-- First contact -/)
  (statement := /-- Let $M\ge1$. For a fixed finite real matrix, if the zero-shift component bound $M$ on any upward ray in the upper half-plane implies a strict bound at its foot, the bound holds throughout the upper half-plane. -/)
  (proof := /-- Start at height above one by \cref{cor:qve-solution-norm}. By continuity from \cref{thm:qve-holomorphic}, failure gives a last point on a rising ray where the maximum equals $M$. -/)
  (latexEnv := "lemma")]
private theorem solutionBoundedBy_of_improvement (hM : 1 ≤ M)
    (h : ∀ z : ℂ, 0 < z.im → (∀ t : ℝ, 0 ≤ t →
      ∀ i, ‖QVE.solution s.toKernel 0 (z + t * Complex.I) i‖ ≤ M) →
      ∀ i, ‖QVE.solution s.toKernel 0 z i‖ < M) : SolutionBoundedBy s M := by
  intro z hz i
  let f := fun t : ℝ ↦ ‖QVE.solution s.toKernel 0 (z + t * Complex.I)‖
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < (z + t * Complex.I).im := by simp; linarith
  have hc : ContinuousOn f (Ici 0) := by
    refine ContinuousOn.norm (continuousOn_pi.2 fun j ↦ ?_)
    exact (QVE.differentiableOn_solution s.toKernel measurable_zero j).continuousOn.comp
      (by fun_prop : ContinuousOn (fun t : ℝ ↦ z + t * Complex.I) (Ici 0)) hpos
  have htop (t : ℝ) (ht : 1 ≤ t) : f t ≤ M := by
    refine (pi_norm_le_iff_of_nonneg (zero_le_one.trans hM)).2 fun j ↦
      (QVE.norm_solution_le (hpos t (by linarith)) j).trans ?_
    exact (inv_le_one_of_one_le₀ (by simp; linarith)).trans hM
  have hcross (t : ℝ) (ht : 0 ≤ t) (hbad : M < f t) :
      ∃ u ∈ Icc t 1, f u = M := by
    have ht1 : t ≤ 1 := le_of_not_gt fun ht1 ↦ hbad.not_ge (htop t ht1.le)
    exact intermediate_value_Icc' ht1 (hc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ht)))
      ⟨htop 1 le_rfl, hbad.le⟩
  by_contra! hbad
  have h0 : M < f 0 := by
    simpa [f] using hbad.trans_le (norm_le_pi_norm _ i)
  obtain ⟨u, hu, he⟩ := hcross 0 le_rfl h0
  have hclosed := isClosed_Icc.isClosed_eq (hc.mono (show Icc 0 1 ⊆ Ici (0 : ℝ) from
    Icc_subset_Ici_self))
    (continuousOn_const (c := M))
  obtain ⟨v, ⟨hv, heq⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset hclosed
    (fun _ hx ↦ hx.1)).exists_isGreatest ⟨u, hu, he⟩
  have hbound (t : ℝ) (ht : 0 ≤ t) : f (v + t) ≤ M := by
    by_contra! ht'
    obtain ⟨w, hw, hew⟩ := hcross _ (add_nonneg hv.1 ht) ht'
    have hwv := hmax (a := w) ⟨⟨(add_nonneg hv.1 ht).trans hw.1, hw.2⟩, hew⟩
    rw [show t = 0 by linarith [hw.1], add_zero, heq] at ht'
    exact lt_irrefl _ ht'
  have hlt := h _ (hpos v hv.1) fun t ht ↦ by
    simpa [f, add_mul, add_assoc] using (pi_norm_le_iff_of_nonneg
      (zero_le_one.trans hM)).1 (hbound t ht)
  exact (pi_norm_lt_iff (by linarith : 0 < M)).2 hlt |>.ne heq

/-- The uniform cube-root estimate restricted to the foot and one point of a ray. -/
@[blueprint "lem:profile-ray"
  (title := /-- Vertical comparison -/)
  (statement := /-- In positive dimension for symmetric nonnegative $C$-flat matrices primitive with parameters $p,L=1$, on an upward ray starting at positive height where the solution is bounded by $M$, its increment over height $d\ge0$ is at most $Kd^{1/3}$ with uniform $K$. -/)
  (proof := /-- Apply \cref{thm:qve-holder} on the ray using \cref{lem:flat-matrix-profile}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_vertical_increment.{u} (C p M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [Nonempty n] {s : Matrix n n ℝ},
      (∀ i j, 0 ≤ s i j) → IsFlat s C → (∀ i j, s i j = s j i) →
      s.IsUniformlyPrimitive p 1 → ∀ z : ℂ, 0 < z.im →
      (∀ t : ℝ, 0 ≤ t → ∀ i, ‖QVE.solution s.toKernel 0 (z + t * Complex.I) i‖ ≤ M) →
      ∀ d : ℝ, 0 ≤ d → ∀ i, ‖QVE.solution s.toKernel 0 z i -
        QVE.solution s.toKernel 0 (z + d * Complex.I) i‖ ≤ K * d ^ (3⁻¹ : ℝ) := by
  obtain ⟨K, h⟩ := QVE.exists_forall_holderOnWith_solution.{u} C.toNNReal 0 M
    (ENNReal.ofReal p) 1
  refine ⟨K, K.coe_nonneg, ?_⟩
  intro n _ _ _ _ _ s hs hf hsym hp z hz hb d hd i
  let R := {w : ℂ | ∃ t : ℝ, 0 ≤ t ∧ w = z + t * Complex.I}
  have h' := h (s := R) (a := 0) (QVE.isProfile_card_mul_of_le_div_card hs hf hsym)
  rw [QVE.profileKernel_uniformOn] at h'
  have hR := h' ((Matrix.isUniformlyPrimitive_toKernel_iff hs).2 hp) measurable_zero
    (by simp) (by
      rintro _ ⟨t, ht, rfl⟩ u hu
      exact ⟨t + u, add_nonneg ht hu, by simp [add_mul, add_assoc]⟩) (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨by simp; linarith, hb t ht⟩) i
  have he := hR.dist_le (x := z) ⟨0, le_rfl, by simp⟩
    (y := z + d * Complex.I) ⟨d, hd, rfl⟩
  simpa [dist_eq_norm, norm_mul, abs_of_nonneg hd] using he

/-- Translate both points upwards before applying the positive-height estimate. -/
@[blueprint "lem:profile-translated"
  (title := /-- Translation away from the boundary -/)
  (statement := /-- For nonempty nonnegative matrices with absolute row differences at most $r$ and a common parameter of positive height, with $0<r\le1$, take $d=r^{1/3}$. If both solutions have bound $M$ at the translated point at all indices and increments at the chosen index at most $Kd^{1/3}$, their original distance at that index is at most $(2K+M^2)r^{1/9}$. -/)
  (proof := /-- Use \cref{lem:profile-height} at height at least $d$ and add both increments. -/)
  (latexEnv := "lemma")]
private theorem norm_sub_le_of_translation [Nonempty n] (hs : ∀ i j, 0 ≤ s i j)
    (hs' : ∀ i j, 0 ≤ s' i j) (hr : ∀ i, ∑ j, |s i j - s' i j| ≤ r)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hz : 0 < z.im) {K : ℝ} (i : n) :
    let d := r ^ (1 / 3 : ℝ)
    let w := z + d * Complex.I
    (∀ j, ‖QVE.solution s.toKernel 0 w j‖ ≤ M) →
    (∀ j, ‖QVE.solution s'.toKernel 0 w j‖ ≤ M) →
    ‖QVE.solution s.toKernel 0 z i - QVE.solution s.toKernel 0 w i‖ ≤ K * d ^ (3⁻¹ : ℝ) →
    ‖QVE.solution s'.toKernel 0 z i - QVE.solution s'.toKernel 0 w i‖ ≤ K * d ^ (3⁻¹ : ℝ) →
    ‖QVE.solution s.toKernel 0 z i - QVE.solution s'.toKernel 0 z i‖ ≤
      (2 * K + M ^ 2) * r ^ (1 / 9 : ℝ) := by
  intro d w hb hb' h h'
  have hd : 0 < d := by unfold d; positivity
  have hw : d ≤ w.im := by simp [w]; linarith
  have h₁ := norm_sub_mul_im_le hs hs' hr
    (QVE.isSolution_solution _ measurable_zero (hd.trans_le hw))
    (QVE.isSolution_solution _ measurable_zero (hd.trans_le hw)) (hd.trans_le hw) hb hb' i
  have h₂ : r ≤ r ^ (1 / 9 : ℝ) * d := by
    unfold d
    rw [← Real.rpow_add hr0]
    exact Real.self_le_rpow_of_le_one hr0.le hr1 (by norm_num)
  have h₃ : ‖QVE.solution s.toKernel 0 w i - QVE.solution s'.toKernel 0 w i‖ ≤
      M ^ 2 * r ^ (1 / 9 : ℝ) := by
    apply le_of_mul_le_mul_right _ hd
    refine (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans (h₁.trans ?_)
    rw [mul_assoc, mul_comm r]
    gcongr
  have hd' : d ^ (3⁻¹ : ℝ) = r ^ (1 / 9 : ℝ) := by
    unfold d
    rw [← Real.rpow_mul hr0.le]
    norm_num
  rw [hd'] at h h'
  rw [norm_sub_rev] at h'
  exact (norm_sub_le_norm_sub_add_norm_sub _ (QVE.solution s.toKernel 0 w i) _).trans
    ((add_le_add h ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₃ h'))).trans_eq
      (by ring))

/-- Uniform persistence of the solution bound and a comparison throughout the upper half-plane. -/
@[blueprint "thm:profile-bound"
  (title := /-- Persistence under a change of profile -/)
  (statement := /-- Fix $C,p,\Phi$ with $p>0$. In positive dimension suppose $s$ satisfies \cref{def:matrix-bounded-solution} with $L=1$, and $s'$ is symmetric with entries in $[p/N,C/N]$ and absolute row differences at most $0<r\le r_0$. Then $s'$ has bound $\Phi+1$ and the solutions differ by at most $Ar^{1/9}$ throughout the upper half-plane, for uniform $A,r_0>0$. -/)
  (proof := /-- Combine \cref{lem:profile-ray,lem:profile-translated} on any ray where the bound holds. For small $r$ this improves the bound strictly. Apply \cref{lem:profile-contact}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_solutionBoundedBy_of_row_distance.{u} (C p Φ : ℝ) (hp : 0 < p) :
    ∃ A r₀ : ℝ, 0 < A ∧ 0 < r₀ ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [Nonempty n] {s s' : Matrix n n ℝ}
      {r : ℝ}, IsVarianceProfileWithBoundedSolution s C p 1 Φ →
      (∀ i j, s' i j = s' j i) → (∀ i j, p / Fintype.card n ≤ s' i j) → IsFlat s' C →
      (∀ i, ∑ j, |s i j - s' i j| ≤ r) → 0 < r → r ≤ r₀ →
      IsVarianceProfileWithBoundedSolution s' C p 1 (Φ + 1) ∧ ∀ z : ℂ, 0 < z.im → ∀ i,
        ‖QVE.solution s.toKernel 0 z i - QVE.solution s'.toKernel 0 z i‖ ≤
          A * r ^ (1 / 9 : ℝ) := by
  let M := Φ + 1
  obtain ⟨K, hK, h⟩ := exists_forall_vertical_increment.{u} C p M
  let A := 2 * K + M ^ 2 + 1
  have hA : 0 < A := by unfold A; positivity
  have ht : Tendsto (fun r : ℝ ↦ A * r ^ (1 / 9 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ ↦ A * r ^ (1 / 9 : ℝ)) := by fun_prop
    simpa [Real.zero_rpow (by norm_num : (1 / 9 : ℝ) ≠ 0)] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨δ, hδ, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (ht.eventually (gt_mem_nhds one_pos))
  refine ⟨A, min δ 1, hA, lt_min hδ one_pos, ?_⟩
  intro n _ _ _ _ _ s s' r hs hsym hlo hf hr hr0 hrδ
  have hnonneg (i j) : 0 ≤ s' i j := le_trans (by positivity) (hlo i j)
  have hp' : s'.IsUniformlyPrimitive p 1 := ⟨hp, one_ne_zero, by simpa using hlo⟩
  have hb (z : ℂ) (hz : 0 < z.im) (t : ℝ) (ht : 0 ≤ t) (j : n) :
      ‖QVE.solution s.toKernel 0 (z + t * Complex.I) j‖ ≤ M :=
    (hs.norm_solution_le _ (by simp; linarith) j).trans (le_add_of_nonneg_right zero_le_one)
  have hcompare (z : ℂ) (hz : 0 < z.im)
      (hb' : ∀ t : ℝ, 0 ≤ t → ∀ j, ‖QVE.solution s'.toKernel 0 (z + t * Complex.I) j‖ ≤ M)
      (i : n) : ‖QVE.solution s.toKernel 0 z i - QVE.solution s'.toKernel 0 z i‖ ≤
        A * r ^ (1 / 9 : ℝ) := by
    have hd : 0 ≤ r ^ (1 / 3 : ℝ) := by positivity
    exact (norm_sub_le_of_translation hs.nonneg hnonneg hr hr0 (le_min_iff.1 hrδ).2 hz i
      (hb z hz _ hd) (hb' _ hd)
      (h hs.nonneg hs.isFlat hs.symm hs.isUniformlyPrimitive z hz (hb z hz) _ hd i)
      (h hnonneg hf hsym hp' z hz hb' _ hd i)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  have hΦ := (norm_nonneg _).trans (hs.norm_solution_le Complex.I (by simp) (Classical.arbitrary n))
  have hb' : SolutionBoundedBy s' M := by
    refine solutionBoundedBy_of_improvement (by unfold M; linarith) fun z hz hray i ↦ ?_
    have hlt : A * r ^ (1 / 9 : ℝ) < 1 := hsmall ⟨hr0, (le_min_iff.1 hrδ).1⟩
    have hi := hcompare z hz hray i
    rw [norm_sub_rev] at hi
    exact (norm_le_norm_sub_add _ (QVE.solution s.toKernel 0 z i)).trans_lt
      (by unfold M; linarith [hs.norm_solution_le z hz i])
  exact ⟨⟨⟨hnonneg, hf, hp', hsym⟩, hb'⟩, fun z hz ↦
    hcompare z hz fun t ht ↦ hb' _ (by simp; linarith)⟩

end RandomMatrix

end

/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Cubic.Regularity

import Architect
import ProbLib.QVE.Shape.Data
import ProbLib.QVE.Shape.Gap
import ProbLib.QVE.Shape.Support
import ProbLib.QVE.Shape.Zeros

/-!
# The size of the quadratic coefficient in terms of the gaps of the support

Let `V` be the average of the imaginary part of the extended solution on the line and `σ` the
coefficient of the quadratic term, `QVE.shapeSigma`. At an edge `|σ|` is at most a multiple of
`min {1, Δ} ^ (1 / 3)`, where `Δ` is the length of the gap next to the edge. At any other point `t`
of the support `|σ(t)|` is at most a multiple of `min {1, Δ} ^ (1 / 3) + V(t)`, where `Δ` is the
length of a gap close to `t`, or `0`.

As in the other files a gap is an interval `(a, b)` that does not meet the support. It is not
assumed to be maximal.

## Main statements

* `QVE.exists_forall_exists_gap_right`, `QVE.exists_forall_exists_gap_left`: the bound at an edge.
* `QVE.exists_forall_abs_shapeSigma_le_gap_add`: the bound at a point of the support.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.6.

## Tags

quadratic vector equation, density of states, spectral gap
-/

public section

open MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal

namespace QVE

universe u

section Real

variable {K : Set ℝ} {v σ : ℝ → ℝ} {δ D C ℓ e b : ℝ}

/-- The gap to the right of an edge, for functions on the line. -/
private theorem exists_gap_right_aux (hK : IsClosed K) (hv : Continuous v)
    (h0 : ∀ t ∉ K, v t = 0) (hC : ∀ t ∈ K, |σ t| ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hD : 0 ≤ D)
    (hgap : ∀ s ∈ K, ∀ t ∈ K, s ≠ t → |t - s| ≤ δ → v s = 0 → v t = 0 →
      |σ s| ≤ D * |t - s| ^ (3⁻¹ : ℝ)) (he : e ∈ K) (heb : e < b) (hab : ∀ t ∈ Ioo e b, t ∉ K) :
    v e = 0 ∧ ∃ b' ≥ b, (∀ t ∈ Ioo e b', t ∉ K) ∧
      |σ e| ≤ (D + C / δ ^ (3⁻¹ : ℝ)) * min 1 (b' - e) ^ (3⁻¹ : ℝ) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC e he)
  have hδ3 : 0 < δ ^ (3⁻¹ : ℝ) := by positivity
  have hzero {x y : ℝ} (hxy : x < y) (h : ∀ t ∈ Ioo x y, t ∉ K) : v x = 0 ∧ v y = 0 := by
    have h1 : closure (Ioo x y) ⊆ {t | v t = 0} :=
      closure_minimal (fun t ht ↦ h0 t (h t ht)) (isClosed_eq hv continuous_const)
    rw [closure_Ioo hxy.ne] at h1
    exact ⟨h1 (left_mem_Icc.2 hxy.le), h1 (right_mem_Icc.2 hxy.le)⟩
  -- the bound for a long gap
  have hlong {x : ℝ} (hx : δ ≤ min 1 x) :
      |σ e| ≤ (D + C / δ ^ (3⁻¹ : ℝ)) * min 1 x ^ (3⁻¹ : ℝ) := by
    calc |σ e| ≤ C / δ ^ (3⁻¹ : ℝ) * δ ^ (3⁻¹ : ℝ) := by
          rw [div_mul_cancel₀ _ hδ3.ne']; exact hC e he
      _ ≤ _ := by gcongr; linarith
  refine ⟨(hzero heb hab).1, ?_⟩
  rcases (K ∩ Ici b).eq_empty_or_nonempty with hE | hE
  · refine ⟨max b (e + 1), le_max_left _ _, fun t ht htK ↦ ?_, hlong ?_⟩
    · rcases lt_or_ge t b with h | h
      · exact hab t ⟨ht.1, h⟩ htK
      · exact (hE ▸ (⟨htK, h⟩ : t ∈ K ∩ Ici b) : t ∈ (∅ : Set ℝ))
    · rw [min_eq_left (by linarith [le_max_right b (e + 1)])]
      exact hδ1
  have hbd : BddBelow (K ∩ Ici b) := ⟨b, fun t ht ↦ ht.2⟩
  obtain ⟨h1, h2⟩ := (hK.inter isClosed_Ici).csInf_mem hE hbd
  set b' := sInf (K ∩ Ici b)
  have h3 : ∀ t ∈ Ioo e b', t ∉ K := fun t ht htK ↦ by
    rcases lt_or_ge t b with h | h
    · exact hab t ⟨ht.1, h⟩ htK
    · exact (csInf_le hbd ⟨htK, h⟩).not_gt ht.2
  have heb' : e < b' := heb.trans_le h2
  refine ⟨b', h2, h3, ?_⟩
  rcases le_total (b' - e) δ with h | h
  · obtain ⟨h4, h5⟩ := hzero heb' h3
    have h6 := hgap e he b' h1 heb'.ne (by rwa [abs_of_pos (sub_pos.2 heb')]) h4 h5
    rw [abs_of_pos (sub_pos.2 heb')] at h6
    rw [min_eq_right (h.trans hδ1)]
    refine h6.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _))
    linarith [div_nonneg hC0 hδ3.le]
  · exact hlong (le_min hδ1 h)

/-- If no interval to the right of `e` is contained in a set with long components, then there is a
gap. -/
private theorem exists_gap_of_forall_not_subset (hK : IsClosed K) (hℓ : 0 < ℓ)
    (hint : ∀ t ∈ K, ∃ c, t ∈ Icc c (c + ℓ) ∧ Icc c (c + ℓ) ⊆ K)
    (h : ∀ s > 0, ¬ Icc e (e + s) ⊆ K) : ∃ b > e, ∀ t ∈ Ioo e b, t ∉ K := by
  by_contra! hno
  have h1 : Ioo e (e + ℓ) ⊆ K := fun x hx ↦ by
    obtain ⟨r, hr, hrK⟩ := hno x hx.1
    obtain ⟨c, hc, hcK⟩ := hint r hrK
    rcases le_or_gt c e with hce | hce
    · refine (h (r - e) (sub_pos.2 hr.1) fun y hy ↦ hcK ⟨hce.trans hy.1, ?_⟩).elim
      linarith [hy.2, hc.2]
    · exact hcK ⟨hc.1.trans hr.2.le, by linarith [hx.2]⟩
  refine h ℓ hℓ ?_
  have h2 := closure_minimal h1 hK
  rwa [closure_Ioo (by linarith)] at h2

end Real

/-- **The coefficient `σ` at the left end of a gap.** Let `e` be a point of the support of the
density of states such that `(e, b)` does not meet the support. Then the density vanishes at `e`,
and the interval can be made longer, to `(e, b')`, such that
`|σ(e)| ≤ D * min {1, b' - e} ^ (1 / 3)`. -/
@[blueprint "thm:edge-sigma-gap-right"
  (title := /-- The coefficient at the left end of a gap -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $D\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $e<b$, let $e$ be in the support of the density of states, \cref{def:density-of-states}, and let $(e,b)$ not meet the support. Then $\int\operatorname{Im}\hat m(e)\,d\pi=0$, \cref{def:qve-extended-solution}, and there is $b'\ge b$ such that $(e,b')$ does not meet the support and $|\sigma(e)|\le D\min\{1,b'-e\}^{1/3}$ for $\sigma$ of \cref{def:shape-sigma}. -/)
  (proof := /-- Use the properties of \cref{def:shape-data}, which hold by \cref{thm:shape-data-exists}. The average $V$ of $\operatorname{Im}\hat m$ is continuous and vanishes outside the support, so $V(e)=0$. If the support has no point above $b$, let $b'=\max\{b,e+1\}$, and use that $\sigma$ is bounded on the support. Otherwise let $b'$ be the lowest such point. Again $V(b')=0$. If $b'-e$ is small, the bound is \cref{thm:gap-length}, and otherwise $\sigma$ is bounded. -/)
  (latexEnv := "theorem")]
theorem exists_forall_exists_gap_right (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ e b : ℝ, e ∈ (densityOfStates (profileKernel π S) a π).support → e < b →
        (∀ t ∈ Ioo e b, t ∉ (densityOfStates (profileKernel π S) a π).support) →
        ∫ x, (extendedSolution (profileKernel π S) a e x).im ∂π = 0 ∧ ∃ b' ≥ b,
          (∀ t ∈ Ioo e b', t ∉ (densityOfStates (profileKernel π S) a π).support) ∧
          |shapeSigma π S a e| ≤ D * min 1 (b' - e) ^ (3⁻¹ : ℝ) := by
  obtain ⟨δ₁, C, hδ₁, hC, hd⟩ := exists_forall_isShapeData.{u} M A Φ ρ L
  obtain ⟨δ₂, D, hδ₂, hD, hg⟩ := exists_forall_gap_length_comparable.{u} M A Φ ρ L
  have hδ : 0 < min 1 δ₂ := by positivity
  refine ⟨D + C / min 1 δ₂ ^ (3⁻¹ : ℝ), le_add_of_le_of_nonneg hD (by positivity), ?_⟩
  intro X _ π _ S a hQ e b he heb hab
  have h := hd hQ
  refine exists_gap_right_aux
    (v := fun t : ℝ ↦ ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π)
    (σ := fun t : ℝ ↦ shapeSigma π S a t) Measure.isClosed_support h.continuous h.eq_zero
    h.abs_sigma_le hδ (min_le_left _ _) (by linarith) (fun s hs t ht hst hle hs0 ht0 ↦ ?_)
    he heb hab
  have hle' := hle.trans (min_le_right _ _)
  rcases lt_or_gt_of_ne hst with hlt | hlt
  · rw [abs_of_pos (sub_pos.2 hlt)] at hle' ⊢
    linarith [(hg hQ s t hlt hle' hs ht hs0 ht0).2.2.2.2,
      abs_nonneg (shapeSigma π S a t)]
  · rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at hle' ⊢
    linarith [(hg hQ t s hlt hle' ht hs ht0 hs0).2.2.2.2,
      abs_nonneg (shapeSigma π S a t)]

/-- **The coefficient `σ` at the right end of a gap.** The mirror image of
`QVE.exists_forall_exists_gap_right`. -/
@[blueprint "thm:edge-sigma-gap-left"
  (title := /-- The coefficient at the right end of a gap -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $D\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $b<e$, let $e$ be in the support of the density of states, \cref{def:density-of-states}, and let $(b,e)$ not meet the support. Then $\int\operatorname{Im}\hat m(e)\,d\pi=0$, \cref{def:qve-extended-solution}, and there is $b'\le b$ such that $(b',e)$ does not meet the support and $|\sigma(e)|\le D\min\{1,e-b'\}^{1/3}$ for $\sigma$ of \cref{def:shape-sigma}. -/)
  (proof := /-- The proof of \cref{thm:edge-sigma-gap-right}, reflected at $0$, with the inputs \cref{thm:shape-data-exists,thm:gap-length}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_exists_gap_left (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ e b : ℝ, e ∈ (densityOfStates (profileKernel π S) a π).support → b < e →
        (∀ t ∈ Ioo b e, t ∉ (densityOfStates (profileKernel π S) a π).support) →
        ∫ x, (extendedSolution (profileKernel π S) a e x).im ∂π = 0 ∧ ∃ b' ≤ b,
          (∀ t ∈ Ioo b' e, t ∉ (densityOfStates (profileKernel π S) a π).support) ∧
          |shapeSigma π S a e| ≤ D * min 1 (e - b') ^ (3⁻¹ : ℝ) := by
  obtain ⟨δ₁, C, hδ₁, hC, hd⟩ := exists_forall_isShapeData.{u} M A Φ ρ L
  obtain ⟨δ₂, D, hδ₂, hD, hg⟩ := exists_forall_gap_length_comparable.{u} M A Φ ρ L
  have hδ : 0 < min 1 δ₂ := by positivity
  refine ⟨D + C / min 1 δ₂ ^ (3⁻¹ : ℝ), le_add_of_le_of_nonneg hD (by positivity), ?_⟩
  intro X _ π _ S a hQ e b he heb hab
  have h := hd hQ
  set K := (densityOfStates (profileKernel π S) a π).support with hKdef
  have hgap (s : ℝ) (hs : s ∈ Neg.neg ⁻¹' K) (t : ℝ) (ht : t ∈ Neg.neg ⁻¹' K) (hst : s ≠ t)
      (hle : |t - s| ≤ min 1 δ₂)
      (hs0 : ∫ x, (extendedSolution (profileKernel π S) a ((-s : ℝ) : ℂ) x).im ∂π = 0)
      (ht0 : ∫ x, (extendedSolution (profileKernel π S) a ((-t : ℝ) : ℂ) x).im ∂π = 0) :
      |shapeSigma π S a ((-s : ℝ) : ℂ)| ≤ D * |t - s| ^ (3⁻¹ : ℝ) := by
    have hle' := hle.trans (min_le_right _ _)
    rcases lt_or_gt_of_ne hst with hlt | hlt
    · rw [abs_of_pos (sub_pos.2 hlt)] at hle' ⊢
      have := (hg hQ (-t) (-s) (by linarith) (by linarith) ht hs ht0 hs0).2.2.2.2
      rw [show -s - -t = t - s by ring] at this
      linarith [abs_nonneg (shapeSigma π S a ((-t : ℝ) : ℂ))]
    · rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at hle' ⊢
      have := (hg hQ (-s) (-t) (by linarith) (by linarith) hs ht hs0 ht0).2.2.2.2
      rw [show -t - -s = s - t by ring] at this
      linarith [abs_nonneg (shapeSigma π S a ((-t : ℝ) : ℂ))]
  obtain ⟨h1, b', hb', h2, h3⟩ := exists_gap_right_aux (K := Neg.neg ⁻¹' K) (e := -e) (b := -b)
    (v := fun t : ℝ ↦ ∫ x, (extendedSolution (profileKernel π S) a ((-t : ℝ) : ℂ) x).im ∂π)
    (σ := fun t : ℝ ↦ shapeSigma π S a ((-t : ℝ) : ℂ)) (C := C) (D := D) (δ := min 1 δ₂)
    (Measure.isClosed_support.preimage continuous_neg) (h.continuous.comp continuous_neg)
    (fun t ht ↦ h.eq_zero _ ht) (fun t ht ↦ h.abs_sigma_le _ ht) hδ (min_le_left _ _) (by linarith)
    hgap (by simpa using he) (neg_lt_neg heb)
    (fun t ht ↦ hab (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  simp only [neg_neg] at h1 h3
  refine ⟨h1, -b', by linarith, fun t ht ↦ ?_, ?_⟩
  · simpa using h2 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rwa [show e - -b' = b' - -e by ring]

/-- The arithmetic of the comparison of `σ` at a point and at the nearest zero. -/
private theorem abs_le_abs_add_mul {x y w V C D : ℝ} (hw : 0 ≤ w) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hD : 0 ≤ D) (h1 : w ≤ D * (V ^ 2 * |x|)) (h2 : |y - x| ≤ C * w ^ (3⁻¹ : ℝ)) :
    |x| ≤ 2 * |y| + 2 * (C + C ^ 2 * D) * V := by
  have h3 : (w ^ (3⁻¹ : ℝ)) ^ 3 = w := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw]
    norm_num
  have h4 : 0 ≤ w ^ (3⁻¹ : ℝ) := by positivity
  set r := w ^ (3⁻¹ : ℝ)
  have h5 : |x| ≤ |y| + |y - x| := by linarith [abs_sub_abs_le_abs_sub x y, abs_sub_comm x y]
  have h6 : 0 ≤ C ^ 2 * D * V := by positivity
  have hx := abs_nonneg x
  suffices C * r ≤ |x| / 2 + (C + C ^ 2 * D) * V by linarith
  rcases le_or_gt r V with h | h
  · linarith [mul_le_mul_of_nonneg_left h hC]
  have hr : 0 < r := hV.trans_lt h
  have h7 : r ^ 2 ≤ D * V * |x| := by
    refine le_of_mul_le_mul_right ?_ hr
    calc r ^ 2 * r = w := by rw [← h3]; ring
      _ ≤ D * (V ^ 2 * |x|) := h1
      _ = D * V * |x| * V := by ring
      _ ≤ _ := by gcongr
  have h8 : C * r ≤ |x| / 2 + C ^ 2 * D * V := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc (C * r) ^ 2 = C ^ 2 * r ^ 2 := by ring
      _ ≤ C ^ 2 * (D * V * |x|) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (C ^ 2 * D * V)]
  linarith [mul_nonneg hC hV]

/-- At a zero of the density in the support `|σ|` is at most a multiple of the cube root of a gap
that ends there. -/
@[blueprint "lem:qve-sigma-zero-gap"
  (title := /-- The coefficient at a zero in the support -/)
  (statement := /-- There is $D\ge1$ depending only on $M,A,\rho,L,\Phi$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $e$ belong to the support of the density of states, \cref{def:density-of-states}, with $\int\operatorname{Im}\hat m(e)\,d\pi=0$. There are $c\le e\le d$ such that $(c,d)$ misses the support and $|\sigma(e)|\le D\min(1,d-c)^{1/3}$, \cref{def:shape-sigma}. -/)
  (proof := /-- If $\sigma(e)=0$, take $c=d=e$. Otherwise its sign determines a side with a gap by \cref{thm:shape-data-exists,lem:shape-data-interval,lem:shape-data-zero-sign}. Apply \cref{thm:edge-sigma-gap-right,thm:edge-sigma-gap-left} on that side. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_abs_shapeSigma_le_of_zero (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ e ∈ (densityOfStates (profileKernel π S) a π).support,
        ∫ x, (extendedSolution (profileKernel π S) a e x).im ∂π = 0 → ∃ c d : ℝ, c ≤ e ∧ e ≤ d ∧
          (∀ t ∈ Ioo c d, t ∉ (densityOfStates (profileKernel π S) a π).support) ∧
          |shapeSigma π S a e| ≤ D * min 1 (d - c) ^ (3⁻¹ : ℝ) := by
  obtain ⟨D₁, hD₁, hr⟩ := exists_forall_exists_gap_right.{u} M A Φ ρ L
  obtain ⟨D₂, hD₂, hl⟩ := exists_forall_exists_gap_left.{u} M A Φ ρ L
  obtain ⟨δ, C, hδ, hC, hd⟩ := exists_forall_isShapeData.{u} M A Φ ρ L
  have hC0 : 0 < C := by linarith
  set ℓ := (δ / C) ^ 3 / 2 with hℓdef
  have hℓ : 0 < ℓ := by positivity
  refine ⟨D₁ + D₂, by linarith, ?_⟩
  intro X _ π _ S a hQ e he hv
  have hsig (s : ℝ) := (hd hQ).sigma_mul_nonneg (s := s) hv
  have hint (t : ℝ) := (hd hQ).exists_Icc_subset (t := t)
  set K := (densityOfStates (profileKernel π S) a π).support
  have hm {x : ℝ} (hx : 0 ≤ x) : 0 ≤ min 1 x ^ (3⁻¹ : ℝ) :=
    Real.rpow_nonneg (le_min zero_le_one hx) _
  rcases lt_trichotomy (shapeSigma π S a e) 0 with h | h | h
  · obtain ⟨b, hb', hg⟩ := exists_gap_of_forall_not_subset (K := K) (e := e)
      Measure.isClosed_support hℓ hint fun s hs hsub ↦ by
        have := hsig s (by rwa [uIcc_of_le (by linarith)])
        exact absurd (mul_neg_of_neg_of_pos h hs) (not_lt.2 this)
    obtain ⟨-, b', h1, h2, h3⟩ := hr hQ e b he hb' hg
    exact ⟨e, b', le_rfl, hb'.le.trans h1, h2, h3.trans
      (mul_le_mul_of_nonneg_right (by linarith) (hm (by linarith)))⟩
  · refine ⟨e, e, le_rfl, le_rfl, by simp, ?_⟩
    rw [h, abs_zero]
    exact mul_nonneg (by linarith) (hm (by simp))
  · obtain ⟨b, hb', hg⟩ := exists_gap_of_forall_not_subset (K := Neg.neg ⁻¹' K) (e := -e)
      (Measure.isClosed_support.preimage continuous_neg) hℓ (fun t ht ↦ by
        obtain ⟨c, hc, hcK⟩ := hint (-t) ht
        exact ⟨-c - ℓ, ⟨by linarith [hc.2], by linarith [hc.1]⟩,
          fun y hy ↦ hcK ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩)
      fun s hs hsub ↦ by
        have := hsig (-s) (by
          rw [uIcc_of_ge (by linarith)]
          intro y hy
          simpa using hsub (show -y ∈ Icc (-e) (-e + s) from
            ⟨by linarith [hy.2], by linarith [hy.1]⟩))
        nlinarith
    obtain ⟨-, b', h1, h2, h3⟩ := hl hQ e (-b) he (by linarith) fun t ht ↦ by
      simpa using hg (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨b', e, by linarith, le_rfl, h2, h3.trans
      (mul_le_mul_of_nonneg_right (by linarith) (hm (by linarith)))⟩

/-- **The coefficient `σ` at a point of the support.** Let `δ > 0` and let `t` be a point of the
support of the density of states. There is an interval `(c, d)` that does not meet the support, with
ends at distance at most `δ` from `t` on the side of `t`, such that
`|σ(t)| ≤ D * (min {1, d - c} ^ (1 / 3) + V(t))`. The interval can be empty, `c = d = t`. -/
@[blueprint "thm:sigma-gap"
  (title := /-- The coefficient at a point of the support -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ and $\delta>0$ there is $D\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Let $V(t)=\int\operatorname{Im}\hat m(t)\,d\pi$, \cref{def:qve-extended-solution}. Let $t$ be a point of the support of the density of states, \cref{def:density-of-states}. Then there are $c\le d$ with $c-\delta\le t\le d+\delta$ such that $(c,d)$ does not meet the support and $|\sigma(t)|\le D(\min\{1,d-c\}^{1/3}+V(t))$ for $\sigma$ of \cref{def:shape-sigma}. -/)
  (proof := /-- Use the properties of \cref{def:shape-data}, which hold by \cref{thm:shape-data-exists}. If $V(t)=0$, then $|\sigma(t)|$ is bounded by \cref{thm:edge-sigma-gap-right,thm:edge-sigma-gap-left}. For the existence of a gap next to $t$ on the side on which $\sigma(t)$ is negative or positive use \cref{lem:shape-data-interval,lem:shape-data-zero-sign}. If $V(t)$ is bounded below or $|\sigma(t)|\le KV(t)$, let $c=d=t$. Otherwise there is a zero $e$ of $V$ in the support with $|t-e|\le CV(t)^2|\sigma(t)|$, \cref{thm:zero-near-point}. The Hölder continuity of $\sigma$ gives $|\sigma(t)|\le|\sigma(e)|+C(V(t)^2|\sigma(t)|)^{1/3}\le|\sigma(e)|+\frac12|\sigma(t)|+C'V(t)$, and the first case applies to $e$. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_shapeSigma_le_gap_add (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
      {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ t ∈ (densityOfStates (profileKernel π S) a π).support, ∃ c d : ℝ, c ≤ d ∧ c - δ ≤ t ∧
        t ≤ d + δ ∧ (∀ r ∈ Ioo c d, r ∉ (densityOfStates (profileKernel π S) a π).support) ∧
        |shapeSigma π S a t| ≤ D * (min 1 (d - c) ^ (3⁻¹ : ℝ) +
          ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π) := by
  obtain ⟨δ₁, C, hδ₁, hC, hd⟩ := exists_forall_isShapeData.{u} M A Φ ρ L
  obtain ⟨D₁, hD₁, h0⟩ := exists_forall_abs_shapeSigma_le_of_zero.{u} M A Φ ρ L
  obtain ⟨ε, K, D₂, hε, hK, hD₂, hz⟩ := exists_forall_exists_zero.{u} M A Φ ρ L
  -- below `ε'` the zero is at distance at most `min 1 δ`
  set ε' := min ε (min 1 (min 1 δ / (D₂ * C)))
  have hε' : 0 < ε' := by positivity
  refine ⟨2 * D₁ + K + C / ε' + 2 * (C + 2 * C ^ 2 * D₂), by
    have : 0 ≤ C / ε' + 2 * (C + 2 * C ^ 2 * D₂) := by positivity
    linarith, ?_⟩
  intro X _ π _ S a hQ t ht
  have h := hd hQ
  have hV := h.nonneg t (by simp)
  have hσ := h.abs_sigma_le t ht
  set V := ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π
  -- When the density controls σ, the empty gap suffices.
  have hC2 : 0 ≤ 2 * (C + 2 * C ^ 2 * D₂) := by positivity
  have hCε : 0 ≤ C / ε' := by positivity
  rcases le_or_gt |shapeSigma π S a t| ((K + C / ε') * V) with hsmall | hlarge
  · refine ⟨t, t, le_rfl, by linarith, by linarith, by simp, hsmall.trans ?_⟩
    rw [sub_self, min_eq_right zero_le_one, Real.zero_rpow (by norm_num), zero_add]
    exact mul_le_mul_of_nonneg_right (by linarith) hV
  have hK1 : K * V < |shapeSigma π S a t| :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) hV) hlarge
  have hV1 : V < ε' := by
    by_contra! hbig
    have hbound : C ≤ C / ε' * V := (div_mul_cancel₀ C hε'.ne').symm.trans_le (by gcongr)
    linarith [mul_nonneg (by linarith : 0 ≤ K) hV]
  -- Find a zero e of the density, taking e = t when V vanishes.
  obtain ⟨e, he, hve, hdist⟩ : ∃ e ∈ (densityOfStates (profileKernel π S) a π).support,
      (∫ x, (extendedSolution (profileKernel π S) a e x).im ∂π) = 0 ∧
      |t - e| ≤ D₂ * (V ^ 2 * |shapeSigma π S a t|) := by
    rcases hV.eq_or_lt with hzero | hpos
    · exact ⟨t, ht, hzero.symm, by rw [sub_self, abs_zero]; positivity⟩
    obtain ⟨e, he, hve, -, -, hdist, -⟩ := hz hQ t hpos
      (hV1.le.trans (min_le_left _ _)) hK1.le
    exact ⟨e, he, hve, hdist⟩
  have hte : |t - e| ≤ min 1 δ := by
    have hsmall : V ≤ min 1 (min 1 δ / (D₂ * C)) := hV1.le.trans (min_le_right _ _)
    obtain ⟨hunit, hradius⟩ := le_min_iff.mp hsmall
    calc |t - e| ≤ D₂ * (V * C) := hdist.trans (by
            gcongr
            exact pow_le_of_le_one hV hunit two_ne_zero)
      _ = V * (D₂ * C) := by ring
      _ ≤ _ := (le_div_iff₀ (by positivity)).mp hradius
  -- Transfer the gap estimate from e to t by Hölder continuity.
  obtain ⟨c, d, h1, h2, h3, h4⟩ := h0 hQ e he hve
  obtain ⟨h5, h6⟩ := abs_le.1 (hte.trans (min_le_right _ _))
  refine ⟨c, d, h1.trans h2, by linarith, by linarith, h3, ?_⟩
  have hn : ‖(e : ℂ) - t‖ = |t - e| := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_comm]
  have h7 := h.abs_sigma_sub_le t ht e (by simp) (hn.trans_le (hte.trans (min_le_left _ _)))
  rw [hn] at h7
  have h8 := abs_le_abs_add_mul (abs_nonneg (t - e)) (by linarith) hV (by linarith) hdist h7
  have hm := Real.rpow_nonneg (le_min zero_le_one (sub_nonneg.2 (h1.trans h2))) 3⁻¹
  set q := min 1 (d - c) ^ (3⁻¹ : ℝ)
  have h9 : 0 ≤ (K + C / ε' + 2 * (C + 2 * C ^ 2 * D₂)) * q := mul_nonneg (by linarith) hm
  have h10 : 0 ≤ (2 * D₁ + K + C / ε') * V := mul_nonneg (by linarith) hV
  have h11 : 0 ≤ C ^ 2 * D₂ * V := by positivity
  linarith

end QVE

end

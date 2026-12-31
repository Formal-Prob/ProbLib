/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.QVE.Cubic.Regularity
public import ProbLib.QVE.Shape.Data

import Architect

/-!
# The support of the density of states

For a bounded solution the support of the density of states is a finite union of compact intervals, and the
number and the lengths of the intervals are controlled by the parameters of the equation. The coefficient
`σ` is positive at the left end and negative at the right end of each interval.

Two intervals of positive density can touch at a point where the density vanishes, a cusp. They belong to
one interval of the support.

## Main statements

* `QVE.IsShapeData.exists_Icc_subset`: every point of the support is in an interval of fixed length that is
  contained in the support.
* `QVE.exists_forall_support_eq_biUnion_Icc`: the support is a finite union of intervals, with the signs of
  `σ` at their ends.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.6 and Section 9.
-/

public section

open CubicEquation MeasureTheory ProbabilityTheory Set Complex
open scoped ENNReal NNReal

namespace QVE

universe u

open Classical in
/-- A compact set of real numbers in which every point has a neighbourhood interval of a fixed length is a
finite union of disjoint intervals. -/
@[blueprint "lem:compact-union-intervals"
  (title := /-- Compact sets that contain intervals of fixed length -/)
  (statement := /-- Let $K\subseteq[-R,R]$ be compact, $\ell>0$, and let every point of $K$ be in an interval of length $\ell$ that is contained in $K$. Then $K$ is a finite union of disjoint compact intervals of length at least $\ell$, and their number is at most the number of integers between $\lfloor-R/\ell\rfloor$ and $\lceil R/\ell\rceil$. -/)
  (proof := /-- Every connected component of $K$ contains an interval of length $\ell$ and hence a multiple of $\ell$. -/)
  (latexEnv := "lemma")]
private theorem exists_finset_eq_biUnion_Icc {K : Set ℝ} {R ℓ : ℝ} (hK : IsCompact K) (hℓ : 0 < ℓ)
    (hR : K ⊆ Icc (-R) R) (h : ∀ t ∈ K, ∃ c, t ∈ Icc c (c + ℓ) ∧ Icc c (c + ℓ) ⊆ K) :
    ∃ s : Finset (ℝ × ℝ), s.card ≤ (Finset.Icc ⌊-R / ℓ⌋ ⌈R / ℓ⌉).card ∧
      (∀ p ∈ s, p.1 + ℓ ≤ p.2) ∧ (s : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2) ∧
      K = ⋃ p ∈ s, Icc p.1 p.2 := by
  set g : ℤ → ℝ × ℝ := fun k ↦
    (sInf (connectedComponentIn K (k * ℓ)), sSup (connectedComponentIn K (k * ℓ)))
  have hg {k : ℤ} (hk : (k : ℝ) * ℓ ∈ K) :
      Icc (g k).1 (g k).2 = connectedComponentIn K (k * ℓ) := by
    have hcl : IsClosed (connectedComponentIn K (k * ℓ)) := isClosed_of_closure_subset <|
      isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hk))
        (closure_minimal (connectedComponentIn_subset _ _) hK.isClosed)
    exact (eq_Icc_of_connected_compact (isConnected_connectedComponentIn_iff.2 hk)
      (hK.of_isClosed_subset hcl (connectedComponentIn_subset _ _))).symm
  refine ⟨((Finset.Icc ⌊-R / ℓ⌋ ⌈R / ℓ⌉).filter fun k : ℤ ↦ (k : ℝ) * ℓ ∈ K).image g,
    Finset.card_image_le.trans (Finset.card_filter_le _ _), ?_, ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_filter, forall_exists_index, and_imp]
    rintro _ k - hk rfl
    obtain ⟨c, hc, hcK⟩ := h _ hk
    have h1 := isPreconnected_Icc.subset_connectedComponentIn hc hcK
    rw [← hg hk] at h1
    have h2 := h1 (left_mem_Icc.2 (by linarith))
    have h3 := h1 (right_mem_Icc.2 (by linarith))
    linarith [h2.1, h3.2]
  · intro p hp p' hp' hne
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter] at hp hp'
    obtain ⟨k, ⟨-, hk⟩, rfl⟩ := hp
    obtain ⟨k', ⟨-, hk'⟩, rfl⟩ := hp'
    refine disjoint_left.2 fun x hx hx' ↦ hne ?_
    change x ∈ Icc (g k).1 (g k).2 at hx
    change x ∈ Icc (g k').1 (g k').2 at hx'
    rw [hg hk] at hx
    rw [hg hk'] at hx'
    simp only [g, connectedComponentIn_eq hx, connectedComponentIn_eq hx']
  · ext t
    simp only [mem_iUnion, Finset.mem_image, Finset.mem_filter, exists_prop]
    constructor
    · intro ht
      obtain ⟨c, hc, hcK⟩ := h t ht
      have h1 : (⌈c / ℓ⌉ : ℝ) * ℓ ∈ Icc c (c + ℓ) := by
        constructor
        · rw [← div_le_iff₀ hℓ]; exact Int.le_ceil _
        · have := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one (c / ℓ)).le hℓ.le
          rwa [add_mul, div_mul_cancel₀ _ hℓ.ne', one_mul] at this
      have h2 := hR (hcK h1)
      refine ⟨g ⌈c / ℓ⌉, ⟨⌈c / ℓ⌉, ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, hcK h1⟩, rfl⟩, ?_⟩
      · refine Int.floor_le_iff.2 ?_
        rw [div_lt_iff₀ hℓ]
        nlinarith [h2.1]
      · exact_mod_cast ((le_div_iff₀ hℓ).2 h2.2).trans (Int.le_ceil _)
      · rw [hg (hcK h1)]
        exact isPreconnected_Icc.subset_connectedComponentIn h1 hcK hc
    · rintro ⟨_, ⟨k, ⟨-, hk⟩, rfl⟩, ht⟩
      rw [hg hk] at ht
      exact connectedComponentIn_subset _ _ ht

namespace IsShapeData

variable {V σ : ℂ → ℝ} {μ : Measure ℝ} {δ C : ℝ}

/-- Between two edges at a small distance the coefficient cannot change its sign from minus to plus. -/
@[blueprint "lem:shape-data-no-sign-change"
  (title := /-- No sign change between near zeros -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $a<b\le a+(\delta/C)^3$, $[a,b]\subseteq\operatorname{supp}\mu$, $V(a)=0$ and $V\ne0$ on $(a,b)$. Then $\sigma(a)<0<\sigma(b)$ is impossible. -/)
  (proof := /-- By \cref{lem:shape-data-sigma-continuous} there is $u\in(a,b)$ with $\sigma(u)=0$. The point $u$ is in the support, \cref{lem:shape-data-mem-support}. There $V(u)$ is positive and at most $\delta$, and the lower bound at a point of small density gives $V(a)>0$, because the function of \cref{def:edge-size} is non-negative, \cref{lem:edge-size-pow}. -/)
  (latexEnv := "lemma")]
private theorem not_sigma_neg_pos (h : IsShapeData V σ μ δ C) {a b : ℝ} (hab : a < b)
    (hba : b - a ≤ (δ / C) ^ 3) (hK : Icc a b ⊆ μ.support) (hne : ∀ r ∈ Ioo a b, V r ≠ 0)
    (hva : V a = 0) (hσa : σ a < 0) (hσb : 0 < σ b) : False := by
  have hC := h.one_le
  have hδ := h.delta_pos
  have hC0 : 0 < C := by linarith
  have h1 : 0 < δ / C := by positivity
  have h2 : δ / C ≤ 1 := (div_le_one hC0).2 (h.delta_le_one.trans hC)
  have h3 : (δ / C) ^ 3 ≤ δ :=
    (pow_le_of_le_one h1.le h2 (by norm_num)).trans (div_le_self hδ.le hC)
  obtain ⟨u, hu, hσu⟩ := isPreconnected_Icc.intermediate_value (left_mem_Icc.2 hab.le)
    (right_mem_Icc.2 hab.le) (h.continuousOn_sigma.mono hK)
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hσa.le, hσb.le⟩)
  dsimp only at hσu
  have hua : a < u := hu.1.lt_of_ne (by rintro rfl; exact hσa.ne hσu)
  have hub : u < b := hu.2.lt_of_ne (by rintro rfl; exact hσb.ne' hσu)
  have hVu : 0 < V u := (h.nonneg u (by simp)).lt_of_ne (hne u ⟨hua, hub⟩).symm
  have hn : ‖((a : ℂ) - u)‖ = u - a := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_pos (by linarith)]
  have h4 : V u ≤ δ := by
    have h5 := h.abs_sub_le u a (by simp) (by simp)
    rw [hva, sub_zero, norm_sub_rev, hn] at h5
    calc V u ≤ C * (u - a) ^ (3⁻¹ : ℝ) := (le_abs_self _).trans h5
      _ ≤ C * ((δ / C) ^ 3) ^ (3⁻¹ : ℝ) := by gcongr; linarith
      _ = C * (δ / C) := by rw [← Real.rpow_natCast_mul h1.le]; norm_num
      _ = δ := by field_simp
  have h6 := h.le_add u (h.mem_of_ne_zero hVu.ne') h4 (a - u) (by simp) (by rw [hn]; linarith)
    (.inl (by rw [hσu, zero_mul]))
  rw [add_sub_cancel, hva] at h6
  have h7 := (edgeSize_nonneg_and_pow (pow_nonneg (abs_nonneg (σ u)) 3)
    (norm_nonneg ((a : ℂ) - u))).1
  exact absurd h6 (not_le.2 (by positivity))

-- leanbrowse: supporting = intervals of fixed length
/-- Every point of the support is in an interval of fixed length that is contained in the support. -/
@[blueprint "lem:shape-data-interval"
  (title := /-- Intervals in the support -/)
  (statement := /-- For shape data, \cref{def:shape-data}, every point of $\operatorname{supp}\mu$ is in an interval of length $\ell=\frac12(\delta/C)^3$ that is contained in $\operatorname{supp}\mu$. -/)
  (proof := /-- If this fails at $t$, there are a largest zero $a\le t$ and a smallest zero $b\ge t$ of $V$, which is continuous by \cref{lem:shape-data-continuous}, both at distance at most $\ell$ from $t$, and $[a,b]\subseteq\operatorname{supp}\mu$ by \cref{lem:shape-data-mem-support}. If $\sigma(a)\ge0$, then $[a,a+\ell]$ is in the support by \cref{lem:shape-data-side}, a contradiction. So $\sigma(a)<0$, and in the same way $\sigma(b)>0$. This contradicts \cref{lem:shape-data-no-sign-change}. -/)
  (latexEnv := "lemma")]
theorem exists_Icc_subset (h : IsShapeData V σ μ δ C) {t : ℝ}
    (ht : t ∈ μ.support) :
    ∃ c, t ∈ Icc c (c + (δ / C) ^ 3 / 2) ∧ Icc c (c + (δ / C) ^ 3 / 2) ⊆ μ.support := by
  have hC := h.one_le
  have hδ := h.delta_pos
  have hC0 : 0 < C := by linarith
  have h1 : 0 < δ / C := by positivity
  have h2 : δ / C ≤ 1 := (div_le_one hC0).2 (h.delta_le_one.trans hC)
  have h3 : (δ / C) ^ 3 ≤ δ :=
    (pow_le_of_le_one h1.le h2 (by norm_num)).trans (div_le_self hδ.le hC)
  have hl : 0 < (δ / C) ^ 3 := by positivity
  set ℓ := (δ / C) ^ 3 / 2 with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hZ : IsClosed {r : ℝ | V r = 0} := isClosed_eq h.continuous continuous_const
  by_contra! H
  obtain ⟨r, hr, hrK⟩ := not_subset.1 (H t ⟨le_rfl, by linarith⟩)
  obtain ⟨r', hr', hrK'⟩ := not_subset.1 (H (t - ℓ) ⟨by linarith, by linarith⟩)
  rw [sub_add_cancel] at hr'
  obtain ⟨b, ⟨hvb, hb⟩, hbmin⟩ := (isCompact_Icc.inter_left hZ).exists_isLeast
    ⟨r, h.eq_zero r hrK, hr⟩
  obtain ⟨a, ⟨hva, ha⟩, hamax⟩ := (isCompact_Icc.inter_left hZ).exists_isGreatest
    ⟨r', h.eq_zero r' hrK', hr'⟩
  have hab : a ≤ b := ha.2.trans hb.1
  have hne (r : ℝ) (hr : r ∈ Ioo a b) : V r ≠ 0 := fun h0 ↦ by
    rcases le_total r t with h4 | h4
    · exact absurd (hamax ⟨h0, ha.1.trans hr.1.le, h4⟩) (not_le.2 hr.1)
    · exact absurd (hbmin ⟨h0, h4, hr.2.le.trans hb.2⟩) (not_le.2 hr.2)
  have hK : Icc a b ⊆ μ.support := by
    rcases hab.eq_or_lt with h4 | h4
    · have : a = t := le_antisymm ha.2 (h4 ▸ hb.1)
      rw [← h4, Icc_self, this]
      exact singleton_subset_iff.2 ht
    · rw [← closure_Ioo h4.ne]
      exact closure_minimal (fun r hr ↦ h.mem_of_ne_zero (hne r hr)) μ.isClosed_support
  have hσa : σ a < 0 := by
    by_contra! h4
    refine H a ⟨ha.2, by linarith [ha.1]⟩ fun r hr ↦ ?_
    have h5 := h.add_mem_support (hK (left_mem_Icc.2 hab)) hva (s := r - a)
      (by rw [abs_of_nonneg (by linarith [hr.1])]; linarith [hr.2])
      (mul_nonneg h4 (by linarith [hr.1]))
    rwa [add_sub_cancel] at h5
  have hσb : 0 < σ b := by
    by_contra! h4
    refine H (b - ℓ) ⟨by linarith [hb.2], by linarith [hb.1]⟩ fun r hr ↦ ?_
    rw [sub_add_cancel] at hr
    have h5 := h.add_mem_support (hK (right_mem_Icc.2 hab)) hvb (s := r - b)
      (by rw [abs_of_nonpos (by linarith [hr.2])]; linarith [hr.1])
      (mul_nonneg_of_nonpos_of_nonpos h4 (by linarith [hr.2]))
    rwa [add_sub_cancel] at h5
  have hlt : a < b := hab.lt_of_ne (by rintro rfl; linarith)
  exact h.not_sigma_neg_pos hlt (by linarith [ha.1, hb.2]) hK hne hva hσa hσb

/-- The sign and the size of `σ` at an end point of a gap. -/
@[blueprint "lem:edge-sigma-gap"
  (title := /-- The coefficient at the end of a gap -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $e\in\operatorname{supp}\mu$, $|s|=1$ and $\Delta>0$, and suppose that $e-sr\notin\operatorname{supp}\mu$ for $0<r<\Delta$. Then $V(e)=0$, $\sigma(e)s>0$ and $\min(\Delta,\delta)\le2C|\sigma(e)|^3$. -/)
  (proof := /-- $V$ vanishes off the support, and it is continuous, \cref{lem:shape-data-continuous}. Use \cref{lem:shape-data-short-gap} at the distance $\frac12\min(\Delta,\delta)$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = coefficient at a gap
theorem sigma_of_gap (h : IsShapeData V σ μ δ C) {e s Δ : ℝ} (hs : |s| = 1) (hΔ : 0 < Δ)
    (he : e ∈ μ.support) (hgap : ∀ r ∈ Ioo 0 Δ, e - s * r ∉ μ.support) :
    V e = 0 ∧ 0 < σ e * s ∧ min Δ δ ≤ 2 * C * |σ e| ^ 3 := by
  have hδ := h.delta_pos
  have hV (r : ℝ) (hr : r ∈ Ioo 0 Δ) : V ((e - s * r : ℝ) : ℂ) = 0 := h.eq_zero _ (hgap r hr)
  have hcont : Continuous fun r : ℝ ↦ V ((e - s * r : ℝ) : ℂ) :=
    h.continuous.comp (g := fun t : ℝ ↦ V t) (f := fun r ↦ e - s * r) (by fun_prop)
  have hVe : V e = 0 := by
    have h1 : closure (Ioo 0 Δ) ⊆ {r : ℝ | V ((e - s * r : ℝ) : ℂ) = 0} :=
      closure_minimal hV (isClosed_eq hcont continuous_const)
    rw [closure_Ioo hΔ.ne] at h1
    simpa using h1 (left_mem_Icc.2 hΔ.le)
  set r := min Δ δ / 2 with hr
  have hm : 0 < min Δ δ := lt_min hΔ hδ
  have hr0 : 0 < r := by positivity
  have hrΔ : r < Δ := by linarith [min_le_left Δ δ]
  have habs : |-(s * r)| = r := by rw [abs_neg, abs_mul, hs, one_mul, abs_of_pos hr0]
  obtain ⟨h1, h2⟩ := h.sigma_mul_neg_and_abs_lt he hVe (s := -(s * r))
    (abs_pos.1 (by rwa [habs])) (by rw [habs]; linarith [min_le_right Δ δ])
    (by have := hV r ⟨hr0, hrΔ⟩; push_cast at this ⊢; rwa [← sub_eq_add_neg])
  rw [habs] at h2
  refine ⟨hVe, ?_, by linarith⟩
  by_contra! h3
  nlinarith

/-- The ends of the intervals of a finite disjoint union that is equal to the support. -/
@[blueprint "lem:shape-data-ends"
  (title := /-- The ends of the intervals of the support -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $\operatorname{supp}\mu$ be the union of finitely many disjoint compact intervals, and let $[\alpha,\beta]$ with $\alpha\le\beta$ be one of them. Then $V(\alpha)=V(\beta)=0$ and $\sigma(\beta)<0<\sigma(\alpha)$. -/)
  (proof := /-- The union of the other intervals is closed and does not contain $\alpha$ and $\beta$. So a short interval on the left of $\alpha$ and one on the right of $\beta$ do not meet the support. Use \cref{lem:edge-sigma-gap}. -/)
  (latexEnv := "lemma")]
private theorem ends (h : IsShapeData V σ μ δ C) {s : Finset (ℝ × ℝ)}
    (hs : (s : Set (ℝ × ℝ)).PairwiseDisjoint fun p ↦ Icc p.1 p.2)
    (hK : μ.support = ⋃ p ∈ s, Icc p.1 p.2) {p : ℝ × ℝ} (hp : p ∈ s) (hle : p.1 ≤ p.2) :
    V p.1 = 0 ∧ 0 < σ p.1 ∧ V p.2 = 0 ∧ σ p.2 < 0 := by
  have hsub : Icc p.1 p.2 ⊆ μ.support := hK ▸ subset_biUnion_of_mem (u := fun p : ℝ × ℝ ↦
    Icc p.1 p.2) (Finset.mem_coe.2 hp)
  have hcl : IsClosed (⋃ q ∈ s.erase p, Icc q.1 q.2) :=
    (s.erase p).finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_Icc
  have hfar {e : ℝ} (he : e ∈ Icc p.1 p.2) : ∃ d > 0, ∀ r : ℝ, |r - e| < d → r ∉ Icc p.1 p.2 →
      r ∉ μ.support := by
    have he' : e ∉ ⋃ q ∈ s.erase p, Icc q.1 q.2 := by
      simp only [mem_iUnion, not_exists]
      exact fun q hq heq ↦ disjoint_left.1 (hs (Finset.mem_of_mem_erase hq) hp
        (Finset.ne_of_mem_erase hq)) heq he
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl e he'
    refine ⟨d, hd, fun r hr hrp hrs ↦ hball (by rwa [Metric.mem_ball, Real.dist_eq]) ?_⟩
    rw [hK] at hrs
    simp only [mem_iUnion] at hrs ⊢
    obtain ⟨q, hq, hrq⟩ := hrs
    exact ⟨q, Finset.mem_erase.2 ⟨fun h1 ↦ hrp (h1 ▸ hrq), hq⟩, hrq⟩
  obtain ⟨d, hd, hd'⟩ := hfar (left_mem_Icc.2 hle)
  obtain ⟨d', hd0, hd0'⟩ := hfar (right_mem_Icc.2 hle)
  obtain ⟨h1, h2, -⟩ := h.sigma_of_gap (s := 1) (by simp) hd (hsub (left_mem_Icc.2 hle))
    fun r hr ↦ hd' _ (by rw [abs_lt]; constructor <;> linarith [hr.1, hr.2])
      fun h3 ↦ by linarith [h3.1, hr.1]
  obtain ⟨h3, h4, -⟩ := h.sigma_of_gap (s := -1) (by simp) hd0 (hsub (right_mem_Icc.2 hle))
    fun r hr ↦ hd0' _ (by rw [abs_lt]; constructor <;> linarith [hr.1, hr.2])
      fun h3 ↦ by linarith [h3.2, hr.1]
  exact ⟨h1, by linarith, h3, by linarith⟩

end IsShapeData

/-- **The support is a finite union of intervals.** The number of the intervals is at most `N` and their
lengths are at least `ℓ`, where `N` and `ℓ` depend only on the parameters of the equation. The density
vanishes at the ends of each interval, and `σ` is positive at the left end and negative at the right end.
The density can also vanish at interior points of the intervals. -/
@[blueprint "thm:support-finite-union"
  (title := /-- The support is a finite union of intervals -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there are $\ell>0$ and $N\in\mathbb N$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. Then the support of the density of states, \cref{def:density-of-states}, is the union of at most $N$ disjoint compact intervals $[\alpha,\beta]$ of length at least $\ell$. For each of them $V(\alpha)=V(\beta)=0$ and $\sigma(\beta)<0<\sigma(\alpha)$, where $V(z)=\int\operatorname{Im}\hat m(z)\,d\pi$, \cref{def:qve-extended-solution}, and $\sigma$ is the function of \cref{def:shape-sigma}. -/)
  (proof := /-- Use the properties of \cref{def:shape-data}, which hold by \cref{thm:shape-data-exists}. By \cref{lem:shape-data-interval} every point of the support is in an interval of length $\ell$ contained in the support. So the first part is \cref{lem:compact-union-intervals}, and the second part is \cref{lem:shape-data-ends}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_support_eq_biUnion_Icc (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ (ℓ : ℝ) (N : ℕ), 0 < ℓ ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∃ s : Finset (ℝ × ℝ), s.card ≤ N ∧ (∀ p ∈ s, p.1 + ℓ ≤ p.2) ∧
        (s : Set (ℝ × ℝ)).PairwiseDisjoint (fun p ↦ Icc p.1 p.2) ∧
        (densityOfStates (profileKernel π S) a π).support = ⋃ p ∈ s, Icc p.1 p.2 ∧
        ∀ p ∈ s, ∫ x, (extendedSolution (profileKernel π S) a p.1 x).im ∂π = 0 ∧
          0 < shapeSigma π S a p.1 ∧
          ∫ x, (extendedSolution (profileKernel π S) a p.2 x).im ∂π = 0 ∧
          shapeSigma π S a p.2 < 0 := by
  obtain ⟨δ, C, hδ, hC, hd⟩ := exists_forall_isShapeData.{u} M A Φ ρ L
  have hC0 : 0 < C := by linarith
  refine ⟨(δ / C) ^ 3 / 2,
    (Finset.Icc ⌊-C / ((δ / C) ^ 3 / 2)⌋ ⌈C / ((δ / C) ^ 3 / 2)⌉).card, by positivity, ?_⟩
  intro X _ π _ S a hQ
  have h := hd hQ
  have hℓ : 0 < (δ / C) ^ 3 / 2 := by positivity
  obtain ⟨s, hcard, hlen, hdisj, hK⟩ := exists_finset_eq_biUnion_Icc
    (isCompact_Icc.of_isClosed_subset Measure.isClosed_support h.support_subset) hℓ
    h.support_subset fun t ht ↦ h.exists_Icc_subset ht
  exact ⟨s, hcard, hlen, hdisj, hK, fun p hp ↦ h.ends hdisj hK hp (by linarith [hlen p hp])⟩

end QVE

end

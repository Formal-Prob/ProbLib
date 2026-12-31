/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Topology.Order.LocalExtr
public import ProbLib.QVE.Cubic.Regularity

import Architect
import Mathlib.Tactic.FieldSimp
import ProbLib.Analysis.Cubic.CubeRoot
import ProbLib.Analysis.Cubic.EdgeSize
import ProbLib.QVE.Shape.Zeros

/-!
# Small values of the density

Let `V` be the average of the imaginary part of the extended solution on the line. This file describes
where `V` is small on the support of the density of states. The points `t` of the support with `V(t) ≤ ε`
are within a distance of order `ε²` of an end of an interval of the support, or within a distance of order
`ε³` of an interior local minimum of `V` with value at most `ε`. A finite set of such minima is enough,
and its points are far from each other and from the ends. The zeros of `V` in the interior of the support
are among these minima.

The reasons are as follows. At an interior local minimum with a small value, `|σ|` is at most of the order of
`V²`, because the slope of `V` does not vanish otherwise. So `V` grows like a cube root around the minimum, and
two minima with values at most `ε` are either at distance of order `ε³` or far from each other. If `|σ(t)|` is
large compared with `V(t)`, there is a zero of `V` near `t`, and it is an end of the support. In the
other case `V` is larger than `V(t)` at two points on both sides of `t`, and there is a local minimum between
them.

## Main definitions

* `QVE.smallMinima`: the interior local minima with value at most `ε`.
* `QVE.IsMinimaCover`: a finite set of small minima that describes all small values.

## Main statements

* `QVE.exists_forall_abs_shapeSigma_le_of_mem_smallMinima`: the size of `σ` at a small local minimum.
* `QVE.exists_forall_isMinimaCover`: the points with small values.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Theorem 2.6 (i) and Section 9.4. The proof is different from the one
  in the paper.
-/

@[expose] public section

open CubicEquation MeasureTheory ProbabilityTheory Set Complex Filter
open scoped ENNReal NNReal Topology

namespace QVE

universe u

/-- The local minima of `v` in the interior of `K` at which `v` is at most `ε`. If `v` vanishes at an interior
point of `K` and `v ≥ 0`, this point belongs to the set for every `ε ≥ 0`. The set can be empty. -/
@[blueprint "def:small-minima"
  (title := /-- Small interior minima -/)
  (statement := /-- For $K\subseteq\mathbb R$, $v\colon\mathbb R\to\mathbb R$ and $\varepsilon\in\mathbb R$ let $M_\varepsilon$ be the set of the points $\gamma$ in the interior of $K$ at which $v$ has a local minimum and $v(\gamma)\le\varepsilon$. -/)]
def smallMinima (K : Set ℝ) (v : ℝ → ℝ) (ε : ℝ) : Set ℝ :=
  {γ | γ ∈ interior K ∧ IsLocalMin v γ ∧ v γ ≤ ε}

/-- A finite set `Γ` of small interior minima of `v` that describes the set where `v ≤ ε` on `K`. Here `K` is
the union of the intervals `[p.1, p.2]`, `p ∈ s`. All points of `K` with `v ≤ ε` are close to an end of an
interval or to a point of `Γ`, and the points of `Γ` are far from each other and from the ends. The set `Γ` can
be empty. -/
@[blueprint "def:minima-cover"
  (title := /-- A set of minima that describes the small values -/)
  (statement := /-- Let $K\subseteq\mathbb R$, let $s$ be a finite set of pairs $(\alpha,\beta)$ of real numbers, $v\colon\mathbb R\to\mathbb R$, $\varepsilon>0$ and $C\ge1$. A finite set $\Gamma\subseteq M_\varepsilon$, \cref{def:small-minima}, is a \emph{cover of the small values} if $|\Gamma|\le C$, $|\gamma-\gamma^\prime|\ge C^{-1}$ for $\gamma\ne\gamma^\prime$ in $\Gamma$, $|\gamma-\alpha|\ge C^{-1}$ and $|\gamma-\beta|\ge C^{-1}$ for $\gamma\in\Gamma$ and $(\alpha,\beta)\in s$, and if every $t\in K$ with $v(t)\le\varepsilon$ is in $[\alpha,\alpha+C\varepsilon^2]$ or $[\beta-C\varepsilon^2,\beta]$ for some $(\alpha,\beta)\in s$ or in $[\gamma-C\varepsilon^3,\gamma+C\varepsilon^3]$ for some $\gamma\in\Gamma$. -/)]
structure IsMinimaCover (K : Set ℝ) (s : Finset (ℝ × ℝ)) (v : ℝ → ℝ) (Γ : Finset ℝ) (ε C : ℝ) :
    Prop where
  /-- The points are interior local minima with small values. -/
  subset : ∀ γ ∈ Γ, γ ∈ smallMinima K v ε
  /-- The number of points is bounded. -/
  card_le : (Γ.card : ℝ) ≤ C
  /-- Different points are far from each other. -/
  inv_le_abs_sub : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → C⁻¹ ≤ |γ - γ'|
  /-- The points are far from the ends of the intervals. -/
  inv_le_abs_sub_end : ∀ γ ∈ Γ, ∀ p ∈ s, C⁻¹ ≤ |γ - p.1| ∧ C⁻¹ ≤ |γ - p.2|
  /-- Points with small values are close to an end or to a point of the set. -/
  cover : {t ∈ K | v t ≤ ε} ⊆ (⋃ p ∈ s, Icc p.1 (p.1 + C * ε ^ 2)) ∪
    (⋃ p ∈ s, Icc (p.2 - C * ε ^ 2) p.2) ∪ ⋃ γ ∈ Γ, Icc (γ - C * ε ^ 3) (γ + C * ε ^ 3)

/-- The constant in a cover of the small values can be increased. -/
-- leanbrowse: supporting = the choice of constants
@[blueprint "lem:minima-cover-mono"
  (title := /-- A larger constant in a cover -/)
  (statement := /-- Let $\Gamma$ be a cover of the small values with $\varepsilon\ge0$ and $C>0$, \cref{def:minima-cover}, and $C\le C^\prime$. Then it is a cover of the small values with $\varepsilon$ and $C^\prime$. -/)
  (proof := /-- Clear. -/)
  (latexEnv := "lemma")]
theorem IsMinimaCover.mono {K : Set ℝ} {s : Finset (ℝ × ℝ)} {v : ℝ → ℝ} {Γ : Finset ℝ}
    {ε C C' : ℝ} (h : IsMinimaCover K s v Γ ε C) (hε : 0 ≤ ε) (hC : 0 < C) (hCC : C ≤ C') :
    IsMinimaCover K s v Γ ε C' where
  subset := h.subset
  card_le := h.card_le.trans hCC
  inv_le_abs_sub γ hγ γ' hγ' hne := (inv_anti₀ hC hCC).trans (h.inv_le_abs_sub γ hγ γ' hγ' hne)
  inv_le_abs_sub_end γ hγ p hp := (h.inv_le_abs_sub_end γ hγ p hp).imp
    (inv_anti₀ hC hCC).trans (inv_anti₀ hC hCC).trans
  cover := by
    refine h.cover.trans (union_subset_union (union_subset_union ?_ ?_) ?_) <;>
      refine iUnion₂_mono fun _ _ ↦ Icc_subset_Icc ?_ ?_ <;> first | exact le_rfl | gcongr

/-- For large `ε` no minima are needed: the whole set is close to the left ends. -/
@[blueprint "lem:minima-cover-large"
  (title := /-- Large values -/)
  (statement := /-- Let $K\subseteq[-R,R]$ be the union of the intervals $[\alpha,\beta]$ for $(\alpha,\beta)$ in a finite set, $0<\varepsilon_0\le\varepsilon$, $C\ge0$ and $2R\le C\varepsilon_0^2$. Then the empty set is a cover of the small values with $\varepsilon$ and $C$, \cref{def:minima-cover}. -/)
  (proof := /-- For $t\in[\alpha,\beta]$ one has $t-\alpha\le2R\le C\varepsilon^2$. -/)
  (latexEnv := "lemma")]
private theorem isMinimaCover_empty {K : Set ℝ} {s : Finset (ℝ × ℝ)} {v : ℝ → ℝ} {ε ε₀ C R : ℝ}
    (hK : K = ⋃ p ∈ s, Icc p.1 p.2) (hR : K ⊆ Icc (-R) R) (h0 : 0 < ε₀) (hε : ε₀ ≤ ε) (hC : 0 ≤ C)
    (hCR : 2 * R ≤ C * ε₀ ^ 2) : IsMinimaCover K s v ∅ ε C where
  subset := by simp
  card_le := by simpa using hC
  inv_le_abs_sub := by simp
  inv_le_abs_sub_end := by simp
  cover := by
    rintro t ⟨ht, -⟩
    have h2 := (hR ht).2
    rw [hK] at ht
    obtain ⟨p, hp, h1⟩ := mem_iUnion₂.1 ht
    have h3 : p.1 ∈ K := hK ▸ mem_iUnion₂.2 ⟨p, hp, left_mem_Icc.2 (h1.1.trans h1.2)⟩
    have h4 := (hR h3).1
    have h5 : C * ε₀ ^ 2 ≤ C * ε ^ 2 := by gcongr
    exact .inl (.inl (mem_iUnion₂.2 ⟨p, hp, h1.1, by linarith⟩))

/-- A set of real numbers in which two points are either close or far from each other has a finite subset of
points that are far from each other such that every point is close to one of them. -/
@[blueprint "lem:cluster-selection"
  (title := /-- Choice of one point in every cluster -/)
  (statement := /-- Let $R\in\mathbb R$, $\delta>0$, $\eta\ge0$ and $G\subseteq[-R,R]$ such that $|g-g^\prime|\le\eta$ or $|g-g^\prime|>\delta$ for all $g,g^\prime\in G$. There is a finite $F\subseteq G$ with at most $|\{k\in\mathbb Z:\lfloor-R/\delta\rfloor\le k\le\lfloor R/\delta\rfloor\}|$ points such that $|f-f^\prime|>\delta$ for $f\ne f^\prime$ in $F$, and every point of $G$ is at distance at most $\eta$ from a point of $F$. -/)
  (proof := /-- If $|f-f^\prime|>\delta$, then $\lfloor f/\delta\rfloor\ne\lfloor f^\prime/\delta\rfloor$. So the number of points of a finite subset of $G$ with distances larger than $\delta$ is bounded. Take such a set with the largest number of points. -/)
  (latexEnv := "lemma")]
private theorem exists_finset_separated {G : Set ℝ} {R δ η : ℝ} (hδ : 0 < δ)
    (hη : 0 ≤ η) (hR : G ⊆ Icc (-R) R) (h : ∀ g ∈ G, ∀ g' ∈ G, |g - g'| ≤ η ∨ δ < |g - g'|) :
    ∃ F : Finset ℝ, ↑F ⊆ G ∧ F.card ≤ (Finset.Icc ⌊-R / δ⌋ ⌊R / δ⌋).card ∧
      (∀ f ∈ F, ∀ f' ∈ F, f ≠ f' → δ < |f - f'|) ∧ ∀ g ∈ G, ∃ f ∈ F, |g - f| ≤ η := by
  classical
  let P (F : Finset ℝ) : Prop := ↑F ⊆ G ∧ ∀ f ∈ F, ∀ f' ∈ F, f ≠ f' → δ < |f - f'|
  have hcard {F : Finset ℝ} (hF : P F) : F.card ≤ (Finset.Icc ⌊-R / δ⌋ ⌊R / δ⌋).card := by
    refine Finset.card_le_card_of_injOn (fun f ↦ ⌊f / δ⌋) (fun f hf ↦ ?_) fun f hf f' hf' hff ↦ ?_
    · have := hR (hF.1 hf)
      exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨Int.floor_le_floor (by gcongr; exact this.1),
        Int.floor_le_floor (by gcongr; exact this.2)⟩)
    · by_contra hne
      have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hff
      rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h1
      exact absurd (hF.2 f hf f' hf' hne) (not_lt.2 h1.le)
  have hb : BddAbove {n | ∃ F, P F ∧ F.card = n} := ⟨_, by rintro _ ⟨F, hF, rfl⟩; exact hcard hF⟩
  obtain ⟨F, hF, hFn⟩ := Nat.sSup_mem
    (s := {n | ∃ F, P F ∧ F.card = n}) ⟨0, ∅, by simp [P], Finset.card_empty⟩ hb
  refine ⟨F, hF.1, hcard hF, hF.2, fun g hg ↦ ?_⟩
  by_contra! hfar
  have hfar' (f : ℝ) (hf : f ∈ F) : δ < |g - f| :=
    (h g hg f (hF.1 hf)).resolve_left (not_le.2 (hfar f hf))
  have hgF : g ∉ F := fun hgF ↦ by simpa [hη.not_gt] using hfar g hgF
  have hP : P (insert g F) := by
    refine ⟨by simpa [insert_subset_iff] using ⟨hg, hF.1⟩, ?_⟩
    simp only [Finset.mem_insert]
    rintro f (rfl | hf) f' (rfl | hf') hne
    · exact absurd rfl hne
    · exact hfar' f' hf'
    · rw [abs_sub_comm]
      exact hfar' f hf
    · exact hF.2 f hf f' hf' hne
  have h1 := le_csSup hb ⟨_, hP, rfl⟩
  rw [Finset.card_insert_of_notMem hgF, hFn] at h1
  omega

/-- If a point of a union of intervals is close to a point that is not in the interior, then it is close to an
end of its interval. -/
@[blueprint "lem:near-end-of-interval"
  (title := /-- Points near the complement of the interior -/)
  (statement := /-- Let $K$ be the union of the intervals $[\alpha,\beta]$ for $(\alpha,\beta)$ in a finite set $s$, $t\in K$ and $m$ not in the interior of $K$. There is $(\alpha,\beta)\in s$ with $\alpha\le t\le\beta$ and $t-\alpha\le|t-m|$ or $\beta-t\le|t-m|$. -/)
  (proof := /-- Let $t\in[\alpha,\beta]$. Then $m\notin(\alpha,\beta)$. -/)
  (latexEnv := "lemma")]
private theorem exists_end_near {K : Set ℝ} {s : Finset (ℝ × ℝ)} (hK : K = ⋃ p ∈ s, Icc p.1 p.2)
    {t m : ℝ} (ht : t ∈ K) (hm : m ∉ interior K) :
    ∃ p ∈ s, t ∈ Icc p.1 p.2 ∧ (t - p.1 ≤ |t - m| ∨ p.2 - t ≤ |t - m|) := by
  rw [hK] at ht
  obtain ⟨p, hp, htp⟩ := mem_iUnion₂.1 ht
  refine ⟨p, hp, htp, ?_⟩
  by_contra! hc
  refine hm (interior_maximal (Ioo_subset_Icc_self.trans ?_) isOpen_Ioo
    (show m ∈ Ioo p.1 p.2 from ⟨?_, ?_⟩))
  · rw [hK]
    exact subset_biUnion_of_mem (u := fun p : ℝ × ℝ ↦ Icc p.1 p.2) hp
  · linarith [le_abs_self (t - m)]
  · linarith [neg_le_abs (t - m)]

namespace IsShapeData

variable {V σ : ℂ → ℝ} {μ : Measure ℝ} {δ C ε : ℝ}

/-- The size of the coefficient at a small positive local minimum. -/
@[blueprint "lem:shape-data-local-minimum"
  (title := /-- The coefficient at a positive local minimum -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $\gamma$ be a local minimum of $V$ on $\mathbb R$ with $0<V(\gamma)\le\delta$. Then $|\sigma(\gamma)|\le CV(\gamma)^2$. -/)
  (proof := /-- Otherwise the bound for the slope gives points $\gamma+s$ with $\sigma(\gamma)s<0$, $|s|$ arbitrarily small and $V(\gamma+s)<V(\gamma)$. -/)
  (latexEnv := "lemma")]
private theorem abs_sigma_le_of_isLocalMin (h : IsShapeData V σ μ δ C) {γ : ℝ}
    (hγ : IsLocalMin (fun t : ℝ ↦ V t) γ) (hv : 0 < V γ) (hvδ : V γ ≤ δ) :
    |σ γ| ≤ C * V γ ^ 2 := by
  have hC0 : 0 < C := by linarith [h.one_le]
  by_contra! hc
  have hσ : 0 < |σ γ| := lt_of_le_of_lt (by positivity) hc
  obtain ⟨ω₀, hω₀, hsl⟩ := h.slope γ hv hvδ hc.le
  obtain ⟨d, hd, hmin⟩ := Metric.eventually_nhds_iff.1 hγ
  obtain ⟨s, hs, hsd, hσs⟩ : ∃ s : ℝ, 0 < |s| ∧ |s| < min ω₀ d ∧ σ γ * s ≤ 0 := by
    have hm : 0 < min ω₀ d := lt_min hω₀ hd
    rcases le_total 0 (σ γ) with h0 | h0
    · refine ⟨-(min ω₀ d / 2), ?_, ?_, by nlinarith⟩ <;>
        rw [abs_neg, abs_of_pos (by linarith)] <;> linarith
    · refine ⟨min ω₀ d / 2, ?_, ?_, by nlinarith⟩ <;>
        rw [abs_of_pos (by linarith)] <;> linarith
  have h1 := hsl s (-1) (hsd.trans_le (min_le_left _ _)) (.inr rfl) (by linarith)
  have h2 : V γ ≤ V (γ + s) := by
    have := hmin (y := γ + s) (by
      rw [Real.dist_eq, add_sub_cancel_left]
      exact hsd.trans_le (min_le_right _ _))
    simpa using this
  have h3 : 0 ≤ C * ((V (γ + s) - V γ) * (V γ * (|σ γ| + V γ) ^ 2)) :=
    mul_nonneg hC0.le (mul_nonneg (sub_nonneg.2 h2) (by positivity))
  have h4 := mul_pos hσ hs
  linarith

/-- The size of the coefficient at small interior minima, including zeros. -/
@[blueprint "lem:shape-data-small-minimum"
  (title := /-- The coefficient at a small interior minimum -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $\varepsilon\le\delta$ and let $\gamma$ be a point of the set $M_\varepsilon$ of $V|_{\mathbb R}$ and $\operatorname{supp}\mu$, \cref{def:small-minima}. Then $|\sigma(\gamma)|\le CV(\gamma)^2$. -/)
  (proof := /-- If $V(\gamma)>0$, use \cref{lem:shape-data-local-minimum}. If $V(\gamma)=0$, then $\sigma(\gamma)=0$ by \cref{lem:shape-data-interior-zero}. -/)
  (latexEnv := "lemma")]
private theorem abs_sigma_le_of_mem_smallMinima (h : IsShapeData V σ μ δ C) (hε : ε ≤ δ) {γ : ℝ}
    (hγ : γ ∈ smallMinima μ.support (fun t : ℝ ↦ V t) ε) : |σ γ| ≤ C * V γ ^ 2 := by
  obtain ⟨hi, hmin, hv⟩ := hγ
  rcases (h.nonneg γ (by simp)).eq_or_lt with h0 | h0
  · rw [h.sigma_eq_zero_of_mem_interior hi h0.symm, ← h0]
    simp
  · exact h.abs_sigma_le_of_isLocalMin hmin h0 (hv.trans hε)

/-- Points with small values near a small minimum. -/
@[blueprint "lem:shape-data-near-minimum"
  (title := /-- Small values near a small minimum -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $0<\varepsilon\le\delta$, $\gamma$ in the support, $|\sigma(\gamma)|\le CV(\gamma)^2$ and $V(\gamma)\le\varepsilon$. If $V(t)\le\varepsilon$ and $|t-\gamma|\le\delta$, then $|t-\gamma|\le2C^4\varepsilon^3$. -/)
  (proof := /-- Let $\omega=|t-\gamma|$ and let $\Psi$ be the function of \cref{def:edge-size} for $\Delta=|\sigma(\gamma)|^3$. If $\omega<C|\sigma(\gamma)|^3$, then $\omega\le C^4\varepsilon^6$. Otherwise $\varepsilon\ge V(t)\ge C^{-1}\Psi(\omega)$ and $\omega^2\le2\Psi(\omega)^6$ by \cref{lem:edge-size-short-gap}, and $\Psi\ge0$ by \cref{lem:edge-size-pow}. -/)
  (latexEnv := "lemma")]
private theorem abs_sub_le_of_le (h : IsShapeData V σ μ δ C) (hε : 0 < ε) (hεδ : ε ≤ δ) {γ t : ℝ}
    (hγ : γ ∈ μ.support) (hσ : |σ γ| ≤ C * V γ ^ 2) (hv : V γ ≤ ε) (ht : V t ≤ ε)
    (htδ : |t - γ| ≤ δ) : |t - γ| ≤ 2 * C ^ 4 * ε ^ 3 := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hv0 := h.nonneg γ (by simp)
  have hε1 : ε ≤ 1 := hεδ.trans h.delta_le_one
  have hσ3 : C * |σ γ| ^ 3 ≤ C ^ 4 * ε ^ 3 := by
    calc C * |σ γ| ^ 3 ≤ C * (C * ε ^ 2) ^ 3 := by gcongr; exact hσ.trans (by gcongr)
      _ = C ^ 4 * ε ^ 3 * ε ^ 3 := by ring
      _ ≤ C ^ 4 * ε ^ 3 * 1 := by gcongr; exact pow_le_one₀ hε.le hε1
      _ = _ := mul_one _
  have h0 : 0 ≤ C ^ 4 * ε ^ 3 := by positivity
  rcases le_total |t - γ| (C * |σ γ| ^ 3) with h1 | h1
  · linarith
  have hn : ‖((t - γ : ℝ) : ℂ)‖ = |t - γ| := norm_real _
  have h2 := h.le_add γ hγ (hv.trans hεδ) (t - γ : ℝ) (by simp) (hn.trans_le htδ)
    (.inr (h1.trans_eq hn.symm))
  rw [hn, show (γ : ℂ) + ((t - γ : ℝ) : ℂ) = (t : ℂ) by push_cast; ring,
    inv_mul_le_iff₀ hC0] at h2
  have h3 : |σ γ| ^ 3 ≤ |t - γ| := (le_mul_of_one_le_left (by positivity) hC).trans h1
  have h4 := sq_le_two_mul_edgeSize_pow (by positivity) h3
  have h5 := (edgeSize_nonneg_and_pow (Δ := |σ γ| ^ 3) (by positivity) (abs_nonneg (t - γ))).1
  have h6 : edgeSize (|σ γ| ^ 3) |t - γ| ≤ C * ε := by nlinarith
  have h7 : edgeSize (|σ γ| ^ 3) |t - γ| ^ 6 ≤ (C * ε) ^ 6 := by gcongr
  refine (le_of_sq_le_sq ?_ (by positivity) : |t - γ| ≤ 2 * C ^ 3 * ε ^ 3).trans (by
    gcongr
    norm_num)
  calc |t - γ| ^ 2 ≤ 2 * (C * ε) ^ 6 := h4.trans (by gcongr)
    _ ≤ (2 * C ^ 3 * ε ^ 3) ^ 2 := by
      have : 0 ≤ (C * ε) ^ 6 := by positivity
      nlinarith

/-- Small minima are far from the ends of the support. -/
@[blueprint "lem:shape-data-minimum-end"
  (title := /-- Small minima and ends -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $\gamma$ be in the support, $|\sigma(\gamma)|\le CV(\gamma)^2$, $V(\gamma)\le\delta$ and $C^7V(\gamma)^3<1$. If $V(e)=0$ and $\sigma(e)\ne0$, then $|\gamma-e|>\delta$. -/)
  (proof := /-- Suppose that $\omega=|\gamma-e|\le\delta$, and let $\Psi\ge0$ be the function of \cref{def:edge-size} for $\Delta=|\sigma(\gamma)|^3$, \cref{lem:edge-size-pow}. If $\omega\ge C|\sigma(\gamma)|^3$, then $0=V(e)\ge C^{-1}(V(\gamma)+\Psi(\omega))$. So $V(\gamma)=0$ and $\omega=0$ by \cref{lem:edge-size-short-gap}, hence $e=\gamma$ and $\sigma(e)=0$. Otherwise \cref{lem:cube-root-pow} gives $V(\gamma)^3\le C^3\omega\le C^7V(\gamma)^6$ and $V(\gamma)>0$, which is a contradiction. -/)
  (latexEnv := "lemma")]
private theorem lt_abs_sub_of_eq_zero (h : IsShapeData V σ μ δ C) {γ e : ℝ} (hγ : γ ∈ μ.support)
    (hσ : |σ γ| ≤ C * V γ ^ 2) (hv : V γ ≤ δ) (hv1 : C ^ 7 * V γ ^ 3 < 1) (he : V e = 0)
    (hσe : σ e ≠ 0) : δ < |γ - e| := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hv0 := h.nonneg γ (by simp)
  by_contra! hd
  rw [abs_sub_comm] at hd
  have hn : ‖((e - γ : ℝ) : ℂ)‖ = |e - γ| := norm_real _
  rcases le_or_gt (C * |σ γ| ^ 3) |e - γ| with h1 | h1
  · have h2 := h.le_add γ hγ hv (e - γ : ℝ) (by simp) (hn.trans_le hd)
      (.inr (h1.trans_eq hn.symm))
    rw [hn, show (γ : ℂ) + ((e - γ : ℝ) : ℂ) = (e : ℂ) by push_cast; ring,
      inv_mul_le_iff₀ hC0, he, mul_zero] at h2
    have h3 : |σ γ| ^ 3 ≤ |e - γ| := (le_mul_of_one_le_left (by positivity) hC).trans h1
    have h4 := sq_le_two_mul_edgeSize_pow (by positivity) h3
    have h5 := (edgeSize_nonneg_and_pow (Δ := |σ γ| ^ 3) (by positivity) (abs_nonneg (e - γ))).1
    rw [show edgeSize (|σ γ| ^ 3) |e - γ| = 0 by linarith, zero_pow (by norm_num), mul_zero] at h4
    have h6 : e = γ := sub_eq_zero.1 (abs_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (h4.antisymm (sq_nonneg _))))
    subst h6
    rw [he] at hσ
    exact hσe (abs_nonpos_iff.1 (hσ.trans_eq (by ring)))
  · have h2 := h.abs_sub_le γ e (by simp) (by simp)
    rw [he, sub_zero, abs_of_nonneg hv0, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_sub_comm] at h2
    have h3 : V γ ^ 3 ≤ C ^ 3 * |e - γ| := by
      have := pow_le_pow_left₀ hv0 h2 3
      rwa [mul_pow, rpow_inv_three_pow (abs_nonneg _)] at this
    have h4 : C * |σ γ| ^ 3 ≤ C * (C * V γ ^ 2) ^ 3 := by gcongr
    have hv' : 0 < V γ := hv0.lt_of_ne fun h0 ↦ by
      rw [← h0] at h4
      linarith [abs_nonneg (e - γ)]
    have h5 : V γ ^ 3 < C ^ 7 * V γ ^ 3 * V γ ^ 3 := by
      calc V γ ^ 3 ≤ C ^ 3 * |e - γ| := h3
        _ < C ^ 3 * (C * (C * V γ ^ 2) ^ 3) := by gcongr; exact h1.trans_le h4
        _ = _ := by ring
    nlinarith [pow_pos hv' 3]

/-- If `|σ(t)|` is not large compared with `V(t)`, there is a local minimum of `V` near `t`. -/
@[blueprint "lem:shape-data-minimum-near"
  (title := /-- A local minimum near a point with a small value -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $V(t)>0$, $|\sigma(t)|\le17C^2V(t)$ and $\eta=4913C^7V(t)^3\le\delta$, $V(t)\le\delta$. There is a local minimum $m$ of $V$ on $\mathbb R$ with $|t-m|\le\eta$ and $V(m)\le V(t)$. -/)
  (proof := /-- One has $C|\sigma(t)|^3\le\eta$, so $V(t\pm\eta)\ge C^{-1}(V(t)+\Psi(\eta))$ with the function $\Psi$ of \cref{def:edge-size} for $\Delta=|\sigma(t)|^3$. By \cref{lem:edge-size-short-gap}, $2\Psi(\eta)^6\ge\eta^2$, hence $\Psi(\eta)\ge2CV(t)$ and $V(t\pm\eta)>V(t)$. Let $m$ be a minimum of $V$ on $[t-\eta,t+\eta]$, \cref{lem:shape-data-continuous}. The point $t$ is in the support by \cref{lem:shape-data-mem-support}, and $\Psi\ge0$ by \cref{lem:edge-size-pow}. -/)
  (latexEnv := "lemma")]
private theorem exists_isLocalMin_near (h : IsShapeData V σ μ δ C) {t : ℝ} (hv : 0 < V t)
    (hvδ : V t ≤ δ) (hσ : |σ t| ≤ 17 * C ^ 2 * V t) (hη : 4913 * C ^ 7 * V t ^ 3 ≤ δ) :
    ∃ m : ℝ, |t - m| ≤ 4913 * C ^ 7 * V t ^ 3 ∧ V m ≤ V t ∧ IsLocalMin (fun t : ℝ ↦ V t) m := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  set η := 4913 * C ^ 7 * V t ^ 3
  have hη0 : 0 < η := by positivity
  have hση : C * |σ t| ^ 3 ≤ η := by
    calc C * |σ t| ^ 3 ≤ C * (17 * C ^ 2 * V t) ^ 3 := by gcongr
      _ = η := by ring
  have hE : 2 * (C * V t) ≤ edgeSize (|σ t| ^ 3) η := by
    have h1 := sq_le_two_mul_edgeSize_pow (by positivity)
      ((le_mul_of_one_le_left (by positivity) hC).trans hση : |σ t| ^ 3 ≤ η)
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num)
      (edgeSize_nonneg_and_pow (by positivity) hη0.le).1 ?_
    have h2 : 128 * (C * V t) ^ 6 ≤ η ^ 2 := by
      calc 128 * (C * V t) ^ 6 = 128 * (C ^ 6 * V t ^ 6) := by ring
        _ ≤ 4913 ^ 2 * (C ^ 14 * V t ^ 6) := by
          gcongr
          · norm_num
          · norm_num
        _ = η ^ 2 := by ring
    rw [mul_pow]
    linarith
  have hlow (s : ℝ) (hs : |s| = η) : V t < V (t + s) := by
    have hn : ‖(s : ℂ)‖ = η := (norm_real s).trans hs
    have h1 := h.le_add t (h.mem_of_ne_zero hv.ne') hvδ s (by simp) (hn.trans_le hη)
      (.inr (hση.trans_eq hn.symm))
    rw [hn, inv_mul_le_iff₀ hC0] at h1
    nlinarith
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith))
    (h.continuous.continuousOn (s := Icc (t - η) (t + η)))
  have hmt : V m ≤ V t := isMinOn_iff.1 hmin t ⟨by linarith, by linarith⟩
  refine ⟨m, abs_sub_le_iff.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩, hmt, ?_⟩
  refine hmin.isLocalMin (Icc_mem_nhds (hm.1.lt_of_ne ?_) (hm.2.lt_of_ne ?_))
  · rintro rfl
    have := hlow (-η) (by rw [abs_neg, abs_of_pos hη0])
    push_cast at this hmt
    rw [← sub_eq_add_neg] at this
    linarith
  · rintro rfl
    have := hlow η (abs_of_pos hη0)
    push_cast at this hmt
    linarith

/-- A point with a small value is close to the complement of the interior or to a small minimum. -/
@[blueprint "lem:shape-data-cover"
  (title := /-- Points with small values -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $\varepsilon>0$, $10^4C^7\varepsilon\le\delta$, $t\in\operatorname{supp}\mu$ and $V(t)\le\varepsilon$. There is a point $m$ that is not in the interior of $\operatorname{supp}\mu$ with $|t-m|\le4913C^7\varepsilon^2$, or there is $m\in M_\varepsilon$, \cref{def:small-minima}, with $|t-m|\le4913C^7\varepsilon^3$. -/)
  (proof := /-- If $V(t)=0$, take $m=t$, which is a minimum. Let $V(t)>0$. If $|\sigma(t)|\ge17C^2V(t)$, take for $m$ the zero $e$ of \cref{lem:shape-data-nearest-zero}, which is not in the interior of the support because $\sigma(e)\ne0$, \cref{lem:shape-data-small-minimum}. Otherwise take the minimum of \cref{lem:shape-data-minimum-near}. -/)
  (latexEnv := "lemma")]
private theorem exists_near (h : IsShapeData V σ μ δ C) (hε : 0 < ε) (hεδ : 10000 * C ^ 7 * ε ≤ δ)
    {t : ℝ} (ht : t ∈ μ.support) (hv : V t ≤ ε) :
    (∃ m ∉ interior μ.support, |t - m| ≤ 4913 * C ^ 7 * ε ^ 2) ∨
      ∃ m ∈ smallMinima μ.support (fun t : ℝ ↦ V t) ε, |t - m| ≤ 4913 * C ^ 7 * ε ^ 3 := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hC7 := one_le_pow₀ hC (n := 7)
  have hC27 : C ^ 2 ≤ C ^ 7 := pow_le_pow_right₀ hC (by norm_num)
  have hεδ' : ε ≤ δ := le_trans (by nlinarith) hεδ
  have hε1 : ε ≤ 1 := hεδ'.trans h.delta_le_one
  have hmin (m : ℝ) (hm : IsLocalMin (fun t : ℝ ↦ V t) m) (hmv : V m ≤ ε)
      (hd : |t - m| ≤ 4913 * C ^ 7 * ε ^ 3) :
      (∃ m ∉ interior μ.support, |t - m| ≤ 4913 * C ^ 7 * ε ^ 2) ∨
        ∃ m ∈ smallMinima μ.support (fun t : ℝ ↦ V t) ε, |t - m| ≤ 4913 * C ^ 7 * ε ^ 3 := by
    by_cases hi : m ∈ interior μ.support
    · exact .inr ⟨m, ⟨hi, hm, hmv⟩, hd⟩
    · refine .inl ⟨m, hi, hd.trans ?_⟩
      gcongr ?_ * ?_
      exact pow_le_pow_of_le_one hε.le hε1 (by norm_num)
  rcases (h.nonneg t (by simp)).eq_or_lt with h0 | h0
  · refine hmin t (.of_forall fun r ↦ ?_) hv (by rw [sub_self, abs_zero]; positivity)
    exact h0.symm.trans_le (h.nonneg r (by simp))
  rcases le_total (17 * C ^ 2 * V t) |σ t| with h1 | h1
  · have h2 : 36 * C ^ 2 * V t ≤ δ := le_trans (by gcongr; norm_num) hεδ
    obtain ⟨e, he, hVe, hσe, -, hd, -⟩ := h.exists_nearest_zero h0 h2 h1
    refine .inl ⟨e, fun hi ↦ ?_, hd.trans ?_⟩
    · have h3 := h.abs_sigma_le_of_mem_smallMinima (ε := 0) h.delta_pos.le (γ := e)
        ⟨hi, .of_forall fun r ↦ hVe.trans_le (h.nonneg r (by simp)), hVe.le⟩
      rw [hVe] at h3
      rw [abs_nonpos_iff.1 (h3.trans_eq (by ring)), zero_mul] at hσe
      exact lt_irrefl _ hσe
    · calc 36 * C * (V t ^ 2 * |σ t|) ≤ 36 * C * (ε ^ 2 * C) := by
            gcongr
            exact h.abs_sigma_le t ht
        _ = 36 * C ^ 2 * ε ^ 2 := by ring
        _ ≤ 4913 * C ^ 7 * ε ^ 2 := by gcongr; norm_num
  · have h3 : 4913 * C ^ 7 * V t ^ 3 ≤ 4913 * C ^ 7 * ε ^ 3 := by gcongr
    have h4 : ε ^ 3 ≤ ε := pow_le_of_le_one hε.le hε1 (by norm_num)
    have h5 : 4913 * C ^ 7 * ε ^ 3 ≤ δ := le_trans (by gcongr; norm_num) hεδ
    obtain ⟨m, hd, hmv, hm⟩ := h.exists_isLocalMin_near h0 (hv.trans hεδ') h1 (h3.trans h5)
    exact hmin m hm (hmv.trans hv) (hd.trans h3)

/-- The small values for shape data. -/
@[blueprint "lem:shape-data-minima-cover"
  (title := /-- A cover of the small values for shape data -/)
  (statement := /-- For shape data, \cref{def:shape-data}, let $\operatorname{supp}\mu$ be the union of the intervals $[\alpha,\beta]$ for $(\alpha,\beta)$ in a finite set $s$, with $V(\alpha)=V(\beta)=0$ and $\sigma(\alpha),\sigma(\beta)\ne0$. Let $\varepsilon>0$ and $10^4C^7\varepsilon\le\delta$. There is a cover $\Gamma$ of the small values of $V|_{\mathbb R}$ on $\operatorname{supp}\mu$, \cref{def:minima-cover}, with a constant that depends on $C$ and $\delta$ only. -/)
  (proof := /-- By \cref{lem:shape-data-small-minimum,lem:shape-data-near-minimum}, two points of $M_\varepsilon$ have distance at most $2C^4\varepsilon^3$ or larger than $\delta$. Take $\Gamma\subseteq M_\varepsilon$ by \cref{lem:cluster-selection}. The distance to the ends is \cref{lem:shape-data-minimum-end}, and the covering follows from \cref{lem:shape-data-cover,lem:near-end-of-interval}. -/)
  (latexEnv := "lemma")]
private theorem exists_isMinimaCover (h : IsShapeData V σ μ δ C) {s : Finset (ℝ × ℝ)}
    (hK : μ.support = ⋃ p ∈ s, Icc p.1 p.2)
    (hs : ∀ p ∈ s, V p.1 = 0 ∧ σ p.1 ≠ 0 ∧ V p.2 = 0 ∧ σ p.2 ≠ 0)
    (hε : 0 < ε) (hεδ : 10000 * C ^ 7 * ε ≤ δ) :
    ∃ Γ, IsMinimaCover μ.support s (fun t : ℝ ↦ V t) Γ ε
      (10000 * C ^ 7 + δ⁻¹ + (Finset.Icc ⌊-C / δ⌋ ⌊C / δ⌋).card) := by
  have hC := h.one_le
  have hC0 : 0 < C := by linarith
  have hδ := h.delta_pos
  have hC7 := one_le_pow₀ hC (n := 7)
  have hεδ' : ε ≤ δ := le_trans (by nlinarith) hεδ
  have hε1 : ε ≤ 1 := hεδ'.trans h.delta_le_one
  set D := 10000 * C ^ 7 + δ⁻¹ + (Finset.Icc ⌊-C / δ⌋ ⌊C / δ⌋).card
  have hδi : 0 < δ⁻¹ := inv_pos.2 hδ
  have hN : (0 : ℝ) ≤ (Finset.Icc ⌊-C / δ⌋ ⌊C / δ⌋).card := Nat.cast_nonneg _
  have hD1 : 10000 * C ^ 7 ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have hD2 : D⁻¹ ≤ δ := inv_le_of_inv_le₀ hδ (by linarith)
  have hG (g : ℝ) (hg : g ∈ smallMinima μ.support (fun t : ℝ ↦ V t) ε) : g ∈ μ.support ∧
      |σ g| ≤ C * V g ^ 2 := ⟨interior_subset hg.1, h.abs_sigma_le_of_mem_smallMinima hεδ' hg⟩
  obtain ⟨F, hFG, hcard, hsep, hF⟩ := exists_finset_separated
    (G := smallMinima μ.support (fun t : ℝ ↦ V t) ε) (η := 2 * C ^ 4 * ε ^ 3) hδ (by positivity)
    (fun g hg ↦ h.support_subset (hG g hg).1) fun g hg g' hg' ↦
      (le_or_gt |g - g'| δ).imp_left
        (h.abs_sub_le_of_le hε hεδ' (hG g' hg').1 (hG g' hg').2 hg'.2.2 hg.2.2)
  refine ⟨F, hFG, (Nat.cast_le.2 hcard).trans (by linarith), fun f hf f' hf' hne ↦
    hD2.trans (hsep f hf f' hf' hne).le, fun f hf p hp ↦ ?_, fun t ht ↦ ?_⟩
  · have hf' := hFG hf
    have h0 := h.nonneg f (by simp)
    have h1 : C ^ 7 * V f ^ 3 < 1 := by
      calc C ^ 7 * V f ^ 3 ≤ C ^ 7 * ε ^ 3 := by gcongr; exact hf'.2.2
        _ ≤ C ^ 7 * ε := by gcongr; exact pow_le_of_le_one hε.le hε1 (by norm_num)
        _ < 1 := by
          have : 0 < C ^ 7 * ε := by positivity
          linarith [h.delta_le_one]
    have h2 {e : ℝ} (he : V e = 0) (hσ : σ e ≠ 0) := h.lt_abs_sub_of_eq_zero (hG f hf').1
      (hG f hf').2 (hf'.2.2.trans hεδ') h1 he hσ
    obtain ⟨e1, e2, e3, e4⟩ := hs p hp
    exact ⟨hD2.trans (h2 e1 e2).le, hD2.trans (h2 e3 e4).le⟩
  have h1 : 4913 * C ^ 7 * ε ^ 2 ≤ D * ε ^ 2 := by gcongr; linarith
  rcases h.exists_near hε hεδ ht.1 ht.2 with ⟨m, hm, hd⟩ | ⟨m, hm, hd⟩
  · obtain ⟨p, hp, htp, h2 | h2⟩ := exists_end_near hK ht.1 hm
    · exact .inl (.inl (mem_iUnion₂.2 ⟨p, hp, htp.1, by linarith⟩))
    · exact .inl (.inr (mem_iUnion₂.2 ⟨p, hp, by linarith, htp.2⟩))
  · obtain ⟨f, hf, hmf⟩ := hF m hm
    have h2 : |t - f| ≤ D * ε ^ 3 := by
      have h3 : C ^ 4 ≤ C ^ 7 := pow_le_pow_right₀ hC (by norm_num)
      calc |t - f| ≤ |t - m| + |m - f| := _root_.abs_sub_le _ _ _
        _ ≤ 4913 * C ^ 7 * ε ^ 3 + 2 * C ^ 4 * ε ^ 3 := add_le_add hd hmf
        _ = (4913 * C ^ 7 + 2 * C ^ 4) * ε ^ 3 := by ring
        _ ≤ D * ε ^ 3 := by gcongr; linarith
    rw [abs_le] at h2
    exact .inr (mem_iUnion₂.2 ⟨f, hf, by linarith, by linarith⟩)

end IsShapeData

/-- **The size of `σ` at small minima.** At an interior local minimum of the density with a small value, `|σ|`
is at most of the order of the square of the value. In particular `σ = 0` at a zero in the interior of the
support. -/
@[blueprint "thm:small-minimum-sigma"
  (title := /-- The coefficient at a small minimum of the density -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there are $\varepsilon_0>0$ and $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. For $\operatorname{Im}z\ge0$ let $V(z)=\int\operatorname{Im}\hat m(z)\,d\pi$, \cref{def:qve-extended-solution}, let $\sigma$ be the function of \cref{def:shape-sigma}, and let $\bar\rho$ be the density of states, \cref{def:density-of-states}. If $\gamma$ is a point in the interior of $\operatorname{supp}\bar\rho$ at which $V|_{\mathbb R}$ has a local minimum and $V(\gamma)\le\varepsilon_0$, \cref{def:small-minima}, then $|\sigma(\gamma)|\le CV(\gamma)^2$. -/)
  (proof := /-- This is \cref{lem:shape-data-small-minimum} with \cref{thm:shape-data-exists}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_abs_shapeSigma_le_of_mem_smallMinima (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ γ ∈ smallMinima (densityOfStates (profileKernel π S) a π).support
          (fun t : ℝ ↦ ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π) ε₀,
        |shapeSigma π S a γ| ≤
          C * (∫ x, (extendedSolution (profileKernel π S) a γ x).im ∂π) ^ 2 := by
  obtain ⟨δ, C, hδ, hC, hd⟩ := exists_forall_isShapeData.{u} M A Φ ρ L
  exact ⟨δ, C, hδ, hC, fun hQ γ hγ ↦
    (hd hQ).abs_sigma_le_of_mem_smallMinima le_rfl hγ⟩

/-- **The points with a small density.** Let the support of the density of states be the union of the
intervals `[p.1, p.2]`, `p ∈ s`, such that the density vanishes at the ends and `σ` does not. By
`QVE.exists_forall_support_eq_biUnion_Icc` there is such a set `s`. For every `ε > 0` a bounded number of
small interior minima, far from each other and from the ends, describes the points of the support where the
density is at most `ε`. The constant does not depend on `ε` and on the model. -/
@[blueprint "thm:small-density-cover"
  (title := /-- The points with a small density -/)
  (statement := /-- For all $M,A,\Phi,\rho,L$ there is $C\ge1$ with the following property. Let $\pi$ be a probability measure and let $(\pi,S,a)$ have a bounded solution with constants $M,A,\rho,L,\Phi$, \cref{def:qve-bounded-model}. For $\operatorname{Im}z\ge0$ let $V(z)=\int\operatorname{Im}\hat m(z)\,d\pi$, \cref{def:qve-extended-solution}, let $\sigma$ be the function of \cref{def:shape-sigma}, and let $\bar\rho$ be the density of states, \cref{def:density-of-states}. Let $\operatorname{supp}\bar\rho$ be the union of the intervals $[\alpha,\beta]$ for $(\alpha,\beta)$ in a finite set $s$, with $V(\alpha)=V(\beta)=0$ and $\sigma(\alpha),\sigma(\beta)\ne0$. For every $\varepsilon>0$ there is a finite, possibly empty set of interior local minima of $V|_{\mathbb R}$ that is a cover of the small values with $\varepsilon$ and $C$, \cref{def:minima-cover}. -/)
  (proof := /-- Use \cref{thm:shape-data-exists}. For small $\varepsilon$ this is \cref{lem:shape-data-minima-cover}, and for the other $\varepsilon$ take $\Gamma=\emptyset$, \cref{lem:minima-cover-large}. Take the larger constant, \cref{lem:minima-cover-mono}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_isMinimaCover (M : ℝ≥0) (A Φ : ℝ) (ρ : ℝ≥0∞) (L : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X : Type u} [MeasurableSpace X] {π : Measure X}
      [IsProbabilityMeasure π] {S : X → X → ℝ} {a : X → ℝ}, HasBoundedSolution π S a M A ρ L Φ →
      ∀ s : Finset (ℝ × ℝ),
        (densityOfStates (profileKernel π S) a π).support = ⋃ p ∈ s, Icc p.1 p.2 →
        (∀ p ∈ s, ∫ x, (extendedSolution (profileKernel π S) a p.1 x).im ∂π = 0 ∧
          shapeSigma π S a p.1 ≠ 0 ∧
          ∫ x, (extendedSolution (profileKernel π S) a p.2 x).im ∂π = 0 ∧
          shapeSigma π S a p.2 ≠ 0) →
        ∀ ε, 0 < ε → ∃ Γ, IsMinimaCover
          (densityOfStates (profileKernel π S) a π).support s
          (fun t : ℝ ↦ ∫ x, (extendedSolution (profileKernel π S) a t x).im ∂π) Γ ε C := by
  obtain ⟨δ, C, hδ, hC, hd⟩ := exists_forall_isShapeData.{u} M A Φ ρ L
  have hC7 := one_le_pow₀ hC (n := 7)
  have hC0 : 0 < C := by linarith
  set ε₀ := δ / (10000 * C ^ 7)
  have hε₀ : 0 < ε₀ := by positivity
  set D := 10000 * C ^ 7 + δ⁻¹ + (Finset.Icc ⌊-C / δ⌋ ⌊C / δ⌋).card
  have hD : 1 ≤ D := by
    have h1 : 0 < δ⁻¹ := inv_pos.2 hδ
    have h2 : (0 : ℝ) ≤ (Finset.Icc ⌊-C / δ⌋ ⌊C / δ⌋).card := Nat.cast_nonneg _
    linarith
  have hD' : 0 ≤ 2 * C / ε₀ ^ 2 := by positivity
  refine ⟨D + 2 * C / ε₀ ^ 2, by linarith, ?_⟩
  intro X _ π _ S a hQ s hK hs ε hε
  have h := hd hQ
  rcases le_total ε ε₀ with hεε | hεε
  · obtain ⟨Γ, hΓ⟩ := h.exists_isMinimaCover hK hs hε (by
      rw [le_div_iff₀ (by positivity)] at hεε
      linarith)
    exact ⟨Γ, hΓ.mono hε.le (by linarith) (by linarith)⟩
  · refine ⟨∅, isMinimaCover_empty hK h.support_subset hε₀ hεε (by linarith) ?_⟩
    rw [add_mul, div_mul_cancel₀ _ (by positivity)]
    exact le_add_of_nonneg_left (by positivity)

end QVE

end

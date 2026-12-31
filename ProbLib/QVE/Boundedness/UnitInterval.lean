/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import ProbLib.QVE.Boundedness.Uniform

import Architect
import Mathlib.MeasureTheory.Function.Floor

/-!
# Uniform bounds for profiles on the unit interval

Let `σ` be a variance profile on `[0, 1]` that is bounded below near the diagonal and whose rows are
piecewise `1/2`-Hölder continuous, and let `α` be a shift with the same regularity. The solution of
the quadratic vector equation is then bounded, for the Lebesgue measure on `[0, 1]` and for the
variance matrices `N⁻¹ σ(i / N, j / N)`. In the second case the bound does not depend on `N`.

The pieces are described by a set `I` for every point `x`: an interval that contains `x`, has length
at least `ℓ`, and on which the Hölder bound with base point `x` holds. For a finite partition into
intervals take the interval of the partition that contains `x`.

## Main statements

* `QVE.IsProfile.hasStrongDiagonal_of_abs_sub_le`: profiles that are bounded below near the
  diagonal.
* `QVE.exists_forall_norm_solution_le_unitInterval`: the bound for the Lebesgue measure.
* `QVE.exists_forall_norm_solution_le_sampled`: the bound for the variance matrices.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Quadratic vector equations on complex upper half-plane*]
  [ajanki_erdos_kruger2019], Section 2.2 and the remarks in Section 6.1

## Tags

quadratic vector equation, uniform bound, Hölder continuous profile
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace QVE

variable {φ : ℝ≥0}

/-- A profile that is at least `φ` for points whose positions `p x`, `p y` in `[0, 1]` are at
distance at most `ε` has a strong diagonal. -/
@[blueprint "lem:qve-near-diagonal"
  (title := /-- Profiles that are bounded below near the diagonal -/)
  (statement := /-- Let $S$ be a profile over a finite measure space $(X,\pi)$, \cref{def:qve-profile}, let $p\colon X\to[0,1]$ be measurable and suppose $S_{xy}\ge\varphi$ whenever $|p(x)-p(y)|\le\varepsilon$, where $\varepsilon>0$. If $n\in\mathbb N$ and $n>1/\varepsilon$, then the kernel of $S$ has a strong diagonal with constant $\varphi/(n+1)$, \cref{def:qve-strong-diagonal}. -/)
  (proof := /-- On the sets where $\lfloor np(x)\rfloor$ is constant, $p$ varies by less than $1/n<\varepsilon$, so \cref{lem:qve-profile-kernel-ge} bounds the kernel below on them. There are $n+1$ such sets. Use \cref{lem:qve-strong-diagonal-blocks}. The kernel is finite by \cref{lem:profile-kernel-finite}. -/)
  (latexEnv := "lemma")]
theorem IsProfile.hasStrongDiagonal_of_abs_sub_le {X : Type*} [MeasurableSpace X] {π : Measure X}
    [IsProbabilityMeasure π] {S : X → X → ℝ} {M : ℝ≥0} (hS : IsProfile π S M) {p : X → ℝ}
    (hp : Measurable p) (hp01 : ∀ x, p x ∈ Icc 0 1) {ε : ℝ} (hε : 0 < ε)
    (hdiag : ∀ x y, |p x - p y| ≤ ε → φ ≤ S x y) {n : ℕ} (hn : ε⁻¹ < n) :
    HasStrongDiagonal (profileKernel π S) π (φ / (n + 1)) := by
  have hn0 : (0 : ℝ) < n := (inv_pos.2 hε).trans hn
  have h0 : ∀ x, 0 ≤ p x * n := fun x ↦ mul_nonneg (hp01 x).1 hn0.le
  have hlt : ∀ x, ⌊p x * n⌋₊ < n + 1 := fun x ↦
    Nat.lt_succ_iff.2 (Nat.floor_le_of_le (mul_le_of_le_one_left hn0.le (hp01 x).2))
  have hb : Measurable fun x ↦ (⟨⌊p x * n⌋₊, hlt x⟩ : Fin (n + 1)) := by
    have hf : Measurable fun x ↦ ⌊p x * n⌋₊ := Nat.measurable_floor.comp (hp.mul_const (n : ℝ))
    refine measurable_to_countable' fun i ↦ ?_
    convert hf (measurableSet_singleton i.val) using 1
    ext
    simp [Fin.ext_iff]
  have := hS.isFiniteKernel
  have key := hasStrongDiagonal_of_blocks (π := π) hb (φ := φ) fun x ↦
    hS.smul_restrict_le (hb (measurableSet_singleton _)) fun y hy ↦ hdiag x y ?_
  · simpa using key
  have hy' : ⌊p y * n⌋₊ = ⌊p x * n⌋₊ := congrArg Fin.val hy
  have h1 : |p x * n - p y * n| < 1 := by
    have e1 := Nat.floor_le (h0 y)
    have e2 := Nat.floor_le (h0 x)
    have e3 := Nat.lt_floor_add_one (p y * n)
    have e4 := Nat.lt_floor_add_one (p x * n)
    rw [hy'] at e1 e3
    rw [abs_lt]
    constructor <;> linarith
  rw [← sub_mul, abs_mul, abs_of_pos hn0] at h1
  refine le_of_mul_le_mul_right (h1.le.trans ?_) hn0
  rw [← mul_inv_cancel₀ hε.ne']
  exact mul_le_mul_of_nonneg_left hn.le hε.le

/-- A set of real numbers of measure more than `2 r` has a point at distance at least `r` from `x`.
-/
-- leanbrowse: supporting = long intervals
@[blueprint "lem:exists-far-point"
  (title := /-- A point at distance r -/)
  (statement := /-- Let $I\subseteq\mathbb R$ have Lebesgue (outer) measure more than $2r$ and let $x\in\mathbb R$. There is $y\in I$ with $y\ge x+r$ or $y\le x-r$. -/)
  (proof := /-- Otherwise $I\subseteq[x-r,x+r]$. -/)
  (latexEnv := "lemma")]
private theorem exists_add_le_or_le_sub {I : Set ℝ} {r : ℝ} (h : ENNReal.ofReal (2 * r) < volume I)
    (x : ℝ) : ∃ y ∈ I, x + r ≤ y ∨ y ≤ x - r := by
  by_contra! hI
  refine h.not_ge ((measure_mono fun y hy ↦ ⟨(hI y hy).2.le, (hI y hy).1.le⟩ :
    volume I ≤ volume (Icc (x - r) (x + r))).trans_eq ?_)
  rw [Real.volume_Icc]
  congr 1
  ring

/-! ### Lebesgue measure -/

/-- Balls around a point of an interval, intersected with the interval, have mass at least their
radius, up to a quarter of the length of the interval. -/
-- leanbrowse: supporting = mass of balls
@[blueprint "lem:unit-interval-ball"
  (title := /-- Balls in an interval -/)
  (statement := /-- Let $I\subseteq[0,1]$ be an interval with Lebesgue measure at least $\ell>0$, let $x\in I$ and $0\le r\le\ell/4$. The Lebesgue measure of $\{y\in I:|x-y|\le r\}$ is at least $r$. -/)
  (proof := /-- By \cref{lem:exists-far-point} the set contains $[x,x+r]$ or $[x-r,x]$. -/)
  (latexEnv := "lemma")]
private theorem le_volume_inter_closedBall {I : Set unitInterval} (hI : I.OrdConnected)
    {ℓ r : ℝ≥0} (hℓ : 0 < ℓ) (hIℓ : ℓ ≤ volume I) (hr : r ≤ ℓ / 4) {x : unitInterval} (hx : x ∈ I) :
    (r : ℝ≥0∞) ≤ volume (I ∩ Metric.closedBall x r) := by
  have hr0 := r.coe_nonneg
  have hr' : (r : ℝ) ≤ ℓ / 4 := by exact_mod_cast hr
  have hℓ' : (0 : ℝ) < ℓ := hℓ
  have hvol : ENNReal.ofReal (2 * r) < volume (Subtype.val '' I) := by
    rw [← unitInterval.volume_apply]
    refine lt_of_lt_of_le ?_ hIℓ
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hℓ']
    linarith
  obtain ⟨-, ⟨y, hy, rfl⟩, h | h⟩ := exists_add_le_or_le_sub hvol x
  · let w : unitInterval := ⟨x + r, add_nonneg x.property.1 hr0, h.trans y.property.2⟩
    refine le_of_eq_of_le ?_ (measure_mono (s := Icc x w) fun u hu ↦
      ⟨hI.out hx hy ⟨hu.1, hu.2.trans h⟩, ?_⟩)
    · rw [unitInterval.volume_Icc, show (w : ℝ) - x = r from add_sub_cancel_left _ _,
        ENNReal.ofReal_coe_nnreal]
    · have h1 : (x : ℝ) ≤ u := hu.1
      have h2 : (u : ℝ) ≤ x + r := hu.2
      rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le]
      constructor <;> linarith
  · let w : unitInterval := ⟨x - r, y.property.1.trans h, (sub_le_self _ hr0).trans x.property.2⟩
    refine le_of_eq_of_le ?_ (measure_mono (s := Icc w x) fun u hu ↦
      ⟨hI.out hy hx ⟨le_trans (b := w) h hu.1, hu.2⟩, ?_⟩)
    · rw [unitInterval.volume_Icc, show (x : ℝ) - w = r from sub_sub_cancel _ _,
        ENNReal.ofReal_coe_nnreal]
    · have h1 : (x : ℝ) - r ≤ u := hu.1
      have h2 : (u : ℝ) ≤ x := hu.2
      rw [Metric.mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le]
      constructor <;> linarith

/-- **Profiles on the unit interval.** Let `S x y ≥ φ` for `|x - y| ≤ ε`, with `φ, ε > 0`, and let
the map `x ↦ (a x, S x)` be piecewise `1/2`-Hölder continuous with constant `C`, on intervals of
length at least `ℓ > 0`. Then the solution is bounded for every `z`, by a constant that depends only
on `φ`, `ε`, `C`, `ℓ` and the constant `M` of the profile. -/
@[blueprint "cor:qve-bounded-unit-interval"
  (title := /-- Piecewise Hölder continuous profiles on the unit interval -/)
  (statement := /-- For all $\varphi,\varepsilon,\ell>0$ and $M,C\ge0$ there is $\Phi$ such that the following holds. Let $\pi$ be the Lebesgue measure on $X=[0,1]$ and $S$ a profile with constant $M$, \cref{def:qve-profile}, with $S_{xy}\ge\varphi$ for $|x-y|\le\varepsilon$, and let $a$ be measurable. Suppose that every $x$ lies in an interval $I\subseteq[0,1]$ of length at least $\ell$ with $|a_x-a_y|+\|S_x-S_y\|_{L^2(\pi)}\le C|x-y|^{1/2}$ for all $y\in I$. Then $|m_x(z)|\le\Phi$ for all $z\in\mathbb C$ and $x\in[0,1]$, where $m$ is the function of \cref{def:qve-the-solution} for the kernel of $S$. -/)
  (proof := /-- The kernel has a strong diagonal with a constant depending on $\varphi$ and $\varepsilon$ by \cref{lem:qve-near-diagonal}. The row concentration has a common lower bound that tends to infinity by \cref{cor:qve-row-concentration-holder-uniform,lem:unit-interval-ball}. Apply \cref{thm:qve-uniformly-bounded}. -/)
  (latexEnv := "corollary")]
theorem exists_forall_norm_solution_le_unitInterval (M C : ℝ≥0) (hφ : 0 < φ) {ε : ℝ} (hε : 0 < ε)
    {ℓ : ℝ≥0} (hℓ : 0 < ℓ) :
    ∃ Φ : ℝ, ∀ (S : unitInterval → unitInterval → ℝ) (a : unitInterval → ℝ),
      IsProfile volume S M → Measurable a → (∀ x y, dist x y ≤ ε → φ ≤ S x y) →
      (∀ x, ∃ I : Set unitInterval, x ∈ I ∧ I.OrdConnected ∧ ℓ ≤ volume I ∧ ∀ y ∈ I,
        ‖a x - a y‖ₑ + eLpNorm (S x - S y) 2 volume ≤ C * edist x y ^ (1 / 2 : ℝ)) →
      ∀ z x, ‖solution (profileKernel volume S) a z x‖ ≤ Φ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  have hφ' : (0 : ℝ) < φ := hφ
  obtain ⟨G, hG, hGle⟩ := exists_tendsto_le_rowConcentration_of_holder (c := 1) (r₀ := ℓ / 4)
    (C := C + 1) one_pos (by positivity) (by positivity)
  obtain ⟨Φ, hΦ⟩ := exists_forall_norm_solution_le M one_pos 0
    (ψ := φ / (n + 1)) (by positivity) hG
  refine ⟨Φ, fun S a hS ha hdiag hhol ↦ hΦ volume S a hS ha (hGle volume a S fun x ↦ ?_) (.inr
    (hS.hasStrongDiagonal_of_abs_sub_le measurable_subtypeVal (fun x ↦ x.property) hε hdiag hn))⟩
  obtain ⟨I, hxI, hI, hIℓ, hC⟩ := hhol x
  refine ⟨I, hI.measurableSet, fun r _ hr ↦ ?_, fun y hy ↦
    (hC y hy).trans (by gcongr; exact le_self_add)⟩
  rw [one_mul]
  exact le_volume_inter_closedBall hI hℓ hIℓ hr hxI

/-! ### Variance matrices -/

section Sampled

variable {N : ℕ}

/-- The points `j / N` that lie in an interval and are close to one of them have at least the mass
one expects, for every `N`. -/
-- leanbrowse: supporting = mass of balls
@[blueprint "lem:grid-ball"
  (title := /-- Grid points in an interval -/)
  (statement := /-- Let $I\subseteq[0,1]$ be an interval with Lebesgue measure more than $2r\ge0$, let $N\ge1$, $0\le i<N$ and $i/N\in I$. The number of $0\le j<N$ with $j/N\in I$ and $|i/N-j/N|\le r$ is at least $rN$. -/)
  (proof := /-- By \cref{lem:exists-far-point}, $I$ contains $[i/N,i/N+r]$ or $[i/N-r,i/N]$. In the first case the numbers $i+l$ with $0\le l<rN$ have the required properties, and there are $\lceil rN\rceil$ of them. In the second case use $i-l$. -/)
  (latexEnv := "lemma")]
private theorem le_uniformOn_grid (i : Fin N) {I : Set ℝ} (hI : I.OrdConnected)
    (hI1 : I ⊆ Icc 0 1) (hi : (i / N : ℝ) ∈ I) {r : ℝ≥0}
    (hr : ENNReal.ofReal (2 * r) < volume I) :
    (r : ℝ≥0∞) ≤
      uniformOn (univ : Set (Fin N)) {j | (j / N : ℝ) ∈ I ∧ |(i / N - j / N : ℝ)| ≤ r} := by
  classical
  have hN0 : N ≠ 0 := (Fin.pos i).ne'
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos i
  set F : Finset (Fin N) := {j | (j / N : ℝ) ∈ I ∧ |(i / N - j / N : ℝ)| ≤ r} with hF
  have key : ∀ g : ℕ → ℕ, InjOn g (Finset.range ⌈r * (N : ℝ)⌉₊) →
      (∀ l : ℕ, (l : ℝ) < r * N → g l < N ∧ (g l / N : ℝ) ∈ I ∧ |(i / N - g l / N : ℝ)| ≤ r) →
      (r : ℝ) * N ≤ F.card := fun g hg h ↦ by
    have h' := fun l (hl : l ∈ Finset.range ⌈r * (N : ℝ)⌉₊) ↦
      h l (Nat.lt_ceil.1 (Finset.mem_range.1 hl))
    have hc := Finset.card_le_card_of_injOn (s := Finset.range ⌈r * (N : ℝ)⌉₊) (t := F)
      (fun l ↦ if h : g l < N then ⟨g l, h⟩ else i) (fun l hl ↦ by
        obtain ⟨h1, h2⟩ := h' l hl
        simpa [h1, hF] using h2) fun l hl l' hl' he ↦ hg hl hl' (by
          simpa [(h' l hl).1, (h' l' hl').1] using he)
    rw [Finset.card_range] at hc
    exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
  have hcard : (r : ℝ) * N ≤ F.card := by
    obtain ⟨y, hy, h | h⟩ := exists_add_le_or_le_sub hr (i / N)
    · refine key (fun l ↦ i + l) (fun l _ l' _ h ↦ Nat.add_left_cancel h) fun l hl ↦ ?_
      have hl' : (l / N : ℝ) < r := (div_lt_iff₀ hN).2 hl
      have hl0 : (0 : ℝ) ≤ l / N := by positivity
      have e : ((i + l : ℕ) / N : ℝ) = i / N + l / N := by push_cast; ring
      rw [e, sub_add_cancel_left, abs_neg, abs_of_nonneg hl0]
      refine ⟨?_, hI.out hi hy ⟨by linarith, by linarith⟩, hl'.le⟩
      have h1 : ((i + l : ℕ) / N : ℝ) < 1 := by rw [e]; linarith [(hI1 hy).2]
      exact_mod_cast (div_lt_one hN).1 h1
    · have hli : ∀ l : ℕ, (l : ℝ) < r * N → l ≤ i := fun l hl ↦ by
        have h1 : (r : ℝ) ≤ i / N := by linarith [(hI1 hy).1]
        exact_mod_cast (hl.trans_le ((le_div_iff₀ hN).1 h1)).le
      refine key (fun l ↦ i - l) (fun l hl l' hl' h ↦ ?_) fun l hl ↦ ?_
      · have h1 := hli l (Nat.lt_ceil.1 (Finset.mem_range.1 hl))
        have h2 := hli l' (Nat.lt_ceil.1 (Finset.mem_range.1 hl'))
        simp only at h
        omega
      have hl' : (l / N : ℝ) < r := (div_lt_iff₀ hN).2 hl
      have hl0 : (0 : ℝ) ≤ l / N := by positivity
      have e : ((i - l : ℕ) / N : ℝ) = i / N - l / N := by
        rw [Nat.cast_sub (hli l hl)]; ring
      rw [e, sub_sub_cancel, abs_of_nonneg hl0]
      exact ⟨(Nat.sub_le _ _).trans_lt i.isLt, hI.out hy hi ⟨by linarith, by linarith⟩, hl'.le⟩
  have hset : {j : Fin N | (j / N : ℝ) ∈ I ∧ |(i / N - j / N : ℝ)| ≤ r} = F := by simp [hF]
  rw [uniformOn_univ, hset, Measure.count_apply_finset, Fintype.card_fin,
    ENNReal.le_div_iff_mul_le (.inl (by simpa using hN0)) (.inl (by simp))]
  have : (r * N : ℝ≥0) ≤ (F.card : ℝ≥0) := by rw [← NNReal.coe_le_coe]; exact_mod_cast hcard
  exact_mod_cast this

/-- The norm in `L²` of the uniform measure is at most the supremum norm. -/
-- leanbrowse: supporting = norm of a bounded function
@[blueprint "lem:grid-l2-norm"
  (title := /-- Bounded functions on a finite set -/)
  (statement := /-- If $N\ge1$ and $|f(j)|\le D$ for all $0\le j<N$, then $\left(\frac1N\sum_jf(j)^2\right)^{1/2}\le D$. -/)
  (proof := /-- The uniform measure is a probability measure. -/)
  (latexEnv := "lemma")]
private theorem eLpNorm_two_uniformOn_le [NeZero N] {f : Fin N → ℝ} {D : ℝ≥0}
    (hf : ∀ j, |f j| ≤ D) : eLpNorm f 2 (uniformOn (univ : Set (Fin N))) ≤ D := by
  refine (eLpNorm_le_of_ae_bound (C := D) (Measurable.of_discrete.aestronglyMeasurable)
    (ae_of_all _ hf)).trans ?_
  simp

/-- The distance of two rows and shifts of a sampled profile. -/
-- leanbrowse: supporting = distance of rows
@[blueprint "lem:grid-row-distance"
  (title := /-- Distance of sampled rows -/)
  (statement := /-- Let $N\ge1$, $0\le C\le C'$, $C'>0$, $r\ge0$ and $|t|\le(r/2C')^2$. If $s\in\mathbb R$ and $f$ on $\{0,\dots,N-1\}$ satisfy $|s|\le C|t|^{1/2}$ and $|f|\le C|t|^{1/2}$, then $|s|+\left(\frac1N\sum_jf(j)^2\right)^{1/2}\le r$. -/)
  (proof := /-- Both terms are at most $C'\cdot r/(2C')=r/2$, the second by \cref{lem:grid-l2-norm}. -/)
  (latexEnv := "lemma")]
private theorem add_le_of_sqrt_le [NeZero N] {C C' r : ℝ≥0} (hC' : 0 < C') (hC : C ≤ C') {t s : ℝ}
    (ht : |t| ≤ ((r / (2 * C')) ^ 2 : ℝ≥0)) (hs : |s| ≤ C * √|t|) {f : Fin N → ℝ}
    (hf : ∀ j, |f j| ≤ C * √|t|) :
    ‖s‖ₑ + eLpNorm f 2 (uniformOn (univ : Set (Fin N))) ≤ r := by
  have hsq : √|t| ≤ r / (2 * C') := by
    rw [Real.sqrt_le_left (by positivity)]; exact_mod_cast ht
  have hle : (C : ℝ) * √|t| ≤ (r / 2 : ℝ≥0) := by
    have h0 : (0 : ℝ) < C' := hC'
    refine (mul_le_mul (NNReal.coe_le_coe.2 hC) hsq (Real.sqrt_nonneg _) h0.le).trans_eq ?_
    push_cast
    field_simp
  calc _ ≤ ((r / 2 : ℝ≥0) : ℝ≥0∞) + (r / 2 : ℝ≥0) := by
        gcongr
        · rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_of_le_toReal (by simpa using hs.trans hle)
        · exact eLpNorm_two_uniformOn_le fun j ↦ (hf j).trans hle
    _ = r := by rw [← ENNReal.coe_add, add_halves]

/-- **Variance matrices sampled from a profile.** Let `σ` be a symmetric function on `[0, 1]²` with
values in `[0, M]` and `σ ≥ φ` for `|x - y| ≤ ε`, and let `x ↦ (α x, σ x)` be piecewise `1/2`-Hölder
continuous with constant `C` in the supremum norm, on intervals of length at least `ℓ > 0`. Then the
solution for the variance matrix `N⁻¹ σ(i / N, j / N)` and the shift `α (i / N)` is bounded for
every `z` and every `N`, by a constant that depends only on `φ`, `ε`, `M`, `C` and `ℓ`. -/
@[blueprint "cor:qve-bounded-sampled"
  (title := /-- Variance matrices sampled from a profile -/)
  (statement := /-- For all $\varphi,\varepsilon,\ell>0$ and $M,C\ge0$ there is $\Phi$ such that the following holds. Let $\sigma\colon[0,1]^2\to[0,M]$ be symmetric with $\sigma(x,y)\ge\varphi$ for $|x-y|\le\varepsilon$, and let $\alpha\colon[0,1]\to\mathbb R$. Suppose that every $x\in[0,1]$ lies in an interval $I\subseteq[0,1]$ of length at least $\ell$ with $|\alpha(x)-\alpha(y)|\le C|x-y|^{1/2}$ and $\sup_w|\sigma(x,w)-\sigma(y,w)|\le C|x-y|^{1/2}$ for all $y\in I$. Then $|m_i(z)|\le\Phi$ for all $N\ge1$, $z\in\mathbb C$ and $0\le i<N$, where $m$ is the function of \cref{def:qve-the-solution} for the kernel, \cref{def:matrix-kernel}, of the matrix $N^{-1}\sigma(i/N,j/N)$, $0\le i,j<N$, and the shift $\alpha(i/N)$. -/)
  (proof := /-- By \cref{lem:profile-finite} the kernel is that of the profile $\sigma(i/N,j/N)$ over the uniform measure. It has a strong diagonal by \cref{lem:qve-near-diagonal}. Let $C'=C+1$. For $r\le C'\sqrt\ell$ the points of $I$ at distance at most $(r/2C')^2$ from $x=i/N$ have mass at least $r^2/(4C'^2)$ by \cref{lem:grid-ball}, and the distance of the rows and shifts is at most $r$ on them by \cref{lem:grid-row-distance}. So \cref{cor:qve-row-concentration-uniform,thm:qve-uniformly-bounded} apply with constants that do not depend on $N$. -/)
  (latexEnv := "corollary")]
theorem exists_forall_norm_solution_le_sampled (M C : ℝ≥0) (hφ : 0 < φ) {ε : ℝ} (hε : 0 < ε)
    {ℓ : ℝ≥0} (hℓ : 0 < ℓ) :
    ∃ Φ : ℝ, ∀ (σ : ℝ → ℝ → ℝ) (α : ℝ → ℝ),
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ σ x y ∧ σ x y ≤ M ∧ σ x y = σ y x) →
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |x - y| ≤ ε → φ ≤ σ x y) →
      (∀ x ∈ Icc (0 : ℝ) 1, ∃ I ⊆ Icc (0 : ℝ) 1, x ∈ I ∧ I.OrdConnected ∧ ℓ ≤ volume I ∧ ∀ y ∈ I,
        |α x - α y| ≤ C * √|x - y| ∧ ∀ w ∈ Icc (0 : ℝ) 1, |σ x w - σ y w| ≤ C * √|x - y|) →
      ∀ (N : ℕ) (z : ℂ) (i : Fin N),
        ‖solution (Matrix.of fun i j : Fin N ↦ (N : ℝ)⁻¹ * σ (i / N) (j / N)).toKernel
          (fun i ↦ α (i / N)) z i‖ ≤ Φ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  have hφ' : (0 : ℝ) < φ := hφ
  set C' : ℝ≥0 := C + 1 with hC'
  have hC0 : 0 < C' := by positivity
  obtain ⟨G, hG, hGle⟩ := exists_tendsto_le_rowConcentration (c := 1 / (4 * C' ^ 2))
    (r₀ := C' * NNReal.sqrt ℓ) (by positivity) (by positivity)
  obtain ⟨Φ, hΦ⟩ := exists_forall_norm_solution_le M one_pos 0
    (ψ := φ / (n + 1)) (by positivity) hG
  refine ⟨Φ, fun σ α hσ hdiag hhol N z i ↦ ?_⟩
  have : NeZero N := ⟨(Fin.pos i).ne'⟩
  have hp : ∀ i : Fin N, (i / N : ℝ) ∈ Icc (0 : ℝ) 1 := fun i ↦
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast i.isLt.le) (by positivity)⟩
  have hk : (Matrix.of fun i j : Fin N ↦ (N : ℝ)⁻¹ * σ (i / N) (j / N)).toKernel =
      profileKernel (uniformOn univ) fun i j : Fin N ↦ σ (i / N) (j / N) := by
    rw [← profileKernel_uniformOn]
    simp [mul_inv_cancel_left₀ (NeZero.ne (N : ℝ))]
  rw [hk]
  have hS : IsProfile (uniformOn (univ : Set (Fin N))) (fun i j ↦ σ (i / N) (j / N)) M :=
    { measurable := .of_discrete
      eLpNorm_le := fun x ↦ eLpNorm_two_uniformOn_le fun y ↦ by
        rw [abs_of_nonneg (hσ _ (hp _) _ (hp _)).1]; exact (hσ _ (hp _) _ (hp _)).2.1
      nonneg := fun _ _ ↦ (hσ _ (hp _) _ (hp _)).1
      symm := fun _ _ ↦ (hσ _ (hp _) _ (hp _)).2.2 }
  refine hΦ _ _ _ hS .of_discrete (hGle _ _ _ fun x r _ hr ↦ ?_) (.inr
    (hS.hasStrongDiagonal_of_abs_sub_le (p := fun i ↦ (i / N : ℝ)) .of_discrete hp hε
      (fun x y ↦ hdiag _ (hp x) _ (hp y)) hn)) z i
  obtain ⟨I, hI1, hxI, hI, hIℓ, hH⟩ := hhol _ (hp x)
  refine ⟨_, .of_discrete, le_of_eq_of_le ?_ (le_uniformOn_grid x hI hI1 hxI
    (r := (r / (2 * C')) ^ 2) (lt_of_lt_of_le ?_ hIℓ)), fun y hy ↦ ?_⟩
  · congr 1; field_simp; norm_num
  · have h1 : (r / (2 * C')) ^ 2 ≤ ℓ / 4 := by
      have : r / (2 * C') ≤ NNReal.sqrt ℓ / 2 := by
        rw [div_le_iff₀ (by positivity)]; exact hr.trans_eq (by ring)
      refine (pow_le_pow_left₀ zero_le this 2).trans_eq ?_
      rw [div_pow, NNReal.sq_sqrt]; norm_num
    have h1' : (((r / (2 * C')) ^ 2 : ℝ≥0) : ℝ) ≤ ℓ / 4 := by exact_mod_cast h1
    have hℓ' : (0 : ℝ) < ℓ := hℓ
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hℓ']
    linarith
  · exact add_le_of_sqrt_le hC0 le_self_add hy.2 (hH _ hy.1).1 fun w ↦ (hH _ hy.1).2 _ (hp w)

end Sampled

end QVE

end

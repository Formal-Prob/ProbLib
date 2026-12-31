/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import ProbLib.Probability.StochasticDomination.Basic

import Architect

/-!
# From a net to a continuum

Stochastic domination that is uniform in a parameter gives, for each value of the parameter, an
event of overwhelming probability. A union bound over a net of polynomial size, together with a
Lipschitz bound of polynomial size, gives one event on which the inequality holds for all values of
the parameter.

## Main statements

* `ProbabilityTheory.StochDominated.forall_le_of_net`: simultaneous domination over a continuum.
* `ProbabilityTheory.StochDominated.iSup_of_net`: the same for suprema.
* `Complex.exists_finset_card_le_dist_le`: a bounded set of complex numbers has a net of polynomial
  size, consisting of points of the set.
* `Complex.exists_finset_card_le_rpow`: the net in the form that the preceding results require.
-/

public section

open Filter MeasureTheory

/-- A set of complex numbers of modulus at most `R` contains a `δ`-net of at most
`(4 * R / δ + 2) ^ 2` points. -/
@[blueprint "lem:complex-net"
  (title := /-- Nets in bounded sets of complex numbers -/)
  (statement := /-- Let $D\subset\{z\in\mathbb C:|z|\le R\}$ and $\delta>0$. There is a finite $S\subset D$ with at most $(4R/\delta+2)^2$ points such that every $z\in D$ has distance at most $\delta$ from $S$. -/)
  (proof := /-- Divide the plane into squares of side $\delta/2$ and choose a point of $D$ in every square that meets $D$. -/)
  (latexEnv := "lemma")]
theorem Complex.exists_finset_card_le_dist_le {D : Set ℂ} {R δ : ℝ} (hD : ∀ z ∈ D, ‖z‖ ≤ R)
    (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ S : Finset ℂ, ↑S ⊆ D ∧ (S.card : ℝ) ≤ (4 * R / δ + 2) ^ 2 ∧
      ∀ z ∈ D, ∃ s ∈ S, dist z s ≤ δ := by
  classical
  set h := δ / 2 with hh
  have h0 : 0 < h := by positivity
  let f : ℂ → ℤ × ℤ := fun z ↦ (⌊z.re / h⌋, ⌊z.im / h⌋)
  let J : Finset ℤ := Finset.Icc ⌊-R / h⌋ ⌊R / h⌋
  have hJ {x : ℝ} (hx : |x| ≤ R) : ⌊x / h⌋ ∈ J := by
    rw [abs_le] at hx
    exact Finset.mem_Icc.2 ⟨Int.floor_mono (by gcongr; exact hx.1),
      Int.floor_mono (by gcongr; exact hx.2)⟩
  have hfD : f '' D ⊆ ↑(J ×ˢ J) := by
    rintro _ ⟨z, hz, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_product.2
      ⟨hJ ((Complex.abs_re_le_norm z).trans (hD z hz)),
        hJ ((Complex.abs_im_le_norm z).trans (hD z hz))⟩)
  have hfin : (f '' D).Finite := (J ×ˢ J).finite_toSet.subset hfD
  choose! g hgD hg using fun (q : ℤ × ℤ) (hq : q ∈ f '' D) ↦ hq
  refine ⟨hfin.toFinset.image g, ?_, ?_, fun z hz ↦ ?_⟩
  · intro z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact hgD q (hfin.mem_toFinset.1 hq)
  · have h1 : (hfin.toFinset.image g).card ≤ J.card * J.card := by
      rw [← Finset.card_product]
      exact Finset.card_image_le.trans (Finset.card_le_card (by simpa using hfD))
    have h2 : (J.card : ℝ) ≤ 4 * R / δ + 2 := by
      have h3 : ⌊-R / h⌋ ≤ ⌊R / h⌋ + 1 := by
        have : -R / h ≤ R / h := by gcongr; linarith
        have := Int.floor_mono this
        lia
      have h4 : (J.card : ℤ) = ⌊R / h⌋ + 1 - ⌊-R / h⌋ := by
        rw [Int.card_Icc, Int.toNat_of_nonneg (by lia)]
      have h5 : (J.card : ℝ) = ⌊R / h⌋ + 1 - ⌊-R / h⌋ := by exact_mod_cast h4
      have h6 := Int.floor_le (R / h)
      have h7 := Int.lt_floor_add_one (-R / h)
      have h8 : 4 * R / δ = R / h - -R / h := by rw [hh]; field_simp; ring
      linarith
    calc ((hfin.toFinset.image g).card : ℝ) ≤ J.card * J.card := by exact_mod_cast h1
      _ ≤ (4 * R / δ + 2) ^ 2 := by rw [sq]; gcongr
  · have hq : f z ∈ f '' D := ⟨z, hz, rfl⟩
    refine ⟨g (f z), Finset.mem_image_of_mem g (hfin.mem_toFinset.2 hq), ?_⟩
    have h1 : f (g (f z)) = f z := hg _ hq
    have h2 (x y : ℝ) (hxy : ⌊x / h⌋ = ⌊y / h⌋) : |x - y| ≤ h := by
      have := (Int.abs_sub_lt_one_of_floor_eq_floor hxy).le
      rwa [← sub_div, abs_div, abs_of_pos h0, div_le_one h0] at this
    rw [Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h3 := h2 _ _ (congrArg Prod.fst h1).symm
    have h4 := h2 _ _ (congrArg Prod.snd h1).symm
    rw [Complex.sub_re, Complex.sub_im]
    linarith

/-- Bounded sets of complex numbers have nets of mesh `N ^ (-a)` with at most `N ^ (2 * a + 3)`
points. This provides the hypotheses `hS` and `hnet` of
`ProbabilityTheory.StochDominated.forall_le_of_net` for a spectral parameter in bounded domains
`D i`. -/
@[blueprint "lem:complex-net-size"
  (title := /-- Nets of polynomial size -/)
  (statement := /-- For $i\in I$ let $D_i\subset\{z\in\mathbb C:|z|\le R\}$, and let $a\ge0$. There are finite sets $S_i\subset D_i$ such that, for all indices of large size, $|S_i|\le N_i^{2a+3}$ and every point of $D_i$ has distance at most $N_i^{-a}$ from $S_i$. -/)
  (proof := /-- \cref{lem:complex-net} with $\delta=N^{-a}$ gives at most $(4RN^a+2)^2\le(4R+2)^2N^{2a}$ points. The constant is at most $N$ by \cref{lem:size-const-le}. -/)
  (latexEnv := "lemma")]
theorem Complex.exists_finset_card_le_rpow {ι : Type*} (size : ι → ℕ) {D : ι → Set ℂ} {R a : ℝ}
    (hR : 0 ≤ R) (ha : 0 ≤ a) (hD : ∀ i, ∀ z ∈ D i, ‖z‖ ≤ R) :
    ∃ S : ∀ i, Finset (D i),
      (∀ᶠ i in comap size atTop, ((S i).card : ℝ) ≤ (size i : ℝ) ^ (2 * a + 3)) ∧
      ∀ᶠ i in comap size atTop, ∀ t, ∃ s ∈ S i, dist t s ≤ (size i : ℝ) ^ (-a) := by
  classical
  have h (i : ι) : ∃ S : Finset (D i), 1 ≤ (size i : ℝ) →
      (S.card : ℝ) ≤ (4 * R / (size i : ℝ) ^ (-a) + 2) ^ 2 ∧
        ∀ t, ∃ s ∈ S, dist t s ≤ (size i : ℝ) ^ (-a) := by
    by_cases h1 : 1 ≤ (size i : ℝ)
    · obtain ⟨S, hS, hc, hn⟩ := exists_finset_card_le_dist_le (hD i) hR
        (δ := (size i : ℝ) ^ (-a)) (by positivity)
      refine ⟨S.subtype (· ∈ D i), fun _ ↦ ⟨le_trans ?_ hc, fun t ↦ ?_⟩⟩
      · rw [Finset.card_subtype]
        exact_mod_cast Finset.card_filter_le _ _
      · obtain ⟨s, hs, hst⟩ := hn t t.property
        exact ⟨⟨s, hS hs⟩, by simpa using hs, hst⟩
    · exact ⟨∅, fun h ↦ absurd h h1⟩
  choose S hS using h
  refine ⟨S, ?_, (ProbabilityTheory.eventually_le_size size 1).mono fun i h1 ↦ (hS i h1).2⟩
  filter_upwards [ProbabilityTheory.eventually_le_size size 1,
    ProbabilityTheory.eventually_const_le_rpow size ((4 * R + 2) ^ 2) one_pos] with i h1 h2
  have h0 : (0 : ℝ) < size i := by linarith
  have h3 : 1 ≤ (size i : ℝ) ^ a := Real.one_le_rpow h1 ha
  refine (hS i h1).1.trans ?_
  rw [Real.rpow_neg h0.le, div_inv_eq_mul]
  calc (4 * R * (size i : ℝ) ^ a + 2) ^ 2 ≤ ((4 * R + 2) * (size i : ℝ) ^ a) ^ 2 := by
        gcongr
        linarith
    _ = (4 * R + 2) ^ 2 * (size i : ℝ) ^ (a * 2) := by
        rw [mul_pow, Real.rpow_mul h0.le, Real.rpow_ofNat]
    _ ≤ (size i : ℝ) ^ (1 : ℝ) * (size i : ℝ) ^ (a * 2) := by gcongr
    _ ≤ _ := by
        rw [← Real.rpow_add h0]
        exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

namespace ProbabilityTheory.StochDominated

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {size : ι → ℕ} {T : ι → Type*} [∀ i, PseudoMetricSpace (T i)] {U V : ∀ i, T i → Ω i → ℝ}

/-- **From a net to a continuum.** Let `U i t ≺ V i t` uniformly in `i` and in the parameter
`t : T i`. Suppose that `T i` has a net `S i` of polynomial cardinality with mesh `N ^ (-(L + b))`,
that with overwhelming probability `U i` and `V i` are Lipschitz in `t` with constant `N ^ L`, and
that `V` is at least `N ^ (-b)`. Then, with overwhelming probability, `U i t ≤ N ^ ε * V i t` holds
for all `t` simultaneously. -/
@[blueprint "lem:stoch-dominated-net"
  (title := /-- From a net to a continuum -/)
  (statement := /-- For every $i\in I$ let $T_i$ be a metric space and $S_i\subset T_i$ finite with $|S_i|\le N_i^C$ such that every point of $T_i$ has distance at most $N_i^{-(L+b)}$ from $S_i$. Let $U_{i,t}\prec V_{i,t}$ uniformly in $i$ and $t\in T_i$. Suppose that, with overwhelming probability, $t\mapsto U_{i,t}$ and $t\mapsto V_{i,t}$ are Lipschitz continuous with constant $N_i^L$ and $V_{i,t}\ge N_i^{-b}$ for all $t$. Then for every $\varepsilon>0$, with overwhelming probability, $U_{i,t}\le N_i^\varepsilon V_{i,t}$ for all $t\in T_i$. -/)
  (proof := /-- By \cref{lem:stoch-dominated-forall} the inequality holds with $\varepsilon/2$ simultaneously on $S_i$. If $s\in S_i$ is close to $t$, then $U_t\le U_s+N^{-b}\le N^{\varepsilon/2}(V_t+N^{-b})+N^{-b}\le3N^{\varepsilon/2}V_t$. -/)
  (latexEnv := "lemma")]
theorem forall_le_of_net {S : ∀ i, Finset (T i)} {C L b : ℝ}
    (hS : ∀ᶠ i in comap size atTop, ((S i).card : ℝ) ≤ (size i : ℝ) ^ C)
    (hnet : ∀ᶠ i in comap size atTop, ∀ t, ∃ s ∈ S i, dist t s ≤ (size i : ℝ) ^ (-(L + b)))
    (hU : OverwhelminglyLikely P size fun i ↦
      {ω | ∀ s t, |U i s ω - U i t ω| ≤ (size i : ℝ) ^ L * dist s t})
    (hV : OverwhelminglyLikely P size fun i ↦
      {ω | ∀ s t, |V i s ω - V i t ω| ≤ (size i : ℝ) ^ L * dist s t})
    (hVb : OverwhelminglyLikely P size fun i ↦ {ω | ∀ t, (size i : ℝ) ^ (-b) ≤ V i t ω})
    (h : StochDominated (fun q : Σ i, T i ↦ P q.1) (fun q ↦ size q.1) (fun q ↦ U q.1 q.2)
      fun q ↦ V q.1 q.2) {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P size fun i ↦ {ω | ∀ t, U i t ω ≤ (size i : ℝ) ^ ε * V i t ω} := by
  have hSnet : OverwhelminglyLikely P size fun i ↦
      {ω | ∀ s : S i, U i s ω ≤ (size i : ℝ) ^ (ε / 2) * V i s ω} :=
    forall_le (κ := fun i ↦ S i) (U := fun i s ↦ U i s) (V := fun i s ↦ V i s)
      (hS.mono fun i hi ↦ by rwa [Fintype.card_coe])
      (h.comp fun q : Σ i, S i ↦ (⟨q.1, q.2⟩ : Σ i, T i)) (half_pos hε)
  refine (((hSnet.inter hU).inter hV).inter hVb).mono_eventually ?_
  filter_upwards [hnet, eventually_le_size size 1,
    eventually_const_mul_rpow_le size 3 (half_lt_self hε)]
    with i hi h1 h3 ω ⟨⟨⟨hω1, hω2⟩, hω3⟩, hω4⟩ t
  simp only [Set.mem_ofPred_eq] at hω1 hω2 hω3 hω4
  have h0 : (0 : ℝ) < size i := by linarith
  obtain ⟨s, hs, hst⟩ := hi t
  have hmesh : (size i : ℝ) ^ L * dist t s ≤ (size i : ℝ) ^ (-b) := by
    calc _ ≤ (size i : ℝ) ^ L * (size i : ℝ) ^ (-(L + b)) := by gcongr
      _ = (size i : ℝ) ^ (-b) := by rw [← Real.rpow_add h0]; congr 1; ring
  have h4 := (abs_le.1 ((hω2 t s).trans hmesh)).2
  have h5 := (abs_le.1 ((hω3 t s).trans hmesh)).1
  have h6 := hω4 t
  have h7 : 1 ≤ (size i : ℝ) ^ (ε / 2) := Real.one_le_rpow h1 (by positivity)
  have h8 : 0 < (size i : ℝ) ^ (-b) := by positivity
  calc U i t ω ≤ (size i : ℝ) ^ (ε / 2) * V i s ω + V i t ω := by linarith [hω1 ⟨s, hs⟩]
    _ ≤ (size i : ℝ) ^ (ε / 2) * (2 * V i t ω) + (size i : ℝ) ^ (ε / 2) * V i t ω := by
        gcongr
        · linarith
        · exact le_mul_of_one_le_left (h8.le.trans h6) h7
    _ = 3 * (size i : ℝ) ^ (ε / 2) * V i t ω := by ring
    _ ≤ (size i : ℝ) ^ ε * V i t ω := by gcongr; exact h8.le.trans h6

/-- **Suprema over a continuum.** The case of a bound `Y` that does not depend on the parameter, as
a statement on `⨆ t, U i t`. The supremum of an unbounded family, and of an empty one, is `0`, but
on the event of `forall_le_of_net` the family is bounded. -/
@[blueprint "lem:stoch-dominated-net-sup"
  (title := /-- Suprema over a continuum -/)
  (statement := /-- In the situation of \cref{lem:stoch-dominated-net} let $V_{i,t}=Y_i$ not depend on $t$. Then $\sup_{t\in T_i}U_{i,t}\prec Y_i$. -/)
  (proof := /-- \cref{lem:stoch-dominated-net}, on the event $Y_i\ge N_i^{-b}$. -/)
  (latexEnv := "lemma")]
theorem iSup_of_net {S : ∀ i, Finset (T i)} {C L b : ℝ} {Y : ∀ i, Ω i → ℝ}
    (hS : ∀ᶠ i in comap size atTop, ((S i).card : ℝ) ≤ (size i : ℝ) ^ C)
    (hnet : ∀ᶠ i in comap size atTop, ∀ t, ∃ s ∈ S i, dist t s ≤ (size i : ℝ) ^ (-(L + b)))
    (hU : OverwhelminglyLikely P size fun i ↦
      {ω | ∀ s t, |U i s ω - U i t ω| ≤ (size i : ℝ) ^ L * dist s t})
    (hY : OverwhelminglyLikely P size fun i ↦ {ω | (size i : ℝ) ^ (-b) ≤ Y i ω})
    (h : StochDominated (fun q : Σ i, T i ↦ P q.1) (fun q ↦ size q.1) (fun q ↦ U q.1 q.2)
      fun q ↦ Y q.1) :
    StochDominated P size (fun i ω ↦ ⨆ t, U i t ω) Y := by
  intro ε hε
  have hV : OverwhelminglyLikely P size fun i ↦
      {ω | ∀ s t : T i, |Y i ω - Y i ω| ≤ (size i : ℝ) ^ L * dist s t} :=
    .of_forall (.of_forall fun i ω s t ↦ by rw [sub_self, abs_zero]; positivity)
  refine ((forall_le_of_net (V := fun i _ ↦ Y i) hS hnet hU hV
    (hY.mono fun i ω hω _ ↦ hω) h hε).inter hY).mono fun i ω ⟨h1, h2⟩ ↦ ?_
  simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
  have h3 : 0 ≤ Y i ω := (by positivity : (0 : ℝ) ≤ (size i : ℝ) ^ (-b)).trans h2
  exact Real.iSup_le h1 (by positivity)

end ProbabilityTheory.StochDominated

end

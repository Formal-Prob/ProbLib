/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Architect
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Stochastic domination

Stochastic domination `X ≺ Y` compares two families of random variables up to an arbitrarily small
power of a size parameter, outside events whose probability is smaller than every negative power of
the size.

The families are indexed by an arbitrary type `ι`, each index carrying its own probability space and
its own size. Everything that the bound must be uniform in (the dimension, the random matrix, the
spectral parameter, test vectors) is part of the index. Uniformity is then built into the definition
and need not be restated.

For the calculus it is convenient to read "as soon as the size is large" as an eventual statement
along the filter `Filter.comap size Filter.atTop` on the index type. No measurability is assumed
anywhere in this file.

## Main definitions

* `ProbabilityTheory.StochDominated`: stochastic domination.
* `ProbabilityTheory.OverwhelminglyLikely`: events of overwhelming probability.

## Main statements

* `ProbabilityTheory.OverwhelminglyLikely.iInter`: overwhelming probability survives intersections
  of polynomially many events.
* `ProbabilityTheory.StochDominated.trans`, `ProbabilityTheory.StochDominated.add`,
  `ProbabilityTheory.StochDominated.mul`, `ProbabilityTheory.StochDominated.rpow`,
  `ProbabilityTheory.StochDominated.sum`, `ProbabilityTheory.StochDominated.iSup`: the calculus of
  stochastic domination.
* `ProbabilityTheory.OverwhelminglyLikely.of_measureReal_le_exp`: exponential tails give
  overwhelming probability.
* `ProbabilityTheory.OverwhelminglyLikely.comp`, `ProbabilityTheory.StochDominated.comp`:
  reindexing.
* `ProbabilityTheory.StochDominated.of_forall_rpow_mul`,
  `ProbabilityTheory.StochDominated.of_le_add_rpow_neg_mul`: small powers of the size, and small
  multiples of the left-hand side, are absorbed.

## References

* [L. Erdős, A. Knowles, H.-T. Yau, *Averaging fluctuations in resolvents of random band matrices*]
  [erdos_knowles_yau2013]
-/

@[expose] public section

open Filter MeasureTheory

namespace ProbabilityTheory

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- The events `A i` hold with overwhelming probability: for every `D > 0`, the complement of `A i`
has probability at most `N ^ (-D)` as soon as the size `N` of the index `i` is large, uniformly in
`i`.

If the sizes are bounded, no index is large and every family of events has the property. The sets
`A i` need not be measurable: `P i (A i)ᶜ` is then the outer measure of the exceptional set. -/
@[blueprint "def:overwhelming"
  (title := /-- Overwhelming probability -/)
  (statement := /-- Let $(\Omega_i,\mathbb P_i)_{i\in I}$ be probability spaces with sizes $N_i\in\mathbb N$. Events $A_i\subset\Omega_i$ hold with overwhelming probability if for every $D>0$ there is $N_0$ such that $\mathbb P_i(A_i^c)\le N_i^{-D}$ for every $i$ with $N_i\ge N_0$. -/)]
def OverwhelminglyLikely (P : ∀ i, Measure (Ω i)) (size : ι → ℕ) (A : ∀ i, Set (Ω i)) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ N₀ : ℕ, ∀ i, N₀ ≤ size i → P i (A i)ᶜ ≤ ENNReal.ofReal ((size i : ℝ) ^ (-D))

/-- Stochastic domination `X ≺ Y`: for every `ε > 0`, the inequality `X ≤ N ^ ε * Y` holds with
overwhelming probability, uniformly in the index.

If the sizes are bounded, `X ≺ Y` always holds. No measurability is assumed, see
`OverwhelminglyLikely`. There is no absolute value and no sign condition: a bound for `|X|` is
stated as `|X| ≺ Y`, and where `Y` is negative, `X ≤ N ^ ε * Y` is stronger than `X ≤ Y`, so that
not even `Y ≺ Y` is true in general. The relation is meant for non-negative `Y`. -/
@[blueprint "def:stoch-dominated"
  (title := /-- Stochastic domination -/)
  (statement := /-- Let $X_i,Y_i\colon\Omega_i\to\mathbb R$. Then $X\prec Y$ if for every $\varepsilon>0$ the events $\{X_i\le N_i^\varepsilon Y_i\}$ hold with overwhelming probability in the sense of \cref{def:overwhelming}. -/)]
def StochDominated (P : ∀ i, Measure (Ω i)) (size : ι → ℕ) (X Y : ∀ i, Ω i → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    OverwhelminglyLikely P size fun i ↦ {ω | X i ω ≤ (size i : ℝ) ^ ε * Y i ω}

variable {P : ∀ i, Measure (Ω i)} {size : ι → ℕ}

/-! ### Large sizes -/

/-- Every fixed threshold is exceeded by large sizes. -/
@[blueprint "lem:size-eventually-ge"
  (title := /-- Large sizes -/)
  (statement := /-- For every real $x$, all indices of large size satisfy $N_i\ge x$. -/)
  (proof := /-- Archimedean property. -/)
  (latexEnv := "lemma")]
theorem eventually_le_size (size : ι → ℕ) (x : ℝ) : ∀ᶠ i in comap size atTop, x ≤ size i :=
  tendsto_comap.eventually (tendsto_natCast_atTop_atTop.eventually_ge_atTop x)

/-- A constant multiple of a power of the size is at most any larger power, for large sizes. -/
@[blueprint "lem:size-absorb-const"
  (title := /-- Absorbing constants -/)
  (statement := /-- Let $K,a,b\in\mathbb R$ with $a<b$. Then $KN_i^a\le N_i^b$ for all indices of large size. -/)
  (proof := /-- $N^{b-a}\to\infty$. -/)
  (latexEnv := "lemma")]
theorem eventually_const_mul_rpow_le (size : ι → ℕ) (K : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ i in comap size atTop, K * (size i : ℝ) ^ a ≤ (size i : ℝ) ^ b := by
  have h := ((tendsto_rpow_atTop (sub_pos.2 hab)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop K
  filter_upwards [tendsto_comap.eventually h, eventually_le_size size 1] with i hi h1
  have h0 : (0 : ℝ) < size i := by linarith
  calc K * (size i : ℝ) ^ a ≤ (size i : ℝ) ^ (b - a) * (size i : ℝ) ^ a := by gcongr; exact hi
    _ = (size i : ℝ) ^ b := by rw [← Real.rpow_add h0, sub_add_cancel]

/-- A constant is at most any positive power of the size, for large sizes. -/
@[blueprint "lem:size-const-le"
  (title := /-- Constants are below small powers -/)
  (statement := /-- Let $K\in\mathbb R$ and $b>0$. Then $K\le N_i^b$ for all indices of large size. -/)
  (proof := /-- \cref{lem:size-absorb-const} with $a=0$. -/)
  (latexEnv := "lemma")]
theorem eventually_const_le_rpow (size : ι → ℕ) (K : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ i in comap size atTop, K ≤ (size i : ℝ) ^ b := by
  simpa using eventually_const_mul_rpow_le size K hb

/-- A property of all indices of large size holds for all indices of large size of a larger family. -/
-- leanbrowse: supporting = large sizes in a larger family
@[blueprint "lem:size-eventually-family"
  (title := /-- Large sizes in a larger family -/)
  (statement := /-- If a property of the index $i$ holds for all $i$ of large size, then it holds for all pairs $(i,k)$ for which $i$ has large size. -/)
  (proof := /-- Compose the filters. -/)
  (latexEnv := "lemma")]
theorem eventually_comap_size_fst {κ : ι → Type*} {size : ι → ℕ} {p : ι → Prop}
    (h : ∀ᶠ i in comap size atTop, p i) :
    ∀ᶠ q : Σ i, κ i in comap (fun q ↦ size q.1) atTop, p q.1 := by
  have := h.comap (Sigma.fst : (Σ i, κ i) → ι)
  rwa [comap_comap] at this

/-! ### Overwhelming probability -/

/-- Overwhelming probability as an eventual statement along large sizes. -/
@[blueprint "lem:overwhelming-eventually"
  (title := /-- Overwhelming probability along large sizes -/)
  (statement := /-- Events $A_i$ hold with overwhelming probability, \cref{def:overwhelming}, if and only if for every $D>0$ the bound $\mathbb P_i(A_i^c)\le N_i^{-D}$ holds for all indices of large size. -/)
  (proof := /-- Unfold the filter of large sizes. -/)
  (latexEnv := "lemma")]
theorem overwhelminglyLikely_iff_eventually {A : ∀ i, Set (Ω i)} :
    OverwhelminglyLikely P size A ↔ ∀ D : ℝ, 0 < D → ∀ᶠ i in comap size atTop,
      P i (A i)ᶜ ≤ ENNReal.ofReal ((size i : ℝ) ^ (-D)) := by
  simp only [OverwhelminglyLikely, (atTop_basis.comap size).eventually_iff, true_and,
    Set.mem_preimage, Set.mem_Ici]

namespace OverwhelminglyLikely

variable {A B : ∀ i, Set (Ω i)}

/-- Events that contain an overwhelmingly likely event for large sizes are overwhelmingly
likely. -/
@[blueprint "lem:overwhelming-mono-eventually"
  (title := /-- Monotonicity for large sizes -/)
  (statement := /-- If $A_i$ hold with overwhelming probability and $A_i\subset B_i$ for all indices of large size, then $B_i$ hold with overwhelming probability. -/)
  (proof := /-- Monotonicity of the measure and \cref{lem:overwhelming-eventually}. -/)
  (latexEnv := "lemma")]
theorem mono_eventually (hA : OverwhelminglyLikely P size A)
    (h : ∀ᶠ i in comap size atTop, A i ⊆ B i) : OverwhelminglyLikely P size B := by
  rw [overwhelminglyLikely_iff_eventually] at hA ⊢
  intro D hD
  filter_upwards [hA D hD, h] with i hi hAB
  exact (measure_mono (Set.compl_subset_compl.2 hAB)).trans hi

/-- Events that contain an overwhelmingly likely event are overwhelmingly likely. -/
@[blueprint "lem:overwhelming-mono"
  (title := /-- Overwhelming probability of larger events -/)
  (statement := /-- If $A_i$ hold with overwhelming probability and $A_i\subset B_i$ for all $i$, then $B_i$ hold with overwhelming probability. -/)
  (proof := /-- \cref{lem:overwhelming-mono-eventually}. -/)
  (latexEnv := "lemma")]
theorem mono (hA : OverwhelminglyLikely P size A) (h : ∀ i, A i ⊆ B i) :
    OverwhelminglyLikely P size B :=
  hA.mono_eventually (.of_forall h)

/-- Events that are certain for large sizes are overwhelmingly likely. -/
@[blueprint "lem:overwhelming-of-forall"
  (title := /-- Certain events -/)
  (statement := /-- If $A_i=\Omega_i$ for all indices of large size, then $A_i$ hold with overwhelming probability. -/)
  (proof := /-- The complements are empty. -/)
  (latexEnv := "lemma")]
theorem of_forall (h : ∀ᶠ i in comap size atTop, ∀ ω, ω ∈ A i) : OverwhelminglyLikely P size A := by
  rw [overwhelminglyLikely_iff_eventually]
  intro D _
  filter_upwards [h] with i hi
  simp [Set.eq_univ_of_forall hi]

/-- Overwhelming probability survives a change of index: restriction to a subfamily, and adding
parameters on which the events do not depend. -/
@[blueprint "lem:overwhelming-comp"
  (title := /-- Overwhelming probability after reindexing -/)
  (statement := /-- If $A_i$, $i\in I$, hold with overwhelming probability and $f\colon J\to I$, then $A_{f(j)}$, $j\in J$, hold with overwhelming probability for the sizes $N_{f(j)}$. -/)
  (proof := /-- The threshold for $I$ serves for $J$. -/)
  (latexEnv := "lemma")]
theorem comp {ι' : Type*} (hA : OverwhelminglyLikely P size A) (f : ι' → ι) :
    OverwhelminglyLikely (fun j ↦ P (f j)) (fun j ↦ size (f j)) fun j ↦ A (f j) :=
  fun D hD ↦ (hA D hD).imp fun _ h j ↦ h (f j)

/-- **Union bound.** If events `A i k`, with `k` in a finite set of cardinality at most a power of
the size, hold with overwhelming probability uniformly in the pair `(i, k)`, then so do their
intersections over `k`. -/
@[blueprint "lem:overwhelming-iInter"
  (title := /-- Union bound -/)
  (statement := /-- Let $K_i$ be finite sets with $|K_i|\le N_i^C$ for all indices of large size. If the events $A_{i,k}$, $i\in I$, $k\in K_i$, hold with overwhelming probability, uniformly in $(i,k)$, then so do the events $\bigcap_{k\in K_i}A_{i,k}$. -/)
  (proof := /-- For given $D$ use the exponent $D+|C|$: the union of the complements has probability at most $N_i^C N_i^{-D-|C|}\le N_i^{-D}$. -/)
  (latexEnv := "lemma")]
theorem iInter {κ : ι → Type*} [∀ i, Fintype (κ i)] {A : ∀ i, κ i → Set (Ω i)} {C : ℝ}
    (hκ : ∀ᶠ i in comap size atTop, (Fintype.card (κ i) : ℝ) ≤ (size i : ℝ) ^ C)
    (hA : OverwhelminglyLikely (fun q : Σ i, κ i ↦ P q.1) (fun q ↦ size q.1) fun q ↦ A q.1 q.2) :
    OverwhelminglyLikely P size fun i ↦ ⋂ k, A i k := by
  rw [overwhelminglyLikely_iff_eventually]
  intro D hD
  obtain ⟨N₀, hN₀⟩ := hA (D + |C|) (by positivity)
  filter_upwards [hκ, eventually_le_size size 1, eventually_le_size size N₀] with i hi h1 h2
  have h0 : (0 : ℝ) < size i := by linarith
  rw [Set.compl_iInter]
  calc P i (⋃ k, (A i k)ᶜ) ≤ ∑ k, P i (A i k)ᶜ := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _k : κ i, ENNReal.ofReal ((size i : ℝ) ^ (-(D + |C|))) :=
        Finset.sum_le_sum fun k _ ↦ hN₀ ⟨i, k⟩ (by exact_mod_cast h2)
    _ = ENNReal.ofReal (Fintype.card (κ i) * (size i : ℝ) ^ (-(D + |C|))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, Finset.card_univ]
    _ ≤ ENNReal.ofReal ((size i : ℝ) ^ (-D)) := by
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hi (by positivity)).trans ?_)
        rw [← Real.rpow_add h0]
        exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith [le_abs_self C])

/-- The intersection of two overwhelmingly likely events is overwhelmingly likely. -/
@[blueprint "lem:overwhelming-inter"
  (title := /-- Intersection of two events -/)
  (statement := /-- If $A_i$ and $B_i$ hold with overwhelming probability, then so do $A_i\cap B_i$. -/)
  (proof := /-- For given $D$ use the exponent $D+1$ for both events: $2N^{-D-1}\le N^{-D}$ for $N\ge2$. -/)
  (latexEnv := "lemma")]
theorem inter (hA : OverwhelminglyLikely P size A) (hB : OverwhelminglyLikely P size B) :
    OverwhelminglyLikely P size fun i ↦ A i ∩ B i := by
  rw [overwhelminglyLikely_iff_eventually] at hA hB ⊢
  intro D hD
  filter_upwards [hA (D + 1) (by positivity), hB (D + 1) (by positivity),
    eventually_const_mul_rpow_le size 2 (show -(D + 1) < -D by linarith)] with i h1 h2 h3
  rw [Set.compl_inter]
  refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul]
  exact ENNReal.ofReal_le_ofReal h3

end OverwhelminglyLikely

/-! ### Stochastic domination -/

/-- Stochastic domination in terms of the probability of the exceptional event. -/
@[blueprint "lem:stoch-dominated-unfold"
  (title := /-- Stochastic domination, unfolded -/)
  (statement := /-- For probability measures, $X\prec Y$ holds if and only if for all $\varepsilon,D>0$ there is $N_0$ such that $\mathbb P_i(X_i>N_i^\varepsilon Y_i)\le N_i^{-D}$ for every $i$ with $N_i\ge N_0$. -/)
  (proof := /-- Unfold \cref{def:stoch-dominated} and \cref{def:overwhelming}. -/)
  (latexEnv := "lemma")]
theorem stochDominated_iff [∀ i, IsFiniteMeasure (P i)] {X Y : ∀ i, Ω i → ℝ} :
    StochDominated P size X Y ↔ ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∃ N₀ : ℕ, ∀ i, N₀ ≤ size i →
      (P i).real {ω | (size i : ℝ) ^ ε * Y i ω < X i ω} ≤ (size i : ℝ) ^ (-D) := by
  have hc (i : ι) (ε : ℝ) : {ω | X i ω ≤ (size i : ℝ) ^ ε * Y i ω}ᶜ =
      {ω | (size i : ℝ) ^ ε * Y i ω < X i ω} := by ext; simp
  simp only [StochDominated, OverwhelminglyLikely, hc, Measure.real,
    ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

namespace StochDominated

variable {X X' Y Y' Z : ∀ i, Ω i → ℝ}

/-- A pointwise bound by a non-negative function, for large sizes, implies stochastic
domination. In particular `X ≺ X` for non-negative `X`. -/
@[blueprint "lem:stoch-dominated-of-le"
  (title := /-- Pointwise bounds and reflexivity -/)
  (statement := /-- If $X_i\le Y_i$ and $Y_i\ge0$ on $\Omega_i$ for all indices of large size, then $X\prec Y$. In particular $X\prec X$ for $X\ge0$. -/)
  (proof := /-- $Y\le N^\varepsilon Y$ for $N\ge1$. -/)
  (latexEnv := "lemma")]
theorem of_le (hXY : ∀ᶠ i in comap size atTop, ∀ ω, X i ω ≤ Y i ω)
    (hY : ∀ᶠ i in comap size atTop, ∀ ω, 0 ≤ Y i ω) : StochDominated P size X Y := by
  refine fun ε hε ↦ .of_forall ?_
  filter_upwards [hXY, hY, eventually_le_size size 1] with i h1 h2 h3 ω
  exact (h1 ω).trans (le_mul_of_one_le_left (h2 ω) (Real.one_le_rpow h3 hε.le))

/-- Stochastic domination is reflexive on non-negative functions. -/
@[blueprint "lem:stoch-dominated-refl"
  (title := /-- Reflexivity -/)
  (statement := /-- If $X\ge0$, then $X\prec X$. -/)
  (proof := /-- \cref{lem:stoch-dominated-of-le}. -/)
  (latexEnv := "lemma")]
theorem refl (hX : ∀ i ω, 0 ≤ X i ω) : StochDominated P size X X :=
  of_le (.of_forall fun _ _ ↦ le_rfl) (.of_forall hX)

/-- Both sides may be changed monotonically on overwhelmingly likely events. -/
@[blueprint "lem:stoch-dominated-mono-likely"
  (title := /-- Monotonicity on likely events -/)
  (statement := /-- Let $X\prec Y$. If $X'_i\le X_i$ and $Y_i\le Y'_i$ hold with overwhelming probability, then $X'\prec Y'$. -/)
  (proof := /-- Intersect the three events, \cref{lem:overwhelming-inter}. -/)
  (latexEnv := "lemma")]
theorem mono_of_overwhelminglyLikely (h : StochDominated P size X Y)
    (hX : OverwhelminglyLikely P size fun i ↦ {ω | X' i ω ≤ X i ω})
    (hY : OverwhelminglyLikely P size fun i ↦ {ω | Y i ω ≤ Y' i ω}) :
    StochDominated P size X' Y' := by
  refine fun ε hε ↦ (((h ε hε).inter hX).inter hY).mono fun i ω ⟨⟨h1, h2⟩, h3⟩ ↦ ?_
  simp only [Set.mem_ofPred_eq] at h1 h2 h3 ⊢
  exact (h2.trans h1).trans (mul_le_mul_of_nonneg_left h3 (by positivity))

/-- A bound that holds with overwhelming probability gives stochastic domination. -/
@[blueprint "lem:stoch-dominated-of-likely"
  (title := /-- Bounds with overwhelming probability -/)
  (statement := /-- If $Y\ge0$ and $X\le Y$ with overwhelming probability, \cref{def:overwhelming}, then $X\prec Y$, \cref{def:stoch-dominated}. -/)
  (proof := /-- \cref{lem:stoch-dominated-refl,lem:stoch-dominated-mono-likely}. -/)
  (latexEnv := "lemma")]
theorem of_overwhelminglyLikely (h : OverwhelminglyLikely P size fun i ↦ {ω | X i ω ≤ Y i ω})
    (hY : ∀ i ω, 0 ≤ Y i ω) : StochDominated P size X Y :=
  (refl hY).mono_of_overwhelminglyLikely h (.of_forall (.of_forall fun i ω ↦ le_refl (Y i ω)))

/-- Stochastic domination is monotone in both arguments. -/
@[blueprint "lem:stoch-dominated-mono"
  (title := /-- Monotonicity of stochastic domination -/)
  (statement := /-- If $X\prec Y$, $X'\le X$ and $Y\le Y'$, then $X'\prec Y'$. -/)
  (proof := /-- \cref{lem:stoch-dominated-mono-likely}. -/)
  (latexEnv := "lemma")]
theorem mono (h : StochDominated P size X Y) (hX : ∀ i ω, X' i ω ≤ X i ω)
    (hY : ∀ i ω, Y i ω ≤ Y' i ω) : StochDominated P size X' Y' :=
  h.mono_of_overwhelminglyLikely (.of_forall (.of_forall hX)) (.of_forall (.of_forall hY))

/-- Stochastic domination is transitive. No sign is needed. -/
@[blueprint "lem:stoch-dominated-trans"
  (title := /-- Transitivity of stochastic domination -/)
  (statement := /-- If $X\prec Y$ and $Y\prec Z$, then $X\prec Z$. -/)
  (proof := /-- $X\le N^{\varepsilon/2}Y\le N^{\varepsilon/2}N^{\varepsilon/2}Z$ on the intersection of two events, \cref{lem:overwhelming-inter}. -/)
  (latexEnv := "lemma")]
theorem trans (h₁ : StochDominated P size X Y) (h₂ : StochDominated P size Y Z) :
    StochDominated P size X Z := by
  refine fun ε hε ↦ ((h₁ _ (half_pos hε)).inter (h₂ _ (half_pos hε))).mono_eventually ?_
  filter_upwards [eventually_le_size size 1] with i hi ω ⟨h1, h2⟩
  have h0 : (0 : ℝ) < size i := by linarith
  calc X i ω ≤ (size i : ℝ) ^ (ε / 2) * ((size i : ℝ) ^ (ε / 2) * Z i ω) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (size i : ℝ) ^ ε * Z i ω := by rw [← mul_assoc, ← Real.rpow_add h0, add_halves]

/-- Stochastic domination survives a change of index: restriction to a subfamily, fixing
parameters, and adding parameters on which nothing depends. -/
@[blueprint "lem:stoch-dominated-comp"
  (title := /-- Stochastic domination after reindexing -/)
  (statement := /-- If $X\prec Y$ over the index set $I$ and $f\colon J\to I$, then $(X_{f(j)})_j\prec(Y_{f(j)})_j$ for the sizes $N_{f(j)}$. -/)
  (proof := /-- \cref{lem:overwhelming-comp}. -/)
  (latexEnv := "lemma")]
theorem comp {ι' : Type*} (h : StochDominated P size X Y) (f : ι' → ι) :
    StochDominated (fun j ↦ P (f j)) (fun j ↦ size (f j)) (fun j ↦ X (f j)) fun j ↦ Y (f j) :=
  fun ε hε ↦ (h ε hε).comp f

/-- Sums of two dominated functions. No sign is needed. -/
@[blueprint "lem:stoch-dominated-add"
  (title := /-- Sums under stochastic domination -/)
  (statement := /-- If $X\prec Y$ and $X'\prec Y'$, then $X+X'\prec Y+Y'$. -/)
  (proof := /-- Add the inequalities on the intersection of the events, \cref{lem:overwhelming-inter}. -/)
  (latexEnv := "lemma")]
theorem add (h₁ : StochDominated P size X Y) (h₂ : StochDominated P size X' Y') :
    StochDominated P size (fun i ω ↦ X i ω + X' i ω) fun i ω ↦ Y i ω + Y' i ω := by
  refine fun ε hε ↦ ((h₁ ε hε).inter (h₂ ε hε)).mono fun i ω ⟨h1, h2⟩ ↦ ?_
  simp only [Set.mem_ofPred_eq, mul_add] at h1 h2 ⊢
  exact add_le_add h1 h2

/-- Products. Only one factor on each side needs a sign. -/
@[blueprint "lem:stoch-dominated-mul"
  (title := /-- Products under stochastic domination -/)
  (statement := /-- If $X\prec Y$ and $X'\prec Y'$ with $X'\ge0$ and $Y\ge0$, then $XX'\prec YY'$. -/)
  (proof := /-- $XX'\le N^{\varepsilon/2}YX'\le N^{\varepsilon/2}YN^{\varepsilon/2}Y'$ on the intersection of the events, \cref{lem:overwhelming-inter}. -/)
  (latexEnv := "lemma")]
theorem mul (h₁ : StochDominated P size X Y) (h₂ : StochDominated P size X' Y')
    (hX' : ∀ i ω, 0 ≤ X' i ω) (hY : ∀ i ω, 0 ≤ Y i ω) :
    StochDominated P size (fun i ω ↦ X i ω * X' i ω) fun i ω ↦ Y i ω * Y' i ω := by
  refine fun ε hε ↦ ((h₁ _ (half_pos hε)).inter (h₂ _ (half_pos hε))).mono_eventually ?_
  filter_upwards [eventually_le_size size 1] with i hi ω ⟨h1, h2⟩
  have h0 : (0 : ℝ) < size i := by linarith
  have h3 := hY i ω
  calc X i ω * X' i ω ≤ ((size i : ℝ) ^ (ε / 2) * Y i ω) * ((size i : ℝ) ^ (ε / 2) * Y' i ω) :=
        mul_le_mul h1 h2 (hX' i ω) (by positivity)
    _ = (size i : ℝ) ^ ε * (Y i ω * Y' i ω) := by
        conv_rhs => rw [← add_halves ε, Real.rpow_add h0]
        ring

/-- Non-negative powers of a non-negative dominated function. -/
@[blueprint "lem:stoch-dominated-rpow"
  (title := /-- Powers under stochastic domination -/)
  (statement := /-- If $0\le X\prec Y$ and $p\ge0$, then $X^p\prec Y^p$. -/)
  (proof := /-- Use $\varepsilon/(p+1)$ in the hypothesis. On that event $Y\ge0$. -/)
  (latexEnv := "lemma")]
theorem rpow (h : StochDominated P size X Y) (hX : ∀ i ω, 0 ≤ X i ω) {p : ℝ} (hp : 0 ≤ p) :
    StochDominated P size (fun i ω ↦ X i ω ^ p) fun i ω ↦ Y i ω ^ p := by
  refine fun ε hε ↦ (h (ε / (p + 1)) (by positivity)).mono_eventually ?_
  filter_upwards [eventually_le_size size 1] with i hi ω (h1 : X i ω ≤ _)
  have h0 : (0 : ℝ) < size i := by linarith
  have hY : 0 ≤ Y i ω := nonneg_of_mul_nonneg_right ((hX i ω).trans h1) (by positivity)
  refine (Real.rpow_le_rpow (hX i ω) h1 hp).trans ?_
  rw [Real.mul_rpow (by positivity) hY, ← Real.rpow_mul h0.le]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hi ?_) (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- Constant factors are absorbed. -/
@[blueprint "lem:stoch-dominated-const-mul"
  (title := /-- Constant factors -/)
  (statement := /-- If $X\prec Y$ with $Y\ge0$ and $c\ge0$ is a constant, then $cX\prec Y$. -/)
  (proof := /-- $c\le N^{\varepsilon/2}$ for large $N$, \cref{lem:size-const-le}. -/)
  (latexEnv := "lemma")]
theorem const_mul (h : StochDominated P size X Y) (hY : ∀ i ω, 0 ≤ Y i ω) {c : ℝ} (hc : 0 ≤ c) :
    StochDominated P size (fun i ω ↦ c * X i ω) Y := by
  refine fun ε hε ↦ (h _ (half_pos hε)).mono_eventually ?_
  filter_upwards [eventually_le_size size 1, eventually_const_le_rpow size c (half_pos hε)]
    with i hi hci ω (h1 : X i ω ≤ _)
  have h0 : (0 : ℝ) < size i := by linarith
  have h3 := hY i ω
  calc c * X i ω ≤ c * ((size i : ℝ) ^ (ε / 2) * Y i ω) := by gcongr
    _ ≤ (size i : ℝ) ^ (ε / 2) * ((size i : ℝ) ^ (ε / 2) * Y i ω) := by gcongr
    _ = (size i : ℝ) ^ ε * Y i ω := by rw [← mul_assoc, ← Real.rpow_add h0, add_halves]

/-- The maximum of two dominated functions. -/
@[blueprint "lem:stoch-dominated-sup"
  (title := /-- Maximum of two functions -/)
  (statement := /-- If $X\prec Y$ and $X'\prec Y$, then $\max(X,X')\prec Y$. -/)
  (proof := /-- \cref{lem:overwhelming-inter}. -/)
  (latexEnv := "lemma")]
theorem max (h₁ : StochDominated P size X Y) (h₂ : StochDominated P size X' Y) :
    StochDominated P size (fun i ω ↦ X i ω ⊔ X' i ω) Y :=
  fun ε hε ↦ ((h₁ ε hε).inter (h₂ ε hε)).mono fun _ _ hω ↦ max_le (α := ℝ) hω.1 hω.2

/-- A factor `N ^ ε` with arbitrarily small `ε` is absorbed. -/
@[blueprint "lem:stoch-dominated-absorb-power"
  (title := /-- Absorbing small powers -/)
  (statement := /-- If $X\prec N^\varepsilon Y$ for every $\varepsilon>0$, then $X\prec Y$. -/)
  (proof := /-- Use $\varepsilon/2$ both in the hypothesis and in \cref{def:stoch-dominated}. -/)
  (latexEnv := "lemma")]
theorem of_forall_rpow_mul
    (h : ∀ ε : ℝ, 0 < ε → StochDominated P size X fun i ω ↦ (size i : ℝ) ^ ε * Y i ω) :
    StochDominated P size X Y := by
  refine fun ε hε ↦ (h _ (half_pos hε) _ (half_pos hε)).mono_eventually ?_
  filter_upwards [eventually_le_size size 1] with i hi ω (h1 : X i ω ≤ _)
  have h0 : (0 : ℝ) < size i := by linarith
  rwa [← mul_assoc, ← Real.rpow_add h0, add_halves] at h1

/-- A small multiple of the left-hand side on the right-hand side is absorbed. -/
@[blueprint "lem:stoch-dominated-absorb-self"
  (title := /-- Absorbing a small multiple of the left-hand side -/)
  (statement := /-- Let $c>0$, $X\ge0$ and $Y\ge0$. If $X\prec Y+N^{-c}X$, then $X\prec Y$. -/)
  (proof := /-- Let $\varepsilon'=\min(\varepsilon,c)/2$. Then $N^{\varepsilon'}N^{-c}\le\frac12$ for large $N$, by \cref{lem:size-absorb-const}, so $X\le2N^{\varepsilon'}Y\le N^\varepsilon Y$. -/)
  (latexEnv := "lemma")]
theorem of_le_add_rpow_neg_mul {c : ℝ} (hc : 0 < c) (hX : ∀ i ω, 0 ≤ X i ω)
    (hY : ∀ i ω, 0 ≤ Y i ω)
    (h : StochDominated P size X fun i ω ↦ Y i ω + (size i : ℝ) ^ (-c) * X i ω) :
    StochDominated P size X Y := by
  intro ε hε
  obtain ⟨δ, hδ, hδε, hδc⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ < c :=
    ⟨min ε c / 2, by positivity, by linarith [min_le_left ε c, lt_min hε hc],
      by linarith [min_le_right ε c, lt_min hε hc]⟩
  refine (h δ hδ).mono_eventually ?_
  filter_upwards [eventually_le_size size 1, eventually_const_mul_rpow_le size 2 hδε,
    eventually_const_mul_rpow_le size 2 hδc] with i hi h2 h3 ω (h1 : X i ω ≤ _)
  have h0 : (0 : ℝ) < size i := by linarith
  have h4 : (size i : ℝ) ^ δ * (size i : ℝ) ^ (-c) ≤ 1 / 2 := by
    rw [Real.rpow_neg h0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 (hX i ω)
  have h6 := mul_le_mul_of_nonneg_right h2 (hY i ω)
  change X i ω ≤ _
  linarith

/-! ### Families of polynomial size -/

variable {κ : ι → Type*} [∀ i, Fintype (κ i)] {C : ℝ}
  {U V : ∀ i, κ i → Ω i → ℝ}

/-- Domination uniform in a parameter from a finite set of polynomial cardinality holds
simultaneously for all values of the parameter. -/
@[blueprint "lem:stoch-dominated-forall"
  (title := /-- Simultaneous domination -/)
  (statement := /-- Let $|K_i|\le N_i^C$ for all indices of large size, and let $U_{i,k}\prec V_{i,k}$ uniformly in $(i,k)$, $k\in K_i$. Then for every $\varepsilon>0$, with overwhelming probability, $U_{i,k}\le N_i^\varepsilon V_{i,k}$ for all $k\in K_i$. -/)
  (proof := /-- \cref{lem:overwhelming-iInter}. -/)
  (latexEnv := "lemma")]
theorem forall_le
    (hκ : ∀ᶠ i in comap size atTop, (Fintype.card (κ i) : ℝ) ≤ (size i : ℝ) ^ C)
    (h : StochDominated (fun q : Σ i, κ i ↦ P q.1) (fun q ↦ size q.1) (fun q ↦ U q.1 q.2)
      fun q ↦ V q.1 q.2) {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P size fun i ↦ {ω | ∀ k, U i k ω ≤ (size i : ℝ) ^ ε * V i k ω} :=
  (OverwhelminglyLikely.iInter (A := fun i k ↦ {ω | U i k ω ≤ (size i : ℝ) ^ ε * V i k ω}) hκ
    (h ε hε)).mono fun _ _ hω ↦ Set.mem_iInter.1 hω

/-- Domination uniform in pairs of indices holds simultaneously for all pairs, if the size is the number
of indices. For the entries of a matrix this controls all entries at once. -/
@[blueprint "lem:stoch-dominated-forall-pairs"
  (title := /-- Simultaneous domination for all pairs of indices -/)
  (statement := /-- Let $n_i$ be finite sets with $N_i$ elements, and let $U_{i,a,b}\prec V_i$ uniformly in $(i,a,b)$, $a,b\in n_i$, \cref{def:stoch-dominated}. Then for every $\varepsilon>0$, with overwhelming probability, \cref{def:overwhelming}, $U_{i,a,b}\le N_i^\varepsilon V_i$ for all $a,b\in n_i$. -/)
  (proof := /-- There are $N_i^2$ pairs. Apply \cref{lem:stoch-dominated-forall}. -/)
  (latexEnv := "lemma")]
theorem forall_le_pairs {n : ι → Type*} [∀ i, Fintype (n i)] {U : ∀ i, n i → n i → Ω i → ℝ}
    {V : ∀ i, Ω i → ℝ}
    (h : StochDominated (fun q : Σ i, n i × n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ U q.1 q.2.1 q.2.2 ω) fun q ↦ V q.1) {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | ∀ a b, U i a b ω ≤ (Fintype.card (n i) : ℝ) ^ ε * V i ω} :=
  (forall_le (C := 2) (κ := fun i ↦ n i × n i) (U := fun i x ω ↦ U i x.1 x.2 ω)
    (V := fun i _ ω ↦ V i ω) (.of_forall fun i ↦ by
      rw [Real.rpow_two, sq]
      exact_mod_cast (Fintype.card_prod _ _).le) h hε).mono fun _ _ hω a b ↦ hω (a, b)

/-- Sums over index sets of polynomial cardinality. -/
@[blueprint "lem:stoch-dominated-sum"
  (title := /-- Sums over families of polynomial size -/)
  (statement := /-- Let $|K_i|\le N_i^C$ for all indices of large size, and let $U_{i,k}\prec V_{i,k}$ uniformly in $(i,k)$. Then $\sum_{k\in K_i}U_{i,k}\prec\sum_{k\in K_i}V_{i,k}$. -/)
  (proof := /-- Sum the inequalities of \cref{lem:stoch-dominated-forall}. -/)
  (latexEnv := "lemma")]
theorem sum (hκ : ∀ᶠ i in comap size atTop, (Fintype.card (κ i) : ℝ) ≤ (size i : ℝ) ^ C)
    (h : StochDominated (fun q : Σ i, κ i ↦ P q.1) (fun q ↦ size q.1) (fun q ↦ U q.1 q.2)
      fun q ↦ V q.1 q.2) :
    StochDominated P size (fun i ω ↦ ∑ k, U i k ω) fun i ω ↦ ∑ k, V i k ω :=
  fun _ hε ↦ (forall_le hκ h hε).mono fun _ _ hω ↦
    (Finset.sum_le_sum fun k _ ↦ hω k).trans_eq (Finset.mul_sum _ _ _).symm

/-- Maxima over index sets of polynomial cardinality. The supremum over an empty set is `0`. -/
@[blueprint "lem:stoch-dominated-iSup"
  (title := /-- Maxima over families of polynomial size -/)
  (statement := /-- Let $|K_i|\le N_i^C$ for all indices of large size, and let $U_{i,k}\prec Y_i$ uniformly in $(i,k)$, with $Y\ge0$. Then $\max_{k\in K_i}U_{i,k}\prec Y_i$, the maximum over the empty set being $0$. -/)
  (proof := /-- \cref{lem:stoch-dominated-forall}. -/)
  (latexEnv := "lemma")]
theorem iSup (hκ : ∀ᶠ i in comap size atTop, (Fintype.card (κ i) : ℝ) ≤ (size i : ℝ) ^ C)
    (hY : ∀ i ω, 0 ≤ Y i ω)
    (h : StochDominated (fun q : Σ i, κ i ↦ P q.1) (fun q ↦ size q.1) (fun q ↦ U q.1 q.2)
      fun q ↦ Y q.1) :
    StochDominated P size (fun i ω ↦ ⨆ k, U i k ω) Y :=
  fun _ hε ↦ (forall_le (V := fun i _ ↦ Y i) hκ h hε).mono fun i ω hω ↦
    Real.iSup_le hω (mul_nonneg (by positivity) (hY i ω))

end StochDominated

-- leanbrowse: supporting = exponential tails give overwhelming probability
/-- Events whose complements have probability at most `exp (-N ^ δ)` for large `N` hold with
overwhelming probability. -/
@[blueprint "lem:overwhelming-of-exponential"
  (title := /-- Exponential tails and overwhelming probability -/)
  (statement := /-- Let $\delta>0$ and let $(A_i)$ be events with $\mathbb P_i(A_i^c)\le e^{-N_i^\delta}$ for all $i$ with $N_i$ large enough. Then $A_i$ holds with overwhelming probability, \cref{def:overwhelming}. -/)
  (proof := /-- $D\log N\le N^\delta$ for large $N$, so $e^{-N^\delta}\le N^{-D}$. -/)
  (latexEnv := "lemma")]
theorem OverwhelminglyLikely.of_measureReal_le_exp {I : Type*} {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)]
    {size : I → ℕ} {A : ∀ i, Set (Ω i)} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ i in comap size atTop, (P i).real (A i)ᶜ ≤ Real.exp (-(size i : ℝ) ^ δ)) :
    OverwhelminglyLikely P size A := by
  rw [overwhelminglyLikely_iff_eventually]
  intro D hD
  have hlog : ∀ᶠ x : ℝ in atTop, D * Real.log x ≤ x ^ δ := by
    have h0 := (isLittleO_log_rpow_atTop hδ).bound (inv_pos.2 hD)
    filter_upwards [h0, eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    calc D * Real.log x ≤ D * (D⁻¹ * x ^ δ) := by gcongr
      _ = x ^ δ := by field_simp
  have hsize := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (tendsto_comap (f := size) (x := atTop))
  filter_upwards [h, hsize.eventually hlog,
    hsize.eventually (eventually_gt_atTop 0)] with i hi h1 h2
  simp only [Function.comp_apply] at h1 h2
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P i) _)]
  refine ENNReal.ofReal_le_ofReal (hi.trans ?_)
  rw [Real.rpow_def_of_pos h2 (-D)]
  exact Real.exp_le_exp.2 (by linarith)

end ProbabilityTheory

end

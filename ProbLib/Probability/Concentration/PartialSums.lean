/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Architect
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.OptionalStopping
import ProbLib.Analysis.LpNormBound
import ProbLib.Probability.Concentration.LinearMoment

/-!
# A maximal inequality for partial sums

The maximum of the absolute partial sums of independent centered increments has a tail
bound in terms of the final moment. We condition the total sum on the revealed increments
and apply Doob's inequality to the resulting martingale. For a block of independent
increments with a common even moment bound, centering and a bound on the prefix means
give a tail estimate in terms of the block length.

## Tags

martingale, Doob inequality, independent increments
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

/-! ### Martingales -/

/-- **Doob's maximal inequality** with a terminal moment of a Banach space martingale. -/
@[blueprint "lem:tw-doob"
  (title := /-- $L^p$ martingales on finite measures, integer $p\ge1$, $u>0$ -/)
  (statement := /-- $u^p\mu(\max_{k\le n}\|S_k\|\ge u)\le\int\|S_n\|^p$. -/)
  (proof := /-- Apply conditional Jensen, then Doob's inequality to the norm power. -/)
  (latexEnv := "lemma")]
private theorem MeasureTheory.Martingale.measureReal_max_norm_le {Ω : Type*} {E : Type*}
    [m : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ m} {S : ℕ → Ω → E}
    (hS : Martingale S ℱ P) {p : ℕ} (hp : 1 ≤ p) (hLp : ∀ k, MemLp (S k) p P)
    {u : ℝ} (hu : 0 < u) (n : ℕ) :
    u ^ p * P.real {ω | ∃ k ≤ n, u ≤ ‖S k ω‖} ≤ ∫ ω, ‖S n ω‖ ^ p ∂P := by
  let F (k : ℕ) (ω : Ω) := ‖S k ω‖ ^ p
  have hi (k) : Integrable (F k) P := (hLp k).integrable_norm_pow (by omega)
  have hsub : Submartingale F ℱ P := by
    refine ⟨fun k ↦
      ((hS.stronglyMeasurable k).norm.measurable.pow_const p).stronglyMeasurable, ?_, hi⟩
    intro i j hij
    have hj := Integrable.norm_condExp_rpow_le (m := ℱ i) (μ := P) (f := S j)
      (p := (p : ℝ)) (by exact_mod_cast hp) (by simpa [F] using hi j)
    simp only [Real.rpow_natCast] at hj
    filter_upwards [hj, hS.condExp_ae_eq hij] with ω hω he
    simpa only [he, F] using hω
  have hn : 0 ≤ F := fun k ω ↦ pow_nonneg (norm_nonneg _) _
  let ε : ℝ≥0 := ⟨u ^ p, by positivity⟩
  have hd := maximal_ineq hsub hn (ε := ε) n
  have hprob : (ε : ℝ≥0∞) * P {ω | ∃ k ≤ n, u ≤ ‖S k ω‖} ≤
      ENNReal.ofReal (∫ ω, F n ω ∂P) := by
    refine le_trans (mul_le_mul_right (measure_mono ?_) _) (hd.trans (ENNReal.ofReal_le_ofReal
      (setIntegral_le_integral (hi n) (Filter.Eventually.of_forall (hn n)))))
    rintro ω ⟨k, hk, hω⟩
    exact (pow_le_pow_left₀ hu.le hω p).trans
      (Finset.le_sup' (fun l ↦ F l ω) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, Measure.real, ε,
    ENNReal.toReal_ofReal (integral_nonneg (hn n)), F] using!
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob

namespace ProbabilityTheory

/-! ### Independent increments -/

/-- Revealing the increments in order makes the partial sums a martingale. -/
@[blueprint "lem:tw-partial-martingale"
  (title := /-- Independent centered integrable real increments -/)
  (statement := /-- Their partial sums, stopped at the last increment, form a martingale. -/)
  (proof := /-- Condition the total sum on the past. Each future term has conditional mean zero. -/)
  (latexEnv := "lemma")]
private theorem iIndepFun.exists_martingale_partialSum {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ} (hi : iIndepFun X P)
    (hm : ∀ i, Measurable (X i)) (hc : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hint : ∀ i, Integrable (X i) P) :
    ∃ ℱ : Filtration ℕ m, Martingale
      (fun k ω ↦ ∑ i : Fin n, if i.val < k then X i ω else 0) ℱ P := by
  have := hi.isProbabilityMeasure
  let M (i) := MeasurableSpace.comap (X i) inferInstance
  let ℱ : Filtration ℕ m :=
    ⟨fun k ↦ ⨆ i : Fin n, ⨆ (_ : i.val < k), M i,
      fun _ _ h ↦ iSup₂_mono' fun i hi ↦ ⟨i, lt_of_lt_of_le hi h, le_rfl⟩,
      fun _ ↦ iSup₂_le fun i _ ↦ (hm i).comap_le⟩
  have past (k) (i : Fin n) (h : i.val < k) : StronglyMeasurable[ℱ k] (X i) :=
    (comap_measurable (X i)).stronglyMeasurable.mono (le_iSup₂_of_le i h le_rfl)
  refine ⟨ℱ, (martingale_condExp (∑ i, X i) ℱ P).congr ?_ ?_⟩
  · intro k
    simp_rw [← Finset.sum_filter]
    exact Finset.stronglyMeasurable_fun_sum _ fun i h ↦ past k i (Finset.mem_filter.mp h).2
  intro k
  have term (i : Fin n) : P[X i | ℱ k] =ᵐ[P] fun ω ↦ if i.val < k then X i ω else 0 := by
    by_cases h : i.val < k
    · simp only [ite_eq_left h, condExp_of_stronglyMeasurable (ℱ.le k) (past k i h) (hint i)]
      rfl
    have hind : Indep (M i) (ℱ k) P := by
      have hd : Disjoint ({i} : Set (Fin n)) {j | j.val < k} := by simpa using h
      have H := indep_iSup_of_disjoint (fun j ↦ (hm j).comap_le) hi hd
      rwa [iSup_singleton] at H
    simpa only [ite_eq_right h, hc] using condExp_indep_eq (hm i).comap_le (ℱ.le k)
      (comap_measurable (X i)).stronglyMeasurable hind
  filter_upwards [condExp_finsetSum (s := Finset.univ) (fun i _ ↦ hint i) (ℱ k),
    ae_all_iff.mpr term] with ω hω ht
  rw [hω, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ ht i

/-- The maximal moment estimate for independent centered real increments. -/
@[blueprint "lem:tw-maximal"
  (title := /-- Independent centered real $L^p$ increments, integer $p\ge1$ -/)
  (statement := /-- For $u>0$, $u^pP(\max_{k\le n}|S_k|\ge u)\le E|S_n|^p$. -/)
  (proof := /-- Apply \cref{lem:tw-doob} to \cref{lem:tw-partial-martingale}. -/)
  (latexEnv := "lemma")]
theorem iIndepFun.measureReal_max_partialSum_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ} (hi : iIndepFun X P)
    (hm : ∀ i, Measurable (X i)) (hc : ∀ i, ∫ ω, X i ω ∂P = 0)
    {p : ℕ} (hp : 1 ≤ p) (hLp : ∀ i, MemLp (X i) p P)
    {u : ℝ} (hu : 0 < u) :
    u ^ p * P.real {ω | ∃ k ≤ n, u ≤ |∑ i : Fin n, if i.val < k then X i ω else 0|} ≤
      ∫ ω, |∑ i, X i ω| ^ p ∂P := by
  have := hi.isProbabilityMeasure
  obtain ⟨ℱ, hS⟩ := hi.exists_martingale_partialSum hm hc
    (fun i ↦ (hLp i).integrable (by exact_mod_cast hp))
  have hmem (k : ℕ) : MemLp (fun ω ↦ ∑ i, if i.val < k then X i ω else 0) p P := by
    simp_rw [← Finset.sum_filter]
    exact memLp_finsetSum _ (fun i _ ↦ hLp i)
  simpa [Real.norm_eq_abs] using hS.measureReal_max_norm_le hp hmem hu n

open Finset

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N n a k p : ℕ} {X : ℕ → Ω → ℝ}

/-! ### A maximal estimate at even orders -/

/-- Sum through the first `k` sites. The empty prefix is zero. -/
@[expose, blueprint "def:tw-prefix"
  (title := /-- Prefix sum -/)
  (statement := /-- Write $S_X(k)=\sum_{i<k}X_i$. -/)]
def prefixSum (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ := ∑ i ∈ range k, X i ω

/-- A cutoff in a sum over finite indices gives a prefix. -/
-- leanbrowse: supporting = prefix indexing
@[blueprint "lem:tw-cutoff"
  (title := /-- Cutting off a finite sum -/)
  (statement := /-- For $k\le n$, summing $f(i)1_{i<k}$ over $i<n$ gives $\sum_{i<k}f(i)$. -/)
  (proof := /-- Filter the range by $i<k$. -/)
  (latexEnv := "lemma")]
lemma sum_cutoff (f : ℕ → ℝ) (hk : k ≤ n) :
    (∑ i : Fin n, if i.val < k then f i.val else 0) = ∑ i ∈ range k, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < k then f i else 0), ← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  omega

omit [IsProbabilityMeasure P] in
/-- The maximal estimate for centered variables on one finite interval. -/
@[blueprint "lem:tw-centered-max"
  (title := /-- Centered maximum -/)
  (statement := /-- For independent measurable centered $Y_i$ of $L^{2p}$ norm at most $C\ge0$ and integer $p\ge1$, $v^{2p}$ times the probability that a prefix of $n$ terms reaches absolute value $v>0$ is at most $(4^p\sqrt n C)^{2p}$. -/)
  (proof := /-- Apply \cref{lem:tw-maximal} and bound the terminal moment by \cref{thm:linear-moment,lem:moment-norm}. -/)
  (latexEnv := "lemma")]
private lemma centered_max {Y : Fin n → Ω → ℝ} (hp : 0 < p) (hi : iIndepFun Y P)
    (hm : ∀ i, Measurable (Y i)) (hc : ∀ i, ∫ ω, Y i ω ∂P = 0)
    {C v : ℝ} (hC : 0 ≤ C) (hv : 0 < v)
    (hY : ∀ i, MemLp (Y i) ↑(2 * p) P ∧ lpNorm (Y i) ↑(2 * p) P ≤ C) :
    v ^ (2 * p) * P.real {ω | ∃ k ≤ n,
      v ≤ |∑ i : Fin n, if i.val < k then Y i ω else 0|} ≤
      (4 ^ p * (√(n : ℝ) * C)) ^ (2 * p) := by
  have hL (i) := (hY i).1
  refine (hi.measureReal_max_partialSum_le hm hc (by omega) hL hv).trans ?_
  have hsum : MemLp (fun ω ↦ ∑ i, Y i ω) ↑(2 * p) P :=
    memLp_finsetSum _ fun i _ ↦ hL i
  simp only [← Real.norm_eq_abs]
  rw [← lpNorm_natCast_pow (by omega) hsum]
  refine pow_le_pow_left₀ lpNorm_nonneg ?_ _
  have he (i) : eLpNorm (Y i) ↑(2 * p) P ≤ ENNReal.ofReal C := by
    rw [← ofReal_lpNorm (hL i)]
    exact ENNReal.ofReal_le_ofReal (hY i).2
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_lpNorm hsum]
  simpa [Real.sqrt_mul, Real.sqrt_sq hC] using
    hi.eLpNorm_sum_mul_le hc he (fun _ ↦ 1) univ

/-- The maximal inequality controls every prefix on a block of length at most R. -/
-- leanbrowse: supporting = maximal estimate on one interval
@[blueprint "lem:tw-block-max"
  (title := /-- One block -/)
  (statement := /-- For independent measurable $X_i$ on $N$ sites, take $a+n\le N$, $h,u>0$, $nh\le R$. If the block has $L^{2p}$ norms at most $C\ge0$ for an integer $p\ge1$, and every prefix mean scaled by $\sqrt h$ has absolute value at most $M$, the probability that any $\sqrt h\lvert S_X(k)-S_X(a)\rvert$ from \cref{def:tw-prefix} for $a\le k\le a+n$ reaches $u+M$ is at most $(2\cdot4^p\sqrt R C/u)^{2p}$. -/)
  (proof := /-- Restrict to the block, subtract the means and apply \cref{lem:lp-centring,lem:tw-centered-max,lem:tw-cutoff}. -/)
  (latexEnv := "lemma")]
lemma iIndepFun.measureReal_max_block_le (hp : 0 < p) (hi : iIndepFun (fun i : Fin N ↦ X i.val) P)
    (hm : ∀ i < N, Measurable (X i)) (han : a + n ≤ N)
    {h R C u M : ℝ} (hh : 0 < h) (hn : n * h ≤ R) (hC : 0 ≤ C) (hu : 0 < u)
    (hX : ∀ i < n, MemLp (X (a + i)) ↑(2 * p) P ∧ lpNorm (X (a + i)) ↑(2 * p) P ≤ C)
    (hb : ∀ l ≤ n, √h * |∑ i ∈ range l, ∫ ω, X (a + i) ω ∂P| ≤ M) :
    P.real {ω | ∃ k ∈ Set.Icc a (a + n),
      u + M ≤ √h * |prefixSum X k ω - prefixSum X a ω|} ≤
        (2 * 4 ^ p * √R * C / u) ^ (2 * p) := by
  let m (i : ℕ) := ∫ ω, X (a + i) ω ∂P
  let Y (i : Fin n) (ω : Ω) := X (a + i.val) ω - m i.val
  have hp' : 1 ≤ (↑(2 * p) : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ 2 * p by omega)
  have hi' : iIndepFun Y P := by
    let g (i : Fin n) : Fin N := ⟨a + i.val, by omega⟩
    have hg : Function.Injective g := fun i j e ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
    exact (hi.precomp hg).comp (fun i x ↦ x - m i.val) fun _ ↦ by fun_prop
  have hm' (i : Fin n) : Measurable (Y i) := (hm _ (by omega)).sub measurable_const
  have hc (i : Fin n) : ∫ ω, Y i ω ∂P = 0 := by
    dsimp [Y, m]
    rw [integral_sub ((hX _ i.isLt).1.integrable hp') (integrable_const _)]
    simp
  have hY (i : Fin n) : MemLp (Y i) ↑(2 * p) P ∧ lpNorm (Y i) ↑(2 * p) P ≤ 2 * C := by
    obtain ⟨hL, hbound⟩ := hX _ i.isLt
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hL.eLpNorm_ne_top)
      (eLpNorm_sub_integral_le hp' hL.aestronglyMeasurable)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, toReal_eLpNorm] at h
    exact ⟨hL.sub (memLp_const _), h.trans (by gcongr)⟩
  have hv : 0 < u / √h := by positivity
  have hmax := centered_max hp hi' hm' hc (by positivity) hv hY
  rw [div_pow, le_div_iff₀' (by positivity)]
  have hR := Real.sqrt_le_sqrt hn
  rw [Real.sqrt_mul (by positivity)] at hR
  calc
    _ ≤ (√h) ^ (2 * p) * ((u / √h) ^ (2 * p) * P.real {ω | ∃ l ≤ n,
        u / √h ≤ |∑ i : Fin n, if i.val < l then Y i ω else 0|}) := by
      rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (by positivity)]
      refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)
      rintro ω ⟨k, ⟨hak, hkn⟩, hk⟩
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hak
      have hl : l ≤ n := by omega
      refine ⟨l, hl, ?_⟩
      rw [div_le_iff₀' (by positivity), sum_cutoff (fun i ↦ X (a + i) ω - m i) hl, sum_sub_distrib]
      simp only [prefixSum, sum_range_add, add_sub_cancel_left] at hk
      have ht := abs_sub_abs_le_abs_sub (∑ i ∈ range l, X (a + i) ω) (∑ i ∈ range l, m i)
      have ht' := mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg h)
      have hb' := hb l hl
      dsimp [m] at ht' ⊢
      linarith
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hmax (by positivity)).trans ?_
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      convert mul_le_mul_of_nonneg_right hR (show 0 ≤ 2 * 4 ^ p * C by positivity) using 1 <;> ring

end ProbabilityTheory

end

end

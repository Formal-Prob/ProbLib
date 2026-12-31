/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.RandomMatrix.LocalLaw.IsotropicGoodEvent
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.Analysis.LpNormBound
import ProbLib.LinearAlgebra.Resolvent.Form
import ProbLib.Probability.MomentInequality
import ProbLib.RandomMatrix.LocalLaw.IsotropicDerivative
import ProbLib.RandomMatrix.LocalLaw.IsotropicMoment

/-!
# The moment bound of the isotropic local law for one matrix

## Main statements

* `RandomMatrix.exists_forall_eLpNorm_isotropic_le`: bounds for finitely many forms of the Green
  function with high probability give a bound for the moments of `⟨w, (G - diag m) v⟩`. The constant
  is chosen before the matrix, its dimension and the directions.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017]

## Tags

random matrix, isotropic local law, Green function
-/

public section

open Finset Matrix MeasureTheory

universe u v

namespace RandomMatrix

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω}
  {H : Ω → Matrix n n ℂ} {z : ℂ} {C K : ℝ} {μ : ℕ → ℝ}

omit [Fintype n] [DecidableEq n] in
/-- A moment of an entry, restricted to a small event. -/
@[blueprint "lem:iso-moment-small-event"
  (title := /-- A moment on a small event -/)
  (statement := /-- Let $S$ be an event, $a\ge1$, and let $f$ be measurable with $|f|^{2j}$ integrable and $\mathbb E|f|^{2j}\le a$. Then $|f|^j$ is integrable and $\mathbb E\mathbf 1_S|f|^j\le a\,\mathbb P(S)^{1/2}$. -/)
  (proof := /-- Cauchy--Schwarz, \cref{lem:cauchy-schwarz-moments}. -/)
  (latexEnv := "lemma")]
private theorem integral_indicator_norm_pow_le [IsProbabilityMeasure P] {S : Set Ω}
    (hS : MeasurableSet S) {f : Ω → ℂ} (hf : Measurable f) {j : ℕ} {a : ℝ} (ha : 1 ≤ a)
    (hi : Integrable (fun ω ↦ ‖f ω‖ ^ (2 * j)) P) (h : ∫ ω, ‖f ω‖ ^ (2 * j) ∂P ≤ a) :
    Integrable (fun ω ↦ ‖f ω‖ ^ j) P ∧
      ∫ ω, S.indicator (fun ω ↦ ‖f ω‖ ^ j) ω ∂P ≤ a * √(P.real S) := by
  have hm : MemLp (fun ω ↦ ((‖f ω‖ ^ j : ℝ) : ℂ)) 2 P := by
    refine (memLp_two_iff_integrable_sq_norm ?_).2 (hi.congr (.of_forall fun ω ↦ ?_))
    · exact (Complex.measurable_ofReal.comp (hf.norm.pow_const j)).aestronglyMeasurable
    · simp only [Complex.norm_real, norm_pow, norm_norm]
      rw [← pow_mul, mul_comm]
  have h1 : MemLp (S.indicator fun _ ↦ (1 : ℂ)) 2 P :=
    memLp_indicator_const 2 hS.nullMeasurableSet 1 (.inr (by simp))
  have h2 := norm_integral_mul_le_of_integral_sq_le (zero_le_one.trans ha)
    (Real.sqrt_nonneg (P.real S)) hm h1 (by
      refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans_le
        (h.trans (le_self_pow₀ ha two_ne_zero))
      simp only [Complex.norm_real, norm_pow, norm_norm]
      rw [← pow_mul, mul_comm]) (by
      rw [Real.sq_sqrt measureReal_nonneg, ← integral_indicator_one hS]
      refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).le
      by_cases hω : ω ∈ S <;> simp [hω])
  refine ⟨?_, ?_⟩
  · have := (hm.integrable one_le_two).norm
    simpa using this
  · have e : (fun ω ↦ ((‖f ω‖ ^ j : ℝ) : ℂ) * S.indicator (fun _ ↦ (1 : ℂ)) ω) =
        fun ω ↦ ((S.indicator (fun ω ↦ ‖f ω‖ ^ j) ω : ℝ) : ℂ) := by
      funext ω
      by_cases hω : ω ∈ S <;> simp [hω]
    rw [e, integral_complex_ofReal, Complex.norm_real] at h2
    exact (le_abs_self _).trans h2

omit [DecidableEq n] in
/-- The weight in the error of the integration by parts, restricted to a small event. -/
@[blueprint "lem:iso-weight-small-event"
  (title := /-- The weights on a small event -/)
  (statement := /-- Let $H$ be as in \cref{def:wigner-type} with a flat variance matrix, \cref{def:flat}, and moment bounds $\mu$, \cref{def:relative-moment-bounds}. Then $|h_{ac}|^3+2s_{ac}|h_{ac}|$ is integrable, and its expectation on an event $S$ is at most $(1+2C)(|\mu_6|C^3+|\mu_2|C+1)\mathbb P(S)^{1/2}$. -/)
  (proof := /-- Apply \cref{lem:iso-moment-small-event} with $j=3$ and $j=1$. -/)
  (latexEnv := "lemma")]
private theorem integral_indicator_weight_le [Nonempty n] (h : IsWignerType H P)
    (hC : IsFlat (varianceMatrix H P) C) (hμ : HasRelativeMomentBounds H P μ) {S : Set Ω}
    (hS : MeasurableSet S) (a c : n) :
    Integrable (fun ω ↦ ‖H ω a c‖ ^ 3 + 2 * varianceMatrix H P a c * ‖H ω a c‖) P ∧
      ∫ ω, S.indicator (fun ω ↦ ‖H ω a c‖ ^ 3 + 2 * varianceMatrix H P a c * ‖H ω a c‖) ω ∂P ≤
        (1 + 2 * C) * (|μ 6| * C ^ 3 + |μ 2| * C + 1) * √(P.real S) := by
  have := h.isProbabilityMeasure
  have hC0 : 0 ≤ C := hC.nonneg a
  have hs0 : 0 ≤ varianceMatrix H P a c := varianceMatrix_nonneg _ _ _ _
  have hsC : varianceMatrix H P a c ≤ C := (hC a c).trans
    (div_le_self hC0 (by exact_mod_cast Fintype.card_pos))
  have hm (j : ℕ) : ∫ ω, ‖H ω a c‖ ^ (2 * j) ∂P ≤ |μ (2 * j)| * C ^ j := by
    refine (hμ (2 * j) a c).2.trans ?_
    rw [pow_mul, Real.sq_sqrt hs0]
    have := le_abs_self (μ (2 * j))
    gcongr
  have p1 : 0 ≤ |μ 6| * C ^ 3 := by positivity
  have p2 : 0 ≤ |μ 2| * C := by positivity
  obtain ⟨i3, b3⟩ := integral_indicator_norm_pow_le hS (h.measurable a c) (j := 3)
    (a := |μ 6| * C ^ 3 + |μ 2| * C + 1) (by linarith) (hμ 6 a c).1 ((hm 3).trans (by linarith))
  obtain ⟨i1, b1⟩ := integral_indicator_norm_pow_le hS (h.measurable a c) (j := 1)
    (a := |μ 6| * C ^ 3 + |μ 2| * C + 1) (by linarith) (hμ 2 a c).1
    ((hm 1).trans (by rw [pow_one]; linarith))
  simp only [pow_one] at i1 b1
  have i1' := i1.const_mul (2 * varianceMatrix H P a c)
  refine ⟨i3.add i1', ?_⟩
  have e : S.indicator (fun ω ↦ ‖H ω a c‖ ^ 3 + 2 * varianceMatrix H P a c * ‖H ω a c‖) =
      fun ω ↦ S.indicator (fun ω ↦ ‖H ω a c‖ ^ 3) ω +
        2 * varianceMatrix H P a c * S.indicator (fun ω ↦ ‖H ω a c‖) ω := by
    funext ω
    by_cases hω : ω ∈ S <;> simp [hω]
  rw [e, integral_add (i3.indicator hS) ((i1.indicator hS).const_mul _), integral_const_mul]
  have hA : 0 ≤ (|μ 6| * C ^ 3 + |μ 2| * C + 1) * √(P.real S) := by positivity
  calc _ ≤ (|μ 6| * C ^ 3 + |μ 2| * C + 1) * √(P.real S) +
        2 * C * ((|μ 6| * C ^ 3 + |μ 2| * C + 1) * √(P.real S)) := by
        refine add_le_add b3 ((mul_le_mul_of_nonneg_left b1 (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith) hA))
    _ = _ := by ring

/-! ### The moment bound for one matrix -/

omit [DecidableEq n] in
@[blueprint "lem:iso-unit-entry"
  (title := /-- Entries of a vector of norm at most one -/)
  (statement := /-- If $\sum_a|w_a|^2\le1$, then $|w_a|\le1$ for every $a$. -/)
  (proof := /-- One term is at most the sum. -/)
  (latexEnv := "lemma")]
private theorem norm_le_one_of_sum_sq_le {w : n → ℂ} (hw : ∑ a, ‖w a‖ ^ 2 ≤ 1) (a : n) :
    ‖w a‖ ≤ 1 := by
  have h := (single_le_sum (f := fun a ↦ ‖w a‖ ^ 2) (fun a _ ↦ sq_nonneg _) (mem_univ a)).trans hw
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h

/-- The pseudovariances, with `0` on the diagonal. -/
@[blueprint "def:iso-pseudovariance"
  (title := /-- Pseudovariances off the diagonal -/)
  (statement := /-- For a random matrix $H$ let $\tau_{ac}=\mathbb Eh_{ac}^2$ for $a\ne c$ and $\tau_{aa}=0$. -/)]
private noncomputable def offPseudoVariance {n Ω : Type*} [DecidableEq n] [MeasurableSpace Ω]
    (H : Ω → Matrix n n ℂ) (P : Measure Ω) : Matrix n n ℂ :=
  Matrix.of fun a c ↦ if a = c then 0 else ∫ ω, H ω a c * H ω a c ∂P

/-- The constant on the complement of the good event. -/
@[blueprint "def:iso-bad-constant"
  (title := /-- The constant for the bad event -/)
  (statement := /-- Let $D_k^\prime(K,C,\mu)=KC(4k+4)\cdot8\cdot10^{2k+1}+K\cdot224(2k+1)^22^{2k+1}(1+2C)(|\mu_6|C^3+|\mu_2|C+1)$. -/)]
private noncomputable def badConst (K C : ℝ) (μ : ℕ → ℝ) (k : ℕ) : ℝ :=
  K * C * (4 * k + 4) * (8 * 10 ^ (2 * k + 1)) + K * (8 * (2 * k + 1) ^ 2 * 2 ^ (2 * k + 1) * 28) *
    ((1 + 2 * C) * (|μ 6| * C ^ 3 + |μ 2| * C + 1))

omit [Fintype n] in
@[blueprint "lem:iso-pseudovariance-bound"
  (title := /-- Pseudovariances are at most variances -/)
  (statement := /-- Let $\tau_{ac}=\mathbb Eh_{ac}^2$ for $a\ne c$ and $\tau_{aa}=0$. Then $|\tau_{ac}|\le s_{ac}$ with the variances $s$ of \cref{def:variance-matrix}. -/)
  (proof := /-- $|\mathbb Eh^2|\le\mathbb E|h|^2$. -/)
  (latexEnv := "lemma")]
private theorem norm_pseudoVariance_le (a c : n) :
    ‖(if a = c then 0 else ∫ ω, H ω a c * H ω a c ∂P : ℂ)‖ ≤ varianceMatrix H P a c := by
  split_ifs
  · rw [norm_zero]; exact varianceMatrix_nonneg _ _ _ _
  · refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact (norm_mul _ _).trans (sq _).symm

/-- The constants on the complement of the good event, as a multiple of a power of `L`. -/
@[blueprint "lem:iso-bad-constant-bound"
  (title := /-- The constants on the bad event -/)
  (statement := /-- Let $C,K\ge0$ and $L\ge1$. Then $KC(4k+4)\cdot8L^3(10L^3)^{2k+1}+K\cdot8(2k+1)^2(2L)^{2k+1}28L^3(1+2C)(|\mu_6|C^3+|\mu_2|C+1)\le D_k^\prime(K,C,\mu)L^{6k+6}$ with \cref{def:iso-bad-constant}. -/)
  (proof := /-- $L^3L^{3(2k+1)}=L^{6k+6}$ and $L^{2k+1}L^3\le L^{6k+6}$. -/)
  (latexEnv := "lemma")]
private theorem add_le_badConst_mul (hC0 : 0 ≤ C) (hK0 : 0 ≤ K) {L : ℝ} (hL : 1 ≤ L) {k : ℕ} :
    K * C * (4 * k + 4) * (8 * L ^ 3 * (10 * L ^ 3) ^ (2 * k + 1)) +
      K * (8 * (2 * k + 1) ^ 2 * (2 * L) ^ (2 * k + 1) * (28 * L ^ 3)) *
        ((1 + 2 * C) * (|μ 6| * C ^ 3 + |μ 2| * C + 1)) ≤ badConst K C μ k * L ^ (6 * k + 6) := by
  have hLp : L ^ (2 * k + 1) * L ^ 3 ≤ L ^ (6 * k + 6) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hL (by omega)
  have hLq : L ^ 3 * (L ^ 3) ^ (2 * k + 1) = L ^ (6 * k + 6) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  set A := (1 + 2 * C) * (|μ 6| * C ^ 3 + |μ 2| * C + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  have h8 := mul_le_mul_of_nonneg_left hLp
    (by positivity : 0 ≤ K * (8 * (2 * k + 1) ^ 2 * 2 ^ (2 * k + 1) * 28) * A)
  rw [badConst, ← hA, add_mul, ← hLq, mul_pow, mul_pow]
  rw [← hLq] at h8
  linarith

omit [DecidableEq n] in
/-- The expectations of the remainder and of the errors, split into a good and a bad event. -/
@[blueprint "lem:iso-good-bad-split"
  (title := /-- Good and bad event -/)
  (statement := /-- Let $H$ be as in \cref{def:wigner-type}, $|m_a|\le K$, $\|w\|\le1$, $L\ge1$, and let $\mathcal B$ be an event on which the weights $\omega_{ac}=|h_{ac}|^3+2s_{ac}|h_{ac}|$ satisfy $\mathbb E\mathbf 1_{\mathcal B}\omega_{ac}\le(1+2C)(|\mu_6|C^3+|\mu_2|C+1)\mathbb P(\mathcal B)^{1/2}$. Let $F$, $G\ge0$ and $\omega_{ac}M_{ac}$ be integrable. Suppose that $|F|+\sum_{a,c}|w_a||m_a|\omega_{ac}M_{ac}\le G$ outside $\mathcal B$, and that on $\mathcal B$ $|F|\le KC(4k+4)\cdot8L^3(10L^3)^{2k+1}$ and $M_{ac}=8(2k+1)^2(2L)^{2k+1}28L^3$. Then $\mathbb E|F|+\sum_{a,c}|w_a||m_a|\mathbb E\omega_{ac}M_{ac}\le\mathbb EG+D_k^\prime(K,C,\mu)L^{6k+6}N^2\mathbb P(\mathcal B)^{1/2}$ with \cref{def:iso-bad-constant}. -/)
  (proof := /-- Integrate a pointwise bound that is valid on both events. The sum has $N^2$ terms, and $|w_a|\le1$, \cref{lem:iso-unit-entry}. Apply \cref{lem:iso-bad-constant-bound}. -/)
  (latexEnv := "lemma")]
private theorem integral_remainder_add_le [Nonempty n] (h : IsWignerType H P) (hC0 : 0 < C)
    {m w : n → ℂ} (hK0 : 0 < K) (hK : ∀ a, ‖m a‖ ≤ K) (hw : ∑ a, ‖w a‖ ^ 2 ≤ 1) {L : ℝ}
    (hL : 1 ≤ L) {k : ℕ} {cM : ℝ}
    (hcM : cM = 8 * (2 * k + 1) ^ 2 * (2 * L) ^ (2 * k + 1) * (28 * L ^ 3)) {ℬ : Set Ω}
    {M : n → n → Ω → ℝ} {F : Ω → ℂ} {G : Ω → ℝ}
    (hYi : ∀ a c, Integrable (fun ω ↦
      ‖H ω a c‖ ^ 3 + 2 * varianceMatrix H P a c * ‖H ω a c‖) P ∧
      ∫ ω, ℬ.indicator (fun ω ↦ ‖H ω a c‖ ^ 3 + 2 * varianceMatrix H P a c * ‖H ω a c‖) ω ∂P ≤
        (1 + 2 * C) * (|μ 6| * C ^ 3 + |μ 2| * C + 1) * √(P.real ℬ))
    (hMi : ∀ a c, Integrable (fun ω ↦
      (‖H ω a c‖ ^ 3 + 2 * varianceMatrix H P a c * ‖H ω a c‖) * M a c ω) P)
    (hF : Integrable F P) (hG : Integrable G P) (hℬ : MeasurableSet ℬ) (hG0 : ∀ ω, 0 ≤ G ω)
    (hgood : ∀ ω, ω ∉ ℬ → ‖F ω‖ + ∑ a, ∑ c, ‖w a‖ * ‖m a‖ *
      ((‖H ω a c‖ ^ 3 + 2 * varianceMatrix H P a c * ‖H ω a c‖) * M a c ω) ≤ G ω)
    (hbad : ∀ ω ∈ ℬ, ‖F ω‖ ≤ K * C * (4 * k + 4) * (8 * L ^ 3 * (10 * L ^ 3) ^ (2 * k + 1)))
    (hM : ∀ a c, ∀ ω ∈ ℬ, M a c ω = cM) :
    ∫ ω, ‖F ω‖ ∂P + ∑ a, ∑ c, ‖w a‖ * ‖m a‖ * ∫ ω,
        (‖H ω a c‖ ^ 3 + 2 * varianceMatrix H P a c * ‖H ω a c‖) * M a c ω ∂P ≤
      ∫ ω, G ω ∂P + badConst K C μ k * L ^ (6 * k + 6) *
        ((Fintype.card n : ℝ) ^ 2 * √(P.real ℬ)) := by
  have := h.isProbabilityMeasure
  set cF := K * C * (4 * k + 4) * (8 * L ^ 3 * (10 * L ^ 3) ^ (2 * k + 1)) with hcF
  have hcF0 : 0 ≤ cF := by positivity
  have hcM0 : 0 ≤ cM := by rw [hcM]; positivity
  set Y : n → n → Ω → ℝ := fun a c ω ↦
    ‖H ω a c‖ ^ 3 + 2 * varianceMatrix H P a c * ‖H ω a c‖ with hY
  have i1 (a c : n) : Integrable (fun ω ↦ ‖w a‖ * ‖m a‖ * (Y a c ω * M a c ω)) P :=
    (hMi a c).const_mul (‖w a‖ * ‖m a‖)
  have i2 (a c : n) : Integrable (fun ω ↦ ‖w a‖ * ‖m a‖ * (cM * ℬ.indicator (Y a c) ω)) P :=
    (((hYi a c).1.indicator hℬ).const_mul cM).const_mul (‖w a‖ * ‖m a‖)
  have i3 : Integrable (ℬ.indicator fun _ ↦ cF) P := (integrable_const cF).indicator hℬ
  have i1' := integrable_finsetSum univ fun a _ ↦ integrable_finsetSum univ fun c _ ↦ i1 a c
  have i2' := integrable_finsetSum univ fun a _ ↦ integrable_finsetSum univ fun c _ ↦ i2 a c
  have i4 : Integrable (fun ω ↦ G ω + ℬ.indicator (fun _ ↦ cF) ω) P := hG.add i3
  -- Use indicators so a single pointwise inequality covers both events.
  have hle : ∫ ω, (‖F ω‖ + ∑ a, ∑ c, ‖w a‖ * ‖m a‖ * (Y a c ω * M a c ω)) ∂P ≤
      ∫ ω, (G ω + ℬ.indicator (fun _ ↦ cF) ω +
        ∑ a, ∑ c, ‖w a‖ * ‖m a‖ * (cM * ℬ.indicator (Y a c) ω)) ∂P := by
    refine integral_mono (hF.norm.add i1') (i4.add i2') fun ω ↦ ?_
    by_cases hω : ω ∈ ℬ
    · simp only [Set.indicator_of_mem hω]
      refine add_le_add ((hbad ω hω).trans (le_add_of_nonneg_left (hG0 ω))) (le_of_eq ?_)
      refine sum_congr rfl fun a _ ↦ sum_congr rfl fun c _ ↦ ?_
      rw [hM a c ω hω, mul_comm cM]
    · simp only [Set.indicator_of_notMem hω, mul_zero, sum_const_zero, add_zero]
      exact hgood ω hω
  rw [integral_add hF.norm i1', integral_add i4 i2', integral_add hG i3,
    integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun c _ ↦ i1 a c,
    integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun c _ ↦ i2 a c,
    integral_indicator_const _ hℬ, smul_eq_mul, add_assoc] at hle
  simp only [integral_finsetSum _ fun c _ ↦ i1 _ c, integral_finsetSum _ fun c _ ↦ i2 _ c,
    integral_const_mul] at hle
  refine hle.trans (add_le_add_right ?_ _)
  -- The bad event costs at most a square root of its probability per pair.
  have hN : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  set p := P.real ℬ
  have hp : p ≤ √p := Real.le_sqrt_of_sq_le
    (by nlinarith [measureReal_nonneg (μ := P) (s := ℬ), measureReal_le_one (μ := P) (s := ℬ)])
  set A := (1 + 2 * C) * (|μ 6| * C ^ 3 + |μ 2| * C + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  have hsum : ∑ a, ∑ c, ‖w a‖ * ‖m a‖ * (cM * ∫ ω, ℬ.indicator (Y a c) ω ∂P) ≤
      (Fintype.card n : ℝ) ^ 2 * (K * (cM * (A * √p))) := by
    calc _ ≤ ∑ _a : n, ∑ _c : n, K * (cM * (A * √p)) := by
          refine sum_le_sum fun a _ ↦ sum_le_sum fun c _ ↦ ?_
          have h1 : ‖w a‖ * ‖m a‖ ≤ K := (mul_le_mul (norm_le_one_of_sum_sq_le hw a) (hK a)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul K)
          have hweight : ∫ ω, ℬ.indicator (Y a c) ω ∂P ≤ A * √p := (hYi a c).2
          calc _ ≤ ‖w a‖ * ‖m a‖ * (cM * (A * √p)) := by gcongr
            _ ≤ _ := by gcongr
      _ = _ := by
          simp only [sum_const, card_univ, nsmul_eq_mul]
          ring
  have hFs : p * cF ≤ (Fintype.card n : ℝ) ^ 2 * √p * cF :=
    mul_le_mul_of_nonneg_right (hp.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _)
      (one_le_pow₀ hN))) hcF0
  refine (add_le_add hFs hsum).trans ?_
  have h5 := add_le_badConst_mul (C := C) (μ := μ) (k := k) hC0.le hK0.le hL
  rw [← hcF, ← hcM, ← hA] at h5
  calc _ = (cF + K * cM * A) * ((Fintype.card n : ℝ) ^ 2 * √p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity)

@[blueprint "prop:iso-moment-good-set"
  (title := /-- The moment and a good event -/)
  (statement := /-- Let $H$ be as in \cref{def:wigner-type} with a flat variance matrix and moment bounds, \cref{def:flat,def:relative-moment-bounds}, $m_a(z+\sum_cs_{ac}m_c)=-1$, $|m_a|\le K\le L$, $\|w\|,\|v\|\le1$, $L\ge1$ and $0<(\operatorname{Im}z)^{-1}\le L$. Let $X,\psi,\Psi,\chi,t$ satisfy the conditions of \cref{prop:iso-good-bound} and $32tX^2\le\chi$, and let the bounds of \cref{def:iso-good-sample} hold on an event $\mathcal G$. For $Q=\langle w,(G-\operatorname{diag}m)v\rangle$ then $\mathbb E|Q|^{2k+2}\le D_k(K,C)(t\sqrt N)^3\mathbb E\chi(|Q|+\chi)^{2k+1}+D_k^\prime(K,C,\mu)L^{6k+6}N^2\mathbb P(\mathcal G^c)^{1/2}$ with \cref{def:iso-good-constant,def:iso-bad-constant}. -/)
  (proof := /-- Apply \cref{thm:iso-moment-expansion}, where $M_{ac}$ is the bound of \cref{prop:iso-second-derivative} on $\mathcal G$ and the constant of \cref{lem:iso-second-derivative-trivial} outside. This function is measurable, \cref{lem:iso-measurable-forms}, and bounded by \cref{lem:iso-deriv-bound-mono,lem:iso-remainder-trivial}. Conclude with \cref{lem:iso-good-bad-split,prop:iso-good-bound,lem:iso-weight-small-event,lem:diagonal-form-norm,lem:iso-pseudovariance-bound,lem:iso-form-power-integrable}. -/)
  (latexEnv := "proposition")]
private theorem integral_norm_pow_le_of_goodSet [Nonempty n] (h : IsWignerType H P)
    (hC0 : 0 < C) (hC : IsFlat (varianceMatrix H P) C) (hμ : HasRelativeMomentBounds H P μ)
    (hz : 0 < z.im) {m w v : n → ℂ}
    (hm : ∀ a, m a * (z + ∑ c, (varianceMatrix H P a c : ℂ) * m c) = -1) (hK0 : 0 < K)
    (hK : ∀ a, ‖m a‖ ≤ K) (hw : ∑ a, ‖w a‖ ^ 2 ≤ 1) (hv : ∑ a, ‖v a‖ ^ 2 ≤ 1) {L : ℝ}
    (hL : 1 ≤ L) (hzL : z.im⁻¹ ≤ L) (hKL : K ≤ L) (k : ℕ) {τ : Matrix n n ℂ}
    (hτ : ∀ a c, τ a c = if a = c then 0 else ∫ ω, H ω a c * H ω a c ∂P) {X ψ Ψ χ t : ℝ}
    (hX : 0 ≤ X) (hψ : 0 ≤ ψ) (htN : 1 ≤ t * √(Fintype.card n)) (htX : 8 * (t * X) ≤ 1)
    (hθψ : 4 * (t * X) ≤ ψ) (hχ0 : 0 < χ) (hχ : (1 + X) ^ 2 * ψ ≤ χ) (hχ' : X * Ψ ≤ χ)
    (hχt : 32 * (t * X ^ 2) ≤ χ) {𝒢 : Set Ω} (h𝒢 : MeasurableSet 𝒢)
    (hg : ∀ ω ∈ 𝒢, IsIsotropicSample (H ω) z (varianceMatrix H P) τ m w v (K * C) X ψ Ψ t) :
    ∫ ω, ‖star w ⬝ᵥ greenFunction (H ω) z *ᵥ v - star w ⬝ᵥ diagonal m *ᵥ v‖ ^ (2 * k + 2) ∂P ≤
      ∫ ω, isotropicConst K C k * ((t * √(Fintype.card n)) ^ 3 * (χ *
        (‖star w ⬝ᵥ greenFunction (H ω) z *ᵥ v - star w ⬝ᵥ diagonal m *ᵥ v‖ + χ) ^
        (2 * k + 1))) ∂P +
      badConst K C μ k * L ^ (6 * k + 6) * ((Fintype.card n : ℝ) ^ 2 * √(P.real 𝒢ᶜ)) := by
  classical
  have := h.isProbabilityMeasure
  have hL0 : 0 < L := by linarith
  have ht : 0 < t := pos_of_mul_pos_left (zero_lt_one.trans_le htN) (Real.sqrt_nonneg _)
  have hs0 := varianceMatrix_nonneg H P
  have hτC (a c : n) : ‖τ a c‖ ≤ C / Fintype.card n := by
    rw [hτ]; exact (norm_pseudoVariance_le a c).trans (hC a c)
  set q := star w ⬝ᵥ diagonal m *ᵥ v with hq
  have hqL : ‖q‖ ≤ L := (norm_dotProduct_diagonal_le hK0.le hK hw hv).trans hKL
  have hcr (ω : Ω) := norm_isotropicRemainder_le_of_im (h.isHermitian ω) hz k hC0 hK0 hs0 hC hτC hK
    hw hv hL hzL hKL hqL
  -- Use the sharp derivative bound on the good event and the uniform bound elsewhere.
  set φ : n → Ω → ℝ := fun a ω ↦
    ‖(greenFunction (H ω) z *ᵥ v) a‖ + ‖(star w ᵥ* greenFunction (H ω) z) a‖ with hφ
  set R : Ω → ℝ := fun ω ↦ ‖star w ⬝ᵥ greenFunction (H ω) z *ᵥ v - q‖ + χ with hR
  set cM := 8 * (2 * k + 1) ^ 2 * (2 * L) ^ (2 * k + 1) * (28 * L ^ 3) with hcM
  let M : n → n → Ω → ℝ := fun a c ω ↦ if ω ∈ 𝒢 then
    8192 * isotropicDerivBound k X (4 * (t * X)) (R ω) (φ a ω) (φ c ω) else cM
  have hM (a c : n) (ω : Ω) (u : ℂ) (hu : ‖u‖ ≤ ‖H ω a c‖) : ‖iteratedFDeriv ℝ 2
      (fun u ↦ isotropicTestFun z w v q k c (H ω + hermitianSingle a c u)) u‖ ≤ M a c ω := by
    unfold M
    split_ifs with hω
    · exact norm_iteratedFDeriv_isotropic_le (h.isHermitian ω) hz.ne' (hg ω hω).entry htX w v q
        (hg ω hω).row (by positivity) (add_le_add_right hχt _) k a c (hu.trans ((hg ω hω).size a c))
    · exact norm_iteratedFDeriv_isotropic_le_of_im (h.isHermitian ω) hz.ne' hL
        (by rwa [abs_of_pos hz]) hw hv hqL k a c u
  -- Integrability only needs a uniform bound, even on the good event.
  obtain ⟨-, m1, m2, m3⟩ := measurable_form h z w v
  have hYi (a c : n) := integral_indicator_weight_le h hC hμ h𝒢.compl a c
  have hMi (a c : n) : Integrable (fun ω ↦
      (‖H ω a c‖ ^ 3 + 2 * varianceMatrix H P a c * ‖H ω a c‖) * M a c ω) P := by
    have hMm : Measurable (M a c) := by
      refine Measurable.ite h𝒢 ?_ measurable_const
      have hφm (i : n) : Measurable (φ i) := (m1 i).norm.add (m2 i).norm
      have hRm : Measurable R := (m3.sub_const q).norm.add_const χ
      unfold isotropicDerivBound
      fun_prop
    refine (hYi a c).1.mul_bdd (c := max (8192 * (isotropicDerivBound k X (4 * (t * X))
      (2 * L + χ) (2 * L) (2 * L) * (1 + (2 * L + χ) / χ) ^ 2)) cM) hMm.aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg ((norm_nonneg _).trans (hM a c ω 0 (by simp)))]
    unfold M
    split
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (le_max_left _ _)
      exact isotropicDerivBound_le hX (by positivity) hχ0
        (le_add_of_nonneg_left (norm_nonneg _)) (add_le_add_left (hcr ω).1 _) (by positivity)
        (by positivity) ((hcr ω).2.1 a) ((hcr ω).2.1 c)
    · exact le_max_right _ _
  -- Expand the moment, then integrate the two bounds on their respective events.
  obtain ⟨hRi, hmain⟩ := integral_norm_pow_le_add h hz.ne' hm w v k hτ hM hMi
  refine hmain.trans ((add_le_add_left (norm_integral_le_integral_norm _) _).trans ?_)
  exact integral_remainder_add_le h hC0 hK0 hK hw hL hcM hYi hMi hRi
    ((((integrable_form_pow h hz.ne' w v q χ _).const_mul _).const_mul _).const_mul _)
    h𝒢.compl (fun ω ↦ by have := isotropicConst_nonneg hK0.le hC0.le k; positivity)
    (fun ω hω ↦ by
      simp only [Set.notMem_compl_iff] at hω
      have := IsIsotropicSample.norm_remainder_add_le (q := q) (h.isHermitian ω) hz.ne' k hC0.le hs0
        hC hK hw hX hψ htN htX hθψ hχ0 hχ hχ' (hg ω hω)
      simpa only [M, hω, ite_true] using this)
    (fun ω _ ↦ (hcr ω).2.2) (fun a c ω hω ↦ ite_eq_right (show ω ∉ 𝒢 from hω))

/-- A small multiple of the largest power is absorbed. -/
@[blueprint "lem:iso-absorb-power"
  (title := /-- Absorbing the largest power -/)
  (statement := /-- For $D,a,x\ge0$ and $j\in\mathbb N$, $Da(x+a)^j\le\frac12x^{j+1}+(2^{j+2}(D+1)a)^{j+1}$. -/)
  (proof := /-- Let $E=2^{j+1}(D+1)$. If $Ea\le x$, the left-hand side is at most $\frac12Eax^j\le\frac12x^{j+1}$. Otherwise it is at most $(2Ea)^{j+1}$. -/)
  (latexEnv := "lemma")]
private theorem mul_add_pow_le {D a x : ℝ} (hD : 0 ≤ D) (ha : 0 ≤ a) (hx : 0 ≤ x) (j : ℕ) :
    D * (a * (x + a) ^ j) ≤ x ^ (j + 1) / 2 + (2 ^ (j + 2) * (D + 1) * a) ^ (j + 1) := by
  set E := 2 ^ (j + 1) * (D + 1) with hE
  have h2 : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
  have hED : D + 1 ≤ E := le_mul_of_one_le_left (by linarith) h2
  have e2 : 2 ^ (j + 2) * (D + 1) * a = 2 * E * a := by rw [hE]; ring
  rw [e2]
  rcases le_total (E * a) x with h | h
  · have h3 : a ≤ x := (le_mul_of_one_le_left ha (by linarith)).trans h
    have h4 : D * (a * (x + a) ^ j) ≤ x ^ (j + 1) / 2 := by
      calc _ ≤ D * (a * (2 * x) ^ j) := by gcongr; linarith
        _ = D * 2 ^ (j + 1) * a * x ^ j / 2 := by rw [mul_pow]; ring
        _ ≤ E * a * x ^ j / 2 := by
            rw [hE]
            gcongr ?_ * _ * _ / _
            nlinarith
        _ ≤ x * x ^ j / 2 := by gcongr
        _ = _ := by ring
    have : 0 ≤ (2 * E * a) ^ (j + 1) := by positivity
    linarith
  · have h4 : D * (a * (x + a) ^ j) ≤ (2 * E * a) ^ (j + 1) := by
      calc _ ≤ 2 * E * (a * (2 * E * a) ^ j) := by
            gcongr
            · linarith
            · nlinarith
        _ = _ := by ring
    have : 0 ≤ x ^ (j + 1) := by positivity
    linarith

/-- The choice of the parameters on the good event, for `a = N ^ ε`. -/
@[blueprint "lem:iso-parameters"
  (title := /-- Choice of the parameters -/)
  (statement := /-- Let $N>0$, $a\ge1$, $X,\Psi\ge0$, $\varphi>0$, $\frac{X^2}N\le\varphi^2$ and $8a^2X\le\sqrt N$. For $t=\frac a{\sqrt N}$, $\psi=4a^2\varphi$ and $\chi=8(1+aX)^2(\psi+aXa\Psi)$ $t\sqrt N\ge1$, $8taX\le1$, $4taX\le\psi$, $\chi>0$, $(1+aX)^2\psi\le\chi$, $aXa\Psi\le\chi$, $32t(aX)^2\le\chi$ and $\chi\le32a^4(1+X)^2(\varphi+X\Psi)$. -/)
  (proof := /-- Elementary. -/)
  (latexEnv := "lemma")]
private theorem parameters {N a X Ψ φ : ℝ} (hN : 0 < N) (ha : 1 ≤ a) (hX : 0 ≤ X) (hΨ : 0 ≤ Ψ)
    (hφ : 0 < φ) (hXφ : X ^ 2 / N ≤ φ ^ 2) (haX : 8 * (a ^ 2 * X) ≤ √N) :
    let t := a / √N
    let ψ := 4 * (a ^ 2 * φ)
    let χ := 8 * ((1 + a * X) ^ 2 * (ψ + a * X * (a * Ψ)))
    1 ≤ t * √N ∧ 8 * (t * (a * X)) ≤ 1 ∧ 4 * (t * (a * X)) ≤ ψ ∧ 0 < χ ∧
      (1 + a * X) ^ 2 * ψ ≤ χ ∧ a * X * (a * Ψ) ≤ χ ∧ 32 * (t * (a * X) ^ 2) ≤ χ ∧
      χ ≤ 32 * a ^ 4 * ((1 + X) ^ 2 * (φ + X * Ψ)) := by
  intro t ψ χ
  have hr : 0 < √N := Real.sqrt_pos.2 hN
  have ha0 : 0 < a := by linarith
  have hψ : 0 < ψ := by positivity
  have hXN : X / √N ≤ φ := by
    refine le_of_sq_le_sq ?_ hφ.le
    rwa [div_pow, Real.sq_sqrt hN.le]
  have h3 : 4 * (t * (a * X)) ≤ ψ := by
    calc _ = 4 * (a ^ 2 * (X / √N)) := by simp only [t]; ring
      _ ≤ _ := by simp only [ψ]; gcongr
  have hXa : 0 ≤ a * X := by positivity
  have hq : (1 : ℝ) ≤ (1 + a * X) ^ 2 := one_le_pow₀ (by linarith)
  have hY : 0 ≤ a * X * (a * Ψ) := by positivity
  have h1 : (1 + a * X) ^ 2 * ψ ≤ (1 + a * X) ^ 2 * (ψ + a * X * (a * Ψ)) := by gcongr; linarith
  have h1' : 0 ≤ (1 + a * X) ^ 2 * ψ := by positivity
  have h2 : a * X * (a * Ψ) ≤ (1 + a * X) ^ 2 * (ψ + a * X * (a * Ψ)) := by nlinarith
  refine ⟨by simp only [t]; rwa [div_mul_cancel₀ _ hr.ne'], ?_, h3, by positivity, by linarith,
    by linarith, ?_, ?_⟩
  · calc _ = 8 * (a ^ 2 * X) / √N := by simp only [t]; ring
      _ ≤ 1 := (div_le_one hr).2 haX
  · calc _ = 8 * (a * X * (4 * (t * (a * X)))) := by ring
      _ ≤ 8 * ((1 + a * X) ^ 2 * ψ) := by gcongr; nlinarith
      _ ≤ _ := by linarith
  · have h5 : 1 + a * X ≤ a * (1 + X) := by nlinarith
    have h6 : ψ + a * X * (a * Ψ) ≤ 4 * a ^ 2 * (φ + X * Ψ) := by
      have : 0 ≤ a ^ 2 * (X * Ψ) := by positivity
      simp only [ψ]
      nlinarith
    calc χ ≤ 8 * ((a * (1 + X)) ^ 2 * (4 * a ^ 2 * (φ + X * Ψ))) := by
          simp only [χ]
          gcongr
      _ = _ := by ring

/-- The contribution of the good event, with a part of the moment to be absorbed. -/
@[blueprint "lem:iso-good-absorbed"
  (title := /-- The good part with a part of the moment -/)
  (statement := /-- Let $H$ be as in \cref{def:wigner-type}, $\operatorname{Im}z\ne0$, $Q=\langle w,Gv\rangle-q$, $D\ge0$, $a\ge1$ and $0\le\chi\le32a^4\chi_0$. Then $Da^3\,\mathbb E\chi(|Q|+\chi)^{2k+1}\le\frac12\mathbb E|Q|^{2k+2}+\big(2^{2k+3}(D+1)32a^7\chi_0\big)^{2k+2}$. -/)
  (proof := /-- Apply \cref{lem:iso-absorb-power} at every sample point and integrate, \cref{lem:iso-form-power-integrable}. -/)
  (latexEnv := "lemma")]
private theorem integral_good_le (h : IsWignerType H P) (hz : z.im ≠ 0) (w v : n → ℂ) (q : ℂ)
    {D a χ χ₀ : ℝ} (hD : 0 ≤ D) (ha : 1 ≤ a) (hχ : 0 ≤ χ) (k : ℕ) (hχ₀ : χ ≤ 32 * a ^ 4 * χ₀) :
    ∫ ω, D * (a ^ 3 * (χ *
        (‖star w ⬝ᵥ greenFunction (H ω) z *ᵥ v - q‖ + χ) ^ (2 * k + 1))) ∂P ≤
      (∫ ω, ‖star w ⬝ᵥ greenFunction (H ω) z *ᵥ v - q‖ ^ (2 * k + 2) ∂P) / 2 +
        (2 ^ (2 * k + 3) * (D + 1) * 32 * (a ^ 7 * χ₀)) ^ (2 * k + 2) := by
  have := h.isProbabilityMeasure
  have hxi := integrable_form_pow h hz w v q 0 (2 * k + 2)
  simp only [add_zero] at hxi
  set x : Ω → ℝ := fun ω ↦ ‖star w ⬝ᵥ greenFunction (H ω) z *ᵥ v - q‖ with hx
  have ha3 : 1 ≤ a ^ 3 := one_le_pow₀ ha
  have hpt (ω : Ω) : D * (a ^ 3 * (χ * (x ω + χ) ^ (2 * k + 1))) ≤ x ω ^ (2 * k + 2) / 2 +
      (2 ^ (2 * k + 3) * (D + 1) * 32 * (a ^ 7 * χ₀)) ^ (2 * k + 2) := by
    have h9 := mul_add_pow_le (by positivity : 0 ≤ D * a ^ 3) hχ
      (norm_nonneg _ : 0 ≤ x ω) (2 * k + 1)
    have h10 : 2 ^ (2 * k + 1 + 2) * (D * a ^ 3 + 1) * χ ≤
        2 ^ (2 * k + 3) * (D + 1) * 32 * (a ^ 7 * χ₀) := by
      calc _ ≤ 2 ^ (2 * k + 3) * ((D + 1) * a ^ 3) * (32 * a ^ 4 * χ₀) := by
            gcongr
            linarith
        _ = _ := by ring
    calc _ = D * a ^ 3 * (χ * (x ω + χ) ^ (2 * k + 1)) := by ring
      _ ≤ _ := h9
      _ ≤ _ := add_le_add_right (pow_le_pow_left₀ (by positivity) h10 _) _
  have hi2 : Integrable (fun ω ↦ x ω ^ (2 * k + 2) / 2 +
      (2 ^ (2 * k + 3) * (D + 1) * 32 * (a ^ 7 * χ₀)) ^ (2 * k + 2)) P :=
    (hxi.div_const 2).add (integrable_const _)
  refine (integral_mono ((((integrable_form_pow h hz w v q χ _).const_mul _).const_mul
    _).const_mul _) hi2 hpt).trans_eq ?_
  rw [integral_add (hxi.div_const 2) (integrable_const _), integral_div, integral_const]
  simp

/-- The moment bound for one matrix, with the choice of the parameters. -/
@[blueprint "lem:iso-moment-parameters"
  (title := /-- The moment bound with the choice of the parameters -/)
  (statement := /-- Let $H$ be as in \cref{def:wigner-type} with a flat variance matrix and moment bounds, $\operatorname{Im}z\ge\frac1N$, $m_a(z+\sum_cs_{ac}m_c)=-1$, $|m_a|\le K\le N$ and $\|w\|,\|v\|\le1$. Let $a\ge1$, $X,\Psi\ge0$, $\varphi\ge N^{-2}$, $\frac{X^2}N\le\varphi^2$ and $8a^2X\le\sqrt N$. Suppose that the bounds of \cref{def:iso-good-sample} with $aX$, $4a^2\varphi$, $a\Psi$ and $\frac a{\sqrt N}$ hold outside an event of probability at most $N^{-2(10k+12)}$. Then $\mathbb E|Q|^{2k+2}\le D(a^7(1+X)^2(\varphi+X\Psi))^{2k+2}$, where $Q=\langle w,(G-\operatorname{diag}m)v\rangle$ and $D$ depends only on $C,K,\mu,k$. -/)
  (proof := /-- The good event contains a measurable event with the same bound for the probability, \cref{lem:measurable-good-set}. Apply \cref{prop:iso-moment-good-set} with $L=N$ and \cref{lem:iso-parameters}. The first term is absorbed by \cref{lem:iso-good-absorbed}, and the second is at most a multiple of $N^{-2(2k+2)}\le\varphi^{2k+2}$. -/)
  (latexEnv := "lemma")]
private theorem integral_norm_pow_le_of_parameters {n Ω : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ} {z : ℂ}
    (h : IsWignerType H P) (hC0 : 0 < C) (hC : IsFlat (varianceMatrix H P) C)
    (hμ : HasRelativeMomentBounds H P μ) (hz : (Fintype.card n : ℝ)⁻¹ ≤ z.im) {m w v : n → ℂ}
    (hm : ∀ a, m a * (z + ∑ c, (varianceMatrix H P a c : ℂ) * m c) = -1) (hK0 : 0 < K)
    (hK : ∀ a, ‖m a‖ ≤ K) (hw : ∑ a, ‖w a‖ ^ 2 ≤ 1) (hv : ∑ a, ‖v a‖ ^ 2 ≤ 1)
    (hKN : K ≤ Fintype.card n) (k : ℕ) {a X Ψ φ : ℝ} (ha : 1 ≤ a) (hX : 0 ≤ X) (hΨ : 0 ≤ Ψ)
    (hφ : ((Fintype.card n : ℝ) ^ 2)⁻¹ ≤ φ) (hXφ : X ^ 2 / Fintype.card n ≤ φ ^ 2)
    (haX : 8 * (a ^ 2 * X) ≤ √(Fintype.card n)) {A : Set Ω}
    (hA : P Aᶜ ≤ ENNReal.ofReal
      ((Fintype.card n : ℝ) ^ (-((2 * (10 * k + 12) : ℕ) : ℝ))))
    (hg : ∀ ω ∈ A, IsIsotropicSample (H ω) z (varianceMatrix H P) (offPseudoVariance H P) m w v
      (K * C) (a * X) (4 * (a ^ 2 * φ)) (a * Ψ) (a / √(Fintype.card n))) :
    ∫ ω, ‖star w ⬝ᵥ greenFunction (H ω) z *ᵥ v - star w ⬝ᵥ diagonal m *ᵥ v‖ ^ (2 * k + 2) ∂P ≤
      2 * ((2 ^ (2 * k + 3) * (isotropicConst K C k + 1) * 32) ^ (2 * k + 2) + badConst K C μ k) *
        (a ^ 7 * ((1 + X) ^ 2 * (φ + X * Ψ))) ^ (2 * k + 2) := by
  have := h.isProbabilityMeasure
  have hN : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hN0 : (0 : ℝ) < Fintype.card n := by linarith
  have hz0 : 0 < z.im := (inv_pos.2 hN0).trans_le hz
  have hφ0 : 0 < φ := (by positivity : (0 : ℝ) < ((Fintype.card n : ℝ) ^ 2)⁻¹).trans_le hφ
  have ha0 : 0 < a := by linarith
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := parameters hN0 ha hX hΨ hφ0 hXφ haX
  set t := a / √(Fintype.card n)
  set ψ := 4 * (a ^ 2 * φ) with hψ
  set χ := 8 * ((1 + a * X) ^ 2 * (ψ + a * X * (a * Ψ)))
  set χ₀ := (1 + X) ^ 2 * (φ + X * Ψ) with hχ₀
  have hta : t * √(Fintype.card n) = a := div_mul_cancel₀ _ (Real.sqrt_pos.2 hN0).ne'
  have hφχ : φ ≤ χ₀ := by
    have hq : (1 : ℝ) ≤ (1 + X) ^ 2 := one_le_pow₀ (by linarith)
    have : 0 ≤ X * Ψ := by positivity
    nlinarith
  obtain ⟨𝒢, h𝒢, hP𝒢, h𝒢A⟩ := exists_measurableSet_of_measureReal_not_le (p := fun ω ↦ ω ∈ A)
    (P := P) (ENNReal.toReal_le_of_le_ofReal (by positivity) hA)
  have hmain := integral_norm_pow_le_of_goodSet h hC0 hC hμ hz0 hm hK0 hK hw hv hN
    (inv_le_of_inv_le₀ hN0 hz) hKN k (τ := offPseudoVariance H P) (fun a c ↦ rfl)
    (by positivity : 0 ≤ a * X) (by positivity : 0 ≤ ψ) h1 h2 h3 h4 h5 h6 h7 h𝒢
    fun ω hω ↦ hg ω (h𝒢A ω hω)
  rw [hta] at hmain
  set x : Ω → ℝ := fun ω ↦
    ‖star w ⬝ᵥ greenFunction (H ω) z *ᵥ v - star w ⬝ᵥ diagonal m *ᵥ v‖ with hx
  have hG0 := isotropicConst_nonneg hK0.le hC0.le k
  have hB0 : 0 ≤ badConst K C μ k := by unfold badConst; positivity
  have hgood := integral_good_le h hz0.ne' w v (star w ⬝ᵥ diagonal m *ᵥ v) hG0 ha h4.le k h8
  have hbad : badConst K C μ k * (Fintype.card n : ℝ) ^ (6 * k + 6) *
      ((Fintype.card n : ℝ) ^ 2 * √(P.real 𝒢ᶜ)) ≤
        badConst K C μ k * (a ^ 7 * χ₀) ^ (2 * k + 2) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    have hs : √(P.real 𝒢ᶜ) ≤ ((Fintype.card n : ℝ) ^ (10 * k + 12))⁻¹ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, hP𝒢.trans_eq ?_⟩
      rw [Real.rpow_neg hN0.le, Real.rpow_natCast, inv_pow, ← pow_mul, mul_comm 2]
    have h11 : χ₀ ≤ a ^ 7 * χ₀ := le_mul_of_one_le_left (hφ0.le.trans hφχ) (one_le_pow₀ ha)
    calc _ ≤ (Fintype.card n : ℝ) ^ (6 * k + 6) * ((Fintype.card n : ℝ) ^ 2 *
          ((Fintype.card n : ℝ) ^ (10 * k + 12))⁻¹) := by gcongr
      _ = (((Fintype.card n : ℝ) ^ 2)⁻¹) ^ (2 * k + 2) := by
          rw [show 10 * k + 12 = (6 * k + 6) + 2 + 2 * (2 * k + 2) by ring, pow_add, pow_add,
            inv_pow, ← pow_mul]
          field_simp
          ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (hφ.trans (hφχ.trans h11)) _
  have := hmain.trans (add_le_add hgood hbad)
  rw [mul_pow _ (a ^ 7 * χ₀)] at this
  linarith

/-- **The moment bound for one matrix.** The constant `D` depends only on the constants of the model
and on the moment. There are `3 * N + 2` vectors of norm at most one such that bounds for the Green
function between them, and for the entries of the matrix, on an event of large probability give a
bound for the moment. -/
@[blueprint "thm:iso-moment-bound"
  (title := /-- The moment bound of the isotropic law for one matrix -/)
  (statement := /-- For all $C,K$, moment constants $\mu$ and $k\in\mathbb N$ there is $D$ with the following property. Let $H$ be a random matrix of dimension $N\ge|K|+1$ as in \cref{def:wigner-type} with a flat variance matrix, \cref{def:flat}, and moment bounds $\mu$, \cref{def:relative-moment-bounds}. Let $\operatorname{Im}z\ge\frac1N$, $m_a(z+\sum_cs_{ac}m_c)=-1$, $|m_a|\le K$ and $\|w\|,\|v\|\le1$. There are $3N+2$ vectors of norm at most one, depending on all these data, such that the following holds for $a\ge1$, $X,\Psi\ge0$, $\varphi\ge N^{-2}$ with $\frac{X^2}N\le\varphi^2$, $Y\le N\operatorname{Im}z\,\varphi^2$ and $8a^2X\le\sqrt N$. If $|\langle x,Gy\rangle|\le aX$, $\operatorname{Im}\langle x,Gx\rangle\le aY$ for these vectors, $|G_{cc}-m_c|\le a\Psi$ and $|h_{bc}|\le\frac a{\sqrt N}$ for all indices, outside an event of probability at most $N^{-2(10k+12)}$, then $\|\langle w,(G-\operatorname{diag}m)v\rangle\|_{L^{2k+2}}\le Da^7(1+X)^2(\varphi+X\Psi)$. -/)
  (proof := /-- The vectors are the test vectors of \cref{def:iso-test-vectors} for the pseudovariances of \cref{def:iso-pseudovariance}. Their norms are bounded by \cref{lem:iso-test-vectors-norm,lem:iso-pseudovariance-bound}. The bounds at a good sample point hold by \cref{lem:iso-good-sample-of-forms}, and the form is measurable by \cref{lem:iso-measurable-forms}. Apply \cref{lem:iso-moment-parameters,lem:elpnorm-of-moment}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_eLpNorm_isotropic_le (C K : ℝ) (μ : ℕ → ℝ) (k : ℕ) :
    ∃ D : ℝ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [Nonempty n]
      [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ} {z : ℂ}, IsWignerType H P →
      IsFlat (varianceMatrix H P) C → HasRelativeMomentBounds H P μ →
      (Fintype.card n : ℝ)⁻¹ ≤ z.im → |K| + 1 ≤ Fintype.card n → ∀ {m w v : n → ℂ},
      (∀ a, m a * (z + ∑ c, (varianceMatrix H P a c : ℂ) * m c) = -1) → (∀ a, ‖m a‖ ≤ K) →
      ∑ a, ‖w a‖ ^ 2 ≤ 1 → ∑ a, ‖v a‖ ^ 2 ≤ 1 → ∃ T : Bool ⊕ Fin 3 × n → UnitClosedBall n,
      ∀ {a X Y Ψ φ : ℝ}, 1 ≤ a → 0 ≤ X → 0 ≤ Ψ → ((Fintype.card n : ℝ) ^ 2)⁻¹ ≤ φ →
      X ^ 2 / Fintype.card n ≤ φ ^ 2 → Y ≤ Fintype.card n * z.im * φ ^ 2 →
      8 * (a ^ 2 * X) ≤ √(Fintype.card n) → ∀ {A : Set Ω},
      P Aᶜ ≤ ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-((2 * (10 * k + 12) : ℕ) : ℝ))) →
      (∀ ω ∈ A, (∀ x y, ‖star (T x).val ⬝ᵥ greenFunction (H ω) z *ᵥ (T y).val‖ ≤ a * X) ∧
        (∀ x, (star (T x).val ⬝ᵥ greenFunction (H ω) z *ᵥ (T x).val).im ≤ a * Y) ∧
        (∀ c, ‖greenFunction (H ω) z c c - m c‖ ≤ a * Ψ) ∧
        ∀ b c, ‖H ω b c‖ ≤ a * (√(Fintype.card n))⁻¹) →
      eLpNorm (fun ω ↦ star w ⬝ᵥ greenFunction (H ω) z *ᵥ v - star w ⬝ᵥ diagonal m *ᵥ v)
        (2 * k + 2 : ℕ) P ≤ ENNReal.ofReal (D * (a ^ 7 * ((1 + X) ^ 2 * (φ + X * Ψ)))) := by
  have hC1 : 0 < |C| + 1 := by positivity
  have hK1 : 0 < |K| + 1 := by positivity
  refine ⟨max (2 * ((2 ^ (2 * k + 3) * (isotropicConst (|K| + 1) (|C| + 1) k + 1) * 32) ^
    (2 * k + 2) + badConst (|K| + 1) (|C| + 1) μ k)) 1, ?_⟩
  intro n Ω _ _ _ _ P H z h hC hμ hz hKN m w v hm hK hw hv
  have hN : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hz0 : 0 < z.im := (by positivity : 0 < (Fintype.card n : ℝ)⁻¹).trans_le hz
  have hC' : IsFlat (varianceMatrix H P) (|C| + 1) := fun a c ↦
    (hC a c).trans (by gcongr; linarith [le_abs_self C])
  have hK' (a : n) : ‖m a‖ ≤ |K| + 1 := (hK a).trans (by linarith [le_abs_self K])
  refine ⟨fun x ↦ ⟨_, sum_norm_sq_isotropicTestVector_le (τ := offPseudoVariance H P) hC1 hK1
    (varianceMatrix_nonneg H P) hC' (fun a c ↦ (norm_pseudoVariance_le a c).trans (hC' a c)) hK' hw
    hv x⟩, ?_⟩
  intro a X Y Ψ φ ha hX hΨ hφ hXφ hYφ haX A hA hg
  have hφ0 : 0 ≤ φ := (by positivity : 0 ≤ ((Fintype.card n : ℝ) ^ 2)⁻¹).trans hφ
  have hYψ : 4 * (a * Y) ≤ Fintype.card n * z.im * (4 * (a ^ 2 * φ)) ^ 2 := by
    have h4 : 0 ≤ Fintype.card n * z.im * φ ^ 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_right (le_self_pow₀ ha (by norm_num : 4 ≠ 0)) h4
    have h6 : 0 ≤ a ^ 4 * (Fintype.card n * z.im * φ ^ 2) := by positivity
    calc _ ≤ 4 * (a * (Fintype.card n * z.im * φ ^ 2)) := by gcongr
      _ ≤ 16 * (a ^ 4 * (Fintype.card n * z.im * φ ^ 2)) := by linarith
      _ = _ := by ring
  have hi := integrable_form_pow h hz0.ne' w v (star w ⬝ᵥ diagonal m *ᵥ v) 0 (2 * k + 2)
  simp only [add_zero] at hi
  obtain ⟨-, -, -, hform⟩ := measurable_form h z w v
  refine eLpNorm_natCast_le_of_integral_norm_pow_le
    (hform.sub_const _).aestronglyMeasurable (by omega) hi
    (by positivity) ?_
  exact integral_norm_pow_le_of_parameters h hC1 hC' hμ hz hm hK1 hK' hw hv hKN k ha hX hΨ hφ hXφ
    haX hA fun ω hω ↦
    let ⟨hentries, htest, hdiag, hmatrix⟩ := hg ω hω
    isIsotropicSample_of_isotropicTestVector (h.isHermitian ω) hz0
      (by positivity) hentries htest hYψ hdiag
      fun b c ↦ (hmatrix b c).trans_eq (div_eq_mul_inv _ _).symm

end RandomMatrix

end

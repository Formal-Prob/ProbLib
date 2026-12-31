/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.Analysis.LpNormBound
import ProbLib.LinearAlgebra.NormTracePower
import ProbLib.RandomMatrix.MomentMethod.RowBound

/-!
# The norm of a Wigner-type matrix is at most a small power of the dimension

Let `H` be a Wigner-type matrix of dimension `N` with a flat variance matrix and relative moment
bounds. Then `‖H‖ ≤ N ^ ε` with overwhelming probability, for every `ε > 0`. The proof uses
`‖H‖ ^ (2 * k) ≤ tr (H ^ (2 * k))` for a fixed large `k`. The expected trace is at most a constant
times `N`, by the bound for the entries of powers. The constant depends on `k` in a way that is not
made explicit. A bound of `‖H‖` by a constant needs moments of order `log N` and is not proved here.

## Main statements

* `RandomMatrix.exists_forall_measure_rpow_lt_norm_le`: the bound, uniformly in the model.
* `RandomMatrix.overwhelminglyLikely_norm_le_rpow`: the bound in the language of overwhelming
  probability.

## Tags

operator norm, moment method, overwhelming probability
-/

public section

open Finset MeasureTheory ProbabilityTheory
open Matrix (IsFlat)
open scoped ENNReal Matrix.Norms.L2Operator NNReal

universe u v

namespace RandomMatrix

/-- **A priori bound for the norm.** For given `ε` and `D`, the probability of `‖H‖ > N ^ ε` is at most
`N ^ (-D)` for every Wigner-type matrix of sufficiently large dimension `N`. How large depends on
`ε`, `D`, the flatness constant and the moment bounds only. -/
@[blueprint "thm:norm-small-power"
  (title := /-- The norm is at most a small power of the dimension -/)
  (statement := /-- Let $C,D\in\mathbb R$, $\mu\colon\mathbb N\to\mathbb R$ and $\varepsilon>0$. There is $N_0$ such that $\mathbb P(\|H\|>N^\varepsilon)\le N^{-D}$ for every $N\ge N_0$ and every $N\times N$ matrix $H$ of Wigner type, \cref{def:wigner-type}, whose variance matrix is flat with constant $C$, \cref{def:flat}, and which has relative moment bounds $\mu$, \cref{def:relative-moment-bounds}. -/)
  (proof := /-- Let $k\ge1$ with $2k\varepsilon\ge D+2$. By \cref{lem:norm-trace-power} $\|H\|^{2k}\le\sum_i|(H^{2k})_{ii}|$, and by \cref{cor:power-entry-bound} the expectation of the right-hand side is at most $KN$. By \cref{lem:markov-from-norm} the probability is at most $KN^{1-2k\varepsilon}\le KN^{-D-1}\le N^{-D}$ for $N\ge K$. -/)
  (latexEnv := "theorem")]
theorem exists_forall_measure_rpow_lt_norm_le (C : ℝ) (μ : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) (D : ℝ) :
    ∃ N₀ : ℕ, ∀ (n : Type u) [Fintype n] [DecidableEq n] (Ω : Type v) [MeasurableSpace Ω]
      (H : Ω → Matrix n n ℂ) (P : Measure Ω), N₀ ≤ Fintype.card n → IsWignerType H P →
      IsFlat (varianceMatrix H P) C → HasRelativeMomentBounds H P μ →
      P {ω | (Fintype.card n : ℝ) ^ ε < ‖H ω‖} ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨k, hk⟩ := exists_nat_ge ((D + 2) / (2 * ε))
  have hkD : D + 2 ≤ ε * ((2 * (k + 1) : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)] at hk
    push_cast
    nlinarith
  obtain ⟨K, hK0, hK⟩ := exists_eLpNorm_pow_apply_le.{u, v} C μ (2 * (k + 1)) 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max K 1)
  refine ⟨N₀, fun n _ _ Ω _ H P hN h hC hμ ↦ ?_⟩
  have := h.isProbabilityMeasure
  set N : ℝ := (Fintype.card n : ℝ)
  have hN1 : max K 1 ≤ N := hN₀.trans (Nat.cast_le.2 hN)
  have hN0 : 0 < N := one_pos.trans_le ((le_max_right _ _).trans hN1)
  have hT : eLpNorm (fun ω ↦ ∑ i, (H ω ^ (2 * (k + 1))) i i) 1 P ≤ ENNReal.ofReal (N * K) := by
    refine (eLpNorm_sum_le_ofReal le_rfl (a := fun _ ↦ K) (fun _ _ ↦ hK0) fun i _ ↦ by
      simpa using hK n Ω H P h hC hμ i i).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  have hsub : {ω | N ^ ε < ‖H ω‖} ⊆
      {ω | (N ^ ε) ^ (2 * (k + 1)) ≤ ‖∑ i, (H ω ^ (2 * (k + 1))) i i‖} := fun ω hω ↦
    (pow_le_pow_left₀ (by positivity) (le_of_lt hω) _).trans
      (((h.isHermitian ω).l2_opNorm_pow_le_trace k.succ_ne_zero).trans
        ((le_abs_self _).trans (RCLike.abs_re_le_norm _)))
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (((measureReal_mono hsub).trans
    (measureReal_ge_le_of_eLpNorm_one_le (by positivity) (by positivity) hT)).trans ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, div_le_iff₀ (by positivity),
    ← Real.rpow_add hN0]
  calc N * K ≤ N * N := by gcongr; exact (le_max_left _ _).trans hN1
    _ = N ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ((le_max_right _ _).trans hN1) (by linarith)

variable {I : Type*} {ν : I → Type u} [∀ i, Fintype (ν i)] [∀ i, DecidableEq (ν i)]
  {Ω : I → Type v} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {H : ∀ i, Ω i → Matrix (ν i) (ν i) ℂ} {C : ℝ} {μ : ℕ → ℝ}

/-- **The norm is at most `N ^ ε` with overwhelming probability.** The index `i` may run through all
matrices of the class, so the bound is uniform. -/
-- leanbrowse: supporting = initial bound for the constant norm estimate
@[blueprint "cor:norm-small-power-overwhelming"
  (title := /-- Bound for the norm with overwhelming probability -/)
  (statement := /-- Let $(H_i)_{i\in I}$ be matrices of dimensions $N_i$ as in \cref{thm:norm-small-power}, with common $C$ and $\mu$. For every $\varepsilon>0$ the bound $\|H_i\|\le N_i^\varepsilon$ holds with overwhelming probability, \cref{def:overwhelming}. -/)
  (proof := /-- This is \cref{thm:norm-small-power}, where $N_0$ does not depend on $i$. -/)
  (latexEnv := "corollary")]
theorem overwhelminglyLikely_norm_le_rpow (h : ∀ i, IsWignerType (H i) (P i))
    (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
    (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ) {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (ν i)) fun i ↦
      {ω | ‖H i ω‖ ≤ (Fintype.card (ν i) : ℝ) ^ ε} := fun D _ ↦ by
  obtain ⟨N₀, hN₀⟩ := exists_forall_measure_rpow_lt_norm_le.{u, v} C μ hε D
  refine ⟨N₀, fun i hi ↦ ?_⟩
  simpa only [Set.compl_ofPred, not_le] using hN₀ (ν i) (Ω i) (H i) (P i) hi (h i) (hC i) (hμ i)

end RandomMatrix

end

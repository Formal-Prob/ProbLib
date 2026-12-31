/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.QVE.MatrixStability
public import ProbLib.QVE.RightEdge.Defs
public import ProbLib.RandomMatrix.EdgeUniversality.Defs
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.QVE.RightEdge.ConstantAddition
import ProbLib.Probability.IntervalGrid
import ProbLib.RandomMatrix.EdgeUniversality.EdgeSpacing
import ProbLib.RandomMatrix.EdgeUniversality.ExteriorTrace
import ProbLib.RandomMatrix.EdgeUniversality.Segment
import ProbLib.RandomMatrix.LocalLaw.WholeSpectrum

/-!
# Matching the empirical and deterministic critical values

Testing each objective at the other minimizer bounds the difference of the two centers.
The comparison uses trial errors only on a window at distance comparable to the squared time.
A bound for the trace of the Green function outside the spectrum supplies these errors.

## Main statements

* `RandomMatrix.exists_forall_measure_edge_match_le` gives rigidity and matching on one event.

## Tags

random matrix, eigenvalue counting, Stieltjes transform, free convolution
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace RandomMatrix

/-! ### Comparing objectives -/

/-- The top label bounds the full empirical spectrum. -/
@[blueprint "lem:matching-upper"
  (title := /-- Upper bound from rigidity -/)
  (statement := /-- Under \cref{def:edge-rigid}, every $V_k$ is at most $b+CR$. -/)
  (proof := /-- Use the expansion at label zero and monotonicity. -/)
  (latexEnv := "lemma")]
private theorem rigid_upper {N : ℕ} {V : Fin N → ℝ} {b g C R : ℝ}
    (h : IsEdgeRigid V b g C R) (k : Fin N) : V k ≤ b + C * R := by
  let j : Fin N := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
  have h0 := h.abs_sub_le j
  simp only [j, Nat.cast_zero, zero_div, mul_zero, Real.zero_rpow (by norm_num :
    (2 / 3 : ℝ) ≠ 0), sub_zero, zero_add] at h0
  exact (h.antitone (show j ≤ k from Nat.zero_le _)).trans (by
    linarith [(abs_le.mp h0).1])

/-! ### Time and error scales -/

/-- At edge times the rigidity tolerance fits inside half the trial gap. -/
-- leanbrowse: supporting = comparison of the saddle points
@[blueprint "lem:matching-scales"
  (title := /-- Scales for comparing the minima -/)
  (statement := /-- Fix $\kappa,A,t_0>0$ and $C\in\mathbb R$. For large $N$ and \cref{def:edge-time}, $0<t\le\min(1,t_0)$ and $C R\le t^2/(2A)$ for \cref{def:edge-tolerance}. -/)
  (proof := /-- Use \cref{lem:smaller-power-negligible} with the margins $3/10$ and $199/3000$. -/)
  (latexEnv := "lemma")]
theorem eventually_matching_scales (C : ℝ) {κ A t₀ : ℝ}
    (hκ : 0 < κ) (hA : 0 < A) (h₀ : 0 < t₀) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ ∀ t, IsEdgeTime N κ t →
      0 < t ∧ t ≤ min 1 t₀ ∧ C * edgeTolerance N ≤ t ^ 2 / (2 * A) := by
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (Real.eventually_mul_rpow_le (by norm_num : (-3 : ℝ) / 10 < 0) (κ / min 1 t₀)),
    tendsto_natCast_atTop_atTop.eventually (Real.eventually_mul_rpow_le
      (by norm_num : (-1999 : ℝ) / 3000 < -3 / 10 * ↑(2 : ℕ)) (κ ^ 2 * (C * (2 * A))))]
    with N hN htime hgap
  have hn : (0 : ℝ) < N := by positivity
  rw [Real.rpow_zero, div_mul_eq_mul_div, div_le_one (by positivity)] at htime
  rw [Real.rpow_mul_natCast hn.le] at hgap
  refine ⟨hN, fun t h ↦ ?_⟩
  have ht := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h.1) hκ.le
  refine ⟨ht, h.2.trans htime, ?_⟩
  have hsq := hgap.trans (pow_le_pow_left₀ (by positivity) h.1 2)
  rw [mul_pow, mul_assoc, mul_le_mul_iff_right₀ (by positivity : 0 < κ ^ 2)] at hsq
  rw [le_div_iff₀ (by positivity), mul_right_comm]
  exact hsq

/-- The deterministic row discrepancy fits in the same error budget as the minima. -/
@[blueprint "lem:matching-row-error"
  (title := /-- Absorption of the row error -/)
  (statement := /-- For $N>0$, $0<t\le1$, $Q\ge1$ and $K+|\Phi|\le A$, if $|E-F|\le K(Q/N)/t$ and $|F-e|\le\Phi(t/N)$ then $|E-e|\le AQ/(Nt)$. -/)
  (proof := /-- Use $t^2\le Q$ and the triangle inequality. -/)
  (latexEnv := "lemma")]
private theorem abs_sub_le_of_row_error {E F e N t Q K Φ A : ℝ} (hn : 0 < N) (ht : 0 < t)
    (ht' : t ≤ 1) (hQ : 1 ≤ Q) (hA : K + |Φ| ≤ A)
    (hmin : |E - F| ≤ K * (Q / N) / t) (hrow : |F - e| ≤ Φ * (t / N)) :
    |E - e| ≤ A * Q / (N * t) := by
  have hsq : t ^ 2 ≤ Q := (pow_le_one₀ ht.le ht').trans hQ
  have hQ0 : 0 < Q := by linarith
  refine (abs_sub_le E F e).trans ((add_le_add hmin hrow).trans ?_)
  calc
    _ = (K * Q + Φ * t ^ 2) / (N * t) := by field_simp
    _ ≤ ((K + |Φ|) * Q) / (N * t) := by
      rw [add_mul]
      exact div_le_div_of_nonneg_right
        (add_le_add_right (mul_le_mul (le_abs_self _) hsq (sq_nonneg _) (abs_nonneg _)) _)
        (by positivity)
    _ ≤ _ := by gcongr

/-- Trial errors throughout the saddle window control the difference of the two centers. -/
-- leanbrowse: supporting = deterministic transfer of the trial estimate
@[blueprint "lem:matching-minima"
  (title := /-- Comparing the two minima -/)
  (statement := /-- Let $N>0$, $0<t\le1$, $R\ge1$, $0<B,D\le K$, $Q\ge1$, $A\ge\max(R,J+|\Phi|)$. Assume \cref{def:edge-rigid} with constant $R$ at \cref{def:edge-tolerance} $r$, $Rr\le t^2/(2K)$, and all empirical saddles in $b+[t^2/B,Bt^2]$. Suppose $f$ on $(b,\infty)$ is minimized at $x\in b+[t^2/D,Dt^2]$ with $|f(x)-e|\le\Phi t/N$. If the empirical objective differs from $f$ by at most $JQ/(Nt)$ on $b+[t^2/K,Kt^2]$ whenever $\max V\le b+t^2/(2K)$, then rigidity holds with constant $A$ and some \cref{def:edge-saddle} has $|E-e|\le AQ/(Nt)$. -/)
  (proof := /-- Use \cref{lem:matching-upper,thm:edge-saddle-lipschitz} to test each objective at the other minimizer. Apply \cref{lem:matching-row-error}, and \cref{lem:edge-rigid-enlarge} for the constant $A$. -/)
  (latexEnv := "lemma")]
theorem IsEdgeRigid.exists_saddle_of_trial_error {N : ℕ} {V : Fin N → ℝ}
    {R B D K J Q A Φ b g t x e : ℝ} {f : ℝ → ℝ} (hr : IsEdgeRigid V b g R (edgeTolerance N))
    (hn : 0 < N) (ht : 0 < t) (ht' : t ≤ 1) (hR : 1 ≤ R) (hB : 0 < B) (hD : 0 < D)
    (hBK : B ≤ K) (hDK : D ≤ K) (hQ : 1 ≤ Q) (hRA : R ≤ A) (hA : J + |Φ| ≤ A)
    (hgap : R * edgeTolerance N ≤ t ^ 2 / (2 * K))
    (locate : ∀ ξ E, IsEdgeSaddle V t ξ E → t ^ 2 / B ≤ ξ - b ∧ ξ - b ≤ B * t ^ 2)
    (hx : t ^ 2 / D ≤ x - b) (hx' : x - b ≤ D * t ^ 2)
    (hdet : ∀ w > b, f x ≤ f w) (hrow : |f x - e| ≤ Φ * (t / N))
    (trial : (∀ k, V k ≤ b + t ^ 2 / (2 * K)) → ∀ w, t ^ 2 / K ≤ w - b → w - b ≤ K * t ^ 2 →
      |(w + t / N * ∑ k, 1 / (w - V k)) - f w| ≤ J * (Q / N) / t) :
    IsEdgeRigid V b g A (edgeTolerance N) ∧
      ∃ ξ E, IsEdgeSaddle V t ξ E ∧ |E - e| ≤ A * Q / (N * t) := by
  obtain ⟨ξ, E, -, -, saddle⟩ := exists_edgeSaddle_lipschitz hn ht
  obtain ⟨hcrit, -, hmin⟩ := saddle V
  have htop (k) := (rigid_upper hr k).trans (add_le_add_right hgap b)
  obtain ⟨hξ, hξ'⟩ := locate _ _ hcrit
  have heval := trial htop
  have hxK := (div_le_div_of_nonneg_left (sq_nonneg _) hD hDK).trans hx
  have hK := hB.trans_le hBK
  have hpos : 0 < t ^ 2 / K := by positivity
  have hhalf : t ^ 2 / (2 * K) = t ^ 2 / K / 2 := by ring
  refine ⟨hr.mono (by linarith) hRA (by unfold edgeTolerance; positivity), ξ V, E V, hcrit,
    abs_sub_le_of_row_error (by positivity) ht ht' hQ hA ?_ hrow⟩
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h := heval _ ((div_le_div_of_nonneg_left (sq_nonneg _) hB hBK).trans hξ)
      (hξ'.trans (mul_le_mul_of_nonneg_right hBK (sq_nonneg _)))
    exact (abs_le.mp h).1.trans (sub_le_sub hcrit.value.ge
      (hdet _ (by linarith [show 0 < t ^ 2 / B by positivity])))
  exact (sub_le_sub (hmin x (fun k ↦ by linarith [htop k])) le_rfl).trans
    (abs_le.mp (heval _ hxK (hx'.trans (mul_le_mul_of_nonneg_right hDK (sq_nonneg _))))).2

/-! ### Trials at edge times -/

/-- The time window converts trace errors into objective errors throughout the saddle window. -/
@[blueprint "lem:edge-time-trial"
  (title := /-- Objective error at edge times -/)
  (statement := /-- Let $N>0$, $K,\kappa\ge1$, $d=N^{-3/5}$, $L=K\kappa^2$, and $t>0$ satisfy \cref{def:edge-time}. If the reciprocal averages of $V$ and $\sigma$ differ by at most $N^{\epsilon-2/5}$ on $b+[d/L,Ld]$, the objectives differ by at most $\kappa^2 N^\epsilon/(Nt)$ on $b+[t^2/K,Kt^2]$. -/)
  (proof := /-- Square the time bounds to compare the windows and use $t^2\le\kappa^2d$. -/)
  (latexEnv := "lemma")]
private theorem trial_error_of_trace {N : ℕ} {K κ t b ε : ℝ} {V : Fin N → ℝ} {σ : Measure ℝ}
    (hn : 0 < N) (hK : 1 ≤ K) (hκ : 1 ≤ κ) (ht : 0 < t) (time : IsEdgeTime N κ t)
    (trace : ∀ w : ℝ, w - b ∈ Set.Icc ((N : ℝ) ^ (-3 / 5 : ℝ) / (K * κ ^ 2))
      (K * κ ^ 2 * (N : ℝ) ^ (-3 / 5 : ℝ)) →
      |(N : ℝ)⁻¹ * ∑ k, 1 / (w - V k) - ∫ y, 1 / (w - y) ∂σ| ≤ (N : ℝ) ^ (ε - 2 / 5))
    (w : ℝ) (hw : t ^ 2 / K ≤ w - b) (hw' : w - b ≤ K * t ^ 2) :
    |(w + t / N * ∑ k, 1 / (w - V k)) - (w + t * ∫ y, 1 / (w - y) ∂σ)| ≤
      κ ^ 2 * ((N : ℝ) ^ ε / N) / t := by
  have hN : 0 < (N : ℝ) := by positivity
  have hpow : ((N : ℝ) ^ (-3 / 10 : ℝ)) ^ 2 = (N : ℝ) ^ (-3 / 5 : ℝ) := by
    rw [← Real.rpow_mul_natCast hN.le]
    norm_num
  have hl := pow_le_pow_left₀ (by positivity) time.1 2
  have hu := pow_le_pow_left₀ ht.le time.2 2
  rw [mul_pow, hpow] at hl hu
  have h := trace w ⟨le_trans (by
    rw [div_mul_eq_div_div_swap]
    exact div_le_div_of_nonneg_right
      ((div_le_iff₀ (by positivity)).mpr (by linarith)) (by positivity)) hw,
    hw'.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu (by positivity))⟩
  rw [add_sub_add_left_eq_sub, div_eq_mul_inv t, mul_assoc, ← mul_sub, abs_mul, abs_of_pos ht]
  refine (mul_le_mul_of_nonneg_left h ht.le).trans ?_
  rw [le_div_iff₀ ht, mul_right_comm, ← sq]
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add hN, show (-3 / 5 : ℝ) + (ε - 2 / 5) = ε - 1 by ring,
    Real.rpow_sub hN, Real.rpow_one]

/-! ### Joint rigidity and center matching -/

/-- **Matching under the edge bound.** The target may differ from constant addition by the
stated row error. Both conclusions hold on one event. -/
@[blueprint "thm:measure-edge-match"
  (title := /-- Matching from bounds at the two edges -/)
  (statement := /-- Fix $C,\Phi$, $p>0$, $\kappa\ge1$ and moments. Assume \cref{def:primitive-wigner-type} and a target satisfying \cref{def:variance-profile}, both of length one, with \cref{def:edge-bound} at $b$ and $e$, and let $(b,g)$ satisfy \cref{def:right-edge}. At \cref{def:edge-time} suppose every absolute row difference from adding $t/N$ sums to at most $t/N$. For large $N$ except with probability $N^{-2}$, \cref{def:edge-rigid,def:edge-tolerance} holds and some \cref{def:edge-saddle} has $|E-e|\le AN^{1/3000}/(Nt)$ with the same uniform $A\ge1$. -/)
  (proof := /-- Use constant addition with \cref{lem:primitive-wigner-variance-profile} and locate the empirical saddle by \cref{thm:edge-saddle-bounds}. Combine \cref{thm:measure-edge-rigid,thm:edge-exterior-trace,lem:two-power-exceptions} and apply \cref{lem:matching-scales,lem:edge-time-trial,lem:matching-minima}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_measure_edge_match_le.{u, v} (C p Φ κ : ℝ) (μ : ℕ → ℝ)
    (hp : 0 < p) (hκ : 1 ≤ κ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v}
      [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
      [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ}
      {s : Matrix n n ℝ} {b g e t : ℝ},
      IsPrimitiveWignerType H P C p 1 μ → EdgeBound (varianceMatrix H P) b Φ →
      IsRightEdge (varianceMatrix H P) b g →
      IsVarianceProfile s C p 1 → EdgeBound s e Φ →
      N₀ ≤ Fintype.card n → IsEdgeTime (Fintype.card n) κ t →
      (∀ i, ∑ j, |s i j - (varianceMatrix H P i j + t / Fintype.card n)| ≤
        t / Fintype.card n) →
      let N := Fintype.card n
      P {ω | IsEdgeRigid (H ω).sortedEigenvalues b g A (edgeTolerance N) ∧
        ∃ ξ E, IsEdgeSaddle (H ω).sortedEigenvalues t ξ E ∧
          |E - e| ≤ A * (N : ℝ) ^ (1 / 3000 : ℝ) / (N * t)}ᶜ ≤
        ENNReal.ofReal ((N : ℝ) ^ (-2 : ℝ)) := by
  obtain ⟨R, hR, rig⟩ := exists_forall_measure_edgeRigid_le.{u,v} C p Φ hp
  obtain ⟨B, hB, N₁, locate⟩ := exists_forall_saddle_bounds R κ hR hκ
  obtain ⟨D, t₀, hD, ht₀, add⟩ := exists_forall_rightEdge_constantAddition.{u} C p Φ hp
  let K := max B D
  have hK : 1 ≤ K := hB.trans (le_max_left _ _)
  let A := max R (κ ^ 2 + |Φ|)
  have hRA : R ≤ A := le_max_left _ _
  have hε : (0 : ℝ) < 1 / 3000 := by norm_num
  obtain ⟨N₂, rigid⟩ := rig hε (by norm_num : (0 : ℝ) < 2 + 1) μ
  obtain ⟨N₃, trace⟩ := exists_forall_measure_exterior_trace_le.{u,v} C p Φ (K * κ ^ 2)
    (1 / 3000) (2 + 1) hp (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hκ))
    hε (by norm_num) μ
  obtain ⟨N₄, scales⟩ := eventually_atTop.mp
    (eventually_matching_scales R (by linarith : 0 < κ) (by linarith : 0 < K) ht₀)
  refine ⟨A, hR.trans hRA, (N₁ ⊔ N₂) ⊔ (N₃ ⊔ N₄ ⊔ 2), ?_⟩
  intro n Ω _ _ _ _ _ P H s b g e t hH hΦ hb hs hΦ' hN time hrow N
  simp only [sup_le_iff] at hN
  have h2 : 2 ≤ (N : ℝ) := by unfold N; exact_mod_cast hN.2.2
  obtain ⟨hn, htime⟩ := scales _ hN.2.1.2
  have hn' : Nonempty n := Fintype.card_pos_iff.mp hn
  obtain ⟨ht, ht', hgap⟩ := htime t time
  obtain ⟨x, _, -, hx, hx', -, -, rfl, -, hdet, compare⟩ :=
    add hH.isVarianceProfile hΦ hb ht (le_min_iff.mp ht').2
  have hr := rigid hH hΦ hb hN.1.2
  rw [show (1 : ℝ) / 3000 - 2 / 3 = -1999 / 3000 by norm_num] at hr
  refine (measure_mono (Set.compl_subset_compl.mpr ?_)).trans
    (measure_compl_inter_le_rpow h2 hr (trace hH hΦ hN.2.1.1))
  rintro ω ⟨hrig, htrace⟩
  change IsEdgeRigid (H ω).sortedEigenvalues b g R (edgeTolerance N) at hrig
  refine hrig.exists_saddle_of_trial_error hn ht (le_min_iff.mp ht').1 hR (by linarith)
    (by linarith) (le_max_left B D) (le_max_right B D) (Real.one_le_rpow
      (by exact_mod_cast hn) hε.le) hRA (le_max_right _ _) hgap ?_ hx hx'
    (f := fun w ↦ w + t * ∫ y, 1 / (w - y) ∂densityOfStates (varianceMatrix H P))
    hdet (compare hs hΦ' hrow) ?_
  · intro ξ E hcrit
    have h := (locate hN.1.1 time hrig hcrit).2
    exact ⟨h.1, h.2.1⟩
  exact fun _ ↦ trial_error_of_trace hn hK hκ ht time htrace

end RandomMatrix

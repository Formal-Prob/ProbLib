/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.QVE.MatrixStability
public import ProbLib.QVE.RightEdge.Defs
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType

import Architect
import ProbLib.QVE.Bounds
import ProbLib.QVE.Finite
import ProbLib.QVE.RightEdge.Estimates
import ProbLib.QVE.Shape.EdgeExpansion
import ProbLib.RandomMatrix.EdgeUniversality.EdgeSpacing
import ProbLib.RandomMatrix.EdgeUniversality.Rigidity
import ProbLib.RandomMatrix.EdgeUniversality.TopLabels
import ProbLib.RandomMatrix.LocalLaw.CountingUniform
import ProbLib.RandomMatrix.LocalLaw.FullLaw
import ProbLib.RandomMatrix.LocalLaw.RigidityEdge
import ProbLib.RandomMatrix.LocalLaw.WholeSpectrum
import ProbLib.RandomMatrix.Universality.LabelComparison

/-!
# Regularity at the right edge

Rigidity controls the first labels. The Green function estimates use the local law at
one point above the edge. A certificate there suffices for a positive lower variance
bound. For general primitivity we use the shape and gap estimates from the global bound.

## Main statements

* `RandomMatrix.exists_forall_measure_compl_isRegularAtRightEdge_le`
  bounds the exception probability.
-/

public section

open Complex Filter Matrix MeasureTheory ProbabilityTheory
open CubicEquation (errorSize)

namespace RandomMatrix

universe u v

/-- The deterministic event for comparing the first `m` labels. The label condition is
empty for `m = 0`. In the application `d = N^(-1/3)`. -/
@[blueprint "def:regular-right-edge"
  (title := /-- Regularity at the right edge -/)
  (statement := /-- For $W=(qd)^2$, require $A$ Hermitian, entries at most $qd$, all eigenvalues at most $e+W$, and each existing label $j<m$ within $W$ of $e$. At $e+3iW$ require $|G_{ij}|\le q$, $\operatorname{Im}G_{ii}\le q^2d$. -/)]
structure IsRegularAtRightEdge {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (m : ℕ) (e q d : ℝ) : Prop where
  isHermitian : A.IsHermitian
  entry : ∀ i j, ‖A i j‖ ≤ q * d
  upper : ∀ i, A.sortedEigenvalues i ≤ e + (q * d) ^ 2
  near : ∀ i : Fin (Fintype.card n), i.val < m → |A.sortedEigenvalues i - e| ≤ (q * d) ^ 2
  green : ∀ i j, ‖greenFunction A (e + (3 * (q * d) ^ 2 : ℝ) * I) i j‖ ≤ q
  im : ∀ i, (greenFunction A (e + (3 * (q * d) ^ 2 : ℝ) * I) i i).im ≤ q ^ 2 * d

/-! ### Scales and Green function estimates -/

/-- Powers of the dimension used in the deterministic estimates. -/
-- leanbrowse: supporting = powers at the edge
@[blueprint "lem:edge-dimension-powers"
  (title := /-- Relations between the edge scales -/)
  (statement := /-- For $N\ge1$, $d=N^{-1/3}$, $S=N^{2/3}$, one has $Nd^3=Sd^2=1$, $S\le N$, $1/\sqrt N\le d$, $N^{\theta-2/3}=N^\theta d^2$. -/)
  (proof := /-- Add the exponents. -/)
  (latexEnv := "lemma")]
theorem rightEdge_powers {N : ℝ} (hN : 1 ≤ N) (θ : ℝ) :
    let d := N ^ (-1 / 3 : ℝ)
    let S := N ^ (2 / 3 : ℝ)
    N * d ^ 3 = 1 ∧ S * d ^ 2 = 1 ∧ S ≤ N ∧ (√N)⁻¹ ≤ d ∧ N ^ (θ - 2 / 3) = N ^ θ * d ^ 2 := by
  have hn : 0 < N := by linarith
  dsimp
  rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_mul_natCast hn.le, mul_comm N,
    ← Real.rpow_add_one hn.ne', ← Real.rpow_add hn, ← Real.rpow_add hn,
    Real.sqrt_eq_rpow, ← Real.rpow_neg hn.le]
  refine ⟨?_, ?_, Real.rpow_le_self_of_one_le hN (by norm_num),
    Real.rpow_le_rpow_of_exponent_le hN (by norm_num), ?_⟩
  · rw [show (-1 / 3 : ℝ) * (↑(3 : ℕ)) + 1 = 0 by norm_num, Real.rpow_zero]
  · rw [show (2 / 3 : ℝ) + -1 / 3 * (↑(2 : ℕ)) = 0 by norm_num, Real.rpow_zero]
  · congr 1; push_cast; ring

/-- The local law error at height `3(qd)²` is at most `3qd`. -/
@[blueprint "lem:edge-law-error"
  (title := /-- Local law error at the reference point -/)
  (statement := /-- For $q\ge1$, $d,X>0$, $Xd=3q^2$, $v\le q^2d$ and $wq\ge1$, the error $q(\sqrt{v/X}+1/X+e(X,w))$ of \cref{def:cubic-error-size} is at most $3qd$. -/)
  (proof := /-- Each term in parentheses is at most $d$ since $wXd\ge3q$. -/)
  (latexEnv := "lemma")]
private theorem law_error_le {q d v X w : ℝ} (hq : 1 ≤ q) (hd : 0 < d) (hX : 0 < X)
    (he : X * d = 3 * q ^ 2) (h : v ≤ q ^ 2 * d) (hw : 1 ≤ w * q) :
    q * (√(v / X) + X⁻¹ + errorSize X w) ≤ 3 * q * d := by
  have h₁ : √(v / X) ≤ d := by
    rw [Real.sqrt_le_iff, div_le_iff₀ hX]
    exact ⟨hd.le, by nlinarith [congrArg (fun x ↦ x * d) he]⟩
  have h₂ : X⁻¹ ≤ d := by rw [inv_le_iff_one_le_mul₀ hX]; nlinarith
  have h₃ : errorSize X w ≤ d := by
    have hw0 := pos_of_mul_pos_left (zero_lt_one.trans_le hw) (zero_le_one.trans hq)
    refine (min_le_right _ _).trans ((inv_le_iff_one_le_mul₀ (mul_pos hw0 hX)).2 ?_)
    rw [mul_comm d, mul_assoc, he, sq, mul_left_comm, ← mul_assoc w]
    nlinarith [mul_le_mul_of_nonneg_right hw (zero_le_one.trans hq)]
  nlinarith [mul_le_mul_of_nonneg_left (show √(v / X) + X⁻¹ + errorSize X w ≤ 3 * d by
    linarith) (zero_le_one.trans hq)]

/-- Convert the entrywise error and the average imaginary part to the two Green bounds. -/
@[blueprint "lem:edge-green-event"
  (title := /-- Green bounds from the local law -/)
  (statement := /-- For a nonempty profile of \cref{def:variance-profile} with $|m_i(z)|\le\Phi$, let $\Im z=3(qd)^2$, $q\ge100$, $d>0$, $3qd\le1$, $v\le Uqd$ and $\Phi+1,6\Phi^2+\Phi^4 C_+^2 U+3\le q$. Here $v$ is the average imaginary part of the solution at $z$. If each entry error relative to its diagonal matrix is at most $3qd$, then $|G_{ij}|\le q$ and $\operatorname{Im}G_{ii}\le q^2d$. -/)
  (proof := /-- Use \cref{lem:diagonal-plus-one} for the norm. Apply \cref{lem:qve-im-upper} to the solution at $z$ by \cref{lem:flat-matrix-profile,thm:qve-solution-spec,lem:qve-solution-bounded-solution,lem:profile-finite,lem:matrix-average-im-integral}. -/)
  (latexEnv := "lemma")]
private theorem green_bounds {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [MeasurableSpace n] [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {C p Φ U q d : ℝ} {L : ℕ}
    (hs : IsVarianceProfile s C p L) (hq : 100 ≤ q) (hd : 0 < d)
    (hqΦ : Φ + 1 ≤ q) (hqU : 6 * Φ ^ 2 + Φ ^ 4 * (C.toNNReal : ℝ) ^ 2 * U + 3 ≤ q)
    (hqd : 3 * (q * d) ≤ 1) {z : ℂ} (hz : z.im = 3 * (q * d) ^ 2)
    (hb : ∀ i, ‖QVE.solution s.toKernel 0 z i‖ ≤ Φ)
    (hv : averageIm s z ≤ U * (q * d)) {G : Matrix n n ℂ}
    (h : ∀ i j, ‖(G - diagonal (QVE.solution s.toKernel 0 z)) i j‖ ≤ 3 * q * d) :
    (∀ i j, ‖G i j‖ ≤ q) ∧ ∀ i, (G i i).im ≤ q ^ 2 * d := by
  have hz0 : 0 < z.im := by rw [hz]; positivity
  refine ⟨fun i j ↦ (norm_apply_le_of_sub_diagonal hb
    ((h i j).trans (by linarith))).trans hqΦ, fun i ↦ ?_⟩
  have hp := QVE.isProfile_card_mul_of_le_div_card hs.nonneg hs.isFlat hs.symm
  have := hp.isFiniteKernel
  have hm := QVE.isSolution_solution
    (QVE.profileKernel (uniformOn Set.univ) (fun i j ↦ Fintype.card n * s i j))
    (a := 0) measurable_zero hz0
  have hi := (hm.isBoundedSolution hz0 (Φ := Φ) (by
    rw [QVE.profileKernel_uniformOn]; exact hb)).im_le hp i
  simp only [QVE.profileKernel_uniformOn] at hi
  rw [← averageIm_eq_integral s hz0] at hi
  have hdiff := ((le_abs_self _).trans (abs_im_le_norm _)).trans (h i i)
  rw [Matrix.sub_apply, diagonal_apply_eq, sub_im] at hdiff
  have hzi : z.im ≤ 3 * (q * d) := by
    rw [hz]; nlinarith [show 0 < q * d by positivity]
  have he := hi.trans (add_le_add (mul_le_mul_of_nonneg_left hzi (by positivity))
    (mul_le_mul_of_nonneg_left hv (by positivity)))
  linarith [mul_le_mul_of_nonneg_right hqU (show 0 ≤ q * d by positivity)]

/-! ### Labels and dimension thresholds -/

/-- Rigidity at two levels confines all the required eigenvalues. -/
@[blueprint "lem:edge-quantile-sandwich"
  (title := /-- Rigidity at two levels -/)
  (statement := /-- For $N,W>0$, a decreasing sequence and a probability measure with largest support point $e$, suppose the label at $e-W/2$ is at least $m$ and the errors $|\lambda_k-\tau|$ at every $\tau\in[e-W/2,e]$ with $N-k=\lceil NF(\tau)\rceil$ are at most $W/2$. Then all sequence values are at most $e+W$ and the first $m$ are within $W$ of $e$. -/)
  (proof := /-- The level at $e$ has label zero. Use monotonicity. -/)
  (latexEnv := "lemma")]
private theorem labels_near {N m : ℕ} (hN : 0 < N) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {e W : ℝ} (he : IsGreatest μ.support e) (hW : 0 < W) {lam : Fin N → ℝ} (hs : Antitone lam)
    (hl : ∃ k : Fin N, (N : ℤ) - k = ⌈N * μ.real (Set.Iic (e - W / 2))⌉ ∧ m ≤ k.val)
    (hr : ∀ τ ∈ Set.Icc (e - W / 2) e, ∀ k : Fin N,
      (N : ℤ) - k = ⌈N * μ.real (Set.Iic τ)⌉ → |lam k - τ| ≤ W / 2) :
    (∀ i, lam i ≤ e + W) ∧ ∀ i : Fin N, i.val < m → |lam i - e| ≤ W := by
  have hμ : μ.real (Set.Iic e) = 1 := by
    rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Iic).1
      (measure_mono_null (t := μ.supportᶜ) (fun _ hx hx' ↦ hx (he.2 hx'))
        Measure.measure_compl_support), ENNReal.toReal_one]
  have hu := hr e ⟨by linarith, le_rfl⟩ ⟨0, hN⟩ (by simp [hμ])
  have hupper (i : Fin N) : lam i ≤ e + W := by
    have h := hs (show (⟨0, hN⟩ : Fin N) ≤ i from Nat.zero_le _)
    linarith [(abs_le.mp hu).2]
  obtain ⟨k, hk, hkm⟩ := hl
  have hlo := (abs_le.mp (hr _ ⟨le_rfl, by linarith⟩ k hk)).1
  refine ⟨hupper, fun i hi ↦ abs_le.mpr ⟨?_, by linarith [hupper i]⟩⟩
  linarith [hs (show i ≤ k from hi.le.trans hkm)]

/-- The dimension thresholds for shape, mass and entry control are uniform. -/
@[blueprint "lem:edge-regularity-powers"
  (title := /-- Dimension thresholds at the edge -/)
  (statement := /-- For $0<\theta<1/3$ and a fixed positive radius, $q=N^\theta$ eventually reaches any fixed lower bound with $N\ge3$, $3qd\le1$ and $3(qd)^2$ is at most that radius for $d=N^{-1/3}$. -/)
  (proof := /-- Use $qd=N^{-(1/3-\theta)}$. -/)
  (latexEnv := "lemma")]
private theorem eventually_edge_scales {θ δ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1 / 3)
    (hδ : 0 < δ) (B : ℝ) :
    ∀ᶠ N : ℝ in atTop, 3 ≤ N ∧ B ≤ N ^ θ ∧ 3 * (N ^ θ * N ^ (-1 / 3 : ℝ)) ≤ 1 ∧
      3 * (N ^ θ * N ^ (-1 / 3 : ℝ)) ^ 2 ≤ δ := by
  have h := tendsto_rpow_neg_atTop (sub_pos.mpr hθ1)
  filter_upwards [eventually_ge_atTop 3, (tendsto_rpow_atTop hθ).eventually_ge_atTop B,
    h.eventually (gt_mem_nhds (show 0 < min 1 δ / 3 by positivity))] with N hn hb hx
  have hn0 : 0 < N := by linarith
  rw [show -(1 / 3 - θ) = θ + -1 / 3 by ring, Real.rpow_add hn0] at hx
  have ht := lt_min_iff.mp ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hx)
  have hp : 0 < N ^ θ * N ^ (-1 / 3 : ℝ) := by positivity
  exact ⟨hn, hb, by linarith [ht.1], by nlinarith [ht.1, ht.2]⟩

/-- The reference height lies in the domain of the local law with exponent $1/3$. -/
@[blueprint "lem:right-edge-point"
  (title := /-- Height of the reference point -/)
  (statement := /-- For $N,q\ge1$, $d=N^{-1/3}$ and $z=e+3i(qd)^2$, one has $\Re z=e$ and $\Im z=3(qd)^2\ge N^{-1+1/3}$. -/)
  (proof := /-- Use $d^2=N^{-2/3}$ from \cref{lem:edge-dimension-powers}. -/)
  (latexEnv := "lemma")]
private theorem rightEdge_point {N q : ℝ} (hn : 1 ≤ N) (hq1 : 1 ≤ q) (e : ℝ) :
    let d := N ^ (-1 / 3 : ℝ)
    let z : ℂ := e + (3 * (q * d) ^ 2 : ℝ) * I
    z.re = e ∧ z.im = 3 * (q * d) ^ 2 ∧ N ^ (-1 + 1 / 3 : ℝ) ≤ z.im := by
  intro d z
  have hd : 0 < d := by unfold d; positivity
  have hz : z.im = 3 * (q * d) ^ 2 := by simp only [z, add_im, ofReal_im, zero_add,
    im_ofReal_mul, I_im, mul_one]
  have hre : z.re = e := by
    simp only [z, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  refine ⟨hre, hz, ?_⟩
  rw [show (-1 + 1 / 3 : ℝ) = 0 - 2 / 3 by ring, (rightEdge_powers hn 0).2.2.2.2,
    Real.rpow_zero, one_mul, hz]
  change d ^ 2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hq1 hd.le]

/-- The regular event needs a solution bound only at the Green function test point. -/
@[blueprint "lem:edge-regular-of-estimates"
  (title := /-- Construction of the regular event -/)
  (statement := /-- Let $W=(qd)^2$, $z=e+3iW$, $X=N\Im z$, $Nd^3=1$. Assume the profile, solution and scale bounds of \cref{lem:edge-green-event} with $U\le q$, and $wq\ge1$. Suppose $A$ is Hermitian with entries at most $qd$ in modulus, spectrum below or at $e+W$ and labels $j<m$ within $W$ of $e$. If the entry errors of $G_A(z)$ are bounded by the expression in \cref{lem:edge-law-error}, then \cref{def:regular-right-edge} holds. -/)
  (proof := /-- Use $Xd=3q^2$ in \cref{lem:edge-law-error}, then apply \cref{lem:edge-green-event}. -/)
  (latexEnv := "lemma")]
private theorem isRegularAtRightEdge_of_estimates {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [MeasurableSpace n] [DiscreteMeasurableSpace n] {s : Matrix n n ℝ}
    {C p Φ e U q d w : ℝ} {L m : ℕ} {A : Matrix n n ℂ} (hs : IsVarianceProfile s C p L)
    (hq : 100 ≤ q) (hd : 0 < d)
    (hd3 : Fintype.card n * d ^ 3 = 1) (hx : 3 * (q * d) ≤ 1) (hqU : U ≤ q)
    (hqΦ : Φ + 1 ≤ q) (hqK : 6 * Φ ^ 2 + Φ ^ 4 * (C.toNNReal : ℝ) ^ 2 * U + 3 ≤ q)
    (hA : A.IsHermitian) (hentry : ∀ i j, ‖A i j‖ ≤ q * d) :
    let W := (q * d) ^ 2
    let z : ℂ := e + (3 * W : ℝ) * I
    let X := Fintype.card n * z.im
    let v := averageIm s z
    (∀ i, ‖QVE.solution s.toKernel 0 z i‖ ≤ Φ) → v ≤ U * (q * d) → 1 ≤ w * q →
    ((∀ i, A.sortedEigenvalues i ≤ e + W) ∧
      ∀ i : Fin (Fintype.card n), i.val < m → |A.sortedEigenvalues i - e| ≤ W) →
    (∀ i j, ‖(greenFunction A z - diagonal (QVE.solution s.toKernel 0 z)) i j‖ ≤
      q * (√(v / X) + X⁻¹ + errorSize X w)) → IsRegularAtRightEdge A m e q d := by
  intro W z X v hb hv hw hlabels hlaw
  have hq1 : 1 ≤ q := by linarith
  have hz : z.im = 3 * (q * d) ^ 2 := by
    simp only [z, W, add_im, ofReal_im, zero_add, im_ofReal_mul, I_im, mul_one]
  have hz0 : 0 < z.im := by rw [hz]; positivity
  have hX : X * d = 3 * q ^ 2 := by
    unfold X
    rw [hz]; linear_combination 3 * q ^ 2 * hd3
  have herror := law_error_le hq1 hd (by unfold X; positivity) hX
    (hv.trans (by rw [sq, mul_assoc]; gcongr)) hw
  have hG := green_bounds hs hq hd hqΦ hqK hx hz hb hv (G := greenFunction A z)
    fun i j ↦ (hlaw i j).trans herror
  exact ⟨hA, hentry, hlabels.1, hlabels.2, hG.1, hG.2⟩

/-! ### The bound at the edge -/

/-- A certificate bounds the edge scale and the local law parameters just above the edge. -/
-- leanbrowse: supporting = inputs to Gaussian comparison
@[blueprint "lem:right-edge-scale-upper"
  (title := /-- Scale and vertical estimates at the right edge -/)
  (statement := /-- Fix $C,\Phi$ and $p>0$. There is $A\ge1$ such that for every nonempty profile satisfying \cref{def:variance-profile,def:edge-bound} at $e$ with $L=1$, some scale $\gamma\le A$ satisfies \cref{def:right-edge}. The solution is bounded by $\Phi+1$ above $\{e\}$ in \cref{def:matrix-solution-bounded-on}. For $\Re z=e$, $0<\Im z\le1$, one has $|z|\le2\sqrt C+1$, $\omega(z)\ge1/A$ and $v(z)\le A\sqrt{\Im z}$ in \cref{def:matrix-critical-scale,def:matrix-average-im}. -/)
  (proof := /-- Apply \cref{thm:edge-estimates}. By \cref{lem:matrix-density-of-states-support,lem:flat-row-sum}, $|e|\le2\sqrt C$. Restrict the solution bound to the vertical line and set $\Re z=e$ in the estimate for $v$. -/)
  (latexEnv := "lemma")]
theorem exists_forall_rightEdge_line (C p Φ : ℝ) (hp : 0 < p) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [Nonempty n] {s : Matrix n n ℝ} {e : ℝ},
      IsVarianceProfile s C p 1 → EdgeBound s e Φ →
      (∃ γ, IsRightEdge s e γ ∧ γ ≤ A) ∧ SolutionBoundedOn s {e} (Φ + 1) ∧
      ∀ z : ℂ, z.re = e → 0 < z.im → z.im ≤ 1 →
        ‖z‖ ≤ 2 * √C + 1 ∧ 1 / A ≤ criticalScale s z ∧ averageIm s z ≤ A * √z.im := by
  obtain ⟨A, δ, hA, hδ, edge⟩ := exists_forall_estimates_of_edgeBound.{u} C p Φ hp
  refine ⟨A, hA, ?_⟩
  intro n _ _ _ _ _ s e hs hb
  obtain ⟨strip, ⟨γ, he, -, hg, -⟩, -, bounds⟩ := edge hs hb
  refine ⟨⟨γ, he, hg⟩, fun w hw ↦ strip w ?_, fun z hre hz hz1 ↦ ?_⟩
  · exact (sub_le_self e hδ.le).trans_eq (Set.mem_singleton_iff.mp hw).symm
  have hm := densityOfStates_compl_Icc_of_sum_le hs.nonneg hs.isFlat.sum_le
  have he' := Measure.support_subset_of_isClosed isClosed_Icc (mem_ae_iff.mpr hm) he.isGreatest.1
  have hzR : ‖z‖ ≤ 2 * √C + 1 := by
    refine (norm_le_abs_re_add_abs_im z).trans ?_
    rw [hre, abs_of_pos hz]
    exact add_le_add (abs_le.mpr he') hz1
  obtain ⟨hw, hv, -⟩ := bounds z ((sub_le_self e hδ.le).trans_eq hre.symm) hz
  exact ⟨hzR, hw, by simpa only [hre, sub_self, abs_zero, zero_add] using hv⟩

/-- A single certificate controls the exceptional probability for a positive variance floor. -/
@[blueprint "lem:regularity-of-edge-bound"
  (title := /-- Regularity from an edge certificate -/)
  (statement := /-- Fix $C,\Phi,m,\mu$, $p,D>0$ and $0<\theta<1/3$. Under \cref{def:primitive-wigner-type,def:edge-bound} with $L=1$, for all large $N$ the event of \cref{def:regular-right-edge} at $e$ with $q=N^\theta$ and $d=N^{-1/3}$ fails with probability at most $N^{-D}$. -/)
  (proof := /-- Use \cref{lem:primitive-wigner-variance-profile,lem:right-edge-scale-upper} at the point of \cref{lem:right-edge-point,lem:edge-regularity-powers}. Apply \cref{thm:local-law-whole-spectrum} on this line and edge rigidity with \cref{lem:edge-rigid-leading,lem:sorted-eigenvalues-antitone}. Combine with \cref{lem:wigner-entries-small,lem:edge-dimension-powers,lem:edge-regular-of-estimates} and sum the exceptions by \cref{lem:three-exceptions,lem:three-exception-powers}. -/)
  (latexEnv := "lemma")]
private theorem regularity_of_edgeBound (C p Φ : ℝ) (m : ℕ) (hp : 0 < p)
    {θ D : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1 / 3) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω}
      {H : Ω → Matrix n n ℂ} {e : ℝ}, IsPrimitiveWignerType H P C p 1 μ →
      EdgeBound (varianceMatrix H P) e Φ → N₀ ≤ Fintype.card n →
      P {ω | IsRegularAtRightEdge (H ω) m e ((Fintype.card n : ℝ) ^ θ)
        ((Fintype.card n : ℝ) ^ (-1 / 3 : ℝ))}ᶜ ≤
          ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  let R := 2 * √C + 1
  let M := Φ + 1
  obtain ⟨A, hA, edge⟩ := exists_forall_rightEdge_line.{u} C p Φ hp
  obtain ⟨B, hB, rig⟩ := exists_forall_measure_edgeRigid_le.{u,v} C p Φ hp
  have hD' : 0 < D + 1 := by positivity
  obtain ⟨N₁, entries⟩ := exists_forall_measure_entries_le.{u,v} C p 1 hθ hD' μ
  obtain ⟨N₂, rigid⟩ := rig hθ hD' μ
  obtain ⟨N₃, law⟩ := exists_forall_localLaw.{u,v} C p M R 1
    (γ := 1 / 3) (by norm_num) hθ hD' μ
  let U := A * √3
  let K := 6 * M ^ 2 + M ^ 4 * (C.toNNReal : ℝ) ^ 2 * U + 3
  obtain ⟨N₄, scales⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
    (eventually_edge_scales hθ hθ1 one_pos (max (max 100 (M + 1)) (max K (max U A)))))
  obtain ⟨N₅, leading⟩ := eventually_atTop.mp
    (eventually_abs_sub_le_of_isEdgeRigid hB m hθ (show θ < 2 * θ by linarith))
  refine ⟨max (max N₁ N₂) (max N₃ (max N₄ N₅)), ?_⟩
  intro n Ω _ _ _ _ _ P H e hH hb hN
  simp only [max_le_iff] at hN
  obtain ⟨hn, hlarge, hx, hy1⟩ := scales _ hN.2.2.1
  simp only [max_le_iff] at hlarge
  obtain ⟨⟨hq, hqM⟩, hqK, hqU, hqA⟩ := hlarge
  let N : ℝ := Fintype.card n
  let q := N ^ θ
  let d := N ^ (-1 / 3 : ℝ)
  let z : ℂ := e + (3 * (q * d) ^ 2 : ℝ) * I
  have hn1 : 1 ≤ N := by unfold N; linarith
  have hq1 : 1 ≤ q := hA.trans hqA
  have hd : 0 < d := by unfold d; positivity
  have hn0 : 0 < Fintype.card n := by
    unfold N at hn1
    exact_mod_cast (zero_lt_one.trans_le hn1)
  have : Nonempty n := Fintype.card_pos_iff.mp hn0
  have hs := hH.isVarianceProfile
  obtain ⟨⟨γ, he, -⟩, line, bounds⟩ := edge hs hb
  obtain ⟨hre, hz, hy⟩ := rightEdge_point hn1 hq1 e
  change z.re = e at hre
  change z.im = 3 * (q * d) ^ 2 at hz
  have hz0 : 0 < z.im := by rw [hz]; positivity
  obtain ⟨hzR, hw, hv⟩ := bounds z hre hz0 (hz.trans_le hy1)
  rw [hz, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity), ← mul_assoc] at hv
  rw [← hre] at line
  have hA0 := zero_lt_one.trans_le hA
  have hcrit := ((div_le_iff₀ hA0).mp hw).trans
    (mul_le_mul_of_nonneg_left hqA ((one_div_pos.mpr hA0).le.trans hw))
  -- Only the entrywise part of the local law is needed.
  have hprob := law hH hN.2.1 line hy hzR (y := fun _ ↦ 0) (by simp)
  refine (measure_compl_le_of_forall (entries hH hN.1.1) (rigid hH hb he hN.1.2) hprob
    (A := {ω | IsRegularAtRightEdge (H ω) m e q d}) fun ω hentry hrig hlaw ↦ ?_).trans
      (three_ofReal_rpow_le hn)
  obtain ⟨hd3, -, -, hsd, -⟩ := rightEdge_powers hn1 θ
  refine isRegularAtRightEdge_of_estimates hs hq hd hd3 hx hqU hqM hqK
    (hH.isWignerType.isHermitian ω) (fun i j ↦ (hentry i j).trans ?_)
    (line z rfl hz0) hv hcrit ?_ hlaw.1
  · rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hsd (zero_le_one.trans hq1)
  -- Label zero controls the full spectrum even when m = 0.
  have near (k : Fin (Fintype.card n)) (hk : k.val ≤ m) :
      |e - (H ω).sortedEigenvalues k| ≤ (q * d) ^ 2 := by
    have h := leading _ hN.2.2.2 hrig k hk
    rw [(rightEdge_powers hn1 (2 * θ)).2.2.2.2, mul_comm 2, Real.rpow_mul (by positivity),
      Real.rpow_two, ← mul_pow] at h
    exact h
  refine ⟨fun i ↦ ?_, fun i hi ↦ (abs_sub_comm _ _).trans_le (near i hi.le)⟩
  have htop := (abs_le.mp (near ⟨0, hn0⟩ (Nat.zero_le _))).1
  exact (sortedEigenvalues_antitone _ (show (⟨0, hn0⟩ : Fin _) ≤ i from Nat.zero_le _)).trans
    (by linarith only [htop])

/-! ### Regularity for general primitivity -/

/-- A single event controls the top labels and the Green function above the right edge. -/
@[blueprint "prop:right-edge-regularity"
  (title := /-- Regularity at the right edge with overwhelming probability -/)
  (statement := /-- For fixed $C,p,\Phi,L,m,\mu$, $0<\theta<1/3$ and $D>0$, let $H$ satisfy \cref{def:primitive-wigner-type}. Assume either \cref{def:matrix-solution-bounded} with $e$ the largest support point, or $L=1$ and \cref{def:edge-bound} at $e$. For all sufficiently large $N$, \cref{def:regular-right-edge} holds with $q=N^\theta,d=N^{-1/3}$ except with probability at most $N^{-D}$. -/)
  (proof := /-- For the certificate use \cref{lem:regularity-of-edge-bound}. Otherwise use \cref{lem:primitive-wigner-bounded-solution,lem:matrix-shape-data,lem:edge-comparison-shape,lem:edge-comparison-label} at $x=qd$. Apply \cref{thm:rigidity-extreme-edge,lem:edge-quantile-sandwich,lem:sorted-eigenvalues-antitone} and \cref{thm:local-law-gap,lem:matrix-average-im-pos,lem:edge-regular-of-estimates} at $e+3ix^2$. Use \cref{lem:edge-regularity-powers,lem:edge-dimension-powers,lem:right-edge-point} for the scales and \cref{lem:wigner-entries-small,lem:three-exceptions,lem:three-exception-powers} for the union bound. -/)
  (latexEnv := "proposition")]
theorem exists_forall_measure_compl_isRegularAtRightEdge_le (C p Φ : ℝ) (L m : ℕ)
    {θ D : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1 / 3) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n]
      [MeasurableSpace n] [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω}
      {H : Ω → Matrix n n ℂ} {e : ℝ}, IsPrimitiveWignerType H P C p L μ →
      ((SolutionBoundedBy (varianceMatrix H P) Φ ∧
        IsGreatest (densityOfStates (varianceMatrix H P)).support e) ∨
        (L = 1 ∧ EdgeBound (varianceMatrix H P) e Φ)) → N₀ ≤ Fintype.card n →
      P {ω | IsRegularAtRightEdge (H ω) m e ((Fintype.card n : ℝ) ^ θ)
        ((Fintype.card n : ℝ) ^ (-1 / 3 : ℝ))}ᶜ ≤
          ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  by_cases hp : 0 < p
  case neg => exact ⟨0, fun hH ↦ (hp hH.isUniformlyPrimitive.pos).elim⟩
  obtain ⟨N₀, localReg⟩ := regularity_of_edgeBound.{u,v} C p Φ m hp hθ hθ1 hD μ
  have hD' : 0 < D + 1 := by linarith
  obtain ⟨δ, B, hδ, hB, shape⟩ := exists_forall_isShapeData_averageIm.{u} C p Φ L
  obtain ⟨U, c, -, hc, edge⟩ := QVE.exists_forall_rightEdge_shape hδ hB
  obtain ⟨ρ, hρ, rig⟩ := exists_forall_abs_sortedEigenvalues_sub_le_of_extreme_edge.{u,v} C p Φ L
  obtain ⟨ε, hε, law⟩ := exists_forall_localLaw_of_gap.{u,v} C p Φ L
  obtain ⟨N₁, h₁⟩ := exists_forall_measure_entries_le.{u,v} C p L hθ hD' μ
  obtain ⟨N₂, h₂⟩ := rig hθ hD' μ
  obtain ⟨N₃, h₃⟩ := law (by norm_num : (0 : ℝ) < 1 / 3) hθ hD' μ
  let K := 6 * Φ ^ 2 + Φ ^ 4 * (C.toNNReal : ℝ) ^ 2 * U + 3
  obtain ⟨N₄, h₄⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    (eventually_edge_scales hθ hθ1 (lt_min hδ hρ)
      (max (max 100 (Φ + 1)) (max K (max U (8 * B * m / c))))))
  refine ⟨max N₀ (max (max N₁ N₂) (max N₃ N₄)), ?_⟩
  intro n Ω _ _ _ _ _ P H e hH hbound hN
  simp only [max_le_iff] at hN
  obtain ⟨hN₀, ⟨hN₁, hN₂⟩, hN₃, hN₄⟩ := hN
  rcases hbound with ⟨hb, he⟩ | ⟨rfl, hb⟩
  case inr => exact localReg hH hb hN₀
  obtain ⟨hn, hq', hx, hmin⟩ := h₄ _ hN₄
  obtain ⟨hxδ, hxρ⟩ := le_min_iff.mp hmin
  simp only [max_le_iff] at hq'
  obtain ⟨⟨hq, hqΦ⟩, hqK, hqU, hqm⟩ := hq'
  let N : ℝ := Fintype.card n
  let q := N ^ θ
  let d := N ^ (-1 / 3 : ℝ)
  have hn0 : 0 < N := by unfold N; linarith
  have hd : 0 < d := by unfold d; positivity
  change 100 ≤ q at hq
  have hq1 : 1 ≤ q := by linarith
  have hx0 : 0 < q * d := by positivity
  have hN0 : 0 < Fintype.card n := by unfold N at hn0; exact_mod_cast hn0
  have : Nonempty n := Fintype.card_pos_iff.mp hN0
  obtain ⟨hd3, -, -, hsd, hrpow⟩ := rightEdge_powers (show 1 ≤ N by unfold N; linarith) θ
  have hs := hH.isVarianceProfileWithBoundedSolution hb
  have hshape := shape hs
  obtain ⟨hv, hl⟩ := edge hshape he hx0 hxδ
  have hlabel := exists_rightEdge_label hshape hN0 hc hx0 hl (m := m) (by
    calc 8 * B * m ≤ q * c := (div_le_iff₀ hc).mp hqm
      _ ≤ q ^ 3 * c := by gcongr; exact le_self_pow₀ hq1 (by norm_num)
      _ = N * c * (q * d) ^ 3 := by
        change N * d ^ 3 = 1 at hd3
        rw [mul_pow]; linear_combination -q ^ 3 * c * hd3)
  let z : ℂ := e + (3 * (q * d) ^ 2 : ℝ) * I
  obtain ⟨hre, hz, hy⟩ := rightEdge_point (show 1 ≤ N by linarith) hq1 e
  change z.re = e at hre
  change z.im = 3 * (q * d) ^ 2 at hz
  have hg : ∀ t ∈ Set.Ioo e (e + 1), t ∉ (densityOfStates (varianceMatrix H P)).support :=
    fun t ht ht' ↦ (he.2 ht').not_gt ht.1
  have hprob := h₃ hH hb hN₃ (z := z) hy (lt_add_one e).le hg
    ((sub_le_self e hε.le).trans_eq hre.symm)
    (hre.trans_le ((lt_add_one e).le.trans (le_add_of_nonneg_right hε.le)))
    (y := fun _ ↦ 0) (by simp)
  refine (measure_compl_le_of_forall (h₁ hH hN₁) (h₂ hH hb hN₂) hprob
    (A := {ω | IsRegularAtRightEdge (H ω) m e q d}) fun ω hentry hrig hlaw ↦ ?_).trans
      (three_ofReal_rpow_le hn)
  have hr : N ^ (θ - 2 / 3) ≤ (q * d) ^ 2 / 2 := by
    rw [hrpow, mul_pow]
    change q * d ^ 2 ≤ q ^ 2 * d ^ 2 / 2
    nlinarith [mul_le_mul_of_nonneg_right (show 2 * q ≤ q ^ 2 by nlinarith) (sq_nonneg d)]
  change 3 * (q * d) ^ 2 ≤ ρ at hxρ
  have hz0 : 0 < z.im := by rw [hz]; positivity
  have hw := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (averageIm_pos (varianceMatrix H P) hz0).le : (1 : ℝ) ≤ _) hq1
  refine isRegularAtRightEdge_of_estimates hs.toIsVarianceProfile hq hd hd3 hx hqU hqΦ hqK
    (hH.isWignerType.isHermitian ω) (fun i j ↦ (hentry i j).trans ?_)
    (hb z hz0) hv hw ?_ ?_
  · rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hsd (zero_le_one.trans hq1)
  · refine labels_near hN0 he (by positivity) (sortedEigenvalues_antitone _) hlabel ?_
    intro τ hτ k hk
    exact ((hrig τ k hk).1 e he (by linarith only [hτ.1, hxρ, hρ]) hτ.2).trans hr
  · simpa only [add_sub_cancel_left, min_self, Real.one_rpow] using hlaw.1

end RandomMatrix

end

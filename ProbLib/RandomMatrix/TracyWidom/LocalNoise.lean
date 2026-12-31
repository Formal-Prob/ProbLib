/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.TracyWidom.NoiseMoments

import Architect
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import ProbLib.Analysis.LpNormBound

/-!
# Local approximation by the driving path

The noise path converges locally uniformly in probability to the scaled Brownian path.
On bounded intervals the degrees tend uniformly to infinity. This makes the centered
transport errors small in mean square, while the bias estimate controls their means.
The last unmatched half increment is bounded by the modulus of continuity of the path.

## Tags

Brownian motion, soft edge, convergence in probability
-/

public section

noncomputable section

open Airy Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace RandomMatrix.HermiteCoupling

variable {β : ℝ} {N i : ℕ} {T : ℕ → ℝ → ℝ}

variable {C R u ε : ℝ} {J : ℕ}

/-! ### Scaled transport errors -/

/-- Error of the normal approximation to a radius. Beyond the interior only the linear term
remains. -/
@[blueprint "def:tw-residual"
  (title := /-- Transport error -/)
  (statement := /-- Write $E_i=V_i-Z_{2i+1}/\sqrt2$ using \cref{def:tw-edge-noise,def:tw-normal}. -/)]
private def residual (T : ℕ → ℝ → ℝ) (β : ℝ) (N i : ℕ) (b : C(ℝ≥0, ℝ)) : ℝ :=
  radius T β N i b - normal N (2 * i + 1) b / √2

/-- The transport errors are independent within a row. -/
@[blueprint "lem:tw-residual-indep"
  (title := /-- Independent errors -/)
  (statement := /-- Under \cref{def:tw-transport-data}, the first $N$ variables in \cref{def:tw-residual} are independent and measurable under \cref{def:tw-wiener}. -/)
  (proof := /-- Apply \cref{lem:tw-odd-noise} with the degrees from \cref{def:tw-degrees}. -/)
  (latexEnv := "lemma")]
private lemma residual_indep (ht : IsChiTransport T C) (β : ℝ) (N : ℕ) :
    iIndepFun (fun i : Fin N ↦ residual T β N i.val) wienerReal ∧
      ∀ i < N, Measurable (residual T β N i) := by
  let f (i : ℕ) (z : ℝ) :=
    (if i + 1 < N then T (degrees β N i) z - √(degrees β N i : ℝ) else 0) - z / √2
  refine iIndepFun_odd N f fun i ↦ Measurable.sub ?_ (measurable_id.div_const _)
  split
  · exact (ht.meas _).sub measurable_const
  · exact measurable_const

/-- Subtracting the linear term preserves the bias and leaves a square-integrable error. -/
@[blueprint "lem:tw-residual-bias"
  (title := /-- Error bias -/)
  (statement := /-- Under \cref{def:tw-transport-data} for $\beta=1,2$ and $i<N$, \cref{def:tw-residual} is in $L^2$ with absolute mean at most $(2C+1)/\sqrt{N-i}$ under \cref{def:tw-wiener}. -/)
  (proof := /-- Subtract \cref{def:tw-normal} scaled by $1/\sqrt2$ from \cref{def:tw-edge-noise} using \cref{lem:tw-normal-law,lem:tw-radius-stats,lem:tw-wiener-prob}. -/)
  (latexEnv := "lemma")]
private lemma residual_bias (ht : IsChiTransport T C) (hβ : β = 1 ∨ β = 2) (hi : i < N) :
    MemLp (residual T β N i) 2 wienerReal ∧
    |∫ b, residual T β N i b ∂wienerReal| ≤ (2 * C + 1) / √((N - i : ℕ) : ℝ) := by
  obtain ⟨hL, _, hb⟩ := radius_moment_bounds ht hβ hi
  have hz := hasLaw_normal (Nat.zero_lt_of_lt hi) (2 * i + 1)
  have hZ : MemLp (normal N (2 * i + 1)) 2 wienerReal :=
    hz.memLp_comp (memLp_id_gaussianReal' _ (by norm_num))
  have hZ' : MemLp (fun b ↦ normal N (2 * i + 1) b / √2) 2 wienerReal := by
    simp_rw [div_eq_mul_inv]
    exact hZ.mul_const _
  refine ⟨(hL.mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)).sub hZ', ?_⟩
  unfold residual
  rw [integral_sub (hL.integrable (by norm_num)) (hZ'.integrable (by norm_num)),
    integral_div, hz.integral_eq, integral_id_gaussianReal, zero_div, sub_zero]
  exact hb

/-- Small scalar mean square error gives a small norm at any interior site. -/
@[blueprint "lem:tw-residual-norm"
  (title := /-- Error norm -/)
  (statement := /-- Under \cref{def:tw-transport-data} for $\beta=1,2$, $i+1<N$, if the scalar mean square error at \cref{def:tw-degrees} is at most $v^2$, $v\ge0$, the $L^2$ norm of \cref{def:tw-residual} under \cref{def:tw-wiener} is at most $v$. -/)
  (proof := /-- Transfer \cref{def:tw-normal} by \cref{lem:tw-normal-law} in \cref{def:tw-edge-noise} and use \cref{lem:tw-residual-bias,lem:moment-norm}. -/)
  (latexEnv := "lemma")]
private lemma residual_norm (ht : IsChiTransport T C) (hβ : β = 1 ∨ β = 2) (hi : i + 1 < N)
    {v : ℝ} (hv : 0 ≤ v)
    (he : (∫ z, (T (degrees β N i) z - √(degrees β N i : ℝ) - z / √2) ^ 2
      ∂gaussianReal 0 1) ≤ v ^ 2) :
    lpNorm (residual T β N i) 2 wienerReal ≤ v := by
  have hL := (residual_bias ht hβ (show i < N by omega)).1
  have heq := lpNorm_natCast_pow (p := 2) (f := residual T β N i) (P := wienerReal)
    (by decide) (by simpa using hL)
  norm_num [Real.norm_eq_abs, sq_abs] at heq
  apply le_of_sq_le_sq _ hv
  rw [heq]
  let d := degrees β N i
  have hz := hasLaw_normal (Nat.zero_lt_of_lt hi) (2 * i + 1)
  simp only [residual, radius, hi, ite_true]
  refine le_trans ?_ he
  exact (hz.integral_comp (f := fun z ↦ (T d z - √(d : ℝ) - z / √2) ^ 2)
    (by have := ht.meas d; fun_prop)).le

/-- Before the midpoint each scaled bias is at most a constant times the squared mesh. -/
@[blueprint "lem:tw-small-bias"
  (title := /-- Bias per site -/)
  (statement := /-- Under \cref{def:tw-transport-data} for $\beta=1,2$ and $2i<N$, $\sqrt h\lvert\mathbb E E_i\rvert\le2(2C+1)h^2$ for \cref{def:tw-residual,def:tw-mesh,def:tw-wiener}. -/)
  (proof := /-- Square the scale factor of \cref{lem:tw-residual-bias} using \cref{lem:tw-mesh-pos,lem:tw-mesh-unit}. -/)
  (latexEnv := "lemma")]
private lemma small_bias (ht : IsChiTransport T C) (hβ : β = 1 ∨ β = 2) (hi : 2 * i < N) :
    √(mesh N) * |∫ b, residual T β N i b ∂wienerReal| ≤ 2 * (2 * C + 1) * mesh N ^ 2 := by
  have hN : 0 < N := by omega
  have hh := mesh_pos hN
  have hn : 0 < N - i := by omega
  have hs : √(mesh N) / √((N - i : ℕ) : ℝ) ≤ 2 * mesh N ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, Real.sq_sqrt hh.le, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
    have hl : (N : ℝ) ≤ 4 * ((N - i : ℕ) : ℝ) := by
      exact_mod_cast (show N ≤ 4 * (N - i) by omega)
    nlinarith only [congrArg (fun z ↦ z * mesh N) (mul_mesh_cube hN),
      mul_le_mul_of_nonneg_right hl (show 0 ≤ mesh N ^ 4 by positivity)]
  refine (mul_le_mul_of_nonneg_left (residual_bias ht hβ (by omega : i < N)).2
    (Real.sqrt_nonneg _)).trans ?_
  have := ht.nonneg
  convert mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * C + 1 by positivity) using 1 <;> ring

/-- The number of sites in a compact interval eventually lies below half the row. -/
@[blueprint "lem:tw-local-length"
  (title := /-- Sites on a compact interval -/)
  (statement := /-- For $R>0$ eventually $J=\lfloor R/h\rfloor$ satisfies $2J<N$ and $Jh\le R$ for \cref{def:tw-mesh}. -/)
  (proof := /-- Use \cref{lem:tw-mesh-pos,lem:tw-mesh-limit,lem:tw-mesh-unit} to get $2Rh^2<1=Nh^3$. -/)
  (latexEnv := "lemma")]
private lemma local_length (hR : 0 < R) :
    ∀ᶠ N in atTop, 2 * ⌊R / mesh N⌋₊ < N ∧ (⌊R / mesh N⌋₊ : ℝ) * mesh N ≤ R := by
  have ht : Tendsto (fun N ↦ 2 * R * mesh N ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_mesh.pow 2).const_mul (2 * R)
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds zero_lt_one)] with N hN hs
  have hh := mesh_pos hN
  have hj := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hR.le hh.le))
  refine ⟨?_, hj⟩
  have hl : 2 * (⌊R / mesh N⌋₊ : ℝ) < N := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ mesh N ^ 3 by positivity)
    nlinarith only [hs, mul_mesh_cube hN, mul_le_mul_of_nonneg_right hj (sq_nonneg (mesh N))]
  exact_mod_cast hl

/-- The deterministic part of the accumulated error vanishes on compact intervals. -/
@[blueprint "lem:tw-local-bias"
  (title := /-- Local prefix means -/)
  (statement := /-- Under \cref{def:tw-transport-data} for $\beta=1,2$, $2J<N$, $Jh\le R$, the absolute mean of every prefix of \cref{def:tw-residual} through $J$ scaled by $\sqrt h$ is at most $2(2C+1)Rh$ for \cref{def:tw-mesh,def:tw-wiener}. -/)
  (proof := /-- Sum \cref{lem:tw-small-bias}. -/)
  (latexEnv := "lemma")]
private lemma local_bias (ht : IsChiTransport T C) (hβ : β = 1 ∨ β = 2) (hJ : 2 * J < N)
    (hR : (J : ℝ) * mesh N ≤ R) (l : ℕ) (hl : l ≤ J) :
    √(mesh N) * |∑ i ∈ range l, ∫ b, residual T β N i b ∂wienerReal| ≤
      2 * (2 * C + 1) * R * mesh N := by
  have hh : 0 ≤ mesh N := by unfold mesh; positivity
  have := ht.nonneg
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (s := range l) fun i hi ↦
    small_bias ht hβ (show 2 * i < N by have := mem_range.mp hi; omega)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  have hlR := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hh).trans hR
  convert mul_le_mul_of_nonneg_right hlR (show 0 ≤ 2 * (2 * C + 1) * mesh N by positivity)
    using 1 <;> ring

/-- Every scaled prefix of transport errors on a fixed compact interval is small in probability. -/
@[blueprint "lem:tw-local-max"
  (title := /-- Local error maximum -/)
  (statement := /-- Under \cref{def:tw-transport-data}, $\beta=1,2$, for $R,u,\varepsilon>0$, eventually the \cref{def:tw-wiener} probability that $\sqrt h\lvert S_E(k)\rvert$ reaches $u$ for some $k\le\lfloor R/h\rfloor$ is below $\varepsilon$, using \cref{def:tw-prefix,def:tw-residual,def:tw-mesh}. -/)
  (proof := /-- By \cref{lem:tw-mesh-pos,lem:tw-local-length,lem:tw-degree-lower}, \cref{def:tw-degrees} grow uniformly. Use \cref{lem:tw-residual-norm,lem:tw-residual-bias,lem:tw-residual-indep,lem:tw-local-bias,lem:tw-mesh-limit} in \cref{lem:tw-block-max} at order two with \cref{lem:tw-wiener-prob}. -/)
  (latexEnv := "lemma")]
private lemma local_max (ht : IsChiTransport T C) (hβ : β = 1 ∨ β = 2)
    (hR : 0 < R) (hu : 0 < u) (hε : 0 < ε) :
    ∀ᶠ N in atTop, wienerReal.real {b | ∃ k ≤ ⌊R / mesh N⌋₊,
      u ≤ √(mesh N) * |prefixSum (residual T β N) k b|} < ε := by
  have htiny : Tendsto (fun v : ℝ ↦ (2 * 4 ^ 1 * √R * v / (u / 2)) ^ (2 * 1 : ℕ))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun v : ℝ ↦ (2 * 4 ^ 1 * √R * v / (u / 2)) ^ (2 * 1 : ℕ)) := by
      fun_prop
    have h := hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)
    rw [ContinuousWithinAt, mul_zero, zero_div, zero_pow (by decide)] at h
    exact h
  have hpos : ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < v := self_mem_nhdsWithin
  obtain ⟨v, hv, hsmall⟩ := (hpos.and (htiny.eventually (gt_mem_nhds hε))).exists
  obtain ⟨d, hd⟩ := eventually_atTop.1
    (ht.limit.eventually (gt_mem_nhds (show 0 < v ^ 2 by positivity)))
  have hb : Tendsto (fun N ↦ 2 * (2 * C + 1) * R * mesh N) atTop (𝓝 0) := by
    simpa using tendsto_mesh.const_mul (2 * (2 * C + 1) * R)
  filter_upwards [local_length hR, eventually_gt_atTop (4 * d),
    hb.eventually (gt_mem_nhds (half_pos hu))] with N hJ hN hmean
  let J := ⌊R / mesh N⌋₊
  have hmid : 2 * J < N := hJ.1
  have hNpos : 0 < N := by omega
  have hh := mesh_pos hNpos
  obtain ⟨hi, hm⟩ := residual_indep ht β N
  have hL (i : ℕ) (he : i < J) : MemLp (residual T β N i) 2 wienerReal ∧
      lpNorm (residual T β N i) 2 wienerReal ≤ v := by
    have hdeg := degree_lower hβ (show i + 1 < N by omega)
    exact ⟨(residual_bias ht hβ (by omega : i < N)).1,
      residual_norm ht hβ (by omega) hv.le (hd _ (by omega)).le⟩
  have hmax := iIndepFun.measureReal_max_block_le (p := 1) (by decide) hi hm
    (show 0 + J ≤ N by omega)
    hh hJ.2 hv.le (half_pos hu) (M := u / 2)
    (fun i h ↦ by simpa using hL i h)
    (fun l h ↦ by simpa using (local_bias ht hβ hmid hJ.2 l h).trans hmean.le)
  refine lt_of_le_of_lt ((measureReal_mono ?_).trans hmax) hsmall
  rintro b ⟨k, hk, he⟩
  exact ⟨k, ⟨Nat.zero_le _, by simpa using hk⟩, by simpa [prefixSum] using he⟩

/-! ### Cancellation on the half grid -/

/-- Undoing the normal scaling recovers twice a signed half increment. -/
@[blueprint "lem:tw-undo-normal"
  (title := /-- Undoing the scale -/)
  (statement := /-- For $N>0$, $\sqrt h\sqrt2 Z_i=-2(b(t_{i+1})-b(t_i))$ with \cref{def:tw-normal,def:tw-mesh,def:tw-tick}. -/)
  (proof := /-- Split the square root of the quotient and cancel by \cref{lem:tw-mesh-pos}. -/)
  (latexEnv := "lemma")]
private lemma undo_normal (hN : 0 < N) (b : C(ℝ≥0, ℝ)) (i : ℕ) :
    √(mesh N) * √2 * normal N i b = -2 * (b (tick N (i + 1)) - b (tick N i)) := by
  have hh := mesh_pos hN
  unfold normal
  rw [Real.sqrt_div hh.le]
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The linear part of a radius contributes the second half increment. -/
@[blueprint "lem:tw-undo-radius"
  (title := /-- Linear part of a radius -/)
  (statement := /-- For $N>0$, $\sqrt h(V_i-E_i)=b(t_{2i+1})-b(t_{2i+2})$ using \cref{def:tw-edge-noise,def:tw-residual,def:tw-mesh,def:tw-tick}. -/)
  (proof := /-- Insert \cref{def:tw-normal} and use \cref{lem:tw-undo-normal}. -/)
  (latexEnv := "lemma")]
private lemma undo_radius (T : ℕ → ℝ → ℝ) (β : ℝ) (hN : 0 < N) (b : C(ℝ≥0, ℝ)) (i : ℕ) :
    √(mesh N) * (radius T β N i b - residual T β N i b) =
      b (tick N (2 * i + 1)) - b (tick N (2 * (i + 1))) := by
  rw [residual, sub_sub_cancel, show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
  have hs : (√2)⁻¹ = √2 / 2 := by
    field_simp
    norm_num
  rw [div_eq_mul_inv, hs]
  linarith only [undo_normal hN b (2 * i + 1)]

/-- With two full radius prefixes, all half increments telescope. -/
@[blueprint "lem:tw-full-prefix"
  (title := /-- Full paired sums -/)
  (statement := /-- For $N>0$, $\sqrt h(S_U(k)+2S_V(k)-2S_E(k))=-2(b(t_{2k})-b(0))$ with \cref{def:tw-prefix,def:tw-diag-noise,def:tw-edge-noise,def:tw-residual,def:tw-mesh,def:tw-tick}. -/)
  (proof := /-- Induct on the prefix length using \cref{def:tw-normal,lem:tw-undo-normal,lem:tw-undo-radius}. -/)
  (latexEnv := "lemma")]
private lemma full_prefix (T : ℕ → ℝ → ℝ) (β : ℝ) (hN : 0 < N) (b : C(ℝ≥0, ℝ)) (k : ℕ) :
    √(mesh N) * (prefixSum (diagonal N) k b + 2 * prefixSum (radius T β N) k b -
      2 * prefixSum (residual T β N) k b) = -2 * (b (tick N (2 * k)) - b 0) := by
  unfold prefixSum
  induction k with
  | zero => simp [tick]
  | succ k ih =>
    simp only [sum_range_succ, diagonal] at ih ⊢
    linarith only [ih, undo_normal hN b (2 * k), undo_radius T β hN b k]

/-- The two Brownian values left after cancellation are the node and the previous midpoint. -/
@[blueprint "lem:tw-path-identity"
  (title := /-- Path identity -/)
  (statement := /-- For $\beta=1,2$, $N>0$, $x\ge0$, $k=K(x)$, and $b(0)=0$, $\sqrt\beta F(x)=b(t_{2k})+b(t_{2k-1})-\sqrt h(S_E(k)+S_E(k-1))$, with truncated indices and \cref{def:tw-noise-path,def:tw-coupled-row,def:tw-sites,def:tw-mesh,def:tw-tick,def:tw-prefix,def:tw-residual}. -/)
  (proof := /-- Apply \cref{lem:tw-noise-path-prefix,lem:tw-full-prefix} to \cref{def:tw-diag-noise,def:tw-edge-noise} and remove one last edge by \cref{lem:tw-undo-radius}. -/)
  (latexEnv := "lemma")]
private lemma path_identity (hβ : β = 1 ∨ β = 2) (hN : 0 < N) {b : C(ℝ≥0, ℝ)}
    (h0 : b 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    let k := sites N (mesh N) x
    √β * noisePath (row T β N b) x = b (tick N (2 * k)) + b (tick N (2 * k - 1)) -
      √(mesh N) * (prefixSum (residual T β N) k b + prefixSum (residual T β N) (k - 1) b) := by
  have hb : 0 < β := by rcases hβ with rfl | rfl <;> norm_num
  dsimp only
  rw [noisePath_eq hβ hN b hx, ← mul_assoc, mul_neg, mul_div_cancel₀ _ (by positivity)]
  generalize sites N (mesh N) x = k
  cases k with
  | zero => simp [prefixSum, tick, h0]
  | succ k =>
    have hf := full_prefix T β hN b (k + 1)
    have hr := undo_radius T β hN b k
    rw [h0] at hf
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.add_sub_cancel]
    simp only [prefixSum, sum_range_succ] at hf ⊢
    linarith only [hf, hr]

/-! ### Between nodes -/

/-- A large oscillation at distance at most twice the mesh. The event is empty for
negative R. -/
@[blueprint "def:tw-oscillation"
  (title := /-- Path oscillation -/)
  (statement := /-- On $[0,R]$ two path values differ by more than $u$ at times within $2h$ for \cref{def:tw-mesh}. -/)]
private def oscillation (N : ℕ) (R u : ℝ) : Set C(ℝ≥0, ℝ) :=
  {b | ∃ s ∈ Set.Icc 0 R, ∃ t ∈ Set.Icc 0 R, |s - t| ≤ 2 * mesh N ∧
    u < |b s.toNNReal - b t.toNNReal|}

/-- Compact uniform continuity makes the oscillation event unlikely. -/
@[blueprint "lem:tw-oscillation-limit"
  (title := /-- Vanishing oscillation -/)
  (statement := /-- For $u>0$ and real $R$, the \cref{def:tw-wiener} probability of \cref{def:tw-oscillation} tends to zero. -/)
  (proof := /-- The strict oscillation event is open. Use compact uniform continuity, \cref{def:tw-mesh,lem:tw-mesh-limit,lem:tw-wiener-prob} and dominated convergence for indicators. -/)
  (latexEnv := "lemma")]
private lemma oscillation_limit (R : ℝ) (hu : 0 < u) :
    Tendsto (fun N ↦ wienerReal.real (oscillation N R u)) atTop (𝓝 0) := by
  have hm (N) : MeasurableSet (oscillation N R u) := by
    apply IsOpen.measurableSet
    rw [isOpen_iff_forall_mem_open]
    rintro b ⟨s, hs, t, ht, hst, hb⟩
    refine ⟨{c : C(ℝ≥0, ℝ) | u < |c s.toNNReal - c t.toNNReal|},
      fun c hc ↦ ⟨s, hs, t, ht, hst, hc⟩, isOpen_lt continuous_const ?_, hb⟩
    fun_prop
  let F (N : ℕ) := (oscillation N R u).indicator (1 : C(ℝ≥0, ℝ) → ℝ)
  have hlim (b : C(ℝ≥0, ℝ)) : Tendsto (fun N ↦ F N b) atTop (𝓝 0) := by
    have hc : Continuous (fun s : ℝ ↦ b s.toNNReal) := by fun_prop
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc 0 R) hc.continuousOn) u hu
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_mesh.eventually (gt_mem_nhds (half_pos hδ))] with N hN
    have hout : b ∉ oscillation N R u := by
      rintro ⟨s, hs, t, ht, hst, he⟩
      simp only [Real.dist_eq] at hmod
      exact (hmod s hs t ht (by linarith)).not_ge he.le
    simp [F, hout]
  have hdom (N) : ∀ᵐ b ∂wienerReal, ‖F N b‖ ≤ 1 := by
    filter_upwards with b
    by_cases h : b ∈ oscillation N R u <;> simp [F, h]
  have ht := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (F := F) (f := fun _ ↦ 0) (fun N ↦ (measurable_const.indicator (hm N)).aestronglyMeasurable)
    (integrable_const _) hdom (.of_forall hlim)
  simpa only [F, integral_indicator_one (hm _), integral_zero] using ht

/-- Both half-grid times in the path identity are close to the argument. -/
@[blueprint "lem:tw-near-tick"
  (title := /-- Distance to the half grid -/)
  (statement := /-- If $0\le x\le R$, $N>0$ and $\lfloor R/h\rfloor\le N$, both $t_{2K(x)-s}$ for $s=0,1$ belong to $[0,R]$ and are within $2h$ of $x$, using \cref{def:tw-tick,def:tw-sites,def:tw-mesh}. -/)
  (proof := /-- Use \cref{lem:tw-mesh-pos} and both floor inequalities, allowing one extra half step. -/)
  (latexEnv := "lemma")]
private lemma near_tick (hN : 0 < N) (hj : ⌊R / mesh N⌋₊ ≤ N)
    {x : ℝ} (hx : x ∈ Set.Icc 0 R) (s : ℕ) (hs : s ≤ 1) :
    let t := (((2 * sites N (mesh N) x - s : ℕ) : ℝ) * (mesh N / 2))
    t.toNNReal = tick N (2 * sites N (mesh N) x - s) ∧
      t ∈ Set.Icc 0 R ∧ |t - x| ≤ 2 * mesh N := by
  have hh := mesh_pos hN
  have hk := Nat.floor_mono (div_le_div_of_nonneg_right hx.2 hh.le)
  simp only [sites, min_eq_right (hk.trans hj)]
  let k := ⌊x / mesh N⌋₊
  have h1 : (k : ℝ) * mesh N ≤ x := (le_div_iff₀ hh).mp
    (Nat.floor_le (div_nonneg hx.1 hh.le))
  have h2 : x < ((k : ℝ) + 1) * mesh N := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
  have ha : ((2 * k - s : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast Nat.sub_le (2 * k) s
  have hb : 2 * (k : ℝ) ≤ ((2 * k - s : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show 2 * k ≤ 2 * k - s + 1 by omega)
  have hu := mul_le_mul_of_nonneg_right ha hh.le
  have hl := mul_le_mul_of_nonneg_right hb hh.le
  exact ⟨rfl, ⟨by positivity, by linarith [hx.2]⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Two small error prefixes and two small path increments suffice at each point. -/
@[blueprint "lem:tw-path-bound"
  (title := /-- Pathwise comparison -/)
  (statement := /-- For $\beta=1,2$, $N>0$, $u>0$, $b(0)=0$, $J=\lfloor R/h\rfloor\le N$, assume no \cref{def:tw-oscillation} and $\sqrt h\lvert S_E(k)\rvert<u$ for $k\le J$ in \cref{def:tw-prefix,def:tw-residual,def:tw-mesh}. Then \cref{def:tw-noise-path} of \cref{def:tw-coupled-row} differs from $2b/\sqrt\beta$ by less than $5u$ throughout $[0,R]$. -/)
  (proof := /-- In \cref{lem:tw-mesh-pos,lem:tw-path-identity}, use \cref{lem:tw-near-tick} twice on \cref{def:tw-tick} and bound both prefixes at indices from \cref{def:tw-sites}. -/)
  (latexEnv := "lemma")]
private lemma path_bound (hβ : β = 1 ∨ β = 2) (hN : 0 < N) (hu : 0 < u)
    (hj : ⌊R / mesh N⌋₊ ≤ N) {b : C(ℝ≥0, ℝ)} (h0 : b 0 = 0) (ho : b ∉ oscillation N R u)
    (he : ∀ k ≤ ⌊R / mesh N⌋₊, √(mesh N) * |prefixSum (residual T β N) k b| < u)
    {x : ℝ} (hx : x ∈ Set.Icc 0 R) :
    |noisePath (row T β N b) x - 2 / √β * b x.toNNReal| < 5 * u := by
  let k := sites N (mesh N) x
  have hh := mesh_pos hN
  have hk : k ≤ ⌊R / mesh N⌋₊ :=
    (min_le_right _ _).trans (Nat.floor_mono (div_le_div_of_nonneg_right hx.2 hh.le))
  have hb : 1 ≤ √β := Real.one_le_sqrt.mpr (by rcases hβ with rfl | rfl <;> norm_num)
  have hp : 0 < √β := by linarith
  have hpath (s : ℕ) (hs : s ≤ 1) :
      |b (tick N (2 * k - s)) - b x.toNNReal| ≤ u := by
    obtain ⟨ht, hmem, hdist⟩ := near_tick hN hj hx s hs
    rw [show k = sites N (mesh N) x from rfl, ← ht]
    exact le_of_not_gt fun h ↦ ho ⟨_, hmem, x, hx, hdist, h⟩
  have herr (l : ℕ) (hl : l ≤ k) :
      |√(mesh N) * prefixSum (residual T β N) l b| < u := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact he l (hl.trans hk)
  have hnode := hpath 0 (by decide)
  rw [Nat.sub_zero] at hnode
  have hid := path_identity (T := T) hβ hN h0 hx.1
  refine lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) hb) ?_
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_sub, ← mul_assoc (√β),
    mul_div_cancel₀ _ hp.ne', hid]
  obtain ⟨h1, h2⟩ := abs_le.mp hnode
  obtain ⟨h3, h4⟩ := abs_le.mp (hpath 1 le_rfl)
  obtain ⟨h5, h6⟩ := abs_lt.mp (herr k le_rfl)
  obtain ⟨h7, h8⟩ := abs_lt.mp (herr (k - 1) (Nat.sub_le _ _))
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- On each fixed compact interval the coupled noise path converges uniformly in probability. -/
-- leanbrowse: supporting = local approximation
@[blueprint "lem:tw-local-noise"
  (title := /-- Local convergence -/)
  (statement := /-- Under \cref{def:tw-transport-data} for $\beta=1,2$ and $R,\delta>0$, the \cref{def:tw-wiener} outer probability that \cref{def:tw-noise-path} of \cref{def:tw-coupled-row} differs from $2b/\sqrt\beta$ by at least $\delta$ somewhere on $[0,R]$ tends to zero. -/)
  (proof := /-- Use \cref{lem:tw-local-length,lem:tw-brownian-coordinate,lem:tw-path-bound}. Bound the exceptional events of \cref{def:tw-prefix,def:tw-residual,def:tw-oscillation,def:tw-mesh} by \cref{lem:tw-local-max,lem:tw-oscillation-limit,lem:tw-wiener-prob}. -/)
  (latexEnv := "lemma")]
lemma tendsto_measureReal_noisePath_error (ht : IsChiTransport T C) (hβ : β = 1 ∨ β = 2)
    (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) :
    Tendsto (fun N ↦ wienerReal.real {b | ∃ x ∈ Set.Icc 0 R,
      δ ≤ |noisePath (row T β N b) x - 2 / √β * b x.toNNReal|}) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ .of_forall fun _ ↦ ha.trans_le measureReal_nonneg, ?_⟩
  intro ε hε
  let u := δ / 5
  have hu : 0 < u := by unfold u; positivity
  have hz : wienerReal.real {b | ¬ b 0 = 0} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
      (ae_iff.mp isPreBrownianReal_wienerReal.eval_zero_ae_eq_zero)
  filter_upwards [local_length hR, local_max ht hβ hR hu (half_pos hε),
    (oscillation_limit R hu).eventually (gt_mem_nhds (half_pos hε))] with N hJ he ho
  let E := {b | ∃ k ≤ ⌊R / mesh N⌋₊, u ≤ √(mesh N) * |prefixSum (residual T β N) k b|}
  refine lt_of_le_of_lt ((measureReal_mono ?_ (measure_ne_top _ _)).trans
    (measureReal_union_le {b | ¬ b 0 = 0} (oscillation N R u ∪ E))) ?_
  · rintro b ⟨x, hx, hbad⟩
    by_contra! hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, E, not_or, not_not, not_exists, not_and,
      not_le] at hn
    have hlen := hJ.1
    have h := path_bound (T := T) hβ (by omega : 0 < N) hu (by omega : ⌊R / mesh N⌋₊ ≤ N)
      hn.1 hn.2.1 hn.2.2 hx
    exact hbad.not_gt (h.trans_eq (by unfold u; ring))
  · rw [hz, zero_add]
    exact lt_of_le_of_lt (measureReal_union_le _ _) ((add_lt_add ho he).trans_eq (add_halves ε))

end RandomMatrix.HermiteCoupling

end

end

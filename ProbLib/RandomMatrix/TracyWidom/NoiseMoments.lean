/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.Gaussian.ChiTransport
public import ProbLib.RandomMatrix.TracyWidom.RowCoupling

import Architect
import ProbLib.Analysis.LpNormBound

/-!
# Moment bounds for coupled Hermite entries

For the GOE and GUE couplings we transfer the bias and fourth moment bounds of the chi
transport to standardized Brownian increments. Independence then gives uniform control
of partial sums on short intervals. A union bound controls the largest bond error.

## Tags

chi distribution, Brownian motion, soft edge
-/

public section

noncomputable section

open Airy Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace RandomMatrix.HermiteCoupling

variable {β : ℝ} {N i : ℕ} {T : ℕ → ℝ → ℝ}

variable {C : ℝ}

/-! ### Transport data -/

/-- A common fourth moment bound controls every transformed normal after root subtraction. -/
@[blueprint "lem:tw-transport-norm"
  (title := /-- Radius norm -/)
  (statement := /-- Under \cref{def:tw-transport-data}, for standard normal $Z$, $T_d(Z)-\sqrt d$ has $L^4$ norm at most $2C+1$ and absolute mean at most $C/\sqrt d$. -/)
  (proof := /-- Use \cref{lem:moment-norm} and change variables by the normal law. -/)
  (latexEnv := "lemma")]
private lemma norm_sub_sqrt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ht : IsChiTransport T C) {Z : Ω → ℝ} (hz : HasLaw Z (gaussianReal 0 1) P) (d : ℕ) :
    let V := fun ω ↦ T d (Z ω) - √(d : ℝ)
    MemLp V 4 P ∧ lpNorm V 4 P ≤ 2 * C + 1 ∧ |∫ ω, V ω ∂P| ≤ C / √(d : ℝ) := by
  let V := fun z ↦ T d z - √(d : ℝ)
  have hm : Measurable V := (ht.meas d).sub measurable_const
  have hL : MemLp (V ∘ Z) 4 P :=
    hz.memLp_comp (ht.memLp d)
  refine ⟨hL, ?_, ?_⟩
  · have h4 : lpNorm (V ∘ Z) 4 P ^ 4 ≤ C := by
      have h := lpNorm_natCast_pow (p := 4) (by decide)
        (by simpa using hL : MemLp (V ∘ Z) ↑(4 : ℕ) P)
      norm_num [Real.norm_eq_abs] at h
      rw [h]
      exact (hz.integral_comp (f := fun z ↦ |V z| ^ 4) (by fun_prop)).le.trans (ht.moments d).2
    have := ht.nonneg
    by_cases h : lpNorm (V ∘ Z) 4 P ≤ 1
    · exact h.trans (by linarith)
    exact (le_self_pow₀ (le_of_not_ge h) (by decide : 4 ≠ 0)).trans (h4.trans (by linarith))
  · exact (congrArg abs (hz.integral_comp hm.aestronglyMeasurable)).le.trans (ht.moments d).1

/-! ### Marginals and independence -/

/-- On the interior, the degrees dominate half the number of remaining sites. -/
-- leanbrowse: supporting = degree comparison
@[blueprint "lem:tw-degree-lower"
  (title := /-- Remaining degrees -/)
  (statement := /-- For $\beta=1,2$ and $i+1<N$, \cref{def:tw-degrees} satisfies $N-i\le2d_i$. -/)
  (proof := /-- There is at least one degree for each site strictly to the right. -/)
  (latexEnv := "lemma")]
lemma degree_lower (hβ : β = 1 ∨ β = 2) (hi : i + 1 < N) :
    N - i ≤ 2 * degrees β N i := by
  rcases hβ with rfl | rfl <;> norm_num [degrees] <;> omega

/-- Uniform bounds on the fourth norm and bias for all radii, with zero at the last site. -/
-- leanbrowse: supporting = bounds for individual radii
@[blueprint "lem:tw-radius-stats"
  (title := /-- Radius moments -/)
  (statement := /-- For $\beta=1,2$, \cref{def:tw-transport-data} gives each \cref{def:tw-edge-noise} at $i<N$ an $L^4$ norm at most $2C+1$ and absolute mean at most $(2C+1)/\sqrt{N-i}$ under \cref{def:tw-wiener}. -/)
  (proof := /-- Use \cref{lem:tw-transport-norm,lem:tw-normal-law,lem:tw-degree-lower} for \cref{def:tw-normal,def:tw-degrees,lem:tw-wiener-prob} on the interior. Use zero otherwise. -/)
  (latexEnv := "lemma")]
lemma radius_moment_bounds (ht : IsChiTransport T C) (hβ : β = 1 ∨ β = 2) (hi : i < N) :
    MemLp (radius T β N i) 4 wienerReal ∧ lpNorm (radius T β N i) 4 wienerReal ≤ 2 * C + 1 ∧
    |∫ b, radius T β N i b ∂wienerReal| ≤ (2 * C + 1) / √((N - i : ℕ) : ℝ) := by
  have hc := ht.nonneg
  unfold radius
  by_cases he : i + 1 < N
  · simp only [he, ite_true]
    obtain ⟨hL, h4, hm⟩ :=
      norm_sub_sqrt_le ht (hasLaw_normal (Nat.zero_lt_of_lt hi) (2 * i + 1)) (degrees β N i)
    refine ⟨hL, h4, hm.trans ?_⟩
    have hd := degree_lower hβ he
    have hd' : 0 < degrees β N i := by omega
    have hl : 0 < N - i := by omega
    have hs : √((N - i : ℕ) : ℝ) ≤ 2 * √(degrees β N i : ℝ) := by
      rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
      exact ⟨by positivity, by exact_mod_cast (show N - i ≤ 2 ^ 2 * degrees β N i by omega)⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hs hc, Real.sqrt_nonneg (degrees β N i : ℝ)]
  · simp only [he, ↓reduceIte]
    refine ⟨memLp_const _, ?_, ?_⟩
    · simpa using (show 0 ≤ 2 * C + 1 by positivity)
    · simp only [integral_zero, abs_zero]
      positivity

/-- Measurable transforms of the second half increments remain independent. -/
-- leanbrowse: supporting = transformed odd increments
@[blueprint "lem:tw-odd-noise"
  (title := /-- Odd coordinates -/)
  (statement := /-- Sitewise measurable transforms of $Z_{2i+1}$ from \cref{def:tw-normal} are measurable and independent across $i<N$ under \cref{def:tw-wiener}. -/)
  (proof := /-- Reindex \cref{lem:tw-normal-indep} and compose using \cref{lem:tw-normal-meas}. -/)
  (latexEnv := "lemma")]
lemma iIndepFun_odd (N : ℕ) (f : ℕ → ℝ → ℝ) (hf : ∀ i, Measurable (f i)) :
    let X := fun i b ↦ f i (normal N (2 * i + 1) b)
    iIndepFun (fun i : Fin N ↦ X i.val) wienerReal ∧ ∀ i < N, Measurable (X i) := by
  have ho := (iIndepFun_normal N).precomp (g := fun i : Fin N ↦ 2 * i.val + 1)
    (fun i j e ↦ Fin.ext (by dsimp at e; omega))
  exact ⟨ho.comp (fun i ↦ f i.val) fun i ↦ hf _, fun i _ ↦ (hf i).comp (measurable_normal _ _)⟩

/-- The diagonal windows have a size-independent probability bound. -/
-- leanbrowse: supporting = diagonal estimate
@[blueprint "lem:tw-diag-windows"
  (title := /-- Diagonal windows -/)
  (statement := /-- For every $\varepsilon>0$ some $A>0$ bounds the \cref{def:tw-wiener} probability of failure of \cref{def:tw-window} for \cref{def:tw-diag-noise} by less than $\varepsilon$ at each size with $0<h\le1$ in \cref{def:tw-mesh}. -/)
  (proof := /-- Apply \cref{lem:tw-windows-tight} to the even coordinates of \cref{def:tw-normal} using \cref{lem:tw-wiener-prob} and \cref{lem:tw-normal-indep,lem:tw-normal-meas,lem:tw-normal-law}. -/)
  (latexEnv := "lemma")]
lemma diagonal_windows {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ N, 0 < mesh N → mesh N ≤ 1 →
      wienerReal.real {b | ¬ Windows N (mesh N) A (diagonal N) b} < ε := by
  let f := fun z : ℝ ↦ √2 * z
  have hL : MemLp f 4 (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 4 (by norm_num)).const_mul _
  obtain ⟨A, hA, hw⟩ := windows_tight (P := wienerReal)
    (C := lpNorm f 4 (gaussianReal 0 1)) lpNorm_nonneg hε
  refine ⟨A, hA, fun N hh hh' ↦ hw hh hh' ?_ ?_ ?_ ?_⟩
  · have he := (iIndepFun_normal N).precomp (g := fun i : Fin N ↦ 2 * i.val)
      (fun i j e ↦ Fin.ext (by dsimp at e; omega))
    exact he.comp (fun _ ↦ f) fun _ ↦ measurable_const.mul measurable_id
  · exact fun i _ ↦ measurable_const.mul (measurable_normal _ _)
  · intro i hi
    have hz := hasLaw_normal (Nat.zero_lt_of_lt hi) (2 * i)
    refine ⟨hz.memLp_comp hL, ?_⟩
    change lpNorm (f ∘ normal N (2 * i)) 4 wienerReal ≤ _
    rw [← ENNReal.ofReal_le_ofReal_iff lpNorm_nonneg, ofReal_lpNorm hL,
      ofReal_lpNorm (hz.memLp_comp hL), ← eLpNorm_map_measure (by fun_prop) hz.aemeasurable,
      hz.map_eq]
  · intro i hi
    unfold diagonal
    rw [integral_const_mul, (hasLaw_normal (Nat.zero_lt_of_lt hi) _).integral_eq,
      integral_id_gaussianReal, mul_zero, abs_zero]
    exact div_nonneg lpNorm_nonneg (Real.sqrt_nonneg _)

/-- The radius windows remain tight up to the last site. -/
-- leanbrowse: supporting = radius estimate
@[blueprint "lem:tw-radius-windows"
  (title := /-- Radius windows -/)
  (statement := /-- Under \cref{def:tw-transport-data} for $\beta=1,2$, given $\varepsilon>0$ some $A>0$ makes the \cref{def:tw-wiener} probability of failure of \cref{def:tw-window} for \cref{def:tw-edge-noise} less than $\varepsilon$ at each size with $0<h\le1$ in \cref{def:tw-mesh}. -/)
  (proof := /-- Apply \cref{lem:tw-windows-tight,lem:tw-radius-stats,lem:tw-odd-noise} using \cref{def:tw-degrees,def:tw-normal,lem:tw-wiener-prob}. -/)
  (latexEnv := "lemma")]
lemma radius_windows (ht : IsChiTransport T C) (hβ : β = 1 ∨ β = 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ N, 0 < mesh N → mesh N ≤ 1 →
      wienerReal.real {b | ¬ Windows N (mesh N) A (radius T β N) b} < ε := by
  have := ht.nonneg
  obtain ⟨A, hA, hw⟩ := windows_tight (P := wienerReal) (show 0 ≤ 2 * C + 1 by positivity) hε
  refine ⟨A, hA, fun N hh hh' ↦ ?_⟩
  let f (i : ℕ) (z : ℝ) :=
    if i + 1 < N then T (degrees β N i) z - √(degrees β N i : ℝ) else 0
  have hm (i : ℕ) : Measurable (f i) := by
    unfold f
    split
    · exact (ht.meas _).sub measurable_const
    · exact measurable_const
  obtain ⟨hi, hm'⟩ := iIndepFun_odd N f hm
  exact hw hh hh' hi hm'
    (fun _ h ↦ ⟨(radius_moment_bounds ht hβ h).1, (radius_moment_bounds ht hβ h).2.1⟩)
    fun _ h ↦ (radius_moment_bounds ht hβ h).2.2

/-! ### Largest coefficient -/

/-- A fourth moment bounds the probability of a large radius at any site. -/
-- leanbrowse: supporting = maximum radius estimate
@[blueprint "lem:tw-radius-union"
  (title := /-- Maximum radius fluctuation -/)
  (statement := /-- Under \cref{def:tw-transport-data} for $\beta=1,2$ and $N>0$, the \cref{def:tw-wiener} probability that $h\lvert V_i\rvert>1$ somewhere among $i<N$ is at most $h(2C+1)^4$, using \cref{def:tw-edge-noise,def:tw-mesh}. -/)
  (proof := /-- Markov's inequality, \cref{lem:tw-mesh-pos,lem:tw-wiener-prob,lem:tw-radius-stats,lem:moment-norm}, and $Nh^3=1$ from \cref{lem:tw-mesh-unit}. -/)
  (latexEnv := "lemma")]
lemma measureReal_max_radius_le (ht : IsChiTransport T C) (hβ : β = 1 ∨ β = 2) (hN : 0 < N) :
    wienerReal.real {b | ¬ ∀ i < N, mesh N * |radius T β N i b| ≤ 1} ≤
      mesh N * (2 * C + 1) ^ 4 := by
  let E (i : ℕ) := {b | 1 < mesh N * |radius T β N i b|}
  have hh := mesh_pos hN
  have hsite (i : ℕ) (hi : i ∈ range N) :
      wienerReal.real (E i) ≤ mesh N ^ 4 * (2 * C + 1) ^ 4 := by
    let V := radius T β N i
    obtain ⟨hL, h4, _⟩ := radius_moment_bounds ht hβ (mem_range.mp hi)
    have hL' : MemLp V ↑(4 : ℕ) wienerReal := by simpa [V] using hL
    have hI : Integrable (fun b ↦ |V b| ^ 4) wienerReal := by
      simpa [Real.norm_eq_abs] using hL'.integrable_norm_pow (by decide)
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (f := fun b ↦ mesh N ^ 4 * |V b| ^ 4) (.of_forall fun b ↦ by
        change 0 ≤ mesh N ^ 4 * |V b| ^ 4
        positivity) (hI.const_mul _) 1
    have hpow := lpNorm_natCast_pow (by decide) hL'
    simp only [Real.norm_eq_abs] at hpow
    rw [one_mul, integral_const_mul, ← hpow] at hmark
    refine (measureReal_mono ?_).trans (hmark.trans ?_)
    · intro b hb
      change 1 ≤ mesh N ^ 4 * |V b| ^ 4
      rw [← mul_pow]
      exact one_le_pow₀ (le_of_lt hb)
    · norm_num
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg h4 _) (by positivity)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le (range N) E).trans
    ((sum_le_sum hsite).trans_eq ?_))
  · intro b hb
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hb
    obtain ⟨i, hi, he⟩ := hb
    exact Set.mem_iUnion₂.mpr ⟨i, mem_range.mpr hi, he⟩
  · rw [sum_const, card_range, nsmul_eq_mul, pow_succ (mesh N), ← mul_assoc, ← mul_assoc,
      mul_mesh_cube hN, one_mul]

end RandomMatrix.HermiteCoupling

end

end

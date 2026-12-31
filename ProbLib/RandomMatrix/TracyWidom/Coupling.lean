/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Probability.HasLaw
public import ProbLib.Operator.Airy.Defs
public import ProbLib.Probability.Diffusion.WienerReal
public import ProbLib.RandomMatrix.Tridiagonal.Defs

import Architect
import ProbLib.RandomMatrix.TracyWidom.LocalNoise

/-!
# Coupling of the tridiagonal models with one Brownian motion

All Hermite rows for a fixed symmetry class are sampled on the same Wiener space.
We combine the bounds on short prefixes to control the noise path on the entire half-line.
The coefficient estimate and the local approximation by the driving path then give
the coupling needed for the variational limit.

## Tags

Tracy–Widom law, stochastic Airy operator, soft edge
-/

public section

noncomputable section

open Airy Filter MeasureTheory ProbabilityTheory
open Matrix (JacobiRow)
open scoped NNReal Topology

namespace RandomMatrix

open HermiteCoupling

variable {N : ℕ} {β C : ℝ} {T : ℕ → ℝ → ℝ}

/-! ### From window bounds to uniform control -/

/-- The diagonal and the two adjacent radius sums give the growth bound together. -/
@[blueprint "lem:tw-row-growth"
  (title := /-- Growth from windows -/)
  (statement := /-- For $\beta=1,2$, $N>0$, assume \cref{def:tw-window} with nonnegative bounds $A,B$ for \cref{def:tw-diag-noise,def:tw-edge-noise} at \cref{def:tw-mesh}. Then \cref{def:tw-noise-path} of \cref{def:tw-coupled-row} satisfies \cref{def:tw-growth} with constant $(2A+4B)^3$. -/)
  (proof := /-- In \cref{lem:tw-noise-path-prefix}, apply \cref{lem:tw-window-diff} to all three differences from \cref{def:tw-sites,def:tw-prefix} and cube. -/)
  (latexEnv := "lemma")]
private lemma row_growth (hβ : β = 1 ∨ β = 2) (hN : 0 < N)
    {b : C(ℝ≥0, ℝ)} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : Windows N (mesh N) A (diagonal N) b)
    (hr : Windows N (mesh N) B (radius T β N) b) :
    Growth ((2 * A + 4 * B) ^ 3) (noisePath (row T β N b)) := by
  intro x y hx hy hxy
  have hb : 1 ≤ √β := Real.one_le_sqrt.mpr (by rcases hβ with rfl | rfl <;> norm_num)
  have hh : 0 ≤ mesh N := by unfold mesh; positivity
  have h1 := hd.diff hA hh hx hy hxy 0 (by decide)
  have h2 := hr.diff hB hh hx hy hxy 0 (by decide)
  have h3 := hr.diff hB hh hx hy hxy 1 le_rfl
  simp only [Nat.sub_zero] at h1 h2
  let w := (1 + x) ^ (1 / 3 : ℝ)
  have hw : w ^ 3 = 1 + x := by
    rw [show w = (1 + x) ^ (↑(3 : ℕ) : ℝ)⁻¹ by norm_num [w]]
    exact Real.rpow_inv_natCast_pow (by positivity) (by decide)
  refine le_trans (pow_le_pow_left₀ (abs_nonneg _) ?_ 3)
    (show ((2 * A + 4 * B) * w) ^ 3 ≤ _ by rw [mul_pow, hw])
  rw [noisePath_eq hβ hN b hx, noisePath_eq hβ hN b hy, ← mul_sub, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ √(mesh N) / √β)]
  refine (mul_le_mul_of_nonneg_right (div_le_self (Real.sqrt_nonneg _) hb) (abs_nonneg _)).trans ?_
  rw [add_sub_add_comm, add_sub_add_comm]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (abs_add_le _ _) le_rfl)) (Real.sqrt_nonneg _)).trans ?_
  unfold w
  linarith only [h1, h2, h3]

/-- The bound on the largest radius gives the required coefficient estimate. -/
@[blueprint "lem:tw-row-coeff"
  (title := /-- Coefficient control -/)
  (statement := /-- For $\beta=1,2$, if $h\lvert V_i\rvert\le1$ for $i<N$ using \cref{def:tw-edge-noise,def:tw-mesh}, each \cref{def:tw-deviation} at indices below $N$ in \cref{def:tw-coupled-row} has absolute value at most $\sqrt h$. -/)
  (proof := /-- Use \cref{lem:tw-scaled-deviation} and $\sqrt\beta\ge1$, with zero deviation at index zero. -/)
  (latexEnv := "lemma")]
private lemma row_coeff (hβ : β = 1 ∨ β = 2) {b : C(ℝ≥0, ℝ)}
    (hr : ∀ i < N, mesh N * |radius T β N i b| ≤ 1) (i : Fin N) :
    |deviation (row T β N b) i.val| ≤ √(mesh N) := by
  have hb : 1 ≤ √β := Real.one_le_sqrt.mpr (by rcases hβ with rfl | rfl <;> norm_num)
  have hh : 0 ≤ mesh N := by unfold mesh; positivity
  rcases i with ⟨_ | i, hi⟩
  · simp [deviation]
  · change |deviation _ (i + 1)| ≤ _
    rw [scaled_deviation hβ, abs_mul, abs_of_nonneg (by positivity : 0 ≤ mesh N * _),
      mul_right_comm]
    exact (mul_le_of_le_one_left (by positivity) (hr i (by omega))).trans
      (div_le_self (Real.sqrt_nonneg _) hb)

/-- A single growth constant works outside any fixed probability budget for all large sizes. -/
@[blueprint "lem:tw-row-control"
  (title := /-- Uniform control -/)
  (statement := /-- Under \cref{def:tw-transport-data}, for $\beta=1,2$ and $\varepsilon>0$, some $A$ makes the \cref{def:tw-wiener} outer probability that \cref{def:tw-coupled-row} fails \cref{def:tw-controlled} less than $\varepsilon$ for all sufficiently large sizes. -/)
  (proof := /-- For \cref{def:tw-window,def:tw-diag-noise,def:tw-edge-noise,def:tw-mesh}, use \cref{lem:tw-mesh-pos,lem:tw-wiener-prob,lem:tw-diag-windows,lem:tw-radius-windows,lem:tw-radius-union,lem:tw-mesh-limit} for the exceptional sets. Apply \cref{lem:tw-row-growth,lem:tw-row-coeff} to obtain \cref{def:tw-growth,def:tw-noise-path,def:tw-deviation} on the complement. -/)
  (latexEnv := "lemma")]
private lemma row_control (ht : IsChiTransport T C) (hβ : β = 1 ∨ β = 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, ∀ᶠ N in atTop, wienerReal.real {b | ¬ Controlled A (row T β N b)} < ε := by
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨A, hA, hdiag⟩ := diagonal_windows hthird
  obtain ⟨B, hB, hrad⟩ := radius_windows ht hβ hthird
  have hlim : Tendsto (fun N ↦ mesh N * (2 * C + 1) ^ 4) atTop (𝓝 0) := by
    simpa using tendsto_mesh.mul_const ((2 * C + 1) ^ 4)
  refine ⟨(2 * A + 4 * B) ^ 3, ?_⟩
  filter_upwards [eventually_gt_atTop 0, tendsto_mesh.eventually (gt_mem_nhds zero_lt_one),
    hlim.eventually (gt_mem_nhds hthird)] with N hN hh' he
  have hh := mesh_pos hN
  have hd := hdiag N hh hh'.le
  have hr := hrad N hh hh'.le
  have hc := lt_of_le_of_lt (measureReal_max_radius_le ht hβ hN) he
  let D := {b | ¬ Windows N (mesh N) A (diagonal N) b}
  let V := {b | ¬ Windows N (mesh N) B (radius T β N) b}
  let E := {b | ¬ ∀ i < N, mesh N * |radius T β N i b| ≤ 1}
  refine lt_of_le_of_lt ((measureReal_mono ?_ (measure_ne_top _ _)).trans
    (measureReal_union_le D (V ∪ E))) ?_
  · intro b hb
    by_contra hn
    simp only [D, V, E, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hb ⟨row_growth hβ hN hA.le hB.le hn.1 hn.2.1, row_coeff hβ hn.2.2⟩
  · exact (add_le_add le_rfl (measureReal_union_le V E)).trans_lt
      ((add_lt_add hd (add_lt_add hr hc)).trans_eq (by ring))

/-! ### Common Wiener space -/

/-- For each symmetry class one Brownian path drives all sizes. The rows satisfy the
uniform control estimate and their noise paths converge locally uniformly in probability. -/
@[blueprint "lem:tw-coupling"
  (title := /-- Brownian coupling -/)
  (statement := /-- For $\beta=1,2$, there exist measurable arrays of \cref{def:tw-row} on \cref{def:tw-wiener} with laws \cref{def:tw-rows} at every size. For every $\varepsilon>0$ some $A$ makes the failure probability of \cref{def:tw-controlled} eventually less than $\varepsilon$. The noise paths of \cref{def:tw-noise-path} converge locally uniformly in probability to $2b/\sqrt\beta$. -/)
  (proof := /-- Use \cref{def:tw-transport-data,lem:tw-transport,def:tw-chi,def:tw-coupled-row,lem:tw-row-law,lem:tw-row-control,lem:tw-local-noise}. -/)
  (latexEnv := "lemma")]
theorem exists_coupled_hermiteRows {β : ℝ} (hβ : β = 1 ∨ β = 2) :
    ∃ r : ∀ N, C(ℝ≥0, ℝ) → JacobiRow N,
      (∀ N, Measurable (r N) ∧ HasLaw (r N) (hermiteRows β N) wienerReal) ∧
      (∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ᶠ N in atTop,
        wienerReal.real {b | ¬ Controlled A (r N b)} < ε) ∧
      ∀ R δ : ℝ, 0 < R → 0 < δ →
        Tendsto (fun N ↦ wienerReal.real {b | ∃ x ∈ Set.Icc 0 R,
          δ ≤ |noisePath (r N b) x - 2 / √β * b x.toNNReal|}) atTop (𝓝 0) := by
  obtain ⟨T, C, ht⟩ := exists_chi_transport
  have hb : 0 < β := by rcases hβ with rfl | rfl <;> norm_num
  exact ⟨row T β, hasLaw_row hb ht.meas ht.law, row_control ht hβ,
    tendsto_measureReal_noisePath_error ht hβ⟩

end RandomMatrix

end

end

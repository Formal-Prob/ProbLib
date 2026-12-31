/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.Probability.Semicircle
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.Probability.Kernel.Matrix
import ProbLib.QVE.Basic
import ProbLib.QVE.Semicircle
import ProbLib.RandomMatrix.LocalLaw.Bulk
import ProbLib.RandomMatrix.LocalLaw.Delocalization
import ProbLib.RandomMatrix.LocalLaw.RigidityEdge

/-!
# Local laws for generalized Wigner matrices and for the Gaussian ensembles

Assume relative moment bounds, variances between `p / N` and `C / N` and equal variance row sums.
The quadratic vector equation then has a bounded solution. When the row sums are `1` the solution
is the Stieltjes transform of the semicircle distribution.

The row sums are `1` for the GUE and `1 + 1 / N` for the GOE.

## Main statements

* `RandomMatrix.exists_forall_localLaw_semicircle`: the local semicircle law in the bulk for row sums
  `1`.
* `RandomMatrix.exists_forall_norm_sq_eigenvector_le_of_sum_eq_sum` gives delocalisation.
* `RandomMatrix.exists_forall_abs_sortedEigenvalues_sub_le_of_sum_eq_sum` gives rigidity at the
  extreme edges. For row sums `1`, `RandomMatrix.exists_forall_abs_sortedEigenvalues_sub_le_semicircle`
  identifies the edges as `±2`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017]

## Tags

random matrix, generalized Wigner matrix, local semicircle law, delocalization, rigidity,
Gaussian unitary ensemble, Gaussian orthogonal ensemble
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped Real

namespace RandomMatrix

universe u v

/-! ### Variance matrices with equal row sums -/

/-- If all row sums of `s` are equal and the entries are at least `p / N`, the solution is bounded by
`(√p)⁻¹`. -/
-- leanbrowse: supporting = equal row sums
@[blueprint "lem:solution-bounded-equal-row-sums"
  (title := /-- Bound for the solution with equal row sums -/)
  (statement := /-- Let $s$ be an $N\times N$ matrix with $s_{ij}\ge\frac pN$, where $p>0$, and with equal row sums. Then the solution is bounded by $p^{-1/2}$, \cref{def:matrix-solution-bounded}. -/)
  (proof := /-- The common row sum $c$ is at least $p$, and the solution is bounded by $c^{-1/2}$, \cref{lem:matrix-kernel-mass,cor:qve-constant-mass-bound}. -/)
  (latexEnv := "lemma")]
theorem solutionBoundedBy_of_sum_eq_sum {n : Type u} [Fintype n] [MeasurableSpace n]
    [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {p : ℝ} (hp : 0 < p)
    (hlow : ∀ i j, p / Fintype.card n ≤ s i j) (hs : ∀ i j, ∑ k, s i k = ∑ k, s j k) :
    SolutionBoundedBy s (√p)⁻¹ := by
  intro z _ i
  have : Nonempty n := ⟨i⟩
  have h0 (i j : n) : 0 ≤ s i j := (by positivity : 0 ≤ p / (Fintype.card n : ℝ)).trans (hlow i j)
  have hpc : p ≤ ∑ k, s i k := by
    refine le_trans (le_of_eq ?_) (sum_le_sum fun j _ ↦ hlow i j)
    simp [mul_div_cancel₀]
  have hmass (j) : (s.toKernel j).real Set.univ = ∑ k, s i k := by
    rw [Matrix.measureReal_toKernel_univ h0, hs j i]
  exact (QVE.norm_solution_le_of_const_mass (hp.trans_le hpc) hmass z i).trans (by gcongr)

/-! ### The local semicircle law in the bulk -/

/-- **Local semicircle law in the bulk.** Let `H` be a Wigner-type matrix of dimension `N ≥ N₀` with
variances between `p / N` and `C / N`, with relative moment bounds `μ`, and with row sums of the
variances equal to `1`, for example with all variances `1 / N`. Let `G` be its Green function, and let
`|Re z| ≤ 2 - κ` and `N ^ (-1 + γ) ≤ Im z`. Then with probability at least `1 - N ^ (-D)` all entries of `G - m` are at most
`N ^ ε * (N * Im z) ^ (-1 / 2)` and the normalised trace of `G - m` is at most `N ^ ε * (N * Im z)⁻¹`,
where `m` is the Stieltjes transform of the semicircle distribution at `z`. -/
@[blueprint "cor:local-law-semicircle"
  (title := /-- Local semicircle law in the bulk -/)
  (statement := /-- For all $C\in\mathbb R$, $p>0$, $0<\kappa<2$, $\gamma,\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, and let $H$ be an $N\times N$ Wigner-type matrix, \cref{def:wigner-type}, with $p/N\le s_{ij}\le C/N$, $\sum_js_{ij}=1$ for all $i$, and relative moment bounds $\mu$, \cref{def:relative-moment-bounds}. Let $|\operatorname{Re}z|\le2-\kappa$ and $\operatorname{Im}z\ge N^{-1+\gamma}$. Then, with probability at least $1-N^{-D}$, $|G_{kl}(z)-m(z)\delta_{kl}|\le N^\varepsilon(N\operatorname{Im}z)^{-1/2}$ for all $k,l$ and $\bigl|\frac1N\operatorname{Tr}G(z)-m(z)\bigr|\le N^\varepsilon(N\operatorname{Im}z)^{-1}$. Here $m(z)=\int\frac{\rho_{sc}(dx)}{x-z}$ is the Stieltjes transform of the semicircle distribution, \cref{def:semicircle}. In particular this holds if all variances are $\frac1N$, with $C=p=1$. -/)
  (proof := /-- Apply \cref{thm:local-law-bulk-primitive} with $L=1$ and $w=1$ using \cref{lem:primitive-wigner-type-lower-bound,lem:qve-bulk-point-of-density}. The kernel of the variance matrix is a Markov kernel, so that the solution is $m$ and the density of states is the semicircle distribution, \cref{thm:qve-semicircle,cor:qve-semicircle-averaged}. Its density on $[-2+\kappa,2-\kappa]$ is at least $\frac1{2\pi}\sqrt{4-(2-\kappa)^2}$, \cref{lem:semicircle-density-bound}. -/)
  (latexEnv := "corollary")]
theorem exists_forall_localLaw_semicircle (C : ℝ) {p κ γ ε D : ℝ} (hp : 0 < p) (hκ : 0 < κ)
    (hκ2 : κ < 2) (hγ : 0 < γ) (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
      {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsWignerType H P → HasRelativeMomentBounds H P μ →
      (∀ i j, p / Fintype.card n ≤ varianceMatrix H P i j) → IsFlat (varianceMatrix H P) C →
      (∀ i, ∑ j, varianceMatrix H P i j = 1) → N₀ ≤ Fintype.card n →
      ∀ {z : ℂ}, |z.re| ≤ 2 - κ → (Fintype.card n : ℝ) ^ (-1 + γ) ≤ z.im →
      P {ω | (∀ k l, ‖(greenFunction (H ω) z -
            diagonal fun _ : n ↦ resolventTransform (semicircle 0 1) z) k l‖ ≤
          (Fintype.card n : ℝ) ^ ε * (√(Fintype.card n * z.im))⁻¹) ∧
        ‖(Fintype.card n : ℂ)⁻¹ * (greenFunction (H ω) z).trace -
            resolventTransform (semicircle 0 1) z‖ ≤
          (Fintype.card n : ℝ) ^ ε * (Fintype.card n * z.im)⁻¹}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  have hρ : 0 < √(4 - (2 - κ) ^ 2) / (2 * π) := by
    have : 0 < 4 - (2 - κ) ^ 2 := by nlinarith
    positivity
  obtain ⟨N₀, h⟩ := exists_forall_localLaw_of_isBulkPoint.{u, v} C p 1
    (half_pos hρ) one_pos hγ hε hD μ
  refine ⟨N₀ ⊔ 1, fun {n Ω _ _ _ P H} hW hμ hlow hC h1 hN {z} hz hzN ↦ ?_⟩
  have : Nonempty n := Fintype.card_pos_iff.1 (le_trans (le_max_right _ _) hN)
  have hN0 : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hz0 : 0 < z.im := (Real.rpow_pos_of_pos hN0 _).trans_le hzN
  let _ : MeasurableSpace n := ⊤
  have : DiscreteMeasurableSpace n := ⟨fun _ ↦ trivial⟩
  have := isMarkovKernel_toKernel (varianceMatrix_nonneg H P) h1
  have hsol : QVE.solution (varianceMatrix H P).toKernel 0 z =
      fun _ ↦ resolventTransform (semicircle 0 1) z := by
    ext x
    rw [← QVE.resolventTransform_spectralMeasure measurable_zero hz0,
      QVE.spectralMeasure_eq_semicircle]
  have hbulk : QVE.IsBulkPoint (varianceMatrix H P) (√(4 - (2 - κ) ^ 2) / (2 * π) / 2) 1 1 z.re :=
    .of_smul_volume_le (by linarith : -(2 - κ) < 2 - κ)
      ((smul_volume_restrict_le_semicircle (2 - κ)).trans_eq
        (QVE.densityOfStates_eq_semicircle _).symm) (abs_le.1 hz) (.inl rfl)
  have h2 := h (.of_div_card_le hp hW hC hlow hμ) (le_trans (le_max_left _ _) hN) hbulk hzN
    (w := fun _ ↦ 1) (by simp)
  rw [hsol] at h2
  have htr (A : Matrix n n ℂ) : (Fintype.card n : ℂ)⁻¹ *
      ∑ k, 1 * (A k k - resolventTransform (semicircle 0 1) z) =
        (Fintype.card n : ℂ)⁻¹ * A.trace - resolventTransform (semicircle 0 1) z := by
    simp_rw [one_mul]
    rw [sum_sub_distrib, mul_sub, sum_const, card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ (by exact_mod_cast hN0.ne')]
    simp only [Matrix.trace, diag_apply]
  simpa only [htr] using h2

/-! ### Delocalisation of all eigenvectors -/

/-- **Delocalization of all eigenvectors for equal row sums.** Let `H` be a Wigner-type matrix of
dimension `N ≥ N₀` with variances between `p / N` and `C / N` and relative moment bounds `μ`, such that all
row sums of the variance matrix are equal, for example with all variances `1 / N`. Then with
probability at least `1 - N ^ (-D)` every eigenvector `u` of `H` satisfies
`|u k| ^ 2 ≤ N ^ (-1 + ε) * ∑ j, |u j| ^ 2` for all `k`. -/
@[blueprint "cor:delocalization-equal-row-sums"
  (title := /-- Delocalization of eigenvectors for equal row sums -/)
  (statement := /-- For all $C\in\mathbb R$, $p,\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, and let $H$ be an $N\times N$ Wigner-type matrix, \cref{def:wigner-type}, with $p/N\le s_{ij}\le C/N$ and relative moment bounds $\mu$, \cref{def:relative-moment-bounds}, such that $\sum_js_{ij}$ does not depend on $i$. Then, with probability at least $1-N^{-D}$, every eigenvector $u$ of $H$ satisfies $|u_k|^2\le N^{-1+\varepsilon}\|u\|^2$ for all $k$. -/)
  (proof := /-- Apply \cref{cor:delocalization-matrix} with $L=1$, see \cref{lem:primitive-wigner-type-lower-bound}. The solution is bounded by $p^{-1/2}$, \cref{lem:solution-bounded-equal-row-sums}. -/)
  (latexEnv := "corollary")]
theorem exists_forall_norm_sq_eigenvector_le_of_sum_eq_sum (C : ℝ) {p ε D : ℝ} (hp : 0 < p)
    (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
      {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsWignerType H P → HasRelativeMomentBounds H P μ →
      (∀ i j, p / Fintype.card n ≤ varianceMatrix H P i j) → IsFlat (varianceMatrix H P) C →
      (∀ i j, ∑ k, varianceMatrix H P i k = ∑ k, varianceMatrix H P j k) → N₀ ≤ Fintype.card n →
      P {ω | ∀ (u : n → ℂ) (E : ℝ), H ω *ᵥ u = (E : ℂ) • u →
        ∀ k, ‖u k‖ ^ 2 ≤ (Fintype.card n : ℝ) ^ (-1 + ε) * ∑ j, ‖u j‖ ^ 2}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨N₀, h⟩ := exists_forall_norm_sq_eigenvector_le_of_bounded_solution.{u, v} C p (√p)⁻¹ 1
    hε hD μ
  refine ⟨N₀, fun {n Ω _ _ _ P H} hW hμ hlow hC hs hN ↦ ?_⟩
  let _ : MeasurableSpace n := ⊤
  have : DiscreteMeasurableSpace n := ⟨fun _ ↦ trivial⟩
  exact h (.of_div_card_le hp hW hC hlow hμ) (solutionBoundedBy_of_sum_eq_sum hp hlow hs) hN

/-! ### Rigidity at the extreme edges -/

/-- **Rigidity at the extreme edges for equal row sums.** Let `H` be a Wigner-type matrix of
dimension `N ≥ N₀` with variances between `p / N` and `C / N` and relative moment bounds `μ`, such that all
row sums of the variance matrix are equal. Let `τ` be at distance at most `δ` from the largest or the
smallest point `e` of the support of the density of states, on the side of the support. With
probability at least `1 - N ^ (-D)` the eigenvalue that belongs to `τ` is at distance at most
`N ^ (-2 / 3 + ε)` from `τ`, for all such `τ`. The number `δ` depends only on `C` and `p`. For the smallest
point itself there is no eigenvalue that belongs to it. -/
@[blueprint "cor:rigidity-extreme-edge-equal-row-sums"
  (title := /-- Rigidity at the extreme edges for equal row sums -/)
  (statement := /-- For all $C\in\mathbb R$ and $p>0$ there is $\delta>0$ such that for all $\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, and let $H$ be an $N\times N$ Wigner-type matrix, \cref{def:wigner-type}, with $p/N\le s_{ij}\le C/N$ and relative moment bounds $\mu$, \cref{def:relative-moment-bounds}, such that $\sum_js_{ij}$ does not depend on $i$. Let $\rho$ be the density of states of the variance matrix, \cref{def:matrix-density-of-states}, with support $K$, and let $\lambda_0\ge\lambda_1\ge\dots$ be the eigenvalues of $H$, \cref{def:sorted-eigenvalues}. Then, with probability at least $1-N^{-D}$, the following holds for all $\tau$ and $k$ with $N-k=\lceil N\rho((-\infty,\tau])\rceil$. If $\max K-\delta\le\tau\le\max K$ or $\min K\le\tau\le\min K+\delta$, then $|\lambda_k-\tau|\le N^{\varepsilon-2/3}$. -/)
  (proof := /-- Apply \cref{thm:rigidity-extreme-edge} with $L=1$, see \cref{lem:primitive-wigner-type-lower-bound}. The solution is bounded by $p^{-1/2}$, \cref{lem:solution-bounded-equal-row-sums}. -/)
  (latexEnv := "corollary")]
theorem exists_forall_abs_sortedEigenvalues_sub_le_of_sum_eq_sum (C : ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ε D : ℝ}, 0 < ε → 0 < D → ∀ μ : ℕ → ℝ,
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsWignerType H P → HasRelativeMomentBounds H P μ →
      (∀ i j, p / Fintype.card n ≤ varianceMatrix H P i j) → IsFlat (varianceMatrix H P) C →
      (∀ i j, ∑ k, varianceMatrix H P i k = ∑ k, varianceMatrix H P j k) → N₀ ≤ Fintype.card n →
      P {ω | ∀ (τ : ℝ) (k : Fin (Fintype.card n)), (Fintype.card n : ℤ) - k =
            ⌈Fintype.card n * (densityOfStates (varianceMatrix H P)).real (Set.Iic τ)⌉ →
          (∀ e, IsGreatest (densityOfStates (varianceMatrix H P)).support e →
            e - δ ≤ τ → τ ≤ e →
            |(H ω).sortedEigenvalues k - τ| ≤ (Fintype.card n : ℝ) ^ (ε - 2 / 3)) ∧
          ∀ e, IsLeast (densityOfStates (varianceMatrix H P)).support e →
            e ≤ τ → τ ≤ e + δ →
            |(H ω).sortedEigenvalues k - τ| ≤ (Fintype.card n : ℝ) ^ (ε - 2 / 3)}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_forall_abs_sortedEigenvalues_sub_le_of_extreme_edge.{u, v} C p (√p)⁻¹ 1
  refine ⟨δ, hδ, fun hε hD μ ↦ (h hε hD μ).imp fun N₀ h ↦ ?_⟩
  exact fun hW hμ hlow hC hs hN ↦
    h (.of_div_card_le hp hW hC hlow hμ) (solutionBoundedBy_of_sum_eq_sum hp hlow hs) hN

/-- **Rigidity at the edges `-2` and `2`.** Let `H` be a Wigner-type matrix of dimension `N ≥ N₀` with
variances between `p / N` and `C / N`, with relative moment bounds `μ`, and with row sums of the
variances equal to `1`, for example with all variances `1 / N`. For `τ ∈ [-2, 2]` at distance at most `δ`
from `-2` or `2`, let `k` be the label with `N - k = ⌈N F(τ)⌉` for the distribution function `F` of the semicircle
distribution. With probability at least `1 - N ^ (-D)` the `k`-th eigenvalue from above is at distance at
most `N ^ (-2 / 3 + ε)` from `τ`, for all such `τ`. For `τ = -2` there is no label. -/
@[blueprint "cor:rigidity-extreme-edge-semicircle"
  (title := /-- Rigidity at the edges of the semicircle -/)
  (statement := /-- For all $C\in\mathbb R$ and $p>0$ there is $\delta>0$ such that for all $\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, and let $H$ be an $N\times N$ Wigner-type matrix, \cref{def:wigner-type}, with $p/N\le s_{ij}\le C/N$, $\sum_js_{ij}=1$ for all $i$, and relative moment bounds $\mu$, \cref{def:relative-moment-bounds}. Let $F$ be the distribution function of the semicircle distribution, \cref{def:semicircle}, and let $\lambda_0\ge\lambda_1\ge\dots$ be the eigenvalues of $H$, \cref{def:sorted-eigenvalues}. Then, with probability at least $1-N^{-D}$, $|\lambda_k-\tau|\le N^{\varepsilon-2/3}$ for all $k$ and all $\tau\in[-2,-2+\delta]\cup[2-\delta,2]$ with $N-k=\lceil NF(\tau)\rceil$. In particular this holds if all variances are $\frac1N$, with $C=p=1$. -/)
  (proof := /-- Apply \cref{cor:rigidity-extreme-edge-equal-row-sums}. The density of states is the semicircle distribution by \cref{cor:qve-semicircle-averaged}, and its support is $[-2,2]$ by \cref{lem:semicircle-standard-support}. -/)
  (latexEnv := "corollary")]
theorem exists_forall_abs_sortedEigenvalues_sub_le_semicircle (C : ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ε D : ℝ}, 0 < ε → 0 < D → ∀ μ : ℕ → ℝ,
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
      {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsWignerType H P → HasRelativeMomentBounds H P μ →
      (∀ i j, p / Fintype.card n ≤ varianceMatrix H P i j) → IsFlat (varianceMatrix H P) C →
      (∀ i, ∑ j, varianceMatrix H P i j = 1) → N₀ ≤ Fintype.card n →
      P {ω | ∀ τ ∈ Set.Icc (-2) (-2 + δ) ∪ Set.Icc (2 - δ) 2, ∀ k : Fin (Fintype.card n),
          (Fintype.card n : ℤ) - k = ⌈Fintype.card n * (semicircle 0 1).real (Set.Iic τ)⌉ →
          |(H ω).sortedEigenvalues k - τ| ≤ (Fintype.card n : ℝ) ^ (ε - 2 / 3)}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_abs_sortedEigenvalues_sub_le_of_sum_eq_sum.{u, v} C hp
  refine ⟨δ, hδ, fun hε hD μ ↦ ?_⟩
  obtain ⟨N₀, h⟩ := h hε hD μ
  refine ⟨N₀ ⊔ 1, fun {n Ω _ _ _ P H} hW hμ hlow hC h1 hN ↦ ?_⟩
  have : Nonempty n := Fintype.card_pos_iff.1 (le_trans (le_max_right _ _) hN)
  let _ : MeasurableSpace n := ⊤
  have : DiscreteMeasurableSpace n := ⟨fun _ ↦ trivial⟩
  have := isMarkovKernel_toKernel (varianceMatrix_nonneg H P) h1
  have h2 := h hW hμ hlow hC (fun i j ↦ (h1 i).trans (h1 j).symm) (le_trans (le_max_left _ _) hN)
  have hd : densityOfStates (varianceMatrix H P) = semicircle 0 1 :=
    QVE.densityOfStates_eq_semicircle _
  rw [hd, support_semicircle_zero_one] at h2
  refine (measure_mono (Set.compl_subset_compl.2 ?_)).trans h2
  intro ω hω τ hτ k hk
  have h22 : (-2 : ℝ) ≤ 2 := by norm_num
  rcases hτ with hτ | hτ
  · exact (hω τ k hk).2 _ (isLeast_Icc h22) hτ.1 hτ.2
  · exact (hω τ k hk).1 _ (isGreatest_Icc h22) hτ.1 hτ.2

end RandomMatrix

end

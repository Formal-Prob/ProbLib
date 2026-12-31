/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.Probability.Semicircle
public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import ProbLib.RandomMatrix.Universality.CouplingPath

import Architect
import ProbLib.QVE.Regularity.SemicircleDensity
import ProbLib.QVE.Semicircle
import ProbLib.RandomMatrix.Universality.BulkRigidity

/-!
# Eigenvalues of the Gaussian ensembles are rigid sequences

The ordered eigenvalues of a GOE or GUE matrix are rigid, in the sense of `RandomMatrix.IsRigidNear`,
near the label of a point `q` of the bulk of the semicircle distribution, with overwhelming probability.
The density is the density `√(4 - q ^ 2) / (2 π)` of the semicircle distribution at `q`. Both ensembles
are treated as perturbations of the matrix with all variances `1 / N`, of size `0` for the GUE and
`1 / N` for the GOE.

## Main statements

* `RandomMatrix.exists_forall_isRigidNear_gaussianEnsemble`

## Tags

Gaussian orthogonal ensemble, Gaussian unitary ensemble, rigidity, eigenvalue, semicircle distribution
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace RandomMatrix

universe u v

/-- **Rigidity of the Gaussian ensembles near a point of the bulk.** Let `|q| ≤ 2 - κ`, and let `r` be a
label for which `N - r` differs by at most one from the semicircle prediction `N F(q)` for the
number of eigenvalues at or below `q`. With probability at least
`1 - N ^ (-D)` the ordered eigenvalues of a GOE or GUE matrix of dimension `N ≥ N₀` are rigid near `r`, with
the semicircle density at `q` and the error `N ^ (-1 + ε)`. -/
@[blueprint "thm:rigid-near-gaussian"
  (title := /-- Rigidity of the Gaussian ensembles -/)
  (statement := /-- Let $0<\kappa<2$. There are $c_0,A>0$ such that for all $0<c_1\le c_0$ and $\varepsilon,D>0$ there is $N_0$ with the following property. Let $N\ge N_0$, let $U$ be an $N\times N$ matrix from the GOE or the GUE, \cref{def:gaussian-ensemble-beta}, let $|q|\le2-\kappa$, and let $r\in\{0,\dots,N-1\}$ satisfy $|NF(q)-(N-r)|\le1$, where $F$ is the distribution function of the semicircle distribution, \cref{def:semicircle}. Then, with probability at least $1-N^{-D}$, the eigenvalues $g_0\ge g_1\ge\dots$ of $U$, \cref{def:sorted-eigenvalues}, are rigid near $r$ with density $\frac1{2\pi}\sqrt{4-q^2}$, constants $c_1,\frac{c_1}A,A$ and error $N^{-1+\varepsilon}$, \cref{def:rigid-near}. -/)
  (proof := /-- Let $s$ be the matrix with all entries $\frac1N$. By \cref{lem:gaussian-ensemble-variance} the variance matrix of $U$ is a perturbation of $s$ of size $\frac1N$, \cref{def:qve-bulk-perturbation}, at the point $q$, which is in the bulk by \cref{prop:bulk-point-semicircle}. The moment bounds hold by \cref{thm:gaussian-hermitian-moments,lem:gaussian-ensemble-parameters}, so that $U$ satisfies \cref{def:primitive-wigner-type} by \cref{lem:primitive-wigner-type-lower-bound,thm:gaussian-hermitian-wigner-type}. The density of states of $s$ is the semicircle distribution, \cref{cor:qve-semicircle-averaged}, and its density is given by \cref{prop:density-at-semicircle}. Apply \cref{cor:rigid-near-bulk-small}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_isRigidNear_gaussianEnsemble {κ : ℝ} (hκ : 0 < κ) (hκ2 : κ < 2) :
    ∃ c₀ A : ℝ, 0 < c₀ ∧ 0 < A ∧ ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₀ → ∀ ε D : ℝ, 0 < ε → 0 < D →
      ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
        {P : Measure Ω} {U : Ω → Matrix n n ℂ} {β q : ℝ}, IsGaussianEnsemble U P β →
        |q| ≤ 2 - κ → N₀ ≤ Fintype.card n → ∀ {r : Fin (Fintype.card n)},
        |Fintype.card n * (semicircle 0 1).real (Set.Iic q) - (Fintype.card n - r)| ≤ 1 →
        P {ω | IsRigidNear (U ω).sortedEigenvalues r (√(4 - q ^ 2) / (2 * Real.pi)) c₁ (c₁ / A) A
            ((Fintype.card n : ℝ) ^ (-1 + ε))}ᶜ ≤ ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨μ, hμ⟩ := exists_hasRelativeMomentBounds_of_isGaussianHermitian.{u, v}
  have hκ4 : 0 < κ * (4 - κ) := mul_pos hκ (by linarith)
  obtain ⟨c₀, A, hc₀, hA, h⟩ := exists_forall_isRigidNear_sortedEigenvalues_of_sq_le.{u, v}
    2 1 1 1 1 μ (r := √(κ * (4 - κ)) / 4) (by positivity) one_pos
  refine ⟨c₀, A, hc₀, hA, fun c₁ hc₁ hc₁₀ ε D hε hD ↦ ?_⟩
  obtain ⟨N₀, h₁⟩ := h c₁ hc₁ hc₁₀ ε D 1 hε hD zero_le_one
  refine ⟨N₀, fun {n Ω _ _ _ P U β q} hU hq hN r hr ↦ ?_⟩
  let _ : MeasurableSpace n := ⊤
  have : DiscreteMeasurableSpace n := ⟨fun _ ↦ trivial⟩
  have hn : 0 < Fintype.card n := r.pos
  have : Nonempty n := Fintype.card_pos_iff.1 hn
  have hn' : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast hn
  obtain ⟨hv, hsum⟩ := hU.varianceMatrix_bounds
  have hG := hU.isGaussianHermitian
  have hW := hG.isWignerType
  have hq2 : |q| < 2 := by linarith
  let s : Matrix n n ℝ := of fun _ _ ↦ 1 / (Fintype.card n : ℝ)
  have h0 (i j : n) : 0 ≤ s i j := by simp [s]
  have hs1 (i : n) : ∑ j, s i j = 1 := by simp [s]
  have hsC (i j : n) : s i j ≤ 2 / Fintype.card n := by
    simp only [s, of_apply]; gcongr; norm_num
  have hsp : s.IsUniformlyPrimitive 1 1 := ⟨one_pos, one_ne_zero, by simp [s]⟩
  have hsq : √(κ * (4 - κ)) / 4 ≤ √(4 - q ^ 2) / 4 := by
    gcongr
    nlinarith [sq_abs q, abs_nonneg q]
  have hb := QVE.isBulkPoint_of_sum_eq_one (δ := 1) (L := 1) h0 hs1 hq2 hsq (.inl rfl)
  have := isMarkovKernel_toKernel h0 hs1
  have h2 := h₁ (H := U) (s := s) (τ := q) (t := (Fintype.card n : ℝ)⁻¹)
    (.of_div_card_le one_pos hW (fun i j ↦ (hv i j).2) (fun i j ↦ (hv i j).1) (hμ hG))
    ⟨h0, hsC, fun _ _ ↦ rfl, hsp, varianceMatrix_nonneg _ _, fun i j ↦ (hv i j).2,
      hW.varianceMatrix_comm, hsum, hb⟩ (.inl rfl) (by
      rw [one_div, sq]
      exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hn')) hN (i := r)
    (by rwa [show densityOfStates s = _ from QVE.densityOfStates_eq_semicircle _])
  rwa [QVE.densityAt_of_sum_eq_one h0 hs1 hsp hsC (fun _ _ ↦ rfl) hq2 (.inl rfl)] at h2

end RandomMatrix

end

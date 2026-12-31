/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.QVE.Regularity.BulkDensity
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.Model.GaussianEnsemble
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType
public import ProbLib.RandomMatrix.Universality.CouplingPath
public import ProbLib.RandomMatrix.Universality.GapComparison

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.LinearAlgebra.AffineSpectrum
import ProbLib.LinearAlgebra.DiagonalPerturbation
import ProbLib.LinearAlgebra.TraceNorm
import ProbLib.Probability.ComparisonBounds
import ProbLib.Probability.IntervalGrid
import ProbLib.Probability.MomentInequality
import ProbLib.QVE.Regularity.SemicircleDensity
import ProbLib.RandomMatrix.DysonBrownian.EigenvalueKernel
import ProbLib.RandomMatrix.Model.GaussianSubmatrix
import ProbLib.RandomMatrix.Universality.BulkRigidity
import ProbLib.RandomMatrix.Universality.GaussianRigidity

/-!
# Gap universality for matrices with a small Gaussian part

Let `H` be a Wigner-type matrix and `U` an independent GUE matrix, or `H` real and `U` a GOE matrix. We
compare the gaps of `H + √t • U` in the bulk with the gaps in the middle of the spectrum of a matrix `G`
of the same Gaussian ensemble, for `t` of the order `N ^ (-1 + 1 / 8)`.

For a fixed matrix `H` whose spectrum is regular near the label this is the comparison of gaps
`RandomMatrix.exists_gap_comparison`. By the invariance of the Gaussian ensembles only the eigenvalues of
`H` matter. A Wigner-type matrix has a regular spectrum with large probability, and we integrate over `H`.

## Main statements

* `RandomMatrix.exists_gap_comparison_matrix`: the comparison of gaps for a fixed Hermitian matrix.
* `RandomMatrix.exists_forall_abs_integral_gap_add_sub_le`: gaps of `H + √t • U`.

## Tags

random matrix, universality, eigenvalue gap, Gaussian divisible ensemble
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace RandomMatrix

open scoped Matrix.Norms.L2Operator in
/-- All eigenvalues of a Wigner-type matrix are at most `N / R` in absolute value with probability
`1 - R ^ 2 * C / N`. This rough bound follows from the second moments. -/
@[blueprint "lem:eigenvalues-at-most-dimension"
  (title := /-- A rough bound for the eigenvalues -/)
  (statement := /-- Let $H$ be of Wigner type, \cref{def:wigner-type}, of dimension $N$ with $\mathbb E|h_{ij}|^2\le\frac CN$, \cref{def:variance-matrix,def:flat}, and let $R>0$. Then $|\lambda_j|\le\frac NR$ for all eigenvalues, \cref{def:sorted-eigenvalues}, with probability at least $1-R^2CN^{-1}$. -/)
  (proof := /-- $\max_j|\lambda_j|^2\le\sum_{a,b}|h_{ab}|^2$, \cref{cor:sorted-eigenvalues-norm,lem:opnorm-le-hs}, and the right side has expectation at most $CN$. Use Markov's inequality. -/)
  (latexEnv := "lemma")]
private theorem measure_compl_forall_abs_sortedEigenvalues_le {n Ω : Type*} [Fintype n]
    [DecidableEq n] {_ : MeasurableSpace Ω} {P : Measure Ω} {H : Ω → Matrix n n ℂ} {C R : ℝ}
    (hH : IsWignerType H P) (hC : IsFlat (varianceMatrix H P) C) (hR : 0 < R) :
    P {ω | ∀ j, |(H ω).sortedEigenvalues j| ≤ Fintype.card n / R}ᶜ ≤
      ENNReal.ofReal (R ^ 2 * C * (Fintype.card n : ℝ) ^ (-1 : ℝ)) := by
  have := hH.isProbabilityMeasure
  rcases isEmpty_or_nonempty n with hn | ⟨⟨a₀⟩⟩
  · have : {ω | ∀ j, |(H ω).sortedEigenvalues j| ≤ Fintype.card n / R} = Set.univ :=
      Set.eq_univ_of_forall fun ω j ↦ absurd j.pos (by simp)
    rw [this]
    simp
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a₀⟩)
  have hi (a b : n) : Integrable (fun ω ↦ ‖H ω a b‖ ^ 2) P :=
    (hH.memLp_two a b).integrable_norm_pow'
  have hi' : Integrable (fun ω ↦ ∑ a, ∑ b, ‖H ω a b‖ ^ 2) P :=
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hi a b
  have hE : ∫ ω, ∑ a, ∑ b, ‖H ω a b‖ ^ 2 ∂P ≤ C * Fintype.card n := by
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hi a b]
    calc _ ≤ ∑ _a : n, ∑ _b : n, C / (Fintype.card n : ℝ) := Finset.sum_le_sum fun a _ ↦ by
          rw [integral_finsetSum _ fun b _ ↦ hi a b]
          exact Finset.sum_le_sum fun b _ ↦ hC a b
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  have hm := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦ by positivity) hi'
    ((Fintype.card n / R) ^ 2)
  have hs : {ω | ∀ j, |(H ω).sortedEigenvalues j| ≤ Fintype.card n / R}ᶜ ⊆
      {ω | (Fintype.card n / R) ^ 2 ≤ ∑ a, ∑ b, ‖H ω a b‖ ^ 2} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω ⊢
    obtain ⟨j, hj⟩ := hω
    exact (Real.le_sqrt' (by positivity)).1
      (hj.le.trans ((abs_sortedEigenvalues_le_norm _ j).trans (l2_opNorm_le_sqrt_sum_norm_sq _)))
  refine (measure_mono hs).trans (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ?_ |>.2 ?_)
  · have := hC.nonneg a₀
    positivity
  · rw [Real.rpow_neg_one]
    have h := hm.trans hE
    rw [← le_div_iff₀' (by positivity)] at h
    refine h.trans_eq ?_
    field_simp

/-- The law of the eigenvalues of `A + t • U` depends only on the eigenvalues of `A`. -/
-- leanbrowse: supporting = invariance
@[blueprint "lem:expectation-depends-on-spectrum"
  (title := /-- The spectrum with a Gaussian part depends on the initial spectrum -/)
  (statement := /-- Let $U$ belong to the Gaussian ensemble with parameter $\beta$, \cref{def:gaussian-ensemble-beta}, and let $A,D$ be Hermitian with the same eigenvalues, and real if $\beta=1$. Then the eigenvalues, \cref{def:sorted-eigenvalues}, of $A+tU$ and $D+tU$ have the same expectations for every measurable function and all real $t$. -/)
  (proof := /-- The law of both is given by the eigenvalue kernel, \cref{def:eigenvalue-kernel}, at the common spectrum, \cref{thm:eigenvalue-kernel-intertwining}. -/)
  (latexEnv := "lemma")]
theorem IsGaussianEnsemble.integral_sortedEigenvalues_add {n Ω : Type*} [Fintype n]
    [DecidableEq n] {_ : MeasurableSpace Ω} {P : Measure Ω} {U : Ω → Matrix n n ℂ}
    {β : ℝ} (hU : IsGaussianEnsemble U P β) {A D : Matrix n n ℂ} (hA : A.IsHermitian)
    (hD : D.IsHermitian) (hAr : β = 1 → ∀ i j, (A i j).im = 0)
    (hDr : β = 1 → ∀ i j, (D i j).im = 0) (h : A.sortedEigenvalues = D.sortedEigenvalues) (t : ℝ)
    {Φ : (Fin (Fintype.card n) → ℝ) → ℝ} (hΦ : Measurable Φ) :
    ∫ ω, Φ (A + t • U ω).sortedEigenvalues ∂P = ∫ ω, Φ (D + t • U ω).sortedEigenvalues ∂P := by
  have := hU.isProbabilityMeasure
  have hm (M : Matrix n n ℂ) : AEMeasurable (fun ω ↦ (M + t • U ω).sortedEigenvalues) P :=
    ((measurable_sortedEigenvalues_add_smul M t).comp hU.measurable).aemeasurable
  have e₁ := hU.map_sortedEigenvalues_eq hA hAr 1 t
  have e₂ := hU.map_sortedEigenvalues_eq hD hDr 1 t
  simp only [one_smul] at e₁ e₂
  rw [← integral_map (hm A) hΦ.aestronglyMeasurable, ← integral_map (hm D) hΦ.aestronglyMeasurable,
    e₁, e₂, h]

/-- Diagonalize a fixed input in law, relabelling the noise by `Fin N`. -/
-- leanbrowse: supporting = diagonalization in law
@[blueprint "lem:edge-add-diagonal"
  (title := /-- Diagonalization in law -/)
  (statement := /-- Let $M$ be Hermitian, real if $\beta=1$, and $U$ a Gaussian ensemble in class $\beta$, \cref{def:gaussian-ensemble-beta}. For any real $c$, measurable tests of the ordered eigenvalues \cref{def:sorted-eigenvalues} of $M+cU$ have the same expectation after replacing $M$ by the diagonal of its ordered spectrum and reindexing $U$ by any enumeration. -/)
  (proof := /-- Reindex by \cref{lem:gaussian-ensemble-reindex,lem:gaussian-ensemble-hermitian,lem:sorted-eigenvalues-reindex}. The diagonal is Hermitian with the same ordered eigenvalues by \cref{lem:real-diagonal-adjoint,lem:sorted-eigenvalues-antitone,lem:diagonal-decreasing-eigenvalues}. Apply \cref{lem:expectation-depends-on-spectrum}. -/)
  (latexEnv := "lemma")]
theorem IsGaussianEnsemble.integral_add_eq_diagonal {n Ω : Type*} [Fintype n] [DecidableEq n]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {U : Ω → Matrix n n ℂ} {M : Matrix n n ℂ}
    {β : ℝ} (hU : IsGaussianEnsemble U P β) (hM : M.IsHermitian)
    (hr : β = 1 → ∀ i j, (M i j).im = 0) (e : Fin (Fintype.card n) ≃ n) (c : ℝ)
    {f : (Fin (Fintype.card n) → ℝ) → ℝ} (hf : Measurable f) :
    ∫ ω, f (M + c • U ω).sortedEigenvalues ∂P =
      ∫ ω, f (fun j ↦ (diagonal (fun k ↦ (M.sortedEigenvalues k : ℂ)) +
        c • (U ω).submatrix e e).sortedEigenvalues (Fin.cast (Fintype.card_fin _).symm j)) ∂P := by
  let N := Fintype.card n
  let cs := Fin.cast (Fintype.card_fin N).symm
  let D := diagonal (fun j ↦ (M.sortedEigenvalues j : ℂ))
  have hD : D.IsHermitian := isHermitian_diagonal_ofReal _
  have hDr : β = 1 → ∀ i j, (D i j).im = 0 := by
    intro _ i j
    rcases eq_or_ne i j with rfl | h
    · simp [D]
    · simp [D, h]
  have hspec : (M.submatrix e e).sortedEigenvalues = D.sortedEigenvalues := by
    funext j
    rw [hM.sortedEigenvalues_submatrix_equiv e, sortedEigenvalues_diagonal_fin
      (sortedEigenvalues_antitone M)]
  refine Eq.trans ?_ ((hU.submatrix_equiv e).integral_sortedEigenvalues_add (hM.submatrix e) hD
    (fun h i j ↦ hr h _ _) hDr hspec c (Φ := fun v ↦ f fun j ↦ v (cs j))
    (hf.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (cs j))))
  refine integral_congr_ae (.of_forall fun ω ↦ congrArg f (funext fun j ↦ ?_))
  exact ((hM.add ((hU.isHermitian ω).smul (star_trivial _))).sortedEigenvalues_submatrix_equiv
    e (cs j)).symm

/-- The comparison of gaps `RandomMatrix.exists_gap_comparison` for a Hermitian matrix `A`, on any finite
index set, in place of a diagonal matrix. -/
@[blueprint "prop:gap-comparison-matrix"
  (title := /-- Comparison of gaps for a fixed matrix -/)
  (statement := /-- Let $c_1,c,C,\kappa>0$, $0<\delta\le\frac18$ and $\varepsilon,\theta\ge0$ with $\theta+\varepsilon<\frac\delta{12}$. There is $N_0$ such that \cref{thm:gap-comparison} holds for $N\ge N_0$ if the diagonal matrix with entries $V$ is replaced by a Hermitian matrix $A$ with eigenvalues $V$, \cref{def:sorted-eigenvalues}, which is real if $\beta=1$. That is, the gaps of $A+\sqrt tU$ at the label $i$ and the gaps of $aG$ at the label $r$ have the same expectations up to $K(m'+1)N^{-\theta}+4B\,\mathbb P(E^c)$, where $m'$ is the number of gaps. -/)
  (proof := /-- Diagonalize $A$ by \cref{lem:edge-add-diagonal}. Rename the indices with \cref{lem:gaussian-ensemble-reindex,lem:sorted-eigenvalues-reindex} and use \cref{thm:gap-comparison}. -/)
  (latexEnv := "proposition")]
theorem exists_gap_comparison_matrix.{u, v, w} {c₁ c C κ δ ε θ : ℝ} (m : ℝ) (hc₁ : 0 < c₁)
    (hc : 0 < c) (hC : 0 < C) (hκ : 0 < κ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (hε : 0 ≤ ε)
    (hθ : 0 ≤ θ) (hθε : θ + ε < δ / 12) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} {Ω' : Type w} [Fintype n] [DecidableEq n]
      {_ : MeasurableSpace Ω} {_ : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
      {A : Matrix n n ℂ} {U : Ω → Matrix n n ℂ} {G : Ω' → Matrix n n ℂ} {E : Set Ω'}
      {i r : Fin (Fintype.card n)} {ϱ t a β B : ℝ} {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ}
      {K : ℝ≥0},
      N₀ ≤ Fintype.card n → IsGaussianEnsemble U P β → IsGaussianEnsemble G P' β →
      A.IsHermitian → (β = 1 → ∀ i j, (A i j).im = 0) →
      (∀ j, |A.sortedEigenvalues j| ≤ Fintype.card n) →
      IsRigidNear A.sortedEigenvalues i ϱ c₁ c C ((Fintype.card n : ℝ) ^ (-1 + ε)) →
      (Fintype.card n : ℝ) ^ (-1 + δ) ≤ κ * t → t ≤ κ * (Fintype.card n : ℝ) ^ (-1 + δ) →
      1 ≤ κ * a → MeasurableSet E →
      (∀ ω ∈ E, (∀ j, |A.sortedEigenvalues i +
          a * ((G ω).sortedEigenvalues j - (G ω).sortedEigenvalues r)| ≤ Fintype.card n) ∧
        IsRigidNear (fun j ↦ A.sortedEigenvalues i + a * ((G ω).sortedEigenvalues j -
          (G ω).sortedEigenvalues r)) r ϱ c₁ c C ((Fintype.card n : ℝ) ^ (-1 + ε))) →
      LipschitzWith K F → (∀ x, |F x| ≤ B) → ∀ l l' : ι → Fin (Fintype.card n),
      HasMatchingOffsets i r l l' m →
      |∫ ω, F ((Fintype.card n : ℝ) • fun q ↦ (A + √t • U ω).sortedEigenvalues i -
          (A + √t • U ω).sortedEigenvalues (l q)) ∂P -
        ∫ ω, F ((Fintype.card n : ℝ) • fun q ↦ a * ((G ω).sortedEigenvalues r -
          (G ω).sortedEigenvalues (l' q))) ∂P'| ≤
          K * ((Fintype.card ι + 1) * (Fintype.card n : ℝ) ^ (-θ)) + 4 * B * P'.real Eᶜ := by
  obtain ⟨N₀, h⟩ := exists_gap_comparison.{v, w} m hc₁ hc hC hκ hδ hδ' hε hθ hθε
  refine ⟨N₀, ?_⟩
  intro n Ω Ω' _ _ _ _ P P' A U G E i r ϱ t a β B ι _ F K hN hU hG hA hAr hAN hR ht ht' ha hE hEg hF
    hB l l' offsets
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  have key (M : Matrix n n ℂ) (hM : M.IsHermitian) (j : Fin (Fintype.card n)) :
      (M.submatrix e e).sortedEigenvalues (Fin.cast (Fintype.card_fin _).symm j) =
        M.sortedEigenvalues j := hM.sortedEigenvalues_submatrix_equiv e _
  have h1 := h hN (hU.submatrix_equiv e) (hG.submatrix_equiv e) (sortedEigenvalues_antitone A)
    hAN hR ht ht' ha hE (by simpa only [key _ (hG.isHermitian _)] using hEg) hF hB l l' offsets
  simp only [key _ (hG.isHermitian _)] at h1
  rw [hU.integral_add_eq_diagonal hA hAr e √t (measurable_gap_function hF i l _)]
  exact h1

/-- With probability `1 - N ^ (-1 / 2)` a Wigner-type matrix has a regular spectrum near a label in the bulk
and eigenvalues of absolute value at most `N / 2`. The label and the density may come from a different
variance matrix `s` with nearly the same rows. -/
@[blueprint "lem:rigid-and-bounded-likely"
  (title := /-- Regular spectra of Wigner-type matrices -/)
  (statement := /-- Given $C,p,p',\mu$, $r>0$ and $K\ge0$, there are $c_0,A>0$ such that for all $0<c_1\le c_0$ and $\varepsilon>0$ there is $N_0$ with the following property. Let $H$ satisfy \cref{def:primitive-wigner-type} with constants $C,p',1,\mu$ and dimension $N\ge N_0$, and let its variance matrix be a perturbation of $s$ of size $t$ near $\tau$, \cref{def:qve-bulk-perturbation}, with $t^2\le\frac KN$. Let $\rho$ be the density of states of $s$, \cref{def:matrix-density-of-states,def:qve-density-at}, and $|N\rho((-\infty,\tau])-(N-i)|\le1$. With probability at least $1-N^{-1/2}$ the spectrum of $H$ is regular near $i$, \cref{def:rigid-near}, with density $\rho(\tau)$ and constants $c_1,\frac{c_1}A,A,N^{-1+\varepsilon}$, and $|\lambda_j|\le\frac N2$ for all $j$. -/)
  (proof := /-- \cref{cor:rigid-near-bulk-small,lem:eigenvalues-at-most-dimension,lem:two-likely-properties}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_isRigidNear_and_abs_le.{u, v} (C p p' K : ℝ) (μ : ℕ → ℝ) {r : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) :
    ∃ c₀ A : ℝ, 0 < c₀ ∧ 0 < A ∧ ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₀ → ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n]
        [MeasurableSpace n] [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω}
        {H : Ω → Matrix n n ℂ} {s : Matrix n n ℝ} {τ t : ℝ}, IsPrimitiveWignerType H P C p' 1 μ →
        QVE.IsBulkPerturbation s (varianceMatrix H P) C p 1 r 1 τ t →
        t ^ 2 ≤ K / Fintype.card n → N₀ ≤ Fintype.card n → ∀ {i : Fin (Fintype.card n)},
        |Fintype.card n * (densityOfStates s).real
          (Set.Iic τ) - (Fintype.card n - i)| ≤ 1 →
        P {ω | IsRigidNear (H ω).sortedEigenvalues i
            (QVE.densityAt s.toKernel 0 (uniformOn Set.univ) τ) c₁ (c₁ / A) A
            ((Fintype.card n : ℝ) ^ (-1 + ε)) ∧
          ∀ j, |(H ω).sortedEigenvalues j| ≤ Fintype.card n / 2}ᶜ ≤
            ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-1 / 2 : ℝ)) := by
  obtain ⟨c₀, A, hc₀, hA, h⟩ :=
    exists_forall_isRigidNear_sortedEigenvalues_of_sq_le.{u, v} C p p' 1 1 μ hr one_pos
  refine ⟨c₀, A, hc₀, hA, fun c₁ hc₁ hc₁₀ ε hε ↦ ?_⟩
  obtain ⟨N₁, h₁⟩ := h c₁ hc₁ hc₁₀ ε 1 K hε one_pos hK
  obtain ⟨N₂, h₂⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    (Real.eventually_mul_rpow_le (by norm_num : (-1 : ℝ) < -1 / 2) (1 + 2 ^ 2 * C)))
  refine ⟨max N₁ N₂, ?_⟩
  intro n Ω _ _ _ _ _ P H s τ t hH hs ht hN i hi
  have hC := hH.isFlat.nonneg (Fintype.equivFin n |>.symm i)
  refine measure_compl_inter_le_ofReal (by positivity) (by positivity)
    (h₁ hH hs (.inl rfl) ht (le_of_max_le_left hN) hi)
    (measure_compl_forall_abs_sortedEigenvalues_le hH.isWignerType hH.isFlat two_pos) ?_
  have := h₂ _ (le_of_max_le_right hN)
  linarith

/-- An event of probability `1 - N ^ (-1 / 2)` on which a Gaussian ensemble has a regular spectrum near the
labels in the middle and eigenvalues of absolute value at most `N / R`. -/
@[blueprint "lem:gaussian-reference-event"
  (title := /-- Regular spectra of the Gaussian ensembles -/)
  (statement := /-- There are $c_0,A>0$ such that for all $0<c_1\le c_0$ and $\varepsilon,R>0$ there is $N_0$ with the following property. Let $G$ belong to a Gaussian ensemble, \cref{def:gaussian-ensemble-beta}, of dimension $N\ge N_0$ with eigenvalues $\lambda_j$, \cref{def:sorted-eigenvalues}, and let $|\frac N2-k|\le1$. There is a measurable set $E$ with $\mathbb P(E^c)\le N^{-1/2}$ on which the spectrum of $G$ is regular near $k$, \cref{def:rigid-near}, with density $\frac1\pi$ and constants $c_1,\frac{c_1}A,A,N^{-1+\varepsilon}$, and $|\lambda_j|\le\frac NR$ for all $j$. -/)
  (proof := /-- Use \cref{thm:rigid-near-gaussian} at the point $0$. The semicircle distribution, \cref{def:semicircle}, gives $(-\infty,0]$ the mass $\frac12$, \cref{lem:semicircle-half-mass}, and has the density $\frac1\pi$ at $0$. The matrix $G$ is of Wigner type with variances at most $\frac2N$, \cref{thm:gaussian-hermitian-wigner-type,lem:goe-variances,lem:gue-variances}, so the eigenvalues are bounded by \cref{lem:eigenvalues-at-most-dimension}. Combine the two events, \cref{lem:two-likely-properties}, and choose a measurable set with \cref{lem:measurable-good-set}. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_reference_event.{u, v} : ∃ c₀ A : ℝ, 0 < c₀ ∧ 0 < A ∧
    ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₀ → ∀ ε R : ℝ, 0 < ε → 0 < R →
      ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
        {P : Measure Ω} {G : Ω → Matrix n n ℂ} {β : ℝ}, IsGaussianEnsemble G P β →
        N₀ ≤ Fintype.card n → ∀ {k : Fin (Fintype.card n)}, |(Fintype.card n / 2 : ℝ) - k| ≤ 1 →
        ∃ E, MeasurableSet E ∧ P.real Eᶜ ≤ (Fintype.card n : ℝ) ^ (-1 / 2 : ℝ) ∧ ∀ ω ∈ E,
          IsRigidNear (G ω).sortedEigenvalues k Real.pi⁻¹ c₁ (c₁ / A) A
            ((Fintype.card n : ℝ) ^ (-1 + ε)) ∧
          ∀ j, |(G ω).sortedEigenvalues j| ≤ Fintype.card n / R := by
  obtain ⟨c₀, A, hc₀, hA, h⟩ := exists_forall_isRigidNear_gaussianEnsemble.{u, v} one_pos
    (by norm_num)
  refine ⟨c₀, A, hc₀, hA, fun c₁ hc₁ hc₁₀ ε R hε hR ↦ ?_⟩
  obtain ⟨N₁, h₁⟩ := h c₁ hc₁ hc₁₀ ε 1 hε one_pos
  obtain ⟨N₂, h₂⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    (Real.eventually_mul_rpow_le (by norm_num : (-1 : ℝ) < -1 / 2) (1 + R ^ 2 * 2)))
  refine ⟨max N₁ N₂, ?_⟩
  intro n Ω _ _ _ P G β hG hN k hk
  have := hG.isProbabilityMeasure
  have hflat : IsFlat (varianceMatrix G P) 2 := by
    intro i j
    rcases hG with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h.varianceMatrix_eq]
    · split_ifs
      · rfl
      · gcongr; norm_num
    · rw [← one_div]; gcongr; norm_num
  have h₃ := h₁ hG (q := 0) (by norm_num) (le_of_max_le_left hN) (r := k) (by
    rw [measureReal_semicircle_Iic_zero, ← abs_neg]
    convert! hk using 2
    ring)
  have e : √(4 - (0 : ℝ) ^ 2) / (2 * Real.pi) = Real.pi⁻¹ := by
    rw [show (4 : ℝ) - 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    field_simp
  rw [e] at h₃
  exact exists_measurableSet_of_measureReal_not_le (ENNReal.toReal_le_of_le_ofReal (by positivity)
    (measure_compl_inter_le_ofReal (by positivity) (by positivity) h₃
      (measure_compl_forall_abs_sortedEigenvalues_le hG.isGaussianHermitian.isWignerType hflat hR)
      (by have := h₂ _ (le_of_max_le_right hN); linarith)))

/-- The scales in the comparison for matrices with a Gaussian part. -/
@[blueprint "lem:gaussian-divisible-scales"
  (title := /-- Scales for matrices with a Gaussian part -/)
  (statement := /-- Let $a,L\in\mathbb R$. For large $x$ we have $ax^{-1+1/800}\le x^{-1+1/400}$, $Lx^{-1/200}\le x^{-1/300}$ and $6x^{-1/2}\le x^{-1/300}$. -/)
  (proof := /-- \cref{lem:smaller-power-negligible}. -/)
  (latexEnv := "lemma")]
private theorem eventually_divisible_scales {a₁ L : ℝ} :
    ∀ᶠ x : ℝ in atTop, 0 < x ∧ a₁ * x ^ (-1 + 1 / 800 : ℝ) ≤ x ^ (-1 + 1 / 400 : ℝ) ∧
      L * x ^ (-(1 / 200) : ℝ) ≤ x ^ (-(1 / 300) : ℝ) ∧
      6 * x ^ (-1 / 2 : ℝ) ≤ x ^ (-(1 / 300) : ℝ) :=
  (eventually_gt_atTop 0).and ((Real.eventually_mul_rpow_le (by norm_num) _).and
    ((Real.eventually_mul_rpow_le (by norm_num) _).and
      (Real.eventually_mul_rpow_le (by norm_num) _)))

/-- The spectrum of the reference matrix after the affine map that moves the label `k` to the point `v` and
changes the density from `1 / π` to `d`. -/
@[blueprint "lem:rigid-affine-reference"
  (title := /-- The reference spectrum after an affine map -/)
  (statement := /-- Let $g$ be regular near $k$, \cref{def:rigid-near}, with density $\frac1\pi$ and constants $c_1,\frac{c_1}{A'},A',e'$, with $|g_j|\le\frac{Nr}4$ for all $j$. Let $|v|\le\frac N2$, $\frac r\pi\le d\le A_1$ and $\frac{e'}r\le e$. Then the numbers $v+\frac1{\pi d}(g_j-g_k)$ are at most $N$ in absolute value and are regular near $k$ with density $d$ and constants $c_1,\min(\frac{c_1}A,\frac{c_1}{\pi A_1A'}),\max(A,\frac{A'}r),e$. -/)
  (proof := /-- The factor $\frac1{\pi d}$ is between $\frac1{\pi A_1}$ and $\frac1r$. Use \cref{lem:rigid-near-affine,lem:rigid-near-mono}. -/)
  (latexEnv := "lemma")]
private theorem IsRigidNear.affine_reference {N : ℕ} {g : Fin N → ℝ} {k : Fin N}
    {c₁ A A' d r A₁ v e e' : ℝ} (h : IsRigidNear g k Real.pi⁻¹ c₁ (c₁ / A') A' e')
    (hg : ∀ j, |g j| ≤ N / (4 / r)) (hv : |v| ≤ N / 2) (hr : 0 < r) (hc₁ : 0 < c₁) (hA' : 0 < A')
    (hd : Real.pi⁻¹ * r ≤ d) (hd' : d ≤ A₁) (he : r⁻¹ * e' ≤ e) (he' : 0 ≤ e') :
    (∀ j, |v + Real.pi⁻¹ / d * (g j - g k)| ≤ N) ∧
      IsRigidNear (fun j ↦ v + Real.pi⁻¹ / d * (g j - g k)) k d c₁
        (min (c₁ / A) (Real.pi⁻¹ / A₁ * (c₁ / A'))) (max A (r⁻¹ * A')) e := by
  have hpi : 0 < Real.pi⁻¹ := by positivity
  have hd0 : 0 < d := (by positivity : 0 < Real.pi⁻¹ * r).trans_le hd
  have ha : 0 < Real.pi⁻¹ / d := by positivity
  have ha₁ : Real.pi⁻¹ / d ≤ r⁻¹ := by
    rw [div_le_iff₀ hd0, ← div_eq_inv_mul, le_div_iff₀ hr]
    exact hd
  have ha₀ : Real.pi⁻¹ / A₁ ≤ Real.pi⁻¹ / d := by gcongr
  refine ⟨fun j ↦ ?_, ?_⟩
  · have h1 : |g j - g k| ≤ N / (4 / r) + N / (4 / r) :=
      (abs_sub _ _).trans (add_le_add (hg j) (hg k))
    calc _ ≤ |v| + Real.pi⁻¹ / d * |g j - g k| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos ha])
      _ ≤ N / 2 + r⁻¹ * (N / (4 / r) + N / (4 / r)) := by gcongr
      _ = N := by field_simp; ring
  · have h2 := (h.affine ha (v - Real.pi⁻¹ / d * g k)).mono
      (c' := min (c₁ / A) (Real.pi⁻¹ / A₁ * (c₁ / A'))) (C' := max A (r⁻¹ * A')) (e' := e)
      ((min_le_right _ _).trans (by gcongr))
      ((mul_le_mul_of_nonneg_right ha₁ hA'.le).trans (le_max_right _ _))
      ((mul_le_mul_of_nonneg_right ha₁ he').trans he)
    rw [div_div_cancel₀ hpi.ne'] at h2
    convert! h2 using 2
    ring

/-- The gaps of `A + √t • U` for a fixed matrix `A` with a regular spectrum, normalised by the density. The
error leaves room for the matrices `A` that are not regular. -/
@[blueprint "prop:fixed-plus-gaussian-gaps"
  (title := /-- Gaps of a fixed matrix with a Gaussian part -/)
  (statement := /-- Let $A_1,A_2,\kappa,r>0$, $M\in\mathbb R$ and $m\in\mathbb N$. There is $c_0>0$ such that for all $0<c_1\le c_0$ there is $N_0$ with the following property. Let $U,G$ belong to the Gaussian ensemble with parameter $\beta$ and dimension $N\ge N_0$, \cref{def:gaussian-ensemble-beta}. Let $A$ be Hermitian, real if $\beta=1$, with eigenvalues in $[-\frac N2,\frac N2]$ that are regular near $i$, \cref{def:sorted-eigenvalues,def:rigid-near}, with density $d\in[\frac r\pi,A_1]$ and constants $c_1,\frac{c_1}{A_2},A_2,N^{-1+1/400}$. Let $\kappa^{-1}N^{-7/8}\le t\le\kappa N^{-7/8}$, $|\frac N2-k|\le1$, let $l,l'$ have matching offsets bounded by $M$ as in \cref{def:matching-offsets}, and let $F$ be $K$-Lipschitz with $|F|\le B$. Then $\bigl|\mathbb EF(Nd(\lambda_i-\lambda_{l_j})_j)-\mathbb EF(\frac N\pi(g_k-g_{l'_j})_j)\bigr|\le(K+B)N^{-1/300}-2BN^{-1/2}$, where $\lambda$ and $g$ are the eigenvalues of $A+\sqrt tU$ and $G$. -/)
  (proof := /-- Use \cref{prop:gap-comparison-matrix} with $\delta=\frac18$, $\varepsilon=\frac1{400}$, $\theta=\frac1{200}$ and $a=\frac1{\pi d}$ for the function $y\mapsto F(dy)$. On the event of \cref{lem:gaussian-reference-event} the reference spectrum is regular after the affine map, \cref{lem:rigid-affine-reference,lem:rigid-near-mono}. The scales are compared in \cref{lem:gaussian-divisible-scales}. -/)
  (latexEnv := "proposition")]
private theorem exists_forall_abs_integral_fixed_add_sub_le.{u, w, w'} {A₁ A₂ κ r : ℝ} (M : ℝ)
    (m : ℕ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (hκ : 0 < κ) (hr : 0 < r) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₀ → ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type w}
      {Ω' : Type w'} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] [MeasurableSpace Ω']
      {P : Measure Ω} {P' : Measure Ω'} {A : Matrix n n ℂ} {U : Ω → Matrix n n ℂ}
      {G : Ω' → Matrix n n ℂ} {d t β : ℝ} {i k : Fin (Fintype.card n)}, N₀ ≤ Fintype.card n →
      IsGaussianEnsemble U P β → IsGaussianEnsemble G P' β → A.IsHermitian →
      (β = 1 → ∀ i j, (A i j).im = 0) → Real.pi⁻¹ * r ≤ d → d ≤ A₁ →
      IsRigidNear A.sortedEigenvalues i d c₁ (c₁ / A₂) A₂
        ((Fintype.card n : ℝ) ^ (-1 + 1 / 400 : ℝ)) →
      (∀ j, |A.sortedEigenvalues j| ≤ Fintype.card n / 2) →
      (Fintype.card n : ℝ) ^ (-1 + 1 / 8 : ℝ) ≤ κ * t →
      t ≤ κ * (Fintype.card n : ℝ) ^ (-1 + 1 / 8 : ℝ) → |(Fintype.card n / 2 : ℝ) - k| ≤ 1 →
      ∀ {l l' : Fin m → Fin (Fintype.card n)}, HasMatchingOffsets i k l l' M →
      ∀ {F : (Fin m → ℝ) → ℝ} {K : ℝ≥0} {B : ℝ}, LipschitzWith K F →
      (∀ x, |F x| ≤ B) →
      |∫ ω, F (fun j ↦ Fintype.card n * d * ((A + √t • U ω).sortedEigenvalues i -
            (A + √t • U ω).sortedEigenvalues (l j))) ∂P -
        ∫ ω, F (fun j ↦ Fintype.card n * Real.pi⁻¹ * ((G ω).sortedEigenvalues k -
            (G ω).sortedEigenvalues (l' j))) ∂P'| ≤
        (K + B) * (Fintype.card n : ℝ) ^ (-(1 / 300) : ℝ) -
          2 * B * (Fintype.card n : ℝ) ^ (-1 / 2 : ℝ) := by
  obtain ⟨c₀, A₃, hc₀, hA₃, h₃⟩ := exists_forall_reference_event.{u, w'}
  refine ⟨c₀, hc₀, fun c₁ hc₁ hc₁₀ ↦ ?_⟩
  obtain ⟨N₃, h₃⟩ := h₃ c₁ hc₁ hc₁₀ (1 / 800) (4 / r) (by norm_num) (by positivity)
  obtain ⟨N₄, h₄⟩ := exists_gap_comparison_matrix.{u, w, w'} (c₁ := c₁)
    (c := min (c₁ / A₂) (Real.pi⁻¹ / A₁ * (c₁ / A₃))) (C := max A₂ (r⁻¹ * A₃))
    (κ := max κ (Real.pi * A₁)) (δ := 1 / 8) (ε := 1 / 400) (θ := 1 / 200) M hc₁
    (lt_min (by positivity) (by positivity)) (hA₂.trans_le (le_max_left _ _))
    (hκ.trans_le (le_max_left _ _)) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨N₅, h₅⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    (eventually_divisible_scales (a₁ := r⁻¹) (L := A₁ * (m + 1))))
  refine ⟨max N₃ (max N₄ N₅), ?_⟩
  intro n Ω Ω' _ _ _ _ P P' A U G d t β i k hN hU hG hA hAr hd hd' hR hAN ht₁ ht₂ hk l l' offsets
    F K B hF hB
  simp only [max_le_iff] at hN
  obtain ⟨hx, s₁, s₂, s₃⟩ := h₅ _ hN.2.2
  obtain ⟨E, hE, hEP, hEg⟩ := h₃ hG hN.1 hk
  have hd0 : 0 < d := (by positivity : 0 < Real.pi⁻¹ * r).trans_le hd
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have ht0 : 0 < t := pos_of_mul_pos_right ((Real.rpow_pos_of_pos hx _).trans_le ht₁) hκ.le
  have hF' : LipschitzWith (K * ⟨d, hd0.le⟩) fun y : Fin m → ℝ ↦ F (d • y) :=
    hF.comp (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_smul₀, Real.norm_of_nonneg hd0.le]; rfl)
  have h := h₄ (ι := Fin m) hN.2.1 hU hG hA hAr (fun j ↦ (hAN j).trans (half_le_self hx.le))
    (hR.mono (min_le_left _ _) (le_max_left _ _) le_rfl)
    (ht₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht0.le))
    (ht₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (a := Real.pi⁻¹ / d) (by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right κ _) (by positivity))
      rw [mul_div_assoc', le_div_iff₀ hd0, one_mul]
      refine hd'.trans_eq ?_
      field_simp) hE
    (fun ω' hω' ↦ (hEg ω' hω').1.affine_reference (hEg ω' hω').2 (hAN i) hr hc₁ hA₃ hd hd' s₁
      (by positivity)) hF' (fun x ↦ hB _) l l' offsets
  have e₁ (z : Fin m → ℝ) : d • (Fintype.card n : ℝ) • z = fun j ↦ Fintype.card n * d * z j :=
    funext fun j ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have e₂ (z : ℝ) : Fintype.card n * d * (Real.pi⁻¹ / d * z) = Fintype.card n * Real.pi⁻¹ * z := by
    field_simp
  simp only [e₁, e₂] at h
  refine h.trans ?_
  have g₁ := mul_le_mul_of_nonneg_left hEP hB0
  have g₂ := mul_le_mul_of_nonneg_left s₃ hB0
  have g₄ : K * d * ((m + 1) * (Fintype.card n : ℝ) ^ (-(1 / 200) : ℝ)) ≤
      K * (Fintype.card n : ℝ) ^ (-(1 / 300) : ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left s₂ K.coe_nonneg)
    rw [mul_assoc, mul_assoc A₁]; gcongr
  rw [Fintype.card_fin]
  have g₅ : 4 * B * P'.real Eᶜ ≤ B * (Fintype.card n : ℝ) ^ (-(1 / 300) : ℝ) -
      2 * B * (Fintype.card n : ℝ) ^ (-1 / 2 : ℝ) := by linarith
  exact (add_le_add g₄ g₅).trans_eq (by ring)

/-- **Gap universality with a small Gaussian part.** Let `H` be a Wigner-type matrix with a uniformly
positive variance matrix and `U` an independent GUE matrix, or `H` real and `U` a GOE matrix. In the bulk
the gaps of `H + √t • U`, normalised by the density, have the same expectations as the gaps of the Gaussian
ensemble in the middle of its spectrum, up to a power of `N`, for `t` of the order `N ^ (-1 + 1 / 8)`. The label
and the density come from a variance matrix `s` with nearly the same rows as the one of `H`. Independence
is expressed by a product measure. -/
@[blueprint "prop:gaussian-divisible-gaps"
  (title := /-- Gap universality with a small Gaussian part -/)
  (statement := /-- Let $C,p,p',M,\mu$, $m\in\mathbb N$, $r,\kappa>0$ and $K_0\ge0$ be given. There is $N_0$ with the following property. Let $H$ satisfy \cref{def:primitive-wigner-type} with constants $C,p',1,\mu$ and dimension $N\ge N_0$, and let its variance matrix be a perturbation of $s$ of size $t'$ near $\tau$, \cref{def:qve-bulk-perturbation}, with bulk constant $r$ and $t'^2\le\frac{K_0}N$. Let $U,G$ belong to the Gaussian ensemble with parameter $\beta$, \cref{def:gaussian-ensemble-beta}, let $H$ be real if $\beta=1$, let $U$ be independent of $H$, and let $\kappa^{-1}N^{-7/8}\le t\le\kappa N^{-7/8}$. Let $\rho$ be the density of states of $s$, \cref{def:matrix-density-of-states,def:qve-density-at}. Let $|N\rho((-\infty,\tau])-(N-i)|\le1$ and $|\frac N2-k|\le1$, and let $l_j,l'_j$ be labels with matching offsets bounded by $M$, \cref{def:matching-offsets}. Let $F\colon\mathbb R^m\to\mathbb R$ be $K$-Lipschitz for the maximum norm with $|F|\le B$. Then $\bigl|\mathbb EF(N\rho(\tau)(\lambda_i-\lambda_{l_j})_j)-\mathbb EF(\frac N\pi(g_k-g_{l'_j})_j)\bigr|\le(K+B)N^{-1/300}$, where $\lambda$ and $g$ are the eigenvalues, \cref{def:sorted-eigenvalues}, of $H+\sqrt tU$ and $G$. -/)
  (proof := /-- Fix $H$ in the event of \cref{lem:rigid-and-bounded-likely}, where the spectrum is regular, \cref{def:rigid-near}, and use \cref{prop:fixed-plus-gaussian-gaps,lem:gaussian-divisible-scales}. The density satisfies $\frac r\pi\le\rho(\tau)\le A_1$ by \cref{prop:qve-bulk-boundary-value}. Integrate over $H$ by \cref{lem:average-conditional-estimate,lem:gaussian-ensemble-measurable,lem:bounded-expectation,cor:sorted-eigenvalues-measurable}. -/)
  (latexEnv := "proposition")]
theorem exists_forall_abs_integral_gap_add_sub_le.{u, v, w, w'} (C p p' K₀ κ M : ℝ) (μ : ℕ → ℝ)
    (m : ℕ) {r : ℝ} (hr : 0 < r) (hK₀ : 0 ≤ K₀) (hκ : 0 < κ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} {Ω₂ : Type w} {Ω' : Type w'} [Fintype n]
      [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n] [MeasurableSpace Ω]
      [MeasurableSpace Ω₂] [MeasurableSpace Ω'] {P : Measure Ω} {P₂ : Measure Ω₂} {P' : Measure Ω'}
      {H : Ω → Matrix n n ℂ} {U : Ω₂ → Matrix n n ℂ} {G : Ω' → Matrix n n ℂ} {s : Matrix n n ℝ}
      {τ t t' β : ℝ}, IsPrimitiveWignerType H P C p' 1 μ →
      QVE.IsBulkPerturbation s (varianceMatrix H P) C p 1 r 1 τ t' →
      t' ^ 2 ≤ K₀ / Fintype.card n → (β = 1 → ∀ ω i j, (H ω i j).im = 0) →
      IsGaussianEnsemble U P₂ β → IsGaussianEnsemble G P' β → N₀ ≤ Fintype.card n →
      (Fintype.card n : ℝ) ^ (-1 + 1 / 8 : ℝ) ≤ κ * t →
      t ≤ κ * (Fintype.card n : ℝ) ^ (-1 + 1 / 8 : ℝ) → ∀ {i k : Fin (Fintype.card n)},
      |Fintype.card n * (densityOfStates s).real
        (Set.Iic τ) - (Fintype.card n - i)| ≤ 1 → |(Fintype.card n / 2 : ℝ) - k| ≤ 1 →
      ∀ {l l' : Fin m → Fin (Fintype.card n)}, HasMatchingOffsets i k l l' M →
      ∀ {F : (Fin m → ℝ) → ℝ} {K : ℝ≥0} {B : ℝ}, LipschitzWith K F →
      (∀ x, |F x| ≤ B) →
      let d := QVE.densityAt s.toKernel 0 (uniformOn Set.univ) τ
      |∫ x, F (fun j ↦ Fintype.card n * d * ((H x.1 + √t • U x.2).sortedEigenvalues i -
            (H x.1 + √t • U x.2).sortedEigenvalues (l j))) ∂P.prod P₂ -
        ∫ ω, F (fun j ↦ Fintype.card n * Real.pi⁻¹ * ((G ω).sortedEigenvalues k -
            (G ω).sortedEigenvalues (l' j))) ∂P'| ≤
        (K + B) * (Fintype.card n : ℝ) ^ (-(1 / 300) : ℝ)   := by
  obtain ⟨_, A₁, _, hA₁, h₁⟩ :=
    QVE.exists_forall_norm_solution_sub_extendedSolution_le_of_isBulkPerturbation.{u} C p 1 hr
      one_pos
  obtain ⟨c₂, A₂, hc₂, hA₂, h₂⟩ := exists_forall_isRigidNear_and_abs_le.{u, v} C p p' K₀ μ hr hK₀
  obtain ⟨c₃, hc₃, h₃⟩ := exists_forall_abs_integral_fixed_add_sub_le.{u, w, w'} M m hA₁ hA₂ hκ hr
  have hc₁ : 0 < min c₂ c₃ := lt_min hc₂ hc₃
  obtain ⟨N₂, h₂⟩ := h₂ _ hc₁ (min_le_left _ _) (1 / 400) (by norm_num)
  obtain ⟨N₃, h₃⟩ := h₃ _ hc₁ (min_le_right _ _)
  obtain ⟨N₅, h₅⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually
    (eventually_divisible_scales (a₁ := 0) (L := 0)))
  refine ⟨max N₂ (max N₃ N₅), ?_⟩
  intro n Ω Ω₂ Ω' _ _ _ _ _ _ _ P P₂ P' H U G s τ t t' β hH hs ht' hHr hU hG hN ht₁ ht₂ i k hi hk
    l l' offsets F K B hF hB d
  simp only [max_le_iff] at hN
  obtain ⟨hx, -, -, s₃⟩ := h₅ _ hN.2.2
  obtain ⟨_, hd, hd'⟩ := h₁ hs
  have := hH.isWignerType.isProbabilityMeasure
  have := hU.isProbabilityMeasure
  have := hG.isProbabilityMeasure
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hq : 0 ≤ (K + B) * (Fintype.card n : ℝ) ^ (-(1 / 300) : ℝ) -
      2 * B * (Fintype.card n : ℝ) ^ (-1 / 2 : ℝ) := by
    have g₂ := mul_le_mul_of_nonneg_left s₃ hB0
    have : 0 ≤ B * (Fintype.card n : ℝ) ^ (-1 / 2 : ℝ) := by positivity
    have : 0 ≤ K * (Fintype.card n : ℝ) ^ (-(1 / 300) : ℝ) := by positivity
    linarith
  have test := (measurable_gap_function hF i l (Fintype.card n * d)).comp
    (measurable_sortedEigenvalues (𝕜 := ℂ) (n := n))
  have hX : Measurable fun ω : Ω × Ω₂ ↦ H ω.1 + √t • U ω.2 :=
    ((Measurable.of_eval_matrix H hH.isWignerType.measurable).comp measurable_fst).add
      ((hU.measurable.comp measurable_snd).const_smul √t)
  refine le_trans (abs_integral_prod_sub_le_of_measure_compl_le (test.comp hX) (fun _ ↦ hB _)
    (abs_integral_le_of_abs_le fun _ ↦ hB _) hq (by positivity)
    (h₂ hH hs ht' hN.1 hi) ?_) (le_of_eq (sub_add_cancel _ _))
  exact fun ω hω ↦ h₃ hN.2.1 hU hG (hH.isWignerType.isHermitian ω) (fun hβ ↦ hHr hβ ω)
    hd hd' hω.1 hω.2 ht₁ ht₂ hk offsets hF hB

end RandomMatrix

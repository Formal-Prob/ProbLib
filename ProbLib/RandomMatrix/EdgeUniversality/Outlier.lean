/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.QVE.RightEdge.Defs
public import ProbLib.RandomMatrix.EdgeUniversality.Defs
public import ProbLib.RandomMatrix.Model.SymmetryClass

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.Probability.MomentInequality
import ProbLib.QVE.RightEdge.Comparison
import ProbLib.QVE.RightEdge.ConstantRows
import ProbLib.QVE.RightEdge.EdgeBound
import ProbLib.RandomMatrix.EdgeUniversality.EdgeSpacing
import ProbLib.RandomMatrix.EdgeUniversality.Rigidity
import ProbLib.RandomMatrix.EdgeUniversality.Unclip
import ProbLib.RandomMatrix.LocalLaw.GeneralizedWigner
import ProbLib.RandomMatrix.LocalLaw.WholeSpectrum

/-!
# One exceptional row defeats edge comparison

* `RandomMatrix.exists_forall_half_le_integral_edge_sub` separates a Gaussian
  Wigner-type ensemble and the GOE by a bounded Lipschitz test of two eigenvalues.

The exceptional row raises the right edge to at least four. Deleting it leaves a
matrix with constant variance row sums and edge at most two. Interlacing keeps the
second eigenvalue at most three with probability at least three quarters. A bound on the edge
scale makes this gap visible after rescaling.

## Tags

random matrix, right edge, outlier, interlacing
-/

public section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace RandomMatrix

/-! ### The exceptional row -/

/-- Construct the real Gaussian matrix with one exceptional row and column. -/
@[blueprint "lem:outlier-model"
  (title := /-- An exceptional Gaussian row -/)
  (statement := /-- In dimension $N=n+1$ there is a real Gaussian Hermitian matrix as in \cref{def:gaussian-hermitian,def:standard-gaussian-measure} with variances $16/N$ on row and column zero and $1/N$ elsewhere. It satisfies \cref{def:flat,def:full-in-class} with $C=16$ and $q=\beta=1$. -/)
  (proof := /-- Choose the pseudo-variances equal to the variances in \cref{thm:gaussian-hermitian-given-moments}. -/)
  (latexEnv := "lemma")]
private theorem exists_exceptional_row (n : ℕ) :
    let ι := Fin (n + 1)
    let P := stdGaussianMeasure (ι × ι × Bool)
    ∃ (H : (ι × ι × Bool → ℝ) → Matrix ι ι ℂ) (s : Matrix ι ι ℝ) (t : Matrix ι ι ℂ),
      IsGaussianHermitian H P s t ∧ IsFlat (varianceMatrix H P) 16 ∧
      IsFullInClass H P 1 1 ∧
      ∀ i j, varianceMatrix H P i j =
        (if i.val = 0 ∨ j.val = 0 then 16 else 1) / (Fintype.card ι : ℝ) := by
  let ι := Fin (n + 1)
  let v : Matrix ι ι ℝ := of fun i j ↦
    (if i.val = 0 ∨ j.val = 0 then 16 else 1) / (Fintype.card ι : ℝ)
  have hsym (i j : ι) : v j i = v i j := by simp [v, or_comm]
  have hb (i j : ι) : 1 / (Fintype.card ι : ℝ) ≤ v i j ∧ v i j ≤ 16 / (Fintype.card ι : ℝ) := by
    simp only [v, of_apply]
    split <;> constructor <;> gcongr <;> norm_num
  have hn (i j : ι) : 0 ≤ v i j := (by positivity : 0 ≤ 1 / (Fintype.card ι : ℝ)).trans (hb i j).1
  obtain ⟨H, s, t, hH, hv, -, hre⟩ := exists_isGaussianHermitian_of_moments
    (p := of fun i j ↦ (v i j : ℂ)) hsym (fun i j _ ↦ by simp [hsym i j])
    (fun i j _ ↦ by simp [abs_of_nonneg (hn i j)]) (fun i ↦ hn i i)
  exact ⟨H, s, t, hH, fun i j ↦ (hv i j).trans_le (hb i j).2,
    .inr ⟨rfl, hre fun _ _ _ ↦ rfl, fun i j ↦ (hb i j).1.trans_eq (hv i j).symm⟩, hv⟩

/-- The cube bound on the scale gives at least square-root growth after rescaling. -/
@[blueprint "lem:outlier-scale"
  (title := /-- Size of the rescaling factor -/)
  (statement := /-- If $N,\gamma>0$ and $1\le512\sqrt N\gamma^3$, then $\sqrt N/8\le\gamma N^{2/3}$. -/)
  (proof := /-- Cube both sides and multiply the hypothesis by $N^{3/2}/512$. -/)
  (latexEnv := "lemma")]
private theorem sqrt_div_eight_le {N γ : ℝ} (hN : 0 < N) (hγ : 0 < γ)
    (h : 1 ≤ 2 * √N * 16 ^ 2 * γ ^ 3) : √N / 8 ≤ γ * N ^ (2 / 3 : ℝ) := by
  refine le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity) ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hN.le,
    show (2 / 3 : ℝ) * (↑(3 : ℕ)) = 2 by norm_num, Real.rpow_ofNat]
  calc
    _ ≤ (√N / 8) ^ 3 * (2 * √N * 16 ^ 2 * γ ^ 3) := le_mul_of_one_le_right (by positivity) h
    _ = γ ^ 3 * (√N ^ 2) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt hN.le]

/-- Use a size-dependent solution bound to locate and scale the exceptional edge. -/
@[blueprint "lem:outlier-edge"
  (title := /-- Right edge of the exceptional profile -/)
  (statement := /-- For a Wigner-type matrix with relative moment bounds, \cref{def:wigner-type,def:relative-moment-bounds,def:flat,def:full-in-class} with $C=16,q=\beta=1$, and one row of variances $16/N$, there is a right edge as in \cref{def:right-edge} with $e\ge4$ and $\gamma N^{2/3}\ge\sqrt N/8$. -/)
  (proof := /-- Apply \cref{lem:solution-bound-diagonal,lem:primitive-from-symmetry-class,lem:primitive-wigner-bounded-solution} with $\Phi=\sqrt N$. Use \cref{thm:right-edge-existence,thm:right-edge-certificate,lem:right-edge-row} and \cref{prop:right-edge-scale-lower,lem:outlier-scale}. -/)
  (latexEnv := "lemma")]
private theorem exists_exceptional_edge {ι Ω : Type} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [MeasurableSpace Ω] {P : Measure Ω}
    {H : Ω → Matrix ι ι ℂ} {μ : ℕ → ℝ} (hH : IsWignerType H P)
    (hC : IsFlat (varianceMatrix H P) 16) (hμ : HasRelativeMomentBounds H P μ)
    (hf : IsFullInClass H P 1 1) (i : ι)
    (hi : ∀ j, varianceMatrix H P i j = 16 / (Fintype.card ι : ℝ)) :
    ∃ e γ, IsRightEdge (varianceMatrix H P) e γ ∧ 4 ≤ e ∧
      √(Fintype.card ι : ℝ) / 8 ≤ γ * (Fintype.card ι : ℝ) ^ (2 / 3 : ℝ) := by
  classical
  have : Nonempty ι := ⟨i⟩
  have hN : 0 < (Fintype.card ι : ℝ) := by positivity
  have hw := hf.isPrimitiveWignerType zero_lt_one hH hC hμ
  have hd (j : ι) : 1 / (Fintype.card ι : ℝ) ≤ varianceMatrix H P j j := by
    rcases hf with ⟨h, -⟩ | ⟨-, -, h⟩
    · norm_num at h
    exact h j j
  have hs := hw.isVarianceProfileWithBoundedSolution
    (solutionBoundedBy_of_le_diagonal hN (varianceMatrix_nonneg H P) hd)
  obtain ⟨_, -, edge⟩ := exists_forall_rightEdge.{0} 16 1 √(Fintype.card ι : ℝ) zero_lt_one
  obtain ⟨e, γ, he, -⟩ := edge hs
  obtain ⟨c, -⟩ := exists_rightEdge_certificate zero_lt_one hs he
  refine ⟨e, γ, he, ?_, sqrt_div_eight_le hN he.pos (he.one_le_mul_scale_pow zero_lt_one hs)⟩
  have hrow := c.sqrt_sum_le hs.nonneg i
  rw [show ∑ j, varianceMatrix H P i j = 16 by simp [hi, mul_div_cancel₀],
    show √(16 : ℝ) = 4 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at hrow
  exact hrow

/-! ### Rigidity of the two constant-row matrices -/

/-- A single size threshold works for the minor and for the Gaussian reference. -/
@[blueprint "lem:outlier-rigidity"
  (title := /-- First two labels for constant row sums -/)
  (statement := /-- For fixed moment bounds and large $n$, a Wigner-type matrix as in \cref{def:wigner-type,def:relative-moment-bounds} with variances between $1/(2n)$ and $2/n$ and common variance row sum $v>0$ has its first two eigenvalues within $n^{1/4-2/3}$ of $2\sqrt v$ except with probability at most $1/4$. -/)
  (proof := /-- Apply \cref{lem:primitive-wigner-type-lower-bound,lem:solution-bounded-equal-row-sums,cor:global-to-edge-bound,lem:primitive-wigner-variance-profile,thm:right-edge-constant-rows} and \cref{thm:measure-edge-rigid} with loss $1/12$ and $D=1$. Use \cref{lem:edge-rigid-leading} and $n\ge4$. -/)
  (latexEnv := "lemma")]
private theorem exists_first_two_bound (μ : ℕ → ℝ) :
    ∃ n₀ : ℕ, ∀ {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
      [DiscreteMeasurableSpace ι] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix ι ι ℂ}
      {v : ℝ}, IsWignerType H P → HasRelativeMomentBounds H P μ →
      (∀ i j, (1 / 2 : ℝ) / Fintype.card ι ≤ varianceMatrix H P i j) →
      IsFlat (varianceMatrix H P) 2 → 0 < v → (∀ i, ∑ j, varianceMatrix H P i j = v) →
      n₀ ≤ Fintype.card ι →
      P {ω | ∀ k : Fin (Fintype.card ι), k.val ≤ 1 →
        |2 * √v - (H ω).sortedEigenvalues k| ≤
          (Fintype.card ι : ℝ) ^ (1 / 4 - 2 / 3 : ℝ)}ᶜ ≤ ENNReal.ofReal (1 / 4) := by
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨A, hA, rigid⟩ := exists_forall_measure_edgeRigid_le.{0, 0} 2 _ (√(1 / 2))⁻¹ hp
  obtain ⟨n₁, hr⟩ := rigid (by norm_num : (0 : ℝ) < 1 / 12) zero_lt_one μ
  obtain ⟨n₂, ht⟩ := eventually_atTop.mp (eventually_abs_sub_le_of_isEdgeRigid hA 1
    (by norm_num : (0 : ℝ) < 1 / 12) (by norm_num : (1 / 12 : ℝ) < 1 / 4))
  refine ⟨max 4 (max n₁ n₂), ?_⟩
  intro ι Ω _ _ _ _ _ P H v hw hm hl hu hv hrow hn
  obtain ⟨h4, h₁, h₂⟩ := (max_le_iff.mp hn).imp_right max_le_iff.mp
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hs := solutionBoundedBy_of_sum_eq_sum hp hl fun i j ↦ (hrow i).trans (hrow j).symm
  have he := isRightEdge_of_sum_eq hv (varianceMatrix_nonneg H P) hrow
  have hH := IsPrimitiveWignerType.of_div_card_le hp hw hu hl hm
  have h := hr hH (hs.edgeBound hH.isVarianceProfile he.isGreatest) he h₁
  refine (measure_mono (Set.compl_subset_compl.mpr fun ω hω ↦ ht _ h₂ hω)).trans
    (h.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [Real.rpow_neg_one, one_div]
  exact inv_anti₀ (by norm_num) (by exact_mod_cast h4)

/-- Removing the exceptional index leaves a constant variance profile of mass at most one. -/
@[blueprint "lem:outlier-minor"
  (title := /-- Variance profile of the minor -/)
  (statement := /-- In dimension $n>0$ the constant variance $1/(n+1)$ lies between $1/(2n)$ and $2/n$, and the row sum lies in $(0,1]$. -/)
  (proof := /-- Use $n\le n+1\le 2n$ and sum the constant over $n$ indices. -/)
  (latexEnv := "lemma")]
private theorem minor_profile {n : ℕ} (hn : 1 ≤ n) {s : Matrix (Fin n) (Fin n) ℝ}
    (hs : ∀ i j, s i j = 1 / (Fintype.card (Fin (n + 1)) : ℝ)) :
    (∀ i j, (1 / 2 : ℝ) / Fintype.card (Fin n) ≤ s i j) ∧ IsFlat s 2 ∧
    ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ ∀ i, ∑ j, s i j = v := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, n / ((n : ℝ) + 1), by positivity,
    (div_le_one (by positivity)).mpr (by linarith), fun i ↦ ?_⟩
  · rw [hs, Fintype.card_fin, Fintype.card_fin, Nat.cast_add_one]
    field_simp
    linarith
  · rw [hs, Fintype.card_fin, Fintype.card_fin, Nat.cast_add_one]
    field_simp
    linarith
  · simp [hs, div_eq_mul_inv]

/-- The two likely events needed for the test, in the original and the reference units. -/
@[blueprint "lem:outlier-second"
  (title := /-- Separation of the second labels -/)
  (statement := /-- For fixed moment bounds and all sufficiently large $n$, put $N=n+1$. Let $H$ be Wigner-type with variance $1/N$ off row and column zero, and let $G$ be GOE, both with these bounds as in \cref{def:wigner-type,def:goe,def:relative-moment-bounds}. Each of $\lambda_2(H)\le3$ and $N^{2/3}(\lambda_2(G)-2)\ge-N^{1/4}$ holds with probability at least $3/4$, counting from one. -/)
  (proof := /-- Apply \cref{lem:outlier-rigidity} to the minor by \cref{lem:wigner-submatrix,lem:outlier-minor} and to the reference by \cref{thm:gaussian-hermitian-wigner-type,lem:gaussian-ensemble-variance,lem:goe-variance-row-sum}. Use \cref{lem:sorted-eigenvalues-hermitian,cor:cauchy-interlacing-lower} for $H$ and $2\sqrt{1+1/N}\ge2$ for $G$. -/)
  (latexEnv := "lemma")]
private theorem exists_second_bounds (μ : ℕ → ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
      {H G : Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ},
      IsWignerType H P → HasRelativeMomentBounds H P μ →
      (∀ i j : Fin n, varianceMatrix H P i.succ j.succ =
        1 / (Fintype.card (Fin (n + 1)) : ℝ)) →
      IsGOE G P → HasRelativeMomentBounds G P μ →
      ∀ hm : 2 ≤ Fintype.card (Fin (n + 1)),
      P {ω | (H ω).sortedEigenvalues (Fin.castLE hm 1) ≤ 3}ᶜ ≤ ENNReal.ofReal (1 / 4) ∧
      P {ω | -(Fintype.card (Fin (n + 1)) : ℝ) ^ (1 / 4 : ℝ) ≤
        edgeVector hm 2 1 (G ω).sortedEigenvalues 1}ᶜ ≤ ENNReal.ofReal (1 / 4) := by
  obtain ⟨n₀, rigid⟩ := exists_first_two_bound μ
  refine ⟨max 1 n₀, ?_⟩
  intro n hn Ω _ P H G hw hμ hs hg hgμ hm
  obtain ⟨hn1, hn₀⟩ := max_le_iff.mp hn
  constructor
  · let B := fun ω ↦ (H ω).submatrix Fin.succ Fin.succ
    have hb : IsWignerType B P := hw.submatrix (Fin.succ_injective n)
    have hbμ : HasRelativeMomentBounds B P μ := fun k i j ↦ hμ k i.succ j.succ
    obtain ⟨hl, hu, v, hv, hv1, hrow⟩ := minor_profile hn1 (s := varianceMatrix B P) hs
    have h := rigid hb hbμ hl hu hv hrow (by simpa using hn₀)
    refine (measure_mono (Set.compl_subset_compl.mpr ?_)).trans h
    intro ω hω
    have hn' : 1 ≤ Fintype.card (Fin n) := by simpa using hn1
    let k : Fin (Fintype.card (Fin n)) := ⟨0, hn'⟩
    have heig : (H ω).sortedEigenvalues (Fin.castLE hm 1) ≤ (B ω).sortedEigenvalues k := by
      rw [(hw.isHermitian ω).sortedEigenvalues_eq, (hb.isHermitian ω).sortedEigenvalues_eq]
      exact (hw.isHermitian ω).eigenvalues₀_le_submatrix (Fin.succ_injective n)
        (i := k) (j := Fin.castLE hm 1) (by simp [k, Nat.add_comm])
    refine heig.trans ?_
    have hr := (abs_le.mp (hω k (by simp [k]))).1
    have ht := Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast hn' : 1 ≤ (Fintype.card (Fin n) : ℝ))
      (by norm_num : (1 / 4 - 2 / 3 : ℝ) ≤ 0)
    linarith [Real.sqrt_le_one.mpr hv1]
  · have hG : IsGaussianEnsemble G P 1 := .inl ⟨rfl, hg⟩
    have bounds := hG.varianceMatrix_bounds.1
    have h := rigid hg.isWignerType hgμ
      (fun i j ↦ le_trans (by gcongr; norm_num) (bounds i j).1)
      (fun i j ↦ (bounds i j).2) (by positivity) hg.sum_varianceMatrix (by simp; omega)
    refine (measure_mono (Set.compl_subset_compl.mpr ?_)).trans h
    intro ω hω
    have hr := (abs_le.mp (hω (Fin.castLE hm 1) le_rfl)).2
    let N : ℝ := Fintype.card (Fin (n + 1))
    have hN : 0 < N := by unfold N; positivity
    have he : 1 ≤ √(1 + 1 / N) := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
    let y := (G ω).sortedEigenvalues (Fin.castLE hm 1)
    have hy : -(N ^ (1 / 4 - 2 / 3 : ℝ)) ≤ y - 2 := by linarith
    change -(N ^ (1 / 4 : ℝ)) ≤ 1 * N ^ (2 / 3 : ℝ) * (y - 2)
    rw [one_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hy (by positivity))
    rw [mul_neg, ← Real.rpow_add hN, show (2 / 3 + (1 / 4 - 2 / 3) : ℝ) = 1 / 4 by norm_num]

/-! ### The separating test -/

/-- Clip the negative second coordinate over a unit interval between the two likely ranges. -/
@[blueprint "lem:outlier-test"
  (title := /-- A test separating the two spectra -/)
  (statement := /-- Suppose $H$ is Wigner-type as in \cref{def:wigner-type}, $e\ge4$, $T\ge0$ and $\gamma N^{2/3}\ge T+1$. Suppose $\lambda_2(H)\le3$ and $N^{2/3}(\lambda_2(G)-2)\ge-T$ each fail with probability at most $1/4$. A $1$-Lipschitz test with values in $[0,1]$ separates the expected values on the two vectors of \cref{def:edge-vector} by at least $1/2$. -/)
  (proof := /-- Clip $-x_2-T$ to $[0,1]$. On the respective events this gives one and zero. Use \cref{lem:edge-vector-measurable,cor:sorted-eigenvalues-measurable,lem:wigner-probability} and apply \cref{lem:expectation-from-likely-property} to one minus the first statistic and to the second statistic. -/)
  (latexEnv := "lemma")]
private theorem exists_separating_test {ι Ω : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {H G : Ω → Matrix ι ι ℂ} {e γ T : ℝ}
    (hm : 2 ≤ Fintype.card ι) (hH : IsWignerType H P) (he : 4 ≤ e) (hT : 0 ≤ T)
    (hs : T + 1 ≤ γ * (Fintype.card ι : ℝ) ^ (2 / 3 : ℝ))
    (hx : P {ω | (H ω).sortedEigenvalues (Fin.castLE hm 1) ≤ 3}ᶜ ≤ ENNReal.ofReal (1 / 4))
    (hy : P {ω | -T ≤ edgeVector hm 2 1 (G ω).sortedEigenvalues 1}ᶜ ≤ ENNReal.ofReal (1 / 4)) :
    ∃ F : (Fin 2 → ℝ) → ℝ, LipschitzWith 1 F ∧ (∀ x, F x ∈ Set.Icc (0 : ℝ) 1) ∧
      1 / 2 ≤ (∫ ω, F (edgeVector hm e γ (H ω).sortedEigenvalues) ∂P) -
        ∫ ω, F (edgeVector hm 2 1 (G ω).sortedEigenvalues) ∂P := by
  have := hH.isProbabilityMeasure
  let F := fun x : Fin 2 → ℝ ↦ min (max (-x 1 - T) 0) 1
  have hL : LipschitzWith 1 F := by
    have h : LipschitzWith 1 (fun x : Fin 2 → ℝ ↦ -x 1 - T) := by
      refine LipschitzWith.mk_one fun x y ↦ ?_
      refine le_trans (le_of_eq ?_) (dist_le_pi_dist x y 1)
      rw [Real.dist_eq, Real.dist_eq, show -x 1 - T - (-y 1 - T) = -(x 1 - y 1) by ring,
        abs_neg]
    exact (h.max_const 0).min_const 1
  have hF (x) : F x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  refine ⟨F, hL, hF, ?_⟩
  let X := fun ω ↦ edgeVector hm e γ (H ω).sortedEigenvalues
  let Y := fun ω ↦ edgeVector hm 2 1 (G ω).sortedEigenvalues
  have hb (x) : |F x| ≤ 1 := (abs_of_nonneg (hF x).1).trans_le (hF x).2
  have hX : Measurable X := (measurable_edgeVector hm e γ).comp
    (measurable_sortedEigenvalues.comp (.of_eval_matrix H hH.measurable))
  have hi : Integrable (fun ω ↦ F (X ω)) P :=
    .of_bound (hL.continuous.measurable.comp hX).aestronglyMeasurable 1 (.of_forall fun _ ↦ hb _)
  have hx1 (ω) (hω : (H ω).sortedEigenvalues (Fin.castLE hm 1) ≤ 3) : F (X ω) = 1 := by
    have h : 1 ≤ -X ω 1 - T := by
      unfold X edgeVector
      have hscale := (by linarith : 0 ≤ T + 1).trans hs
      have hdist : 1 ≤ e - (H ω).sortedEigenvalues (Fin.castLE hm 1) := by linarith
      linarith only [hs.trans (le_mul_of_one_le_right hscale hdist)]
    exact min_eq_right (h.trans (le_max_left _ _))
  have hy0 (ω) (hω : -T ≤ Y ω 1) : F (Y ω) = 0 := by
    simp [F, max_eq_right (by linarith : -Y ω 1 - T ≤ 0)]
  have h₁ := abs_integral_le_of_measure_compl_le (x := fun ω ↦ 1 - F (X ω)) (M := 1)
    hx (by norm_num) (le_refl (0 : ℝ)) (fun ω hω ↦ by simp [hx1 ω hω]) fun ω ↦
      abs_le.mpr (by constructor <;> linarith [(hF (X ω)).1, (hF (X ω)).2])
  have h₂ := abs_integral_le_of_measure_compl_le (x := fun ω ↦ F (Y ω))
    hy (by norm_num) (le_refl (0 : ℝ)) (fun ω hω ↦ by simp [hy0 ω hω]) fun _ ↦ hb _
  rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul] at h₁
  linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).2]

/-- **Failure of uniform edge comparison without a solution bound.** One row and column
with larger variances produce an outlier. The second eigenvalue stays far below the
right edge, so a bounded Lipschitz test of the first two rescaled eigenvalues separates
this real Gaussian ensemble from the GOE. The moment bounds are fixed across all sizes. -/
@[blueprint "thm:edge-outlier"
  (title := /-- Failure of edge comparison without a uniform solution bound -/)
  (statement := /-- There are moment bounds $\mu$ such that for every sufficiently large $N$ one can choose a real Gaussian Wigner-type matrix $H$ and a GOE matrix $G$ on the same probability space, as in \cref{def:gaussian-hermitian,def:wigner-type,def:gaussian-ensemble-beta,def:standard-gaussian-measure}. The variances of $H$ are $16/N$ on row and column zero and $1/N$ elsewhere. It satisfies \cref{def:flat,def:relative-moment-bounds,def:full-in-class} with $C=16,q=\beta=1$, and has a right edge \cref{def:right-edge} with $e\ge4$ and $\gamma N^{2/3}\ge\sqrt N/8$. For some $1$-Lipschitz $F\colon\mathbb R^2\to[0,1]$ in the sup norm, the expectation on the first two labels of \cref{def:edge-vector} for $H$ at $(e,\gamma)$ exceeds that for $G$ at $(2,1)$ by at least $1/2$. -/)
  (proof := /-- Take \cref{lem:outlier-model,cor:goe-exists} with common bounds from \cref{thm:gaussian-hermitian-moments,thm:gaussian-hermitian-wigner-type}. By \cref{lem:outlier-edge,lem:smaller-power-negligible}, $\gamma N^{2/3}\ge\sqrt N/8\ge N^{1/4}+1$. Apply \cref{lem:outlier-second,lem:outlier-test}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_half_le_integral_edge_sub :
    ∃ (μ : ℕ → ℝ) (N₀ : ℕ), ∀ N ≥ N₀,
      let ι := Fin N
      let P := stdGaussianMeasure (ι × ι × Bool)
      ∃ (hm : 2 ≤ Fintype.card ι) (H G : (ι × ι × Bool → ℝ) → Matrix ι ι ℂ)
        (e γ : ℝ) (F : (Fin 2 → ℝ) → ℝ),
        (∃ s t, IsGaussianHermitian H P s t) ∧ IsWignerType H P ∧
        (∀ i j, varianceMatrix H P i j =
          (if i.val = 0 ∨ j.val = 0 then 16 else 1) / (N : ℝ)) ∧
        IsFlat (varianceMatrix H P) 16 ∧ HasRelativeMomentBounds H P μ ∧
        IsFullInClass H P 1 1 ∧ IsRightEdge (varianceMatrix H P) e γ ∧
        4 ≤ e ∧ √(N : ℝ) / 8 ≤ γ * (N : ℝ) ^ (2 / 3 : ℝ) ∧
        IsGaussianEnsemble G P 1 ∧ LipschitzWith 1 F ∧ (∀ x, F x ∈ Set.Icc (0 : ℝ) 1) ∧
        1 / 2 ≤ (∫ ω, F (edgeVector hm e γ (H ω).sortedEigenvalues) ∂P) -
          ∫ ω, F (edgeVector hm 2 1 (G ω).sortedEigenvalues) ∂P := by
  obtain ⟨μ, moments⟩ := exists_hasRelativeMomentBounds_of_isGaussianHermitian.{0, 0}
  obtain ⟨n₀, second⟩ := exists_second_bounds μ
  obtain ⟨N₁, gap⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
    (Real.eventually_mul_rpow_le (by norm_num : (1 / 4 : ℝ) < 1 / 2) 16))
  refine ⟨μ, max 2 (max (n₀ + 1) N₁), ?_⟩
  rintro (_ | n) hN
  · omega
  let ι := Fin (n + 1)
  have hm : 2 ≤ Fintype.card ι := by rw [Fintype.card_fin]; omega
  obtain ⟨H, s, t, hH, hC, hf, hv⟩ := exists_exceptional_row n
  obtain ⟨G, hg⟩ := exists_isGOE ι
  have hμ := moments hH
  obtain ⟨e, γ, he, he4, hγ⟩ := exists_exceptional_edge hH.isWignerType hC hμ hf 0
    (fun j ↦ by simp [hv])
  obtain ⟨hx, hy⟩ := second n (by omega) hH.isWignerType hμ
    (fun i j ↦ by simp [hv]) hg (moments hg.toIsGaussianHermitian) hm
  have hgap : (Fintype.card ι : ℝ) ^ (1 / 4 : ℝ) + 1 ≤ √(Fintype.card ι : ℝ) / 8 := by
    have hn : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 1 ≤ Fintype.card ι)
    have h := gap (Fintype.card ι) (by rw [Fintype.card_fin]; omega)
    rw [Real.sqrt_eq_rpow]
    linarith [Real.one_le_rpow hn (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  obtain ⟨F, hL, hF, hdiff⟩ := exists_separating_test hm hH.isWignerType he4
    (by positivity) (hgap.trans hγ) hx hy
  refine ⟨hm, H, G, e, γ, F, ⟨s, t, hH⟩, hH.isWignerType, ?_, hC, hμ, hf, he,
    he4, ?_, .inl ⟨rfl, hg⟩, hL, hF, hdiff⟩
  · simpa only [Fintype.card_fin] using hv
  · simpa only [Fintype.card_fin] using hγ

end RandomMatrix

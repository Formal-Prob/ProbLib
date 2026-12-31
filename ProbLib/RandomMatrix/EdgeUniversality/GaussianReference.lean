/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Weyl
public import ProbLib.QVE.RightEdge.Defs
public import ProbLib.RandomMatrix.EdgeUniversality.Defs
public import ProbLib.RandomMatrix.Model.GaussianEnsemble

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.LinearAlgebra.AffineSpectrum
import ProbLib.Probability.ComparisonBounds
import ProbLib.QVE.RightEdge.ConstantRows
import ProbLib.RandomMatrix.EdgeUniversality.Matching
import ProbLib.RandomMatrix.Model.GaussianInterpolation
import ProbLib.RandomMatrix.Model.SecondMoments
import ProbLib.RandomMatrix.Model.WignerSum

/-!
# A Gaussian reference with prescribed edge scale

Write `d²` for the common variance row sum of a Gaussian ensemble. Multiplication by
`a = 1 / (g d)` gives edge scale `g`. After addition of Gaussian noise of variance `t`,
the marginal multiplier is `l = √(a² + t)`. We match to the variance profile of this
output. Constant vectors certify both edges. In the real case the extra diagonal variance
costs `t / N` in each row.

## Main statements

* `RandomMatrix.exists_forall_gaussian_reference` gives matching for the initial spectrum
  and bounds on the first labels of the Gaussian output in its marginal law.

## Tags

random matrix, Gaussian ensemble, edge universality
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory

namespace RandomMatrix

variable {n Ω : Type*} [Fintype n] [DecidableEq n] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {G : Ω → Matrix n n ℂ} {β : ℝ}

/-! ### The variance profile -/

/-- For a nonempty GOE or GUE matrix the common row sum has square root in `[1, 1 + 1/N]`. -/
@[blueprint "lem:gaussian-row-root"
  (title := /-- Gaussian variance row sums -/)
  (statement := /-- For a Gaussian ensemble in \cref{def:gaussian-ensemble-beta} of size $N>0$, the row sums in \cref{def:variance-matrix} are $d^2$ with $1\le d\le 1+1/N$. -/)
  (proof := /-- Sum \cref{lem:goe-variances,lem:gue-variances} and apply \cref{lem:sqrt-sum-variance}. -/)
  (latexEnv := "lemma")]
private theorem gaussian_row_root [Nonempty n] (hG : IsGaussianEnsemble G P β) :
    ∃ d : ℝ, 1 ≤ d ∧ d - 1 ≤ (Fintype.card n : ℝ)⁻¹ ∧
      ∀ i, ∑ j, varianceMatrix G P i j = d ^ 2 := by
  let N : ℝ := Fintype.card n
  have hN : 0 < N := by unfold N; positivity
  rcases hG with ⟨-, h⟩ | ⟨-, h⟩
  · refine ⟨√(1 ^ 2 + N⁻¹), Real.le_sqrt_of_sq_le (by simp [hN.le]),
      (le_abs_self _).trans ?_, fun i ↦ ?_⟩
    · simpa using Real.abs_sqrt_sq_add_sub_le zero_lt_one (inv_nonneg.mpr hN.le)
    have entry (j : n) : varianceMatrix G P i j = N⁻¹ + if i = j then N⁻¹ else 0 := by
      rw [h.varianceMatrix_eq]
      unfold N
      split <;> ring
    rw [Real.sq_sqrt (by positivity)]
    simp [entry, sum_add_distrib, N]
  · exact ⟨1, le_rfl, by simp, fun i ↦ by simp [h.varianceMatrix_eq]⟩

/-- Scaling a Gaussian ensemble gives an explicit edge and a constant certificate there. -/
@[blueprint "lem:gaussian-scaled-profile"
  (title := /-- The scaled Gaussian profile -/)
  (statement := /-- For a nonempty Gaussian ensemble $G$ on a discrete index set, \cref{def:gaussian-ensemble-beta}, suppose the variance row sums are $d^2$, $d\ge1$, and $1/D\le a\le D$ with $D>0$. The profile of $aG$ in \cref{def:variance-matrix} satisfies \cref{def:variance-profile,def:edge-bound} with constants $2D^2,D^{-2},1,D$ and has right edge $2ad$ of scale $(ad)^{-1}$ in \cref{def:right-edge}. -/)
  (proof := /-- Use \cref{lem:variance-matrix-smul,lem:gaussian-ensemble-variance,lem:variance-nonneg} for the entry bounds. Symmetry follows from \cref{lem:gaussian-ensemble-parameters,thm:gaussian-hermitian-wigner-type,lem:wigner-smul,lem:wigner-variance-symmetric}. The common row sum $(ad)^2$ gives the constant vectors $u=(ad)^{-1}$ and $h=1$ in \cref{def:right-edge-certificate}. The edge is given by \cref{thm:right-edge-constant-rows}. -/)
  (latexEnv := "lemma")]
private theorem gaussian_scaled_profile [MeasurableSpace n] [DiscreteMeasurableSpace n]
    [Nonempty n] (hG : IsGaussianEnsemble G P β) {a d D : ℝ} (hD : 0 < D)
    (hd : 1 ≤ d) (hs : ∀ i, ∑ j, varianceMatrix G P i j = d ^ 2)
    (ha : 1 / D ≤ a) (ha' : a ≤ D) :
    let s := varianceMatrix (fun ω ↦ a • G ω) P
    IsVarianceProfile s (2 * D ^ 2) ((1 / D) ^ 2) 1 ∧ EdgeBound s (2 * (a * d)) D ∧
      IsRightEdge s (2 * (a * d)) (a * d)⁻¹ := by
  intro s
  have ha₀ : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hd₀ := zero_lt_one.trans_le hd
  have entry (i j : n) : s i j = a ^ 2 * varianceMatrix G P i j :=
    (varianceMatrix_smul G P a i j).1
  have row (i : n) : ∑ j, s i j = (a * d) ^ 2 := by
    simp only [entry, ← Finset.mul_sum, hs, mul_pow]
  have lower (i j : n) : (1 / D) ^ 2 / Fintype.card n ≤ s i j := by
    rw [entry, div_eq_mul_one_div]
    exact mul_le_mul (by gcongr) (hG.varianceMatrix_bounds.1 i j).1 (by positivity) (by positivity)
  have hn : ∀ i j, 0 ≤ s i j := fun i j ↦ le_trans (by positivity) (lower i j)
  have had := mul_pos ha₀ hd₀
  let cert : EdgeCertificate s (2 * (a * d)) :=
    { u := fun _ ↦ (a * d)⁻¹
      h := fun _ ↦ 1
      pos := fun _ ↦ inv_pos.mpr had
      weight_pos := fun _ ↦ one_pos
      equation := fun i ↦ by
        rw [← Finset.sum_mul, row, one_div, inv_inv, sq, mul_inv_cancel_right₀ had.ne', two_mul]
      linear := fun i ↦ by simp only [mul_one, row, one_div, inv_pow, inv_inv] }
  refine ⟨⟨hn, fun i j ↦ ?_, ⟨by positivity, one_ne_zero, by simpa using lower⟩,
    (hG.isGaussianHermitian.isWignerType.smul a).varianceMatrix_comm⟩, ⟨cert, fun i ↦ ?_⟩, ?_⟩
  · rw [entry, mul_comm 2, mul_div_assoc]
    exact mul_le_mul (by gcongr) (hG.varianceMatrix_bounds.1 i j).2
      (varianceMatrix_nonneg _ _ _ _) (by positivity)
  · change (a * d)⁻¹ ≤ D
    rw [← one_div, div_le_iff₀ had, mul_comm D]
    exact (div_le_iff₀ hD).mp (ha.trans (le_mul_of_one_le_right ha₀.le hd))
  · simpa only [Real.sqrt_sq had.le] using isRightEdge_of_sum_eq (by positivity) hn row

/-! ### The first labels in the output law -/

/-- With rigidity constant `C ≥ 1` the first labels have depth of order `edgeTolerance N`. -/
@[blueprint "lem:rigid-top-depth"
  (title := /-- Depths of the first labels -/)
  (statement := /-- Suppose \cref{def:edge-rigid} holds with $C\ge1$ and tolerance $R$ as in \cref{def:edge-tolerance}. For $k<N$ with $k<m$ the absolute depth $|V_k-e|$ is at most $C(m+1+(3\pi m/2)^{2/3})R$. -/)
  (proof := /-- Bound $N^{-1}$ and $N^{-2/3}$ by $R$ in \cref{def:edge-rigid}. -/)
  (latexEnv := "lemma")]
private theorem rigid_top_depth {N m : ℕ} {V : Fin N → ℝ} {e g C : ℝ} (hC : 1 ≤ C)
    (h : IsEdgeRigid V e g C (edgeTolerance N)) {k : Fin N} (hk : k.val < m) :
    |V k - e| ≤ C * (m + 1 + (3 * Real.pi / 2 * m) ^ (2 / 3 : ℝ)) * edgeTolerance N := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.zero_lt_of_lt k.isLt)
  have hN := zero_lt_one.trans_le hn
  have hc := zero_lt_one.trans_le hC
  have hg := lt_of_lt_of_le (by positivity) h.le_scale
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk.le
  have h₁ : (k : ℝ) / N ≤ m * edgeTolerance N := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul hk' (Real.rpow_le_rpow_of_exponent_le hn (by norm_num :
      (-1 : ℝ) ≤ -1999 / 3000)) (by positivity) (by positivity)
  have h₂ : (3 * Real.pi / 2 * (k / N)) ^ (2 / 3 : ℝ) ≤
      (3 * Real.pi / 2 * m) ^ (2 / 3 : ℝ) * edgeTolerance N := by
    rw [← mul_div_assoc, Real.div_rpow (by positivity) hN.le, div_eq_mul_inv,
      ← Real.rpow_neg hN.le]
    unfold edgeTolerance
    gcongr
    norm_num
  rw [abs_sub_comm]
  have ht : 0 ≤ edgeTolerance N := by unfold edgeTolerance; positivity
  have hinv : g⁻¹ ≤ C := by
    rw [← one_div, div_le_iff₀ hg, mul_comm]
    exact (div_le_iff₀ hc).mp h.le_scale
  have err := h.abs_sub_le k
  rw [div_eq_mul_inv] at err
  have h₃ := mul_le_mul h₂ hinv (by positivity) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₁ hc.le
  rw [abs_le] at err ⊢
  constructor <;> linarith only [err, h₃, h₄, mul_nonneg
    (show 0 ≤ (3 * Real.pi / 2 * (k / N)) ^ (2 / 3 : ℝ) by positivity) (inv_nonneg.mpr hg.le)]

/-- Control the multiplier and normalization for bounded scales and small variance,
row sum and scale errors. -/
@[blueprint "lem:reference-multipliers"
  (title := /-- Gaussian multipliers -/)
  (statement := /-- Let $A\ge1$, $1/A\le g\le A$, $1\le d\le2$, $0\le t\le1$, $a=1/(gd)$ and $l=\sqrt{a^2+t}$. If $t,d-1,|\gamma-g|\le r$, then $1/(2A)\le a\le l\le2A$ and $|\gamma l-1|\le(2A+2A^2+1)r$. -/)
  (proof := /-- Use \cref{lem:sqrt-sum-variance} and write $\gamma l-1=(\gamma-g)l+g(l-a)+(1-d)/d$. -/)
  (latexEnv := "lemma")]
private theorem reference_multipliers {A g γ d t r : ℝ} (hA : 1 ≤ A)
    (hg : 1 / A ≤ g) (hg' : g ≤ A) (hd : 1 ≤ d) (hd' : d ≤ 2)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (htr : t ≤ r) (hdr : d - 1 ≤ r) (hγ : |γ - g| ≤ r) :
    let a := 1 / (g * d)
    let l := √(a ^ 2 + t)
    1 / (2 * A) ≤ a ∧ a ≤ l ∧ l ≤ 2 * A ∧ |γ * l - 1| ≤ (2 * A + 2 * A ^ 2 + 1) * r := by
  intro a l
  have hA₀ := zero_lt_one.trans_le hA
  have hd₀ := zero_lt_one.trans_le hd
  have hg₀ := lt_of_lt_of_le (by positivity) hg
  have ha : 1 / (2 * A) ≤ a := by
    unfold a
    rw [mul_comm 2]
    gcongr
  have ha₀ := lt_of_lt_of_le (by positivity) ha
  have ha' : a ≤ A := by
    rw [show a = 1 / (g * d) from rfl, div_le_iff₀ (by positivity), mul_comm A]
    exact (div_le_iff₀ hA₀).mp (hg.trans (le_mul_of_one_le_right hg₀.le hd))
  have hl : a ≤ l := Real.le_sqrt_of_sq_le (by linarith)
  have hl' : l ≤ 2 * A := Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [pow_le_pow_left₀ ha₀.le ha' 2]⟩
  have hdiff : |l - a| ≤ r * (2 * A) := by
    refine (Real.abs_sqrt_sq_add_sub_le ha₀ ht).trans ?_
    rw [div_eq_mul_one_div]
    have hinv : 1 / a ≤ 2 * A := by
      rw [div_le_iff₀ ha₀, mul_comm]
      exact (div_le_iff₀ (by positivity)).mp ha
    exact mul_le_mul htr hinv (by positivity) (ht.trans htr)
  refine ⟨ha, hl, hl', ?_⟩
  have heq : γ * l - 1 = (γ - g) * l + g * (l - a) + (1 - d) / d := by
    unfold a
    field_simp
    ring
  rw [heq]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul, abs_mul, abs_of_pos hg₀, abs_of_pos (ha₀.trans_le hl), abs_div,
    abs_of_pos hd₀, abs_sub_comm 1, abs_of_nonneg (sub_nonneg.mpr hd)]
  have h₁ := mul_le_mul hγ hl' (ha₀.trans_le hl).le (ht.trans htr)
  have h₂ := mul_le_mul hg' hdiff (abs_nonneg _) hA₀.le
  linarith only [h₁, h₂, (div_le_self (sub_nonneg.mpr hd) hd).trans hdr]

/-- Bound the output depth and normalization error in terms of the initial depth,
multiplier error and excess row scale. -/
@[blueprint "lem:reference-label"
  (title := /-- Removing the Gaussian normalization -/)
  (statement := /-- Assume $a\ge1/D>0$, $0\le l\le D$, $1\le d\le 1+u$, $|\gamma l-1|\le s$, and $|ax-2ad|\le R$. Then $|lx-2ld|\le D^2R$ and $|\gamma(lx-2ld)-(x-2)|\le sDR+2u$. -/)
  (proof := /-- Factor out $a$ and then $l$. The error is $(\gamma l-1)(x-2d)-2(d-1)$. -/)
  (latexEnv := "lemma")]
private theorem reference_label {a l d γ D u s x R : ℝ} (hD : 0 < D)
    (ha : 1 / D ≤ a) (hl : 0 ≤ l) (hl' : l ≤ D) (hd : 1 ≤ d) (hd' : d - 1 ≤ u)
    (hs : |γ * l - 1| ≤ s) (hx : |a * x - 2 * (a * d)| ≤ R) :
    |l * x - 2 * (l * d)| ≤ D ^ 2 * R ∧
      |γ * (l * x - 2 * (l * d)) - (x - 2)| ≤ s * (D * R) + 2 * u := by
  have ha₀ := lt_of_lt_of_le (by positivity) ha
  have depth : |x - 2 * d| ≤ D * R := by
    rw [mul_left_comm 2, ← mul_sub, abs_mul, abs_of_pos ha₀] at hx
    rw [← div_le_iff₀' hD, div_eq_inv_mul, ← one_div]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans hx
  have hR := (abs_nonneg _).trans hx
  rw [mul_left_comm 2 l, ← mul_sub]
  constructor
  · rw [abs_mul, abs_of_nonneg hl, sq, mul_assoc]
    exact mul_le_mul hl' depth (abs_nonneg _) hD.le
  · rw [show γ * (l * (x - 2 * d)) - (x - 2) =
        (γ * l - 1) * (x - 2 * d) - 2 * (d - 1) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hd), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact add_le_add (mul_le_mul hs depth (abs_nonneg _) ((abs_nonneg _).trans hs))
      (by gcongr)

/-- The window and normalization errors fit the two required powers. -/
@[blueprint "lem:reference-powers"
  (title := /-- Room in the Gaussian window -/)
  (statement := /-- For fixed $D,C,L$ and all large $N$, $D^2 C R\le\eta/4$ and $L N^{-1/75} D C R+2/N\le N^{-2023/3000}$ with $R,\eta$ from \cref{def:edge-tolerance,def:edge-height}. -/)
  (proof := /-- The powers in units of $1/3000$ are $-1999,-2039,-3000$. Apply \cref{lem:smaller-power-negligible}. -/)
  (latexEnv := "lemma")]
private theorem eventually_reference_powers (D C L : ℝ) :
    ∀ᶠ N : ℕ in atTop, D ^ 2 * (C * edgeTolerance N) ≤ edgeHeight N / 4 ∧
      L * (N : ℝ) ^ (-1 / 75 : ℝ) * (D * (C * edgeTolerance N)) + 2 * (N : ℝ)⁻¹ ≤
        (N : ℝ) ^ (-2023 / 3000 : ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Real.eventually_mul_rpow_le (by norm_num : (-1999 / 3000 : ℝ) < -97 / 150)
      (4 * D ^ 2 * C)), tendsto_natCast_atTop_atTop.eventually
    (Real.eventually_mul_rpow_le (by norm_num : (-1 / 75 + -1999 / 3000 : ℝ) < -2023 / 3000)
      (2 * L * D * C)), tendsto_natCast_atTop_atTop.eventually
    (Real.eventually_mul_rpow_le (by norm_num : (-1 : ℝ) < -2023 / 3000) 4),
    eventually_gt_atTop 0] with N h₁ h₂ h₃ hN
  rw [Real.rpow_add (by positivity)] at h₂
  rw [Real.rpow_neg_one] at h₃
  unfold edgeTolerance edgeHeight
  constructor <;> linarith only [h₁, h₂, h₃]

/-! ### Matching the Gaussian input -/

/-- For bounded positive multipliers and edge times, match the scaled Gaussian input
and output profiles outside an event of probability at most `N^(-2)` for large `N`. -/
@[blueprint "lem:scaled-gaussian-matching"
  (title := /-- Matching a scaled Gaussian ensemble -/)
  (statement := /-- Fix $D>0$ and $\kappa\ge1$. There is $C\ge1$ uniform over nonempty Gaussian ensembles $G$ on discrete index sets, \cref{def:gaussian-ensemble-beta}, with variance row sums $d^2$, $d\ge1$. For $t\ge0$ in \cref{def:edge-time} with $1/D\le a\le l=\sqrt{a^2+t}\le D$, the ordered spectrum of $aG$ satisfies \cref{def:edge-rigid} at $2ad$ with scale $1/(ad)$, constant $C$ and tolerance \cref{def:edge-tolerance}. Its critical value in \cref{def:edge-saddle} differs from $2ld$ by at most $CN^{1/3000}/(Nt)$. Both conclusions hold outside probability $N^{-2}$ for all large $N$. -/)
  (proof := /-- Apply the edge matching estimate with \cref{lem:gaussian-scaled-profile,lem:variance-matrix-smul,lem:gaussian-reference-distance}. Use \cref{lem:gaussian-ensemble-parameters,thm:gaussian-hermitian-wigner-type,thm:gaussian-hermitian-moments,lem:wigner-smul,lem:moment-bounds-smul,lem:gaussian-ensemble-hermitian,lem:sorted-eigenvalues-smul} for the scaled input in \cref{def:primitive-wigner-type}. -/)
  (latexEnv := "lemma")]
private theorem exists_scaled_gaussian_match.{u, v} (D κ : ℝ) (hD : 0 < D) (hκ : 1 ≤ κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v}
      [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
      [Nonempty n] [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → Matrix n n ℂ} {β d a t : ℝ},
      IsGaussianEnsemble G P β → 1 ≤ d → (∀ i, ∑ j, varianceMatrix G P i j = d ^ 2) →
      1 / D ≤ a → a ≤ √(a ^ 2 + t) → √(a ^ 2 + t) ≤ D → 0 ≤ t →
      N₀ ≤ Fintype.card n → IsEdgeTime (Fintype.card n) κ t →
      let N := Fintype.card n
      let V := fun ω ↦ a • (G ω).sortedEigenvalues
      P {ω | IsEdgeRigid (V ω) (2 * (a * d)) (a * d)⁻¹ C (edgeTolerance N) ∧
        ∃ ξ E, IsEdgeSaddle (V ω) t ξ E ∧ |E - 2 * (√(a ^ 2 + t) * d)| ≤
          C * (N : ℝ) ^ (1 / 3000 : ℝ) / (N * t)}ᶜ ≤ ENNReal.ofReal ((N : ℝ) ^ (-2 : ℝ)) := by
  obtain ⟨μ, hμ⟩ := exists_hasRelativeMomentBounds_of_isGaussianHermitian.{u, v}
  obtain ⟨C, hC, N₀, matchG⟩ := exists_forall_measure_edge_match_le.{u, v}
    (2 * D ^ 2) ((1 / D) ^ 2) D κ μ (by positivity) hκ
  refine ⟨C, hC, N₀, ?_⟩
  intro n Ω _ _ _ _ _ _ P G β d a t hG hd hs ha hal hl ht hN htime N V
  obtain ⟨hs₀, hb₀, he₀⟩ := gaussian_scaled_profile hG hD hd hs ha (hal.trans hl)
  obtain ⟨hs₁, hb₁, -⟩ := gaussian_scaled_profile hG hD hd hs (ha.trans hal) hl
  have hX : IsPrimitiveWignerType (fun ω ↦ a • G ω) P (2 * D ^ 2) ((1 / D) ^ 2) 1 μ :=
    ⟨hG.isGaussianHermitian.isWignerType.smul a, hs₀.isFlat, hs₀.isUniformlyPrimitive,
      (hμ hG.isGaussianHermitian).smul a⟩
  have h := matchG hX hb₀ he₀ hs₁ hb₁ hN htime
    (hG.variance_row_error ht fun i j ↦ by
      rw [(varianceMatrix_smul _ _ _ _ _).1, (varianceMatrix_smul _ _ _ _ _).1,
        Real.sq_sqrt (by positivity)]
      ring)
  have ha₀ : 0 ≤ a := le_trans (by positivity) ha
  simpa only [V, (hG.isHermitian _).sortedEigenvalues_smul ha₀, Pi.smul_def,
    smul_eq_mul] using h

/-- **Gaussian reference.** For `A, κ ≥ 1`, `1/A ≤ g ≤ A` and edge times with
`t, |γ - g| ≤ N^(-1/75)`, a single Gaussian spectrum gives the input and output bounds
at multipliers `a` and `√(a² + t)` outside probability `N^(-2)` for large `N ≥ m`. -/
@[blueprint "prop:edge-gaussian-reference"
  (title := /-- Gaussian reference at a prescribed scale -/)
  (statement := /-- Fix $A,\kappa\ge1$ and $m$. Let $\mu$ be the ordered spectrum of a Gaussian ensemble on a discrete index set, \cref{def:sorted-eigenvalues,def:gaussian-ensemble-beta}. Suppose $1/A\le g\le A$, $|\gamma-g|,t\le N^{-1/75}$ and \cref{def:edge-time} holds. There is a uniform $C\ge1$ such that for all large $N\ge m$ one can choose $a>0,b',e'$ with the following properties outside probability $N^{-2}$. The spectrum $a\mu$ satisfies \cref{def:edge-rigid} at $b'$ with scale $g$, constant $C$ and tolerance \cref{def:edge-tolerance}. Its critical value in \cref{def:edge-saddle} differs from $e'$ by at most $CN^{1/3000}/(Nt)$. For $l=\sqrt{a^2+t}$, $\eta$ from \cref{def:edge-height} and $j<m$, $|l\mu_j-e'|\le\eta/4$ and $|\gamma(l\mu_j-e')-(\mu_j-2)|\le N^{-2023/3000}$. -/)
  (proof := /-- Take $a=1/(gd)$ from \cref{lem:gaussian-row-root,lem:reference-multipliers} and apply \cref{lem:scaled-gaussian-matching}. Use \cref{lem:rigid-top-depth,lem:reference-label,lem:reference-powers} for the last bounds. -/)
  (latexEnv := "proposition")]
theorem exists_forall_gaussian_reference.{u, v} (A κ : ℝ) (m : ℕ) (hA : 1 ≤ A) (hκ : 1 ≤ κ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v}
      [Fintype n] [DecidableEq n] [MeasurableSpace n] [DiscreteMeasurableSpace n]
      [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → Matrix n n ℂ} {g γ t β : ℝ},
      IsGaussianEnsemble G P β → 1 / A ≤ g → g ≤ A →
      N₀ ≤ Fintype.card n → IsEdgeTime (Fintype.card n) κ t →
      t ≤ (Fintype.card n : ℝ) ^ (-1 / 75 : ℝ) →
      |γ - g| ≤ (Fintype.card n : ℝ) ^ (-1 / 75 : ℝ) → ∀ hm : m ≤ Fintype.card n,
      ∃ a b e : ℝ, 0 < a ∧
      let N := Fintype.card n
      let l := √(a ^ 2 + t)
      let V := fun ω ↦ (G ω).sortedEigenvalues
      P {ω | (IsEdgeRigid (a • V ω) b g C (edgeTolerance N) ∧
        ∃ ξ E, IsEdgeSaddle (a • V ω) t ξ E ∧
          |E - e| ≤ C * (N : ℝ) ^ (1 / 3000 : ℝ) / (N * t)) ∧
        ∀ j : Fin m, let x := V ω (Fin.castLE hm j)
          |l * x - e| ≤ edgeHeight N / 4 ∧
          |γ * (l * x - e) - (x - 2)| ≤ (N : ℝ) ^ (-2023 / 3000 : ℝ)}ᶜ ≤
        ENNReal.ofReal ((N : ℝ) ^ (-2 : ℝ)) := by
  have hD : 0 < 2 * A := by linarith
  obtain ⟨C, hC, N₁, hmatch⟩ := exists_scaled_gaussian_match.{u, v} _ κ hD hκ
  obtain ⟨N₂, hpow⟩ := eventually_atTop.mp (eventually_reference_powers (2 * A)
    (C * (m + 1 + (3 * Real.pi / 2 * m) ^ (2 / 3 : ℝ))) (2 * A + 2 * A ^ 2 + 1))
  refine ⟨C, hC, max 1 (max N₁ N₂), ?_⟩
  intro n Ω _ _ _ _ _ P G g γ t β hG hg hg' hN htime ht hγ hm
  obtain ⟨hn, h₁, h₂⟩ := (by simpa only [max_le_iff] using hN :
    1 ≤ Fintype.card n ∧ N₁ ≤ Fintype.card n ∧ N₂ ≤ Fintype.card n)
  have := Fintype.card_pos_iff.mp hn
  have hn' : 1 ≤ (Fintype.card n : ℝ) := by exact_mod_cast hn
  obtain ⟨d, hd, hd', hs⟩ := gaussian_row_root hG
  have ht₀ : 0 < t := pos_of_mul_pos_right
    ((Real.rpow_pos_of_pos (by positivity) _).trans_le htime.1) (by linarith)
  have hu := hd'.trans (inv_le_one_of_one_le₀ hn')
  have hr : d - 1 ≤ (Fintype.card n : ℝ) ^ (-1 / 75 : ℝ) := by
    refine hd'.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  let a := 1 / (g * d)
  obtain ⟨ha, hal, hl, hscale⟩ := reference_multipliers hA hg hg' hd (by linarith)
    ht₀.le (ht.trans (Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num))) ht hr hγ
  have ha₀ : 0 < a := lt_of_lt_of_le (by positivity) ha
  refine ⟨a, 2 * (a * d), 2 * (√(a ^ 2 + t) * d), ha₀, ?_⟩
  intro N l V
  have h := hmatch hG hd hs ha hal hl ht₀.le h₁ htime
  have heq : (a * d)⁻¹ = g := by
    have hd₀ := zero_lt_one.trans_le hd
    simp [a]
    field_simp
  rw [heq] at h
  refine le_trans (measure_mono (Set.compl_subset_compl.mpr fun ω hω ↦ ⟨hω, ?_⟩)) h
  intro j x
  have depth := rigid_top_depth hC hω.1 (k := Fin.castLE hm j) j.isLt
  obtain ⟨hwin, herr⟩ := reference_label hD ha (Real.sqrt_nonneg _) hl hd hd' hscale depth
  exact ⟨hwin.trans (hpow N h₂).1, herr.trans (hpow N h₂).2⟩

end RandomMatrix

end

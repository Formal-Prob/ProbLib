/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.Model.RowForms

import Architect
import Mathlib.Analysis.InnerProductSpace.PiL2
import ProbLib.Analysis.LpNormBound
import ProbLib.Probability.Concentration.LinearMoment
import ProbLib.RandomMatrix.Model.MomentBounds

/-!
# Rows of powers of a Wigner-type matrix are bounded

Let `H` be of Wigner type with a flat variance matrix and relative moment bounds. For fixed `k` the
Euclidean norm of every row of `H ^ k` is bounded in every `Lᵖ`, by a constant that does not depend
on the dimension. The proof is by induction on `k`. The row `i` of `H ^ (k + 1)` is decomposed at
the last visit to `i`. This leaves linear and quadratic forms in the row `i` of `H`, whose
coefficients are entries of smaller powers of the matrix without the row `i`.

## Main statements

* `RandomMatrix.exists_eLpNorm_row_pow_le`: the bound for the rows of `H ^ k`.
* `RandomMatrix.exists_eLpNorm_pow_apply_le`: the bound for the entries.
* `RandomMatrix.exists_eLpNorm_open_excursion_le`: walks that leave `i` and do not return.
* `RandomMatrix.exists_eLpNorm_excursion_sub_le`: the quadratic form that describes one excursion
  from `i` is close to its partial expectation.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open Matrix (IsFlat)
open scoped ENNReal NNReal

universe u v

/-- The Euclidean norm of a row of a power, in terms of the decomposition at the last visit. -/
@[blueprint "lem:row-power-decomposition"
  (title := /-- Norm of a row of a power -/)
  (statement := /-- For a complex square matrix $A$, with $\|x\|$ the Euclidean norm and $A^{[i]}$ as in \cref{def:erase-index}, $\|(A^{k+1})_{i\cdot}\|\le|(A^{k+1})_{ii}|+\sum_{p+q=k}|(A^p)_{ii}|\Bigl(\sum_b\bigl|\sum_cA_{ic}((A^{[i]})^q)_{cb}\bigr|^2\Bigr)^{1/2}$. -/)
  (proof := /-- Triangle inequality for the formula of \cref{prop:last-visit}. -/)
  (latexEnv := "lemma")]
private theorem Matrix.sqrt_sum_norm_sq_pow_succ_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (i : n) (k : ℕ) :
    √(∑ b, ‖(A ^ (k + 1)) i b‖ ^ 2) ≤ ‖(A ^ (k + 1)) i i‖ + ∑ p ∈ antidiagonal k,
      ‖(A ^ p.1) i i‖ * √(∑ b, ‖∑ c, A i c * (A.eraseIndex i ^ p.2) c b‖ ^ 2) := by
  let v : ℕ → EuclideanSpace ℂ n := fun q ↦
    WithLp.toLp 2 fun b ↦ ∑ c, A i c * (A.eraseIndex i ^ q) c b
  let w : EuclideanSpace ℂ n := ∑ p ∈ antidiagonal k, (A ^ p.1) i i • v p.2
  have hw (b : n) (hb : b ≠ i) : (A ^ (k + 1)) i b = w b := by
    simp [w, v, pow_succ_apply_of_ne A hb]
  have h1 : √(∑ b, ‖(A ^ (k + 1)) i b‖ ^ 2) ≤ ‖(A ^ (k + 1)) i i‖ + ‖w‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h2 : ∑ b ∈ univ.erase i, ‖(A ^ (k + 1)) i b‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, sum_congr rfl fun b hb ↦ by rw [hw b (ne_of_mem_erase hb)]]
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ ↦ by positivity
    rw [← add_sum_erase _ _ (mem_univ i)]
    nlinarith [norm_nonneg ((A ^ (k + 1)) i i), norm_nonneg w]
  refine h1.trans (add_le_add le_rfl ((norm_sum_le _ _).trans_eq (sum_congr rfl fun p _ ↦ ?_)))
  rw [norm_smul, EuclideanSpace.norm_eq]

namespace RandomMatrix

/-- The rows of `H ^ k` are bounded in every `Lᵖ`, uniformly in the model. This is the statement
that is proved by induction in `RandomMatrix.exists_eLpNorm_row_pow_le`. -/
@[blueprint "def:row-bounded"
  (title := /-- Bounded rows of a power -/)
  (statement := /-- For given $C$, $(\mu_m)$ and $k$: for every integer $p\ge1$ there is $K\ge0$ such that $\|\,\|(H^k)_{i\cdot}\|\,\|_{2p}\le K$ for every $N$, every index $i$ and every $N\times N$ matrix $H$ of Wigner type whose variance matrix is flat with constant $C$ and which has relative moment bounds $(\mu_m)$. The model is that of \cref{def:wigner-type}, \cref{def:flat} and \cref{def:relative-moment-bounds}. -/)]
private def RowBounded (C : ℝ) (μ : ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ p : ℕ, p ≠ 0 → ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : Type u) [Fintype n] [DecidableEq n] (Ω : Type v)
    [MeasurableSpace Ω] (H : Ω → Matrix n n ℂ) (P : Measure Ω), IsWignerType H P →
    IsFlat (varianceMatrix H P) C → HasRelativeMomentBounds H P μ → ∀ i,
    eLpNorm (fun ω ↦ √(∑ b, ‖(H ω ^ k) i b‖ ^ 2)) ↑(2 * p) P ≤ ENNReal.ofReal K

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {H : Ω → Matrix n n ℂ}
  {P : Measure Ω} {C : ℝ} {μ : ℕ → ℝ} {p k q : ℕ}

/-- The entries of a power of a Wigner-type matrix are measurable. -/
-- leanbrowse: supporting = measurability of powers
@[blueprint "lem:wigner-power-measurable"
  (title := /-- Powers are measurable -/)
  (statement := /-- If $H$ is of Wigner type, \cref{def:wigner-type}, then the entries of $H^k$ are measurable. -/)
  (proof := /-- They are polynomials in the entries of $H$. -/)
  (latexEnv := "lemma")]
theorem IsWignerType.measurable_pow_apply (h : IsWignerType H P) (k : ℕ) (i j : n) :
    Measurable fun ω ↦ (H ω ^ k) i j := by
  have h1 : Continuous fun M : Matrix n n ℂ ↦ (M ^ k) i j :=
    (continuous_id.pow k).matrix_elem i j
  exact h1.measurable.comp (.of_eval_matrix _ h.measurable)

/-- One entry of a power is bounded by the norm of its row. -/
@[blueprint "lem:power-entry-row"
  (title := /-- One entry and its row -/)
  (statement := /-- If $H$ is of Wigner type and $\|\,\|(H^k)_{i\cdot}\|\,\|_r\le K$, then $\|(H^k)_{ij}\|_r\le K$ for every $j$. -/)
  (proof := /-- An entry is at most the Euclidean norm of its row. It is measurable by \cref{lem:wigner-power-measurable}. -/)
  (latexEnv := "lemma")]
private theorem eLpNorm_pow_apply_le {K : ℝ} (h : IsWignerType H P) {r : ℝ≥0∞} {i : n}
    (hK : eLpNorm (fun ω ↦ √(∑ b, ‖(H ω ^ k) i b‖ ^ 2)) r P ≤ ENNReal.ofReal K) (j : n) :
    eLpNorm (fun ω ↦ (H ω ^ k) i j) r P ≤ ENNReal.ofReal K := by
  refine (eLpNorm_mono_real (h.measurable_pow_apply k i j).aestronglyMeasurable fun ω ↦ ?_).trans hK
  exact Real.le_sqrt_of_sq_le (single_le_sum (f := fun b ↦ ‖(H ω ^ k) i b‖ ^ 2)
    (fun _ _ ↦ by positivity) (mem_univ j))

/-- A walk that leaves `i` for good and ends at a given index contributes little. -/
@[blueprint "lem:excursion-open-entry"
  (title := /-- Walks that leave an index and end at a given one -/)
  (statement := /-- Suppose that the rows of $H^q$ are bounded in the sense of \cref{def:row-bounded}. For every integer $p\ge1$ there is $K\ge0$, depending on $C,\mu,q,p$ only, such that $\bigl\|\sum_ch_{ic}((H^{[i]})^q)_{cb}\bigr\|_{2p}\le KN^{-1/2}$ for all $i,b$ in the model of \cref{def:row-bounded}, with $H^{[i]}$ from \cref{def:erase-index}. -/)
  (proof := /-- The matrix $M=H^{[i]}$ belongs to the model by \cref{lem:wigner-erase,lem:flat-erase,lem:moment-bounds-erase}. \cref{prop:wigner-row-linear} and \cref{lem:flat-moment-norm} give a bound of order $N^{-1/2}$ times the norm of the column $b$ of $M^q$, which has the same norm as the row $b$ since $M$ is Hermitian. -/)
  (latexEnv := "lemma")]
private theorem RowBounded.linear_apply (hq : RowBounded.{u, v} C μ q) (hp : p ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : Type u) [Fintype n] [DecidableEq n] (Ω : Type v)
      [MeasurableSpace Ω] (H : Ω → Matrix n n ℂ) (P : Measure Ω), IsWignerType H P →
      IsFlat (varianceMatrix H P) C → HasRelativeMomentBounds H P μ → ∀ i b,
      eLpNorm (fun ω ↦ ∑ c, H ω i c * ((H ω).eraseIndex i ^ q) c b) ↑(2 * p) P ≤
        ENNReal.ofReal (K / √(Fintype.card n)) := by
  obtain ⟨K, hK0, hK⟩ := hq p hp
  refine ⟨4 ^ p * (|μ (2 * p)| + 1) * √|C| * K, by positivity,
    fun n _ _ Ω _ H P h hC hμ i b ↦ ?_⟩
  have := h.isProbabilityMeasure
  have hM := h.eraseIndex i
  have h1 := h.eLpNorm_sum_row_mul_le hp (by positivity)
    (hμ.eLpNorm_le_of_isFlat hC h.measurable (by lia)) i (F := fun M c ↦ (M ^ q) c b)
    (measurable_pi_iff.2 fun c ↦ ((continuous_id.pow q).matrix_elem c b).measurable)
  have hcol : (fun ω ↦ √(∑ c, ‖((H ω).eraseIndex i ^ q) c b‖ ^ 2)) =
      fun ω ↦ √(∑ c, ‖((H ω).eraseIndex i ^ q) b c‖ ^ 2) := by
    refine funext fun ω ↦ congrArg _ (sum_congr rfl fun c _ ↦ ?_)
    rw [← ((hM.isHermitian ω).pow q).apply c b, norm_star]
  rw [hcol] at h1
  refine h1.trans ((mul_le_mul_right
    (hK n Ω _ P hM (hC.eraseIndex i) (hμ.eraseIndex i) b) _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), Real.sqrt_div (hC.nonneg i),
    abs_of_nonneg (hC.nonneg i)]
  congr 1
  ring

/-- The norm of the vector `(∑ c, H i c * (M ^ q) c b)_b`, where `M` is the matrix without the
index `i`. -/
@[blueprint "lem:excursion-open"
  (title := /-- Walks that leave an index for good -/)
  (statement := /-- In the situation of \cref{lem:excursion-open-entry} there is $K\ge0$, depending on $C,\mu,q,p$ only, with $\bigl\|\bigl(\sum_b|\sum_ch_{ic}((H^{[i]})^q)_{cb}|^2\bigr)^{1/2}\bigr\|_{2p}\le K$. -/)
  (proof := /-- Sum the bound of \cref{lem:excursion-open-entry} over the $N$ values of $b$ with \cref{lem:square-function-norm}. -/)
  (latexEnv := "lemma")]
private theorem RowBounded.linear (hq : RowBounded.{u, v} C μ q) (hp : p ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : Type u) [Fintype n] [DecidableEq n] (Ω : Type v)
      [MeasurableSpace Ω] (H : Ω → Matrix n n ℂ) (P : Measure Ω), IsWignerType H P →
      IsFlat (varianceMatrix H P) C → HasRelativeMomentBounds H P μ → ∀ i,
      eLpNorm (fun ω ↦ √(∑ b, ‖∑ c, H ω i c * ((H ω).eraseIndex i ^ q) c b‖ ^ 2)) ↑(2 * p) P ≤
        ENNReal.ofReal K := by
  obtain ⟨K, hK0, hK⟩ := hq.linear_apply hp
  refine ⟨K, hK0, fun n _ _ Ω _ H P h hC hμ i ↦ ?_⟩
  have hN : (0 : ℝ) < Fintype.card n := by
    have : Nonempty n := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  have h2 := eLpNorm_sqrt_sum_norm_sq_mul_le (σ := fun _ : n ↦ 1) hp (hK n Ω H P h hC hμ i)
  simp only [one_pow, mul_one, sum_const, card_univ, nsmul_eq_mul] at h2
  rwa [div_pow, Real.sq_sqrt hN.le, mul_div_cancel₀ _ hN.ne', Real.sqrt_sq hK0] at h2

/-- The quadratic form that describes an excursion from `i` is close to its partial expectation. -/
@[blueprint "lem:excursion-concentration"
  (title := /-- Concentration of one excursion, from a bound for the rows -/)
  (statement := /-- Suppose that the rows of $H^q$ are bounded in the sense of \cref{def:row-bounded}. For every integer $p\ge1$ there is $K\ge0$, depending on $C,\mu,q,p$ only, such that in the model of \cref{def:row-bounded}, with $B=((H^{[i]})^q)^{[i]}$ and the notation of \cref{def:erase-index}, $\bigl\|\sum_{c,d}h_{ic}B_{cd}h_{di}-\sum_cs_{ic}B_{cc}\bigr\|_{2p}\le KN^{-1/2}$. -/)
  (proof := /-- By \cref{prop:wigner-row-quadratic} and \cref{lem:flat-moment-norm} the left-hand side is at most a constant times $N^{-1}$ times the norm of $(\sum_{c,d}|B_{cd}|^2)^{1/2}$. This is at most $N^{1/2}K'$ by \cref{lem:square-function-norm}, because the rows of $(H^{[i]})^q$ are bounded by \cref{lem:wigner-erase,lem:flat-erase,lem:moment-bounds-erase}. -/)
  (latexEnv := "lemma")]
private theorem RowBounded.quadratic (hq : RowBounded.{u, v} C μ q) (hp : p ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : Type u) [Fintype n] [DecidableEq n] (Ω : Type v)
      [MeasurableSpace Ω] (H : Ω → Matrix n n ℂ) (P : Measure Ω), IsWignerType H P →
      IsFlat (varianceMatrix H P) C → HasRelativeMomentBounds H P μ → ∀ i,
      eLpNorm (fun ω ↦ ∑ c, ∑ d, H ω i c * ((H ω).eraseIndex i ^ q).eraseIndex i c d * H ω d i -
        ∑ c, varianceMatrix H P i c * ((H ω).eraseIndex i ^ q).eraseIndex i c c) ↑(2 * p) P ≤
        ENNReal.ofReal (K / √(Fintype.card n)) := by
  obtain ⟨K, hK0, hK⟩ := hq p hp
  refine ⟨6 * 16 ^ p * (|μ (2 * (2 * p))| + 1) ^ 2 * |C| * K, by positivity,
    fun n _ _ Ω _ H P h hC hμ i ↦ ?_⟩
  have := h.isProbabilityMeasure
  have hN : (0 : ℝ) < Fintype.card n := by
    have : Nonempty n := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  have hC0 := hC.nonneg i
  have hM := h.eraseIndex i
  have h1 := h.eLpNorm_quadratic_sub_le hp
    (hμ.eLpNorm_le_of_isFlat hC h.measurable (by lia)) i (F := fun M ↦ (M ^ q).eraseIndex i)
    (.of_eval_matrix _ fun c d ↦ by
      simp only [Matrix.eraseIndex_apply]
      split_ifs
      · exact measurable_const
      · exact ((continuous_id.pow q).matrix_elem c d).measurable)
  have h2 : eLpNorm (fun ω ↦ √(∑ c, ∑ d, ‖((H ω).eraseIndex i ^ q).eraseIndex i c d‖ ^ 2))
      ↑(2 * p) P ≤ ENNReal.ofReal (√(Fintype.card n) * K) := by
    have h3 := eLpNorm_sqrt_sum_norm_sq_mul_le (σ := fun _ : n ↦ 1) hp
      (hK n Ω _ P hM (hC.eraseIndex i) (hμ.eraseIndex i))
    simp only [one_pow, mul_one, sum_const, card_univ, nsmul_eq_mul] at h3
    rw [Real.sqrt_mul hN.le, Real.sqrt_sq hK0] at h3
    refine (eLpNorm_mono_real ?_ fun ω ↦ ?_).trans h3
    · have (c d : n) : Measurable fun ω ↦ ((H ω).eraseIndex i ^ q).eraseIndex i c d := by
        simp only [Matrix.eraseIndex_apply _ i c d]
        split_ifs
        exacts [measurable_const, hM.measurable_pow_apply q c d]
      exact (measurable_sum _ fun c _ ↦ measurable_sum _ fun d _ ↦
        (this c d).norm.pow_const 2).sqrt.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_sqrt (sum_le_sum fun c _ ↦ ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine sum_le_sum fun d _ ↦ ?_
      rw [Matrix.eraseIndex_apply _ i c d]
      split_ifs
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      · exact le_rfl
  refine h1.trans ((mul_le_mul_right h2 _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hs := Real.sq_sqrt hN.le
  have hs0 : √(Fintype.card n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  have he : C / Fintype.card n * √(Fintype.card n) = C / √(Fintype.card n) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff hN.ne' hs0, mul_assoc, ← sq, hs]
  rw [mul_pow, Real.sq_sqrt (by positivity), abs_of_nonneg hC0]
  linear_combination 6 * 16 ^ p * (|μ (2 * (2 * p))| + 1) ^ 2 * K * he

/-- The quadratic form that describes an excursion from `i` is bounded. -/
@[blueprint "lem:excursion-bound"
  (title := /-- Bound for one excursion -/)
  (statement := /-- In \cref{lem:excursion-concentration} there is also $K\ge0$, depending on $C,\mu,q,p$ only, with $\bigl\|\sum_{c,d}h_{ic}B_{cd}h_{di}\bigr\|_{2p}\le K$. -/)
  (proof := /-- The partial expectation $\sum_cs_{ic}B_{cc}$ is bounded by \cref{lem:flat-average-norm} and \cref{lem:power-entry-row}. Add the bound of \cref{lem:excursion-concentration}. -/)
  (latexEnv := "lemma")]
private theorem RowBounded.excursion (hq : RowBounded.{u, v} C μ q) (hp : p ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : Type u) [Fintype n] [DecidableEq n] (Ω : Type v)
      [MeasurableSpace Ω] (H : Ω → Matrix n n ℂ) (P : Measure Ω), IsWignerType H P →
      IsFlat (varianceMatrix H P) C → HasRelativeMomentBounds H P μ → ∀ i,
      eLpNorm (fun ω ↦ ∑ c, ∑ d, H ω i c * ((H ω).eraseIndex i ^ q).eraseIndex i c d * H ω d i)
        ↑(2 * p) P ≤ ENNReal.ofReal K := by
  obtain ⟨K₁, hK₁, h₁⟩ := hq.quadratic hp
  obtain ⟨K₂, hK₂, h₂⟩ := hq p hp
  refine ⟨K₁ + |C| * K₂, by positivity, fun n _ _ Ω _ H P h hC hμ i ↦ ?_⟩
  have := h.isProbabilityMeasure
  have h1p : 1 ≤ ((2 * p : ℕ) : ℝ≥0∞) := by exact_mod_cast (by lia : 1 ≤ 2 * p)
  have hN : 1 ≤ √(Fintype.card n : ℝ) := by
    have : Nonempty n := ⟨i⟩
    exact Real.one_le_sqrt.2 (by exact_mod_cast Fintype.card_pos)
  have hM := h.eraseIndex i
  have h3 (c : n) : eLpNorm (fun ω ↦ ((H ω).eraseIndex i ^ q).eraseIndex i c c) ↑(2 * p) P ≤
      ENNReal.ofReal K₂ := by
    simp only [Matrix.eraseIndex_apply _ i c c]
    split_ifs
    · simp
    · exact eLpNorm_pow_apply_le hM (h₂ n Ω _ P hM (hC.eraseIndex i) (hμ.eraseIndex i) c) c
  have h4 := eLpNorm_add_le_ofReal h1p (by positivity) (by have := hC.nonneg i; positivity)
    (h₁ n Ω H P h hC hμ i) (hC.eLpNorm_sum_mul_le i h1p hK₂ h3)
  simp only [sub_add_cancel] at h4
  refine h4.trans (ENNReal.ofReal_le_ofReal (add_le_add (div_le_self hK₁ hN) ?_))
  exact mul_le_mul_of_nonneg_right (le_abs_self C) hK₂

/-- The diagonal entries of `H ^ (k + 1)` are bounded if the rows of smaller powers are. -/
@[blueprint "lem:power-diagonal-bound"
  (title := /-- Diagonal entries of a power -/)
  (statement := /-- Suppose that the rows of $H^q$ are bounded for all $q\le k$, in the sense of \cref{def:row-bounded}. For every integer $p\ge1$ there is $K\ge0$, depending on $C,\mu,k,p$ only, with $\|(H^{k+1})_{ii}\|_{2p}\le K$ in the same model. -/)
  (proof := /-- For $k=0$ use \cref{lem:flat-moment-norm-sqrt}. Otherwise apply \cref{prop:closed-walk-decomposition}. The factors are bounded in $L^{4p}$ by \cref{lem:power-entry-row,lem:excursion-bound}, and \cref{lem:lp-mul-bound} bounds the products. -/)
  (latexEnv := "lemma")]
private theorem RowBounded.diagonal (hk : ∀ q ≤ k, RowBounded.{u, v} C μ q) (hp : p ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : Type u) [Fintype n] [DecidableEq n] (Ω : Type v)
      [MeasurableSpace Ω] (H : Ω → Matrix n n ℂ) (P : Measure Ω), IsWignerType H P →
      IsFlat (varianceMatrix H P) C → HasRelativeMomentBounds H P μ → ∀ i,
      eLpNorm (fun ω ↦ (H ω ^ (k + 1)) i i) ↑(2 * p) P ≤ ENNReal.ofReal K := by
  have hp2 : 2 * p ≠ 0 := by lia
  have hB (m : ℕ) (hm : m ≠ 0) (n : Type u) [Fintype n] (Ω : Type v) [MeasurableSpace Ω]
      (H : Ω → Matrix n n ℂ) (P : Measure Ω) (h : IsWignerType H P)
      (hC : IsFlat (varianceMatrix H P) C) (hμ : HasRelativeMomentBounds H P μ) (i : n) :
      eLpNorm (fun ω ↦ H ω i i) m P ≤ ENNReal.ofReal ((|μ m| + 1) * √|C|) := by
    refine (hμ.eLpNorm_le_div_sqrt hC h.measurable hm i i).trans (ENNReal.ofReal_le_ofReal
      (div_le_self (by positivity) ?_))
    have : Nonempty n := ⟨i⟩
    exact Real.one_le_sqrt.2 (by exact_mod_cast Fintype.card_pos)
  cases k with
  | zero =>
    exact ⟨(|μ (2 * p)| + 1) * √|C|, by positivity, fun n _ _ Ω _ H P h hC hμ i ↦ by
      simpa using hB (2 * p) hp2 n Ω H P h hC hμ i⟩
  | succ k =>
    choose! r hr0 hr using fun q (hq : q ≤ k + 1) ↦ hk q hq (2 * p) hp2
    choose! e he0 he using fun q (hq : q ≤ k + 1) ↦ (hk q hq).excursion hp2
    have hnn : ∀ x ∈ antidiagonal k, 0 ≤ r x.1 * e x.2 := fun x hx ↦ by
      have := mem_antidiagonal.1 hx
      exact mul_nonneg (hr0 _ (by lia)) (he0 _ (by lia))
    have hr1 := hr0 (k + 1) le_rfl
    refine ⟨r (k + 1) * ((|μ (2 * (2 * p))| + 1) * √|C|) + ∑ x ∈ antidiagonal k, r x.1 * e x.2,
      add_nonneg (by positivity) (sum_nonneg hnn), fun n _ _ Ω _ H P h hC hμ i ↦ ?_⟩
    have h1p : 1 ≤ ((2 * p : ℕ) : ℝ≥0∞) := by exact_mod_cast (by lia : 1 ≤ 2 * p)
    simp only [Matrix.pow_add_two_apply_self]
    refine eLpNorm_add_le_ofReal h1p (by positivity) (sum_nonneg hnn)
      (eLpNorm_mul_le_ofReal hp hr1 (eLpNorm_pow_apply_le h (hr _ le_rfl n Ω H P h hC hμ i) i)
        (hB _ (by lia) n Ω H P h hC hμ i))
      (eLpNorm_sum_le_ofReal h1p hnn fun x hx ↦ ?_)
    have := mem_antidiagonal.1 hx
    exact eLpNorm_mul_le_ofReal hp (hr0 _ (by lia))
      (eLpNorm_pow_apply_le h (hr _ (by lia) n Ω H P h hC hμ i) i)
      (he _ (by lia) n Ω H P h hC hμ i)

/-- The rows of every power are bounded. -/
@[blueprint "lem:row-bounded"
  (title := /-- Induction for the rows of the powers -/)
  (statement := /-- For all $C$, $(\mu_m)$ and $k$ the rows of $H^k$ are bounded in the sense of \cref{def:row-bounded}. -/)
  (proof := /-- Induction on $k$. For $k=0$ the norm is one. For $k+1$ apply \cref{lem:row-power-decomposition}. The diagonal entry is bounded by \cref{lem:power-diagonal-bound}. In the sum, the factors are bounded in $L^{4p}$ by \cref{lem:power-entry-row,lem:excursion-open}, and \cref{lem:lp-mul-bound} bounds the products. -/)
  (latexEnv := "lemma")]
private theorem rowBounded (C : ℝ) (μ : ℕ → ℝ) (k : ℕ) : RowBounded.{u, v} C μ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro p hp
  have hp2 : 2 * p ≠ 0 := by lia
  have h1p : 1 ≤ ((2 * p : ℕ) : ℝ≥0∞) := by exact_mod_cast (by lia : 1 ≤ 2 * p)
  cases k with
  | zero =>
    refine ⟨1, zero_le_one, fun n _ _ Ω _ H P h _ _ i ↦ ?_⟩
    have := h.isProbabilityMeasure
    have h0 (ω : Ω) : √(∑ b, ‖(H ω ^ 0) i b‖ ^ 2) = 1 := by
      rw [sum_eq_single i (fun b _ hb ↦ by simp [Matrix.one_apply_ne hb.symm]) (by simp)]
      simp
    simp_rw [h0]
    exact eLpNorm_const_le_ofReal (by simp [hp]) (by simp)
  | succ k =>
    have hk : ∀ q ≤ k, RowBounded.{u, v} C μ q := fun q hq ↦ ih q (by lia)
    obtain ⟨D, hD0, hD⟩ := RowBounded.diagonal hk hp
    choose! r hr0 hr using fun q (hq : q ≤ k) ↦ hk q hq (2 * p) hp2
    choose! l hl0 hl using fun q (hq : q ≤ k) ↦ (hk q hq).linear hp2
    have hnn : ∀ x ∈ antidiagonal k, 0 ≤ r x.1 * l x.2 := fun x hx ↦ by
      have := mem_antidiagonal.1 hx
      exact mul_nonneg (hr0 _ (by lia)) (hl0 _ (by lia))
    refine ⟨D + ∑ x ∈ antidiagonal k, r x.1 * l x.2, add_nonneg hD0 (sum_nonneg hnn),
      fun n _ _ Ω _ H P h hC hμ i ↦ ?_⟩
    have hm : Measurable fun ω ↦ √(∑ b, ‖(H ω ^ (k + 1)) i b‖ ^ 2) :=
      (measurable_sum _ fun b _ ↦ (h.measurable_pow_apply _ i b).norm.pow_const 2).sqrt
    have h1 := eLpNorm_add_le_ofReal h1p hD0 (sum_nonneg hnn)
      ((eLpNorm_norm (hf := (h.measurable_pow_apply (k + 1) i i).aestronglyMeasurable)).trans_le
        (hD n Ω H P h hC hμ i))
      (eLpNorm_sum_le_ofReal h1p hnn fun x hx ↦ by
        have hx' := mem_antidiagonal.1 hx
        exact eLpNorm_mul_le_ofReal hp (hr0 x.1 (by lia))
          ((eLpNorm_norm (hf := (h.measurable_pow_apply x.1 i i).aestronglyMeasurable)).trans_le
            (eLpNorm_pow_apply_le h (hr _ (by lia) n Ω H P h hC hμ i) i))
          (hl _ (by lia) n Ω H P h hC hμ i))
    refine (eLpNorm_mono_real hm.aestronglyMeasurable fun ω ↦ ?_).trans h1
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (H ω).sqrt_sum_norm_sq_pow_succ_le i k

/-- **Rows of powers are bounded.** For fixed `k` and `r` the `Lʳ` norm of the Euclidean norm of a
row of `H ^ k` is bounded by a constant that depends on `k`, `r`, the flatness constant and the
moment bounds only. In particular all entries of `H ^ k` are bounded in every `Lʳ`. -/
@[blueprint "thm:row-power-bound"
  (title := /-- Rows of powers are bounded -/)
  (statement := /-- For all $C\in\mathbb R$, $\mu\colon\mathbb N\to\mathbb R$, $k\in\mathbb N$ and $r\in[0,\infty)$ there is $K\ge0$ such that the following holds for every $N$. Let $H$ be an $N\times N$ matrix of Wigner type, \cref{def:wigner-type}, whose variance matrix is flat with constant $C$, \cref{def:flat}, and which has relative moment bounds $\mu$, \cref{def:relative-moment-bounds}. Then $\bigl\|\bigl(\sum_b|(H^k)_{ib}|^2\bigr)^{1/2}\bigr\|_r\le K$ for every $i$. -/)
  (proof := /-- This is \cref{lem:row-bounded}, with an even exponent that is at least $r$. -/)
  (latexEnv := "theorem")]
theorem exists_eLpNorm_row_pow_le (C : ℝ) (μ : ℕ → ℝ) (k : ℕ) (r : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : Type u) [Fintype n] [DecidableEq n] (Ω : Type v)
      [MeasurableSpace Ω] (H : Ω → Matrix n n ℂ) (P : Measure Ω), IsWignerType H P →
      IsFlat (varianceMatrix H P) C → HasRelativeMomentBounds H P μ → ∀ i,
      eLpNorm (fun ω ↦ √(∑ b, ‖(H ω ^ k) i b‖ ^ 2)) r P ≤ ENNReal.ofReal K := by
  obtain ⟨p, hp⟩ := exists_nat_ge r
  obtain ⟨K, hK0, hK⟩ := rowBounded.{u, v} C μ k (p + 1) p.succ_ne_zero
  refine ⟨K, hK0, fun n _ _ Ω _ H P h hC hμ i ↦ ?_⟩
  have := h.isProbabilityMeasure
  refine (eLpNorm_le_eLpNorm_of_exponent_le ?_).trans (hK n Ω H P h hC hμ i)
  have : r ≤ (2 * (p + 1) : ℕ) := hp.trans (by exact_mod_cast (by lia : p ≤ 2 * (p + 1)))
  exact_mod_cast this

/-- The entries of `H ^ k` are bounded in every `Lʳ`. -/
@[blueprint "cor:power-entry-bound"
  (title := /-- Entries of powers are bounded -/)
  (statement := /-- For all $C$, $\mu$, $k$ and $r\in[0,\infty)$ there is $K\ge0$ with $\|(H^k)_{ij}\|_r\le K$ for all $N,i,j$ and every $N\times N$ matrix $H$ as in \cref{thm:row-power-bound}. -/)
  (proof := /-- \cref{thm:row-power-bound} and \cref{lem:power-entry-row}. -/)
  (latexEnv := "corollary")]
theorem exists_eLpNorm_pow_apply_le (C : ℝ) (μ : ℕ → ℝ) (k : ℕ) (r : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : Type u) [Fintype n] [DecidableEq n] (Ω : Type v)
      [MeasurableSpace Ω] (H : Ω → Matrix n n ℂ) (P : Measure Ω), IsWignerType H P →
      IsFlat (varianceMatrix H P) C → HasRelativeMomentBounds H P μ → ∀ i j,
      eLpNorm (fun ω ↦ (H ω ^ k) i j) r P ≤ ENNReal.ofReal K := by
  obtain ⟨K, hK0, hK⟩ := exists_eLpNorm_row_pow_le.{u, v} C μ k r
  exact ⟨K, hK0, fun n _ _ Ω _ H P h hC hμ i j ↦
    eLpNorm_pow_apply_le h (hK n Ω H P h hC hμ i) j⟩

/-- A walk that leaves `i`, never returns and ends at a given index has weight of order
`N ^ (-1 / 2)`. -/
@[blueprint "prop:excursion-open-entry"
  (title := /-- Walks that leave an index and do not return -/)
  (statement := /-- For all $C$, $\mu$, $q$ and every integer $p\ge1$ there is $K\ge0$ such that $\bigl\|\sum_ch_{ic}((H^{[i]})^q)_{cb}\bigr\|_{2p}\le KN^{-1/2}$ for all $N,i,b$ and every $N\times N$ matrix $H$ of Wigner type, \cref{def:wigner-type}, whose variance matrix is flat with constant $C$, \cref{def:flat}, and which has relative moment bounds $\mu$, \cref{def:relative-moment-bounds}, with $H^{[i]}$ from \cref{def:erase-index}. -/)
  (proof := /-- \cref{lem:excursion-open-entry}, whose assumption holds by \cref{lem:row-bounded}. -/)
  (latexEnv := "proposition")]
theorem exists_eLpNorm_open_excursion_le (C : ℝ) (μ : ℕ → ℝ) (q : ℕ) (hp : p ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : Type u) [Fintype n] [DecidableEq n] (Ω : Type v)
      [MeasurableSpace Ω] (H : Ω → Matrix n n ℂ) (P : Measure Ω), IsWignerType H P →
      IsFlat (varianceMatrix H P) C → HasRelativeMomentBounds H P μ → ∀ i b,
      eLpNorm (fun ω ↦ ∑ c, H ω i c * ((H ω).eraseIndex i ^ q) c b) ↑(2 * p) P ≤
        ENNReal.ofReal (K / √(Fintype.card n)) :=
  (rowBounded C μ q).linear_apply hp

/-- **Concentration of one excursion.** The total weight of the walks that leave `i`, make `q` steps
without visiting `i`, and return is close to its partial expectation given the matrix without the
index `i`. -/
@[blueprint "prop:excursion-concentration"
  (title := /-- Concentration of one excursion -/)
  (statement := /-- For all $C$, $\mu$, $q$ and every integer $p\ge1$ there is $K\ge0$ such that $\bigl\|\sum_{c,d}h_{ic}B_{cd}h_{di}-\sum_cs_{ic}B_{cc}\bigr\|_{2p}\le KN^{-1/2}$ for all $N,i$ and every $N\times N$ matrix $H$ of Wigner type, \cref{def:wigner-type}, whose variance matrix $s$ is flat with constant $C$, \cref{def:flat}, and which has relative moment bounds $\mu$, \cref{def:relative-moment-bounds}, with $B=((H^{[i]})^q)^{[i]}$ in the notation of \cref{def:erase-index}. -/)
  (proof := /-- \cref{lem:excursion-concentration}, whose assumption holds by \cref{lem:row-bounded}. -/)
  (latexEnv := "proposition")]
theorem exists_eLpNorm_excursion_sub_le (C : ℝ) (μ : ℕ → ℝ) (q : ℕ) (hp : p ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : Type u) [Fintype n] [DecidableEq n] (Ω : Type v)
      [MeasurableSpace Ω] (H : Ω → Matrix n n ℂ) (P : Measure Ω), IsWignerType H P →
      IsFlat (varianceMatrix H P) C → HasRelativeMomentBounds H P μ → ∀ i,
      eLpNorm (fun ω ↦ ∑ c, ∑ d, H ω i c * ((H ω).eraseIndex i ^ q).eraseIndex i c d * H ω d i -
        ∑ c, varianceMatrix H P i c * ((H ω).eraseIndex i ^ q).eraseIndex i c c) ↑(2 * p) P ≤
        ENNReal.ofReal (K / √(Fintype.card n)) :=
  (rowBounded C μ q).quadratic hp

end RandomMatrix

end

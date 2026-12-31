/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.QVE.BulkPoint
public import ProbLib.QVE.Finite
public import ProbLib.QVE.Measure
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType

import Architect
import ProbLib.Probability.Kernel.MatrixReversible
import ProbLib.QVE.Regularity.Bulk
import ProbLib.RandomMatrix.LocalLaw.ErrorBounds
import ProbLib.RandomMatrix.LocalLaw.LinearStability
import ProbLib.RandomMatrix.LocalLaw.SelfConsistent
import ProbLib.RandomMatrix.Model.Independence

/-!
# The local law in the bulk

Let `H` be a Wigner-type matrix of dimension `N` with relative moment bounds and a flat,
uniformly primitive variance matrix. Let `m` solve its quadratic vector equation. For each fixed
`z` with `Re z` in the bulk, and with `N ^ (-1 + γ) ≤ Im z`, the Green function `G` of `H` satisfies

* `|G k l - m k * δ k l| ≤ N ^ ε * (N * Im z) ^ (-1 / 2)`,
* `|N⁻¹ ∑ k, w k * (G k k - m k)| ≤ N ^ ε * (N * Im z)⁻¹` for bounded weights `w`

with overwhelming probability. There is no upper bound for `Im z`.

The bulk is defined by `QVE.IsBulkPoint`: the average of `Im m` on the vertical line through `z` is
at least a constant `r > 0` for arbitrarily small heights. By `QVE.IsBulkPoint.of_smul_volume_le` it
suffices that the density of states is at least `2 r` on a nondegenerate interval containing `Re z`.
If the variances are not bounded below by `p / N`, but only the entries of a power of the variance
matrix are, then `Re z` must also be away from `0`.

The laws for families are corollaries of the theorems of
`ProbLib.RandomMatrix.LocalLaw.LinearStability`, which assume linear stability of the equation
instead of primitivity and a bulk condition.

There is also a version for deformed matrices `H - diag a` with a deterministic real vector `a`. For
`a ≠ 0` and a variance matrix that is not bounded below by `p / N`, a point away from `0` can be a
singularity of `m`, and the boundedness of `m` is an assumption.

## Main statements

* `RandomMatrix.exists_forall_localLaw_of_isBulkPoint` gives a common threshold for
  each choice of matrix, parameter and weights. For Corollary 1.8 take `L = 1` and use
  `QVE.IsBulkPoint.of_smul_volume_le`. For a simultaneous event see
  `RandomMatrix.exists_forall_localLaw_uniform`.
* `RandomMatrix.stochDominated_norm_greenFunction_sub_solution_of_bulk`,
  `RandomMatrix.stochDominated_norm_average_sub_solution_of_bulk`: the local law for families.
* `RandomMatrix.exists_forall_localLaw_sub_diagonal`: the local law for one matrix `H - diag a`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017], Corollary 1.8

## Tags

random matrix, local law, Green function, Wigner-type matrix, bulk
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open QVE (IsLinearlyStable exists_forall_isLinearlyStable_of_le_average
  exists_forall_isLinearlyStable_of_isBulkPoint)
open scoped Topology

namespace RandomMatrix

universe u v

section Family

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {z : ι → ℂ}
  {C γ p r δ : ℝ} {L : ℕ} {μ : ℕ → ℝ}

variable (hH : ∀ i, IsPrimitiveWignerType (H i) (P i) C p L μ) (hγ : 0 < γ) (hr : 0 < r)
  (hδ : 0 < δ) (hbulk : ∀ i, QVE.IsBulkPoint (varianceMatrix (H i) (P i)) r δ L (z i).re)
  (hz : ∀ i, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ (z i).im)

include hH hr hδ hbulk hz in
/-- In the bulk the equation is linearly stable on the vertical line from `z` up to height `1`. -/
@[blueprint "lem:bulk-vertical-stability"
  (title := /-- Stability above the bulk -/)
  (statement := /-- Under \cref{def:primitive-wigner-type,def:qve-bulk-point} with $r,\delta>0$ and $\operatorname{Im}z\ge N^{-1+\gamma}$, the unshifted equation is uniformly linearly stable from $z$ up to height one. -/)
  (proof := /-- Apply \cref{prop:bulk-stability-matrix} at each height. -/)
  (latexEnv := "lemma")]
private theorem exists_isLinearlyStable : ∃ Φ lam K : ℝ, 0 < lam ∧ 0 ≤ K ∧
    ∀ i, ∀ x : ℂ, x.re = (z i).re → (z i).im ≤ x.im → x.im ≤ 1 →
      IsLinearlyStable (varianceMatrix (H i) (P i)) 0 Φ lam K x := by
  obtain ⟨Φ, R, lam, K, hlam, hK, hst⟩ :=
    exists_forall_isLinearlyStable_of_isBulkPoint.{u} C p L hr hδ
  refine ⟨Φ, lam, K, hlam, hK, fun i x hx h1 h2 ↦ ?_⟩
  have hN : 0 < Fintype.card (n i) := Fintype.card_pos_iff.2 ((hbulk i).nonempty hr)
  have h := hst (z := x) (varianceMatrix_nonneg _ _) (hH i).isUniformlyPrimitive (hH i).isFlat
    (hH i).isWignerType.varianceMatrix_comm ((inv_sqrt_mul_le hN (hz i)).1.trans_le h1) h2
    (hx ▸ hbulk i)
  exact h.2

include hH hγ hr hδ hbulk hz in
/-- **Entrywise local law in the bulk.** Consider Wigner-type matrices of dimension `N` with flat
and uniformly primitive variance matrices and uniform relative moment bounds, and spectral
parameters with `N ^ (-1 + γ) ≤ Im z` and `Re z` in the bulk. Then
`|G k l - m k * δ k l| ≺ (N * Im z) ^ (-1 / 2)`, uniformly in everything but the constants `C`, `p`,
`L`, `r`, `δ`, `γ` and the moment bounds. -/
@[blueprint "thm:local-law-bulk-entrywise"
  (title := /-- Entrywise local law in the bulk -/)
  (statement := /-- Let $r,\delta,\gamma>0$. Consider a family of random matrices $H$ of dimension $N$ that satisfy \cref{def:primitive-wigner-type} with the same constants $C,p,L,\mu$, and spectral parameters with $\operatorname{Im}z\ge N^{-1+\gamma}$ such that $\operatorname{Re}z$ is in the bulk with constants $r,\delta,L$ for the variance matrix, \cref{def:qve-bulk-point}. Let $m$ be the solution of \cref{def:qve-the-solution} for the variance matrix. Then $|G_{kl}(z)-m_k(z)\delta_{kl}|\prec(N\operatorname{Im}z)^{-1/2}$ for all $k,l$, in the sense of \cref{def:stoch-dominated}. -/)
  (proof := /-- Use \cref{lem:bulk-energy-bound,lem:bulk-vertical-stability} in \cref{thm:local-law-linear-stable-entrywise}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_norm_greenFunction_sub_solution_of_bulk (k l : ∀ i, n i) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖(greenFunction (H i ω) (z i) -
        diagonal (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i))) (k i) (l i)‖)
      fun i _ ↦ (√(Fintype.card (n i) * (z i).im))⁻¹ := by
  have hne (i : ι) := (hbulk i).nonempty hr
  obtain ⟨Φ, lam, K, hlam, hK, hst⟩ := exists_isLinearlyStable hH hr hδ hbulk hz
  exact stochDominated_norm_greenFunction_sub_solution_of_isLinearlyStable
    (fun i ↦ (hH i).isWignerType) (fun i ↦ (hH i).isFlat) (fun i ↦ (hH i).moments)
    (fun i ω ↦ eq_sub_diagonal_zero (H i ω)) (a₀ := 0) (by simp) hγ hz
    (fun i ↦ (hbulk i).abs_le hr (varianceMatrix_nonneg _ _) (hH i).isFlat.sum_le) hlam hK hst k l

include hH hγ hr hδ hbulk hz in
/-- **Averaged local law in the bulk.** In the situation of
`stochDominated_norm_greenFunction_sub_solution_of_bulk`, averages of `G k k - m k` with bounded
weights are stochastically dominated by `(N * Im z)⁻¹`. -/
@[blueprint "thm:local-law-bulk-averaged"
  (title := /-- Averaged local law in the bulk -/)
  (statement := /-- Let $r,\delta,\gamma>0$. Consider a family of random matrices $H$ of dimension $N$ that satisfy \cref{def:primitive-wigner-type} with the same constants $C,p,L,\mu$, and spectral parameters with $\operatorname{Im}z\ge N^{-1+\gamma}$ such that $\operatorname{Re}z$ is in the bulk with constants $r,\delta,L$ for the variance matrix, \cref{def:qve-bulk-point}. Let $m$ be the solution of \cref{def:qve-the-solution} for the variance matrix, and let $w$ be deterministic weights with $|w_k|\le B$. Then $\bigl|\frac1N\sum_kw_k(G_{kk}(z)-m_k(z))\bigr|\prec(N\operatorname{Im}z)^{-1}$, \cref{def:stoch-dominated}. -/)
  (proof := /-- Use \cref{lem:bulk-energy-bound,lem:bulk-vertical-stability} in \cref{thm:local-law-linear-stable-averaged}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_norm_average_sub_solution_of_bulk {w : ∀ i, n i → ℂ} {B : ℝ}
    (hw : ∀ i k, ‖w i k‖ ≤ B) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w i k * (greenFunction (H i ω) (z i) k k -
        QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i) k)‖)
      fun i _ ↦ (Fintype.card (n i) * (z i).im)⁻¹ := by
  have hne (i : ι) := (hbulk i).nonempty hr
  obtain ⟨Φ, lam, K, hlam, hK, hst⟩ := exists_isLinearlyStable hH hr hδ hbulk hz
  exact stochDominated_norm_average_sub_solution_of_isLinearlyStable
    (fun i ↦ (hH i).isWignerType) (fun i ↦ (hH i).isFlat) (fun i ↦ (hH i).moments)
    (fun i ω ↦ eq_sub_diagonal_zero (H i ω)) (a₀ := 0) (by simp) hγ hz
    (fun i ↦ (hbulk i).abs_le hr (varianceMatrix_nonneg _ _) (hH i).isFlat.sum_le) hlam hK hst hw

end Family

/-! ### One matrix, with a deterministic shift of the diagonal -/

/-- The conditions of the bulk law with a shift: the average of `Im m` above the point `τ` is at
least `r` for arbitrarily small heights, and `m` is bounded above `τ` unless `L = 1`. -/
@[blueprint "def:shifted-bulk-point"
  (title := /-- Bulk point with a shift -/)
  (statement := /-- At arbitrarily small heights above $\tau$, the average of $\operatorname{Im}m$ is at least $r$. Unless $L=1$, require $|m|\le\Lambda$ at every height in $(0,1]$. -/)]
private def IsShiftedBulkPoint {n : Type*} [Fintype n] [MeasurableSpace n]
    [DiscreteMeasurableSpace n] (s : Matrix n n ℝ) (a : n → ℝ) (r Λ : ℝ) (L : ℕ) (τ : ℝ) : Prop :=
  (∃ᶠ η : ℝ in 𝓝[>] 0, r ≤
    (Fintype.card n : ℝ)⁻¹ * ∑ k, (QVE.solution s.toKernel a (τ + η * Complex.I) k).im) ∧
  (L = 1 ∨ ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ k, ‖QVE.solution s.toKernel a (τ + η * Complex.I) k‖ ≤ Λ)

/-- Positive average imaginary part requires at least one index. -/
@[blueprint "lem:shifted-bulk-nonempty"
  (title := /-- Positive dimension -/)
  (statement := /-- A point as in \cref{def:shifted-bulk-point} with $r>0$ requires $N>0$. -/)
  (proof := /-- The empty sum is zero. -/)
  (latexEnv := "lemma")]
private theorem IsShiftedBulkPoint.nonempty {n : Type*} [Fintype n] [MeasurableSpace n]
    [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {a : n → ℝ} {r Λ : ℝ} {L : ℕ} {τ : ℝ}
    (h : IsShiftedBulkPoint s a r Λ L τ) (hr : 0 < r) : Nonempty n := by
  obtain ⟨η, hη⟩ := h.1.exists
  by_contra hn
  rw [not_nonempty_iff] at hn
  simp only [univ_eq_empty, sum_empty, mul_zero] at hη
  linarith

/-- The solution with a shift above a point of the bulk, for heights at most `1`. -/
@[blueprint "lem:shifted-bulk-bounds"
  (title := /-- Bounds above a shifted bulk point -/)
  (statement := /-- For symmetric nonnegative flat, uniformly primitive variances and a bounded shift, \cref{def:shifted-bulk-point} with $r>0$ gives a uniform positive lower bound on the average of $\operatorname{Im}m$ and an upper bound on $|m|$ at heights in $(0,1]$. -/)
  (proof := /-- Use \cref{lem:shifted-bulk-nonempty,lem:qve-average-in-support}. Apply \cref{thm:qve-bulk-primitive}, where for $L\ne1$ the $L^2$ bound follows from the bound $\Lambda$. -/)
  (latexEnv := "lemma")]
private theorem exists_forall_isShiftedBulkPoint_bounds (C p a₀ Λ : ℝ) (L : ℕ) {r : ℝ}
    (hr : 0 < r) :
    ∃ r₁ Φ : ℝ, 0 < r₁ ∧ ∀ {n : Type u} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {a : n → ℝ} {τ : ℝ},
      (∀ i j, 0 ≤ s i j) → s.IsUniformlyPrimitive p L → IsFlat s C → (∀ i j, s i j = s j i) →
      (∀ k, |a k| ≤ a₀) → IsShiftedBulkPoint s a r Λ L τ → ∀ η ∈ Set.Ioc (0 : ℝ) 1,
      r₁ ≤ ∫ y, (QVE.solution s.toKernel a (τ + η * Complex.I) y).im ∂uniformOn Set.univ ∧
        ∀ x, ‖QVE.solution s.toKernel a (τ + η * Complex.I) x‖ ≤ Φ := by
  obtain ⟨r₁, Φ, hr₁, h⟩ := QVE.exists_forall_le_integral_im_of_primitive.{u} C.toNNReal a₀
    |Λ| (ENNReal.ofReal p) L (a₀ + 2 * √C) hr one_pos
  refine ⟨r₁, Φ, hr₁, fun {n _ _ _ _ s a τ} hs hp hC hsymm ha hb ↦ ?_⟩
  have := hb.nonempty hr
  have hτ := QVE.abs_le_add_two_mul_sqrt_of_frequently_le_average_im hs hC.sum_le ha hr hb.1
  have h1 := h (a := a) (τ := τ) (QVE.isProfile_card_mul_of_le_div_card hs hC hsymm)
  simp only [QVE.profileKernel_uniformOn] at h1
  refine h1 ((Matrix.isUniformlyPrimitive_toKernel_iff hs).2 hp) .of_discrete ha
    hτ (hb.2.imp_right fun hbound η hη ↦ ENNReal.toReal_le_of_le_ofReal (abs_nonneg Λ) ?_)
    (by simpa [integral_uniformOn_univ] using hb.1)
  refine (eLpNorm_le_of_ae_bound (C := |Λ|) .of_discrete (.of_forall fun k ↦
    (hbound η hη k).trans (le_abs_self Λ))).trans ?_
  simp

section Shift

variable {ι : Type*} {Ω : ι → Type v} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] {H A : ∀ i, Ω i → Matrix (n i) (n i) ℂ}
  {a : ∀ i, n i → ℝ} {z : ι → ℂ} {C a₀ Λ γ p r : ℝ} {L : ℕ} {μ : ℕ → ℝ}

variable (hH : ∀ i, IsPrimitiveWignerType (H i) (P i) C p L μ)
  (hA : ∀ i ω, A i ω = H i ω - diagonal fun k ↦ (a i k : ℂ))
  (ha : ∀ i k, |a i k| ≤ a₀) (hγ : 0 < γ) (hr : 0 < r)
  (hz : ∀ i, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ (z i).im)

include hH ha hr hz in
/-- With a shift the equation is linearly stable on the vertical line from `z` up to height `1`. -/
@[blueprint "lem:shifted-bulk-stability"
  (title := /-- Stability with a shift -/)
  (statement := /-- For \cref{def:primitive-wigner-type} with bounded shift and \cref{def:shifted-bulk-point} with $r>0$, the equation is uniformly linearly stable on the vertical segment from height $\operatorname{Im}z\ge N^{-1+\gamma}$ to height one. -/)
  (proof := /-- Apply \cref{prop:stability-matrix} with \cref{lem:shifted-bulk-bounds}. -/)
  (latexEnv := "lemma")]
private theorem exists_isLinearlyStable_of_shift
    (hb : ∀ i, IsShiftedBulkPoint (varianceMatrix (H i) (P i)) (a i) r Λ L (z i).re) :
    ∃ Φ lam K : ℝ, 0 < lam ∧ 0 ≤ K ∧
    ∀ i, ∀ x : ℂ, x.re = (z i).re → (z i).im ≤ x.im → x.im ≤ 1 →
      IsLinearlyStable (varianceMatrix (H i) (P i)) (a i) Φ lam K x := by
  obtain ⟨r₁, Φ, hr₁, hbd⟩ := exists_forall_isShiftedBulkPoint_bounds.{u} C p a₀ Λ L hr
  obtain ⟨lam, K, hlam, hK, hst⟩ := exists_forall_isLinearlyStable_of_le_average.{u} C p a₀ Φ L hr₁
  refine ⟨Φ, lam, K, hlam, hK, fun i x hx h1 h2 ↦ ?_⟩
  have := (hb i).nonempty hr
  have hx0 : 0 < x.im := (inv_sqrt_mul_le Fintype.card_pos (hz i)).1.trans_le h1
  have h0 := varianceMatrix_nonneg (H i) (P i)
  obtain ⟨hv, hΦ⟩ := hbd h0 (hH i).isUniformlyPrimitive (hH i).isFlat
    (hH i).isWignerType.varianceMatrix_comm (ha i) (hb i) x.im ⟨hx0, h2⟩
  rw [← hx, Complex.re_add_im] at hv hΦ
  exact hst h0 (hH i).isUniformlyPrimitive (hH i).isFlat (hH i).isWignerType.varianceMatrix_comm
    (ha i) hx0 hΦ (by simpa [integral_uniformOn_univ] using hv)

include hH hA ha hγ hr hz in
/-- Both laws on one event, for families. -/
@[blueprint "lem:shifted-bulk-event"
  (title := /-- Joint entry and average bounds -/)
  (statement := /-- Under the assumptions of \cref{lem:shifted-bulk-stability} with $\gamma>0$, the entry and weighted average errors are at most $N^\varepsilon/\sqrt{N\eta}$ and $N^\varepsilon/(N\eta)$ with overwhelming probability for $\eta=\operatorname{Im}z$, fixed weights of modulus at most one and $\varepsilon>0$. -/)
  (proof := /-- Use \cref{lem:shifted-bulk-stability,lem:qve-average-in-support} in \cref{thm:local-law-linear-stable-entrywise,thm:local-law-linear-stable-averaged}. Take a union bound over entries by \cref{lem:stoch-dominated-forall-pairs}. -/)
  (latexEnv := "lemma")]
private theorem overwhelminglyLikely_localLawEvent
    (hb : ∀ i, IsShiftedBulkPoint (varianceMatrix (H i) (P i)) (a i) r Λ L (z i).re)
    {w : ∀ i, n i → ℂ} (hw : ∀ i k, ‖w i k‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i))
      fun i ↦ localLawEvent (A i) (QVE.solution (varianceMatrix (H i) (P i)).toKernel (a i) (z i))
        (z i) (w i) ((Fintype.card (n i) : ℝ) ^ ε * (√(Fintype.card (n i) * (z i).im))⁻¹)
        ((Fintype.card (n i) : ℝ) ^ ε * (Fintype.card (n i) * (z i).im)⁻¹) := by
  have hne (i : ι) := (hb i).nonempty hr
  obtain ⟨Φ, lam, K, hlam, hK, hst⟩ := exists_isLinearlyStable_of_shift hH ha hr hz hb
  have hR (i : ι) := QVE.abs_le_add_two_mul_sqrt_of_frequently_le_average_im
    (varianceMatrix_nonneg _ _) (hH i).isFlat.sum_le (ha i) hr (hb i).1
  have h1 := stochDominated_norm_greenFunction_sub_solution_of_isLinearlyStable
    (ι := Σ i, n i × n i) (P := fun q ↦ P q.1) (n := fun q ↦ n q.1) (H := fun q ↦ H q.1)
    (A := fun q ↦ A q.1) (a := fun q ↦ a q.1) (z := fun q ↦ z q.1)
    (fun q ↦ (hH q.1).isWignerType) (fun q ↦ (hH q.1).isFlat) (fun q ↦ (hH q.1).moments)
    (fun q ↦ hA q.1) (fun q ↦ ha q.1) hγ (fun q ↦ hz q.1) (fun q ↦ hR q.1) hlam hK
    (fun q ↦ hst q.1) (fun q ↦ q.2.1) fun q ↦ q.2.2
  have h2 := stochDominated_norm_average_sub_solution_of_isLinearlyStable
    (fun i ↦ (hH i).isWignerType) (fun i ↦ (hH i).isFlat) (fun i ↦ (hH i).moments) hA ha hγ hz
    hR hlam hK hst hw ε hε
  have h3 := StochDominated.forall_le_pairs
    (U := fun i k l ω ↦ ‖(greenFunction (A i ω) (z i) -
      diagonal (QVE.solution (varianceMatrix (H i) (P i)).toKernel (a i) (z i))) k l‖)
    (V := fun i _ ↦ (√(Fintype.card (n i) * (z i).im))⁻¹) h1 hε
  exact h3.inter h2

end Shift

/-- **Local law in the bulk for one matrix with a deterministic shift of the diagonal.** Let `H` be
a Wigner-type matrix of dimension `N` with a flat and uniformly primitive variance matrix and
relative moment bounds, let `a` be a real vector with `|a k| ≤ a₀`, and let `G` be the Green
function of `H - diag a`. Let `m` solve `-1 / m = z + a + S m`. For the deformed matrix `H + diag b`
take `a = -b`.

Suppose that the average of `Im m` above `Re z` is at least `r > 0` for arbitrarily small heights,
and that `L = 1` or `|m| ≤ Λ` on the vertical line above `Re z` up to height `1`. If all variances
are at least `p / N`, then `L = 1` and `Λ` plays no role. Let `N ^ (-1 + γ) ≤ Im z`. Then with
probability at least `1 - N ^ (-D)` all entries of `G - diag m` are at most
`N ^ ε * (N * Im z) ^ (-1 / 2)`, and the average of `G - m` with weights `w`, `|w k| ≤ 1`, is at
most `N ^ ε * (N * Im z)⁻¹`. The threshold may depend on the whole sequence of moment bounds. -/
@[blueprint "thm:local-law-bulk-shift"
  (title := /-- Local law in the bulk for deformed Wigner-type matrices -/)
  (statement := /-- For all $C,p,a_0,\Lambda\in\mathbb R$, $L\in\mathbb N$, $r,\gamma,\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, and let $a$ be a real vector with $|a_k|\le a_0$. Let $G$ be the Green function of $H-\operatorname{diag}a$ and $m$ the solution of \cref{def:qve-the-solution} for the variance matrix and the shift $a$. Let $\tau=\operatorname{Re}z$, and suppose that $\frac1N\sum_k\operatorname{Im}m_k(\tau+i\eta)\ge r$ for arbitrarily small $\eta>0$, and that $L=1$ or $|m_k(\tau+i\eta)|\le\Lambda$ for all $k$ and $0<\eta\le1$. Let $\operatorname{Im}z\ge N^{-1+\gamma}$ and $|w_k|\le1$. Then, with probability at least $1-N^{-D}$, $|G_{kl}(z)-m_k(z)\delta_{kl}|\le N^\varepsilon(N\operatorname{Im}z)^{-1/2}$ for all $k,l$, and $\bigl|\frac1N\sum_kw_k(G_{kk}(z)-m_k(z))\bigr|\le N^\varepsilon(N\operatorname{Im}z)^{-1}$. -/)
  (proof := /-- Apply \cref{lem:shifted-bulk-event} to the family of all admissible data using \cref{def:primitive-wigner-type-bundled}. -/)
  (latexEnv := "theorem")]
theorem exists_forall_localLaw_sub_diagonal (C p a₀ Λ : ℝ) (L : ℕ) {r γ ε D : ℝ}
    (hr : 0 < r) (hγ : 0 < γ) (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ}
      {a : n → ℝ}, IsPrimitiveWignerType H P C p L μ → (∀ k, |a k| ≤ a₀) → N₀ ≤ Fintype.card n →
      ∀ {z : ℂ},
      (∃ᶠ η : ℝ in 𝓝[>] 0, r ≤ (Fintype.card n : ℝ)⁻¹ *
        ∑ k, (QVE.solution (varianceMatrix H P).toKernel a (z.re + η * Complex.I) k).im) →
      (L = 1 ∨ ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ k,
        ‖QVE.solution (varianceMatrix H P).toKernel a (z.re + η * Complex.I) k‖ ≤ Λ) →
      (Fintype.card n : ℝ) ^ (-1 + γ) ≤ z.im → ∀ {w : n → ℂ}, (∀ k, ‖w k‖ ≤ 1) →
      P {ω | (∀ k l, ‖(greenFunction (H ω - diagonal fun k ↦ (a k : ℂ)) z -
            diagonal (QVE.solution (varianceMatrix H P).toKernel a z)) k l‖ ≤
          (Fintype.card n : ℝ) ^ ε * (√(Fintype.card n * z.im))⁻¹) ∧
        ‖(Fintype.card n : ℂ)⁻¹ * ∑ k, w k * (greenFunction (H ω - diagonal fun k ↦ (a k : ℂ))
            z k k - QVE.solution (varianceMatrix H P).toKernel a z k)‖ ≤
          (Fintype.card n : ℝ) ^ ε * (Fintype.card n * z.im)⁻¹}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  let I := Σ d : PrimitiveWignerIndex.{u, v} C p L μ, {x : (d.n → ℝ) × ℂ × (d.n → ℂ) //
      (∀ k, |x.1 k| ≤ a₀) ∧
        IsShiftedBulkPoint (varianceMatrix d.H d.P) x.1 r Λ L x.2.1.re ∧
        (Fintype.card d.n : ℝ) ^ (-1 + γ) ≤ x.2.1.im ∧ ∀ k, ‖x.2.2 k‖ ≤ 1}
  have data := fun i : I ↦ i.2.property
  simp only [forall_and] at data
  obtain ⟨hshift, hbulk, hheight, hweight⟩ := data
  obtain ⟨N₀, h⟩ := overwhelminglyLikely_localLawEvent
    (ι := I)
    (Ω := fun i ↦ i.1.Ω) (P := fun i ↦ i.1.P) (n := fun i ↦ i.1.n) (H := fun i ↦ i.1.H)
    (a := fun i ↦ i.2.val.1) (z := fun i ↦ let (_, z, _) := i.2.val; z)
    (fun i ↦ i.1.prop) (fun i ω ↦ rfl) hshift hγ hr hheight hbulk
    (w := fun i ↦ let (_, _, w) := i.2.val; w) hweight hε D hD
  exact ⟨N₀, fun {n Ω _ _ _ _ _ P H a} hH ha hN {z} hfr hΛ hz {w} hw ↦
    h ⟨⟨n, Ω, P, H, hH⟩, (a, z, w), ha, ⟨hfr, hΛ⟩, hz, hw⟩ hN⟩

/-! ### One matrix without shift -/

/-- **Local law in the bulk for one matrix, primitive variance matrices.** Let `H` be a Wigner-type
matrix of dimension `N` with a flat and uniformly primitive variance matrix and relative moment
bounds. Let `Re z` be in the bulk and `N ^ (-1 + γ) ≤ Im z`. Then with probability at least
`1 - N ^ (-D)` all entries of `G - diag m` are at most `N ^ ε * (N * Im z) ^ (-1 / 2)`, and the
average of `G - m` with weights `w`, `|w k| ≤ 1`, is at most `N ^ ε * (N * Im z)⁻¹`. The threshold
may depend on the whole sequence of moment bounds. -/
@[blueprint "thm:local-law-bulk-primitive"
  (title := /-- Local law in the bulk, primitive variance matrices -/)
  (statement := /-- For all $C,p\in\mathbb R$, $L\in\mathbb N$, $r,\delta,\gamma,\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, and let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$. Let $\operatorname{Re}z$ be in the bulk with constants $r,\delta,L$ for the variance matrix, \cref{def:qve-bulk-point}, and let $\operatorname{Im}z\ge N^{-1+\gamma}$ and $|w_k|\le1$. Then, with probability at least $1-N^{-D}$, $|G_{kl}(z)-m_k(z)\delta_{kl}|\le N^\varepsilon(N\operatorname{Im}z)^{-1/2}$ for all $k,l$, and $\bigl|\frac1N\sum_kw_k(G_{kk}(z)-m_k(z))\bigr|\le N^\varepsilon(N\operatorname{Im}z)^{-1}$. -/)
  (proof := /-- This is \cref{thm:local-law-bulk-shift} for the shift $0$. By \cref{prop:qve-bulk-point-bounds} the solution is bounded above $\operatorname{Re}z$. -/)
  (latexEnv := "theorem")]
theorem exists_forall_localLaw_of_isBulkPoint (C p : ℝ) (L : ℕ) {r δ γ ε D : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hγ : 0 < γ) (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ},
      IsPrimitiveWignerType H P C p L μ → N₀ ≤ Fintype.card n →
      ∀ {z : ℂ}, QVE.IsBulkPoint (varianceMatrix H P) r δ L z.re →
      (Fintype.card n : ℝ) ^ (-1 + γ) ≤ z.im → ∀ {w : n → ℂ}, (∀ k, ‖w k‖ ≤ 1) →
      P {ω | (∀ k l, ‖(greenFunction (H ω) z -
            diagonal (QVE.solution (varianceMatrix H P).toKernel 0 z)) k l‖ ≤
          (Fintype.card n : ℝ) ^ ε * (√(Fintype.card n * z.im))⁻¹) ∧
        ‖(Fintype.card n : ℂ)⁻¹ * ∑ k, w k * (greenFunction (H ω) z k k -
            QVE.solution (varianceMatrix H P).toKernel 0 z k)‖ ≤
          (Fintype.card n : ℝ) ^ ε * (Fintype.card n * z.im)⁻¹}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨_, Φ, _, hbd⟩ := QVE.exists_forall_isBulkPoint_bounds.{u} C p L hr hδ one_pos
  obtain ⟨N₀, h⟩ := exists_forall_localLaw_sub_diagonal.{u, v} C p 0 Φ L hr hγ hε hD μ
  refine ⟨N₀, fun {n Ω _ _ _ _ _ P H} hH hN {z} hb hz {w} hw ↦ ?_⟩
  have h0 := varianceMatrix_nonneg H P
  simpa using h (a := 0) hH (by simp) hN
    hb.frequently_le (.inr fun η hη ↦ (hbd (z := z.re + η * Complex.I) h0 hH.isUniformlyPrimitive
      hH.isFlat hH.isWignerType.varianceMatrix_comm (by simpa using hη.1) (by simpa using hη.2)
      (by simpa using hb)).2.1.norm_le) hz hw

end RandomMatrix

end

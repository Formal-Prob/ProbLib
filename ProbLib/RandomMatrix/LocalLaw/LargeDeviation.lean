/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import ProbLib.LinearAlgebra.Resolvent.Minor
public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.Probability.Concentration.LargeDeviation
import ProbLib.Probability.StochasticDomination.Moment
import ProbLib.RandomMatrix.Model.EraseIndex
import ProbLib.RandomMatrix.Model.Independence
import ProbLib.RandomMatrix.Model.MomentBounds

/-!
# Large deviation bounds for the rows of a Wigner-type matrix

Let `H` be a Wigner-type matrix of dimension `N` with a flat variance matrix and moment bounds, and
let `G^(T)` be the Green function of the minor without the indices in `T`. The rows of `H` with index
in `T` are independent of `G^(T)`. This file bounds the linear and quadratic forms in these rows that
appear in Schur's formula, in the sense of stochastic domination.

The bounds for forms are stated for `A = H - diag a` with a deterministic real vector `a`, and for the
Green functions of the minors of `A`. The vector does not enter the bounds, because `A` and `H` have the same
entries off the diagonal and `G^(T)` vanishes in the rows and columns with index in `T`.

All statements are for a family of matrices, one for each index `i : ι`, together with a choice of
rows `k i`, `l i` and of a removed set `T i`. The bounds are uniform over the family. To obtain
uniformity in the rows, make them part of the index.

## Main statements

* `RandomMatrix.stochDominated_norm_entry`: `|h k l| ≺ N ^ (-1 / 2)`.
* `RandomMatrix.overwhelminglyLikely_forall_norm_entry_le`: the same for all entries at once.
* `RandomMatrix.stochDominated_norm_quadratic_greenMinor_sub`: quadratic forms in one row.
* `RandomMatrix.stochDominated_norm_bilinear_greenMinor`: bilinear forms in two rows.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017]

## Tags

random matrix, large deviation, Green function, stochastic domination
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ComplexConjugate

namespace RandomMatrix

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type*} [∀ i, Fintype (n i)] {H A : ∀ i, Ω i → Matrix (n i) (n i) ℂ}
  {a : ∀ i, n i → ℝ} {C : ℝ} {μ : ℕ → ℝ}

/-- The entries of flat Wigner-type matrices with moment bounds have size `N ^ (-1 / 2)`. -/
@[blueprint "lem:wigner-entry-domination"
  (title := /-- Size of the entries -/)
  (statement := /-- Consider a family of Wigner-type matrices of dimension $N$ with variance matrices that are flat with the same constant, \cref{def:flat}, and with the same relative moment bounds, \cref{def:relative-moment-bounds}. Then $|h_{kl}|\prec N^{-1/2}$, \cref{def:stoch-dominated}, uniformly over the family and over $k,l$. -/)
  (proof := /-- All moments of $\sqrt N\,|h_{kl}|$ are bounded by \cref{lem:flat-moment-norm}. Use \cref{lem:stoch-dominated-of-moments}. -/)
  (latexEnv := "lemma")]
theorem stochDominated_norm_entry (hW : ∀ i, IsWignerType (H i) (P i))
    (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
    (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ) (k l : ∀ i, n i) :
    StochDominated P (fun i ↦ Fintype.card (n i)) (fun i ω ↦ ‖H i ω (k i) (l i)‖)
      fun i _ ↦ (√(Fintype.card (n i)))⁻¹ := by
  refine .of_eLpNorm_le (fun i ↦ by positivity) (Filter.Eventually.frequently ?_)
  filter_upwards [Filter.eventually_ne_atTop 0] with p hp
  refine ⟨(|μ p| + 1) * √C, .of_forall fun i ↦ ?_⟩
  refine ((hμ i).eLpNorm_le_of_isFlat (hC i) (hW i).measurable hp _ _).trans_eq ?_
  rw [Real.sqrt_div' _ (Nat.cast_nonneg _), div_eq_mul_inv, mul_assoc]

/-- With overwhelming probability all entries of flat Wigner-type matrices with moment bounds are at most
`N ^ (-1 / 2 + ε)`. -/
@[blueprint "lem:entries-overwhelming"
  (title := /-- Size of all entries at once -/)
  (statement := /-- For a family of matrices as in \cref{lem:wigner-entry-domination} and $\varepsilon>0$, $|h_{kl}|\le N^\varepsilon N^{-1/2}$ for all $k,l$ with overwhelming probability, \cref{def:overwhelming}. -/)
  (proof := /-- There are $N^2$ entries. Apply \cref{lem:stoch-dominated-forall-pairs} to \cref{lem:wigner-entry-domination}. -/)
  (latexEnv := "lemma")]
theorem overwhelminglyLikely_forall_norm_entry_le (hW : ∀ i, IsWignerType (H i) (P i))
    (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
    (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ) {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | ∀ k l, ‖H i ω k l‖ ≤ (Fintype.card (n i) : ℝ) ^ ε * (√(Fintype.card (n i)))⁻¹} :=
  StochDominated.forall_le_pairs (U := fun i k l ω ↦ ‖H i ω k l‖)
    (V := fun i _ ↦ (√(Fintype.card (n i)))⁻¹)
    (stochDominated_norm_entry (ι := Σ i, n i × n i) (fun q ↦ hW q.1) (fun q ↦ hC q.1)
      (fun q ↦ hμ q.1) (fun q ↦ q.2.1) fun q ↦ q.2.2) hε

omit [∀ i, Fintype (n i)] in
/-- The constants in the moment bounds of the large deviation estimates. -/
private theorem exists_forall_eLpNorm_entry_le (hW : ∀ i, IsWignerType (H i) (P i))
    (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ) (p : ℕ) (hp : p ≠ 0) :
    ∃ C : ℝ, ∀ (i : ι) (k l : n i), eLpNorm (fun ω ↦ H i ω k l) p (P i) ≤
      ENNReal.ofReal (C * √(varianceMatrix (H i) (P i) k l)) :=
  ⟨max (μ p) 1, fun i k l ↦ (hμ i).eLpNorm_le (hW i).measurable hp k l⟩

/-- For a flat variance matrix the weights in the large deviation estimates are at most `C / N`. -/
private theorem sqrt_sum_mul_variance_le {m : Type*} [Fintype m] {s : Matrix m m ℝ}
    (hs : ∀ a b, 0 ≤ s a b) (hC : IsFlat s C) (G : Matrix m m ℂ) (k l : m) :
    √(∑ a, ∑ b, ‖G a b‖ ^ 2 * √(s k a) ^ 2 * √(s b l) ^ 2) ≤
      C * (√(∑ a, ∑ b, ‖G a b‖ ^ 2) / Fintype.card m) := by
  have hC0 : 0 ≤ C / Fintype.card m := (hs k k).trans (hC k k)
  have h : ∑ a, ∑ b, ‖G a b‖ ^ 2 * √(s k a) ^ 2 * √(s b l) ^ 2 ≤
      (C / Fintype.card m) ^ 2 * ∑ a, ∑ b, ‖G a b‖ ^ 2 := by
    simp_rw [mul_sum]
    refine sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ ?_
    rw [Real.sq_sqrt (hs _ _), Real.sq_sqrt (hs _ _), mul_assoc, mul_comm, sq (C / _)]
    gcongr
    exacts [hs _ _, hC _ _, hC _ _]
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC0]
  ring

/-- A double sum that vanishes on `T` in both variables is a sum over the complement. -/
private theorem sum_sum_eq_sum_subtype_notMem {m M : Type*} [Fintype m] [DecidableEq m]
    [AddCommMonoid M] {T : Finset m} {f : m → m → M} (h1 : ∀ a ∈ T, ∀ b, f a b = 0)
    (h2 : ∀ b ∈ T, ∀ a, f a b = 0) :
    ∑ a, ∑ b, f a b = ∑ a : {a // a ∉ T}, ∑ b : {b // b ∉ T}, f a b :=
  (sum_eq_sum_subtype_notMem fun a ha ↦ sum_eq_zero fun b _ ↦ h1 a ha b).trans
    (sum_congr rfl fun a _ ↦ sum_eq_sum_subtype_notMem fun b hb ↦ h2 b hb a)

variable [∀ i, DecidableEq (n i)]

/-- **Quadratic forms in a row.** If the row `k` is removed, then the quadratic form of the Green
function of the minor in the row `k` is close to its partial expectation. The matrix `A` is `H - diag a`. -/
@[blueprint "prop:row-quadratic-domination"
  (title := /-- Domination of the quadratic forms in a row -/)
  (statement := /-- For a family of matrices as in \cref{lem:wigner-entry-domination}, with variance matrices $s$, deterministic real vectors $a$, $A=H-\operatorname{diag}a$, sets $T$ of indices, $k\in T$ and $z\in\mathbb C$, $\Bigl|\sum_{i,j}A_{ki}G^{(T)}_{ij}A_{jk}-\sum_is_{ki}G^{(T)}_{ii}\Bigr|\prec\frac1N\Bigl(\sum_{i,j}|G^{(T)}_{ij}|^2\Bigr)^{1/2}$ uniformly over the family, where $G^{(T)}$ belongs to $A$. -/)
  (proof := /-- Since $G^{(T)}_{ij}=0$ for $i\in T$ or $j\in T$, we may replace $A$ by $H$ in the form. The row $k$ is independent of $G^{(T)}$ by \cref{prop:wigner-green-minor}. Apply \cref{thm:large-deviation-quadratic} and $s_{ki}\le C/N$. -/)
  (latexEnv := "proposition")]
theorem stochDominated_norm_quadratic_greenMinor_sub (hW : ∀ i, IsWignerType (H i) (P i))
    (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
    (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ)
    (hA : ∀ i ω, A i ω = H i ω - diagonal fun k ↦ (a i k : ℂ)) {k : ∀ i, n i}
    {T : ∀ i, Finset (n i)} (hk : ∀ i, k i ∈ T i) (z : ι → ℂ) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖∑ a, ∑ b, A i ω (k i) a * greenMinor (A i ω) (T i) (z i) a b * A i ω b (k i) -
        ∑ a, varianceMatrix (H i) (P i) (k i) a * greenMinor (A i ω) (T i) (z i) a a‖)
      fun i ω ↦ √(∑ a, ∑ b, ‖greenMinor (A i ω) (T i) (z i) a b‖ ^ 2) / Fintype.card (n i) := by
  have hs (i) (ω) (a : n i) : H i ω a (k i) = conj (H i ω (k i) a) :=
    ((hW i).isHermitian ω |>.apply a (k i)).symm
  have hvar (i) (a : n i) : ∫ ω, H i ω (k i) a * H i ω a (k i) ∂P i =
      varianceMatrix (H i) (P i) (k i) a := by
    simp_rw [hs, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [integral_complex_ofReal]
    rfl
  have hmom := exists_forall_eLpNorm_entry_le hW hμ
  have key := stochDominated_norm_quadratic_sub (P := P) (fun i ↦ Fintype.card (n i))
    (X := fun i a ω ↦ H i ω (k i) a) (Y := fun i a ω ↦ H i ω a (k i))
    (A := fun i a b ω ↦ greenMinor (A i ω) (T i) (z i) a b)
    (σ := fun i a ↦ √(varianceMatrix (H i) (P i) (k i) a))
    (τ := fun i a ↦ √(varianceMatrix (H i) (P i) a (k i)))
    (fun i ↦ by
      simp_rw [hs]
      exact ((hW i).iIndepFun_row (k i)).comp (fun _ x ↦ (x, conj x)) fun _ ↦ by fun_prop)
    (fun i a ↦ (hW i).integral_eq_zero _ _) (fun i a ↦ (hW i).integral_eq_zero _ _)
    (fun p hp ↦ (hmom p hp).imp fun _ h i a ↦ h i _ _)
    (fun p hp ↦ (hmom p hp).imp fun _ h i a ↦ h i _ _)
    (fun i a b ↦ ((hW i).measurable_greenMinor (hA i) _ _ _ _).aemeasurable)
    fun i ↦ ((hW i).indepFun_greenMinor (hA i) (T i) (z i)).comp
      (φ := fun (x : {p : n i × n i // p.1 ∈ T i ∨ p.2 ∈ T i} → ℂ) a ↦
        (x ⟨(k i, a), .inl (hk i)⟩, x ⟨(a, k i), .inr (hk i)⟩))
      (ψ := fun (G : Matrix (n i) (n i) ℂ) a b ↦ G a b) (by fun_prop) (by fun_prop)
  refine (key.mono (fun i ω ↦ ?_) fun i ω ↦ ?_).trans
    ((StochDominated.refl fun i ω ↦ by positivity).const_mul (c := |C|)
      (fun i ω ↦ by positivity) (abs_nonneg C))
  · refine le_of_eq (congrArg _ ?_)
    rw [sum_sum_mul_greenMinor_eq (hA i ω) (hk i) (hk i)]
    simp_rw [hvar]
    congr 1
    · exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
    · exact sum_congr rfl fun a _ ↦ mul_comm _ _
  · refine (sqrt_sum_mul_variance_le (varianceMatrix_nonneg _ _) (hC i) _ (k i) (k i)).trans ?_
    gcongr
    exact le_abs_self C

/-- **Bilinear forms in two rows.** If the rows `k ≠ l` are removed, then the bilinear form of the
Green function of the minor in the row `k` and the column `l` is small. The matrix `A` is `H - diag a`. -/
@[blueprint "prop:row-bilinear-domination"
  (title := /-- Bilinear forms in two rows -/)
  (statement := /-- For a family of matrices as in \cref{lem:wigner-entry-domination}, deterministic real vectors $a$, $A=H-\operatorname{diag}a$, sets $T$ of indices, $k\ne l$ in $T$ and $z\in\mathbb C$, $\Bigl|\sum_{i,j}A_{ki}G^{(T)}_{ij}A_{jl}\Bigr|\prec\frac1N\Bigl(\sum_{i,j}|G^{(T)}_{ij}|^2\Bigr)^{1/2}$ uniformly over the family, where $G^{(T)}$ belongs to $A$. -/)
  (proof := /-- Since $G^{(T)}_{ij}=0$ for $i\in T$ or $j\in T$, only the entries $h_{ki}$ and $h_{jl}$ with $i,j\notin T$ matter. They are independent, and independent of $G^{(T)}$ by \cref{prop:wigner-green-minor}. Apply \cref{thm:large-deviation-bilinear}. -/)
  (latexEnv := "proposition")]
theorem stochDominated_norm_bilinear_greenMinor (hW : ∀ i, IsWignerType (H i) (P i))
    (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
    (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ)
    (hA : ∀ i ω, A i ω = H i ω - diagonal fun k ↦ (a i k : ℂ)) {k l : ∀ i, n i}
    (hkl : ∀ i, k i ≠ l i)
    {T : ∀ i, Finset (n i)} (hk : ∀ i, k i ∈ T i) (hl : ∀ i, l i ∈ T i) (z : ι → ℂ) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖∑ a, ∑ b, A i ω (k i) a * greenMinor (A i ω) (T i) (z i) a b * A i ω b (l i)‖)
      fun i ω ↦ √(∑ a, ∑ b, ‖greenMinor (A i ω) (T i) (z i) a b‖ ^ 2) / Fintype.card (n i) := by
  have hmom := exists_forall_eLpNorm_entry_le hW hμ
  have key := stochDominated_norm_sum_sum_mul (P := P) (fun i ↦ Fintype.card (n i))
    (κ := fun i ↦ {a // a ∉ T i}) (κ' := fun i ↦ {a // a ∉ T i})
    (X := fun i a ω ↦ H i ω (k i) a) (Y := fun i a ω ↦ H i ω a (l i))
    (A := fun i a b ω ↦ greenMinor (A i ω) (T i) (z i) a b)
    (σ := fun i a ↦ √(varianceMatrix (H i) (P i) (k i) a))
    (τ := fun i a ↦ √(varianceMatrix (H i) (P i) a (l i)))
    (fun i ↦ ((hW i).iIndepFun_row (k i)).precomp Subtype.val_injective)
    (fun i ↦ (hW i).iIndepFun_entries (fun a : {a // a ∉ T i} ↦ (a.val, l i)) fun a b hab ↦ by
      rcases Sym2.eq_iff.1 hab with ⟨h, -⟩ | ⟨h, h'⟩
      exacts [Subtype.ext h, Subtype.ext (h.trans h')])
    (fun i ↦ (hW i).indepFun_entries (fun a : {a // a ∉ T i} ↦ (k i, a.val))
      (fun a : {a // a ∉ T i} ↦ (a.val, l i)) fun a b hab ↦ by
        rcases Sym2.eq_iff.1 hab with ⟨h, -⟩ | ⟨h, -⟩
        exacts [b.property ((show k i = b.val from h) ▸ hk i), hkl i h])
    (fun i a ↦ (hW i).integral_eq_zero _ _) (fun i a ↦ (hW i).integral_eq_zero _ _)
    (fun p hp ↦ (hmom p hp).imp fun _ h i a ↦ h i _ _)
    (fun p hp ↦ (hmom p hp).imp fun _ h i a ↦ h i _ _)
    (fun i a b ↦ ((hW i).measurable_greenMinor (hA i) _ _ _ _).aemeasurable)
    fun i ↦ ((hW i).indepFun_greenMinor (hA i) (T i) (z i)).comp
      (φ := fun (x : {p : n i × n i // p.1 ∈ T i ∨ p.2 ∈ T i} → ℂ) ↦
        (fun a : {a // a ∉ T i} ↦ x ⟨(k i, a), .inl (hk i)⟩,
        fun a : {a // a ∉ T i} ↦ x ⟨(a, l i), .inr (hl i)⟩))
      (ψ := fun (G : Matrix (n i) (n i) ℂ) (a b : {a // a ∉ T i}) ↦ G a b)
      (by fun_prop) (by fun_prop)
  refine (key.mono (fun i ω ↦ ?_) fun i ω ↦ ?_).trans
    ((StochDominated.refl fun i ω ↦ by positivity).const_mul (c := |C|)
      (fun i ω ↦ by positivity) (abs_nonneg C))
  · refine le_of_eq (congrArg _ ?_)
    rw [sum_sum_mul_greenMinor_eq (hA i ω) (hk i) (hl i)]
    refine (sum_sum_eq_sum_subtype_notMem (T := T i) (fun a ha b ↦ ?_) fun b hb a ↦ ?_).trans
      (sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring)
    · rw [greenMinor_apply_of_mem_left ha, mul_zero, zero_mul]
    · rw [greenMinor_apply_of_mem_right hb, mul_zero, zero_mul]
  · refine le_trans ?_ ((sqrt_sum_mul_variance_le (varianceMatrix_nonneg _ _) (hC i)
      (greenMinor (A i ω) (T i) (z i)) (k i) (l i)).trans (by gcongr; exact le_abs_self C))
    refine Real.sqrt_le_sqrt (le_of_eq ?_)
    refine (sum_sum_eq_sum_subtype_notMem (T := T i)
      (f := fun a b ↦ ‖greenMinor (A i ω) (T i) (z i) a b‖ ^ 2 *
        √(varianceMatrix (H i) (P i) (k i) a) ^ 2 * √(varianceMatrix (H i) (P i) b (l i)) ^ 2)
      (fun a ha b ↦ ?_) fun b hb a ↦ ?_).symm
    · simp [greenMinor_apply_of_mem_left ha]
    · simp [greenMinor_apply_of_mem_right hb]

end RandomMatrix

end

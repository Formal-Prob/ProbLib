/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.QVE.DiagonalError
public import ProbLib.QVE.Existence
public import ProbLib.QVE.LinearStability
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.Probability.StochasticDomination.Indicator
import ProbLib.RandomMatrix.LocalLaw.Continuity
import ProbLib.RandomMatrix.LocalLaw.ErrorBounds
import ProbLib.RandomMatrix.LocalLaw.LargeHeight
import ProbLib.RandomMatrix.LocalLaw.SelfConsistent
import ProbLib.RandomMatrix.Model.Independence

/-!
# The local law from linear stability on a vertical line

Let `H` be a Wigner-type matrix of dimension `N` with a flat variance matrix, let `a` be a deterministic
real vector with bounded entries, and let `m` be the solution of the quadratic vector equation for the
variance matrix and the shift `a`. We prove the local law for `H - diag a` at `z` with the optimal errors
`(N * Im z) ^ (-1 / 2)` for entries and `(N * Im z)⁻¹` for averages, under one hypothesis on the equation:
it is linearly stable at all points of the vertical line from `z` up to height `1`. This means that `m` is
bounded and that `diag G - m` is at most a constant times the errors in the equation, once it is small,
see `QVE.IsLinearlyStable`. Above height `1` nothing is assumed.

This hypothesis is deterministic and concerns only the variance matrix and the shift. The local law in the
bulk, `ProbLib.RandomMatrix.LocalLaw.Bulk`, is the case of a uniformly primitive variance matrix and
`Re z` in the bulk, where `QVE.exists_forall_isLinearlyStable_of_isBulkPoint` gives the stability. With a shift
use `QVE.exists_forall_isLinearlyStable_of_le_average`. Without primitivity use
`QVE.exists_forall_isLinearlyStable_of_norm_le_mul`: it is enough to bound the inverse of the
linearised equation for the supremum norm.

## The shift

The theorems apply to `H + diag b` with a deterministic real vector `b`, `|b k| ≤ a₀`, with `a = -b`. These are
the deformed Wigner-type matrices, for example a Wigner matrix plus a diagonal matrix, and the matrices of
Wigner type with real means on the diagonal. The sign is that of the equation `-1 / m = z + a + S m`. For a
matrix `H` without deformation take `a = 0` and `A = H`, with `RandomMatrix.eq_sub_diagonal_zero` for the
hypothesis `A = H - diag a`.

In the library the shift is allowed in the bounds at heights bounded below, in the theorems of this file
and in the bulk law `RandomMatrix.exists_forall_localLaw_sub_diagonal`. The global law, the laws near
edges and on the whole spectrum, rigidity, delocalization and universality are stated for `a = 0` only.

## Other models

For another model of Wigner type one has to supply

* the bound `C / N` for the variances and relative moment bounds;
* `QVE.IsLinearlyStable` on the vertical line, with constants that do not depend on `N`.

An example is the Hermitian matrix with blocks `0`, `B`, `Bᴴ`, `0`, whose square contains the Gram matrix
`B * Bᴴ`. The stability theorems of `ProbLib.QVE.Stability` do not apply to it, because its variance matrix
is not uniformly primitive: the saturated operator `T` has the eigenvalue `-‖T‖` besides `‖T‖`. It needs its
own stability theorem. Where the density of states is small, linear stability fails, and
`RandomMatrix.overwhelminglyLikely_localLaw_of_isErrorScale` in `ProbLib.RandomMatrix.LocalLaw.WholeSpectrum` takes the place of
the theorems of this file.

## Main statements

* `RandomMatrix.stochDominated_norm_greenFunction_sub_solution_of_isLinearlyStable`: the entrywise law.
* `RandomMatrix.stochDominated_norm_average_sub_solution_of_isLinearlyStable`: the averaged law.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017]

## Tags

random matrix, local law, Green function, Wigner-type matrix, stability
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open QVE (IsLinearlyStable diagonalError)
open scoped Topology

namespace RandomMatrix

universe u

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] [∀ i, Nonempty (n i)]
  {H A : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {a : ∀ i, n i → ℝ} {z : ι → ℂ} {C R a₀ Φ lam K γ : ℝ}
  {μ : ℕ → ℝ}

variable (hW : ∀ i, IsWignerType (H i) (P i)) (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
  (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ)
  (hA : ∀ i ω, A i ω = H i ω - diagonal fun k ↦ (a i k : ℂ))
  (ha : ∀ i k, |a i k| ≤ a₀) (hγ : 0 < γ)
  (hz : ∀ i, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ (z i).im) (hR : ∀ i, |(z i).re| ≤ R)
  (hlam : 0 < lam) (hK : 0 ≤ K)
  (hst : ∀ i, ∀ w : ℂ, w.re = (z i).re → (z i).im ≤ w.im → w.im ≤ 1 →
    IsLinearlyStable (varianceMatrix (H i) (P i)) (a i) Φ lam K w)

include hW hC hμ hA ha hγ hz hR hlam hK hst in
/-- The errors for heights at most `1`, with all entries in the index. -/
private theorem stochDominated_errors_of_im_le_one (hz1 : ∀ i, (z i).im ≤ 1) :
    StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖diagonalError (varianceMatrix (H q.1) (P q.1)) (a q.1) (A q.1 ω) (z q.1) q.2‖)
      (fun q _ ↦ (√(Fintype.card (n q.1) * (z q.1).im))⁻¹) ∧
    StochDominated (fun q : Σ i, {x : n i × n i // x.1 ≠ x.2} ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖greenFunction (A q.1 ω) (z q.1) q.2.val.1 q.2.val.2‖)
      fun q _ ↦ (√(Fintype.card (n q.1) * (z q.1).im))⁻¹ := by
  have h {ε : ℝ} (hε : 0 < ε) :=
    overwhelminglyLikely_close_of_stable hW hC hμ hA hγ ha hz hz1 hR hlam hK hst hlam hε
  exact ⟨fun ε hε ↦ ((h hε).comp Sigma.fst).mono fun q ω hω ↦ hω.2.1 q.2,
    fun ε hε ↦ ((h hε).comp Sigma.fst).mono fun q ω hω ↦ hω.2.2 _ _ q.2.property⟩

include hW hC hμ hA ha hγ hz hR hlam hK hst in
/-- The entrywise law for heights at most `1`, with all entries in the index. -/
private theorem stochDominated_norm_sub_solution_of_im_le_one (hz1 : ∀ i, (z i).im ≤ 1) :
    StochDominated (fun q : Σ i, n i × n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖(greenFunction (A q.1 ω) (z q.1) -
        diagonal (QVE.solution (varianceMatrix (H q.1) (P q.1)).toKernel (a q.1) (z q.1)))
          q.2.1 q.2.2‖)
      fun q _ ↦ (√(Fintype.card (n q.1) * (z q.1).im))⁻¹ := by
  obtain ⟨hd, hoff⟩ := stochDominated_errors_of_im_le_one hW hC hμ hA ha hγ hz hR hlam hK hst hz1
  exact stochDominated_norm_sub_diagonal_of_stable (z := z)
    (Ψ := fun i ↦ (√(Fintype.card (n i) * (z i).im))⁻¹)
    (m := fun i ↦ QVE.solution (varianceMatrix (H i) (P i)).toKernel (a i) (z i)) hK
    (fun i ↦ inv_nonneg.2 (Real.sqrt_nonneg _))
    (overwhelminglyLikely_close_of_stable hW hC hμ hA hγ ha hz hz1 hR hlam hK hst hlam one_pos)
    (fun i ω hω D hD ↦ (hst i (z i) rfl le_rfl (hz1 i)).norm_sub_le
    ((hW i).isHermitian_of_eq (hA i) ω) hD
      fun k ↦ by simpa using hω.1 k k) hd hoff

include hW hC hμ hA ha hγ hz hR hlam hK hst in
/-- The averaged law for heights at most `1`. -/
private theorem stochDominated_norm_average_sub_solution_of_im_le_one (hz1 : ∀ i, (z i).im ≤ 1)
    {w : ∀ i, n i → ℂ} {B : ℝ} (hw : ∀ i k, ‖w i k‖ ≤ B) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w i k * (greenFunction (A i ω) (z i) k k -
        QVE.solution (varianceMatrix (H i) (P i)).toKernel (a i) (z i) k)‖)
      fun i _ ↦ (√(Fintype.card (n i) * (z i).im))⁻¹ ^ 2 := by
  have hB (i : ι) := hst i (z i) rfl le_rfl (hz1 i)
  have hz0 (i : ι) := (inv_sqrt_mul_le (Fintype.card_pos (α := n i)) (hz i)).1
  choose t ht hav using fun i ↦ (hB i).average (hw i)
  refine stochDominated_norm_average_sub_of_stable (z := z) (R := R + 1) hW hC hμ hA ha hγ hz
    (fun i ↦ ?_) (fun i ↦ (hB i).isBoundedSolution (hz0 i)) (half_pos hγ)
    (Ψ := fun i ↦ (√(Fintype.card (n i) * (z i).im))⁻¹)
    (fun i ↦ ?_) (fun i ↦ (inv_sqrt_mul_le Fintype.card_pos (hz i)).2)
    (stochDominated_norm_sub_solution_of_im_le_one hW hC hμ hA ha hγ hz hR hlam hK hst hz1) hlam ht
    (fun i ω D hD hcl ↦ hav i ((hW i).isHermitian_of_eq (hA i) ω) hD hcl)
    (stochDominated_errors_of_im_le_one hW hC hμ hA ha hγ hz hR hlam hK hst hz1).1
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hR i) ?_)
    rw [abs_of_pos (hz0 i)]
    exact hz1 i
  · have h1 : (0 : ℝ) < Fintype.card (n i) := by exact_mod_cast Fintype.card_pos
    have h2 := hz0 i
    gcongr
    exact mul_le_of_le_one_right h1.le (hz1 i)

omit [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)] [∀ i, Nonempty (n i)]
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (Ω i)] in
include hR in
private theorem abs_re_le_mul_im (hz1 : ∀ i, 1 ≤ (z i).im) (i : ι) :
    |(z i).re| ≤ R * (z i).im :=
  (hR i).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (hR i)) (hz1 i))

include hW hC hμ hA ha hγ hz hR hlam hK hst in
/-- **Entrywise local law from linear stability.** Consider Wigner-type matrices of dimension `N` with
variances at most `C / N` and uniform relative moment bounds, and spectral parameters with
`N ^ (-1 + γ) ≤ Im z` and `|Re z| ≤ R`. Suppose that the quadratic vector equation is linearly stable at
all points `w` with `Re w = Re z` and `Im z ≤ Im w ≤ 1`. Here `G` is the Green function of
`A = H - diag a` with a deterministic real vector `a`, `|a k| ≤ a₀`, and `m` solves the equation with the
shift `a`. Then `|G k l - m k * δ k l| ≺ (N * Im z) ^ (-1 / 2)`, uniformly in everything but the
constants.

Another model has to supply `hst` with constants `Φ`, `lam`, `K` that are uniform over the family. For
uniformly primitive variance matrices in the bulk it is `exists_forall_isLinearlyStable_of_isBulkPoint`. -/
@[blueprint "thm:local-law-linear-stable-entrywise"
  (title := /-- Entrywise local law from linear stability -/)
  (statement := /-- Let $\gamma,\lambda>0$ and $K\ge0$. Consider a family of random matrices $H$ of dimension $N\ge1$ of Wigner type, \cref{def:wigner-type}, with flat variance matrices, \cref{def:flat}, and relative moment bounds, \cref{def:relative-moment-bounds}, with the same constants $C,\mu$, deterministic real vectors $a$ with $|a_k|\le a_0$, and spectral parameters with $\operatorname{Im}z\ge N^{-1+\gamma}$ and $|\operatorname{Re}z|\le R$. Suppose that for all $w$ with $\operatorname{Re}w=\operatorname{Re}z$ and $\operatorname{Im}z\le\operatorname{Im}w\le1$ the equation for the variance matrix and the shift $a$ is linearly stable at $w$ with constants $\Phi,\lambda,K$, \cref{def:matrix-linear-stable}. Let $G$ be the Green function of $H-\operatorname{diag}a$ and $m$ the solution of \cref{def:qve-the-solution} for the variance matrix and the shift $a$. Then $|G_{kl}(z)-m_k(z)\delta_{kl}|\prec(N\operatorname{Im}z)^{-1/2}$ for all $k,l$, in the sense of \cref{def:stoch-dominated}. -/)
  (proof := /-- Split the family, \cref{lem:stoch-dominated-split}. For $\operatorname{Im}z\ge1$ apply \cref{thm:local-law-large-height}. For $\operatorname{Im}z\le1$ the continuity argument, \cref{thm:continuity-of-stable}, shows that $G$ is close to $\operatorname{diag}m$, and that the errors in the equation and the off-diagonal entries are $\prec(N\operatorname{Im}z)^{-1/2}$. The equation is stable at $z$. Apply \cref{lem:entries-of-stable}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_norm_greenFunction_sub_solution_of_isLinearlyStable (k l : ∀ i, n i) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖(greenFunction (A i ω) (z i) -
        diagonal (QVE.solution (varianceMatrix (H i) (P i)).toKernel (a i) (z i))) (k i) (l i)‖)
      fun i _ ↦ (√(Fintype.card (n i) * (z i).im))⁻¹ := by
  refine .of_subtype (fun i ↦ (z i).im ≤ 1) ?_ ?_
  · exact (stochDominated_norm_sub_solution_of_im_le_one (fun i : {i // (z i).im ≤ 1} ↦ hW i)
      (fun i ↦ hC i) (fun i ↦ hμ i) (fun i ↦ hA i) (fun i ↦ ha i) hγ (fun i ↦ hz i)
      (fun i ↦ hR i) hlam hK (fun i ↦ hst i)
      fun i ↦ i.property).comp fun i ↦ ⟨i, k i, l i⟩
  · have h1 (i : {i // ¬(z i).im ≤ 1}) : 1 ≤ (z i).im := (not_le.1 i.property).le
    refine (stochDominated_norm_greenFunction_sub_solution_of_le_im
      (fun i : {i // ¬(z i).im ≤ 1} ↦ hW i) (fun i ↦ hC i) (fun i ↦ hμ i) (fun i ↦ hA i)
      (fun i ↦ ha i) one_pos h1 (abs_re_le_mul_im (fun i ↦ hR i) h1) (fun i ↦ k i)
      fun i ↦ l i).mono (fun i ω ↦ le_rfl) fun i ω ↦ ?_
    have hN : (0 : ℝ) < Fintype.card (n i) := by exact_mod_cast Fintype.card_pos
    have h2 := h1 i
    rw [Real.sqrt_mul hN.le]
    gcongr
    exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

include hW hC hμ hA ha hγ hz hR hlam hK hst in
/-- **Averaged local law from linear stability.** In the situation of
`stochDominated_norm_greenFunction_sub_solution_of_isLinearlyStable`, averages of `G k k - m k` with bounded
weights are stochastically dominated by `(N * Im z)⁻¹`. -/
@[blueprint "thm:local-law-linear-stable-averaged"
  (title := /-- Averaged local law from linear stability -/)
  (statement := /-- In the situation of \cref{thm:local-law-linear-stable-entrywise} let $w$ be deterministic weights with $|w_k|\le B$. Then $\bigl|\frac1N\sum_kw_k(G_{kk}(z)-m_k(z))\bigr|\prec(N\operatorname{Im}z)^{-1}$, \cref{def:stoch-dominated}. -/)
  (proof := /-- Split the family, \cref{lem:stoch-dominated-split}. For $\operatorname{Im}z\ge1$ apply \cref{thm:averaged-local-law-large-height}. For $\operatorname{Im}z\le1$ apply \cref{lem:average-of-stable} with $\Psi=(N\operatorname{Im}z)^{-1/2}$. The errors and the entries are $\prec\Psi$ by \cref{thm:continuity-of-stable,lem:entries-of-stable}, and the weights $t$ are those of \cref{def:matrix-linear-stable}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_norm_average_sub_solution_of_isLinearlyStable {w : ∀ i, n i → ℂ} {B : ℝ}
    (hw : ∀ i k, ‖w i k‖ ≤ B) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w i k * (greenFunction (A i ω) (z i) k k -
        QVE.solution (varianceMatrix (H i) (P i)).toKernel (a i) (z i) k)‖)
      fun i _ ↦ (Fintype.card (n i) * (z i).im)⁻¹ := by
  refine .of_subtype (fun i ↦ (z i).im ≤ 1) ?_ ?_
  · refine (stochDominated_norm_average_sub_solution_of_im_le_one
      (fun i : {i // (z i).im ≤ 1} ↦ hW i) (fun i ↦ hC i) (fun i ↦ hμ i) (fun i ↦ hA i)
      (fun i ↦ ha i) hγ (fun i ↦ hz i)
      (fun i ↦ hR i) hlam hK (fun i ↦ hst i) (fun i ↦ i.property) fun i ↦ hw i).mono
      (fun i ω ↦ le_rfl) fun i ω ↦ ?_
    have h1 := (inv_sqrt_mul_le Fintype.card_pos (hz i)).1
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  · have h1 (i : {i // ¬(z i).im ≤ 1}) : 1 ≤ (z i).im := (not_le.1 i.property).le
    exact stochDominated_norm_average_sub_solution_of_le_im
      (fun i : {i // ¬(z i).im ≤ 1} ↦ hW i) (fun i ↦ hC i) (fun i ↦ hμ i) (fun i ↦ hA i)
      (fun i ↦ ha i) one_pos h1 (abs_re_le_mul_im (fun i ↦ hR i) h1) fun i ↦ hw i

end RandomMatrix

end

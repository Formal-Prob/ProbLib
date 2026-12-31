/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.QVE.DiagonalError
public import ProbLib.QVE.Existence
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.LinearAlgebra.Resolvent.Perturbation
import ProbLib.LinearAlgebra.Resolvent.Schur
import ProbLib.Probability.Kernel.MatrixReversible
import ProbLib.Probability.StochasticDomination.Indicator
import ProbLib.QVE.Finite
import ProbLib.QVE.StabilityOutside
import ProbLib.QVE.UniformStability
import ProbLib.RandomMatrix.LocalLaw.ErrorBounds
import ProbLib.RandomMatrix.LocalLaw.LargeDeviation
import ProbLib.RandomMatrix.Model.Independence
import ProbLib.RandomMatrix.Model.SecondMoments
import ProbLib.RandomMatrix.Model.WignerSum

/-!
# The local law at heights bounded below

Let `H` be a Wigner-type matrix of dimension `N` with a flat variance matrix and moment bounds, and let
`a` be a deterministic real vector with bounded entries. Let `G` be the Green function of `H - diag a` at
`z`, and let `m` be the solution of the quadratic vector equation for the variance matrix and the shift
`a`. If `η = Im z` is bounded below by a positive constant and `|Re z| ≤ R η`, then the entries of
`G - diag m` are of size `N ^ (-1 / 2) / η` and averages of its diagonal are of size `1 / (N η)`. There is
no upper bound for `η`, and nothing is assumed about the variances except the upper bound. These theorems
are the starting point of the continuity argument at small heights.

For `η ≥ 1` and bounded `z` the bounds hold because the Green function of every minor is bounded by `1`
and the equation is stable at such points without a further hypothesis. The general case follows from a
change of scale: `H / η` is again a Wigner-type matrix, with a smaller variance matrix.

All statements are for a family of matrices and spectral parameters, one for each `i : ι`, with
indices `k i`, `l i`, and are uniform over the family.

## Main statements

* `RandomMatrix.stochDominated_norm_diagonalError_of_le_im`,
  `RandomMatrix.stochDominated_norm_greenFunction_of_le_im`: errors in the equation and off-diagonal
  entries.
* `RandomMatrix.stochDominated_norm_greenFunction_sub_solution_of_le_im`: the entrywise law.
* `RandomMatrix.stochDominated_norm_average_sub_solution_of_le_im`: the averaged law.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017]

## Tags

random matrix, local law, Green function, quadratic vector equation, stochastic domination
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open QVE (diagonalError isPerturbedSolution_greenFunction diagonalError_eq)

namespace RandomMatrix

universe u

/-- The Hilbert–Schmidt norm of the Green function of a minor at height at least `e`. -/
private theorem sqrt_sum_norm_sq_greenMinor_div_le_inv {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} {e : ℝ} (he : 0 < e)
    (hz : e ≤ z.im) (T : Finset n) :
    √(∑ a, ∑ b, ‖greenMinor A T z a b‖ ^ 2) / Fintype.card n ≤ e⁻¹ * (√(Fintype.card n))⁻¹ := by
  have hη : 0 < z.im := he.trans_le hz
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ a, ∑ b, ‖greenMinor A T z a b‖ ^ 2 ≤ Fintype.card n * (e⁻¹ * e⁻¹) := by
    calc _ ≤ ∑ _a : n, e⁻¹ * e⁻¹ := by
          refine sum_le_sum fun a _ ↦ ?_
          rw [hA.sum_norm_sq_greenMinor hη.ne', div_eq_mul_inv]
          have h := hA.norm_greenMinor_apply_le hη.ne' T a a
          rw [abs_of_pos hη] at h
          have h' : z.im⁻¹ ≤ e⁻¹ := inv_anti₀ he hz
          have := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans h)
          exact mul_le_mul (this.trans h') h' (by positivity) (by positivity)
      _ = _ := by simp
  have h2 : √(∑ a, ∑ b, ‖greenMinor A T z a b‖ ^ 2) ≤ √(Fintype.card n) * e⁻¹ := by
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_mul hN.le, Real.sqrt_mul_self (by positivity)]
  rw [div_le_iff₀ hN]
  refine h2.trans_eq ?_
  have h3 : √(Fintype.card n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  field_simp
  nlinarith [Real.mul_self_sqrt hN.le]

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {H A : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {a : ∀ i, n i → ℝ} {z : ι → ℂ} {C R a₀ e : ℝ}
  {μ : ℕ → ℝ}

variable (hW : ∀ i, IsWignerType (H i) (P i)) (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
  (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ)
  (hA : ∀ i ω, A i ω = H i ω - diagonal fun k ↦ (a i k : ℂ))
  (ha : ∀ i k, |a i k| ≤ a₀) (he : 0 < e) (hz : ∀ i, e ≤ (z i).im)

include hW hC hμ hA he hz in
/-- **Errors in the equation at heights bounded below.** They are of size `N ^ (-1 / 2)`, without any
a priori bound on the Green function and without an upper bound for `|z|` or for the shift `a`. -/
@[blueprint "prop:diagonal-error-large-height"
  (title := /-- Errors in the equation at heights bounded below -/)
  (statement := /-- Let $e>0$. Consider a family of random matrices $H$ of dimension $N$ of Wigner type, \cref{def:wigner-type}, whose variance matrices are flat with the same constant $C$, \cref{def:flat}, and whose moments are bounded relative to the variances with the same constants, \cref{def:relative-moment-bounds}, and spectral parameters with $\operatorname{Im}z\ge e$. Then the errors of \cref{def:diagonal-error} for the variance matrix, a deterministic real shift $a$ and the matrix $H-\operatorname{diag}a$ satisfy $|d_k|\prec N^{-1/2}$ uniformly over the family, over $a$ and over $k$. -/)
  (proof := /-- Use the three terms of \cref{lem:diagonal-error-schur}. The entry is bounded by \cref{lem:wigner-entry-domination}. The quadratic form is bounded by \cref{prop:row-quadratic-domination}, where the sum of squares is at most $Ne^{-2}$ by the Ward identity \cref{prop:ward-minor}. The last term is at most $C/(Ne)$ by \cref{thm:trace-minor-weighted}. -/)
  (latexEnv := "proposition")]
theorem stochDominated_norm_diagonalError_of_le_im (k : ∀ i, n i) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖diagonalError (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) (k i)‖)
      fun i _ ↦ (√(Fintype.card (n i)))⁻¹ := by
  have hY (i : ι) (ω : Ω i) : 0 ≤ (√(Fintype.card (n i)))⁻¹ := by positivity
  have h1 := stochDominated_norm_entry hW hC hμ k k
  have h2 := (stochDominated_norm_quadratic_greenMinor_sub hW hC hμ hA (k := k)
    (T := fun i ↦ {k i}) (by simp) z).mono_const (c := e⁻¹) (by positivity) hY fun i ω ↦ by
      have : Nonempty (n i) := ⟨k i⟩
      exact sqrt_sum_norm_sq_greenMinor_div_le_inv ((hW i).isHermitian_of_eq (hA i) ω) he (hz i) _
  refine (((h1.add h2).add ((StochDominated.refl hY).const_mul hY (c := |C| * e⁻¹)
    (by positivity))).mono (fun i ω ↦ ?_) fun i ω ↦ le_rfl).mono_const (c := 3) (by norm_num) hY
      fun i ω ↦ by linarith
  have hη : 0 < (z i).im := he.trans_le (hz i)
  have hAH := (hW i).isHermitian_of_eq (hA i) ω
  have : Nonempty (n i) := ⟨k i⟩
  have hN : (1 : ℝ) ≤ Fintype.card (n i) := by exact_mod_cast Fintype.card_pos
  rw [diagonalError_eq hAH hη.ne']
  have hH : H i ω (k i) (k i) = A i ω (k i) (k i) + a i (k i) := by simp [hA]
  rw [hH]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (by rw [norm_neg])) ?_)
  have h3 := hAH.norm_sum_mul_greenMinor_sub_le hη.ne' (b := |C| / Fintype.card (n i))
    (a := fun j ↦ (varianceMatrix (H i) (P i) (k i) j : ℂ)) (fun j ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (varianceMatrix_nonneg _ _ _ _)]
      exact (hC i _ _).trans (by gcongr; exact le_abs_self C)) ∅ {k i}
  rw [norm_sub_rev]
  simp only [greenMinor_empty, union_empty, card_singleton, Nat.cast_one, one_mul,
    abs_of_pos hη] at h3
  refine h3.trans ?_
  have h4 : (Fintype.card (n i) : ℝ)⁻¹ ≤ (√(Fintype.card (n i)))⁻¹ :=
    inv_anti₀ (by positivity) (Real.sqrt_le_self_iff.2 (.inr hN))
  calc _ ≤ |C| / Fintype.card (n i) * e⁻¹ := by gcongr; exact hz i
    _ = |C| * e⁻¹ * (Fintype.card (n i) : ℝ)⁻¹ := by ring
    _ ≤ _ := by gcongr

include hW hC hμ hA he hz in
/-- **Off-diagonal entries at heights bounded below.** They are of size `N ^ (-1 / 2)`, without any a
priori bound on the Green function and without an upper bound for `|z|` or for the shift `a`. -/
@[blueprint "prop:off-diagonal-large-height"
  (title := /-- Off-diagonal entries at heights bounded below -/)
  (statement := /-- In the situation of \cref{prop:diagonal-error-large-height} let $G$ be the Green function of $H-\operatorname{diag}a$. Then $|G_{kl}|\prec N^{-1/2}$ uniformly over the family and over $k\ne l$. -/)
  (proof := /-- By \cref{prop:schur-offdiag} the entry is a product of two diagonal entries of Green functions, which are at most $e^{-1}$ by \cref{lem:green-minor-entry-norm}, and of $h_{kl}$ minus a bilinear form of two rows. Use \cref{lem:wigner-entry-domination,prop:row-bilinear-domination} and the Ward identity \cref{prop:ward-minor}. -/)
  (latexEnv := "proposition")]
theorem stochDominated_norm_greenFunction_of_le_im {k l : ∀ i, n i} (hkl : ∀ i, k i ≠ l i) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖greenFunction (A i ω) (z i) (k i) (l i)‖)
      fun i _ ↦ (√(Fintype.card (n i)))⁻¹ := by
  have hY (i : ι) (ω : Ω i) : 0 ≤ (√(Fintype.card (n i)))⁻¹ := by positivity
  have h1 := stochDominated_norm_entry hW hC hμ k l
  have h2 := (stochDominated_norm_bilinear_greenMinor hW hC hμ hA hkl
    (T := fun i ↦ insert (l i) (insert (k i) ∅)) (by simp) (by simp) z).mono_const (c := e⁻¹)
      (by positivity) hY fun i ω ↦ by
      have : Nonempty (n i) := ⟨k i⟩
      exact sqrt_sum_norm_sq_greenMinor_div_le_inv ((hW i).isHermitian_of_eq (hA i) ω) he (hz i) _
  refine ((h1.add h2).mono_const (c := 2) (by norm_num) hY fun i ω ↦ by linarith).const_mul hY
    (c := e⁻¹ * e⁻¹) (by positivity) |>.mono (fun i ω ↦ ?_) fun i ω ↦ le_rfl
  have hη : 0 < (z i).im := he.trans_le (hz i)
  have hAH := (hW i).isHermitian_of_eq (hA i) ω
  have hb (T : Finset (n i)) (a : n i) : ‖greenMinor (A i ω) T (z i) a a‖ ≤ e⁻¹ :=
    (hAH.norm_greenMinor_apply_le hη.ne' T a a).trans (by
      rw [abs_of_pos hη]; exact inv_anti₀ he (hz i))
  have hu (T : Finset (n i)) := hAH.isUnit_submatrixCompl_sub_smul_one (T := T) hη.ne'
  have h3 := greenMinor_apply_eq_mul_sub_sum (hu ∅) (hu _) (hu _) (hkl i)
  have hH : H i ω (k i) (l i) = A i ω (k i) (l i) := by
    rw [hA, Matrix.sub_apply, diagonal_apply_ne _ (hkl i), sub_zero]
  rw [hH, ← greenMinor_empty, h3, norm_neg, norm_mul, norm_mul]
  gcongr
  exacts [hb _ _, hb _ _, norm_sub_le _ _]

/-! ### Bounded spectral parameters -/

/-- Stability of the equation for `1 ≤ Im z` and `|z| ≤ R`, in terms of a Hermitian matrix. -/
private theorem exists_forall_norm_sub_solution_le_mul (C a₀ R : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {m : Type u} [Fintype m] [DecidableEq m] [MeasurableSpace m]
      [DiscreteMeasurableSpace m] {s : Matrix m m ℝ} {a : m → ℝ} {A : Matrix m m ℂ}
      {z : ℂ} {D : ℝ}, (∀ a b, 0 ≤ s a b) → IsFlat s C → (∀ k, |a k| ≤ a₀) → A.IsHermitian →
      1 ≤ z.im → ‖z‖ ≤ R → (∀ k, ‖diagonalError s a A z k‖ ≤ D) →
      ∀ k, ‖greenFunction A z k k - QVE.solution s.toKernel a z k‖ ≤ K * D := by
  obtain ⟨K, hK, hst⟩ := QVE.exists_forall_norm_sub_solution_le.{u} |C| (R + a₀) one_pos
  refine ⟨K, hK, fun {m _ _ _ _ s a A z D} hs hC ha hA hz hR hD k ↦ ?_⟩
  have hη : 0 < z.im := one_pos.trans_le hz
  have : Nonempty m := ⟨k⟩
  refine hst _ a z _ _ _ .of_discrete (fun x ↦ ?_) hz
    (fun x ↦ (norm_add_le _ _).trans (add_le_add hR (by simpa using ha x)))
    (isPerturbedSolution_greenFunction hs hA hη)
    (fun x ↦ (hA.im_greenFunction_apply_self_pos hη x).le)
    (fun x ↦ by simpa [abs_of_pos hη] using hA.norm_greenFunction_apply_le hη.ne' x x) hD k
  rw [measureReal_toKernel_univ hs]
  exact (hC.sum_le x).trans (le_abs_self C)

/-- Averaged stability of the equation for `1 ≤ Im z`, in terms of a Hermitian matrix. -/
private theorem exists_forall_norm_average_sub_le (C a₀ : ℝ) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {m : Type u} [Fintype m] [DecidableEq m] [MeasurableSpace m]
      [DiscreteMeasurableSpace m] {s : Matrix m m ℝ} {a : m → ℝ} {z : ℂ} {w : m → ℂ}
      {B : ℝ}, (∀ a b, 0 ≤ s a b) → IsFlat s C → (∀ a b, s a b = s b a) → (∀ k, |a k| ≤ a₀) →
      1 ≤ z.im → (∀ k, ‖w k‖ ≤ B) →
      ∃ t : m → ℂ, (∀ k, ‖t k‖ ≤ K * |B|) ∧ ∀ {A : Matrix m m ℂ} {D : ℝ}, A.IsHermitian →
        (∀ k, ‖diagonalError s a A z k‖ ≤ D) →
        (∀ k, ‖greenFunction A z k k - QVE.solution s.toKernel a z k‖ ≤ c) →
        ‖(Fintype.card m : ℂ)⁻¹ * ∑ k, w k * (greenFunction A z k k -
            QVE.solution s.toKernel a z k) -
          (Fintype.card m : ℂ)⁻¹ * ∑ k, t k * diagonalError s a A z k‖ ≤ K * |B| * D ^ 2 := by
  obtain ⟨c, K, hc, hK, hst⟩ :=
    QVE.exists_forall_norm_integral_sub_le_of_le_dist.{u} C.toNNReal a₀ 1
  refine ⟨c, K, hc, by linarith, fun {m _ _ _ _ s a z w B} hs hC hsymm ha hz hw ↦ ?_⟩
  have hη : 0 < z.im := one_pos.trans_le hz
  rcases isEmpty_or_nonempty m with _ | _
  · exact ⟨0, fun k ↦ isEmptyElim k, fun {A D} _ _ _ ↦ by
      simpa using mul_nonneg (mul_nonneg (by linarith : 0 ≤ K) (abs_nonneg B)) (sq_nonneg D)⟩
  have h := hst (a := a) (z := z) (w := w) (W := |B|) (δ := 1)
    (QVE.isProfile_card_mul_of_le_div_card hs hC hsymm) .of_discrete ha hη.le one_pos
    le_rfl
  have he := QVE.extendedSolution_of_im_pos (κ := s.toKernel) (a := a) .of_discrete hη
  simp only [QVE.profileKernel_uniformOn, he, one_pow, div_one, mul_one] at h
  obtain ⟨t, -, ht, h⟩ := h (fun x ↦ .of_forall fun t ↦ hz.trans ((le_abs_self _).trans (by
      simpa using Complex.abs_im_le_norm ((t : ℂ) - z))))
    (fun x ↦ (QVE.norm_solution_le hη x).trans (inv_le_one_of_one_le₀ hz)) .of_discrete
    fun k ↦ (hw k).trans (le_abs_self B)
  refine ⟨t, ht, fun {A D} hA hd hl ↦ ?_⟩
  have h4 := h (isPerturbedSolution_greenFunction hs hA hη) hd hl
  simpa [integral_uniformOn_univ, Complex.real_smul, mul_assoc] using h4

variable [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)]

include hW hC hμ hA ha in
/-- The entrywise law for `1 ≤ Im z` and `|z| ≤ R`, with all pairs of indices in the family. -/
private theorem stochDominated_norm_sub_solution_of_one_le_im (hz : ∀ i, 1 ≤ (z i).im)
    (hR : ∀ i, ‖z i‖ ≤ R) :
    StochDominated (fun q : Σ i, n i × n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖(greenFunction (A q.1 ω) (z q.1) -
        diagonal (QVE.solution (varianceMatrix (H q.1) (P q.1)).toKernel (a q.1) (z q.1)))
          q.2.1 q.2.2‖)
      fun q _ ↦ (√(Fintype.card (n q.1)))⁻¹ := by
  obtain ⟨K, hK, hst⟩ := exists_forall_norm_sub_solution_le_mul.{u} C a₀ R
  have hd := stochDominated_norm_diagonalError_of_le_im (ι := Σ i, n i) (fun q ↦ hW q.1)
    (fun q ↦ hC q.1) (fun q ↦ hμ q.1) (fun q ↦ hA q.1) one_pos (fun q ↦ hz q.1) fun q ↦ q.2
  have hoff := stochDominated_norm_greenFunction_of_le_im
    (ι := Σ i, {x : n i × n i // x.1 ≠ x.2}) (fun q ↦ hW q.1) (fun q ↦ hC q.1)
    (fun q ↦ hμ q.1) (fun q ↦ hA q.1) one_pos (fun q ↦ hz q.1) (k := fun q ↦ q.2.val.1)
    (l := fun q ↦ q.2.val.2)
    fun q ↦ q.2.property
  exact stochDominated_norm_sub_diagonal_of_stable (z := z)
    (Ψ := fun i ↦ (√(Fintype.card (n i)))⁻¹)
    (m := fun i ↦ QVE.solution (varianceMatrix (H i) (P i)).toKernel (a i) (z i)) hK.le
    (fun i ↦ inv_nonneg.2 (Real.sqrt_nonneg _)) (E := fun _ ↦ Set.univ)
    (.of_forall (.of_forall fun i ω ↦ trivial))
    (fun i ω _ D hD ↦ hst (varianceMatrix_nonneg (H i) (P i)) (hC i) (ha i)
      ((hW i).isHermitian_of_eq (hA i) ω) (hz i) (hR i) hD) hd hoff

include hW hC hμ hA ha in
/-- The averaged law for `1 ≤ Im z` and `|z| ≤ R`. -/
private theorem stochDominated_norm_average_sub_solution_of_one_le_im (hz : ∀ i, 1 ≤ (z i).im)
    (hR : ∀ i, ‖z i‖ ≤ R) {w : ∀ i, n i → ℂ} {B : ℝ} (hw : ∀ i k, ‖w i k‖ ≤ B) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w i k * (greenFunction (A i ω) (z i) k k -
        QVE.solution (varianceMatrix (H i) (P i)).toKernel (a i) (z i) k)‖)
      fun i _ ↦ (√(Fintype.card (n i)))⁻¹ ^ 2 := by
  obtain ⟨c, K, hc, hK, hst⟩ := exists_forall_norm_average_sub_le.{u} C a₀
  have hη (i : ι) : 0 < (z i).im := one_pos.trans_le (hz i)
  choose t ht h using fun i ↦ hst (varianceMatrix_nonneg (H i) (P i)) (hC i)
    (hW i).varianceMatrix_comm (ha i) (hz i) (hw i)
  have hd := stochDominated_norm_diagonalError_of_le_im (ι := Σ i, n i) (fun q ↦ hW q.1)
    (fun q ↦ hC q.1) (fun q ↦ hμ q.1) (fun q ↦ hA q.1) one_pos (fun q ↦ hz q.1) fun q ↦ q.2
  refine stochDominated_norm_average_sub_of_stable hW hC hμ hA ha (γ := 1) one_pos
    (fun i ↦ by simpa using hz i) hR (fun i ↦ (QVE.isSolution_solution _ .of_discrete
      (hη i)).isBoundedSolution (hη i) fun x ↦ (QVE.norm_solution_le (hη i) x).trans
        (inv_le_one_of_one_le₀ (hz i))) one_half_pos (fun i ↦ le_rfl) (fun i ↦ ?_)
    (stochDominated_norm_sub_solution_of_one_le_im hW hC hμ hA ha hz hR) hc ht
    (fun i ω D ↦ h i ((hW i).isHermitian_of_eq (hA i) ω)) hd
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]

/-! ### Change of scale -/

/-- **Change of scale in the local law.** For `c > 0` the matrix `G - diag m` for `H` at `z` is `c` times the same
matrix for `c H` at `c z`, where the shift `a` of the equation is also multiplied by `c`. The matrix `A` is a
value of `H - diag a`; the variance matrix depends on the law of `H`. -/
@[blueprint "lem:local-law-smul"
  (title := /-- Change of scale in the local law -/)
  (statement := /-- Let $H$ be a random $N\times N$ matrix with variance matrix $s$, \cref{def:variance-matrix}, let $A$ be an $N\times N$ matrix, $a$ a real vector, $\operatorname{Im}z>0$ and $c>0$. Let $m$ be the solution of \cref{def:qve-the-solution} for $s$ and the shift $a$, and $m'$ the one for the variance matrix of $cH$ and the shift $ca$. Then $(A-z)^{-1}-\operatorname{diag}m(z)=c\big((cA-cz)^{-1}-\operatorname{diag}m'(cz)\big)$. -/)
  (proof := /-- The variance matrix of $cH$ is $c^2s$, \cref{lem:variance-matrix-smul}, and $m'(cz)=c^{-1}m(z)$ by \cref{lem:qve-scaling}. For the Green function use \cref{lem:green-smul}. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = routine scaling
theorem greenFunction_sub_solution_eq_smul {m Ω : Type*} [Fintype m] [DecidableEq m]
    [MeasurableSpace m] [DiscreteMeasurableSpace m] [MeasurableSpace Ω] (H : Ω → Matrix m m ℂ)
    (P : Measure Ω) (a : m → ℝ) {z : ℂ} {c : ℝ} (hc : 0 < c) (hz : 0 < z.im) (A : Matrix m m ℂ) :
    greenFunction A z - diagonal (QVE.solution (varianceMatrix H P).toKernel a z) =
      (c : ℂ) • (greenFunction (c • A) (c * z) - diagonal
        (QVE.solution (varianceMatrix (fun ω ↦ c • H ω) P).toKernel (c • a) (c * z))) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hs : varianceMatrix (fun ω ↦ c • H ω) P = c ^ 2 • varianceMatrix H P := by
    ext k l
    rw [(varianceMatrix_smul _ _ _ k l).1, Matrix.smul_apply, smul_eq_mul]
  have hm : QVE.solution (varianceMatrix (fun ω ↦ c • H ω) P).toKernel (c • a) (c * z) =
      (c : ℂ)⁻¹ • QVE.solution (varianceMatrix H P).toKernel a z := by
    funext k
    rw [hs, QVE.solution_toKernel_smul (varianceMatrix_nonneg _ _) a hc hz, Pi.smul_apply,
      smul_eq_mul]
  rw [hm, greenFunction_smul_mul _ _ hc.ne', diagonal_smul, ← smul_sub, smul_smul,
    mul_inv_cancel₀ hc', one_smul]

omit [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] in
include he hC hz in
/-- The matrix `H / Im z` has a flat variance matrix. -/
private theorem isFlat_inv_im_smul (i : ι) :
    IsFlat (varianceMatrix (fun ω ↦ (z i).im⁻¹ • H i ω) (P i)) ((e⁻¹) ^ 2 * |C|) := by
  intro k l
  rw [(varianceMatrix_smul _ _ _ k l).1, mul_div_assoc]
  have h0 := varianceMatrix_nonneg (H i) (P i) k l
  have h1 : 0 < (z i).im := he.trans_le (hz i)
  gcongr
  · exact hz i
  · exact (hC i k l).trans (by gcongr; exact le_abs_self C)

omit [∀ i, MeasurableSpace (Ω i)] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)] in
include he hz in
/-- The rescaled shift is bounded. -/
private theorem abs_inv_im_smul_le (ha : ∀ i k, |a i k| ≤ a₀) (i : ι) (k : n i) :
    |((z i).im⁻¹ • a i) k| ≤ e⁻¹ * |a₀| := by
  have h1 : 0 < (z i).im := he.trans_le (hz i)
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 h1)]
  exact mul_le_mul (inv_anti₀ he (hz i)) ((ha i k).trans (le_abs_self _)) (abs_nonneg _)
    (inv_nonneg.2 he.le)

omit [∀ i, MeasurableSpace (Ω i)] [∀ i, Fintype (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] in
include hA in
/-- A shifted matrix after a change of scale. -/
private theorem smul_eq_smul_sub_diagonal (c : ι → ℝ) (i : ι) (ω : Ω i) :
    c i • A i ω = c i • H i ω - diagonal fun k ↦ (((c i • a i) k : ℝ) : ℂ) := by
  ext k l
  rcases eq_or_ne k l with rfl | hkl
  · simp [hA, mul_sub]
  · simp [hA, hkl]

omit [∀ i, MeasurableSpace (Ω i)] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)] in
include he hz in
/-- The rescaled spectral parameter has imaginary part `1` and is bounded. -/
private theorem im_inv_im_mul (hR : ∀ i, |(z i).re| ≤ R * (z i).im) (i : ι) :
    (((z i).im⁻¹ : ℝ) * z i).im = 1 ∧ ‖(((z i).im⁻¹ : ℝ) : ℂ) * z i‖ ≤ R + 1 := by
  have h1 : 0 < (z i).im := he.trans_le (hz i)
  refine ⟨by rw [Complex.im_ofReal_mul, inv_mul_cancel₀ h1.ne'], ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ h1]
  have := Complex.norm_le_abs_re_add_abs_im (z i)
  rw [abs_of_pos h1] at this
  linarith [hR i]

include hW hC hμ hA ha he hz in
/-- **The entrywise local law at heights bounded below.** For `Im z ≥ e > 0` and `|Re z| ≤ R * Im z` the
entries of `G - diag m` are of size `N ^ (-1 / 2) / Im z`, without an upper bound for `Im z`. The variance
matrix is only assumed to be flat. Here `G` is the Green function of `H - diag a`, and `m` solves the equation
with the shift `a`, for a bounded deterministic real vector `a`. For `N = 0` the statement is empty. -/
@[blueprint "thm:local-law-large-height"
  (title := /-- The entrywise law at heights bounded below -/)
  (statement := /-- Let $e>0$ and $R\in\mathbb R$. Consider a family of random matrices $H$ of dimension $N$ of Wigner type, \cref{def:wigner-type}, whose variance matrices are flat with the same constant $C$, \cref{def:flat}, and whose moments are bounded relative to the variances with the same constants, \cref{def:relative-moment-bounds}, and spectral parameters with $\operatorname{Im}z\ge e$ and $|\operatorname{Re}z|\le R\operatorname{Im}z$. Let $a$ be deterministic real vectors with $|a_k|\le a_0$, let $G$ be the Green function of $H-\operatorname{diag}a$ at $z$, and let $m$ be the solution at $z$ of the quadratic vector equation for the variance matrix and the shift $a$, \cref{def:qve-the-solution}. Then $|G_{kl}-m_k\delta_{kl}|\prec\frac1{\sqrt N\operatorname{Im}z}$ uniformly over the family and over $k,l$. -/)
  (proof := /-- Let first $\operatorname{Im}z\ge1$ and let $|z|$ be bounded. Use the bounds of \cref{prop:diagonal-error-large-height,prop:off-diagonal-large-height} in \cref{lem:entries-of-stable}; the equation is stable by \cref{thm:qve-uniform-stability}. In general, apply this to $H/\operatorname{Im}z$, $a/\operatorname{Im}z$ and $z/\operatorname{Im}z$, \cref{lem:wigner-smul,lem:moment-bounds-smul,lem:variance-matrix-smul}. The Green function and, by \cref{lem:qve-scaling}, the solution are multiplied by $\operatorname{Im}z$. -/)
  (latexEnv := "theorem")]
theorem stochDominated_norm_greenFunction_sub_solution_of_le_im
    (hR : ∀ i, |(z i).re| ≤ R * (z i).im) (k l : ∀ i, n i) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖(greenFunction (A i ω) (z i) -
        diagonal (QVE.solution (varianceMatrix (H i) (P i)).toKernel (a i) (z i))) (k i) (l i)‖)
      fun i _ ↦ (√(Fintype.card (n i)) * (z i).im)⁻¹ := by
  have hη (i : ι) : 0 < (z i).im := he.trans_le (hz i)
  have h1 := (stochDominated_norm_sub_solution_of_one_le_im (fun i ↦ (hW i).smul (z i).im⁻¹)
    (isFlat_inv_im_smul hC he hz) (fun i ↦ (hμ i).smul (z i).im⁻¹)
    (smul_eq_smul_sub_diagonal hA _) (abs_inv_im_smul_le he hz ha)
    (fun i ↦ (im_inv_im_mul he hz hR i).1.ge) fun i ↦ (im_inv_im_mul he hz hR i).2).comp
      fun i ↦ (⟨i, k i, l i⟩ : Σ i, n i × n i)
  refine ((StochDominated.refl (X := fun i _ ↦ (z i).im⁻¹) fun i ω ↦ by
    have := hη i; positivity).mul h1 (fun i ω ↦ norm_nonneg _) fun i ω ↦ by
      have := hη i; positivity).mono (fun i ω ↦ ?_) fun i ω ↦ by rw [mul_inv, mul_comm]
  rw [greenFunction_sub_solution_eq_smul (H i) (P i) (a i) (inv_pos.2 (hη i)) (hη i),
    Matrix.smul_apply,
    smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (hη i)).le]

include hW hC hμ hA ha he hz in
/-- **The averaged local law at heights bounded below.** For `Im z ≥ e > 0` and `|Re z| ≤ R * Im z`,
averages of `G i i - m i` with bounded deterministic weights are of size `1 / (N * Im z)`, without an
upper bound for `Im z`. The weights may depend on the spectral parameter. -/
@[blueprint "thm:averaged-local-law-large-height"
  (title := /-- The averaged law at heights bounded below -/)
  (statement := /-- In the situation of \cref{thm:local-law-large-height} let $w$ be deterministic weights with $|w_k|\le B$. Then $\bigl|\frac1N\sum_kw_k(G_{kk}-m_k)\bigr|\prec\frac1{N\operatorname{Im}z}$ uniformly over the family. -/)
  (proof := /-- Let first $\operatorname{Im}z\ge1$ and let $|z|$ be bounded. The distance of $z$ from the real line is at least $1$, so \cref{thm:qve-averaged-stability-outside} provides the weights $t$ in \cref{lem:average-of-stable} with $\Psi=N^{-1/2}$, and the errors are bounded by \cref{prop:diagonal-error-large-height,prop:off-diagonal-large-height}. The general case follows by a change of scale as in \cref{thm:local-law-large-height}, with \cref{lem:qve-scaling}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_norm_average_sub_solution_of_le_im
    (hR : ∀ i, |(z i).re| ≤ R * (z i).im) {w : ∀ i, n i → ℂ} {B : ℝ} (hw : ∀ i k, ‖w i k‖ ≤ B) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w i k * (greenFunction (A i ω) (z i) k k -
        QVE.solution (varianceMatrix (H i) (P i)).toKernel (a i) (z i) k)‖)
      fun i _ ↦ (Fintype.card (n i) * (z i).im)⁻¹ := by
  have hη (i : ι) : 0 < (z i).im := he.trans_le (hz i)
  have h1 := stochDominated_norm_average_sub_solution_of_one_le_im
    (fun i ↦ (hW i).smul (z i).im⁻¹)
    (isFlat_inv_im_smul hC he hz) (fun i ↦ (hμ i).smul (z i).im⁻¹)
    (smul_eq_smul_sub_diagonal hA _) (abs_inv_im_smul_le he hz ha)
    (fun i ↦ (im_inv_im_mul he hz hR i).1.ge) (fun i ↦ (im_inv_im_mul he hz hR i).2) hw
  refine ((StochDominated.refl (X := fun i _ ↦ (z i).im⁻¹) fun i ω ↦ by
    have := hη i; positivity).mul h1 (fun i ω ↦ norm_nonneg _) fun i ω ↦ by
      have := hη i; positivity).mono (fun i ω ↦ ?_) fun i ω ↦ by
        rw [inv_pow, Real.sq_sqrt (by positivity), mul_inv, mul_comm]
  have h2 (k : n i) := congrFun (congrFun (greenFunction_sub_solution_eq_smul (H i) (P i)
    (a i) (inv_pos.2 (hη i)) (hη i) (A i ω)) k) k
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq] at h2
  have h3 : (z i).im⁻¹ = ‖(((z i).im⁻¹ : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (hη i)).le]
  refine le_of_eq ?_
  conv_rhs => rw [h3, ← norm_mul, mul_left_comm, mul_sum]
  congr 2
  refine sum_congr rfl fun k _ ↦ ?_
  rw [h2 k, mul_left_comm, ← h3]

end RandomMatrix

end

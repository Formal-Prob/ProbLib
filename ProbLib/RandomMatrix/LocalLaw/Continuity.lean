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
public import ProbLib.RandomMatrix.LocalLaw.SelfConsistent

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.QVE.VerticalGrid
import ProbLib.RandomMatrix.LocalLaw.ErrorBounds
import ProbLib.RandomMatrix.LocalLaw.LargeHeight
import ProbLib.RandomMatrix.Model.Independence

/-!
# The continuity argument

Let `H` be a Wigner-type matrix of dimension `N` with a flat variance matrix, `a` a deterministic real
vector with bounded entries, `G` the Green function of `H - diag a` at `z`, and `m` the solution of the
quadratic vector equation for the variance matrix and the shift `a`. Suppose that the equation is linearly
stable, `QVE.IsLinearlyStable`, at all points of the vertical line from `z` up to height `1`. We
prove that `G` is close to `diag m` up to any fixed constant, with overwhelming probability, for
`N ^ (-1 + γ) ≤ Im z ≤ 1`.

Near `diag m` the equation is stable, and the errors in the equation are small. Hence `G - diag m` is
either large or very small. It is small at height `1`. We move down along a grid of `N ^ 4` points with
constant real part. From one point to the next, `G - diag m` changes by at most `2 N ^ (-2)`, so that it
cannot become large. The bounds for the errors hold at all points of the grid on a single event. They
are bounds for the errors multiplied by the indicator of the event that `G` is close to `diag m` at the
same point, so that nothing is assumed at this point in advance.

## Main statements

* `RandomMatrix.overwhelminglyLikely_close_of_stable`: the continuity argument for any spectral
  parameter `z` such that the equation is linearly stable on the segment from `z` up to height `1`. It gives
  that `G` is close to `diag m`, and that the errors in the equation and the off-diagonal entries of `G`
  are of size `(N * Im z) ^ (-1 / 2)`.
* `RandomMatrix.overwhelminglyLikely_forall_errors_le`: bounds for the errors at finitely many
  spectral parameters, at each of them on an event on which `G` is nearly diagonal.
* `RandomMatrix.overwhelminglyLikely_norm_sub_solution_le_of_im_eq_one`: closeness at height `1`.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017]

## Tags

random matrix, local law, continuity argument, bootstrap, quadratic vector equation
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open QVE (gridPoint gridPoint_re gridPoint_im gridPoint_im_mem gridPoint_self
  norm_gridPoint_succ_sub_le norm_greenFunction_sub_solution_sub_le IsLinearlyStable diagonalError)
open scoped Topology

namespace RandomMatrix

universe u

/-- The error parameter near the solution, for heights at most `1`. -/
private theorem localErrorParameter_le_mul {m : Type*} [Fintype m] [DecidableEq m]
    [MeasurableSpace m] [DiscreteMeasurableSpace m] {s : Matrix m m ℝ} {a : m → ℝ}
    {A : Matrix m m ℂ} {z : ℂ} {g : m → ℂ} {Φ x : ℝ}
    (hz : 0 < z.im) (hz1 : z.im ≤ 1) (hm : QVE.IsBoundedSolution s.toKernel a Φ z g)
    (h : ∀ k, ‖greenFunction A z k k - g k‖ ≤ x) :
    localErrorParameter A z ≤ (√(Φ + x) + 1) * (√(Fintype.card m * z.im))⁻¹ := by
  rcases isEmpty_or_nonempty m with _ | _
  · simp [localErrorParameter]
  have hN : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  have h1 : (Fintype.card m : ℝ)⁻¹ * ∑ k, (g k).im ≤ Φ := by
    rw [inv_mul_le_iff₀ hN, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun k _ ↦ (le_abs_self _).trans
      ((Complex.abs_im_le_norm _).trans (hm.norm_le k))
  refine (localErrorParameter_le hz h).trans ?_
  rw [add_mul, one_mul]
  refine add_le_add ?_ (inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by nlinarith)))
  rw [← div_eq_mul_inv, ← Real.sqrt_div' _ (by positivity)]
  gcongr

/-! ### A grid on a vertical segment -/

/-- The step of the grid is small compared with the heights. -/
private theorem two_mul_inv_div_le {N : ℕ} {η l γ : ℝ} (hN : (1 : ℝ) ≤ N) (hl : 0 < l) (hγ : 0 < γ)
    (hη : (N : ℝ) ^ (-1 + γ) ≤ η) (h : 4 / l * (N : ℝ) ^ (-2 : ℝ) ≤ 1) :
    2 * (((N ^ 4 : ℕ) : ℝ)⁻¹ / (η * η)) ≤ l / 2 := by
  have h0 : (0 : ℝ) < N := by linarith
  have h1 : (N : ℝ)⁻¹ ≤ η := Real.inv_le_of_rpow_neg_one_add_le hN hγ.le hη
  have h2 : ((N ^ 4 : ℕ) : ℝ)⁻¹ / (η * η) ≤ (N : ℝ) ^ (-2 : ℝ) := by
    have h2 : 0 ≤ η := le_trans (by positivity) h1
    calc _ ≤ ((N ^ 4 : ℕ) : ℝ)⁻¹ / ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) := by gcongr
      _ = _ := by
        rw [Real.rpow_neg h0.le, Real.rpow_two]
        push_cast
        field_simp
  rw [div_mul_eq_mul_div, div_le_one₀ hl] at h
  linarith

/-- The deterministic part of the continuity argument: a function that is either larger than `lam` or
at most `lam / 2` cannot pass from small to large values on a fine grid. -/
private theorem norm_sub_le_of_grid {m : Type*} [Fintype m] [DecidableEq m] [MeasurableSpace m]
    [DiscreteMeasurableSpace m] {s : Matrix m m ℝ} {a : m → ℝ} {A : Matrix m m ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) (hz1 : z.im ≤ 1) {M : ℕ} (hM : M ≠ 0) {lam : ℝ}
    (hMlam : 2 * ((M : ℝ)⁻¹ / (z.im * z.im)) ≤ lam / 2)
    (h0 : ∀ k l, ‖(greenFunction A (gridPoint z M 0) -
      diagonal (QVE.solution s.toKernel a (gridPoint z M 0))) k l‖ ≤ lam)
    (h : ∀ j ≤ M, (∀ k l, ‖(greenFunction A (gridPoint z M j) -
        diagonal (QVE.solution s.toKernel a (gridPoint z M j))) k l‖ ≤ lam) →
      ∀ k l, ‖(greenFunction A (gridPoint z M j) -
        diagonal (QVE.solution s.toKernel a (gridPoint z M j))) k l‖ ≤ lam / 2) (k l : m) :
    ‖(greenFunction A z - diagonal (QVE.solution s.toKernel a z)) k l‖ ≤ lam := by
  have key (j : ℕ) (hj : j ≤ M) : ∀ k l, ‖(greenFunction A (gridPoint z M j) -
      diagonal (QVE.solution s.toKernel a (gridPoint z M j))) k l‖ ≤ lam := by
    induction j with
    | zero => exact h0
    | succ j ih =>
      intro k l
      have h1 := h j (by lia) (ih (by lia)) k l
      have i₁ := (gridPoint_im_mem hz1 hj).1
      have i₂ := (gridPoint_im_mem hz1 (show j ≤ M by lia)).1
      have h2 := norm_greenFunction_sub_solution_sub_le s a hA (hz.trans_le i₁) (hz.trans_le i₂) k l
      have h3 : 2 * (‖gridPoint z M (j + 1) - gridPoint z M j‖ /
          ((gridPoint z M (j + 1)).im * (gridPoint z M j).im)) ≤ lam / 2 := by
        refine le_trans ?_ hMlam
        gcongr
        exacts [norm_gridPoint_succ_sub_le hz hz1 M j, (hz.trans_le i₁).le]
      linarith [norm_le_norm_add_norm_sub' ((greenFunction A (gridPoint z M (j + 1)) -
        diagonal (QVE.solution s.toKernel a (gridPoint z M (j + 1)))) k l)
        ((greenFunction A (gridPoint z M j) -
          diagonal (QVE.solution s.toKernel a (gridPoint z M j))) k l)]
  simpa only [gridPoint_self z hM] using key M le_rfl k l

/-! ### Errors on the event that `G` is close to `diag m` -/

section Errors

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] {H A : ∀ i, Ω i → Matrix (n i) (n i) ℂ}
  {a : ∀ i, n i → ℝ} {z : ι → ℂ} {m : ∀ i, n i → ℂ} {C Φ a₀ γ lam K : ℝ} {μ : ℕ → ℝ}
  {E : ∀ i, Set (Ω i)}

variable (hW : ∀ i, IsWignerType (H i) (P i)) (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
  (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ)
  (hA : ∀ i ω, A i ω = H i ω - diagonal fun k ↦ (a i k : ℂ)) (hγ : 0 < γ)

omit [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)] in
include hW hC hμ hA hγ in
/-- **The errors at finitely many spectral parameters on one event.** At each parameter `Z i j` the bounds
hold on an event `E i j` on which the Green function is nearly diagonal. There is no assumption on the
probability of `E i j`. This is the stochastic input of the continuity arguments. -/
@[blueprint "prop:errors-on-grid"
  (title := /-- The errors at finitely many spectral parameters on one event -/)
  (statement := /-- Consider Wigner-type matrices of dimension $N$ with flat variance matrices and uniform relative moment bounds, and for each of them a deterministic real vector $a$, the Green function $G$ of $H-\operatorname{diag}a$, and at most $N^c$ spectral parameters $z_j$ with $\operatorname{Im}z_j\ge N^{-1+\gamma}$ and events $E_j$, such that on $E_j$ the Green function at $z_j$ is nearly diagonal with constants $K,\lambda'$, \cref{def:near-diagonal}. Let $\gamma,\varepsilon>0$, $K\ge1$, $\lambda'\ge0$ and $32K\lambda'\le1$. There is an event of overwhelming probability, \cref{def:overwhelming}, on which for every $j$ either $E_j$ does not hold, or the errors of \cref{def:diagonal-error} for the shift $a$ and the off-diagonal entries of $G(z_j)$ are at most $N^\varepsilon$ times the parameter of \cref{def:local-error-parameter} at $z_j$. -/)
  (proof := /-- Apply \cref{thm:diagonal-error-domination,thm:off-diagonal-domination} to the family that is indexed by the matrices, the parameters and the entries, and take the union of polynomially many events, \cref{lem:stoch-dominated-forall}. -/)
  (latexEnv := "proposition")]
theorem overwhelminglyLikely_forall_errors_le {κ : ι → Type} [∀ i, Fintype (κ i)]
    {Z : ∀ i, κ i → ℂ} {E : ∀ i, κ i → Set (Ω i)} {c : ℝ}
    (hκ : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      (Fintype.card (κ i) : ℝ) ≤ (Fintype.card (n i) : ℝ) ^ c)
    (hZ : ∀ i j, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ (Z i j).im)
    {lam' : ℝ} (hK : 1 ≤ K) (hlam : 0 ≤ lam') (hKlam : 32 * K * lam' ≤ 1)
    (hnear : ∀ i j, ∀ ω ∈ E i j, (greenFunction (A i ω) (Z i j)).IsNearDiagonal K lam')
    {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | ∀ j, ω ∈ E i j →
        (∀ k, ‖diagonalError (varianceMatrix (H i) (P i)) (a i) (A i ω) (Z i j) k‖ ≤
          (Fintype.card (n i) : ℝ) ^ ε * localErrorParameter (A i ω) (Z i j)) ∧
        ∀ k l, k ≠ l → ‖greenFunction (A i ω) (Z i j) k l‖ ≤
          (Fintype.card (n i) : ℝ) ^ ε * localErrorParameter (A i ω) (Z i j)} := by
  classical
  have h1 := stochDominated_indicator_norm_diagonalError (ι := Σ i, κ i × n i)
    (P := fun q ↦ P q.1) (H := fun q ↦ H q.1) (A := fun q ↦ A q.1) (a := fun q ↦ a q.1)
    (z := fun q ↦ Z q.1 q.2.1) (E := fun q ↦ E q.1 q.2.1) (fun q ↦ hW q.1) (fun q ↦ hC q.1)
    (fun q ↦ hμ q.1) (fun q ↦ hA q.1) hγ (fun q ↦ hZ _ _) hK hlam hKlam
    (fun q ↦ hnear q.1 q.2.1) fun q ↦ q.2.2
  have h2 := stochDominated_indicator_norm_greenFunction
    (ι := Σ i, κ i × {x : n i × n i // x.1 ≠ x.2}) (P := fun q ↦ P q.1)
    (H := fun q ↦ H q.1) (A := fun q ↦ A q.1) (a := fun q ↦ a q.1)
    (z := fun q ↦ Z q.1 q.2.1) (E := fun q ↦ E q.1 q.2.1) (fun q ↦ hW q.1) (fun q ↦ hC q.1)
    (fun q ↦ hμ q.1) (fun q ↦ hA q.1) hγ (fun q ↦ hZ _ _) hK hlam hKlam (fun q ↦ hnear q.1 q.2.1)
    (k := fun q ↦ q.2.2.val.1) (l := fun q ↦ q.2.2.val.2) fun q ↦ q.2.2.property
  have hN := eventually_le_size (fun i ↦ Fintype.card (n i)) 1
  have e1 := StochDominated.forall_le (κ := fun i ↦ κ i × n i) (C := c + 2)
    (U := fun i x ↦ (E i x.1).indicator fun ω ↦
      ‖diagonalError (varianceMatrix (H i) (P i)) (a i) (A i ω) (Z i x.1) x.2‖)
    (V := fun i x ω ↦ localErrorParameter (A i ω) (Z i x.1)) (by
      filter_upwards [hκ, hN] with i hi hN
      rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add (by linarith), Real.rpow_two]
      gcongr
      nlinarith) h1 hε
  have e2 := StochDominated.forall_le (κ := fun i ↦ κ i × {x : n i × n i // x.1 ≠ x.2})
    (C := c + 2)
    (U := fun i x ↦ (E i x.1).indicator fun ω ↦
      ‖greenFunction (A i ω) (Z i x.1) x.2.val.1 x.2.val.2‖)
    (V := fun i x ω ↦ localErrorParameter (A i ω) (Z i x.1)) (by
      filter_upwards [hκ, hN] with i hi hN
      rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add (by linarith), Real.rpow_two]
      gcongr
      have := Fintype.card_subtype_le fun x : n i × n i ↦ x.1 ≠ x.2
      rw [Fintype.card_prod] at this
      rw [sq]
      exact_mod_cast this) h2 hε
  refine (e1.inter e2).mono fun i ω ⟨h1, h2⟩ j hω ↦ ⟨fun k ↦ ?_, fun k l hkl ↦ ?_⟩
  · simpa only [Set.indicator_of_mem hω] using h1 (j, k)
  · simpa only [Set.indicator_of_mem hω] using h2 (j, ⟨(k, l), hkl⟩)

/-- Closeness of `G` to `diag m`, as an event, for one matrix. -/
private def closeEvent {m Ω : Type*} [Fintype m] [DecidableEq m] [MeasurableSpace m]
    [DiscreteMeasurableSpace m] (A : Ω → Matrix m m ℂ) (s : Matrix m m ℝ)
    (a : m → ℝ) (z : ℂ) (lam : ℝ) : Set Ω :=
  {ω | ∀ k l, ‖(greenFunction (A ω) z -
    diagonal (QVE.solution s.toKernel a z)) k l‖ ≤ lam}

include hW hC hμ hA hγ in
/-- **The errors are small where `G` is close to `diag m`.** The bounds hold at finitely many spectral
parameters on one event, and at each of them they are conditional on closeness at the same point. -/
@[blueprint "prop:errors-on-grid-of-close"
  (title := /-- The errors on a grid where the Green function is close to the solution -/)
  (statement := /-- In the situation of \cref{prop:errors-on-grid} let $\operatorname{Im}z_j\le1$, let the solution $m(z_j)$ of \cref{def:qve-the-solution} for the variance matrix and the shift $a$ be bounded by $\Phi$, and let $E_j$ be the event that $|G_{kl}(z_j)-m_k(z_j)\delta_{kl}|\le\lambda$ for all $k,l$, $\lambda\ge0$. For $\varepsilon>0$ there is an event of overwhelming probability on which for every $j$ either $E_j$ does not hold, or the errors and the off-diagonal entries of $G(z_j)$ are at most $N^\varepsilon(N\operatorname{Im}z_j)^{-1/2}$. -/)
  (proof := /-- On $E_j$ the parameter of \cref{def:local-error-parameter} is at most a constant times $(N\operatorname{Im}z_j)^{-1/2}$, \cref{lem:local-error-parameter-le}. Use \cref{prop:errors-on-grid} with $\frac\varepsilon2$. -/)
  (latexEnv := "proposition")]
theorem overwhelminglyLikely_forall_errors_le_of_close {κ : ι → Type} [∀ i, Fintype (κ i)]
    {Z : ∀ i, κ i → ℂ} {c : ℝ}
    (hκ : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      (Fintype.card (κ i) : ℝ) ≤ (Fintype.card (n i) : ℝ) ^ c)
    (hZ : ∀ i j, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ (Z i j).im) (hZ0 : ∀ i j, 0 < (Z i j).im)
    (hZ1 : ∀ i j, (Z i j).im ≤ 1)
    (hm : ∀ i j, QVE.IsBoundedSolution (varianceMatrix (H i) (P i)).toKernel (a i) Φ (Z i j)
      (QVE.solution (varianceMatrix (H i) (P i)).toKernel (a i) (Z i j)))
    {lam' : ℝ} (hK : 1 ≤ K) (hlam : 0 ≤ lam') (hKlam : 32 * K * lam' ≤ 1)
    (hnear : ∀ i j ω, (∀ k l, ‖(greenFunction (A i ω) (Z i j) - diagonal
      (QVE.solution (varianceMatrix (H i) (P i)).toKernel (a i) (Z i j))) k l‖ ≤ lam) →
      (greenFunction (A i ω) (Z i j)).IsNearDiagonal K lam') {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | ∀ j, (∀ k l, ‖(greenFunction (A i ω) (Z i j) - diagonal
          (QVE.solution (varianceMatrix (H i) (P i)).toKernel (a i) (Z i j))) k l‖ ≤ lam) →
        (∀ k, ‖diagonalError (varianceMatrix (H i) (P i)) (a i) (A i ω) (Z i j) k‖ ≤
          (Fintype.card (n i) : ℝ) ^ ε * (√(Fintype.card (n i) * (Z i j).im))⁻¹) ∧
        ∀ k l, k ≠ l → ‖greenFunction (A i ω) (Z i j) k l‖ ≤
          (Fintype.card (n i) : ℝ) ^ ε * (√(Fintype.card (n i) * (Z i j).im))⁻¹} := by
  refine (overwhelminglyLikely_forall_errors_le hW hC hμ hA hγ
    (E := fun i j ↦ closeEvent (A i) (varianceMatrix (H i) (P i)) (a i) (Z i j) lam) hκ hZ
    hK hlam hKlam (fun i j ω hω ↦ hnear i j ω hω) (half_pos hε)).mono_eventually ?_
  filter_upwards [eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) (√(Φ + lam) + 1)
    (half_lt_self hε)] with i hi ω hω j hj
  have h1 := localErrorParameter_le_mul (hZ0 i j) (hZ1 i j) (hm i j) (A := A i ω) (x := lam)
    fun k ↦ by simpa using hj k k
  have h2 : (Fintype.card (n i) : ℝ) ^ (ε / 2) * localErrorParameter (A i ω) (Z i j) ≤
      (Fintype.card (n i) : ℝ) ^ ε * (√(Fintype.card (n i) * (Z i j).im))⁻¹ := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [← mul_assoc, mul_comm (_ ^ (ε / 2))]
    exact mul_le_mul_of_nonneg_right hi (by positivity)
  obtain ⟨h3, h4⟩ := hω j hj
  exact ⟨fun k ↦ (h3 k).trans h2, fun k l hkl ↦ (h4 k l hkl).trans h2⟩

/-- **The Green function is close to the solution at height `1`.** -/
@[blueprint "prop:close-at-height-one"
  (title := /-- Closeness at height one -/)
  (statement := /-- Consider Wigner-type matrices with flat variance matrices and uniform relative moment bounds, and spectral parameters with $\operatorname{Im}z=1$, $|\operatorname{Re}z|\le R$. Let $a$ be deterministic real vectors with $|a_k|\le a_0$, $G$ the Green function of $H-\operatorname{diag}a$ and $m$ the solution of \cref{def:qve-the-solution} for the variance matrix and the shift $a$. For every $\lambda>0$, with overwhelming probability, \cref{def:overwhelming}, $|G_{kl}(z)-m_k(z)\delta_{kl}|\le\lambda$ for all $k,l$. -/)
  (proof := /-- \cref{thm:local-law-large-height}, for all pairs $k,l$ at once by \cref{lem:stoch-dominated-forall-pairs}. -/)
  (latexEnv := "proposition")]
theorem overwhelminglyLikely_norm_sub_solution_le_of_im_eq_one {R : ℝ}
    (hW : ∀ i, IsWignerType (H i) (P i)) (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
    (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ)
    (hA : ∀ i ω, A i ω = H i ω - diagonal fun k ↦ (a i k : ℂ))
    (ha : ∀ i k, |a i k| ≤ a₀) (hlam : 0 < lam)
    (hz1 : ∀ i, (z i).im = 1) (hR : ∀ i, |(z i).re| ≤ R) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦ {ω | ∀ k l,
      ‖(greenFunction (A i ω) (z i) - diagonal
        (QVE.solution (varianceMatrix (H i) (P i)).toKernel (a i) (z i))) k l‖ ≤ lam} := by
  have h1 := stochDominated_norm_greenFunction_sub_solution_of_le_im
    (ι := Σ i, n i × n i) (fun q ↦ hW q.1) (fun q ↦ hC q.1) (fun q ↦ hμ q.1) (fun q ↦ hA q.1)
    (fun q ↦ ha q.1) one_pos
    (z := fun q ↦ z q.1) (R := R) (fun q ↦ (hz1 q.1).ge) (fun q ↦ by
      rw [hz1, mul_one]
      exact hR q.1) (fun q ↦ q.2.1) fun q ↦ q.2.2
  have h2 := StochDominated.forall_le_pairs
    (U := fun i k l ω ↦ ‖(greenFunction (A i ω) (z i) -
      diagonal (QVE.solution (varianceMatrix (H i) (P i)).toKernel (a i) (z i))) k l‖)
    (V := fun i _ ↦ (√(Fintype.card (n i)) * (z i).im)⁻¹) h1 (ε := 1 / 4) (by norm_num)
  refine h2.mono_eventually ?_
  filter_upwards [eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) lam⁻¹
    (show -(1 / 4 : ℝ) < 0 by norm_num), eventually_le_size (fun i ↦ Fintype.card (n i)) 1]
    with i hi hN ω hω k l
  rw [Real.rpow_zero, inv_mul_le_one₀ hlam] at hi
  refine (hω k l).trans (le_of_eq_of_le ?_ hi)
  rw [hz1, mul_one, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity),
    ← Real.rpow_add (by linarith)]
  norm_num

/-- Small errors and off-diagonal entries improve the closeness of `G` and `diag m`, if the equation is
stable. -/
private theorem norm_sub_le_half_of_errors {m : Type*} [Fintype m] [DecidableEq m]
    [MeasurableSpace m] [DiscreteMeasurableSpace m] {s : Matrix m m ℝ} {a : m → ℝ}
    {A : Matrix m m ℂ} {z : ℂ} {K x x' l : ℝ} (hK : 0 ≤ K) (hx : x ≤ x') (hx0 : 0 ≤ x')
    (hl : (K + 1) * x' ≤ l / 2)
    (hd : ∀ k, ‖greenFunction A z k k - QVE.solution s.toKernel a z k‖ ≤ K * x)
    (hoff : ∀ k l, k ≠ l → ‖greenFunction A z k l‖ ≤ x) (i j : m) :
    ‖(greenFunction A z - diagonal (QVE.solution s.toKernel a z)) i j‖ ≤ l / 2 := by
  refine norm_sub_diagonal_apply_le (fun k ↦ (hd k).trans ?_)
    (fun k l h ↦ (hoff k l h).trans ?_) i j
  · linarith [mul_le_mul_of_nonneg_left hx hK]
  · nlinarith

include hW hC hμ hA hγ in
/-- **The continuity argument on a vertical line.** Suppose that the equation is linearly stable at all
points `w` on the segment from `z` up to height `1`. Then `G` is close to `diag m` at `z` up to any
constant `lam > 0`, and the errors in the equation and the off-diagonal entries of `G` are of size
`(N Im z) ^ (-1 / 2)`, with overwhelming probability. The constants of the stability must be uniform over the
family. Here `G` is the Green function of `H - diag a`, and `m` solves the equation with the shift `a`. -/
@[blueprint "thm:continuity-of-stable"
  (title := /-- The continuity argument on a vertical line -/)
  (statement := /-- Consider Wigner-type matrices $H$ of dimension $N\ge1$, \cref{def:wigner-type}, with flat variance matrices, \cref{def:flat}, and uniform relative moment bounds, \cref{def:relative-moment-bounds}, deterministic real vectors $a$ with $|a_k|\le a_0$, the Green functions $G$ of $H-\operatorname{diag}a$, and spectral parameters with $N^{-1+\gamma}\le\operatorname{Im}z\le1$ and $|\operatorname{Re}z|\le R$. Let $m$ be the solution of \cref{def:qve-the-solution} for the variance matrix and the shift $a$. Let $\gamma,l>0$ and $K\ge0$, and suppose that the equation is linearly stable with constants $\Phi,l,K$, \cref{def:matrix-linear-stable}, at all $w$ with $\operatorname{Re}w=\operatorname{Re}z$ and $\operatorname{Im}z\le\operatorname{Im}w\le1$. Let $\lambda,\varepsilon>0$. Then, with overwhelming probability, \cref{def:overwhelming}, $|G_{kl}(z)-m_k(z)\delta_{kl}|\le\lambda$ for all $k,l$, and the errors $d_k$ at $z$, \cref{def:diagonal-error}, and the entries $G_{kl}(z)$, $k\ne l$, are at most $N^\varepsilon(N\operatorname{Im}z)^{-1/2}$. -/)
  (proof := /-- We may decrease $\lambda$ so that $\lambda\le l$ and \cref{lem:near-diagonal-of-close-qve} applies. Take a grid of $N^4+1$ points on the segment from $\operatorname{Re}z+i$ to $z$, \cref{def:vertical-grid}. By \cref{prop:errors-on-grid-of-close,lem:grid-error-power} there is a single event of overwhelming probability on which, for every point of the grid, closeness with $\lambda$ at this point implies that the errors and the off-diagonal entries there are at most $N^{\gamma/4}(N\eta)^{-1/2}\le N^{-\gamma/4}$. On this event closeness with $\lambda$ at a point of the grid implies closeness with $\lambda/2$ at the same point, by stability, and closeness with $\lambda$ at the next point, by \cref{lem:green-sub-solution-lipschitz}. At $\operatorname{Re}z+i$ use \cref{prop:close-at-height-one}. The bounds of the errors follow from \cref{prop:errors-on-grid-of-close} for the single point $z$. -/)
  (latexEnv := "theorem")]
theorem overwhelminglyLikely_close_of_stable [∀ i, Nonempty (n i)] (ha : ∀ i k, |a i k| ≤ a₀)
    (hz : ∀ i, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ (z i).im) (hz1 : ∀ i, (z i).im ≤ 1)
    {R l₁ ε : ℝ} (hR : ∀ i, |(z i).re| ≤ R) (hl₁ : 0 < l₁) (hK : 0 ≤ K)
    (hst : ∀ i, ∀ w : ℂ, w.re = (z i).re → (z i).im ≤ w.im → w.im ≤ 1 →
      IsLinearlyStable (varianceMatrix (H i) (P i)) (a i) Φ l₁ K w)
    (hlam : 0 < lam) (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦ {ω | (∀ k l,
      ‖(greenFunction (A i ω) (z i) - diagonal (QVE.solution
        (varianceMatrix (H i) (P i)).toKernel (a i) (z i))) k l‖ ≤ lam) ∧
      (∀ k, ‖diagonalError (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) k‖ ≤
        (Fintype.card (n i) : ℝ) ^ ε * (√(Fintype.card (n i) * (z i).im))⁻¹) ∧
      ∀ k l, k ≠ l → ‖greenFunction (A i ω) (z i) k l‖ ≤
        (Fintype.card (n i) : ℝ) ^ ε * (√(Fintype.card (n i) * (z i).im))⁻¹} := by
  obtain ⟨K₂, l₂, hK₂, hl₂, hKl₂, hnear⟩ := exists_forall_isNearDiagonal.{u} Φ (R + 1) a₀ C
  have hz0 (i : ι) : 0 < (z i).im := (inv_sqrt_mul_le Fintype.card_pos (hz i)).1
  set l := min lam (min l₁ l₂)
  have hl : 0 < l := by positivity
  let M (i : ι) := Fintype.card (n i) ^ 4
  let Z (i : ι) (j : Fin (M i + 1)) := gridPoint (z i) (M i) j
  have hZ (i : ι) (j : Fin (M i + 1)) := gridPoint_im_mem (hz1 i) (Nat.lt_succ_iff.1 j.isLt)
  have hZ0 (i : ι) (j : Fin (M i + 1)) : 0 < (Z i j).im := (hz0 i).trans_le (hZ i j).1
  have hB (i : ι) (j : Fin (M i + 1)) := hst i (Z i j) (gridPoint_re _ _ _) (hZ i j).1 (hZ i j).2
  have hZR (i : ι) (j : Fin (M i + 1)) : ‖Z i j‖ ≤ R + 1 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos (hZ0 i j), gridPoint_re]
    exact add_le_add (hR i) (hZ i j).2
  have hgrid {ε' : ℝ} (hε' : 0 < ε') := overwhelminglyLikely_forall_errors_le_of_close
    hW hC hμ hA hγ (Z := Z) (c := 5)
    (K := K₂) (lam := l) (Φ := Φ) (by
      filter_upwards [eventually_le_size (fun i ↦ Fintype.card (n i)) 2] with i hi
      rw [Fintype.card_fin, show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      push_cast [M]
      have h4 := pow_le_pow_left₀ (by norm_num) hi 4
      nlinarith [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (Fintype.card (n i) : ℝ) ^ 4)])
    (fun i j ↦ (hz i).trans (hZ i j).1) hZ0
    (fun i j ↦ (hZ i j).2) (fun i j ↦ (hB i j).isBoundedSolution (hZ0 i j)) hK₂ hl₂.le hKl₂
    (fun i j ω hω ↦ hnear (varianceMatrix_nonneg _ _) (hC i) (ha i) (hZR i j)
      ((hB i j).isBoundedSolution (hZ0 i j)) fun k l ↦
        (hω k l).trans ((min_le_right _ _).trans (min_le_right _ _))) hε'
  have hstart := overwhelminglyLikely_norm_sub_solution_le_of_im_eq_one
    (z := fun i ↦ gridPoint (z i) (M i) 0) (R := R) hW hC hμ hA ha hl
    (fun i ↦ by simp [gridPoint_im]) fun i ↦ by
      rw [gridPoint_re]
      exact hR i
  refine (((hgrid (show 0 < γ / 4 by positivity)).inter hstart).inter (hgrid hε)).mono_eventually ?_
  filter_upwards [eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) ((K + 1) * (2 / l))
    (show -(γ / 4) < 0 by linarith), eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i))
    (4 / l) (show (-2 : ℝ) < 0 by norm_num)] with i h1 h2 ω ⟨⟨hω, hω0⟩, hω'⟩
  have hN : (1 : ℝ) ≤ Fintype.card (n i) := by exact_mod_cast Fintype.card_pos
  have hM : M i ≠ 0 := pow_ne_zero 4 Fintype.card_ne_zero
  rw [Real.rpow_zero] at h1 h2
  have hx' : (K + 1) * (Fintype.card (n i) : ℝ) ^ (-(γ / 4)) ≤ l / 2 := by
    rw [mul_right_comm, ← mul_div_assoc, div_le_one₀ hl] at h1
    linarith
  have key := norm_sub_le_of_grid ((hW i).isHermitian_of_eq (hA i) ω) (hz0 i) (hz1 i) hM (lam := l)
    (two_mul_inv_div_le hN hl hγ (hz i) h2) hω0 fun j hj hcl ↦ by
      obtain ⟨hd, hoff⟩ := hω ⟨j, Nat.lt_succ_of_le hj⟩ hcl
      exact norm_sub_le_half_of_errors hK (rpow_mul_inv_sqrt_le (Fintype.card_pos (α := n i))
        ((hz i).trans (gridPoint_im_mem (hz1 i) hj).1)) (by positivity) hx'
        ((hB i ⟨j, Nat.lt_succ_of_le hj⟩).norm_sub_le ((hW i).isHermitian_of_eq (hA i) ω) hd
          fun k ↦ by simpa using (hcl k k).trans ((min_le_right _ _).trans (min_le_left _ _))) hoff
  have h3 := hω' ⟨M i, Nat.lt_succ_self _⟩
  simp only [Z, gridPoint_self (z i) hM] at h3
  exact ⟨fun k l ↦ (key k l).trans (min_le_left _ _), h3 key⟩

end Errors

end RandomMatrix

end

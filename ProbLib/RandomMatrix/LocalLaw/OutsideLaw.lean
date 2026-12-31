/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.QVE.DiagonalError
public import ProbLib.QVE.Existence
public import ProbLib.QVE.LinearStability
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.Analysis.Stieltjes.Basic
import ProbLib.Probability.Kernel.MatrixReversible
import ProbLib.Probability.StochasticDomination.Indicator
import ProbLib.QVE.Finite
import ProbLib.QVE.Measure
import ProbLib.QVE.StabilityOutside
import ProbLib.RandomMatrix.LocalLaw.Continuity
import ProbLib.RandomMatrix.LocalLaw.ErrorBounds
import ProbLib.RandomMatrix.LocalLaw.LinearStability
import ProbLib.RandomMatrix.LocalLaw.SelfConsistent
import ProbLib.RandomMatrix.Model.Independence

/-!
# The local law away from the spectrum

Let `H` be a Wigner-type matrix of dimension `N` whose variances are at most `C / N`, and let `m` be the
solution of the quadratic vector equation for the variance matrix. The density of states is supported in
`[-2 √C, 2 √C]`. We prove the local law at spectral parameters with `2 √C + 1 ≤ ‖z‖ ≤ R` and
`N ^ (-1 + γ) ≤ Im z`. No lower bound for the variances is needed, and no bound for `m` on the
spectrum. In particular the theorems hold uniformly for all multiples `t H` with `|t| ≤ 1`.

There are two forms. The errors `(N Im z) ^ (-1 / 2)` are those of the bulk. Since the average of `Im m` is of
order `Im z` here, they improve to `N ^ (-1 / 2) + (N Im z) ^ (-3 / 4)` for `Im z ≤ 1`. The improved form
is precise enough to exclude eigenvalues.

## Main statements

* `RandomMatrix.stochDominated_norm_sub_solution_of_le_norm`: the entrywise law.
* `RandomMatrix.stochDominated_norm_sub_solution_of_le_norm_improved`,
  `RandomMatrix.stochDominated_norm_average_sub_solution_of_le_norm`: the improved laws.

## Tags

random matrix, local law, Green function, Wigner-type matrix
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open QVE (IsLinearlyStable diagonalError isPerturbedSolution_greenFunction)
open scoped Topology

namespace RandomMatrix

universe u

/-! ### The equation away from the spectrum -/

/-- The measures that generate the solution are supported in `[-2 √C, 2 √C]`. -/
private theorem ae_norm_le {m : Type*} [Fintype m] [MeasurableSpace m]
    [DiscreteMeasurableSpace m] {s : Matrix m m ℝ} {C : ℝ} (hs : ∀ i j, 0 ≤ s i j)
    (hC : IsFlat s C) (x : m) :
    ∀ᵐ t : ℝ ∂QVE.spectralMeasure s.toKernel 0 x, ‖(t : ℂ)‖ ≤ 2 * √C := by
  have h1 := QVE.spectralMeasure_compl_Icc (κ := s.toKernel) (a := 0) (A := 0) (M := C)
    measurable_zero (by simp) (fun i ↦ by
      rw [Matrix.measureReal_toKernel_univ hs]; exact hC.sum_le i) x
  rw [zero_add] at h1
  filter_upwards [compl_mem_ae_iff.2 h1] with t ht
  rw [compl_compl] at ht
  rw [Complex.norm_real]
  exact abs_le.2 ht

/-- Points at distance one from `[-2 √C, 2 √C]`, for the measures that generate the solution. -/
private theorem ae_one_le_norm_sub {m : Type*} [Fintype m] [MeasurableSpace m]
    [DiscreteMeasurableSpace m] {s : Matrix m m ℝ} {C : ℝ} {z : ℂ} (hs : ∀ i j, 0 ≤ s i j)
    (hC : IsFlat s C) (hz : 2 * √C + 1 ≤ ‖z‖) (x : m) :
    ∀ᵐ t : ℝ ∂QVE.spectralMeasure s.toKernel 0 x, 1 ≤ ‖(t : ℂ) - z‖ := by
  filter_upwards [ae_norm_le hs hC x] with t h2
  linarith [norm_sub_norm_le z (t : ℂ), norm_sub_rev z (t : ℂ)]

/-- **Linear stability away from the spectrum.** The constants depend only on the bound `C` of the variances.
No lower bound for the variances is needed. -/
@[blueprint "lem:matrix-stability-away"
  (title := /-- Linear stability away from the spectrum -/)
  (statement := /-- For every $C$ there are $\lambda>0$ and $K\ge0$ with the following property. Let $s$ be a symmetric $N\times N$ matrix, $N\ge1$, with $0\le s_{ij}\le C/N$, let $\operatorname{Im}z>0$ and $|z|\ge2\sqrt C+1$. Then the equation without shift is linearly stable at $z$ with constants $1,\lambda,K$, \cref{def:matrix-linear-stable}. -/)
  (proof := /-- The measures of the solution $m$ are supported in $[-2\sqrt C,2\sqrt C]$, \cref{thm:qve-support}, at distance at least $1$ from $z$, hence $|m|\le1$. Apply \cref{thm:qve-stability-outside,thm:qve-averaged-stability-outside} to the diagonal of $G$, \cref{lem:green-diagonal-perturbed}. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = translation of the stability theorems to matrices
theorem exists_forall_isLinearlyStable_of_le_norm (C : ℝ) : ∃ lam K : ℝ, 0 < lam ∧ 0 ≤ K ∧
    ∀ {m : Type u} [Fintype m] [DecidableEq m] [Nonempty m]
      [MeasurableSpace m] [DiscreteMeasurableSpace m] {s : Matrix m m ℝ} {z : ℂ},
      (∀ i j, 0 ≤ s i j) → IsFlat s C → (∀ i j, s i j = s j i) → 0 < z.im → 2 * √C + 1 ≤ ‖z‖ →
      IsLinearlyStable s 0 1 lam K z := by
  obtain ⟨l₁, C₁, hl₁, hC₁, hst⟩ := QVE.exists_forall_norm_sub_le_of_le_dist.{u} C.toNNReal 0 1
  obtain ⟨l₂, C₂, hl₂, hC₂, hav⟩ := QVE.exists_forall_norm_integral_sub_le_of_le_dist.{u}
    C.toNNReal 0 1
  refine ⟨min l₁ l₂, C₁ + C₂, by positivity, by positivity,
    fun {m _ _ _ _ _ s z} hs hC hsymm hz hR ↦ ?_⟩
  have hS := QVE.isProfile_card_mul_of_le_div_card hs hC hsymm
  have hd := ae_one_le_norm_sub hs hC hR
  have hb := QVE.isBoundedSolution_extendedSolution_of_le_dist (κ := s.toKernel) (a := 0)
    measurable_zero hz.le one_pos hd
  have h2 := @hst m _ (uniformOn Set.univ) _ (fun i j ↦ Fintype.card m * s i j) 0 z
  have h3 := @hav m _ (uniformOn Set.univ) _ (fun i j ↦ Fintype.card m * s i j) 0 z
  simp only [QVE.profileKernel_uniformOn] at h2 h3
  rw [inv_one] at hb
  rw [QVE.extendedSolution_of_im_pos measurable_zero hz] at hb h2 h3
  refine ⟨hb.norm_le, fun {A D} hA he hcl k ↦ ?_, fun {w B} hw ↦ ?_⟩
  · have hD : 0 ≤ D := (norm_nonneg _).trans (he k)
    refine (h2 hS measurable_zero (by simp) hz.le one_pos le_rfl hd hb.norm_le
      (isPerturbedSolution_greenFunction hs hA hz) he (fun x ↦ ?_) k).trans ?_
    · simpa using (hcl x).trans (min_le_left _ _)
    · rw [one_pow, div_one]
      gcongr
      linarith
  · obtain ⟨t, -, ht, h⟩ := h3 hS measurable_zero (by simp) hz.le one_pos le_rfl hd hb.norm_le
      .of_discrete fun k ↦ (hw k).trans (le_abs_self B)
    refine ⟨t, fun k ↦ (ht k).trans (by rw [one_pow, div_one]; gcongr; linarith),
      fun {A D} hA he hcl ↦ ?_⟩
    have h4 := h (isPerturbedSolution_greenFunction hs hA hz) he fun x ↦ by
      simpa using (hcl x).trans (min_le_right _ _)
    simp only [integral_uniformOn_univ, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast] at h4
    refine h4.trans ?_
    rw [one_pow, div_one, ← mul_assoc]
    gcongr
    linarith

/-- Away from the spectrum the average of the imaginary part of the solution is at most `Im z`. -/
@[blueprint "lem:average-im-away"
  (title := /-- The imaginary part away from the spectrum -/)
  (statement := /-- Let $0\le s_{ij}\le C/N$ with the empty average taken as zero. Let $\operatorname{Im}z>0$ and $|z|\ge2\sqrt C+1$. Then $\frac1N\sum_a\operatorname{Im}m_a(z)\le\operatorname{Im}z$ for the solution of \cref{def:qve-the-solution}. -/)
  (proof := /-- $\operatorname{Im}m_a(z)=\int\frac{\operatorname{Im}z}{|t-z|^2}\rho_a(dt)$ for a probability measure $\rho_a$, \cref{thm:qve-representation}, that is supported in $[-2\sqrt C,2\sqrt C]$, \cref{thm:qve-support}, where $|t-z|\ge1$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = elementary bound from the integral representation
theorem average_im_solution_le_im {m : Type*} [Fintype m] [MeasurableSpace m]
    [DiscreteMeasurableSpace m] {s : Matrix m m ℝ} {C : ℝ} {z : ℂ}
    (hs : ∀ i j, 0 ≤ s i j) (hC : IsFlat s C) (hz : 0 < z.im) (hR : 2 * √C + 1 ≤ ‖z‖) :
    (Fintype.card m : ℝ)⁻¹ * ∑ a, (QVE.solution s.toKernel 0 z a).im ≤ z.im := by
  rcases isEmpty_or_nonempty m with hempty | hne
  · simpa [univ_eq_empty] using hz.le
  have hN : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  rw [inv_mul_le_iff₀ hN, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun a _ ↦ ?_
  rw [← QVE.resolventTransform_spectralMeasure measurable_zero hz a, im_resolventTransform]
  refine (integral_mono_of_nonneg (.of_forall fun x ↦ by positivity) (integrable_const z.im)
    ((ae_one_le_norm_sub hs hC hR a).mono fun x hx ↦ ?_)).trans_eq (by simp)
  have h1 : ‖(x : ℂ) - z‖ ^ 2 = (x - z.re) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  refine div_le_self hz.le ?_
  rw [← h1]
  exact one_le_pow₀ hx

/-- Away from the spectrum the average of the imaginary part of the solution is at least of order
`Im z / ‖z‖ ^ 2`. -/
@[blueprint "lem:average-im-away-ge"
  (title := /-- Lower bound for the imaginary part away from the spectrum -/)
  (statement := /-- In the situation of \cref{lem:average-im-away} with $N\ge1$, $\frac{\operatorname{Im}z}{4|z|^2}\le\frac1N\sum_a\operatorname{Im}m_a(z)$. -/)
  (proof := /-- Use the integral of \cref{lem:average-im-away}, where $|t|\le2\sqrt C\le|z|$ and hence $|t-z|\le2|z|$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = elementary bound from the integral representation
theorem im_div_le_average_im_solution {m : Type*} [Fintype m] [Nonempty m] [MeasurableSpace m]
    [DiscreteMeasurableSpace m] {s : Matrix m m ℝ} {C : ℝ} {z : ℂ}
    (hs : ∀ i j, 0 ≤ s i j) (hC : IsFlat s C) (hz : 0 < z.im) (hR : 2 * √C + 1 ≤ ‖z‖) :
    z.im / (4 * ‖z‖ ^ 2) ≤
      (Fintype.card m : ℝ)⁻¹ * ∑ a, (QVE.solution s.toKernel 0 z a).im := by
  have hN : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  rw [le_inv_mul_iff₀ hN, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun a _ ↦ ?_
  rw [← QVE.resolventTransform_spectralMeasure measurable_zero hz a, im_resolventTransform]
  refine (by simp : _ = ∫ _, z.im / (4 * ‖z‖ ^ 2) ∂QVE.spectralMeasure s.toKernel 0 a).le.trans
    (integral_mono_ae (integrable_const _) ?_ ?_)
  · simpa only [RCLike.im_eq_complex_im, Complex.im_resolvent_real] using
      (integrable_resolvent_of_im_ne_zero (μ := QVE.spectralMeasure s.toKernel 0 a) hz.ne').im
  filter_upwards [ae_norm_le hs hC a] with x hx
  have h1 : ‖(x : ℂ) - z‖ ^ 2 = (x - z.re) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have h2 : ‖(x : ℂ) - z‖ ≤ 2 * ‖z‖ := by linarith [norm_sub_le (x : ℂ) z]
  refine div_le_div_of_nonneg_left hz.le (by positivity) ?_
  rw [← h1]
  exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (by ring)

/-- Away from the spectrum the solution is Lipschitz continuous with constant `1`. -/
@[blueprint "lem:solution-lipschitz-away"
  (title := /-- Lipschitz bound away from the spectrum -/)
  (statement := /-- Let $0\le s_{ij}\le C/N$ and let $\operatorname{Im}z,\operatorname{Im}z'>0$ and $|z|,|z'|\ge2\sqrt C+1$. Then $|m_a(z)-m_a(z')|\le|z-z'|$ for the solution of \cref{def:qve-the-solution}. -/)
  (proof := /-- $m_a(z)-m_a(z')=\int\frac{z-z'}{(t-z)(t-z')}\rho_a(dt)$ for a probability measure $\rho_a$, \cref{thm:qve-representation}, that is supported in $[-2\sqrt C,2\sqrt C]$, \cref{thm:qve-support}, where $|t-z|,|t-z'|\ge1$. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = elementary bound from the integral representation
theorem norm_solution_sub_le_of_le_norm {m : Type*} [Fintype m] [MeasurableSpace m]
    [DiscreteMeasurableSpace m] {s : Matrix m m ℝ} {C : ℝ} {z z' : ℂ} (hs : ∀ i j, 0 ≤ s i j)
    (hC : IsFlat s C) (hz : 0 < z.im) (hz' : 0 < z'.im) (hR : 2 * √C + 1 ≤ ‖z‖)
    (hR' : 2 * √C + 1 ≤ ‖z'‖) (a : m) :
    ‖QVE.solution s.toKernel 0 z a - QVE.solution s.toKernel 0 z' a‖ ≤ ‖z - z'‖ := by
  rw [← QVE.resolventTransform_spectralMeasure measurable_zero hz a,
    ← QVE.resolventTransform_spectralMeasure measurable_zero hz' a, resolventTransform_apply,
    resolventTransform_apply, ← integral_sub (integrable_resolvent_of_im_ne_zero hz.ne')
      (integrable_resolvent_of_im_ne_zero hz'.ne')]
  refine (norm_integral_le_of_norm_le_const (C := ‖z - z'‖) ?_).trans_eq (by simp)
  filter_upwards [ae_one_le_norm_sub hs hC hR a, ae_one_le_norm_sub hs hC hR' a] with t h1 h2
  have h3 : (t : ℂ) - z ≠ 0 := norm_pos_iff.1 (by linarith)
  have h4 : (t : ℂ) - z' ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [Complex.resolvent_real_eq_inv, Complex.resolvent_real_eq_inv,
    inv_sub_inv h3 h4, sub_sub_sub_cancel_left, norm_div, norm_mul]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le h1 h2)

/-! ### The law -/

section Family

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {z : ι → ℂ}
  {C R γ : ℝ} {μ : ℕ → ℝ}

variable [∀ i, Nonempty (n i)] (hW : ∀ i, IsWignerType (H i) (P i))
  (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
  (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ) (hγ : 0 < γ)
  (hz : ∀ i, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ (z i).im) (hz1 : ∀ i, (z i).im ≤ 1)
  (hR₀ : ∀ i, 2 * √C + 1 ≤ ‖z i‖) (hR : ∀ i, ‖z i‖ ≤ R)

include hW hC hz hR₀ in
/-- The equation is linearly stable on the vertical line from `z` up to height `1`. -/
private theorem exists_isLinearlyStable_above : ∃ lam K : ℝ, 0 < lam ∧ 0 ≤ K ∧
    ∀ i, ∀ w : ℂ, w.re = (z i).re → (z i).im ≤ w.im → w.im ≤ 1 →
      IsLinearlyStable (varianceMatrix (H i) (P i)) 0 1 lam K w := by
  obtain ⟨lam, K, hlam, hK, hst⟩ := exists_forall_isLinearlyStable_of_le_norm.{u} C
  refine ⟨lam, K, hlam, hK, fun i w hw h1 _ ↦ ?_⟩
  have hz0 : 0 < (z i).im := (inv_sqrt_mul_le Fintype.card_pos (hz i)).1
  refine hst (varianceMatrix_nonneg (H i) (P i)) (hC i) (hW i).varianceMatrix_comm
    (hz0.trans_le h1) ((hR₀ i).trans ?_)
  rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq, hw]
  gcongr

include hW hC hμ hγ hz hz1 hR₀ hR in
/-- **From the errors to the entries, away from the spectrum.** If the errors in the equation and the off-diagonal
entries of `G` are of size `Ψ`, then so are all entries of `G - diag m`. -/
@[blueprint "lem:entries-of-errors-away"
  (title := /-- From the errors to the entries away from the spectrum -/)
  (statement := /-- Consider a family of random matrices of Wigner type, \cref{def:wigner-type}, with variances at most $C/N$ and uniform relative moment bounds, \cref{def:relative-moment-bounds}, and $N^{-1+\gamma}\le\operatorname{Im}z\le1$, $2\sqrt C+1\le|z|\le R$. If the errors of \cref{def:diagonal-error} and the off-diagonal entries of $G(z)$ are $\prec\Psi$, \cref{def:stoch-dominated}, then $|G_{kl}(z)-m_k(z)\delta_{kl}|\prec\Psi$ for all $k,l$. -/)
  (proof := /-- $G$ is close to $\operatorname{diag}m$ with overwhelming probability, \cref{thm:continuity-of-stable}. Use \cref{lem:matrix-stability-away,lem:entries-of-stable}. -/)
  (latexEnv := "lemma")]
-- leanbrowse: supporting = stability in the language of stochastic domination
theorem stochDominated_norm_sub_solution_of_errors {Ψ : ι → ℝ} (hΨ : ∀ i, 0 ≤ Ψ i)
    (hd : StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖diagonalError (varianceMatrix (H q.1) (P q.1)) 0 (H q.1 ω) (z q.1) q.2‖)
      fun q _ ↦ Ψ q.1)
    (hoff : StochDominated (fun q : Σ i, {x : n i × n i // x.1 ≠ x.2} ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖greenFunction (H q.1 ω) (z q.1) q.2.val.1 q.2.val.2‖) fun q _ ↦ Ψ q.1) :
    StochDominated (fun q : Σ i, n i × n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖(greenFunction (H q.1 ω) (z q.1) - diagonal (QVE.solution
        (varianceMatrix (H q.1) (P q.1)).toKernel 0 (z q.1))) q.2.1 q.2.2‖) fun q _ ↦ Ψ q.1 := by
  obtain ⟨l₁, K₁, hl₁, hK₁, hst⟩ := exists_isLinearlyStable_above hW hC hz hR₀
  have hE := overwhelminglyLikely_close_of_stable hW hC hμ (fun i ω ↦ eq_sub_diagonal_zero (H i ω))
    hγ (a₀ := 0) (by simp) hz hz1 (fun i ↦ (Complex.abs_re_le_norm _).trans (hR i)) hl₁ hK₁ hst hl₁
    one_pos
  exact stochDominated_norm_sub_diagonal_of_stable (z := z)
    (m := fun i ↦ QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i)) (Ψ := Ψ) hK₁ hΨ hE
    (fun i ω hω D hD ↦ (hst i (z i) rfl le_rfl (hz1 i)).norm_sub_le ((hW i).isHermitian ω) hD
      fun k ↦ by simpa using hω.1 k k) hd hoff

include hW hC hμ hγ hz hR₀ hR in
/-- **Entrywise local law away from the spectrum.** Consider Wigner-type matrices of dimension `N` with
variances at most `C / N` and uniform relative moment bounds, and spectral parameters with
`N ^ (-1 + γ) ≤ Im z` and `2 √C + 1 ≤ ‖z‖ ≤ R`. The entries of `G - diag m` are of size
`(N Im z) ^ (-1 / 2)`. The entries are part of the index. -/
@[blueprint "thm:local-law-away"
  (title := /-- Entrywise local law away from the spectrum -/)
  (statement := /-- Let $\gamma>0$. Consider a family of random matrices $H$ of Wigner type, \cref{def:wigner-type}, of dimension $N\ge1$ with variances at most $C/N$ and uniform relative moment bounds, \cref{def:relative-moment-bounds}, and spectral parameters with $\operatorname{Im}z\ge N^{-1+\gamma}$ and $2\sqrt C+1\le|z|\le R$. Let $m$ be the solution of \cref{def:qve-the-solution} for the variance matrix. Then $|G_{kl}(z)-m_k(z)\delta_{kl}|\prec(N\operatorname{Im}z)^{-1/2}$ for all $k,l$, in the sense of \cref{def:stoch-dominated}. -/)
  (proof := /-- For all $w$ on the segment from $z$ up to height $1$, $|w|\ge|z|\ge2\sqrt C+1$, so the equation is linearly stable at $w$, \cref{lem:matrix-stability-away}. Apply \cref{thm:local-law-linear-stable-entrywise}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_norm_sub_solution_of_le_norm :
    StochDominated (fun q : Σ i, n i × n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖(greenFunction (H q.1 ω) (z q.1) - diagonal (QVE.solution
        (varianceMatrix (H q.1) (P q.1)).toKernel 0 (z q.1))) q.2.1 q.2.2‖)
      fun q _ ↦ (√(Fintype.card (n q.1) * (z q.1).im))⁻¹ := by
  obtain ⟨l₁, K₁, hl₁, hK₁, hst⟩ := exists_isLinearlyStable_above hW hC hz hR₀
  exact stochDominated_norm_greenFunction_sub_solution_of_isLinearlyStable
    (ι := Σ i, n i × n i) (P := fun q ↦ P q.1) (n := fun q ↦ n q.1) (H := fun q ↦ H q.1)
    (A := fun q ↦ H q.1) (a := fun _ ↦ 0) (z := fun q ↦ z q.1)
    (fun q ↦ hW q.1) (fun q ↦ hC q.1) (fun q ↦ hμ q.1)
    (fun q ω ↦ eq_sub_diagonal_zero (H q.1 ω)) (a₀ := 0) (by simp) hγ (fun q ↦ hz q.1)
    (fun q ↦ (Complex.abs_re_le_norm _).trans (hR q.1)) hl₁ hK₁ (fun q ↦ hst q.1)
    (fun q ↦ q.2.1) fun q ↦ q.2.2

/-- The improved size of the errors, `max {N ^ (-1 / 2), x ^ (-3 / 4)}` with `x = N η`. It is used for `N ≥ 1`
and `η > 0`. -/
@[blueprint "def:outside-error-size"
  (title := /-- The size of the errors away from the spectrum -/)
  (statement := /-- For $N\in\mathbb N$ and $\eta\in\mathbb R$ let $\Psi=\max\{N^{-1/2},(N\eta)^{-3/4}\}$. -/)]
noncomputable def outsideErrorSize (N : ℕ) (η : ℝ) : ℝ := max (√N)⁻¹ ((N * η) ^ (-(3 / 4) : ℝ))

private theorem outsideErrorSize_bounds {N : ℕ} {η : ℝ} (hN : 0 < N)
    (hη : (N : ℝ) ^ (-1 + γ) ≤ η) (hγ1 : γ ≤ 2 / 3) :
    outsideErrorSize N η ≤ (N : ℝ) ^ (-(3 / 4 * γ)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have h1 := Real.rpow_le_mul_of_rpow_neg_one_add_le hN0 hη
  refine max_le ?_ ?_
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  · refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul hN0.le]
    congr 1; ring

/-- The error bounds for `Ψ = x ^ (-1 / 2)` are of the improved size. -/
private theorem sqrt_div_add_le {N : ℕ} {η v : ℝ} (hN : 0 < N) (hη : 0 < η) (hv : v ≤ η) :
    √((v + (√(N * η))⁻¹) / (N * η)) + (√N)⁻¹ ≤ 3 * outsideErrorSize N η := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hx : 0 < N * η := by positivity
  have h1 : √((v + (√(N * η))⁻¹) / (N * η)) ≤ (√N)⁻¹ + (N * η) ^ (-(3 / 4) : ℝ) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have e1 : ((N * η) ^ (-(3 / 4) : ℝ)) ^ 2 = (√(N * η))⁻¹ / (N * η) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
        ← Real.rpow_sub_one hx.ne']
      norm_num
    have e2 : (√(N : ℝ))⁻¹ ^ 2 = η / (N * η) := by
      rw [inv_pow, Real.sq_sqrt hN0.le]
      field_simp
    have e3 : 0 ≤ (√(N : ℝ))⁻¹ * (N * η) ^ (-(3 / 4) : ℝ) := by positivity
    rw [add_sq, e1, e2, add_div]
    have e4 : v / (N * η) ≤ η / (N * η) := by gcongr
    linarith
  have h2 : (√(N : ℝ))⁻¹ ≤ outsideErrorSize N η := le_max_left _ _
  have h3 : (N * η) ^ (-(3 / 4) : ℝ) ≤ outsideErrorSize N η := le_max_right _ _
  linarith

include hW hC hμ hγ hz hR₀ hR in
/-- The errors are of the improved size. -/
private theorem stochDominated_errors_improved :
    StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖diagonalError (varianceMatrix (H q.1) (P q.1)) 0 (H q.1 ω) (z q.1) q.2‖)
      (fun q _ ↦ outsideErrorSize (Fintype.card (n q.1)) (z q.1).im) ∧
    StochDominated (fun q : Σ i, {x : n i × n i // x.1 ≠ x.2} ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖greenFunction (H q.1 ω) (z q.1) q.2.val.1 q.2.val.2‖)
      fun q _ ↦ outsideErrorSize (Fintype.card (n q.1)) (z q.1).im := by
  obtain ⟨l₁, K₁, -, -, hst⟩ := exists_forall_isLinearlyStable_of_le_norm.{u} C
  have hz0 (i : ι) : 0 < (z i).im := (inv_sqrt_mul_le Fintype.card_pos (hz i)).1
  have hm (i : ι) := (hst (varianceMatrix_nonneg _ _) (hC i) (hW i).varianceMatrix_comm (hz0 i)
      (hR₀ i)).isBoundedSolution (hz0 i)
  have h1 := stochDominated_norm_sub_solution_of_le_norm hW hC hμ hγ hz hR₀ hR
  have hΨ₂ (i : ι) := (inv_sqrt_mul_le (Fintype.card_pos (α := n i)) (hz i)).2
  have hO (i : ι) : 0 ≤ outsideErrorSize (Fintype.card (n i)) (z i).im :=
    (by positivity : (0 : ℝ) ≤ (√(Fintype.card (n i)))⁻¹).trans (le_max_left _ _)
  have hle (i : ι) := sqrt_div_add_le (Fintype.card_pos (α := n i)) (hz0 i)
    (average_im_solution_le_im (varianceMatrix_nonneg (H i) (P i)) (hC i) (hz0 i) (hR₀ i))
  constructor
  · refine (stochDominated_norm_diagonalError_of_close (ι := Σ i, n i) (P := fun q ↦ P q.1)
      (n := fun q ↦ n q.1) (H := fun q ↦ H q.1) (z := fun q ↦ z q.1)
      (m := fun q ↦ QVE.solution (varianceMatrix (H q.1) (P q.1)).toKernel 0 (z q.1))
      (Ψ := fun q ↦ (√(Fintype.card (n q.1) * (z q.1).im))⁻¹) (c := γ / 2)
      (fun q ↦ hW q.1) (fun q ↦ hC q.1) (fun q ↦ hμ q.1)
      (fun q ω ↦ eq_sub_diagonal_zero (H q.1 ω)) (a₀ := 0) (by simp) hγ (fun q ↦ hz q.1)
      (fun q ↦ hR q.1) (fun q ↦ hm q.1) (half_pos hγ) (fun q ↦ by positivity) (fun q ↦ hΨ₂ q.1)
     
      (h1.comp fun q : Σ q : Σ i, n i, n q.1 × n q.1 ↦ ⟨q.1.1, q.2⟩)
      fun q ↦ q.2).mono_const (c := 3) (by norm_num)
      (fun q ω ↦ hO q.1) fun q ω ↦ hle q.1
  · refine (stochDominated_norm_greenFunction_of_close
      (ι := Σ i, {x : n i × n i // x.1 ≠ x.2}) (P := fun q ↦ P q.1)
      (n := fun q ↦ n q.1) (H := fun q ↦ H q.1) (z := fun q ↦ z q.1)
      (m := fun q ↦ QVE.solution (varianceMatrix (H q.1) (P q.1)).toKernel 0 (z q.1))
      (Ψ := fun q ↦ (√(Fintype.card (n q.1) * (z q.1).im))⁻¹) (c := γ / 2)
      (fun q ↦ hW q.1) (fun q ↦ hC q.1) (fun q ↦ hμ q.1)
      (fun q ω ↦ eq_sub_diagonal_zero (H q.1 ω)) (a₀ := 0) (by simp) hγ (fun q ↦ hz q.1)
      (fun q ↦ hR q.1) (fun q ↦ hm q.1) (half_pos hγ) (fun q ↦ by positivity) (fun q ↦ hΨ₂ q.1)
      (h1.comp fun q : Σ q : Σ i, {x : n i × n i // x.1 ≠ x.2}, n q.1 × n q.1 ↦
        ⟨q.1.1, q.2⟩) fun q ↦ q.2.property).mono_const (c := 3) (by norm_num)
      (fun q ω ↦ hO q.1) fun q ω ↦ hle q.1

include hW hC hμ hγ hz hz1 hR₀ hR in
/-- **Improved entrywise law away from the spectrum.** In the situation of
`stochDominated_norm_sub_solution_of_le_norm`, for `Im z ≤ 1`, the entries of `G - diag m` are of size
`max {N ^ (-1 / 2), (N Im z) ^ (-3 / 4)}`. -/
@[blueprint "thm:local-law-away-improved"
  (title := /-- Improved entrywise law away from the spectrum -/)
  (statement := /-- In the situation of \cref{thm:local-law-away} let $\operatorname{Im}z\le1$. Then $|G_{kl}(z)-m_k(z)\delta_{kl}|\prec\Psi$ with $\Psi=\max\{N^{-1/2},(N\operatorname{Im}z)^{-3/4}\}$, \cref{def:outside-error-size}. -/)
  (proof := /-- Let $x=N\operatorname{Im}z$. By \cref{thm:local-law-away} the distance is $\prec x^{-1/2}$, and $\frac1N\sum_a\operatorname{Im}m_a\le\operatorname{Im}z$, because the distance of $z$ to the measures of $m$ is at least $1$. By \cref{thm:diagonal-error-of-close,thm:off-diagonal-of-close} the errors are $\prec\sqrt{(\operatorname{Im}z+x^{-1/2})/x}+N^{-1/2}\le3\Psi$. Use stability, \cref{thm:qve-stability-outside,lem:entries-of-stable}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_norm_sub_solution_of_le_norm_improved :
    StochDominated (fun q : Σ i, n i × n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖(greenFunction (H q.1 ω) (z q.1) - diagonal (QVE.solution
        (varianceMatrix (H q.1) (P q.1)).toKernel 0 (z q.1))) q.2.1 q.2.2‖)
      fun q _ ↦ outsideErrorSize (Fintype.card (n q.1)) (z q.1).im := by
  obtain ⟨hd, hoff⟩ := stochDominated_errors_improved hW hC hμ hγ hz hR₀ hR
  exact stochDominated_norm_sub_solution_of_errors hW hC hμ hγ hz hz1 hR₀ hR
    (Ψ := fun i ↦ outsideErrorSize (Fintype.card (n i)) (z i).im) (fun i ↦
      (by positivity : (0 : ℝ) ≤ (√(Fintype.card (n i)))⁻¹).trans (le_max_left _ _)) hd hoff

include hW hC hμ hγ hz hz1 hR₀ hR in
/-- **Averaged law away from the spectrum.** In the situation of
`stochDominated_norm_sub_solution_of_le_norm`, for `Im z ≤ 1`, averages of `G k k - m k` with bounded weights
are of size `max {N⁻¹, (N Im z) ^ (-3 / 2)}`. -/
@[blueprint "thm:averaged-local-law-away"
  (title := /-- Averaged law away from the spectrum -/)
  (statement := /-- In the situation of \cref{thm:local-law-away} let $\operatorname{Im}z\le1$, and let $w$ be deterministic weights with $|w_k|\le1$. Then $\bigl|\frac1N\sum_kw_k(G_{kk}(z)-m_k(z))\bigr|\prec\Psi^2$ with $\Psi=\max\{N^{-1/2},(N\operatorname{Im}z)^{-3/4}\}$, \cref{def:outside-error-size}. -/)
  (proof := /-- Apply \cref{lem:average-of-stable} with this $\Psi$. The hypotheses hold by \cref{thm:local-law-away-improved,thm:qve-averaged-stability-outside,thm:diagonal-error-of-close}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_norm_average_sub_solution_of_le_norm {w : ∀ i, n i → ℂ}
    (hw : ∀ i k, ‖w i k‖ ≤ 1) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w i k * (greenFunction (H i ω) (z i) k k -
        QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i) k)‖)
      fun i _ ↦ outsideErrorSize (Fintype.card (n i)) (z i).im ^ 2 := by
  obtain ⟨l₁, K₁, hl₁, hK₁, hst⟩ := exists_forall_isLinearlyStable_of_le_norm.{u} C
  have hz0 (i : ι) : 0 < (z i).im := (inv_sqrt_mul_le Fintype.card_pos (hz i)).1
  have hB (i : ι) := hst (varianceMatrix_nonneg _ _) (hC i) (hW i).varianceMatrix_comm (hz0 i)
    (hR₀ i)
  choose t ht hav using fun i ↦ (hB i).average (hw i)
  have hz' (i : ι) : (Fintype.card (n i) : ℝ) ^ (-1 + min γ (2 / 3)) ≤ (z i).im :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Fintype.card_pos (α := n i))
      (by linarith [min_le_left γ (2 / 3)])).trans (hz i)
  exact stochDominated_norm_average_sub_of_stable (z := z)
    (m := fun i ↦ QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i))
    (Ψ := fun i ↦ outsideErrorSize (Fintype.card (n i)) (z i).im) hW hC hμ
    (fun i ω ↦ eq_sub_diagonal_zero (H i ω)) (a₀ := 0) (by simp) hγ hz hR
    (fun i ↦ (hB i).isBoundedSolution (hz0 i)) (c := 3 / 4 * min γ (2 / 3)) (by positivity)
    (fun i ↦ le_max_left _ _)
    (fun i ↦ outsideErrorSize_bounds Fintype.card_pos (hz' i) (min_le_right _ _))
    (stochDominated_norm_sub_solution_of_le_norm_improved hW hC hμ hγ hz hz1 hR₀ hR) hl₁ ht
    (fun i ω D hD hcl ↦ hav i ((hW i).isHermitian ω) hD hcl)
    (stochDominated_errors_improved hW hC hμ hγ hz hR₀ hR).1

end Family

end RandomMatrix

end

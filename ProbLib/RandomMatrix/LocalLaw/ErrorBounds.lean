/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.NearDiagonal
public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.QVE.Defs
public import ProbLib.QVE.DiagonalError
public import ProbLib.RandomMatrix.LocalLaw.SelfConsistent
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.Probability.StochasticDomination.Indicator
import ProbLib.RandomMatrix.LocalLaw.FluctuationAveraging

/-!
# Improved error bounds from an a priori bound

Let `H` be a Wigner-type matrix of dimension `N`, `a` a deterministic real vector with bounded entries, and
`G` the Green function of `H - diag a` at `z`. Let `m` be a bounded solution of the quadratic vector
equation for the variance matrix of `H` and the shift `a`, and let `η = Im z`. Suppose that
the entries of `G - diag m` are dominated by a deterministic `Ψ ≤ N ^ (-c)`. The diagonal of `G`
solves the quadratic vector equation up to the errors `QVE.diagonalError`. This file bounds
these errors and the off-diagonal entries of `G` by `√((Im ⟨m⟩ + Ψ) / (N η)) + N ^ (-1 / 2)`, and
averages of the errors with bounded deterministic weights by `Ψ ^ 2`.

The bound `Ψ ≤ N ^ (-c)` is assumed for all members of the family, also those of small dimension. The
choice `Ψ = (N η) ^ (-1 / 2)` satisfies it with `c = γ / 2` if `η ≥ N ^ (-1 + γ)`, and it is at least
`N ^ (-1 / 2)` if `η ≤ 1`.

Together with the stability of the equation, `QVE.exists_forall_norm_sub_le_of_isPerturbedSolution`
and `QVE.exists_forall_norm_integral_sub_le`, these bounds improve the a priori bound. For the
continuity argument in `η` that provides the a priori bound, use the bounds on events in
`ProbLib.RandomMatrix.LocalLaw.SelfConsistent` with the two deterministic facts of this file.

## Main definitions

* `RandomMatrix.localLawEvent`: the event that the bounds of a local law hold at one spectral parameter.

## Main statements

* `RandomMatrix.exists_forall_isNearDiagonal`: closeness to `diag m` implies near diagonality.
* `RandomMatrix.localErrorParameter_le`: the error parameter in terms of `m`.
* `RandomMatrix.stochDominated_norm_diagonalError_of_close`: errors in the equation.
* `RandomMatrix.stochDominated_norm_greenFunction_of_close`: off-diagonal entries.
* `RandomMatrix.stochDominated_norm_average_diagonalError_of_close`: averages of the errors.
* `RandomMatrix.stochDominated_norm_sub_diagonal_of_stable`,
  `RandomMatrix.stochDominated_norm_average_sub_of_stable`: from the errors back to the entries and
  their averages, where the equation is stable.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017]

## Tags

random matrix, local law, quadratic vector equation, stochastic domination
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open QVE (diagonalError)

namespace RandomMatrix

/-- The event that all entries of `G - diag m` are at most `t`, and the average of `G k k - m k` with weights
`w` is at most `e`. Here `G` is the Green function of the random matrix `A` at `z`. For an empty index set
the first condition is empty, and the average is `0`. -/
@[blueprint "def:local-law-event"
  (title := /-- The event of the local law -/)
  (statement := /-- Let $A$ be a random $N\times N$ matrix with Green function $G$, let $m$ and $w$ be deterministic complex vectors, $z\in\mathbb C$ and $t,e\in\mathbb R$. The event of the local law with these data is that $|G_{kl}(z)-m_k\delta_{kl}|\le t$ for all $k,l$ and $\bigl|\frac1N\sum_kw_k(G_{kk}(z)-m_k)\bigr|\le e$. -/)]
def localLawEvent {Ω n : Type*} [Fintype n] [DecidableEq n] (A : Ω → Matrix n n ℂ) (m : n → ℂ)
    (z : ℂ) (w : n → ℂ) (t e : ℝ) : Set Ω :=
  {ω | (∀ k l, ‖(greenFunction (A ω) z - diagonal m) k l‖ ≤ t) ∧
    ‖(Fintype.card n : ℂ)⁻¹ * ∑ k, w k * (greenFunction (A ω) z k k - m k)‖ ≤ e}

/-- Larger bounds give a larger event. -/
-- leanbrowse: supporting = monotonicity
@[blueprint "lem:local-law-event-mono"
  (title := /-- Larger bounds in the local law -/)
  (statement := /-- The event of \cref{def:local-law-event} increases with $t$ and $e$. -/)
  (proof := /-- Immediate. -/)
  (latexEnv := "lemma")]
theorem localLawEvent_mono {Ω n : Type*} [Fintype n] [DecidableEq n] {A : Ω → Matrix n n ℂ}
    {m : n → ℂ} {z : ℂ} {w : n → ℂ} {t t' e e' : ℝ} (ht : t ≤ t') (he : e ≤ e') :
    localLawEvent A m z w t e ⊆ localLawEvent A m z w t' e' :=
  fun _ h ↦ ⟨fun k l ↦ (h.1 k l).trans ht, h.2.trans he⟩

/-- **A matrix close to the solution of the quadratic vector equation is nearly diagonal.** The
constants depend only on the bounds for the solution, for the spectral parameter, for the shift `a` and for the
variances. The constant `lam` is small enough for the theorems on events in
`ProbLib.RandomMatrix.LocalLaw.SelfConsistent`. -/
@[blueprint "lem:near-diagonal-of-close-qve"
  (title := /-- Matrices close to the solution of the equation -/)
  (statement := /-- For $\Phi,R,a_0,C\in\mathbb R$ there are $K\ge1$ and $\lambda>0$ with $32K\lambda\le1$ such that the following holds. Let $s$ be a non-negative flat matrix with constant $C$, \cref{def:flat}, let $|a_k|\le a_0$ and $|z|\le R$, and let $m$ be a bounded solution at $z$ with bound $\Phi$ for the kernel of $s$ and the shift $a$, \cref{def:qve-bounded-solution}. If $|G_{kl}-m_k\delta_{kl}|\le\lambda$ for all $k,l$, then $G$ is nearly diagonal with constants $K,\lambda$, \cref{def:near-diagonal}. -/)
  (proof := /-- By the equation $|m_k|^{-1}\le R+a_0+C\Phi$. Use \cref{lem:near-diagonal-of-close}. -/)
  (latexEnv := "lemma")]
theorem exists_forall_isNearDiagonal (Φ R a₀ C : ℝ) : ∃ K lam : ℝ, 1 ≤ K ∧ 0 < lam ∧
    32 * K * lam ≤ 1 ∧ ∀ {n : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {a : n → ℝ} {z : ℂ} {m : n → ℂ}
      {G : Matrix n n ℂ}, (∀ a b, 0 ≤ s a b) → IsFlat s C → (∀ k, |a k| ≤ a₀) → ‖z‖ ≤ R →
      QVE.IsBoundedSolution s.toKernel a Φ z m →
      (∀ k l, ‖(G - diagonal m) k l‖ ≤ lam) → G.IsNearDiagonal K lam := by
  set Φ' : ℝ := max (|Φ| + |R| + |a₀| + |C| * |Φ|) 1
  have h1 : 1 ≤ Φ' := le_max_right _ _
  have h2 : |Φ| + |R| + |a₀| + |C| * |Φ| ≤ Φ' := le_max_left _ _
  have h0 : 0 ≤ |C| * |Φ| := by positivity
  refine ⟨2 * Φ', (64 * Φ')⁻¹, by linarith, by positivity, le_of_eq (by field_simp; norm_num),
    fun {n} _ _ _ _ {s a z m G} hs hC ha hz hm h ↦ ?_⟩
  refine isNearDiagonal_of_norm_sub_diagonal_le hm.ne_zero
    (fun k ↦ (hm.norm_le k).trans ?_) (fun k ↦ ?_) h (by field_simp; norm_num)
  · linarith [le_abs_self Φ, abs_nonneg R, abs_nonneg a₀]
  have : Nonempty n := ⟨k⟩
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h3 : ‖∑ a, s k a • m a‖ ≤ |C| * |Φ| := by
    calc _ ≤ ∑ _a : n, |C| / Fintype.card n * |Φ| := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun a _ ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (hs k a)]
          refine mul_le_mul ((hC k a).trans ?_) ((hm.norm_le a).trans (le_abs_self Φ))
            (norm_nonneg _) (by positivity)
          gcongr
          exact le_abs_self C
      _ = _ := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          field_simp
  have h4 := hm.neg_inv_eq k
  rw [integral_toKernel hs] at h4
  rw [← norm_neg, h4]
  rw [Pi.zero_apply, add_zero]
  have h5 : ‖(a k : ℂ)‖ ≤ |a₀| := by
    rw [Complex.norm_real]
    exact (ha k).trans (le_abs_self a₀)
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith [le_abs_self R, abs_nonneg Φ]

/-- The error parameter of a matrix whose Green function has a diagonal close to `m`. -/
@[blueprint "lem:local-error-parameter-le"
  (title := /-- The error parameter near the solution of the equation -/)
  (statement := /-- Let $\eta=\operatorname{Im}z>0$ and $|G_{aa}-m_a|\le x$ for all $a$, where $G$ is the Green function of $A$ at $z$. Then the quantity of \cref{def:local-error-parameter} satisfies $\Theta(A,z)\le\Bigl(\frac{\operatorname{Im}\langle m\rangle+x}{N\eta}\Bigr)^{1/2}+\frac1{\sqrt N}$. -/)
  (proof := /-- $\operatorname{Im}\langle G\rangle\le\operatorname{Im}\langle m\rangle+x$. -/)
  (latexEnv := "lemma")]
theorem localErrorParameter_le {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {z : ℂ}
    {m : n → ℂ} {x : ℝ} (hz : 0 < z.im) (h : ∀ a, ‖greenFunction A z a a - m a‖ ≤ x) :
    localErrorParameter A z ≤
      √(((Fintype.card n : ℝ)⁻¹ * ∑ a, (m a).im + x) / (Fintype.card n * z.im)) +
        (√(Fintype.card n))⁻¹ := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp [localErrorParameter]
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ a, (greenFunction A z a a).im ≤ ∑ a, (m a).im + Fintype.card n * x := by
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun a _ ↦ ?_
    have := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (h a))
    rw [Complex.sub_im] at this
    linarith
  unfold localErrorParameter
  gcongr
  calc _ ≤ (Fintype.card n : ℝ)⁻¹ * (∑ a, (m a).im + Fintype.card n * x) := by gcongr
    _ = _ := by field_simp

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] {H A : ∀ i, Ω i → Matrix (n i) (n i) ℂ}
  {a : ∀ i, n i → ℝ} {z : ι → ℂ} {m : ∀ i, n i → ℂ} {C Φ R a₀ c γ : ℝ} {μ : ℕ → ℝ} {Ψ : ι → ℝ}

variable (hW : ∀ i, IsWignerType (H i) (P i)) (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
  (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ)
  (hA : ∀ i ω, A i ω = H i ω - diagonal fun k ↦ (a i k : ℂ))
  (ha : ∀ i k, |a i k| ≤ a₀) (hγ : 0 < γ)
  (hz : ∀ i, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ (z i).im) (hR : ∀ i, ‖z i‖ ≤ R)
  (hm : ∀ i, QVE.IsBoundedSolution (varianceMatrix (H i) (P i)).toKernel (a i) Φ (z i) (m i))
  (hc : 0 < c) (hΨ₀ : ∀ i, 0 ≤ Ψ i) (hΨ₁ : ∀ i, (√(Fintype.card (n i)))⁻¹ ≤ Ψ i)
  (hΨ₂ : ∀ i, Ψ i ≤ (Fintype.card (n i) : ℝ) ^ (-c))
  (hΛ : StochDominated (fun q : Σ i, n i × n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
    (fun q ω ↦ ‖(greenFunction (A q.1 ω) (z q.1) - diagonal (m q.1)) q.2.1 q.2.2‖)
    fun q _ ↦ Ψ q.1)

omit [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)] in
include hc hΨ₂ hΛ in
/-- The a priori bound implies that all entries are close to `diag m` up to a small constant. -/
private theorem overwhelminglyLikely_forall_norm_le_const {lam : ℝ} (hlam : 0 < lam) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦ {ω | ∀ k l,
      ‖(greenFunction (A i ω) (z i) - diagonal (m i)) k l‖ ≤ lam} := by
  refine (StochDominated.forall_le_pairs
    (U := fun i k l ω ↦ ‖(greenFunction (A i ω) (z i) - diagonal (m i)) k l‖)
    (V := fun i _ ↦ Ψ i) hΛ (half_pos hc)).mono_eventually ?_
  filter_upwards [eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) lam⁻¹
    (show -(c / 2) < 0 by linarith), eventually_le_size (fun i ↦ Fintype.card (n i)) 1]
    with i hi hN ω hω k l
  refine (hω k l).trans ?_
  rw [Real.rpow_zero, inv_mul_le_one₀ hlam] at hi
  refine le_trans ?_ hi
  calc _ ≤ (Fintype.card (n i) : ℝ) ^ (c / 2) * (Fintype.card (n i) : ℝ) ^ (-c) := by
        gcongr
        exact hΨ₂ i
    _ = _ := by rw [← Real.rpow_add (by linarith)]; ring_nf

include hz hm hΨ₀ hΛ in
/-- The error parameter in terms of the solution of the equation. -/
private theorem stochDominated_localErrorParameter :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ localErrorParameter (A i ω) (z i)) fun i _ ↦
        √(((Fintype.card (n i) : ℝ)⁻¹ * ∑ a, (m i a).im + Ψ i) / (Fintype.card (n i) * (z i).im)) +
          (√(Fintype.card (n i)))⁻¹ := by
  intro ε hε
  refine (StochDominated.forall_le_pairs
    (U := fun i k l ω ↦ ‖(greenFunction (A i ω) (z i) - diagonal (m i)) k l‖)
    (V := fun i _ ↦ Ψ i) hΛ hε).mono_eventually ?_
  filter_upwards [eventually_le_size (fun i ↦ Fintype.card (n i)) 1] with i hN ω hω
  have hη : 0 < (z i).im := (Real.rpow_pos_of_pos (by linarith) _).trans_le (hz i)
  have h1 := localErrorParameter_le hη fun a ↦ by simpa using hω a a
  have h2 : 1 ≤ (Fintype.card (n i) : ℝ) ^ ε := Real.one_le_rpow hN hε.le
  have h3 : 0 ≤ (Fintype.card (n i) : ℝ)⁻¹ * ∑ a, (m i a).im :=
    mul_nonneg (by positivity) (sum_nonneg fun a _ ↦ (hm i).im_nonneg a)
  have h4 := hΨ₀ i
  set M := (Fintype.card (n i) : ℝ) ^ ε
  set v := (Fintype.card (n i) : ℝ)⁻¹ * ∑ a, (m i a).im
  refine h1.trans ?_
  rw [mul_add]
  refine add_le_add ?_ (le_mul_of_one_le_left (by positivity) h2)
  calc _ ≤ √(M ^ 2 * ((v + Ψ i) / (Fintype.card (n i) * (z i).im))) := by
        refine Real.sqrt_le_sqrt ?_
        rw [← mul_div_assoc]
        gcongr
        nlinarith [mul_nonneg h3 (by nlinarith : 0 ≤ M ^ 2 - 1),
          mul_nonneg h4 (by nlinarith : 0 ≤ M ^ 2 - M)]
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq (by linarith)]

include hW hC hμ hA ha hγ hz hR hm hc hΨ₀ hΨ₂ hΛ in
/-- **Errors in the equation, from an a priori bound.** If the entries of `G - diag m` are dominated
by `Ψ ≤ N ^ (-c)`, then the errors in the quadratic vector equation for the diagonal of `G` are
dominated by `√((Im ⟨m⟩ + Ψ) / (N η)) + N ^ (-1 / 2)`. Here `G` is the Green function of `H - diag a`, and the
equation has the shift `a`. -/
@[blueprint "thm:diagonal-error-of-close"
  (title := /-- Errors in the equation from an a priori bound -/)
  (statement := /-- Let $\gamma,c>0$ and $\Phi,R,a_0\in\mathbb R$. Consider a family of matrices $H$ of dimension $N$ as in \cref{lem:wigner-entry-domination}, deterministic real vectors with $|a_k|\le a_0$, spectral parameters with $|z|\le R$, $\eta=\operatorname{Im}z\ge N^{-1+\gamma}$, bounded solutions $m$ at $z$ with bound $\Phi$ for the kernel of the variance matrix and the shift $a$, \cref{def:qve-bounded-solution}, and numbers $0\le\Psi\le N^{-c}$. Let $G$ be the Green function of $H-\operatorname{diag}a$. If $|G_{kl}-m_k\delta_{kl}|\prec\Psi$ uniformly in $k,l$, then the errors of \cref{def:diagonal-error} for the shift $a$ satisfy $|d_k|\prec\Bigl(\frac{\operatorname{Im}\langle m\rangle+\Psi}{N\eta}\Bigr)^{1/2}+\frac1{\sqrt N}$ uniformly over the family and over $k$. -/)
  (proof := /-- With overwhelming probability all entries of $G-\operatorname{diag}m$ are at most the constant $\lambda$ of \cref{lem:near-diagonal-of-close-qve}. Use \cref{thm:diagonal-error-domination} on this event and \cref{lem:local-error-parameter-le} with $x=N^\varepsilon\Psi$. -/)
  (latexEnv := "theorem")]
theorem stochDominated_norm_diagonalError_of_close (k : ∀ i, n i) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖diagonalError (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) (k i)‖) fun i _ ↦
        √(((Fintype.card (n i) : ℝ)⁻¹ * ∑ a, (m i a).im + Ψ i) / (Fintype.card (n i) * (z i).im)) +
          (√(Fintype.card (n i)))⁻¹ := by
  obtain ⟨K, lam, hK, hlam, hKlam, h⟩ := exists_forall_isNearDiagonal Φ R a₀ C
  exact ((stochDominated_indicator_norm_diagonalError hW hC hμ hA hγ hz hK hlam.le hKlam
    (fun i ω hω ↦ h (varianceMatrix_nonneg _ _) (hC i) (ha i) (hR i) (hm i) hω) k).of_indicator
      (overwhelminglyLikely_forall_norm_le_const hc hΨ₂ hΛ hlam)).trans
        (stochDominated_localErrorParameter hz hm hΨ₀ hΛ)

include hW hC hμ hA ha hγ hz hR hm hc hΨ₀ hΨ₂ hΛ in
/-- **Off-diagonal entries, from an a priori bound.** If the entries of `G - diag m` are dominated by
`Ψ ≤ N ^ (-c)`, then the off-diagonal entries of `G` are dominated by
`√((Im ⟨m⟩ + Ψ) / (N η)) + N ^ (-1 / 2)`. -/
@[blueprint "thm:off-diagonal-of-close"
  (title := /-- Off-diagonal entries from an a priori bound -/)
  (statement := /-- In the situation of \cref{thm:diagonal-error-of-close}, $|G_{kl}|\prec\Bigl(\frac{\operatorname{Im}\langle m\rangle+\Psi}{N\eta}\Bigr)^{1/2}+\frac1{\sqrt N}$ uniformly over the family and over $k\ne l$. -/)
  (proof := /-- As for \cref{thm:diagonal-error-of-close}, with \cref{thm:off-diagonal-domination}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_norm_greenFunction_of_close {k l : ∀ i, n i} (hkl : ∀ i, k i ≠ l i) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖greenFunction (A i ω) (z i) (k i) (l i)‖) fun i _ ↦
        √(((Fintype.card (n i) : ℝ)⁻¹ * ∑ a, (m i a).im + Ψ i) / (Fintype.card (n i) * (z i).im)) +
          (√(Fintype.card (n i)))⁻¹ := by
  obtain ⟨K, lam, hK, hlam, hKlam, h⟩ := exists_forall_isNearDiagonal Φ R a₀ C
  exact ((stochDominated_indicator_norm_greenFunction hW hC hμ hA hγ hz hK hlam.le hKlam
    (fun i ω hω ↦ h (varianceMatrix_nonneg _ _) (hC i) (ha i) (hR i) (hm i) hω) hkl).of_indicator
      (overwhelminglyLikely_forall_norm_le_const hc hΨ₂ hΛ hlam)).trans
        (stochDominated_localErrorParameter hz hm hΨ₀ hΛ)

include hW hC hμ hA ha hγ hz hR hm hc hΨ₁ hΨ₂ hΛ in
/-- **Averages of the errors, from an a priori bound.** If the entries of `G - diag m` are dominated
by `Ψ` with `N ^ (-1 / 2) ≤ Ψ ≤ N ^ (-c)`, then averages of the errors in the quadratic vector
equation with bounded deterministic weights are dominated by `Ψ ^ 2`. The weights may depend on
everything that is indexed by `i`, in particular on `z i` and `m i`. -/
@[blueprint "thm:average-diagonal-error-of-close"
  (title := /-- Averages of the errors from an a priori bound -/)
  (statement := /-- In the situation of \cref{thm:diagonal-error-of-close} let $\Psi\ge N^{-1/2}$, and let $w$ be deterministic weights with $|w_k|\le B$. Then $\bigl|\frac1N\sum_kw_kd_k\bigr|\prec\Psi^2$ uniformly over the family. -/)
  (proof := /-- By \cref{lem:near-diagonal-of-close-qve} the diagonal entries and their inverses are bounded with overwhelming probability. Use \cref{thm:average-diagonal-error}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_norm_average_diagonalError_of_close {w : ∀ i, n i → ℂ} {B : ℝ}
    (hw : ∀ i k, ‖w i k‖ ≤ B) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w i k *
        diagonalError (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) k‖) fun i _ ↦ Ψ i ^ 2 := by
  obtain ⟨K, lam, -, hlam, -, h⟩ := exists_forall_isNearDiagonal Φ R a₀ C
  refine stochDominated_norm_average_diagonalError hW hC hμ hA hγ hz hc hΨ₁ hΨ₂ (K := K) ?_ ?_ hw
  · refine (overwhelminglyLikely_forall_norm_le_const hc hΨ₂ hΛ hlam).mono fun i ω hω k ↦ ?_
    have hG := h (varianceMatrix_nonneg _ _) (hC i) (ha i) (hR i) (hm i) hω
    exact ⟨hG.norm_diag_le k, hG.norm_inv_diag_le k⟩
  · refine (hΛ.comp fun q : Σ i, {x : n i × n i // x.1 ≠ x.2} ↦ ⟨q.1, q.2.val⟩).mono
      (fun q ω ↦ ?_) fun q _ ↦ le_refl (Ψ q.1)
    simp [diagonal_apply_ne _ q.2.property]

private theorem norm_le_iSup_norm {m : Type*} [Finite m] (f : m → ℂ) (k : m) :
    ‖f k‖ ≤ ⨆ l, ‖f l‖ :=
  le_ciSup (f := fun l ↦ ‖f l‖) (Set.finite_range _).bddAbove k

omit [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)] in
/-- The largest error in the equation is dominated if every error is. -/
private theorem stochDominated_iSup_norm_diagonalError (hΨ₀ : ∀ i, 0 ≤ Ψ i)
    (hd : StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖diagonalError (varianceMatrix (H q.1) (P q.1)) (a q.1) (A q.1 ω) (z q.1) q.2‖)
      fun q _ ↦ Ψ q.1) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ⨆ k, ‖diagonalError (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) k‖)
      fun i _ ↦ Ψ i :=
  .iSup (κ := n) (C := 1) (.of_forall fun i ↦ by simp) (fun i _ ↦ hΨ₀ i)
    (U := fun i k ω ↦ ‖diagonalError (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) k‖) hd

omit [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)] in
/-- **From the errors to the entries.** Suppose that the errors in the quadratic vector equation and the
off-diagonal entries of `G` are dominated by `Ψ`, and that on events `E i` of overwhelming probability
the equation is stable, so that the diagonal of `G - diag m` is at most `K` times the largest error.
Then all entries of `G - diag m` are dominated by `Ψ`. -/
@[blueprint "lem:entries-of-stable"
  (title := /-- From the errors to the entries -/)
  (statement := /-- Consider a family of random matrices $A$ with Green functions $G$ and errors $d$, \cref{def:diagonal-error}, for the variance matrix of a random matrix $H$ and a shift $a$, deterministic vectors $m$ and numbers $\Psi\ge0$. Suppose that $|d_k|\prec\Psi$ uniformly in $k$, that $|G_{kl}|\prec\Psi$ uniformly in $k\ne l$, and that with overwhelming probability $|G_{kk}-m_k|\le K\max_l|d_l|$ for all $k$. Then $|G_{kl}-m_k\delta_{kl}|\prec\Psi$ uniformly in $k,l$. -/)
  (proof := /-- Split the pairs $(k,l)$ into diagonal and off-diagonal ones, \cref{lem:stoch-dominated-split}. The largest error is dominated by $\Psi$, \cref{lem:stoch-dominated-iSup}. -/)
  (latexEnv := "lemma")]
theorem stochDominated_norm_sub_diagonal_of_stable {K : ℝ} (hK : 0 ≤ K) (hΨ₀ : ∀ i, 0 ≤ Ψ i)
    {E : ∀ i, Set (Ω i)} (hE : OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) E)
    (hst : ∀ i, ∀ ω ∈ E i, ∀ D : ℝ,
      (∀ k, ‖diagonalError (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) k‖ ≤ D) →
      ∀ k, ‖greenFunction (A i ω) (z i) k k - m i k‖ ≤ K * D)
    (hd : StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖diagonalError (varianceMatrix (H q.1) (P q.1)) (a q.1) (A q.1 ω) (z q.1) q.2‖)
      fun q _ ↦ Ψ q.1)
    (hoff : StochDominated (fun q : Σ i, {x : n i × n i // x.1 ≠ x.2} ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖greenFunction (A q.1 ω) (z q.1) q.2.val.1 q.2.val.2‖) fun q _ ↦ Ψ q.1) :
    StochDominated (fun q : Σ i, n i × n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖(greenFunction (A q.1 ω) (z q.1) - diagonal (m q.1)) q.2.1 q.2.2‖)
      fun q _ ↦ Ψ q.1 := by
  refine .of_subtype (fun q ↦ q.2.1 ≠ q.2.2) ?_ ?_
  · refine (hoff.comp fun q : {q : Σ i, n i × n i // q.2.1 ≠ q.2.2} ↦
      ⟨q.val.1, q.val.2, q.property⟩).mono
      (fun q ω ↦ ?_) fun q ω ↦ le_rfl
    simp [diagonal_apply_ne _ q.property]
  · refine (((stochDominated_iSup_norm_diagonalError hΨ₀ hd).const_mul (fun i _ ↦ hΨ₀ i) hK).comp
      fun q : {q : Σ i, n i × n i // ¬q.2.1 ≠ q.2.2} ↦ q.val.1).mono_of_overwhelminglyLikely
        ((hE.comp _).mono fun q ω hω ↦ ?_) (.of_forall (.of_forall fun q ω ↦ le_refl (Ψ q.val.1)))
    have h := not_not.1 q.property
    change ‖_‖ ≤ _
    rw [← h, Matrix.sub_apply, diagonal_apply_eq]
    exact hst _ ω hω _ (norm_le_iSup_norm _) _

include hW hC hμ hA ha hγ hz hR hm hc hΨ₁ hΨ₂ hΛ in
/-- **From averages of the errors to averages of the entries.** Suppose that the entries of `G - diag m`
and the errors in the quadratic vector equation are dominated by `Ψ`, and that the average of `g - m`
with weights `w`, where `g` is the diagonal of `G`, equals the average of the errors with bounded
weights `t` up to the square of the largest error, whenever `g` is close to `m`. Then the average of
`g - m` is dominated by `Ψ ^ 2`. The weights `t` are deterministic; they are provided by
`QVE.exists_forall_norm_integral_sub_le`. -/
@[blueprint "lem:average-of-stable"
  (title := /-- From averages of the errors to averages of the entries -/)
  (statement := /-- In the situation of \cref{thm:average-diagonal-error-of-close} let $w,t$ be deterministic weights with $|t_k|\le K$, let $\lambda>0$, and suppose that $|d_k|\prec\Psi$ uniformly in $k$. Suppose that $\bigl|\frac1N\sum_kw_k(G_{kk}-m_k)-\frac1N\sum_kt_kd_k\bigr|\le K\max_k|d_k|^2$ whenever $|G_{kk}-m_k|\le\lambda$ for all $k$. Then $\bigl|\frac1N\sum_kw_k(G_{kk}-m_k)\bigr|\prec\Psi^2$. -/)
  (proof := /-- With overwhelming probability $|G_{kk}-m_k|\le\lambda$ for all $k$. The average with weights $t$ is dominated by $\Psi^2$, \cref{thm:average-diagonal-error-of-close}, and so is the square of the largest error, \cref{lem:stoch-dominated-iSup}. -/)
  (latexEnv := "lemma")]
theorem stochDominated_norm_average_sub_of_stable {K lam : ℝ} (hlam : 0 < lam)
    {w t : ∀ i, n i → ℂ} (ht : ∀ i k, ‖t i k‖ ≤ K)
    (hst : ∀ i ω, ∀ D : ℝ,
      (∀ k, ‖diagonalError (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) k‖ ≤ D) →
      (∀ k, ‖greenFunction (A i ω) (z i) k k - m i k‖ ≤ lam) →
      ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w i k * (greenFunction (A i ω) (z i) k k - m i k) -
        (Fintype.card (n i) : ℂ)⁻¹ * ∑ k, t i k *
          diagonalError (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) k‖ ≤ K * D ^ 2)
    (hd : StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖diagonalError (varianceMatrix (H q.1) (P q.1)) (a q.1) (A q.1 ω) (z q.1) q.2‖)
      fun q _ ↦ Ψ q.1) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖(Fintype.card (n i) : ℂ)⁻¹ *
        ∑ k, w i k * (greenFunction (A i ω) (z i) k k - m i k)‖) fun i _ ↦ Ψ i ^ 2 := by
  have hΨ₀ (i : ι) : 0 ≤ Ψ i := (by positivity : (0 : ℝ) ≤ _).trans (hΨ₁ i)
  have h1 := stochDominated_norm_average_diagonalError_of_close hW hC hμ hA ha hγ hz hR hm hc
    hΨ₁ hΨ₂ hΛ
    ht
  have h2 := stochDominated_iSup_norm_diagonalError hΨ₀ hd
  have h0 (i : ι) (ω : Ω i) :
      0 ≤ ⨆ k, ‖diagonalError (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) k‖ :=
    Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have h3 := (h2.mul h2 h0 fun i _ ↦ hΨ₀ i).const_mul
    (fun i _ ↦ mul_nonneg (hΨ₀ i) (hΨ₀ i)) (abs_nonneg K)
  refine ((h1.add h3).mono_of_overwhelminglyLikely
    ((overwhelminglyLikely_forall_norm_le_const hc hΨ₂ hΛ hlam).mono fun i ω hω ↦ ?_)
      (.of_forall (.of_forall fun i ω ↦ le_refl (Ψ i ^ 2 + Ψ i * Ψ i)))).mono_const (c := 2)
        zero_le_two (fun i ω ↦ sq_nonneg (Ψ i)) fun i ω ↦ by linarith
  have h4 := hst i ω _ (norm_le_iSup_norm _)
    fun k ↦ by simpa using hω k k
  refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl (h4.trans ?_))
  rw [sq]
  gcongr
  · exact mul_nonneg (h0 i ω) (h0 i ω)
  · exact le_abs_self K

end RandomMatrix

end

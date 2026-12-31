/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.NearDiagonal
public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.QVE.DiagonalError
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.Analysis.PowerScales
import ProbLib.LinearAlgebra.Resolvent.Schur
import ProbLib.Probability.StochasticDomination.Indicator
import ProbLib.RandomMatrix.LocalLaw.LargeDeviation
import ProbLib.RandomMatrix.Model.Independence

/-!
# The self-consistent equation at small scales

Let `H` be a Wigner-type matrix of dimension `N` with a flat variance matrix and moment bounds, and
let `G` be its Green function at `z` with `η = Im z ≥ N ^ (-1 + γ)`. On the event that the diagonal
entries of `G` are bounded from above and from below and the off-diagonal entries are at most a
small constant, the off-diagonal entries and the errors in the quadratic vector equation for the diagonal
entries are in fact of size `√(Im ⟨G⟩ / (N η)) + N ^ (-1 / 2)`, where `⟨G⟩` is the average of the
diagonal entries.

The event need not have large probability. The bounds are stated for the variables multiplied by the
indicator of an arbitrary event `E i` on which the Green function is nearly diagonal. This is the
form in which they enter a continuity argument in `η`.

The matrix may be `A = H - diag a` with a deterministic real vector `a`. Then `G` is the Green function of
`A`, and the equation is the one with shift `a`. There is no assumption on the size of `a`: it enters only
through the hypothesis on the event `E i`.

All statements are for a family of matrices and spectral parameters, one for each `i : ι`, with
indices `k i`, `l i`, and are uniform over the family.

## Main definitions

* `RandomMatrix.localErrorParameter`: the size of the errors.

## Main statements

* `RandomMatrix.norm_sum_mul_greenMinor_singleton_sub_le`: the effect of removing one index.
* `RandomMatrix.stochDominated_indicator_norm_greenFunction`: off-diagonal entries.
* `RandomMatrix.stochDominated_indicator_norm_diagonalError`: errors in the equation.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017]

## Tags

random matrix, local law, Green function, quadratic vector equation, stochastic domination
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory
open QVE (diagonalError diagonalError_eq)

namespace RandomMatrix

section Deterministic

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {a : n → ℝ} {z : ℂ}
  {K ψ C : ℝ}

/-- The size of the errors in the self-consistent equation at `z`, namely
`√(Im ⟨G⟩ / (N * Im z)) + N ^ (-1 / 2)`, where `⟨G⟩` is the average of the diagonal entries of the
Green function of `A`. It is used for Hermitian `A` and `Im z > 0`, where the radicand is
non-negative. In dimension `0` it is `0`. -/
@[blueprint "def:local-error-parameter"
  (title := /-- Size of the errors -/)
  (statement := /-- For an $N\times N$ matrix $A$ with Green function $G$ at $z$, $\eta=\operatorname{Im}z$, put $\Theta(A,z)=\Bigl(\frac{\operatorname{Im}\langle G\rangle}{N\eta}\Bigr)^{1/2}+\frac1{\sqrt N}$, where $\langle G\rangle=\frac1N\sum_aG_{aa}$. -/)]
noncomputable def localErrorParameter (A : Matrix n n ℂ) (z : ℂ) : ℝ :=
  √((Fintype.card n : ℝ)⁻¹ * (∑ a, (greenFunction A z a a).im) / (Fintype.card n * z.im)) +
    (√(Fintype.card n))⁻¹

/-- The size of the errors is non-negative. -/
-- leanbrowse: supporting = sign
@[blueprint "lem:local-error-parameter-nonneg"
  (title := /-- The error parameter is non-negative -/)
  (statement := /-- $\Theta(A,z)\ge0$ for the quantity of \cref{def:local-error-parameter}. -/)
  (proof := /-- Both summands are non-negative. -/)
  (latexEnv := "lemma")]
theorem localErrorParameter_nonneg (A : Matrix n n ℂ) (z : ℂ) : 0 ≤ localErrorParameter A z := by
  unfold localErrorParameter
  positivity

/-- The Hilbert–Schmidt norm of the Green function of a minor in terms of the full matrix. -/
private theorem sqrt_sum_norm_sq_greenMinor_div_le (hA : A.IsHermitian) (hz : 0 < z.im)
    (h : (greenFunction A z).IsNearDiagonal K ψ) (hK : 1 ≤ K) (hψ : 0 ≤ ψ) (hKψ : 32 * K * ψ ≤ 1)
    {T : Finset n} (hT : T.card ≤ 2) :
    √(∑ a, ∑ b, ‖greenMinor A T z a b‖ ^ 2) / Fintype.card n ≤
      localErrorParameter A z + 4 * K * ((√(Fintype.card n * z.im))⁻¹ * ψ) := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp [localErrorParameter]
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have him (a : n) : (greenMinor A T z a a).im ≤ (greenFunction A z a a).im + 16 * K * ψ ^ 2 := by
    by_cases ha : a ∈ T
    · rw [greenMinor_apply_of_mem_left ha]
      have := hA.im_greenMinor_apply_self_pos hz (notMem_empty a)
      rw [greenMinor_empty] at this
      simp only [Complex.zero_im]
      positivity
    · have h1 := h.norm_greenMinor_sub_greenFunction_le hA hz.ne' hK hψ (p := 2)
        (by push_cast; linarith) hT ha ha
      have h2 := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans h1)
      have h3 : (T.card : ℝ) ≤ 2 := by exact_mod_cast hT
      have h4 : (T.card : ℝ) * (8 * K * ψ ^ 2) ≤ 2 * (8 * K * ψ ^ 2) := by gcongr
      rw [Complex.sub_im] at h2
      linarith
  have hsum : ∑ a, ∑ b, ‖greenMinor A T z a b‖ ^ 2 ≤
      (∑ a, (greenFunction A z a a).im + Fintype.card n * (16 * K * ψ ^ 2)) / z.im := by
    simp_rw [hA.sum_norm_sq_greenMinor hz.ne' T, ← sum_div]
    gcongr
    refine (sum_le_sum fun a _ ↦ him a).trans_eq ?_
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hS : 0 ≤ ∑ a, (greenFunction A z a a).im := sum_nonneg fun a _ ↦ by
    have := hA.im_greenMinor_apply_self_pos hz (notMem_empty a)
    rw [greenMinor_empty] at this
    exact this.le
  set S := ∑ a, (greenFunction A z a a).im
  set N : ℝ := (Fintype.card n : ℝ)
  calc √(∑ a, ∑ b, ‖greenMinor A T z a b‖ ^ 2) / N
      ≤ √((S + N * (16 * K * ψ ^ 2)) / z.im) / N := by gcongr
    _ = √(N⁻¹ * S / (N * z.im) + (4 * ψ) ^ 2 * K / (N * z.im)) := by
        have h1 : (S + N * (16 * K * ψ ^ 2)) / z.im =
            N ^ 2 * (N⁻¹ * S / (N * z.im) + (4 * ψ) ^ 2 * K / (N * z.im)) := by
          field_simp
          ring
        rw [h1, Real.sqrt_mul (sq_nonneg N), Real.sqrt_sq hN.le, mul_div_cancel_left₀ _ hN.ne']
    _ ≤ √(N⁻¹ * S / (N * z.im)) + √((4 * ψ) ^ 2 * K / (N * z.im)) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        linarith [show 0 ≤ 2 * √(N⁻¹ * S / (N * z.im)) * √((4 * ψ) ^ 2 * K / (N * z.im)) by
          positivity]
    _ ≤ localErrorParameter A z + 4 * K * ((√(N * z.im))⁻¹ * ψ) := by
        refine add_le_add (le_add_of_nonneg_right (by positivity)) ?_
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]
        have : √K ≤ K := Real.sqrt_le_self_iff.2 (.inr hK)
        calc _ = 4 * √K * ((√(N * z.im))⁻¹ * ψ) := by ring
          _ ≤ _ := by gcongr

/-- The effect of removing the index `k` on the equation for the diagonal, for a nearly diagonal
Green function. -/
@[blueprint "lem:flat-average-minor-sub"
  (title := /-- Removing one index from a flat average -/)
  (statement := /-- Let $s$ be a non-negative flat $N\times N$ matrix with constant $C$, \cref{def:flat}, $A$ Hermitian, $\operatorname{Im}z>0$ and $G$ nearly diagonal with constants $K\ge1$ and $\psi\le\frac1{16K}$, \cref{def:near-diagonal}. Then $\bigl|\sum_as_{ka}(G^{(k)}_{aa}-G_{aa})\bigr|\le CK\bigl(\frac1N+8\psi^2\bigr)$ for every $k$. -/)
  (proof := /-- The term with $a=k$ is at most $\frac CNK$. For the others use \cref{lem:near-diagonal-minor-sub}. -/)
  (latexEnv := "lemma")]
theorem norm_sum_mul_greenMinor_singleton_sub_le {s : Matrix n n ℝ} (hs : ∀ a b, 0 ≤ s a b)
    (hC : IsFlat s C) (hA : A.IsHermitian) (hz : 0 < z.im)
    (h : (greenFunction A z).IsNearDiagonal K ψ) (hK : 1 ≤ K) (hψ : 0 ≤ ψ)
    (hKψ : 16 * K * ψ ≤ 1) (k : n) :
    ‖∑ a, s k a * greenMinor A {k} z a a - ∑ a, s k a * greenFunction A z a a‖ ≤
      C * K * ((Fintype.card n : ℝ)⁻¹ + 8 * ψ ^ 2) := by
  have : Nonempty n := ⟨k⟩
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hC0 : 0 ≤ C / Fintype.card n := (hs k k).trans (hC k k)
  have h1 (a : n) : ‖(s k a : ℂ) * (greenMinor A {k} z a a - greenFunction A z a a)‖ ≤
      C / Fintype.card n * ((if a = k then K else 0) + 8 * K * ψ ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs k a)]
    refine mul_le_mul (hC k a) ?_ (norm_nonneg _) hC0
    split_ifs with hak
    · subst hak
      rw [greenMinor_apply_of_mem_left (mem_singleton_self a), zero_sub, norm_neg]
      exact (h.norm_diag_le a).trans (le_add_of_nonneg_right (by positivity))
    · simpa using h.norm_greenMinor_sub_greenFunction_le hA hz.ne' hK hψ (p := 1) (T := {k})
        (by simpa using hKψ) (by simp) (by simpa using hak) (by simpa using hak)
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ ↦ h1 a).trans_eq ?_)
  rw [← mul_sum, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), sum_const, card_univ,
    nsmul_eq_mul]
  field_simp

/-- The largest off-diagonal entry. -/
private noncomputable def offDiagMax (A : Matrix n n ℂ) (z : ℂ) : ℝ :=
  ⨆ p : {p : n × n // p.1 ≠ p.2}, ‖greenFunction A z p.val.1 p.val.2‖

private theorem offDiagMax_nonneg (A : Matrix n n ℂ) (z : ℂ) : 0 ≤ offDiagMax A z :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

private theorem norm_le_offDiagMax (A : Matrix n n ℂ) (z : ℂ) {k l : n} (h : k ≠ l) :
    ‖greenFunction A z k l‖ ≤ offDiagMax A z :=
  le_ciSup (f := fun p : {p : n × n // p.1 ≠ p.2} ↦ ‖greenFunction A z p.val.1 p.val.2‖)
    (Set.finite_range _).bddAbove ⟨(k, l), h⟩

private theorem isNearDiagonal_offDiagMax (h : (greenFunction A z).IsNearDiagonal K ψ) :
    (greenFunction A z).IsNearDiagonal K (offDiagMax A z) :=
  ⟨h.norm_diag_le, h.norm_inv_diag_le, fun _ _ ↦ norm_le_offDiagMax A z⟩

private theorem offDiagMax_le (h : (greenFunction A z).IsNearDiagonal K ψ) (hψ : 0 ≤ ψ) :
    offDiagMax A z ≤ ψ :=
  Real.iSup_le (fun p ↦ h.norm_offDiag_le _ _ p.property) hψ

/-- An off-diagonal entry in terms of the two rows. -/
private theorem norm_greenFunction_apply_le (hA : A.IsHermitian) (hz : z.im ≠ 0)
    (h : (greenFunction A z).IsNearDiagonal K ψ) (hK : 1 ≤ K) (hψ : 0 ≤ ψ) (hKψ : 32 * K * ψ ≤ 1)
    {k l : n} (hkl : k ≠ l) :
    ‖greenFunction A z k l‖ ≤ 2 * K ^ 2 * (‖A k l‖ +
      ‖∑ a, ∑ b, A k a * greenMinor A (insert l (insert k ∅)) z a b * A b l‖) := by
  have h1 := greenMinor_apply_eq_mul_sub_sum (hA.isUnit_submatrixCompl_sub_smul_one (T := ∅) hz)
    (hA.isUnit_submatrixCompl_sub_smul_one hz) (hA.isUnit_submatrixCompl_sub_smul_one hz) hkl
  have h2 := (h.greenMinor hA hz hK hψ (p := 1) (T := insert k ∅)
    (by push_cast; nlinarith [mul_nonneg (by linarith : 0 ≤ K) hψ]) (by simp)).norm_diag_le l
  rw [greenMinor_empty] at h1
  rw [h1, norm_neg, norm_mul, norm_mul]
  calc _ ≤ K * (2 * K) * (‖A k l‖ + _) := by
        gcongr
        exacts [h.norm_diag_le k, norm_sub_le _ _]
    _ = _ := by ring

/-- The error in the equation for the diagonal in terms of the row. -/
private theorem norm_diagonalError_le {s : Matrix n n ℝ} (hs : ∀ a b, 0 ≤ s a b)
    (hC : IsFlat s C) (hA : A.IsHermitian) (hz : 0 < z.im)
    (h : (greenFunction A z).IsNearDiagonal K ψ) (hK : 1 ≤ K) (hψ : 0 ≤ ψ) (hKψ : 32 * K * ψ ≤ 1)
    (k : n) :
    ‖diagonalError s a A z k‖ ≤ ‖A k k + a k‖ + ‖∑ a, ∑ b, A k a * greenMinor A {k} z a b * A b k -
      ∑ a, s k a * greenMinor A {k} z a a‖ + |C| * offDiagMax A z +
        |C| * K * localErrorParameter A z := by
  have h0 := offDiagMax_nonneg A z
  have hle := offDiagMax_le h hψ
  have h1 := norm_sum_mul_greenMinor_singleton_sub_le hs hC hA hz (isNearDiagonal_offDiagMax h) hK
    h0 (by nlinarith) k
  have h2 : (Fintype.card n : ℝ)⁻¹ ≤ localErrorParameter A z := by
    have hN : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos_iff.2 ⟨k⟩
    refine (inv_anti₀ (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_self_iff.2 (.inr hN))).trans ?_
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have h4 : C * K * ((Fintype.card n : ℝ)⁻¹ + 8 * offDiagMax A z ^ 2) ≤
      |C| * offDiagMax A z + |C| * K * localErrorParameter A z := by
    have h6 : 8 * K * offDiagMax A z ≤ 1 := by nlinarith
    have h5 : K * (8 * offDiagMax A z ^ 2) ≤ offDiagMax A z := by nlinarith
    calc _ ≤ |C| * K * ((Fintype.card n : ℝ)⁻¹ + 8 * offDiagMax A z ^ 2) := by
          gcongr
          exact le_abs_self C
      _ = |C| * (K * (8 * offDiagMax A z ^ 2)) + |C| * K * (Fintype.card n : ℝ)⁻¹ := by ring
      _ ≤ _ := by gcongr
  rw [diagonalError_eq hA hz.ne' k]
  refine (norm_add_le _ _).trans ?_
  have h5 := norm_add_le (-(A k k + a k)) (∑ a, ∑ b, A k a * greenMinor A {k} z a b * A b k -
    ∑ a, s k a * greenMinor A {k} z a a)
  rw [norm_neg] at h5
  linarith

end Deterministic

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {H A : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {a : ∀ i, n i → ℝ} {z : ι → ℂ} {C K lam γ : ℝ} {μ : ℕ → ℝ}

/-- `1 / √(N η)` is a negative power of `N` if `η ≥ N ^ (-1 + γ)`. -/
-- leanbrowse: supporting = arithmetic
@[blueprint "lem:inv-sqrt-dimension-height"
  (title := /-- $(N\eta)^{-1/2}$ is a negative power of $N$ -/)
  (statement := /-- Let $N\ge1$ and $\eta\ge N^{-1+\gamma}$. Then $\eta>0$ and $(N\eta)^{-1/2}\le N^{-\gamma/2}$. -/)
  (proof := /-- $N\eta\ge N^\gamma$, \cref{lem:power-le-local-parameter}. -/)
  (latexEnv := "lemma")]
theorem inv_sqrt_mul_le {N : ℕ} {η : ℝ} (hN : 0 < N) (h : (N : ℝ) ^ (-1 + γ) ≤ η) :
    0 < η ∧ (√(N * η))⁻¹ ≤ (N : ℝ) ^ (-(γ / 2)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := Real.rpow_le_mul_of_rpow_neg_one_add_le hN0 h
  refine ⟨(Real.rpow_pos_of_pos hN0 _).trans_le h, ?_⟩
  rw [Real.rpow_neg hN0.le]
  refine inv_anti₀ (by positivity) (Real.le_sqrt_of_sq_le ?_)
  rwa [← Real.rpow_mul_natCast hN0.le, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]

/-- The size of the errors on the grid. -/
-- leanbrowse: supporting = arithmetic
@[blueprint "lem:grid-error-power"
  (title := /-- Grid error with a power loss -/)
  (statement := /-- For $N\ge1$ and $\eta\ge N^{-1+\gamma}$, $N^{\gamma/4}(N\eta)^{-1/2}\le N^{-\gamma/4}$. -/)
  (proof := /-- Multiply \cref{lem:inv-sqrt-dimension-height} by $N^{\gamma/4}$. -/)
  (latexEnv := "lemma")]
theorem rpow_mul_inv_sqrt_le {N : ℕ} {η : ℝ} (hN : 0 < N) (hη : (N : ℝ) ^ (-1 + γ) ≤ η) :
    (N : ℝ) ^ (γ / 4) * (√(N * η))⁻¹ ≤ (N : ℝ) ^ (-(γ / 4)) := by
  refine (mul_le_mul_of_nonneg_left (inv_sqrt_mul_le hN hη).2 (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by exact_mod_cast hN)]
  ring_nf

section Bounds

variable (hW : ∀ i, IsWignerType (H i) (P i)) (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
  (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ)
  (hA : ∀ i ω, A i ω = H i ω - diagonal fun k ↦ (a i k : ℂ)) (hγ : 0 < γ)
  (hz : ∀ i, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ (z i).im) {E : ∀ i, Set (Ω i)} (hK : 1 ≤ K)
  (hlam : 0 ≤ lam) (hKlam : 32 * K * lam ≤ 1)
  (hE : ∀ i, ∀ ω ∈ E i, (greenFunction (A i ω) (z i)).IsNearDiagonal K lam)

include hW hA hz hK hlam hKlam hE in
/-- On the good event the Hilbert–Schmidt norm of the Green function of a minor without at most two
indices is of the size of the error parameter, up to a small multiple of the largest off-diagonal
entry. -/
private theorem sqrt_sum_norm_sq_div_le_of_mem {i : ι} (k : n i) {ω : Ω i} (hω : ω ∈ E i)
    {T : Finset (n i)} (hT : T.card ≤ 2) :
    √(∑ a, ∑ b, ‖greenMinor (A i ω) T (z i) a b‖ ^ 2) / Fintype.card (n i) ≤
      4 * K * (localErrorParameter (A i ω) (z i) +
        (Fintype.card (n i) : ℝ) ^ (-(γ / 2)) * offDiagMax (A i ω) (z i)) := by
  have hN : 0 < Fintype.card (n i) := Fintype.card_pos_iff.2 ⟨k⟩
  obtain ⟨hη, h1⟩ := inv_sqrt_mul_le hN (hz i)
  have h0 := offDiagMax_nonneg (A i ω) (z i)
  have h2 := offDiagMax_le (hE i ω hω) hlam
  refine (sqrt_sum_norm_sq_greenMinor_div_le ((hW i).isHermitian_of_eq (hA i) ω) hη
    (isNearDiagonal_offDiagMax (hE i ω hω)) hK h0 (le_trans (by gcongr) hKlam) hT).trans ?_
  have h3 := localErrorParameter_nonneg (A i ω) (z i)
  rw [mul_add (4 * K)]
  gcongr
  nlinarith

include hW hC hμ hA hγ hz hK hlam hKlam hE in
/-- The bound for the largest off-diagonal entry. -/
private theorem stochDominated_indicator_offDiagMax :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ↦ (E i).indicator fun ω ↦ offDiagMax (A i ω) (z i))
      fun i ω ↦ localErrorParameter (A i ω) (z i) := by
  let κ (i : ι) := {p : n i × n i // p.1 ≠ p.2}
  have h1 := stochDominated_norm_entry (ι := Σ i, κ i) (fun q ↦ hW q.1) (fun q ↦ hC q.1)
    (fun q ↦ hμ q.1) (fun q ↦ q.2.val.1) fun q ↦ q.2.val.2
  have h2 := stochDominated_norm_bilinear_greenMinor (ι := Σ i, κ i) (fun q ↦ hW q.1)
    (fun q ↦ hC q.1) (fun q ↦ hμ q.1) (fun q ↦ hA q.1) (k := fun q ↦ q.2.val.1)
    (l := fun q ↦ q.2.val.2) (fun q ↦ q.2.property)
    (T := fun q ↦ insert q.2.val.2 (insert q.2.val.1 ∅)) (by simp) (by simp) fun q ↦ z q.1
  have hc0 : (0 : ℝ) ≤ 2 * K ^ 2 := by positivity
  have h3 := ((h1.add h2).const_mul (fun q ω ↦ by positivity) hc0).indicator fun q ↦ E q.1
  have h4 (i : ι) (ω : Ω i) : 0 ≤ (Fintype.card (n i) : ℝ) ^ (-(γ / 2)) *
      (E i).indicator (fun ω ↦ offDiagMax (A i ω) (z i)) ω :=
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun ω _ ↦ offDiagMax_nonneg _ _) ω)
  have hY (i : ι) (ω : Ω i) := localErrorParameter_nonneg (A i ω) (z i)
  refine .of_le_add_rpow_neg_mul (half_pos hγ)
    (fun i ω ↦ Set.indicator_nonneg (fun ω _ ↦ offDiagMax_nonneg _ _) ω) hY ?_
  have h5 : StochDominated (fun q : Σ i, κ i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ↦ (E q.1).indicator fun ω ↦ ‖greenFunction (A q.1 ω) (z q.1) q.2.val.1 q.2.val.2‖)
      fun q ω ↦ localErrorParameter (A q.1 ω) (z q.1) + (Fintype.card (n q.1) : ℝ) ^ (-(γ / 2)) *
        (E q.1).indicator (fun ω ↦ offDiagMax (A q.1 ω) (z q.1)) ω := by
    refine (h3.mono (fun q ω ↦ ?_) fun q ω ↦ le_rfl).mono_const (c := 5 * K) (by positivity)
      (fun q ω ↦ add_nonneg (hY _ _) (h4 _ _)) fun q ω ↦ ?_
    · by_cases hω : ω ∈ E q.1
      · obtain ⟨hη, -⟩ := inv_sqrt_mul_le (Fintype.card_pos_iff.2 ⟨q.2.val.1⟩) (hz q.1)
        have hH : H q.1 ω q.2.val.1 q.2.val.2 = A q.1 ω q.2.val.1 q.2.val.2 := by
          rw [hA, Matrix.sub_apply, diagonal_apply_ne _ q.2.property, sub_zero]
        simpa only [Set.indicator_of_mem hω, hH] using norm_greenFunction_apply_le
          ((hW q.1).isHermitian_of_eq (hA q.1) ω) hη.ne' (hE q.1 ω hω) hK hlam hKlam q.2.property
      · simp [hω]
    · by_cases hω : ω ∈ E q.1
      · have h6 := sqrt_sum_norm_sq_div_le_of_mem hW hA hz hK hlam hKlam hE q.2.val.1 hω
          (T := insert q.2.val.2 (insert q.2.val.1 ∅)) (by simpa using card_le_two)
        have h7 : (√(Fintype.card (n q.1)))⁻¹ ≤ localErrorParameter (A q.1 ω) (z q.1) :=
          le_add_of_nonneg_left (Real.sqrt_nonneg _)
        have h8 := h4 q.1 ω
        have h9 := hY q.1 ω
        simp only [Set.indicator_of_mem hω] at h8 ⊢
        nlinarith
      · simp only [Set.indicator_of_notMem hω]
        have := hY q.1 ω
        positivity
  refine (StochDominated.iSup (C := 2) (κ := κ)
    (U := fun i p ↦ (E i).indicator fun ω ↦ ‖greenFunction (A i ω) (z i) p.val.1 p.val.2‖) ?_
    (fun i ω ↦ add_nonneg (hY i ω) (h4 i ω)) h5).mono
    (fun i ω ↦ ?_) fun i ω ↦ le_rfl
  · refine .of_forall fun i ↦ ?_
    have : Fintype.card (κ i) ≤ Fintype.card (n i) * Fintype.card (n i) :=
      (Fintype.card_subtype_le _).trans_eq (Fintype.card_prod _ _)
    rw [Real.rpow_two, sq]
    exact_mod_cast this
  · by_cases hω : ω ∈ E i
    · simp [hω, offDiagMax, κ]
    · simp [hω]

include hW hC hμ hA hγ hz hK hlam hKlam hE in
/-- **Off-diagonal entries of the Green function.** On events on which the Green function is nearly
diagonal with a small constant `lam`, the off-diagonal entries are dominated by the error
parameter. The Green function is that of `A = H - diag a`, for any deterministic real vector `a`. -/
@[blueprint "thm:off-diagonal-domination"
  (title := /-- Off-diagonal entries on the good event -/)
  (statement := /-- Let $\gamma>0$, $K\ge1$ and $\lambda\le\frac1{32K}$. Consider a family of matrices $H$ as in \cref{lem:wigner-entry-domination}, of deterministic real vectors $a$, of indices $k\ne l$, of spectral parameters with $\operatorname{Im}z\ge N^{-1+\gamma}$ and of events $E$ on which the Green function $G=G(z)$ of $A=H-\operatorname{diag}a$ is nearly diagonal with constants $K,\lambda$, \cref{def:near-diagonal}. Then $\mathbf 1_E|G_{kl}|\prec\Theta(A,z)$ uniformly over the family, with $\Theta$ from \cref{def:local-error-parameter}. -/)
  (proof := /-- By \cref{prop:schur-offdiag} and \cref{prop:near-diagonal-minor}, on $E$ the entry $G_{kl}$ is at most $2K^2$ times $|h_{kl}|$ plus the bilinear form of $G^{(kl)}$ in the rows $k,l$. By \cref{lem:wigner-entry-domination} and \cref{prop:row-bilinear-domination} the sum is dominated by $N^{-1/2}+\frac1N(\sum_{a,b}|G^{(kl)}_{ab}|^2)^{1/2}$. By the Ward identity, \cref{prop:ward-minor}, and \cref{lem:near-diagonal-minor-sub} this is at most $4K(\Theta+N^{-\gamma/2}\Lambda)$, where $\Lambda$ is the largest off-diagonal entry. Take the maximum over $k,l$ and absorb the last term with \cref{lem:stoch-dominated-absorb-self}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_indicator_norm_greenFunction {k l : ∀ i, n i} (hkl : ∀ i, k i ≠ l i) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ↦ (E i).indicator fun ω ↦ ‖greenFunction (A i ω) (z i) (k i) (l i)‖)
      fun i ω ↦ localErrorParameter (A i ω) (z i) :=
  (stochDominated_indicator_offDiagMax hW hC hμ hA hγ hz hK hlam hKlam hE).mono
    (fun i _ ↦ Set.indicator_le_indicator (norm_le_offDiagMax _ _ (hkl i))) fun _ _ ↦ le_rfl

include hW hC hμ hA hγ hz hK hlam hKlam hE in
/-- **The self-consistent equation.** On events on which the Green function is nearly diagonal with
a small constant `lam`, the errors in the quadratic vector equation for the diagonal entries are
dominated by the error parameter. The Green function is that of `A = H - diag a`, and the equation has the
shift `a`. The equation itself is `QVE.isPerturbedSolution_greenFunction`. -/
@[blueprint "thm:diagonal-error-domination"
  (title := /-- Errors in the equation on the good event -/)
  (statement := /-- In the situation of \cref{thm:off-diagonal-domination}, for every family of indices $k$, $\mathbf 1_E|d_k|\prec\Theta(A,z)$ uniformly over the family, where $d$ is the error of \cref{def:diagonal-error} for the variance matrix, the shift $a$ and the matrix $A$. -/)
  (proof := /-- By \cref{lem:diagonal-error-schur}, $d_k=-(A_{kk}+a_k)+Q_k+\sum_as_{ka}(G^{(k)}_{aa}-G_{aa})$, where $Q_k$ is the centred quadratic form of $G^{(k)}$ in the row $k$, and $A_{kk}+a_k=h_{kk}$. The first two terms are bounded by \cref{lem:wigner-entry-domination} and \cref{prop:row-quadratic-domination}, as in the proof of \cref{thm:off-diagonal-domination}. By \cref{lem:near-diagonal-minor-sub} the last sum is at most a constant times $N^{-1/2}+\Lambda$, and $\mathbf 1_E\Lambda\prec\Theta$. -/)
  (latexEnv := "theorem")]
theorem stochDominated_indicator_norm_diagonalError (k : ∀ i, n i) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ↦ (E i).indicator
        fun ω ↦ ‖diagonalError (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) (k i)‖)
      fun i ω ↦ localErrorParameter (A i ω) (z i) := by
  have hY (i : ι) (ω : Ω i) := localErrorParameter_nonneg (A i ω) (z i)
  have h1 := stochDominated_norm_entry hW hC hμ k k
  have h2 := stochDominated_norm_quadratic_greenMinor_sub hW hC hμ hA (k := k)
    (T := fun i ↦ {k i}) (by simp) z
  have h3 := stochDominated_indicator_offDiagMax hW hC hμ hA hγ hz hK hlam hKlam hE
  have hΛ (i : ι) (ω : Ω i) : 0 ≤ (E i).indicator (fun ω ↦ offDiagMax (A i ω) (z i)) ω :=
    Set.indicator_nonneg (fun ω _ ↦ offDiagMax_nonneg _ _) ω
  have hN (i : ι) : 0 < Fintype.card (n i) := Fintype.card_pos_iff.2 ⟨k i⟩
  have h4 := (((h1.add h2).indicator E).mono_const (c := 5 * K) (by positivity)
    (fun i ω ↦ add_nonneg (hY i ω) (hΛ i ω)) fun i ω ↦ ?_).trans
      (((StochDominated.refl hY).add h3).mono_const zero_le_two hY fun i ω ↦ (two_mul _).ge)
  · refine ((h4.add (h3.const_mul hY (abs_nonneg C))).add
      ((StochDominated.refl hY).const_mul hY (c := |C| * K) (by positivity))).mono
        (fun i ω ↦ ?_) (fun i ω ↦ le_rfl) |>.mono_const (c := 3) (by positivity) hY
          fun i ω ↦ by linarith
    have h5 := hY i ω
    by_cases hω : ω ∈ E i
    · have hH : H i ω (k i) (k i) = A i ω (k i) (k i) + a i (k i) := by simp [hA]
      simp only [Set.indicator_of_mem hω, hH]
      exact norm_diagonalError_le (varianceMatrix_nonneg _ _) (hC i)
        ((hW i).isHermitian_of_eq (hA i) ω)
        (inv_sqrt_mul_le (hN i) (hz i)).1 (hE i ω hω) hK hlam hKlam (k i)
    · simp only [Set.indicator_of_notMem hω]
      positivity
  · by_cases hω : ω ∈ E i
    · have h6 := sqrt_sum_norm_sq_div_le_of_mem hW hA hz hK hlam hKlam hE (k i) hω (T := {k i})
        (by simp)
      have h7 : (√(Fintype.card (n i)))⁻¹ ≤ localErrorParameter (A i ω) (z i) :=
        le_add_of_nonneg_left (Real.sqrt_nonneg _)
      have h8 : (Fintype.card (n i) : ℝ) ^ (-(γ / 2)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN i) (by linarith)
      have h9 := hY i ω
      have h10 := mul_le_mul_of_nonneg_right h8 (offDiagMax_nonneg (A i ω) (z i))
      simp only [Set.indicator_of_mem hω]
      nlinarith [offDiagMax_nonneg (A i ω) (z i)]
    · simp only [Set.indicator_of_notMem hω]
      have := hY i ω
      positivity

end Bounds

end RandomMatrix

end

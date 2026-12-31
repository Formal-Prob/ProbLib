/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import ProbLib.LinearAlgebra.EigenvalueCount
public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.RandomMatrix.LocalLaw.OutsideLaw
import ProbLib.RandomMatrix.Model.SecondMoments
import ProbLib.RandomMatrix.Model.WignerSum
import ProbLib.RandomMatrix.MomentMethod.NormBound
import ProbLib.RandomMatrix.Spectral.Counting

/-!
# The norm of a Wigner-type matrix is bounded by a constant

Let `H` be a Wigner-type matrix whose variances are at most `C / N`, with relative moment bounds.
Then `‖H‖ ≤ 2 √C + δ` with overwhelming probability, for every `δ > 0`. No lower bound for the variances
is needed.

By scaling it is enough to consider `δ = 1`. The proof uses the averaged local law at distance one
from `[-2 √C, 2 √C]`. It shows that a matrix of this class has no eigenvalue within `N ^ (-2 / 3)`
of `2 √C + 1`. All multiples `t H` with `|t| ≤ 1` belong to the same class. If `λ` is an eigenvalue
of `H` with `2 √C + 1 < |λ| ≤ N`, then a suitable multiple with `t` in a grid of `N ^ 2` points has
an eigenvalue close to `2 √C + 1`. The case `|λ| > N` is excluded by the bound `‖H‖ ≤ N ^ ε`.

## Main statements

* `RandomMatrix.overwhelminglyLikely_norm_le_two_mul_sqrt_add`: the bound `2 √C + δ` for every
  `δ > 0`.
* `RandomMatrix.eigenvalueCount_closedBall_le_average`: the number of eigenvalues in an interval
  from an averaged local law.

## Tags

operator norm, local law, Wigner-type matrix, overwhelming probability
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

namespace RandomMatrix

universe u v

/-- A Hermitian matrix with eigenvalues in `[-ρ, ρ]` has norm at most `ρ`. -/
private theorem norm_le_of_forall_abs_eigenvalues_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ i, |hA.eigenvalues i| ≤ ρ) : ‖A‖ ≤ ρ := by
  have hn : ‖A‖ = ‖fun i ↦ (hA.eigenvalues i : ℂ)‖ := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      l2_opNorm_diagonal]
    rfl
  rw [hn]
  exact (pi_norm_le_iff_of_nonneg hρ).2 fun i ↦ by
    rw [Complex.norm_real]; exact h i

/-- The eigenvalues of a multiple of a Hermitian matrix. -/
private theorem exists_eigenvalues_smul_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (t : ℝ) (hB : (t • A).IsHermitian) (i : n) :
    ∃ j, hB.eigenvalues j = t * hA.eigenvalues i := by
  have h1 : t * hA.eigenvalues i ∈ spectrum ℝ (t • A) := by
    rcases eq_or_ne t 0 with rfl | ht
    · have : Nonempty n := ⟨i⟩
      simp
    · have := spectrum.smul_mem_smul_iff (r := Units.mk0 t ht).2
        (hA.eigenvalues_mem_spectrum_real i)
      exact this
  rwa [hB.spectrum_real_eq_range_eigenvalues] at h1

/-- The grid of factors is fine enough. -/
private theorem exists_factor {N : ℕ} {ρ l η : ℝ} (hN : 0 < N) (hρ : 0 < ρ) (hl : ρ < l)
    (hlN : l ≤ N) (hη : (N : ℝ)⁻¹ ≤ η) :
    ∃ j : Fin (N ^ 2), |((j : ℕ) + 1 : ℝ) / N ^ 2 * l - ρ| ≤ η := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hl0 : 0 < l := hρ.trans hl
  set y := (N : ℝ) ^ 2 * (ρ / l) with hy
  have hy0 : 0 < y := by positivity
  have hyN : y ≤ N ^ 2 := mul_le_of_le_one_right (by positivity) ((div_le_one hl0).2 hl.le)
  have h1 : 0 < ⌈y⌉₊ := Nat.ceil_pos.2 hy0
  have h2 : ⌈y⌉₊ ≤ N ^ 2 := Nat.ceil_le.2 (by exact_mod_cast hyN)
  refine ⟨⟨⌈y⌉₊ - 1, by lia⟩, ?_⟩
  have h3 : ((⌈y⌉₊ - 1 : ℕ) : ℝ) + 1 = ⌈y⌉₊ := by
    exact_mod_cast Nat.sub_add_cancel h1
  simp only [h3]
  have h4 := Nat.le_ceil y
  have h5 := (Nat.ceil_lt_add_one hy0.le).le
  have h6 : (⌈y⌉₊ : ℝ) / N ^ 2 * l - ρ = (⌈y⌉₊ - y) * (l / N ^ 2) := by
    rw [hy]; field_simp
  rw [h6, abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
  calc (⌈y⌉₊ - y) * (l / N ^ 2) ≤ 1 * (N / N ^ 2) := by gcongr; linarith
    _ = (N : ℝ)⁻¹ := by field_simp
    _ ≤ η := hη

/-- **The number of eigenvalues from an averaged local law.** If the diagonal of the Green function
at `E + i η` is close to `m` on average, then the number of eigenvalues within distance `η` of `E`
is at most `2 η N` times the average of `Im m` and the error. -/
-- leanbrowse: supporting = the trace in terms of the average
@[blueprint "lem:eigenvalue-count-average"
  (title := /-- Eigenvalues in an interval from an averaged local law -/)
  (statement := /-- Let $A$ be a Hermitian $N\times N$ matrix, $N\ge1$, $E\in\mathbb R$, $\eta>0$ and $m\in\mathbb C^N$. Let $G$ be the Green function of $A$ at $E+i\eta$, \cref{def:green-function}. The number of eigenvalues in $[E-\eta,E+\eta]$, \cref{def:eigenvalue-count}, is at most $2\eta N\big(\frac1N\sum_k\operatorname{Im}m_k+\big|\frac1N\sum_k(G_{kk}-m_k)\big|\big)$. -/)
  (proof := /-- By \cref{prop:eigenvalue-count-trace} the number is at most $2\eta\operatorname{Im}\operatorname{tr}G$. Write $G_{kk}=m_k+(G_{kk}-m_k)$. -/)
  (latexEnv := "lemma")]
theorem eigenvalueCount_closedBall_le_average {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (m : n → ℂ) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    (hA.eigenvalueCount (Metric.closedBall E η) : ℝ) ≤ 2 * η * (Fintype.card n *
      ((Fintype.card n : ℝ)⁻¹ * ∑ k, (m k).im + ‖(Fintype.card n : ℂ)⁻¹ *
        ∑ k, (greenFunction A (E + η * Complex.I) k k - m k)‖)) := by
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  refine (hA.eigenvalueCount_closedBall_le_trace E hη).trans ?_
  have h : (greenFunction A (E + η * Complex.I)).trace.im = Fintype.card n *
      ((Fintype.card n : ℝ)⁻¹ * ∑ k, (m k).im + ((Fintype.card n : ℂ)⁻¹ *
        ∑ k, (greenFunction A (E + η * Complex.I) k k - m k)).im) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, ← mul_add,
      ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
    simp [trace, Complex.im_sum]
  rw [h]
  gcongr
  exact Complex.im_le_norm _

/-- The size of the errors at height `N ^ (-2 / 3)`. -/
private theorem outsideErrorSize_sq_le {N : ℕ} (hN : (1 : ℝ) ≤ N) :
    outsideErrorSize N ((N : ℝ) ^ (-(2 / 3) : ℝ)) ^ 2 ≤ (N : ℝ) ^ (-(1 / 2) : ℝ) := by
  have h0 : (0 : ℝ) < N := by linarith
  have h1 : outsideErrorSize N ((N : ℝ) ^ (-(2 / 3) : ℝ)) ≤ (N : ℝ) ^ (-(1 / 4) : ℝ) := by
    refine max_le ?_ (le_of_eq ?_)
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h0.le]
      exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    · rw [← Real.rpow_one_add' h0.le (by norm_num), ← Real.rpow_mul h0.le]
      norm_num
  have h2 : 0 ≤ outsideErrorSize N ((N : ℝ) ^ (-(2 / 3) : ℝ)) :=
    (by positivity : (0 : ℝ) ≤ (√(N : ℝ))⁻¹).trans (le_max_left _ _)
  refine (pow_le_pow_left₀ h2 h1 2).trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
  norm_num

section Family

variable {ι : Type*} {Ω : ι → Type v} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {C : ℝ} {μ : ℕ → ℝ}

/-- No eigenvalue is close to `2 √C + 1`. -/
private theorem overwhelminglyLikely_forall_eigenvalues_notMem [∀ i, Nonempty (n i)]
    (hW : ∀ i, IsWignerType (H i) (P i)) (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
    (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | ∀ j, (Fintype.card (n i) : ℝ) ^ (-(2 / 3) : ℝ) <
        |((hW i).isHermitian ω).eigenvalues j - (2 * √C + 1)|} := by
  let (i : ι) : MeasurableSpace (n i) := ⊤
  have (i : ι) : DiscreteMeasurableSpace (n i) := ⟨fun _ ↦ trivial⟩
  set ρ := 2 * √C + 1 with hρ
  have hρ1 : 1 ≤ ρ := by have := Real.sqrt_nonneg C; linarith
  have hN (i : ι) : (1 : ℝ) ≤ Fintype.card (n i) := by exact_mod_cast Fintype.card_pos (α := n i)
  set η : ι → ℝ := fun i ↦ (Fintype.card (n i) : ℝ) ^ (-(2 / 3) : ℝ) with hη
  have hη0 (i : ι) : 0 < η i := by have := hN i; positivity
  have hη1 (i : ι) : η i ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hN i) (by norm_num)
  let z : ι → ℂ := fun i ↦ ρ + η i * Complex.I
  have hzi (i : ι) : (z i).im = η i := by simp [z]
  have hzr (i : ι) : (z i).re = ρ := by simp [z]
  have hz₀ (i : ι) : 2 * √C + 1 ≤ ‖z i‖ := by
    calc 2 * √C + 1 = (z i).re := (hzr i).symm
      _ ≤ _ := Complex.re_le_norm _
  have h := stochDominated_norm_average_sub_solution_of_le_norm (z := z) (γ := 1 / 3) (R := ρ + 1)
    hW hC hμ (by norm_num) (fun i ↦ by rw [hzi]; norm_num [hη]) (fun i ↦ (hzi i).trans_le (hη1 i))
    hz₀ (fun i ↦ by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [hzr, hzi, abs_of_pos (hη0 i), abs_of_pos (by linarith)]
      linarith [hη1 i]) (w := fun _ _ ↦ 1) (by simp)
  refine (h (1 / 12) (by norm_num)).mono_eventually ?_
  filter_upwards [eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) 8
    (show (-(1 / 12) : ℝ) < 0 by norm_num)] with i hi ω hω j
  by_contra! hj
  have hA := (hW i).isHermitian ω
  have h0 := hN i
  have hN0 : (0 : ℝ) < Fintype.card (n i) := by linarith
  have h1 := eigenvalueCount_closedBall_le_average hA
    (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i)) ρ (hη0 i)
  have h2 : 1 ≤ hA.eigenvalueCount (Metric.closedBall ρ (η i)) := by
    rw [Matrix.IsHermitian.eigenvalueCount, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero,
      Set.ncard_pos (Set.toFinite _)]
    exact ⟨j, by simpa [Real.dist_eq] using hj⟩
  have h3 := average_im_solution_le_im (varianceMatrix_nonneg (H i) (P i)) (hC i)
    ((hη0 i).trans_eq (hzi i).symm) (hz₀ i)
  have h5 := (hω : _ ≤ _)
  simp only [one_mul] at h5
  rw [hzi] at h3 h5
  have h6 := h5.trans (mul_le_mul_of_nonneg_left (outsideErrorSize_sq_le h0) (by positivity))
  rw [show (ρ : ℂ) + (η i : ℂ) * Complex.I = z i from rfl] at h1
  have h7 : (1 : ℝ) ≤ 2 * η i * (Fintype.card (n i) * (η i + (Fintype.card (n i) : ℝ) ^
      (1 / 12 : ℝ) * (Fintype.card (n i) : ℝ) ^ (-(1 / 2) : ℝ))) := by
    refine (show (1 : ℝ) ≤ _ by exact_mod_cast h2).trans (h1.trans ?_)
    have := (hη0 i).le
    gcongr
  have h8 : 2 * η i * (Fintype.card (n i) * (η i + (Fintype.card (n i) : ℝ) ^
      (1 / 12 : ℝ) * (Fintype.card (n i) : ℝ) ^ (-(1 / 2) : ℝ))) =
      2 * ((Fintype.card (n i) : ℝ) ^ (-(1 / 3) : ℝ) +
        (Fintype.card (n i) : ℝ) ^ (-(1 / 12) : ℝ)) := by
    have e1 : (Fintype.card (n i) : ℝ) ^ (-(1 / 3) : ℝ) = η i * Fintype.card (n i) * η i := by
      rw [hη, ← Real.rpow_add_one hN0.ne', ← Real.rpow_add hN0]; norm_num
    have e2 : (Fintype.card (n i) : ℝ) ^ (-(1 / 12) : ℝ) = η i * Fintype.card (n i) *
        ((Fintype.card (n i) : ℝ) ^ (1 / 12 : ℝ) * (Fintype.card (n i) : ℝ) ^ (-(1 / 2) : ℝ)) := by
      rw [hη, ← Real.rpow_add_one hN0.ne', ← Real.rpow_add hN0, ← Real.rpow_add hN0]; norm_num
    rw [e1, e2]; ring
  have h9 : (Fintype.card (n i) : ℝ) ^ (-(1 / 3) : ℝ) ≤
      (Fintype.card (n i) : ℝ) ^ (-(1 / 12) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h0 (by norm_num)
  rw [Real.rpow_zero] at hi
  linarith

/-- The bound for `δ = 1` and matrices of positive dimension. -/
private theorem overwhelminglyLikely_norm_le_of_nonempty [∀ i, Nonempty (n i)]
    (hW : ∀ i, IsWignerType (H i) (P i)) (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
    (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦ {ω | ‖H i ω‖ ≤ 2 * √C + 1} := by
  let κ (i : ι) := Fin (Fintype.card (n i) ^ 2) × Bool
  let t (i : ι) (k : κ i) : ℝ :=
    (if k.2 then 1 else -1) * (((k.1 : ℕ) + 1 : ℝ) / Fintype.card (n i) ^ 2)
  have ht (i : ι) (k : κ i) : t i k ^ 2 ≤ 1 := by
    have h1 : ((k.1 : ℕ) + 1 : ℝ) ≤ Fintype.card (n i) ^ 2 := by exact_mod_cast k.1.isLt
    have h2 : ((k.1 : ℕ) + 1 : ℝ) / Fintype.card (n i) ^ 2 ≤ 1 :=
      div_le_one_of_le₀ h1 (by positivity)
    have h3 : (0 : ℝ) ≤ ((k.1 : ℕ) + 1 : ℝ) / Fintype.card (n i) ^ 2 := by positivity
    simp only [t, mul_pow]
    split_ifs <;> nlinarith
  have hW' (q : Σ i, κ i) : IsWignerType (fun ω ↦ t q.1 q.2 • H q.1 ω) (P q.1) := (hW q.1).smul _
  have h1 := overwhelminglyLikely_forall_eigenvalues_notMem (P := fun q : Σ i, κ i ↦ P q.1)
    (n := fun q ↦ n q.1) (H := fun q ω ↦ t q.1 q.2 • H q.1 ω) (C := C) (μ := μ) hW' (fun q a b ↦ by
      rw [(varianceMatrix_smul (H q.1) (P q.1) _ a b).1]
      exact (mul_le_of_le_one_left (varianceMatrix_nonneg _ _ a b) (ht _ _)).trans (hC q.1 a b))
    fun q ↦ (hμ q.1).smul _
  have h2 := OverwhelminglyLikely.iInter (size := fun i ↦ Fintype.card (n i)) (κ := κ) (C := 3)
    (A := fun i k ↦ {ω | ∀ j, (Fintype.card (n i) : ℝ) ^ (-(2 / 3) : ℝ) <
      |((hW' ⟨i, k⟩).isHermitian ω).eigenvalues j - (2 * √C + 1)|}) (by
        filter_upwards [eventually_le_size (fun i ↦ Fintype.card (n i)) 2] with i hi
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
          show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg (Fintype.card (n i) : ℝ))]) h1
  refine (h2.inter (overwhelminglyLikely_norm_le_rpow hW hC hμ one_pos)).mono fun i ω hω ↦ ?_
  have hN : 0 < Fintype.card (n i) := Fintype.card_pos
  have hN1 : (1 : ℝ) ≤ Fintype.card (n i) := by exact_mod_cast hN
  have hA := (hW i).isHermitian ω
  have hρ : 0 < 2 * √C + 1 := by positivity
  refine norm_le_of_forall_abs_eigenvalues_le hA hρ.le fun j ↦ ?_
  by_contra! hj
  have h3 : |hA.eigenvalues j| ≤ Fintype.card (n i) := by
    have h4 := spectrum.norm_le_norm_of_mem (hA.eigenvalues_mem_spectrum_real j)
    have h5 : ‖H i ω‖ ≤ (Fintype.card (n i) : ℝ) ^ (1 : ℝ) := hω.2
    rw [Real.rpow_one] at h5
    exact h4.trans h5
  obtain ⟨k, hk⟩ := exists_factor hN hρ hj h3
    (η := (Fintype.card (n i) : ℝ) ^ (-(2 / 3) : ℝ)) (by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
  have h6 (b : Bool) (hb : (if b then 1 else -1) * hA.eigenvalues j = |hA.eigenvalues j|) :
      False := by
    obtain ⟨l, hl⟩ := exists_eigenvalues_smul_eq hA (t i (k, b)) ((hW' ⟨i, (k, b)⟩).isHermitian ω) j
    have h7 := Set.mem_iInter.1 hω.1 (k, b) l
    rw [hl] at h7
    refine absurd hk (not_le.2 (h7.trans_eq ?_))
    simp only [t]
    rw [mul_right_comm, hb, mul_comm]
  rcases le_total 0 (hA.eigenvalues j) with h | h
  · exact h6 true (by rw [abs_of_nonneg h]; simp)
  · exact h6 false (by rw [abs_of_nonpos h]; simp)

/-- **The norm of a Wigner-type matrix is bounded by any constant larger than `2 √C`.** Let the
variances be at most `C / N` and let the moments be bounded relative to the variances. Then
`‖H‖ ≤ 2 √C + δ` with overwhelming probability, uniformly over the family. The endpoint `2 √C` is
optimal if all variances are equal to `C / N`. -/
@[blueprint "thm:norm-constant"
  (title := /-- The norm is bounded by a constant -/)
  (statement := /-- Consider a family of random matrices $H$ of Wigner type, \cref{def:wigner-type}, of dimension $N$ with variances at most $C/N$ and uniform relative moment bounds, \cref{def:relative-moment-bounds}. Let $\delta>0$. Then $\|H\|\le2\sqrt C+\delta$ with overwhelming probability, \cref{def:overwhelming}. -/)
  (proof := /-- First let $\delta=1$. Let $\rho=2\sqrt C+1$ and $\eta=N^{-2/3}$. By \cref{thm:averaged-local-law-away} at $z=\rho+i\eta$, where $\frac1N\sum_a\operatorname{Im}m_a\le\eta$ by \cref{lem:average-im-away}, $2\eta\operatorname{Im}\operatorname{tr}G(z)\le2(N^{-1/3}+N^{-1/12})<1$ for large $N$, so that $H$ has no eigenvalue in $[\rho-\eta,\rho+\eta]$, \cref{lem:eigenvalue-count-average}. The matrices $tH$ with $|t|\le1$ satisfy the same hypotheses, \cref{lem:wigner-smul,lem:moment-bounds-smul,lem:variance-matrix-smul}. So there is one event on which this holds for all $\pm\frac j{N^2}H$, $1\le j\le N^2$, and $\|H\|\le N$, \cref{cor:norm-small-power-overwhelming}. If $\lambda$ were an eigenvalue of $H$ with $\rho<|\lambda|\le N$, then for some $j$ the number $\frac j{N^2}|\lambda|$ would be within $\frac1N\le\eta$ of $\rho$. In general apply the case $\delta=1$ to $\delta^{-1}H$, whose variances are at most $\delta^{-2}C/N$. -/)
  (latexEnv := "theorem")]
theorem overwhelminglyLikely_norm_le_two_mul_sqrt_add
    (hW : ∀ i, IsWignerType (H i) (P i)) (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
    (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ) {δ : ℝ} (hδ : 0 < δ) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦ {ω | ‖H i ω‖ ≤ 2 * √C + δ} := by
  intro D hD
  have (i : {i // Nonempty (n i)}) : Nonempty (n i) := i.property
  obtain ⟨N₀, h⟩ := overwhelminglyLikely_norm_le_of_nonempty (ι := {i // Nonempty (n i)})
    (P := fun i ↦ P i) (n := fun i ↦ n i) (H := fun i ω ↦ δ⁻¹ • H i ω) (C := δ⁻¹ ^ 2 * C) (μ := μ)
    (fun i ↦ (hW i).smul _) (fun i a b ↦ by
      rw [(varianceMatrix_smul (H i) (P i) _ a b).1, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hC i a b) (by positivity)) (fun i ↦ (hμ i).smul _) D hD
  refine ⟨N₀ ⊔ 1, fun i hi ↦ (measure_mono (Set.compl_subset_compl.2 fun ω hω ↦ ?_)).trans
    (h ⟨i, Fintype.card_pos_iff.1 (le_sup_right.trans hi)⟩ (le_sup_left.trans hi))⟩
  have h1 : ‖δ⁻¹ • H i ω‖ ≤ 2 * √(δ⁻¹ ^ 2 * C) + 1 := hω
  rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), inv_mul_le_iff₀ hδ] at h1
  refine h1.trans_eq ?_
  field_simp

end Family

end RandomMatrix

end

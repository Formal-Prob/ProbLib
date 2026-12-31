/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.QVE.DiagonalError
public import ProbLib.RandomMatrix.LocalLaw.CentredInverse
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.Analysis.LpNormBound
import ProbLib.Analysis.PowerScales
import ProbLib.LinearAlgebra.Resolvent.Measurable
import ProbLib.Probability.FluctuationAveraging
import ProbLib.Probability.StochasticDomination.Indicator
import ProbLib.Probability.StochasticDomination.Moment
import ProbLib.RandomMatrix.LocalLaw.LargeDeviation
import ProbLib.RandomMatrix.LocalLaw.SelfConsistent
import ProbLib.RandomMatrix.Model.Independence
import ProbLib.RandomMatrix.Model.MomentBounds
import ProbLib.RandomMatrix.Model.RowForms

/-!
# Fluctuation averaging for Wigner-type matrices

Let `H` be a Wigner-type matrix of dimension `N`, let `a` be a deterministic real vector, and let `G` be
the Green function of `A = H - diag a` at `z`, where `Im z ≥ N ^ (-1 + γ)`. Suppose that the diagonal
entries of `G` and their inverses are bounded and that the off-diagonal entries are dominated by a
deterministic `Ψ` with `N ^ (-1 / 2) ≤ Ψ ≤ N ^ (-c)`. The centred inverse diagonal entries, and the errors
in the quadratic vector equation, are then of size `Ψ`. Their averages with bounded deterministic weights
are of size `Ψ ^ 2`.

All statements are for a family of matrices, spectral parameters and weights, one for each `i : ι`,
and are uniform over the family.

## Main statements

* `RandomMatrix.stochDominated_norm_average_centredInverse`: averages of the centred inverses.
* `RandomMatrix.stochDominated_norm_average_sub_condExp`: the same with conditional expectations.
* `RandomMatrix.stochDominated_norm_average_diagonalError`: averages of the errors in the equation.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017]
* [L. Erdős, A. Knowles, H.-T. Yau, *Averaging fluctuations in resolvents of random band matrices*]
  [erdos_knowles_yau2013]

## Tags

random matrix, local law, fluctuation averaging, Green function, stochastic domination
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open QVE (diagonalError)

namespace RandomMatrix

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  {H A : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {a : ∀ i, n i → ℝ} {z : ι → ℂ}
  {C K c γ : ℝ} {μ : ℕ → ℝ} {Ψ : ι → ℝ} {p : ℕ}

/-! ### The good event -/

/-- The event that the Green functions of all minors without at most `2 p` indices are nearly
diagonal, with off-diagonal entries of size `N ^ δ * Ψ`. -/
private def goodEvent (A : ∀ i, Ω i → Matrix (n i) (n i) ℂ) (z : ι → ℂ) (K : ℝ) (Ψ : ι → ℝ) (p : ℕ)
    (δ : ℝ) (i : ι) : Set (Ω i) :=
  {ω | ∀ T : Finset (n i), T.card ≤ 2 * p → (greenMinor (A i ω) T (z i)).IsNearDiagonal (2 * K)
    (2 * ((Fintype.card (n i) : ℝ) ^ δ * Ψ i))}

omit [∀ i, DecidableEq (n i)] in
/-- `M * N ^ δ * Ψ` is small for `δ < c`. -/
private theorem eventually_mul_rpow_mul_le_one (hΨ : ∀ i, Ψ i ≤ (Fintype.card (n i) : ℝ) ^ (-c))
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : δ < c) : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      M * ((Fintype.card (n i) : ℝ) ^ δ * Ψ i) ≤ 1 := by
  filter_upwards [eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) M
    (show δ - c < 0 by linarith), eventually_le_size (fun i ↦ Fintype.card (n i)) 1] with i hi h1
  rw [Real.rpow_zero] at hi
  refine le_trans ?_ hi
  rw [sub_eq_add_neg, Real.rpow_add (by linarith)]
  gcongr
  exact hΨ i

private theorem overwhelminglyLikely_goodEvent (hW : ∀ i, IsWignerType (H i) (P i))
    (hA : ∀ i ω, A i ω = H i ω - diagonal fun k ↦ (a i k : ℂ))
    (hη : ∀ i, n i → 0 < (z i).im) (hK : 1 ≤ K) (hΨ0 : ∀ i, 0 ≤ Ψ i)
    (hΨ : ∀ i, Ψ i ≤ (Fintype.card (n i) : ℝ) ^ (-c))
    (hdiag : OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦ {ω | ∀ k,
      ‖greenFunction (A i ω) (z i) k k‖ ≤ K ∧ ‖(greenFunction (A i ω) (z i) k k)⁻¹‖ ≤ K})
    (hoff : StochDominated (fun q : Σ i, {x : n i × n i // x.1 ≠ x.2} ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖greenFunction (A q.1 ω) (z q.1) q.2.val.1 q.2.val.2‖) fun q _ ↦ Ψ q.1)
    (p : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδc : δ < c) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) (goodEvent A z K Ψ p δ) := by
  have h1 := StochDominated.forall_le (C := 2) (κ := fun i ↦ {x : n i × n i // x.1 ≠ x.2})
    (U := fun i x ω ↦ ‖greenFunction (A i ω) (z i) x.val.1 x.val.2‖) (V := fun i _ _ ↦ Ψ i)
    (.of_forall fun i ↦ by
      rw [Real.rpow_two, sq]
      exact_mod_cast (Fintype.card_subtype_le _).trans_eq (Fintype.card_prod _ _)) hoff hδ
  refine (hdiag.inter h1).mono_eventually ?_
  filter_upwards [eventually_mul_rpow_mul_le_one hΨ
    (show 0 ≤ 16 * ((2 * p : ℕ) : ℝ) * K by positivity) hδc,
    eventually_le_size (fun i ↦ Fintype.card (n i)) 1] with i hi hN ω ⟨hd, ho⟩ T hT
  have h2 : (greenFunction (A i ω) (z i)).IsNearDiagonal K
      ((Fintype.card (n i) : ℝ) ^ δ * Ψ i) :=
    ⟨fun k ↦ (hd k).1, fun k ↦ (hd k).2, fun k l hkl ↦ ho ⟨(k, l), hkl⟩⟩
  obtain ⟨k⟩ : Nonempty (n i) := Fintype.card_pos_iff.1 (by exact_mod_cast hN)
  exact h2.greenMinor ((hW i).isHermitian_of_eq (hA i) ω) (hη i k).ne' hK
    (mul_nonneg (by positivity) (hΨ0 i))
    hi hT

/-! ### Size of the centred inverses and of their mixed differences -/

/-- `Ψ ≥ N ^ (-1 / 2)` in two other forms. -/
private theorem inv_sqrt_le_and_one_le {N : ℕ} (hN : 0 < N) {x : ℝ} (h : (√N)⁻¹ ≤ x) :
    0 < x ∧ 1 ≤ N * x ^ 2 := by
  have h0 : (0 : ℝ) < √N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  refine ⟨(inv_pos.2 h0).trans_le h, ?_⟩
  calc (1 : ℝ) = N * (√N)⁻¹ ^ 2 := by
        rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), mul_inv_cancel₀]
        exact_mod_cast hN.ne'
    _ ≤ _ := by gcongr

section Size

variable (hW : ∀ i, IsWignerType (H i) (P i)) (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
  (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ)
  (hA : ∀ i ω, A i ω = H i ω - diagonal fun k ↦ (a i k : ℂ))
  (hη : ∀ i, n i → 0 < (z i).im) (hK : 1 ≤ K)
  (hΨ₁ : ∀ i, (√(Fintype.card (n i)))⁻¹ ≤ Ψ i)
  (hΨ₂ : ∀ i, Ψ i ≤ (Fintype.card (n i) : ℝ) ^ (-c)) (hc : 0 < c)

include hW hC hμ hA hη hK hΨ₁ hc in
/-- The centred inverses are of size `Ψ`. -/
private theorem stochDominated_norm_centredInverse
    (hgood : ∀ δ, 0 < δ → δ < c →
      OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) (goodEvent A z K Ψ p δ))
    {k : ∀ i, n i} {V : ∀ i, Finset (n i)}
    (hk : ∀ i, k i ∉ V i) (hV : ∀ i, (V i).card < 2 * p) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖centredInverse (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) (k i) (V i)‖)
      fun i _ ↦ Ψ i := by
  have hΨ0 (i) : 0 ≤ Ψ i := le_trans (by positivity) (hΨ₁ i)
  have h1 := stochDominated_norm_entry hW hC hμ k k
  have h2 := stochDominated_norm_quadratic_greenMinor_sub hW hC hμ hA (k := k)
    (T := fun i ↦ insert (k i) (V i)) (by simp) z
  have h3 : StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ √(∑ a, ∑ b, ‖greenMinor (A i ω) (insert (k i) (V i)) (z i) a b‖ ^ 2) /
        Fintype.card (n i)) fun i _ ↦ Ψ i := by
    intro ε hε
    obtain ⟨δ, hδ, hδε, hδc⟩ : ∃ δ, 0 < δ ∧ δ < ε ∧ δ < c :=
      ⟨min ε c / 2, by positivity, by linarith [min_le_left ε c, lt_min hε hc],
        by linarith [min_le_right ε c, lt_min hε hc]⟩
    refine (hgood δ hδ hδc).mono_eventually ?_
    filter_upwards [eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) (2 * K + 2) hδε,
      eventually_le_size (fun i ↦ Fintype.card (n i)) 1] with i hi hN ω hω
    have h4 := hΨ0 i
    have hT : (insert (k i) (V i)).card ≤ 2 * p := (card_insert_le _ _).trans (hV i)
    have hG : (greenMinor (A i ω) (insert (k i) (V i)) (z i)).IsNearDiagonal (2 * K)
      (2 * ((Fintype.card (n i) : ℝ) ^ δ * Ψ i)) := hω _ hT
    have h5 := hG.sqrt_sum_norm_sq_div_card_le (by positivity)
    have h6 : (1 : ℝ) ≤ (Fintype.card (n i) : ℝ) ^ δ := Real.one_le_rpow hN hδ.le
    calc _ ≤ 2 * K * (√(Fintype.card (n i)))⁻¹ + 2 * ((Fintype.card (n i) : ℝ) ^ δ * Ψ i) := h5
      _ ≤ 2 * K * ((Fintype.card (n i) : ℝ) ^ δ * Ψ i) +
          2 * ((Fintype.card (n i) : ℝ) ^ δ * Ψ i) := by
        gcongr
        exact (hΨ₁ i).trans (le_mul_of_one_le_left h4 h6)
      _ = (2 * K + 2) * (Fintype.card (n i) : ℝ) ^ δ * Ψ i := by ring
      _ ≤ _ := by gcongr
  have h4 : StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖H i ω (k i) (k i)‖) fun i _ ↦ Ψ i :=
    h1.mono (fun i ω ↦ le_refl ‖H i ω (k i) (k i)‖) fun i _ ↦ hΨ₁ i
  refine ((h4.add (h2.trans h3)).mono_const zero_le_two (fun i _ ↦ hΨ0 i)
    fun i _ ↦ (two_mul (Ψ i)).ge).mono (fun i ω ↦ ?_) fun i _ ↦ le_refl (Ψ i)
  have hH : H i ω (k i) (k i) = A i ω (k i) (k i) + a i (k i) := by simp [hA]
  rw [centredInverse_eq _ _ ((hW i).isHermitian_of_eq (hA i) ω) (hη i (k i)).ne' (hk i), hH]
  exact norm_sub_le _ _

include hW hC hμ hA hη hK hΨ₁ hΨ₂ hc in
/-- The mixed differences of the centred inverses gain one factor `Ψ` for every direction. -/
private theorem stochDominated_norm_mixedDiff_centredInverse
    (hgood : ∀ δ, 0 < δ → δ < c →
      OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) (goodEvent A z K Ψ p δ))
    {k : ∀ i, n i} {J V : ∀ i, Finset (n i)} (hk : ∀ i, k i ∉ J i ∪ V i)
    (hJV : ∀ i, (J i ∪ V i).card < 2 * p) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖mixedDiff (J i)
        (centredInverse (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) (k i)) (V i)‖)
      fun i _ ↦ Ψ i ^ (1 + (J i).card) := by
  choose c₀ hc₀ hb using exists_forall_norm_mixedDiff_centredInverse_le (2 * K) C
  have h1 := stochDominated_norm_centredInverse hW hC hμ hA hη hK hΨ₁ hc hgood (V := V)
    (fun i ↦ notMem_mono subset_union_right (hk i))
    fun i ↦ (card_le_card subset_union_right).trans_lt (hJV i)
  intro ε hε
  obtain ⟨δ, hδ, hδε, hδc⟩ : ∃ δ, 0 < δ ∧ δ * (2 * p : ℕ) < ε ∧ δ < c := by
    have h2 : 0 < min (ε / ((2 * p : ℕ) + 1)) c := lt_min (by positivity) hc
    refine ⟨min (ε / ((2 * p : ℕ) + 1)) c / 2, by positivity, ?_, ?_⟩
    · have h3 := min_le_left (ε / ((2 * p : ℕ) + 1 : ℝ)) c
      rw [le_div_iff₀ (by positivity)] at h3
      nlinarith
    · linarith [min_le_right (ε / ((2 * p : ℕ) + 1 : ℝ)) c]
  refine ((h1 ε hε).inter (hgood δ hδ hδc)).mono_eventually ?_
  filter_upwards [eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i))
    ((∑ r ∈ range (2 * p), c₀ r) * 2 ^ (2 * p)) hδε,
    eventually_le_size (fun i ↦ Fintype.card (n i)) 1,
    eventually_mul_rpow_mul_le_one hΨ₂ zero_le_two hδc] with i hi hN hψ1 ω ⟨hω, hG⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  obtain ⟨hΨ0, hNΨ⟩ := inv_sqrt_le_and_one_le (by exact_mod_cast hN) (hΨ₁ i)
  rcases (J i).eq_empty_or_nonempty with h0 | h0
  · simpa [h0] using hω
  set N : ℝ := (Fintype.card (n i) : ℝ)
  have hNδ : 1 ≤ N ^ δ := Real.one_le_rpow hN hδ.le
  have hr : (J i).card < 2 * p := (card_le_card subset_union_left).trans_lt (hJV i)
  have h2 := hb (J i).card (d := a i) (varianceMatrix_nonneg _ _) (hC i)
    ((hW i).isHermitian_of_eq (hA i) ω) (hη i (k i)).ne' (by positivity) hψ1
    (hNΨ.trans (by gcongr; nlinarith)) h0 rfl (hk i) fun T hT ↦
      hG T ((card_le_card hT).trans ((card_insert_le _ _).trans (hJV i)))
  refine h2.trans ?_
  calc c₀ (J i).card * (2 * (N ^ δ * Ψ i)) ^ (1 + (J i).card)
      = c₀ (J i).card * ((2 * N ^ δ) ^ (1 + (J i).card)) * Ψ i ^ (1 + (J i).card) := by
        rw [← mul_assoc 2, mul_pow, mul_assoc]
    _ ≤ (∑ r ∈ range (2 * p), c₀ r) * ((2 * N ^ δ) ^ (2 * p)) * Ψ i ^ (1 + (J i).card) := by
        gcongr
        · exact sum_nonneg fun r _ ↦ hc₀ r
        · exact single_le_sum (fun r _ ↦ hc₀ r) (mem_range.2 hr)
        · linarith
        · lia
    _ = (∑ r ∈ range (2 * p), c₀ r) * 2 ^ (2 * p) * N ^ (δ * (2 * p : ℕ)) *
          Ψ i ^ (1 + (J i).card) := by
        rw [mul_pow, Real.rpow_mul_natCast (by positivity)]
        ring
    _ ≤ _ := by gcongr

end Size

/-! ### A rough moment bound -/

/-- The Hilbert–Schmidt norm of the Green function of a minor is bounded by a power of the
dimension. -/
private theorem eLpNorm_sqrt_sum_norm_sq_greenMinor_le {n Ω : Type*} [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {P : Measure Ω} {H A : Ω → Matrix n n ℂ} {a : n → ℝ} {z : ℂ}
    (h : IsWignerType H P) (hA : ∀ ω, A ω = H ω - diagonal fun k ↦ (a k : ℂ))
    (hz : 0 < z.im) (hz' : (Fintype.card n : ℝ)⁻¹ ≤ z.im) (hN : (1 : ℝ) ≤ Fintype.card n)
    (T : Finset n) (r : ENNReal) :
    eLpNorm (fun ω ↦ √(∑ i, ∑ j, ‖greenMinor (A ω) T z i j‖ ^ 2)) r P ≤
      ENNReal.ofReal ((Fintype.card n : ℝ) ^ 2) := by
  have := h.isProbabilityMeasure
  have hm {g : Ω → Matrix n n ℂ} (hg : ∀ k l, Measurable fun ω ↦ g ω k l) :
      Measurable fun ω ↦ √(∑ k, ∑ l, ‖g ω k l‖ ^ 2) := by fun_prop
  refine (eLpNorm_le_of_ae_bound (hm (h.measurable_greenMinor hA T z)).aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)).trans_eq (by rw [measure_univ, ENNReal.one_rpow, one_mul])
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc _ ≤ ∑ _a : n, ∑ _b : n, (Fintype.card n : ℝ) ^ 2 := by
        refine sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ ?_
        gcongr
        refine ((h.isHermitian_of_eq hA ω).norm_greenMinor_apply_le hz.ne' _ _ _).trans ?_
        rw [abs_of_pos hz]
        exact inv_le_of_inv_le₀ (by positivity) hz'
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring

/-- Erasing a removed row does not change the Green function of the minor, also with a shift. -/
private theorem greenMinor_eraseIndex_sub_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (a : n → ℝ) (z : ℂ) {T : Finset n} {k : n} (hk : k ∈ T) :
    greenMinor (B.eraseIndex k - diagonal fun k ↦ (a k : ℂ)) T z =
      greenMinor (B - diagonal fun k ↦ (a k : ℂ)) T z := by
  rw [← greenMinor_eraseIndex _ z hk, ← greenMinor_eraseIndex (B - _) z hk]
  congr 1
  ext i j
  simp only [eraseIndex, of_apply, Matrix.sub_apply]
  split_ifs <;> rfl

/-- All moments of the centred inverses are bounded by a power of the dimension. -/
private theorem exists_forall_eLpNorm_centredInverse_le {q : ℕ} (hq : q ≠ 0) (C : ℝ) (μ : ℕ → ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ {n Ω : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
      {P : Measure Ω} {H A : Ω → Matrix n n ℂ} {a : n → ℝ} {z : ℂ} {k : n} {V : Finset n},
      IsWignerType H P → IsFlat (varianceMatrix H P) C → HasRelativeMomentBounds H P μ →
      (∀ ω, A ω = H ω - diagonal fun k ↦ (a k : ℂ)) →
      (Fintype.card n : ℝ)⁻¹ ≤ z.im → k ∉ V →
      eLpNorm (fun ω ↦ centredInverse (varianceMatrix H P) a (A ω) z k V) ↑(2 * q) P ≤
        ENNReal.ofReal (b * Fintype.card n) := by
  set c₁ : ℝ := |μ (2 * q)| + 1
  set c₂ : ℝ := |μ (2 * (2 * q))| + 1
  refine ⟨c₁ * √|C| + 6 * 16 ^ q * (c₂ ^ 2 * |C|), by positivity,
    fun {n Ω} _ _ _ {P H A a z k V} h hC hμ hA hz hk ↦ ?_⟩
  have := h.isProbabilityMeasure
  have hN : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos_iff.2 ⟨k⟩
  have hz0 : 0 < z.im := lt_of_lt_of_le (by positivity) hz
  set N : ℝ := (Fintype.card n : ℝ) with hNdef
  have hp1 : 1 ≤ ((2 * q : ℕ) : ENNReal) := by exact_mod_cast (by lia : 1 ≤ 2 * q)
  have h1 : eLpNorm (fun ω ↦ H ω k k) ↑(2 * q) P ≤ ENNReal.ofReal (c₁ * √|C| * N) := by
    refine (hμ.eLpNorm_le_of_isFlat hC h.measurable (by lia) k k).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc]
    gcongr
    refine (Real.sqrt_le_sqrt ((div_le_self (hC.nonneg k) hN).trans (le_abs_self C))).trans ?_
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) hN
  have h2 := h.eLpNorm_quadratic_sub_le hq
    (fun i j ↦ hμ.eLpNorm_le_of_isFlat hC h.measurable (m := 2 * (2 * q)) (by lia) i j) k
    (F := fun B ↦ greenMinor (B - diagonal fun k ↦ (a k : ℂ)) (insert k V) z)
    ((measurable_id.sub_const _).greenMinor measurable_const _)
  simp_rw [greenMinor_eraseIndex_sub_diagonal _ a z (mem_insert_self k V), ← hA] at h2
  have h3 := eLpNorm_sqrt_sum_norm_sq_greenMinor_le h hA hz0 hz hN (insert k V) ↑(2 * q)
  have h4 := h2.trans (mul_le_mul_right h3 _)
  rw [← ENNReal.ofReal_mul (by positivity), mul_pow,
    Real.sq_sqrt (div_nonneg (hC.nonneg k) (by positivity))] at h4
  have h5 (ω : Ω) : centredInverse (varianceMatrix H P) a (A ω) z k V = H ω k k +
      -(∑ i, ∑ j, H ω k i * greenMinor (A ω) (insert k V) z i j * H ω j k -
        ∑ i, varianceMatrix H P k i * greenMinor (A ω) (insert k V) z i i) := by
    rw [centredInverse_eq _ _ (h.isHermitian_of_eq hA ω) hz0.ne' hk, sub_eq_add_neg,
      sum_sum_mul_greenMinor_eq (hA ω) (mem_insert_self k V) (mem_insert_self k V)]
    simp [hA]
  simp_rw [h5]
  refine (eLpNorm_add_le_ofReal hp1 (by positivity) (by positivity) h1
    ((eLpNorm_neg _ _ P).trans_le (h4.trans (ENNReal.ofReal_le_ofReal ?_)))).trans_eq
      (congrArg _ (add_mul _ _ N).symm)
  calc _ = 6 * 16 ^ q * (c₂ ^ 2 * C) * N := by
        simp only [← hNdef, c₂]
        field_simp
    _ ≤ _ := by gcongr; exact le_abs_self C

/-! ### Averages -/

section Average

variable (hW : ∀ i, IsWignerType (H i) (P i)) (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
  (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ)
  (hA : ∀ i ω, A i ω = H i ω - diagonal fun k ↦ (a i k : ℂ))
  (hη : ∀ i, (Fintype.card (n i) : ℝ)⁻¹ ≤ (z i).im) (hη0 : ∀ i, n i → 0 < (z i).im) (hK : 1 ≤ K)
  (hΨ₁ : ∀ i, (√(Fintype.card (n i)))⁻¹ ≤ Ψ i)
  (hΨ₂ : ∀ i, Ψ i ≤ (Fintype.card (n i) : ℝ) ^ (-c)) (hc : 0 < c)

include hW hC hμ hA hη hη0 hK hΨ₁ hΨ₂ hc in
/-- The mixed differences in `L²ᵖ`, uniformly in the indices. -/
private theorem eventually_forall_eLpNorm_mixedDiff_le (hp : p ≠ 0)
    (hgood : ∀ δ, 0 < δ → δ < c →
      OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) (goodEvent A z K Ψ p δ))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in comap (fun i ↦ Fintype.card (n i)) atTop,
      ∀ (k : n i) (J V : Finset (n i)), k ∉ J ∪ V → (J ∪ V).card < 2 * p →
        eLpNorm (fun ω ↦ mixedDiff J
          (centredInverse (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) k) V) ↑(2 * p) (P i) ≤
          ENNReal.ofReal ((Fintype.card (n i) : ℝ) ^ ε * Ψ i ^ (1 + J.card)) := by
  let κ (i : ι) := {x : n i × Finset (n i) × Finset (n i) //
    x.1 ∉ x.2.1 ∪ x.2.2 ∧ (x.2.1 ∪ x.2.2).card < 2 * p}
  let indices (q : Σ i, κ i) := let (_, J, _) := q.2.val; J
  let erased (q : Σ i, κ i) := let (_, _, V) := q.2.val; V
  have data := fun q : Σ i, κ i ↦ q.2.property
  simp only [forall_and] at data
  obtain ⟨hdisjoint, hcard⟩ := data
  have := fun i ↦ (hW i).isProbabilityMeasure
  have h1 := stochDominated_norm_mixedDiff_centredInverse (ι := Σ i, κ i) (P := fun q ↦ P q.1)
    (H := fun q ↦ H q.1) (z := fun q ↦ z q.1) (Ψ := fun q ↦ Ψ q.1) (p := p) (fun q ↦ hW q.1)
    (fun q ↦ hC q.1) (fun q ↦ hμ q.1) (fun q ↦ hA q.1) (fun q ↦ hη0 q.1) hK (fun q ↦ hΨ₁ q.1)
    (fun q ↦ hΨ₂ q.1) hc (fun δ hδ hδc ↦ (hgood δ hδ hδc).comp Sigma.fst) (k := fun q ↦ q.2.val.1)
    (J := indices) (V := erased) hdisjoint hcard
  obtain ⟨b, hb0, hb⟩ := exists_forall_eLpNorm_centredInverse_le (q := 2 * p) (by lia) C μ
  have h2 := h1.eLpNorm_le (c := p) (C := 2) (p := 2 * p) ?_ (by lia) ?_ hε
  · simp only [eventually_comap] at h2 ⊢
    exact h2.mono fun N hN i hi k J V hk hJV ↦ hN ⟨i, ⟨(k, J, V), hk, hJV⟩⟩ hi
  · filter_upwards [eventually_le_size (fun q : Σ i, κ i ↦ Fintype.card (n q.1)) 1] with q hN
    have h3 := hΨ₁ q.1
    have h4 : (√(Fintype.card (n q.1)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hN)
    have h5 : 1 + (indices q).card ≤ 2 * p := by
      rw [add_comm]
      exact Nat.succ_le_of_lt ((card_le_card (subset_union_left (s₂ := erased q))).trans_lt
        (hcard q))
    calc ((Fintype.card (n q.1) : ℕ) : ℝ) ^ (-(p : ℝ))
        = (√(Fintype.card (n q.1)))⁻¹ ^ (2 * p) := by
          rw [inv_pow, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _),
            Real.rpow_natCast]
      _ ≤ (√(Fintype.card (n q.1)))⁻¹ ^ (1 + (indices q).card) :=
          pow_le_pow_of_le_one (by positivity) h4 h5
      _ ≤ _ := by gcongr
  · filter_upwards [eventually_le_size (fun q : Σ i, κ i ↦ Fintype.card (n q.1)) (2 ^ (2 * p) * b),
      eventually_le_size (fun q : Σ i, κ i ↦ Fintype.card (n q.1)) 1] with q hNb hN
    have h3 (T) (hT : T ∈ (indices q).powerset) : eLpNorm (fun ω ↦ (-1 : ℤ) ^ T.card •
        centredInverse (varianceMatrix (H q.1) (P q.1)) (a q.1) (A q.1 ω) (z q.1) q.2.val.1
          (T ∪ (erased q))) ↑(2 * (2 * p)) (P q.1) ≤
        ENNReal.ofReal (b * Fintype.card (n q.1)) := by
      simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      refine (eLpNorm_const_smul ((-1 : ℂ) ^ T.card) _ _ (P q.1)).trans_le ?_
      rw [← ofReal_norm, norm_pow, norm_neg, norm_one, one_pow, ENNReal.ofReal_one, one_mul]
      exact hb (hW q.1) (hC q.1) (hμ q.1) (hA q.1) (hη q.1)
        (notMem_mono (union_subset_union_left (mem_powerset.1 hT)) (hdisjoint q))
    refine (eLpNorm_sum_le_ofReal (by exact_mod_cast (by lia : 1 ≤ 2 * (2 * p)))
      (fun T _ ↦ by positivity) h3).trans (ENNReal.ofReal_le_ofReal ?_)
    have h4 : (indices q).card ≤ 2 * p :=
      (card_le_card (subset_union_left (s₂ := (erased q)))).trans (hcard q).le
    rw [sum_const, card_powerset, nsmul_eq_mul, Real.rpow_two, sq, ← mul_assoc]
    gcongr
    refine le_trans ?_ hNb
    push_cast
    gcongr
    exact one_le_two

include hW hC hμ hA hη hη0 hK hΨ₁ hΨ₂ hc in
/-- Fluctuation averaging on the good events. -/
private theorem stochDominated_norm_average_centredInverse_of_goodEvent
    (hgood : ∀ p δ, 0 < δ → δ < c →
      OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) (goodEvent A z K Ψ p δ))
    {w : ∀ i, n i → ℂ} (hw : ∀ i k, ‖w i k‖ ≤ 1) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w i k *
        centredInverse (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) k ∅‖)
          fun i _ ↦ Ψ i ^ 2 := by
  have := fun i ↦ (hW i).isProbabilityMeasure
  refine .of_forall_rpow_mul fun ε hε ↦ .of_eLpNorm_le
    (Y := fun i ↦ (Fintype.card (n i) : ℝ) ^ ε * Ψ i ^ 2) (fun i ↦ by positivity)
    (frequently_atTop.2 fun q ↦ ⟨2 * (q + 1), by lia, ?_⟩)
  obtain ⟨b, hb, h⟩ := exists_forall_eLpNorm_average_le q.succ_ne_zero
  refine ⟨b, ?_⟩
  filter_upwards [eventually_forall_eLpNorm_mixedDiff_le hW hC hμ hA hη hη0 hK hΨ₁ hΨ₂ hc
    q.succ_ne_zero (hgood (q + 1)) hε, eventually_le_size (fun i ↦ Fintype.card (n i)) 1]
    with i hi hN
  obtain ⟨hΨ0, hNΨ⟩ := inv_sqrt_le_and_one_le (by exact_mod_cast hN) (hΨ₁ i)
  exact h (F := fun k V ω ↦ centredInverse (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) k V)
    (𝓕 := sigmaErase (H i)) (hW i).sigmaErase_le (by positivity) hΨ0.le
    ((hΨ₂ i).trans (Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith))) hNΨ (hw i)
    (fun k V _ r hr ↦ stronglyMeasurable_centredInverse _ (hA i) _ _ hr)
    (fun k V hk ↦ (hW i).condExp_centredInverse (hA i) (hη0 i k).ne' hk)
    fun k J V _ hk hJV ↦ hi k J V hk hJV

end Average

/-! ### Fluctuation averaging -/

section Main

variable (hW : ∀ i, IsWignerType (H i) (P i)) (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
  (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ)
  (hA : ∀ i ω, A i ω = H i ω - diagonal fun k ↦ (a i k : ℂ)) (hγ : 0 < γ)
  (hz : ∀ i, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ (z i).im) (hc : 0 < c)
  (hΨ₁ : ∀ i, (√(Fintype.card (n i)))⁻¹ ≤ Ψ i)
  (hΨ₂ : ∀ i, Ψ i ≤ (Fintype.card (n i) : ℝ) ^ (-c))
  (hdiag : OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦ {ω | ∀ k,
    ‖greenFunction (A i ω) (z i) k k‖ ≤ K ∧ ‖(greenFunction (A i ω) (z i) k k)⁻¹‖ ≤ K})
  (hoff : StochDominated (fun q : Σ i, {x : n i × n i // x.1 ≠ x.2} ↦ P q.1)
    (fun q ↦ Fintype.card (n q.1))
    (fun q ω ↦ ‖greenFunction (A q.1 ω) (z q.1) q.2.val.1 q.2.val.2‖) fun q _ ↦ Ψ q.1)
  {w : ∀ i, n i → ℂ} {B : ℝ} (hw : ∀ i k, ‖w i k‖ ≤ B)

omit [∀ i, DecidableEq (n i)] in
include hz in
/-- The spectral parameters lie in the upper half-plane if the dimension is positive. -/
private theorem im_pos_of_rpow_le (i : ι) (k : n i) : 0 < (z i).im := by
  have hN : (0 : ℝ) < Fintype.card (n i) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨k⟩
  exact (Real.rpow_pos_of_pos hN _).trans_le (hz i)

omit [∀ i, DecidableEq (n i)] in
include hγ hz in
private theorem inv_card_le_im (i : ι) : (Fintype.card (n i) : ℝ)⁻¹ ≤ (z i).im := by
  rcases (Fintype.card (n i)).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, _root_.inv_zero]
    exact le_trans (by positivity) (hz i)
  · exact Real.inv_le_of_rpow_neg_one_add_le (by exact_mod_cast h) hγ.le (hz i)

omit [∀ i, DecidableEq (n i)] in
/-- The bound for the diagonal entries persists for larger constants. -/
private theorem overwhelminglyLikely_diag_mono {g : ∀ i, Ω i → n i → ℂ}
    (h : OverwhelminglyLikely P (fun i ↦ Fintype.card (n i))
      fun i ↦ {ω | ∀ k, ‖g i ω k‖ ≤ K ∧ ‖(g i ω k)⁻¹‖ ≤ K}) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i))
      fun i ↦ {ω | ∀ k, ‖g i ω k‖ ≤ max K 1 ∧ ‖(g i ω k)⁻¹‖ ≤ max K 1} :=
  h.mono fun _ _ hω k ↦ ⟨(hω k).1.trans (le_max_left _ _), (hω k).2.trans (le_max_left _ _)⟩

include hW hC hμ hA hγ hz hc hΨ₁ hΨ₂ hdiag hoff hw in
/-- **Fluctuation averaging.** If the diagonal entries of the Green function and their inverses are
bounded with overwhelming probability, and the off-diagonal entries are dominated by a deterministic
`Ψ` between `N ^ (-1 / 2)` and `N ^ (-c)`, then every average of the centred inverse diagonal entries
with bounded deterministic weights is dominated by `Ψ ^ 2`. The weights `w i` may depend on the
index, but not on the random matrix. The Green function is that of `A = H - diag a` for a deterministic real
vector `a` of any size. -/
@[blueprint "thm:fluctuation-averaging"
  (title := /-- Fluctuation averaging -/)
  (statement := /-- Let $\gamma,c>0$ and $K,B\ge0$. Consider a family of matrices $H$ of dimension $N$ as in \cref{lem:wigner-entry-domination}, deterministic real vectors $a$, spectral parameters with $\operatorname{Im}z\ge N^{-1+\gamma}$, numbers $\Psi$ with $N^{-1/2}\le\Psi\le N^{-c}$ and deterministic weights with $|w_k|\le B$. Let $G$ be the Green function of $A=H-\operatorname{diag}a$. Suppose that $|G_{kk}|\le K$ and $|G_{kk}|^{-1}\le K$ for all $k$ with overwhelming probability, \cref{def:overwhelming}, and $|G_{kl}|\prec\Psi$ uniformly in $k\ne l$. Then $\bigl|\frac1N\sum_kw_kF_k(\emptyset)\bigr|\prec\Psi^2$ uniformly over the family, with $F_k$ from \cref{def:centred-inverse} for the shift $a$ and the matrix $A$. -/)
  (proof := /-- Let $p\ge1$ and $\varepsilon>0$. With overwhelming probability all minors without at most $2p$ indices are nearly diagonal with constants $2K$, $2N^\delta\Psi$, \cref{prop:near-diagonal-minor}. Hence $|\Delta_AF_k(V)|\prec\Psi^{1+|A|}$ for $|A\cup V|<2p$: for $A\ne\emptyset$ this is \cref{prop:centred-inverse-mixed-difference}, and for $A=\emptyset$ it follows from \cref{lem:centred-inverse-schur}, \cref{lem:wigner-entry-domination}, \cref{prop:row-quadratic-domination} and \cref{lem:near-diagonal-hilbert-schmidt}. All moments of $F_k(V)$ are at most powers of $N$, so that \cref{lem:moments-of-stoch-dominated} gives $\|\Delta_AF_k(V)\|_{2p}\le N^\varepsilon\Psi^{1+|A|}$ for large $N$. Apply \cref{thm:fluctuation-averaging-abstract} with the $\sigma$-algebras of \cref{def:sigma-erase}, using \cref{lem:centred-inverse-sigma-erase} and \cref{prop:centred-inverse-condexp}, and conclude with \cref{lem:stoch-dominated-of-moments} and \cref{lem:stoch-dominated-absorb-power}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_norm_average_centredInverse :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w i k *
        centredInverse (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) k ∅‖)
          fun i _ ↦ Ψ i ^ 2 := by
  have hb : 0 < |B| + 1 := by positivity
  have hη0 := im_pos_of_rpow_le hz
  have hgood (p : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδc : δ < c) :=
    overwhelminglyLikely_goodEvent hW hA hη0 (le_max_right K 1)
      (fun i ↦ (by positivity : (0 : ℝ) ≤ (√(Fintype.card (n i)))⁻¹).trans (hΨ₁ i)) hΨ₂
      (overwhelminglyLikely_diag_mono hdiag) hoff p hδ hδc
  have h := stochDominated_norm_average_centredInverse_of_goodEvent hW hC hμ hA
    (inv_card_le_im hγ hz) hη0 (le_max_right K 1) hΨ₁ hΨ₂ hc hgood
    (w := fun i k ↦ ((|B| + 1 : ℝ) : ℂ)⁻¹ * w i k) fun i k ↦ by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hb.le, inv_mul_le_one₀ hb]
      linarith [hw i k, le_abs_self B]
  refine (h.const_mul (fun i ω ↦ by positivity) hb.le).mono (fun i ω ↦ le_of_eq ?_)
    fun i ω ↦ le_refl (Ψ i ^ 2)
  have hb' : ((|B| + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  simp_rw [mul_assoc, ← mul_sum]
  rw [mul_left_comm, norm_mul (((|B| + 1 : ℝ) : ℂ)⁻¹), norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hb.le, mul_inv_cancel_left₀ hb.ne']

include hW hC hμ hA hγ hz hc hΨ₁ hΨ₂ hdiag hoff hw in
/-- **Fluctuation averaging, with conditional expectations.** The average of
`(1 - E_k) (1 / G k k)` with bounded deterministic weights is dominated by `Ψ ^ 2`, where `E_k` is
the conditional expectation given the matrix without the row and the column `k`. -/
@[blueprint "cor:fluctuation-averaging-condexp"
  (title := /-- Fluctuation averaging with conditional expectations -/)
  (statement := /-- In the situation of \cref{thm:fluctuation-averaging}, $\Bigl|\frac1N\sum_kw_k\Bigl(\frac1{G_{kk}}-\mathbb E\bigl[\frac1{G_{kk}}\bigm|\mathcal F_k\bigr]\Bigr)\Bigr|\prec\Psi^2$ uniformly over the family, with $\mathcal F_k$ from \cref{def:sigma-erase} for $H$. -/)
  (proof := /-- Almost surely, the differences are the centred inverses, \cref{cor:condexp-inverse-green}. Use \cref{lem:stoch-dominated-ae}. -/)
  (latexEnv := "corollary")]
theorem stochDominated_norm_average_sub_condExp :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w i k * ((greenFunction (A i ω) (z i) k k)⁻¹ -
        ((P i)[fun ω ↦ (greenFunction (A i ω) (z i) k k)⁻¹ | sigmaErase (H i) k]) ω)‖)
      fun i _ ↦ Ψ i ^ 2 := by
  refine (stochDominated_norm_average_centredInverse hW hC hμ hA hγ hz hc hΨ₁ hΨ₂ hdiag hoff
    hw).congr_ae fun i ↦ ?_
  filter_upwards [ae_all_iff.2 fun k ↦
    (hW i).condExp_inv_greenFunction (hA i) (im_pos_of_rpow_le hz i k).ne' k] with ω hω
  simp only [hω, sub_sub_cancel]

include hW hC hA hz hc hΨ₁ hΨ₂ hdiag hoff hw in
/-- The errors in the equation for the diagonal are the negative centred inverses, up to an error of
size `Ψ ^ 2`. -/
private theorem stochDominated_norm_average_diagonalError_add :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w i k *
        (diagonalError (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) k +
          centredInverse (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) k ∅)‖)
      fun i _ ↦ Ψ i ^ 2 := by
  set K' := max K 1
  have hK' : 1 ≤ K' := le_max_right K 1
  have hη0 := im_pos_of_rpow_le hz
  have hΨ0 (i) : 0 ≤ Ψ i := le_trans (by positivity) (hΨ₁ i)
  intro ε hε
  obtain ⟨δ, hδ, hδε, hδc⟩ : ∃ δ, 0 < δ ∧ δ * (2 : ℕ) < ε ∧ δ < c :=
    ⟨min ε c / 4, by positivity, by push_cast; linarith [min_le_left ε c, lt_min hε hc],
      by linarith [min_le_right ε c, lt_min hε hc]⟩
  refine (overwhelminglyLikely_goodEvent hW hA hη0 hK' hΨ0 hΨ₂
    (overwhelminglyLikely_diag_mono hdiag) hoff 0 hδ hδc).mono_eventually ?_
  filter_upwards [eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) (|B| * (|C| * K' * 66))
    hδε, eventually_le_size (fun i ↦ Fintype.card (n i)) 1,
    eventually_mul_rpow_mul_le_one hΨ₂ (show 0 ≤ 64 * K' by positivity) hδc] with i hi hN hψ ω hω
  have hG := hω ∅ (by simp)
  rw [greenMinor_empty] at hG
  obtain ⟨-, hNΨ⟩ := inv_sqrt_le_and_one_le (by exact_mod_cast hN) (hΨ₁ i)
  set N : ℝ := (Fintype.card (n i) : ℝ) with hNdef
  have hN0 : 0 < N := by linarith
  have hNδ : 1 ≤ N ^ δ := Real.one_le_rpow hN hδ.le
  have h1 (k : n i) : ‖w i k * (diagonalError (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) k +
      centredInverse (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) k ∅)‖ ≤ N ^ ε * Ψ i ^ 2 := by
    have h2 := norm_sum_mul_greenMinor_singleton_sub_le (varianceMatrix_nonneg _ _) (hC i)
      ((hW i).isHermitian_of_eq (hA i) ω) (hη0 i k) hG (by linarith) (by have := hΨ0 i; positivity)
      (by linarith) k
    have h3 : diagonalError (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) k +
        centredInverse (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) k ∅ =
        ∑ a, (varianceMatrix (H i) (P i) k a : ℂ) * greenMinor (A i ω) {k} (z i) a a -
          ∑ a, (varianceMatrix (H i) (P i) k a : ℂ) * greenFunction (A i ω) (z i) a a := by
      rw [diagonalError, centredInverse, greenMinor_empty, insert_empty_eq]
      ring
    have h4 : N⁻¹ ≤ (N ^ δ * Ψ i) ^ 2 := by
      rw [inv_le_iff_one_le_mul₀' hN0]
      refine hNΨ.trans ?_
      have := hΨ0 i
      gcongr
      exact le_mul_of_one_le_left this hNδ
    rw [h3, norm_mul]
    calc _ ≤ |B| * (|C| * (2 * K') * (N⁻¹ + 8 * (2 * (N ^ δ * Ψ i)) ^ 2)) := by
          refine mul_le_mul ((hw i k).trans (le_abs_self B)) (h2.trans ?_) (norm_nonneg _)
            (abs_nonneg B)
          gcongr
          exact le_abs_self C
      _ ≤ |B| * (|C| * (2 * K') * ((N ^ δ * Ψ i) ^ 2 + 8 * (2 * (N ^ δ * Ψ i)) ^ 2)) := by gcongr
      _ = |B| * (|C| * K' * 66) * N ^ (δ * (2 : ℕ)) * Ψ i ^ 2 := by
          rw [Real.rpow_mul_natCast hN0.le]
          ring
      _ ≤ _ := by gcongr
  simp only [Set.mem_ofPred_eq]
  rw [norm_mul, norm_inv, Complex.norm_natCast, ← hNdef, inv_mul_le_iff₀ hN0]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ ↦ h1 k).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

include hW hC hμ hA hγ hz hc hΨ₁ hΨ₂ hdiag hoff hw in
/-- **Averages of the errors in the self-consistent equation.** Under the assumptions of
`RandomMatrix.stochDominated_norm_average_centredInverse`, the averages of the errors
`QVE.diagonalError` with bounded deterministic weights are dominated by `Ψ ^ 2`. -/
@[blueprint "thm:average-diagonal-error"
  (title := /-- Averages of the errors in the equation -/)
  (statement := /-- In the situation of \cref{thm:fluctuation-averaging}, $\bigl|\frac1N\sum_kw_kd_k\bigr|\prec\Psi^2$ uniformly over the family, where $d$ is the error of \cref{def:diagonal-error} for the variance matrix $s$, the shift $a$ and the matrix $A$. -/)
  (proof := /-- We have $d_k=-F_k(\emptyset)+\sum_as_{ka}(G^{(k)}_{aa}-G_{aa})$. By \cref{lem:flat-average-minor-sub} the last sum is dominated by $\frac1N+\Psi^2\le2\Psi^2$. For the first term use \cref{thm:fluctuation-averaging}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_norm_average_diagonalError :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w i k *
        diagonalError (varianceMatrix (H i) (P i)) (a i) (A i ω) (z i) k‖) fun i _ ↦ Ψ i ^ 2 := by
  have h1 := stochDominated_norm_average_centredInverse hW hC hμ hA hγ hz hc hΨ₁ hΨ₂ hdiag hoff hw
  have h2 := stochDominated_norm_average_diagonalError_add hW hC hA hz hc hΨ₁ hΨ₂ hdiag hoff hw
  refine ((h2.add h1).mono_const zero_le_two (fun i _ ↦ sq_nonneg (Ψ i))
    fun i _ ↦ (two_mul (Ψ i ^ 2)).ge).mono (fun i ω ↦ ?_) fun i _ ↦ le_refl (Ψ i ^ 2)
  refine le_trans (le_of_eq (congrArg _ ?_)) (norm_sub_le _ _)
  rw [← mul_sub, ← sum_sub_distrib]
  simp_rw [← mul_sub, add_sub_cancel_right]

end Main

end RandomMatrix

end

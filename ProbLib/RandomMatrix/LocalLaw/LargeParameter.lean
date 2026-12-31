/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.QVE.Existence
public import ProbLib.RandomMatrix.LocalLaw.ErrorBounds
public import ProbLib.RandomMatrix.Model.WignerType

import Architect
import ProbLib.Analysis.Average
import ProbLib.LinearAlgebra.Resolvent.Form
import ProbLib.LinearAlgebra.Resolvent.Ward
import ProbLib.Probability.StochasticDomination.Indicator
import ProbLib.QVE.Finite
import ProbLib.RandomMatrix.LocalLaw.ConstantNorm
import ProbLib.RandomMatrix.LocalLaw.LargeHeight
import ProbLib.RandomMatrix.LocalLaw.OutsideLaw
import ProbLib.RandomMatrix.LocalLaw.SelfConsistent
import ProbLib.RandomMatrix.Model.Independence
import ProbLib.RandomMatrix.Model.SecondMoments
import ProbLib.RandomMatrix.Model.WignerSum

/-!
# The local law for large spectral parameters

Let `H` be a Wigner-type matrix of dimension `N` whose variances are at most `C / N`, with Green function `G`,
and let `m` be the solution of the quadratic vector equation for the variance matrix. For all `z` in the
upper half-plane with `‖z‖ ≥ 2 √C + 2` the entries of `G - diag m` are of size `N ^ (-1 / 2) / ‖z‖`, and averages of
`G k k - m k` are of size `1 / (N ‖z‖)`. There is no lower limit for `Im z` and no upper limit for `‖z‖`.

On the event `‖H‖ ≤ 2 √C + 1` the average of `Im (G k k)` is at most `Im z`. So the errors in the equation
are of size `N ^ (-1 / 2)` when `Im z ≥ N ^ (-1 + γ)`, and stability gives the law for bounded `z`. Both `G` and `m` are
Lipschitz continuous in `z` with constant `1`, so that smaller heights follow by moving `z` up. For large `z`
the matrix `H` is replaced by a multiple `c H` with `c ≤ 1`.

## Main statements

* `RandomMatrix.overwhelminglyLikely_localLaw_of_le_norm`: the law.

## Tags

random matrix, local law, Green function, Wigner-type matrix
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open QVE (diagonalError)
open scoped Topology Matrix.Norms.L2Operator

namespace RandomMatrix

universe u v

/-! ### Green functions away from the spectrum -/

section Deterministic

variable {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ} {z z' : ℂ}

/-- At distance one from a disc that contains the spectrum the Green function has norm at most one. -/
private theorem norm_greenFunction_le_one (hA : A.IsHermitian) (hz : 0 < z.im)
    (h : ‖A‖ + 1 ≤ ‖z‖) : ‖greenFunction A z‖ ≤ 1 :=
  (hA.norm_greenFunction_le_div hz.ne' (norm_nonneg A) le_rfl h).trans
    (div_le_one_of_le₀ h (norm_nonneg z))

/-- Lipschitz bound for the entries of the Green function. -/
private theorem norm_greenFunction_sub_apply_le (hA : A.IsHermitian) (hz : 0 < z.im)
    (hz' : 0 < z'.im) (h : ‖A‖ + 1 ≤ ‖z‖) (h' : ‖A‖ + 1 ≤ ‖z'‖) (a b : m) :
    ‖greenFunction A z a b - greenFunction A z' a b‖ ≤ ‖z - z'‖ := by
  have hu := hA.isUnit_sub_smul_one hz.ne'
  have hu' := hA.isUnit_sub_smul_one hz'.ne'
  rw [← Matrix.sub_apply, greenFunction_sub_greenFunction hu hu', Matrix.smul_apply, norm_smul]
  refine mul_le_of_le_one_right (norm_nonneg _) ((norm_apply_le_l2_opNorm _ a b).trans ?_)
  exact (norm_mul_le _ _).trans ((mul_le_mul (norm_greenFunction_le_one hA hz h)
    (norm_greenFunction_le_one hA hz' h') (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

/-- The error parameter is of size `N ^ (-1 / 2)`. -/
private theorem localErrorParameter_le_of_le_norm (hA : A.IsHermitian) (hz : 0 < z.im)
    (h : ‖A‖ + 1 ≤ ‖z‖) : localErrorParameter A z ≤ 2 * (√(Fintype.card m))⁻¹ := by
  rcases isEmpty_or_nonempty m with _ | _
  · simp [localErrorParameter]
  have hN : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  have hu := hA.isUnit_sub_smul_one hz.ne'
  have h1 (a : m) : (greenFunction A z a a).im ≤ z.im := by
    have h2 := hA.sum_norm_sq_greenFunction hz.ne' a
    have h3 : (greenFunction A z * (greenFunction A z)ᴴ) a a =
        ((∑ j, ‖greenFunction A z a j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mul_apply, Complex.ofReal_sum]
      exact sum_congr rfl fun j _ ↦ by
        rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have h4 : ‖(greenFunction A z * (greenFunction A z)ᴴ) a a‖ ≤ 1 := by
      refine (norm_apply_le_l2_opNorm _ a a).trans ((norm_mul_le _ _).trans ?_)
      rw [l2_opNorm_conjTranspose]
      have := norm_greenFunction_le_one hA hz h
      exact (mul_le_mul this this (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    rw [h3, Complex.norm_real, Real.norm_of_nonneg (by positivity), h2, div_le_one₀ hz] at h4
    exact h4
  have h2 : (Fintype.card m : ℝ)⁻¹ * (∑ a, (greenFunction A z a a).im) /
      (Fintype.card m * z.im) ≤ (Fintype.card m : ℝ)⁻¹ := by
    have h3 := sum_le_sum fun a (_ : a ∈ univ) ↦ h1 a
    rw [sum_const, card_univ, nsmul_eq_mul] at h3
    calc _ ≤ (Fintype.card m : ℝ)⁻¹ * (Fintype.card m * z.im) / (Fintype.card m * z.im) := by
          gcongr
      _ = _ := by field_simp
  unfold localErrorParameter
  rw [two_mul, ← Real.sqrt_inv]
  gcongr

end Deterministic

/-! ### Bounded spectral parameters -/

section Family

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {z : ι → ℂ}
  {C R γ : ℝ} {μ : ℕ → ℝ}

omit [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)] in
/-- The preliminary entrywise scale is eventually smaller than any fixed stability radius. -/
@[blueprint "lem:entries-below-radius"
  (title := /-- Entrywise control within a fixed radius -/)
  (statement := /-- If $\gamma,r>0$, $\eta=\operatorname{Im}z\ge N^{-1+\gamma}$ and $X_{ab}\prec(N\eta)^{-1/2}$ uniformly, then all $X_{ab}\le r$ with overwhelming probability, \cref{def:stoch-dominated,def:overwhelming}. -/)
  (proof := /-- Take the union over the entries with loss $N^{\gamma/4}$, \cref{lem:stoch-dominated-forall-pairs}, and use \cref{lem:inv-sqrt-dimension-height}. -/)
  (latexEnv := "lemma")]
private theorem overwhelminglyLikely_forall_entries_le [∀ i, Nonempty (n i)]
    {X : ∀ i, Ω i → n i → n i → ℝ} {r : ℝ} (hγ : 0 < γ)
    (hz : ∀ i, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ (z i).im) (hr : 0 < r)
    (h : StochDominated (fun q : Σ i, n i × n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ X q.1 ω q.2.1 q.2.2) fun q _ ↦ (√(Fintype.card (n q.1) * (z q.1).im))⁻¹) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦ {ω | ∀ a b, X i ω a b ≤ r} := by
  refine (StochDominated.forall_le_pairs (U := fun i a b ω ↦ X i ω a b)
    (V := fun i _ ↦ (√(Fintype.card (n i) * (z i).im))⁻¹) h
    (show 0 < γ / 4 by positivity)).mono_eventually ?_
  filter_upwards [eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) r⁻¹
    (show γ / 4 + -(γ / 2) < 0 by linarith)] with i hi ω hω a b
  have hN : (0 : ℝ) < Fintype.card (n i) := by exact_mod_cast Fintype.card_pos (α := n i)
  refine (hω a b).trans ((mul_le_mul_of_nonneg_left
    (inv_sqrt_mul_le Fintype.card_pos (hz i)).2 (by positivity)).trans ?_)
  rwa [Real.rpow_zero, inv_mul_le_one₀ hr, Real.rpow_add hN] at hi

variable (hW : ∀ i, IsWignerType (H i) (P i)) (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
  (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ) {w : ∀ i, n i → ℂ} (hw : ∀ i k, ‖w i k‖ ≤ 1)

include hW hC hμ hw in
/-- The law at heights in `[N ^ (-1 + γ), 1]`. -/
private theorem overwhelminglyLikely_localLawEvent_of_im_le_one [∀ i, Nonempty (n i)] (hγ : 0 < γ)
    (hz : ∀ i, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ (z i).im) (hz1 : ∀ i, (z i).im ≤ 1)
    (hR₀ : ∀ i, 2 * √C + 2 ≤ ‖z i‖) (hR : ∀ i, ‖z i‖ ≤ R) {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      localLawEvent (H i) (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i)) (z i) (w i)
        ((Fintype.card (n i) : ℝ) ^ ε * (√(Fintype.card (n i)))⁻¹)
        ((Fintype.card (n i) : ℝ) ^ ε * (Fintype.card (n i) : ℝ)⁻¹) := by
  obtain ⟨l₁, K₁, hl₁, hK₁, hst⟩ := exists_forall_isLinearlyStable_of_le_norm.{u} C
  obtain ⟨K₂, l₂, hK₂, hl₂, hKl₂, hnear⟩ := exists_forall_isNearDiagonal.{u} 1 R 0 C
  have hR₁ (i : ι) : 2 * √C + 1 ≤ ‖z i‖ := by linarith [hR₀ i]
  have hz0 (i : ι) : 0 < (z i).im := (inv_sqrt_mul_le Fintype.card_pos (hz i)).1
  have hB (i : ι) := hst (varianceMatrix_nonneg _ _) (hC i) (hW i).varianceMatrix_comm (hz0 i)
    (hR₁ i)
  have hm (i : ι) := (hB i).isBoundedSolution (hz0 i)
  have h0 := stochDominated_norm_sub_solution_of_le_norm hW hC hμ hγ hz hR₁ hR
  -- The preliminary law puts every entry in the stability neighborhood.
  let deviation (i : ι) (ω : Ω i) (a b : n i) := ‖(greenFunction (H i ω) (z i) - diagonal
    (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i))) a b‖
  have hE := overwhelminglyLikely_forall_entries_le (X := deviation) hγ hz hl₂ h0
  -- The norm bound improves the local error parameter to N^(-1/2).
  have hnorm := overwhelminglyLikely_norm_le_two_mul_sqrt_add hW hC hμ one_pos
  have hpar : OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      {ω | localErrorParameter (H i ω) (z i) ≤ 2 * (√(Fintype.card (n i)))⁻¹} :=
    hnorm.mono fun i ω hω ↦ localErrorParameter_le_of_le_norm ((hW i).isHermitian ω) (hz0 i)
      (by have : ‖H i ω‖ ≤ 2 * √C + 1 := hω
          linarith [hR₀ i])
  have hpar' : StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ localErrorParameter (H i ω) (z i)) fun i _ ↦ (√(Fintype.card (n i)))⁻¹ :=
    (StochDominated.of_overwhelminglyLikely hpar (fun i ω ↦ by positivity)).mono_const
      (c := 2) zero_le_two (fun i ω ↦ by positivity) fun i ω ↦ le_rfl
  have near (i : ι) (ω : Ω i) (hω : ∀ a b, deviation i ω a b ≤ l₂) :=
    hnear (varianceMatrix_nonneg _ _) (hC i) (by simp) (hR i) (hm i) hω
  have hd : StochDominated (fun q : Σ i, n i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖diagonalError (varianceMatrix (H q.1) (P q.1)) 0 (H q.1 ω) (z q.1) q.2‖)
      fun q _ ↦ (√(Fintype.card (n q.1)))⁻¹ :=
    ((stochDominated_indicator_norm_diagonalError (ι := Σ i, n i) (fun q ↦ hW q.1)
      (fun q ↦ hC q.1) (fun q ↦ hμ q.1) (fun q ω ↦ eq_sub_diagonal_zero (H q.1 ω)) hγ
      (fun q ↦ hz q.1) hK₂ hl₂.le hKl₂ (fun q ↦ near q.1)
      fun q ↦ q.2).of_indicator (hE.comp Sigma.fst)).trans (hpar'.comp Sigma.fst)
  have hoff : StochDominated (fun q : Σ i, {x : n i × n i // x.1 ≠ x.2} ↦ P q.1)
      (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ ‖greenFunction (H q.1 ω) (z q.1) q.2.val.1 q.2.val.2‖)
      fun q _ ↦ (√(Fintype.card (n q.1)))⁻¹ :=
    ((stochDominated_indicator_norm_greenFunction (ι := Σ i, {x : n i × n i // x.1 ≠ x.2})
      (fun q ↦ hW q.1) (fun q ↦ hC q.1) (fun q ↦ hμ q.1)
      (fun q ω ↦ eq_sub_diagonal_zero (H q.1 ω)) hγ (fun q ↦ hz q.1) hK₂ hl₂.le hKl₂
      (fun q ↦ near q.1) fun q ↦ q.2.property).of_indicator (hE.comp Sigma.fst)).trans
        (hpar'.comp Sigma.fst)
  -- Stability gives the entrywise bound first, then its square for the average.
  have h1 := stochDominated_norm_sub_solution_of_errors hW hC hμ hγ hz hz1 hR₁ hR
    (Ψ := fun i ↦ (√(Fintype.card (n i)))⁻¹) (fun i ↦ by positivity) hd hoff
  choose t ht hav using fun i ↦ (hB i).average (hw i)
  have h2 := stochDominated_norm_average_sub_of_stable (z := z)
    (m := fun i ↦ QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i))
    (Ψ := fun i ↦ (√(Fintype.card (n i)))⁻¹) hW hC hμ
    (fun i ω ↦ eq_sub_diagonal_zero (H i ω)) (a₀ := 0) (by simp) hγ hz hR
    hm (c := 1 / 2) (by norm_num) (fun i ↦ le_rfl)
    (fun i ↦ by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg _)]) h1 hl₁ ht
    (fun i ω D hD hcl ↦ hav i ((hW i).isHermitian ω) hD hcl) hd
  refine ((StochDominated.forall_le_pairs (U := fun i a b ω ↦ deviation i ω a b)
    (V := fun i _ ↦ (√(Fintype.card (n i)))⁻¹) h1 hε).inter (h2 ε hε)).mono fun i ω hω ↦ ⟨hω.1, ?_⟩
  refine (show _ ≤ (Fintype.card (n i) : ℝ) ^ ε * (√(Fintype.card (n i)))⁻¹ ^ 2 from
    hω.2).trans_eq ?_
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

include hW hC hμ hw in
/-- The law for bounded parameters at heights at least `N ^ (-1 + γ)`. -/
private theorem overwhelminglyLikely_localLawEvent_of_norm_le [∀ i, Nonempty (n i)] (hγ : 0 < γ)
    (hz : ∀ i, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ (z i).im)
    (hR₀ : ∀ i, 2 * √C + 2 ≤ ‖z i‖) (hR : ∀ i, ‖z i‖ ≤ R) {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      localLawEvent (H i) (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i)) (z i) (w i)
        ((Fintype.card (n i) : ℝ) ^ ε * (√(Fintype.card (n i)))⁻¹)
        ((Fintype.card (n i) : ℝ) ^ ε * (Fintype.card (n i) : ℝ)⁻¹) := by
  refine .of_subtype (fun i ↦ (z i).im ≤ 1)
    (overwhelminglyLikely_localLawEvent_of_im_le_one (ι := {i // (z i).im ≤ 1}) (fun i ↦ hW i)
      (fun i ↦ hC i) (fun i ↦ hμ i) (fun i ↦ hw i) hγ (fun i ↦ hz i) (fun i ↦ i.property)
      (fun i ↦ hR₀ i) (fun i ↦ hR i) hε) ?_
  have h1 (i : {i // ¬(z i).im ≤ 1}) : 1 ≤ (z i).im := (not_le.1 i.property).le
  have h2 (i : {i // ¬(z i).im ≤ 1}) : |(z i).re| ≤ R * (z i).im := by
    have h3 := (Complex.abs_re_le_norm (z i)).trans (hR i)
    exact h3.trans (le_mul_of_one_le_right ((abs_nonneg _).trans h3) (h1 i))
  have h3 := StochDominated.forall_le_pairs (P := fun i : {i // ¬(z i).im ≤ 1} ↦ P i)
    (n := fun i ↦ n i) (U := fun (i : {i // ¬(z i).im ≤ 1}) a b ω ↦
    ‖(greenFunction (H i ω) (z i) - diagonal
      (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i))) a b‖)
    (V := fun i _ ↦ (√(Fintype.card (n i)) * (z i).im)⁻¹)
    (stochDominated_norm_greenFunction_sub_solution_of_le_im
      (ι := Σ i : {i // ¬(z i).im ≤ 1}, n i × n i) (fun q ↦ hW q.1) (fun q ↦ hC q.1)
      (fun q ↦ hμ q.1) (fun q ω ↦ eq_sub_diagonal_zero (H q.1 ω)) (a₀ := 0) (by simp) one_pos
      (fun q ↦ h1 q.1) (fun q ↦ h2 q.1) (fun q ↦ q.2.1) fun q ↦ q.2.2) hε
  have h4 := stochDominated_norm_average_sub_solution_of_le_im
    (ι := {i // ¬(z i).im ≤ 1}) (fun i ↦ hW i) (fun i ↦ hC i) (fun i ↦ hμ i)
    (fun i ω ↦ eq_sub_diagonal_zero (H i ω)) (a₀ := 0) (by simp) one_pos h1 h2
    (w := fun i ↦ w i) (B := 1) (fun i ↦ hw i) ε hε
  refine (h3.inter h4).mono fun i ω hω ↦ ⟨fun a b ↦ (hω.1 a b).trans ?_, (hω.2 : _ ≤ _).trans ?_⟩
  all_goals
    have hN : (0 : ℝ) < Fintype.card (n i) := by exact_mod_cast Fintype.card_pos (α := n i)
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (le_mul_of_one_le_right (by positivity) (h1 i))) (by positivity)

/-! ### All large parameters -/

/-- The point `z` moved up to height `h`. -/
private theorem norm_sub_le_of_max {z : ℂ} {h ρ : ℝ} (hz : 0 < z.im) (hn : ‖z‖ = ρ) (hh : h ≤ 1) :
    ρ ≤ ‖(⟨z.re, max z.im h⟩ : ℂ)‖ ∧ ‖(⟨z.re, max z.im h⟩ : ℂ)‖ ≤ 2 * ρ + 1 ∧
      ‖z - ⟨z.re, max z.im h⟩‖ ≤ max h 0 := by
  have h0 : 0 < max z.im h := lt_max_of_lt_left hz
  refine ⟨?_, ?_, ?_⟩
  · rw [← hn, Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
    gcongr
    exact le_max_left _ _
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 := Complex.abs_re_le_norm z
    have h2 := Complex.im_le_norm z
    have h3 : max z.im h ≤ ‖z‖ + 1 := max_le (by linarith) (by linarith [norm_nonneg z])
    simp only [abs_of_pos h0]
    linarith
  · have h1 : z - ⟨z.re, max z.im h⟩ = ((z.im - max z.im h : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (by linarith [le_max_left z.im h])]
    rcases le_total z.im h with h2 | h2
    · rw [max_eq_right h2]
      exact (by linarith : h - z.im ≤ h).trans (le_max_left _ _)
    · rw [max_eq_left h2, sub_self]
      exact le_max_right _ _

omit [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)] [∀ i, DecidableEq (n i)]
  [∀ i, Fintype (n i)] [∀ i, MeasurableSpace (Ω i)] in
/-- Lipschitz bound for `G - diag m`. -/
private theorem norm_sub_solution_sub_le {m : Type*} [Fintype m] [DecidableEq m]
    [MeasurableSpace m] [DiscreteMeasurableSpace m] {s : Matrix m m ℝ} {A : Matrix m m ℂ} {z z' : ℂ}
    (hs : ∀ a b, 0 ≤ s a b) (hC : IsFlat s C) (hA : A.IsHermitian) (hA' : ‖A‖ ≤ 2 * √C + 1)
    (hz : 0 < z.im) (hz' : 0 < z'.im) (h : 2 * √C + 2 ≤ ‖z‖) (h' : 2 * √C + 2 ≤ ‖z'‖) (a b : m) :
    ‖(greenFunction A z - diagonal (QVE.solution s.toKernel 0 z)) a b -
      (greenFunction A z' - diagonal (QVE.solution s.toKernel 0 z')) a b‖ ≤ 2 * ‖z - z'‖ := by
  have h1 := norm_greenFunction_sub_apply_le hA hz hz' (by linarith) (by linarith) a b
  have h2 : ‖diagonal (QVE.solution s.toKernel 0 z) a b -
      diagonal (QVE.solution s.toKernel 0 z') a b‖ ≤ ‖z - z'‖ := by
    rcases eq_or_ne a b with rfl | hab
    · rw [diagonal_apply_eq, diagonal_apply_eq]
      exact norm_solution_sub_le_of_le_norm hs hC hz hz' (by linarith) (by linarith) a
    · rw [diagonal_apply_ne _ hab, diagonal_apply_ne _ hab, sub_self, norm_zero]
      exact norm_nonneg _
  rw [Matrix.sub_apply, Matrix.sub_apply, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (by linarith)

omit [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)] [∀ i, DiscreteMeasurableSpace (n i)] in
/-- The end of the proof, for one matrix: `F` is the error at the rescaled parameter, and `F'` the error at
the same parameter moved up. -/
private theorem bounds_of_rescaled {i : ι} [Nonempty (n i)] {w : n i → ℂ} (hw : ∀ k, ‖w k‖ ≤ 1)
    {F F' : Matrix (n i) (n i) ℂ} {c ζ h g g' : ℝ} (hc : 0 < c) (hζ : 0 < ζ) (hg : 0 ≤ g)
    (hd : ∀ a b, ‖F a b - F' a b‖ ≤ 2 * h) (h1 : ∀ a b, ‖F' a b‖ ≤ g * (√(Fintype.card (n i)))⁻¹)
    (h2 : ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w k * F' k k‖ ≤ g * (Fintype.card (n i) : ℝ)⁻¹)
    (hh : h ≤ g * (Fintype.card (n i) : ℝ)⁻¹) (hg' : 3 * (c * ζ) * g ≤ g') :
    (∀ a b, ‖(c : ℂ) * F a b‖ ≤ g' * (√(Fintype.card (n i)) * ζ)⁻¹) ∧
      ‖(Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w k * ((c : ℂ) * F k k)‖ ≤
        g' * (Fintype.card (n i) * ζ)⁻¹ := by
  have hN : (1 : ℝ) ≤ Fintype.card (n i) := by exact_mod_cast Fintype.card_pos (α := n i)
  have hN0 : (0 : ℝ) < Fintype.card (n i) := by linarith
  have hNN : (Fintype.card (n i) : ℝ)⁻¹ ≤ (√(Fintype.card (n i)))⁻¹ :=
    inv_anti₀ (by positivity) (Real.sqrt_le_iff.2 ⟨hN0.le, by nlinarith⟩)
  have hfin {f : ℂ} {q : ℝ} (hq : 0 < q) (hf : ‖f‖ ≤ 3 * (g * q⁻¹)) :
      ‖(c : ℂ) * f‖ ≤ g' * (q * ζ)⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    calc _ ≤ c * (3 * (g * q⁻¹)) := by gcongr
      _ = 3 * (c * ζ) * g * (q * ζ)⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  refine ⟨fun a b ↦ hfin (by positivity) ?_, ?_⟩
  · have h4 := hh.trans (mul_le_mul_of_nonneg_left hNN hg)
    linarith [norm_le_norm_add_norm_sub' (F a b) (F' a b), hd a b, h1 a b]
  · have h5 : (Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w k * ((c : ℂ) * F k k) =
        c * ((Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w k * F' k k +
          (Fintype.card (n i) : ℂ)⁻¹ * ∑ k, w k * (F k k - F' k k)) := by
      rw [← mul_add, ← sum_add_distrib, mul_left_comm (c : ℂ)]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [h5]
    refine hfin hN0 ((norm_add_le _ _).trans ?_)
    linarith [norm_inv_card_mul_sum_mul_le hw fun k ↦ hd k k]

include hW hC hμ hw in
/-- **The local law for large spectral parameters.** Consider Wigner-type matrices of dimension `N` with
variances at most `C / N` and uniform relative moment bounds, and spectral parameters with `Im z > 0` and
`‖z‖ ≥ 2 √C + 2`. With overwhelming probability all entries of `G - diag m` are at most
`N ^ ε / (√N ‖z‖)`, and the average of `G k k - m k` with weights bounded by one is at most `N ^ ε / (N ‖z‖)`. -/
@[blueprint "thm:local-law-large-parameter"
  (title := /-- The local law for large spectral parameters -/)
  (statement := /-- Consider a family of random matrices $H$ of Wigner type, \cref{def:wigner-type}, of dimension $N\ge1$ with variances at most $C/N$ and uniform relative moment bounds, \cref{def:relative-moment-bounds}, spectral parameters with $\operatorname{Im}z>0$ and $|z|\ge2\sqrt C+2$, and deterministic weights $|w_k|\le1$. Let $m$ be the solution of \cref{def:qve-the-solution} for the variance matrix and let $\varepsilon>0$. Then the event of the local law, \cref{def:local-law-event}, with the bounds $\frac{N^\varepsilon}{\sqrt N|z|}$ for the entries $|G_{ab}(z)-m_a(z)\delta_{ab}|$ and $\frac{N^\varepsilon}{N|z|}$ for the average $|\frac1N\sum_kw_k(G_{kk}(z)-m_k(z))|$ has overwhelming probability, \cref{def:overwhelming}. -/)
  (proof := /-- Let $\rho=2\sqrt C+2$. First let $\rho\le|z|\le2\rho+1$ and $N^{-1+\gamma}\le\operatorname{Im}z\le1$. By \cref{thm:norm-constant}, $\|H\|\le\rho-1$ with overwhelming probability, so $\|G(z)\|\le1$, and $\operatorname{Im}G_{aa}\le\operatorname{Im}z$ by \cref{thm:ward}. Hence the parameter of \cref{def:local-error-parameter} is at most $2N^{-1/2}$. By \cref{thm:local-law-away,lem:near-diagonal-of-close-qve} $G$ is nearly diagonal, so the errors are $\prec N^{-1/2}$, \cref{thm:diagonal-error-domination,thm:off-diagonal-domination}, and \cref{lem:entries-of-errors-away,lem:average-of-stable,lem:matrix-stability-away} give the bounds $N^{-1/2}$ and $N^{-1}$. For $\operatorname{Im}z\ge1$ use \cref{thm:local-law-large-height,thm:averaged-local-law-large-height}. For smaller heights move $z$ up to height $N^{-1+\gamma}$ with $\gamma\le\frac\varepsilon2$: $G$ and $m$ are Lipschitz continuous with constant $1$, \cref{lem:solution-lipschitz-away}. For general $z$ let $c=\rho/|z|\le1$. The matrix $cH$ satisfies the same assumptions, $|cz|=\rho$, and $G-\operatorname{diag}m$ for $H$ at $z$ is $c$ times the same quantity for $cH$ at $cz$, \cref{lem:qve-scaling,lem:variance-matrix-smul}. -/)
  (latexEnv := "theorem")]
theorem overwhelminglyLikely_localLaw_of_le_norm [∀ i, Nonempty (n i)] (hz : ∀ i, 0 < (z i).im)
    (hR : ∀ i, 2 * √C + 2 ≤ ‖z i‖) {ε : ℝ} (hε : 0 < ε) :
    OverwhelminglyLikely P (fun i ↦ Fintype.card (n i)) fun i ↦
      localLawEvent (H i) (QVE.solution (varianceMatrix (H i) (P i)).toKernel 0 (z i)) (z i) (w i)
        ((Fintype.card (n i) : ℝ) ^ ε * (√(Fintype.card (n i)) * ‖z i‖)⁻¹)
        ((Fintype.card (n i) : ℝ) ^ ε * (Fintype.card (n i) * ‖z i‖)⁻¹) := by
  have hN (i : ι) : (1 : ℝ) ≤ Fintype.card (n i) := by exact_mod_cast Fintype.card_pos (α := n i)
  obtain ⟨γ, hγ, hγε, hγ1⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ ε / 4 ∧ γ ≤ 1 :=
    ⟨min (ε / 4) 1, by positivity, min_le_left _ _, min_le_right _ _⟩
  set ρ := 2 * √C + 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hz0 (i : ι) : 0 < ‖z i‖ := hρ0.trans_le (hR i)
  let c (i : ι) : ℝ := ρ / ‖z i‖
  have hc (i : ι) : 0 < c i := div_pos hρ0 (hz0 i)
  have hc1 (i : ι) : c i ≤ 1 := div_le_one_of_le₀ (hR i) (hz0 i).le
  let h (i : ι) : ℝ := (Fintype.card (n i) : ℝ) ^ (-1 + γ)
  have hh (i : ι) : 0 ≤ h i ∧ h i ≤ 1 := ⟨by positivity,
    Real.rpow_le_one_of_one_le_of_nonpos (hN i) (by linarith)⟩
  -- the rescaled parameter, and the same parameter moved up
  have hx (i : ι) : 0 < ((c i : ℂ) * z i).im ∧ ‖(c i : ℂ) * z i‖ = ρ := by
    refine ⟨by rw [Complex.im_ofReal_mul]; exact mul_pos (hc i) (hz i), ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc i).le, div_mul_cancel₀ _ (hz0 i).ne']
  let x (i : ι) : ℂ := ⟨((c i : ℂ) * z i).re, max ((c i : ℂ) * z i).im (h i)⟩
  have hx' (i : ι) := norm_sub_le_of_max (hx i).1 (hx i).2 (hh i).2
  have hflat (i : ι) : IsFlat (varianceMatrix (fun ω ↦ c i • H i ω) (P i)) C := fun a b ↦ by
    rw [(varianceMatrix_smul (H i) (P i) _ a b).1]
    exact (mul_le_of_le_one_left (varianceMatrix_nonneg _ _ a b)
      (pow_le_one₀ (hc i).le (hc1 i))).trans (hC i a b)
  have key := overwhelminglyLikely_localLawEvent_of_norm_le (H := fun i ω ↦ c i • H i ω) (z := x)
    (fun i ↦ (hW i).smul _) hflat (fun i ↦ (hμ i).smul _) hw hγ (fun i ↦ le_max_right _ _)
    (fun i ↦ (hx' i).1) (fun i ↦ (hx' i).2.1) (show 0 < ε / 4 by positivity)
  refine (key.inter
    (overwhelminglyLikely_norm_le_two_mul_sqrt_add hW hC hμ one_pos)).mono_eventually ?_
  filter_upwards [eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i)) (3 * ρ)
    (show ε / 4 < ε by linarith)] with i hi ω ⟨⟨h1, h2⟩, h3⟩
  have hN0 : (0 : ℝ) < Fintype.card (n i) := by linarith [hN i]
  have hA := (hW i).isHermitian ω
  have hd (a b : n i) := norm_sub_solution_sub_le (varianceMatrix_nonneg _ (P i)) (hflat i)
    (((hW i).smul (c i)).isHermitian ω) (z' := x i) (by
      rw [norm_smul, Real.norm_of_nonneg (hc i).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc1 i)).trans h3)
    (hx i).1 (lt_max_of_lt_left (hx i).1) (hx i).2.ge (hx' i).1 a b
  have hxh := (hx' i).2.2
  rw [max_eq_left (hh i).1] at hxh
  have he := greenFunction_sub_solution_eq_smul (H i) (P i) 0 (hc i) (hz i) (H i ω)
  rw [smul_zero] at he
  obtain ⟨h4, h5⟩ := bounds_of_rescaled (hw i) (hc i) (hz0 i) (g' := (Fintype.card (n i) : ℝ) ^ ε)
    (by positivity) (fun a b ↦ (hd a b).trans (mul_le_mul_of_nonneg_left hxh zero_le_two)) h1
    (by simpa only [Matrix.sub_apply, diagonal_apply_eq] using h2) (by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le (hN i) (by linarith))
    (by rwa [div_mul_cancel₀ _ (hz0 i).ne'])
  refine ⟨fun a b ↦ ?_, ?_⟩
  · rw [he, Matrix.smul_apply, smul_eq_mul]
    exact h4 a b
  · refine le_of_eq_of_le (congrArg (fun S ↦ ‖(Fintype.card (n i) : ℂ)⁻¹ * S‖)
      (sum_congr rfl fun k _ ↦ ?_)) h5
    have h6 := congrFun (congrFun he k) k
    rw [Matrix.sub_apply, diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul] at h6
    rw [h6]

end Family

end RandomMatrix

end

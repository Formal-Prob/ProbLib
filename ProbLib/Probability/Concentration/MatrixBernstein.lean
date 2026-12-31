/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Architect
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import ProbLib.LinearAlgebra.Lieb
import ProbLib.LinearAlgebra.OperatorNorm
import ProbLib.LinearAlgebra.Trace
import ProbLib.Probability.Concentration.Bernstein
import ProbLib.Probability.Concentration.Freezing

/-!
# The matrix Bernstein inequality

Let `X i` be independent random Hermitian matrices of size `n` with mean zero and `‖X i‖ ≤ L`, and
let `v = ‖∑ i, E (X i) ^ 2‖`. Then the norm of `∑ i, X i` is at least `t` with probability at most
`2 * n * exp (-t ^ 2 / (2 * (v + L * t / 3)))`. Norms are operator norms on `ℓ²`.

For the largest eigenvalue it is enough that `L` bounds the eigenvalues from above.

The proof is Tropp's: Lieb's concavity theorem bounds the expected trace exponential of the sum.

## Main statements

* `ProbabilityTheory.iIndepFun.measureReal_exists_le_mem_spectrum_sum_le`: the largest eigenvalue.
* `ProbabilityTheory.iIndepFun.measureReal_le_l2_opNorm_sum_le`: the norm.

## References

* [J. A. Tropp, *User-friendly tail bounds for sums of random matrices*][tropp2012user], Theorem 1.4

## Sources

Adapted from TauCeti, commit 5d07c80, files `Bernstein.lean` and `LaplaceTransform.lean` in
`TauCeti/Probability/RandomMatrix/Concentration/`; modified by the ProbLib contributors. This
concerns the statements, the order of the steps, and several short proofs.
-/

public section

open Finset MeasureTheory
open scoped ComplexOrder ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {Ω ι n : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype n] [DecidableEq n]
  {A B : Matrix n n ℂ}

/-! ### The trace exponential -/

private lemma continuous_exp_matrix :
    Continuous (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ) := by
  let : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_continuous

/-- The trace of the exponential of a matrix. -/
private noncomputable def trExp (A : Matrix n n ℂ) : ℝ := (NormedSpace.exp A).trace.re

private lemma continuous_trExp : Continuous (trExp : Matrix n n ℂ → ℝ) :=
  Complex.continuous_re.comp (Continuous.matrix_trace continuous_exp_matrix)

private lemma cfc_exp_eq (hA : A.IsHermitian) : cfc Real.exp A = NormedSpace.exp A :=
  CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

private lemma trExp_eq_cfc (hA : A.IsHermitian) : trExp A = RCLike.re (cfc Real.exp A).trace := by
  rw [cfc_exp_eq hA]
  rfl

private lemma trExp_eq_sum (hA : A.IsHermitian) : trExp A = ∑ i, Real.exp (hA.eigenvalues i) := by
  rw [trExp_eq_cfc hA, hA.trace_cfc, map_sum]
  exact sum_congr rfl fun i _ ↦ RCLike.ofReal_re _

private lemma trExp_mono (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A ≤ B) :
    trExp A ≤ trExp B := by
  rw [trExp_eq_cfc hA, trExp_eq_cfc hB]
  exact hA.re_trace_cfc_exp_le hB (Matrix.le_iff.1 h)

private lemma trExp_nonneg (hA : A.IsHermitian) : 0 ≤ trExp A := by
  rw [trExp_eq_sum hA]
  exact sum_nonneg fun i _ ↦ (Real.exp_pos _).le

private lemma trExp_le_card_mul (hA : A.IsHermitian) : trExp A ≤ Fintype.card n * Real.exp ‖A‖ := by
  rw [trExp_eq_sum hA]
  refine (sum_le_sum fun i _ ↦ Real.exp_le_exp.2 ((le_abs_self _).trans
    (Matrix.abs_le_l2_opNorm_of_mem_spectrum (hA.eigenvalues_mem_spectrum_real i)))).trans_eq ?_
  simp

private lemma exp_le_trExp (hA : A.IsHermitian) {x : ℝ} (hx : x ∈ spectrum ℝ A) :
    Real.exp x ≤ trExp A := by
  rw [hA.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  rw [trExp_eq_sum hA]
  exact single_le_sum (f := fun i ↦ Real.exp (hA.eigenvalues i))
    (fun i _ ↦ (Real.exp_pos _).le) (mem_univ i)

/-- A continuous function of a bounded random matrix is integrable. -/
private lemma integrable_comp_of_norm_le [IsFiniteMeasure P] {E : Type*} [NormedAddCommGroup E]
    {F : Matrix n n ℂ → E} (hF : Continuous F)
    {X : Ω → Matrix n n ℂ} (hX : AEMeasurable X P) {L : ℝ} (hL : ∀ᵐ ω ∂P, ‖X ω‖ ≤ L) :
    Integrable (fun ω ↦ F (X ω)) P := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Matrix n n ℂ) L).exists_bound_of_continuousOn
    hF.continuousOn
  exact .of_bound (hF.comp_aestronglyMeasurable hX.aestronglyMeasurable) C
    (hL.mono fun ω h ↦ hC _ (by simpa using h))

/-! ### Sums of independent matrices -/

/-- **Lieb's expectation bound**: Jensen's inequality for the concave function of Lieb's theorem. -/
private lemma integral_trExp_add_le [IsProbabilityMeasure P] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {X : Ω → Matrix n n ℂ} (hX : AEMeasurable X P)
    (hXH : ∀ᵐ ω ∂P, (X ω).IsHermitian) {L : ℝ} (hL : ∀ᵐ ω ∂P, ‖X ω‖ ≤ L) :
    ∫ ω, trExp (H + X ω) ∂P ≤ trExp (H + cfc Real.log (∫ ω, NormedSpace.exp (X ω) ∂P)) := by
  let S : Set (Matrix n n ℂ) := Set.Ici (algebraMap ℝ _ (Real.exp (-L)))
  have hS : S ⊆ {A | A.PosDef} := by
    intro A hA
    have h1 : (algebraMap ℝ (Matrix n n ℂ) (Real.exp (-L))).PosDef := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Matrix.PosDef.one.smul (Real.exp_pos _)
    have h2 := h1.add_posSemidef (Matrix.le_iff.1 hA)
    rwa [add_sub_cancel] at h2
  let g : Matrix n n ℂ → ℝ := fun A ↦ trExp (H + cfc Real.log A)
  have hlog (A : Matrix n n ℂ) : (H + cfc Real.log A).IsHermitian :=
    hH.add (cfc_predicate Real.log A)
  have hg : ConcaveOn ℝ S g := by
    refine (hH.concaveOn_re_trace_exp_add_log.subset hS (convex_Ici _)).congr fun A _ ↦ ?_
    exact (trExp_eq_cfc (hlog A)).symm
  have hgc : ContinuousOn g S := by
    refine continuous_trExp.comp_continuousOn (continuousOn_const.add ?_)
    exact CFC.continuousOn_log.mono fun A hA ↦ ⟨(hS hA).1.isSelfAdjoint, (hS hA).isUnit⟩
  have hmem : ∀ᵐ ω ∂P, NormedSpace.exp (X ω) ∈ S := by
    filter_upwards [hXH, hL] with ω h1 h2
    rw [← cfc_exp_eq h1]
    refine algebraMap_le_cfc Real.exp _ _ (fun x hx ↦ Real.exp_le_exp.2 ?_)
      Real.continuous_exp.continuousOn h1.isSelfAdjoint
    linarith [(abs_le.1 (Matrix.abs_le_l2_opNorm_of_mem_spectrum hx)).1]
  have hgX : ∀ᵐ ω ∂P, trExp (H + X ω) = g (NormedSpace.exp (X ω)) :=
    hXH.mono fun ω h ↦ by simp only [g]; rw [← cfc_exp_eq h, h.cfc_log_cfc_exp]
  have hi : Integrable (fun ω ↦ trExp (H + X ω)) P :=
    integrable_comp_of_norm_le (continuous_trExp.comp (continuous_const.add continuous_id)) hX hL
  rw [integral_congr_ae hgX]
  exact hg.le_map_integral hgc isClosed_Ici hmem
    (integrable_comp_of_norm_le continuous_exp_matrix hX hL) (hi.congr hgX)

/-- Integrate out one matrix at a time. The other summands are replaced by their Hermitian parts, so
that the bound for frozen summands holds everywhere and not only almost everywhere. -/
private lemma lintegral_trExp_add_sum_le [IsProbabilityMeasure P] {X : ι → Ω → Matrix n n ℂ}
    (hX : iIndepFun X P) (hXm : ∀ i, AEMeasurable (X i) P)
    (hXH : ∀ i, ∀ᵐ ω ∂P, (X i ω).IsHermitian) {L : ℝ} (hL : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ L)
    {G : ι → Matrix n n ℂ} (hG : ∀ i, (G i).IsHermitian)
    (hXG : ∀ i, cfc Real.log (∫ ω, NormedSpace.exp (X i ω) ∂P) ≤ G i) (s : Finset ι) :
    ∀ H : Matrix n n ℂ, H.IsHermitian →
      ∫⁻ ω, ENNReal.ofReal (trExp (H + ∑ i ∈ s, X i ω)) ∂P ≤
        ENNReal.ofReal (trExp (H + ∑ i ∈ s, G i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro H _; simp
  | insert a s ha ih =>
    intro H hH
    have hSm : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P := s.aemeasurable_fun_sum fun i _ ↦ hXm i
    have hSH : ∀ᵐ ω ∂P, (∑ i ∈ s, X i ω).IsHermitian := by
      filter_upwards [(Filter.eventually_all_finset s).2 fun i _ ↦ hXH i] with ω h
      exact isSelfAdjoint_sum s fun i hi ↦ (h i hi).isSelfAdjoint
    have hind : IndepFun (X a) (fun ω ↦ ∑ i ∈ s, X i ω) P := by
      have h := (hX.indepFun_finsetSum_of_notMem₀ hXm ha).symm
      convert h using 1
      ext1 ω
      rw [Finset.sum_apply]
    -- the Hermitian part
    let S (y : Matrix n n ℂ) : Matrix n n ℂ := selfAdjointPart ℝ y
    have hSc : Continuous S := continuous_subtypeVal.comp (continuous_selfAdjointPart ℝ _)
    have hS {y : Matrix n n ℂ} (hy : y.IsHermitian) : S y = y :=
      hy.isSelfAdjoint.coe_selfAdjointPart_apply ℝ
    have h1 (y : Matrix n n ℂ) : ∫⁻ ω, ENNReal.ofReal (trExp (H + S y + X a ω)) ∂P ≤
        ENNReal.ofReal (trExp (H + G a + S y)) := by
      have hHy := hH.add (selfAdjointPart ℝ y).property
      have hi : Integrable (fun ω ↦ trExp (H + S y + X a ω)) P := integrable_comp_of_norm_le
        (continuous_trExp.comp (continuous_const.add continuous_id)) (hXm a) (hL a)
      rw [← ofReal_integral_eq_lintegral_ofReal hi
        ((hXH a).mono fun ω h ↦ trExp_nonneg (hHy.add h))]
      refine ENNReal.ofReal_le_ofReal ((integral_trExp_add_le hHy (hXm a) (hXH a) (hL a)).trans ?_)
      rw [add_right_comm H (G a)]
      exact trExp_mono (hHy.add (cfc_predicate Real.log _)) (hHy.add (hG a))
        (add_le_add_right (hXG a) _)
    calc ∫⁻ ω, ENNReal.ofReal (trExp (H + ∑ i ∈ insert a s, X i ω)) ∂P
        = ∫⁻ ω, ENNReal.ofReal (trExp (H + S (∑ i ∈ s, X i ω) + X a ω)) ∂P := by
          refine lintegral_congr_ae (hSH.mono fun ω h ↦ ?_)
          simp only
          rw [hS h, sum_insert ha, add_comm (X a ω), add_assoc]
      _ ≤ ∫⁻ ω, ENNReal.ofReal (trExp (H + G a + S (∑ i ∈ s, X i ω))) ∂P :=
          hind.lintegral_comp_prodMk_le (hXm a) hSm
            (f := fun x y ↦ ENNReal.ofReal (trExp (H + S y + x)))
            (g := fun y ↦ ENNReal.ofReal (trExp (H + G a + S y)))
            (ENNReal.continuous_ofReal.comp (continuous_trExp.comp ((continuous_const.add
              (hSc.comp continuous_snd)).add continuous_fst))).measurable h1
      _ = ∫⁻ ω, ENNReal.ofReal (trExp (H + G a + ∑ i ∈ s, X i ω)) ∂P :=
          lintegral_congr_ae (hSH.mono fun ω h ↦ by simp only; rw [hS h])
      _ ≤ _ := by
          rw [sum_insert ha, ← add_assoc]
          exact ih _ (hH.add (hG a))

/-! ### Bernstein's bound on the exponential moments -/

/-- The quadratic majorant of the exponential in the Loewner order. -/
private lemma exp_le_one_add_add_smul_sq (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ x ∈ spectrum ℝ A, x ≤ c) (hc3 : c < 3) :
    NormedSpace.exp A ≤ 1 + A + (1 / (2 * (1 - c / 3))) • A ^ 2 := by
  have hs := hA.isSelfAdjoint
  have h1 : 1 + A + (1 / (2 * (1 - c / 3))) • A ^ 2 =
      cfc (fun x : ℝ ↦ 1 + x + 1 / (2 * (1 - c / 3)) * x ^ 2) A := by
    rw [cfc_add A (fun x : ℝ ↦ 1 + x) (fun x ↦ 1 / (2 * (1 - c / 3)) * x ^ 2),
      cfc_add A (fun _ : ℝ ↦ (1 : ℝ)) (fun x ↦ x), cfc_const_one ℝ A, cfc_id' ℝ A,
      cfc_const_mul _ (fun x : ℝ ↦ x ^ 2) A, cfc_pow_id A 2]
  rw [h1, ← cfc_exp_eq hA]
  refine cfc_mono fun x hx ↦ ?_
  have h2 := Real.exp_le_one_add_add_sq_div_of_le
    (hc x hx) hc3
  rwa [div_mul_eq_mul_div, one_mul]

/-- The logarithm of `E exp X` is at most a multiple of `E X ^ 2`. -/
private lemma cfc_log_integral_exp_le [IsProbabilityMeasure P] {X : Ω → Matrix n n ℂ}
    (hX : AEMeasurable X P) (hXH : ∀ᵐ ω ∂P, (X ω).IsHermitian) (hX0 : ∫ ω, X ω ∂P = 0) {R c : ℝ}
    (hR : ∀ᵐ ω ∂P, ‖X ω‖ ≤ R) (hc : ∀ᵐ ω ∂P, ∀ x ∈ spectrum ℝ (X ω), x ≤ c) (hc3 : c < 3) :
    cfc Real.log (∫ ω, NormedSpace.exp (X ω) ∂P) ≤
      (1 / (2 * (1 - c / 3))) • ∫ ω, X ω ^ 2 ∂P := by
  have hi : Integrable X P := integrable_comp_of_norm_le continuous_id hX hR
  have hi2 : Integrable (fun ω ↦ X ω ^ 2) P := integrable_comp_of_norm_le (continuous_pow 2) hX hR
  have hie : Integrable (fun ω ↦ NormedSpace.exp (X ω)) P :=
    integrable_comp_of_norm_le continuous_exp_matrix hX hR
  have hi1 : Integrable (fun ω ↦ 1 + X ω) P := (integrable_const 1).add hi
  have h1 : ∫ ω, (1 + X ω) ∂P = 1 := by
    rw [integral_add (integrable_const 1) hi, hX0]
    simp
  have hlow : 1 ≤ ∫ ω, NormedSpace.exp (X ω) ∂P := by
    rw [← h1]
    refine integral_mono_ae hi1 hie (hXH.mono fun ω h ↦ ?_)
    have h2 : 1 + X ω = cfc (fun x : ℝ ↦ 1 + x) (X ω) := by
      have := h.isSelfAdjoint
      rw [cfc_add (X ω) (fun _ : ℝ ↦ (1 : ℝ)) (fun x ↦ x), cfc_const_one ℝ (X ω), cfc_id' ℝ (X ω)]
    simp only
    rw [h2, ← cfc_exp_eq h]
    exact cfc_mono fun x _ ↦ by linarith [Real.add_one_le_exp x]
  have hup : ∫ ω, NormedSpace.exp (X ω) ∂P ≤ 1 + (1 / (2 * (1 - c / 3))) • ∫ ω, X ω ^ 2 ∂P := by
    have hi3 : Integrable (fun ω ↦ (1 / (2 * (1 - c / 3))) • X ω ^ 2) P :=
      hi2.smul (1 / (2 * (1 - c / 3)))
    rw [← h1, ← integral_smul, ← integral_add hi1 hi3]
    refine integral_mono_ae hie (hi1.add hi3) ?_
    filter_upwards [hXH, hc] with ω h2 h3 using exp_le_one_add_add_smul_sq h2 h3 hc3
  set E := ∫ ω, NormedSpace.exp (X ω) ∂P
  have hE : E.PosDef := by
    have := Matrix.PosDef.one.add_posSemidef (Matrix.le_iff.1 hlow)
    rwa [add_sub_cancel] at this
  have h4 : cfc Real.log E ≤ E - 1 := by
    have hs := hE.1.isSelfAdjoint
    have h5 : E - 1 = cfc (fun x : ℝ ↦ x - 1) E := by
      rw [cfc_sub (fun x : ℝ ↦ x) (fun _ ↦ (1 : ℝ)) E, cfc_const_one ℝ E, cfc_id' ℝ E]
    rw [h5]
    refine cfc_mono (fun x hx ↦ ?_) (Matrix.finite_real_spectrum.continuousOn _)
    rw [hE.1.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact Real.log_le_sub_one_of_pos (hE.eigenvalues_pos i)
  exact h4.trans (sub_le_iff_le_add'.2 hup)

/-! ### Conclusion -/

private lemma spectrum_smul_eq_image (hA : A.IsHermitian) (θ : ℝ) :
    spectrum ℝ (θ • A) = (fun x ↦ θ * x) '' spectrum ℝ A := by
  have := hA.isSelfAdjoint
  rw [← cfc_const_mul_id θ A, cfc_map_spectrum (fun x ↦ θ * x) A]

/-- Markov's inequality for the trace exponential. -/
private lemma mul_measure_exists_le_mem_spectrum_le {S : Ω → Matrix n n ℂ} (hS : AEMeasurable S P)
    (hSH : ∀ᵐ ω ∂P, (S ω).IsHermitian) (t : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ENNReal.ofReal (Real.exp (θ * t)) * P {ω | ∃ x ∈ spectrum ℝ (S ω), t ≤ x} ≤
      ∫⁻ ω, ENNReal.ofReal (trExp (θ • S ω)) ∂P := by
  have h1 : {ω | ∃ x ∈ spectrum ℝ (S ω), t ≤ x} ≤ᵐ[P]
      {ω | ENNReal.ofReal (Real.exp (θ * t)) ≤ ENNReal.ofReal (trExp (θ • S ω))} := by
    filter_upwards [hSH] with ω h ⟨x, hx, htx⟩
    have hx' : θ * x ∈ spectrum ℝ (θ • S ω) := by
      rw [spectrum_smul_eq_image h]
      exact ⟨x, hx, rfl⟩
    exact ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.2 (by gcongr)).trans
      (exp_le_trExp (h.smul (IsSelfAdjoint.all θ)) hx'))
  exact (mul_le_mul_right (measure_mono_ae h1) _).trans (mul_meas_ge_le_lintegral₀
    (continuous_trExp.measurable.comp_aemeasurable (hS.const_smul θ)).ennreal_ofReal _)

/-- The tail bound with a free parameter `θ`. -/
private lemma measureReal_le_card_mul_exp {X : ι → Ω → Matrix n n ℂ} [Fintype ι]
    (hX : iIndepFun X P) (hXm : ∀ i, AEMeasurable (X i) P)
    (hXH : ∀ i, ∀ᵐ ω ∂P, (X i ω).IsHermitian) (hX0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    {R L : ℝ} (hR : ∀ i, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ R)
    (hL : ∀ i, ∀ᵐ ω ∂P, ∀ x ∈ spectrum ℝ (X i ω), x ≤ L) (t : ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθL : θ * L < 3) :
    P.real {ω | ∃ x ∈ spectrum ℝ (∑ i, X i ω), t ≤ x} ≤ Fintype.card n *
      Real.exp (θ ^ 2 / (2 * (1 - θ * L / 3)) * ‖∑ i, ∫ ω, X i ω ^ 2 ∂P‖ - θ * t) := by
  have := hX.isProbabilityMeasure
  set V := ∑ i, ∫ ω, X i ω ^ 2 ∂P with hV
  set k := 1 / (2 * (1 - θ * L / 3)) with hk
  have hk0 : 0 ≤ k := by
    have : 0 < 1 - θ * L / 3 := by linarith
    positivity
  let Y : ι → Ω → Matrix n n ℂ := fun i ω ↦ θ • X i ω
  have hYm (i : ι) : AEMeasurable (Y i) P := (hXm i).const_smul θ
  have hYH (i : ι) : ∀ᵐ ω ∂P, (Y i ω).IsHermitian :=
    (hXH i).mono fun ω h ↦ h.smul (IsSelfAdjoint.all θ)
  have hYL (i : ι) : ∀ᵐ ω ∂P, ∀ x ∈ spectrum ℝ (Y i ω), x ≤ θ * L := by
    filter_upwards [hL i, hXH i] with ω h h0 y hy
    simp only [Y, spectrum_smul_eq_image h0] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact mul_le_mul_of_nonneg_left (h x hx) hθ
  have hYR (i : ι) : ∀ᵐ ω ∂P, ‖Y i ω‖ ≤ θ * R := (hR i).mono fun ω h ↦ by
    rw [norm_smul, Real.norm_of_nonneg hθ]
    gcongr
  have hY : iIndepFun Y P := hX.comp (fun _ A ↦ θ • A) fun _ ↦ measurable_const_smul θ
  let G : ι → Matrix n n ℂ := fun i ↦ k • ∫ ω, Y i ω ^ 2 ∂P
  have hG0 (i : ι) : 0 ≤ G i := smul_nonneg hk0 <| integral_nonneg_of_ae <|
    (hYH i).mono fun ω h ↦ h.isSelfAdjoint.sq_nonneg
  have hGV : ∑ i, G i = (k * θ ^ 2) • V := by
    simp only [G, Y, smul_pow, integral_smul, smul_smul, hV, smul_sum]
  have hGH : (∑ i, G i).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (sum_nonneg fun i _ ↦ hG0 i)).1
  have h1 := lintegral_trExp_add_sum_le hY hYm hYH hYR
    (fun i ↦ (Matrix.nonneg_iff_posSemidef.1 (hG0 i)).1) (fun i ↦ cfc_log_integral_exp_le (hYm i)
      (hYH i) (by simp only [Y]; rw [integral_smul, hX0, smul_zero]) (hYR i) (hYL i) hθL)
      univ 0
      Matrix.isHermitian_zero
  simp only [zero_add] at h1
  have h2 : trExp (∑ i, G i) ≤ Fintype.card n * Real.exp (θ ^ 2 * k * ‖V‖) := by
    refine (trExp_le_card_mul hGH).trans_eq ?_
    rw [hGV, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm k]
  have h3 := mul_measure_exists_le_mem_spectrum_le (S := fun ω ↦ ∑ i, X i ω)
    (univ.aemeasurable_fun_sum fun i _ ↦ hXm i) ((ae_all_iff.2 hXH).mono fun ω h ↦
      isSelfAdjoint_sum _ fun i _ ↦ (h i).isSelfAdjoint) t hθ
  simp only [smul_sum] at h3
  have h5 : P {ω | ∃ x ∈ spectrum ℝ (∑ i, X i ω), t ≤ x} ≤
      ENNReal.ofReal (Fintype.card n * Real.exp (θ ^ 2 * k * ‖V‖) / Real.exp (θ * t)) := by
    rw [ENNReal.ofReal_div_of_pos (Real.exp_pos _), ENNReal.le_div_iff_mul_le
      (.inl (by simp [Real.exp_pos])) (.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h3.trans (h1.trans (ENNReal.ofReal_le_ofReal h2))
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h5).trans_eq ?_
  rw [mul_div_assoc, ← Real.exp_sub, hk]
  ring_nf

/-- **Matrix Bernstein inequality for the largest eigenvalue.** The matrices are bounded,
but the bound `R` for their norms does not enter the estimate; `L` bounds the eigenvalues from above
and may have either sign. For an empty index type both sides vanish. -/
@[blueprint "thm:matrix-bernstein-eigenvalue"
  (title := /-- Matrix Bernstein inequality for the largest eigenvalue -/)
  (statement := /-- Let $X_i$, $i\in s$, be independent random Hermitian complex $n\times n$ matrices with $\mathbb EX_i=0$. Let $\|X_i\|\le R$ almost surely, let the eigenvalues of $X_i$ be at most $L$ almost surely, and $v=\bigl\|\sum_{i\in s}\mathbb EX_i^2\bigr\|$. Then for $t\ge0$ the probability that $\sum_{i\in s}X_i$ has an eigenvalue in $[t,\infty)$ is at most $n\exp\bigl(-\frac{t^2}{2(v+Lt/3)}\bigr)$, whatever the value of $R$. -/)
  (proof := /-- For $\theta\ge0$ Markov's inequality bounds the probability by $e^{-\theta t}\,\mathbb E\operatorname{tr}\exp(\theta\sum_iX_i)$. By \cref{thm:lieb} and Jensen's inequality, $\mathbb E\operatorname{tr}\exp(H+X)\le\operatorname{tr}\exp(H+\log\mathbb Ee^X)$ for Hermitian $H$, where \cref{lem:log-exp} identifies $\log e^X$ with $X$. Freeze all but one of the matrices with \cref{lem:freeze-lintegral-le} and iterate, so that $\mathbb E\operatorname{tr}\exp(\theta\sum_iX_i)\le\operatorname{tr}\exp(\sum_i\log\mathbb Ee^{\theta X_i})$. If $\theta L<3$, \cref{lem:exp-quadratic} and $\log x\le x-1$ give $\log\mathbb Ee^{\theta X_i}\le g(\theta)\mathbb EX_i^2$ with $g(\theta)=\frac{\theta^2}{2(1-\theta L/3)}$. By \cref{lem:trace-exp-mono} the trace is at most $ne^{g(\theta)v}$. Optimise over $\theta$ with \cref{lem:bernstein-exponent}. -/)
  (latexEnv := "theorem")]
theorem iIndepFun.measureReal_exists_le_mem_spectrum_sum_le {X : ι → Ω → Matrix n n ℂ}
    (hX : iIndepFun X P) {s : Finset ι} (hXm : ∀ i ∈ s, AEMeasurable (X i) P)
    (hXH : ∀ i ∈ s, ∀ᵐ ω ∂P, (X i ω).IsHermitian) (hX0 : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0)
    {R L : ℝ} (hR : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ R)
    (hL : ∀ i ∈ s, ∀ᵐ ω ∂P, ∀ x ∈ spectrum ℝ (X i ω), x ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, X i ω), t ≤ x} ≤ Fintype.card n *
      Real.exp (-t ^ 2 / (2 * (‖∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P‖ + L * t / 3))) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [spectrum.of_subsingleton]
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  rw [← div_le_iff₀' hcard]
  refine Real.le_exp_neg_sq_div_of_forall_le_exp_mul_exp (norm_nonneg _) ht fun θ hθ hθL ↦ ?_
  have h := measureReal_le_card_mul_exp (hX.precomp (g := ((↑) : s → ι)) Subtype.val_injective)
    (fun i ↦ hXm i i.property) (fun i ↦ hXH i i.property) (fun i ↦ hX0 i i.property)
    (fun i ↦ hR i i.property)
    (fun i ↦ hL i i.property) t hθ hθL
  have hsum (ω : Ω) : ∑ i : s, X i ω = ∑ i ∈ s, X i ω := sum_coe_sort s fun i ↦ X i ω
  simp only [hsum, sum_coe_sort s fun i ↦ ∫ ω, X i ω ^ 2 ∂P] at h
  rw [div_le_iff₀' hcard, ← Real.exp_add]
  refine h.trans_eq ?_
  congr 2
  ring

/-- **Matrix Bernstein inequality.** The case `t = 0` is excluded because of empty index types. -/
@[blueprint "thm:matrix-bernstein"
  (title := /-- Matrix Bernstein inequality -/)
  (statement := /-- Let $X_i$, $i\in s$, be independent random Hermitian complex $n\times n$ matrices with $\mathbb EX_i=0$ and $\|X_i\|\le L$ almost surely, and $v=\bigl\|\sum_{i\in s}\mathbb EX_i^2\bigr\|$. Then $\mathbb P\bigl(\bigl\|\sum_{i\in s}X_i\bigr\|\ge t\bigr)\le2n\exp\bigl(-\frac{t^2}{2(v+Lt/3)}\bigr)$ for every $t>0$. -/)
  (proof := /-- \cref{thm:matrix-bernstein-eigenvalue} for $X_i$ and for $-X_i$, since the norm of a Hermitian matrix is the largest absolute value of an eigenvalue. -/)
  (latexEnv := "theorem")]
theorem iIndepFun.measureReal_le_l2_opNorm_sum_le {X : ι → Ω → Matrix n n ℂ}
    (hX : iIndepFun X P) {s : Finset ι} (hXm : ∀ i ∈ s, AEMeasurable (X i) P)
    (hXH : ∀ i ∈ s, ∀ᵐ ω ∂P, (X i ω).IsHermitian) (hX0 : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) {L : ℝ}
    (hL : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ L) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤ 2 * Fintype.card n *
      Real.exp (-t ^ 2 / (2 * (‖∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P‖ + L * t / 3))) := by
  have := hX.isProbabilityMeasure
  have h1 := hX.measureReal_exists_le_mem_spectrum_sum_le hXm hXH hX0 hL
    (fun i hi ↦ (hL i hi).mono fun ω h x hx ↦
      (le_abs_self x).trans ((Matrix.abs_le_l2_opNorm_of_mem_spectrum hx).trans h)) ht.le
  have hX' : iIndepFun (fun i ω ↦ -X i ω) P := hX.comp (fun _ A ↦ -A) fun _ ↦ measurable_neg
  have h2 := hX'.measureReal_exists_le_mem_spectrum_sum_le
    (s := s) (L := L) (fun i hi ↦ (hXm i hi).neg) (fun i hi ↦ (hXH i hi).mono fun ω h ↦ h.neg)
    (fun i hi ↦ by simp [integral_neg, hX0 i hi])
    (R := L) (fun i hi ↦ (hL i hi).mono fun ω h ↦ by simpa using h)
    (fun i hi ↦ (hL i hi).mono fun ω h x hx ↦ (le_abs_self x).trans
      ((Matrix.abs_le_l2_opNorm_of_mem_spectrum hx).trans (by simpa using h))) ht.le
  simp only [neg_sq, sum_neg_distrib] at h2
  have h3 : {ω | t ≤ ‖∑ i ∈ s, X i ω‖} ≤ᵐ[P] {ω | ∃ x ∈ spectrum ℝ (∑ i ∈ s, X i ω), t ≤ x} ∪
      {ω | ∃ x ∈ spectrum ℝ (-∑ i ∈ s, X i ω), t ≤ x} := by
    filter_upwards [(Filter.eventually_all_finset s).2 hXH] with ω h hω
    set S := ∑ i ∈ s, X i ω
    have hS : IsSelfAdjoint S := isSelfAdjoint_sum s fun i hi ↦ (h i hi).isSelfAdjoint
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon
    refine (norm_cfc_lt (f := fun x : ℝ ↦ x) (a := S) ht fun x hx ↦ ?_).not_ge
      (by rwa [cfc_id' ℝ S])
    rw [Real.norm_eq_abs, abs_lt]
    refine ⟨?_, hcon.1 x hx⟩
    have := hcon.2 (-x) (by rwa [← spectrum.neg_eq, Set.neg_mem_neg])
    linarith
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h3)).trans
    ((measureReal_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_))
  ring

end ProbabilityTheory

end

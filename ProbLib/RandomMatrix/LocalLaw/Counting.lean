/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import ProbLib.LinearAlgebra.EigenvalueCount
public import ProbLib.LinearAlgebra.Resolvent.Basic
public import ProbLib.Probability.Kernel.Matrix
public import ProbLib.Probability.StochasticDomination.Basic
public import ProbLib.QVE.BulkPoint
public import ProbLib.QVE.Measure
public import ProbLib.QVE.VarianceMatrix
public import ProbLib.RandomMatrix.Model.PrimitiveWignerType
public import ProbLib.RandomMatrix.Spectral.EmpiricalMeasure

import Architect
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import ProbLib.Analysis.PowerScales
import ProbLib.Analysis.Stieltjes.Basic
import ProbLib.Analysis.Stieltjes.VerticalBound
import ProbLib.LinearAlgebra.OperatorNorm
import ProbLib.LinearAlgebra.Resolvent.Measurable
import ProbLib.Probability.Kernel.MatrixReversible
import ProbLib.Probability.StochasticDomination.Integral
import ProbLib.QVE.LinearStability
import ProbLib.RandomMatrix.LocalLaw.Bulk
import ProbLib.RandomMatrix.MomentMethod.NormBound
import ProbLib.RandomMatrix.Spectral.Counting

/-!
# The number of eigenvalues below a point

Let `H` be a Wigner-type matrix of dimension `N`, and let `ρ` be the density of states of its variance
matrix. If the averaged local law holds on the vertical line above the real point `E` with error `K / (N y)` at
height `y`, then the number of eigenvalues of `H` in `(-∞, E]` is `N * ρ (-∞, E] + O(N ^ ε K)`, with
overwhelming probability. Nothing else is assumed about the edges of the spectrum or about gaps in the
support of `ρ`. For a point `E` in the bulk the averaged local law gives `K = 1`.

## Main statements

* `RandomMatrix.stochDominated_abs_eigenvalueCount_sub_of_average`: the counting function from the averaged
  local law.
* `RandomMatrix.stochDominated_abs_eigenvalueCount_sub`: the counting function in the bulk.
* `RandomMatrix.exists_forall_abs_eigenvalueCount_sub_le`: the same for one matrix, with a threshold for
  `N` that is chosen before the matrix and the point.

## References

* [O. Ajanki, L. Erdős, T. Krüger, *Universality for general Wigner-type matrices*]
  [ajanki_erdos_kruger2017]

## Tags

random matrix, eigenvalue counting function, local law
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open QVE (exists_forall_isLinearlyStable_of_isBulkPoint)
open scoped Topology

namespace RandomMatrix

universe u v

/-! ### One matrix -/

section Matrix

variable {n : Type u} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- The first moment of the empirical spectral measure. -/
private theorem integral_abs_sub_empirical_le [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (E : ℝ) : ∫ t, |t - E| ∂hA.empiricalSpectralMeasure ≤ ‖A‖ + |E| := by
  have h : ∀ᵐ t ∂hA.empiricalSpectralMeasure, |t - E| ≤ ‖A‖ + |E| :=
    (hA.ae_empiricalSpectralMeasure_iff).2 fun i ↦
      (abs_sub _ _).trans (add_le_add_left
        (abs_le_l2_opNorm_of_mem_spectrum (hA.eigenvalues_mem_spectrum_real i)) _)
  refine (integral_mono_ae (hA.integrable_empiricalSpectralMeasure _) (integrable_const _)
    h).trans ?_
  simp

variable [MeasurableSpace n] [DiscreteMeasurableSpace n] {s : Matrix n n ℝ} {C : ℝ}

omit [DecidableEq n] in
/-- The first moment of the density of states. -/
private theorem integral_abs_sub_densityOfStates_le [Nonempty n] (h0 : ∀ a b, 0 ≤ s a b)
    (hC : IsFlat s C) (E : ℝ) :
    Integrable (fun t ↦ |t - E|) (densityOfStates s) ∧
    ∫ t, |t - E| ∂densityOfStates s ≤ 2 * √C + |E| := by
  have h1 := densityOfStates_compl_Icc_of_sum_le h0 hC.sum_le
  have h2 : ∀ᵐ t ∂densityOfStates s,
      |t - E| ≤ 2 * √C + |E| := by
    refine measure_mono_null (fun t ht ↦ ?_) h1
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_Icc] at ht ⊢
    intro h
    have := (abs_sub t E).trans (add_le_add_left (abs_le.2 h) _)
    linarith
  have h3 : Integrable (fun t ↦ |t - E|) (densityOfStates s) :=
    .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (2 * √C + |E|)
      (h2.mono fun t ht ↦ by simpa using ht)
  refine ⟨h3, (integral_mono_ae h3 (integrable_const _) h2).trans ?_⟩
  simp

/-- The averaged error of the local law at the point `E + y * I`, multiplied by the dimension. -/
private noncomputable def traceError (s : Matrix n n ℝ) (A : Matrix n n ℂ) (E y : ℝ) : ℝ :=
  Fintype.card n * ‖greenTrace A (E + y * Complex.I) - resolventTransform
    (densityOfStates s) (E + y * Complex.I)‖

private theorem traceError_nonneg (s : Matrix n n ℝ) (A : Matrix n n ℂ) (E y : ℝ) :
    0 ≤ traceError s A E y := by
  unfold traceError
  positivity

/-- The average diagonal error equals the difference of the two Stieltjes transforms. -/
-- leanbrowse: supporting = comparison of traces
@[blueprint "lem:trace-difference-average"
  (title := /-- Trace difference -/)
  (statement := /-- For $\Im z>0$, the difference of \cref{def:green-trace} and the transform of \cref{def:matrix-density-of-states} equals the average diagonal error. -/)
  (proof := /-- Expand the trace and use \cref{thm:density-of-states-transform}. -/)
  (latexEnv := "lemma")]
theorem greenTrace_sub_resolventTransform_eq (s : Matrix n n ℝ)
    (A : Matrix n n ℂ) {z : ℂ} (hz : 0 < z.im) :
    greenTrace A z - resolventTransform (densityOfStates s) z =
      (Fintype.card n : ℂ)⁻¹ * ∑ k, (greenFunction A z k k - QVE.solution s.toKernel 0 z k) := by
  rw [QVE.resolventTransform_densityOfStates measurable_zero _ hz,
    integral_uniformOn_univ, greenTrace, sum_sub_distrib, mul_sub, Complex.real_smul]
  simp [Matrix.trace]

private theorem traceError_eq (s : Matrix n n ℝ) (A : Matrix n n ℂ) (E : ℝ) {y : ℝ}
    (hy : 0 < y) : traceError s A E y = Fintype.card n * ‖(Fintype.card n : ℂ)⁻¹ * ∑ k,
      (greenFunction A (E + y * Complex.I) k k -
        QVE.solution s.toKernel 0 (E + y * Complex.I) k)‖ := by
  rw [traceError, greenTrace_sub_resolventTransform_eq s A (by simpa using hy)]

private theorem traceError_le [Nonempty n] (s : Matrix n n ℝ) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (E : ℝ) {y : ℝ} (hy : 0 < y) :
    traceError s A E y ≤ Fintype.card n * (2 * y⁻¹) := by
  have hz : ((E : ℂ) + y * Complex.I).im = y := by simp
  have h (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      ‖resolventTransform ρ (E + y * Complex.I)‖ ≤ y⁻¹ := by
    simpa [hz, abs_of_pos hy] using norm_resolventTransform_le (μ := ρ)
      (z := E + y * Complex.I) (hz.trans_ne hy.ne')
  rw [traceError, greenTrace_eq_resolventTransform hA (hz.trans_ne hy.ne')]
  gcongr
  linarith [norm_sub_le (resolventTransform hA.empiricalSpectralMeasure (E + y * Complex.I))
    (resolventTransform (densityOfStates s)
      (E + y * Complex.I)), h hA.empiricalSpectralMeasure,
    h (densityOfStates s)]

private theorem measurable_traceError [Nonempty n] {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix n n ℂ} (hH : Measurable H) (s : Matrix n n ℝ) (E : ℝ) :
    Measurable (Function.uncurry fun (y : ℝ) (ω : Ω) ↦ traceError s (H ω) E y) := by
  have hz : Measurable fun p : ℝ × Ω ↦ (E : ℂ) + p.1 * Complex.I := by fun_prop
  have h1 : Measurable fun p : ℝ × Ω ↦ greenTrace (H p.2) (E + p.1 * Complex.I) := by
    have h := (hH.comp measurable_snd).greenFunction hz
    unfold greenTrace Matrix.trace
    exact (Finset.measurable_sum _ fun k _ ↦ h.eval_matrix).const_mul _
  have h2 (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      Measurable fun p : ℝ × Ω ↦ resolventTransform ρ (E + p.1 * Complex.I) := by
    simp only [resolventTransform_eq_integral_inv]
    exact (Measurable.stronglyMeasurable (f := fun q : (ℝ × Ω) × ℝ ↦
      ((q.2 : ℂ) - (E + q.1.1 * Complex.I))⁻¹) (by fun_prop)).integral_prod_right.measurable
  exact (h1.sub (h2 _)).norm.const_mul _

open scoped Matrix.Norms.L2Operator in
/-- The counting function for one matrix. -/
private theorem abs_eigenvalueCount_sub_le [Nonempty n] (h0 : ∀ a b, 0 ≤ s a b) (hC : IsFlat s C)
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {E η T Φ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hT : 1 ≤ T)
    (hΦ : ∀ y ∈ Set.Icc η 1, ∀ a, ‖QVE.solution s.toKernel 0 (E + y * Complex.I) a‖ ≤ Φ) :
    |(hA.eigenvalueCount (Set.Iic E) : ℝ) - Fintype.card n *
      (densityOfStates s).real (Set.Iic E)| ≤
    10 * (Fintype.card n * η * (Φ * (1 + Real.log η⁻¹) + 1) + η * traceError s A E η +
      (∫ y in Set.Ioc η T, traceError s A E y) +
      Fintype.card n * T⁻¹ * (‖A‖ + 2 * √C + 2 * |E|)) := by
  set ρ := densityOfStates s
  have hηT := hη1.trans hT
  obtain ⟨h1, h2⟩ := integral_abs_sub_densityOfStates_le h0 hC E
  have h3 : ∀ y ∈ Set.Icc η 1, (resolventTransform ρ (E + y * Complex.I)).im ≤ Φ := fun y hy ↦ by
    have hy0 := hη.trans_le hy.1
    rw [QVE.resolventTransform_densityOfStates measurable_zero _ (by simpa using hy0)]
    refine (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans ?_)
    simpa using norm_integral_le_of_norm_le_const (μ := uniformOn (Set.univ : Set n))
      (.of_forall (hΦ y hy))
  have h4 := abs_measureReal_Iic_sub_le_of_vertical (μ := hA.empiricalSpectralMeasure) (ν := ρ)
    hη hη1 hT (hA.integrable_empiricalSpectralMeasure _) h1 h3
  have h5 {y : ℝ} (hy : 0 < y) : traceError s A E y = Fintype.card n *
      ‖resolventTransform hA.empiricalSpectralMeasure (E + y * Complex.I) -
        resolventTransform ρ (E + y * Complex.I)‖ := by
    rw [traceError, greenTrace_eq_resolventTransform hA (by simpa using hy.ne')]
  have h6 : ∫ y in Set.Ioc η T, traceError s A E y = Fintype.card n *
      ∫ y in η..T, ‖resolventTransform hA.empiricalSpectralMeasure (E + y * Complex.I) -
        resolventTransform ρ (E + y * Complex.I)‖ := by
    rw [intervalIntegral.integral_of_le hηT, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ h5 (hη.trans hy.1)
  have h7 := integral_abs_sub_empirical_le hA E
  rw [hA.eigenvalueCount_eq_card_mul_measureReal, ← mul_sub, abs_mul, Nat.abs_cast, h6, h5 hη]
  refine (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans ?_
  have h8 := mul_le_mul_of_nonneg_left (add_le_add h7 h2)
    (by positivity : 0 ≤ (Fintype.card n : ℝ) * T⁻¹)
  linarith

end Matrix

/-! ### Families -/

section Family

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {E : ι → ℝ}
  {C γ Φ B : ℝ} {μ : ℕ → ℝ} {K : ι → ℝ}

variable (hW : ∀ i, IsWignerType (H i) (P i)) (hC : ∀ i, IsFlat (varianceMatrix (H i) (P i)) C)
  (hμ : ∀ i, HasRelativeMomentBounds (H i) (P i) μ) (hne : ∀ i, Nonempty (n i))
  (hK : ∀ i, 1 ≤ K i)

include hne in
/-- The averaged local law on the vertical line. -/
private theorem stochDominated_traceError
    (hlaw : ∀ γ : ℝ, 0 < γ →
      StochDominated (fun q : Σ i, {y : ℝ // (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ y} ↦ P q.1)
        (fun q ↦ Fintype.card (n q.1))
        (fun q ω ↦ ‖(Fintype.card (n q.1) : ℂ)⁻¹ * ∑ k,
          (greenFunction (H q.1 ω) ((E q.1 : ℂ) + (q.2 : ℝ) * Complex.I) k k -
            QVE.solution (varianceMatrix (H q.1) (P q.1)).toKernel 0
              ((E q.1 : ℂ) + (q.2 : ℝ) * Complex.I) k)‖)
        fun q _ ↦ K q.1 * (Fintype.card (n q.1) * (q.2 : ℝ))⁻¹)
    (hγ : 0 < γ) {S : ι → Set ℝ}
    (hS : ∀ i, ∀ y ∈ S i, (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ y) :
    StochDominated (fun q : Σ i, S i ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ traceError (varianceMatrix (H q.1) (P q.1)) (H q.1 ω) (E q.1) q.2)
      fun q _ ↦ K q.1 * |(q.2 : ℝ)|⁻¹ := by
  have h := (hlaw γ hγ).comp fun q : Σ i, S i ↦
    (⟨q.1, q.2, hS q.1 q.2 q.2.property⟩ : Σ i, {y : ℝ // (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ y})
  refine fun ε hε ↦ (h ε hε).mono fun q ω hω ↦ ?_
  have := hne q.1
  have hN : (0 : ℝ) < Fintype.card (n q.1) := by exact_mod_cast Fintype.card_pos
  have hy : (0 : ℝ) < q.2 := (Real.rpow_pos_of_pos hN _).trans_le (hS q.1 q.2 q.2.property)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [traceError_eq _ _ _ hy, abs_of_pos hy]
  refine (mul_le_mul_of_nonneg_left hω hN.le).trans_eq ?_
  field_simp

private theorem setIntegral_abs_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun y : ℝ ↦ |y|⁻¹) (Set.Ioc a b) ∧
      ∫ y in Set.Ioc a b, |y|⁻¹ = Real.log (b / a) := by
  constructor
  · refine (ContinuousOn.integrableOn_Icc (ContinuousOn.inv₀ (by fun_prop) fun y hy ↦ ?_)).mono_set
      Set.Ioc_subset_Icc_self
    exact abs_ne_zero.2 (ha.trans_le hy.1).ne'
  · rw [← integral_inv_of_pos ha (ha.trans_le hab), intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
      simp only [abs_of_pos (ha.trans hy.1)]

private theorem rpow_neg_one_add_bounds {N : ℝ} (hN : 1 ≤ N) (hγ : 0 < γ) (hγ1 : γ < 1) :
    0 < N ^ (-1 + γ) ∧ N ^ (-1 + γ) ≤ 1 ∧ N * N ^ (-1 + γ) = N ^ γ ∧
      (N ^ (-1 + γ))⁻¹ ≤ N ∧ N ≤ N ^ 2 / N ^ (-1 + γ) ∧ N ^ 2 / N ^ (-1 + γ) ≤ N ^ 3 := by
  have h0 : 0 < N := by linarith
  have h1 : 0 < N ^ (-1 + γ) := Real.rpow_pos_of_pos h0 _
  have h2 : N ^ (-1 + γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith)
  have h3 : N⁻¹ ≤ N ^ (-1 + γ) := Real.inv_le_of_rpow_neg_one_add_le hN hγ.le le_rfl
  refine ⟨h1, h2, ?_, inv_le_of_inv_le₀ h0 h3, ?_, ?_⟩
  · rw [Real.rpow_add h0, Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]
  · rw [le_div_iff₀ h1]
    nlinarith
  · rw [div_eq_mul_inv]
    nlinarith [inv_le_of_inv_le₀ h0 h3, sq_nonneg N]

include hW hne hK in
/-- The error of the averaged local law, integrated over the vertical line. -/
private theorem stochDominated_setIntegral_traceError (hγ : 0 < γ) (hγ1 : γ < 1)
    (h : StochDominated (fun q : Σ i, Set.Ioc ((Fintype.card (n i) : ℝ) ^ (-1 + γ))
        ((Fintype.card (n i) : ℝ) ^ 2) ↦ P q.1) (fun q ↦ Fintype.card (n q.1))
      (fun q ω ↦ traceError (varianceMatrix (H q.1) (P q.1)) (H q.1 ω) (E q.1) q.2)
      fun q _ ↦ K q.1 * |(q.2 : ℝ)|⁻¹) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ ∫ y in
          Set.Ioc ((Fintype.card (n i) : ℝ) ^ (-1 + γ)) ((Fintype.card (n i) : ℝ) ^ 2),
        traceError (varianceMatrix (H i) (P i)) (H i ω) (E i) y)
      fun i _ ↦ ∫ y in Set.Ioc ((Fintype.card (n i) : ℝ) ^ (-1 + γ)) ((Fintype.card (n i) : ℝ) ^ 2),
        K i * |y|⁻¹ := by
  have (i : ι) := (hW i).isProbabilityMeasure
  have hN (i : ι) : (1 : ℝ) ≤ Fintype.card (n i) := by exact_mod_cast Fintype.card_pos
  have hb (i : ι) := rpow_neg_one_add_bounds (hN i) hγ hγ1
  simp only [forall_and] at hb
  obtain ⟨hpos, hsmall, -, hinv, hratio, -⟩ := hb
  have hab (i : ι) : (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ (Fintype.card (n i) : ℝ) ^ 2 :=
    (hsmall i).trans (one_le_pow₀ (hN i))
  refine StochDominated.setIntegral (C := 3) (c := 0) (fun i ↦ measurableSet_Ioc)
    (fun i ↦ measurable_traceError (Measurable.of_eval_matrix _ (hW i).measurable) _ _)
    (fun i ↦ by fun_prop) (fun i y ω ↦ traceError_nonneg _ _ _ _) (fun i y ↦
      mul_nonneg (zero_le_one.trans (hK i)) (by positivity))
    (fun i ↦ (setIntegral_abs_inv (hpos i) (hab i)).1.const_mul _) (.of_forall fun i ↦ ?_) ?_ ?_ h
  · rw [Real.volume_Ioc]
    refine ENNReal.ofReal_le_ofReal ?_
    norm_cast
    push_cast
    nlinarith [(hpos i), hN i, pow_le_pow_right₀ (hN i) (show 2 ≤ 3 by norm_num)]
  · filter_upwards [eventually_le_size (fun i ↦ Fintype.card (n i)) 2] with i h2 y hy ω
    have hy0 := (hpos i).trans hy.1
    refine (traceError_le _ ((hW i).isHermitian ω) _ hy0).trans ?_
    have h3 : y⁻¹ ≤ Fintype.card (n i) := (inv_anti₀ (hpos i) hy.1.le).trans (hinv i)
    norm_cast
    push_cast
    calc (Fintype.card (n i) : ℝ) * (2 * y⁻¹)
        ≤ Fintype.card (n i) * (Fintype.card (n i) * Fintype.card (n i)) := by gcongr
      _ = _ := by ring
  · filter_upwards [eventually_le_size (fun i ↦ Fintype.card (n i)) (Real.exp 1)] with i h2
    rw [integral_const_mul, (setIntegral_abs_inv (hpos i) (hab i)).2, neg_zero, Real.rpow_zero]
    refine one_le_mul_of_one_le_of_one_le (hK i) ?_
    rw [Real.le_log_iff_exp_le (div_pos (by nlinarith [hN i]) (hpos i))]
    exact h2.trans (hratio i)

/-- The arithmetic at the end of the proof. -/
private theorem counting_bound_le {N Φ B L x J M : ℝ} (hN : 1 ≤ N) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hΦ : 0 ≤ Φ) (hB : 0 ≤ B) (hL : L = Real.log (N ^ 2 / N ^ (-1 + γ)))
    (hx : x ≤ N ^ γ * (N ^ (-1 + γ))⁻¹) (hJ : J ≤ N ^ γ * L) (hM : M ≤ N) :
    10 * (N * N ^ (-1 + γ) * (Φ * (1 + Real.log (N ^ (-1 + γ))⁻¹) + 1) + N ^ (-1 + γ) * x + J +
      N * (N ^ 2)⁻¹ * (M + B)) ≤ 10 * ((Φ + 1) * (1 + 3 / γ) + 2 + B) * N ^ (2 * γ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := rpow_neg_one_add_bounds hN hγ hγ1
  have h0 : 0 < N := by linarith
  have hNγ : 1 ≤ N ^ γ := Real.one_le_rpow hN hγ.le
  have hlog : Real.log N ≤ N ^ γ / γ := Real.log_le_rpow_div h0.le hγ
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN
  have hL1 : L ≤ 3 / γ * N ^ γ := by
    rw [hL]
    refine (Real.log_le_log (h0.trans_le h5) h6).trans ?_
    rw [Real.log_pow]
    push_cast
    linarith [show 3 / γ * N ^ γ = 3 * (N ^ γ / γ) by ring]
  have hl : Real.log (N ^ (-1 + γ))⁻¹ ≤ 3 / γ * N ^ γ := by
    refine (Real.log_le_log (inv_pos.2 h1) h4).trans ?_
    have : 0 ≤ N ^ γ / γ := by positivity
    linarith [show 3 / γ * N ^ γ = 3 * (N ^ γ / γ) by ring]
  have h7 : N ^ (2 * γ) = N ^ γ * N ^ γ := by rw [two_mul, Real.rpow_add h0]
  have e1 : N * (N ^ 2)⁻¹ * (M + B) ≤ 1 + B := by
    have : N * (N ^ 2)⁻¹ = N⁻¹ := by field_simp
    rw [this, inv_mul_le_iff₀ h0]
    nlinarith
  have e2 : N ^ (-1 + γ) * x ≤ N ^ γ := by
    refine (mul_le_mul_of_nonneg_left hx h1.le).trans_eq ?_
    field_simp
  have e3 : N * N ^ (-1 + γ) * (Φ * (1 + Real.log (N ^ (-1 + γ))⁻¹) + 1) ≤
      N ^ γ * (Φ * (1 + 3 / γ * N ^ γ) + 1) := by
    rw [h3]
    gcongr
  have e4 : J ≤ N ^ γ * (3 / γ * N ^ γ) := hJ.trans (by gcongr)
  rw [h7]
  have f1 : N ^ γ ≤ N ^ γ * N ^ γ := by nlinarith
  have f2 := mul_le_mul_of_nonneg_left f1 hΦ
  have f3 : 1 ≤ N ^ γ * N ^ γ := by nlinarith
  have f4 := mul_le_mul_of_nonneg_left f3 hB
  linarith

/-- The same with a factor `K ≥ 1` in the bounds of the errors. -/
private theorem counting_bound_mul_le {N Φ B L x J M K : ℝ} (hN : 1 ≤ N) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hK : 1 ≤ K) (hΦ : 0 ≤ Φ) (hB : 0 ≤ B) (hL : L = Real.log (N ^ 2 / N ^ (-1 + γ)))
    (hx : x ≤ N ^ γ * (K * (N ^ (-1 + γ))⁻¹)) (hJ : J ≤ N ^ γ * (K * L))
    (hM : M ≤ N) (hM0 : 0 ≤ M) :
    10 * (N * N ^ (-1 + γ) * (Φ * (1 + Real.log (N ^ (-1 + γ))⁻¹) + 1) + N ^ (-1 + γ) * x + J +
      N * (N ^ 2)⁻¹ * (M + B)) ≤ 10 * ((Φ + 1) * (1 + 3 / γ) + 2 + B) * N ^ (2 * γ) * K := by
  have hK0 : 0 < K := by linarith
  obtain ⟨h1, h2, -⟩ := rpow_neg_one_add_bounds hN hγ hγ1
  have h := counting_bound_le (x := x / K) (J := J / K) hN hγ hγ1 hΦ hB hL
    ((div_le_iff₀ hK0).2 (hx.trans_eq (by ring))) ((div_le_iff₀ hK0).2 (hJ.trans_eq (by ring))) hM
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hK0.le)
  have hl : 0 ≤ Real.log (N ^ (-1 + γ))⁻¹ := Real.log_nonneg ((one_le_inv₀ h1).2 h2)
  have e1 : 0 ≤ N * N ^ (-1 + γ) * (Φ * (1 + Real.log (N ^ (-1 + γ))⁻¹) + 1) := by positivity
  have e2 : 0 ≤ N * (N ^ 2)⁻¹ * (M + B) := by positivity
  have e3 : N ^ (-1 + γ) * (x / K) * K = N ^ (-1 + γ) * x := by field_simp
  have e4 : J / K * K = J := by field_simp
  nlinarith [le_mul_of_one_le_right e1 hK, le_mul_of_one_le_right e2 hK]

open scoped Matrix.Norms.L2Operator in
include hC hμ hne hK in
/-- **From the averaged local law on a vertical line to the number of eigenvalues.** Let `E` be a real point
such that the solution of the quadratic vector equation is bounded at `E + i y` for `y ≤ 1`, and suppose that
the average of `G k k - m k` at `E + i y` is stochastically dominated by `K / (N y)` for all `y ≥ N ^ (-1 + γ)`
and every `γ > 0`, where `K ≥ 1` does not depend on `y`. Then the number of eigenvalues in `(-∞, E]` is
`N * ρ (-∞, E]` up to an error that is stochastically dominated by `K`. -/
@[blueprint "thm:counting-of-average"
  (title := /-- The number of eigenvalues from the local law on a vertical line -/)
  (statement := /-- Consider a family of Wigner-type matrices $H$ of dimension $N\ge1$, \cref{def:wigner-type}, with relative moment bounds $\mu$, \cref{def:relative-moment-bounds}, whose variance matrices are flat with constant $C$, \cref{def:flat}. Let $E\in\mathbb R$ with $|E|\le B$ be such that the solution $m$ of \cref{def:qve-the-solution} satisfies $|m_k(E+iy)|\le\Phi$ for $0<y\le1$, and let $K\ge1$. Suppose that for every $\gamma>0$, $\bigl|\frac1N\sum_k(G_{kk}-m_k)(E+iy)\bigr|\prec\frac K{Ny}$, uniformly in the family and in $y\ge N^{-1+\gamma}$, \cref{def:stoch-dominated}. Then $\bigl|\#\{l:\lambda_l\le E\}-N\rho((-\infty,E])\bigr|\prec K$, where $\rho$ is the density of states of the variance matrix, \cref{def:matrix-density-of-states}. -/)
  (proof := /-- Let $0<\gamma<1$, $\eta=N^{-1+\gamma}$, $T=N^2$ and $D(y)=|\frac1N\operatorname{tr}G(E+iy)-m_\rho(E+iy)|$, so that $ND(y)\prec\frac Ky$ uniformly in $y\ge\eta$. Since $D$ is jointly measurable in $y$ and the sample, \cref{thm:green-measurable}, \cref{lem:stoch-dominated-parameter-integral} applies and $N\int_\eta^TD(y)\,dy\prec K\int_\eta^T\frac{dy}y\le3K\log N$. Now use \cref{thm:distribution-function-vertical} for the empirical spectral measure, whose transform is $\frac1N\operatorname{tr}G$ by \cref{lem:green-trace-stieltjes} and which counts eigenvalues by \cref{lem:eigenvalue-count-measure}, and for $\rho$, whose transform is the average of the solution by \cref{thm:density-of-states-transform}. The solution is bounded on $[\eta,1]$, so the first term is $O(N^\gamma\log N)$. The first moments are at most $\|H\|+|E|\le N$, up to a constant, by \cref{cor:norm-small-power-overwhelming}, and $\rho$ has bounded support by \cref{cor:density-of-states-support}. The error is at most $N^{2\gamma}K$ times a constant, and $\gamma$ is arbitrary. -/)
  (latexEnv := "theorem")]
theorem stochDominated_abs_eigenvalueCount_sub_of_average
    (hlaw : ∀ γ : ℝ, 0 < γ →
      StochDominated (fun q : Σ i, {y : ℝ // (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ y} ↦ P q.1)
        (fun q ↦ Fintype.card (n q.1))
        (fun q ω ↦ ‖(Fintype.card (n q.1) : ℂ)⁻¹ * ∑ k,
          (greenFunction (H q.1 ω) ((E q.1 : ℂ) + (q.2 : ℝ) * Complex.I) k k -
            QVE.solution (varianceMatrix (H q.1) (P q.1)).toKernel 0
              ((E q.1 : ℂ) + (q.2 : ℝ) * Complex.I) k)‖)
        fun q _ ↦ K q.1 * (Fintype.card (n q.1) * (q.2 : ℝ))⁻¹)
    (hΦ : ∀ i, ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∀ a, ‖QVE.solution (varianceMatrix (H i) (P i)).toKernel 0
      (E i + y * Complex.I) a‖ ≤ Φ) (hE : ∀ i, |E i| ≤ B) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ |(((hW i).isHermitian ω).eigenvalueCount (Set.Iic (E i)) : ℝ) -
        Fintype.card (n i) * (densityOfStates (varianceMatrix (H i) (P i))).real (Set.Iic (E i))|)
          fun i _ ↦ K i := by
  intro ε hε
  obtain ⟨γ, hγ, hγε, hγ1⟩ : ∃ γ : ℝ, 0 < γ ∧ 2 * γ < ε ∧ γ < 1 :=
    ⟨min ε 1 / 4, by positivity, by linarith [min_le_left ε 1, lt_min hε one_pos],
      by linarith [min_le_right ε 1]⟩
  have h1 := ((stochDominated_traceError (S := fun i ↦ {(Fintype.card (n i) : ℝ) ^ (-1 + γ)})
    hne hlaw hγ (by simp)) γ hγ).comp fun i ↦ (⟨i, _, rfl⟩ : Σ i, _)
  have h2 := stochDominated_setIntegral_traceError hW hne hK hγ hγ1
    (stochDominated_traceError hne hlaw hγ fun i y hy ↦ hy.1.le) γ hγ
  have h3 := overwhelminglyLikely_norm_le_rpow hW hC hμ one_pos
  refine ((h1.inter h2).inter h3).mono_eventually ?_
  filter_upwards [eventually_const_mul_rpow_le (fun i ↦ Fintype.card (n i))
    (10 * ((|Φ| + 1) * (1 + 3 / γ) + 2 + (2 * √C + 2 * |B|))) hγε] with i hi ω ⟨⟨ω1, ω2⟩, ω3⟩
  have := hne i
  have hN : (1 : ℝ) ≤ Fintype.card (n i) := by exact_mod_cast Fintype.card_pos
  obtain ⟨b1, b2, -⟩ := rpow_neg_one_add_bounds hN hγ hγ1
  have hT : (1 : ℝ) ≤ (Fintype.card (n i) : ℝ) ^ 2 := one_le_pow₀ hN
  have hb := abs_eigenvalueCount_sub_le (E := E i) (Φ := |Φ|) (varianceMatrix_nonneg (H i) (P i))
    (hC i) ((hW i).isHermitian ω) b1 b2 hT fun y hy a ↦
      (hΦ i y ⟨b1.trans_le hy.1, hy.2⟩ a).trans (le_abs_self Φ)
  simp only [Set.mem_ofPred_eq, Real.rpow_one] at ω1 ω2 ω3
  rw [integral_const_mul, (setIntegral_abs_inv b1 (b2.trans hT)).2] at ω2
  rw [abs_of_pos b1] at ω1
  have hc := counting_bound_mul_le hN hγ hγ1 (hK i) (abs_nonneg Φ)
    (by positivity : 0 ≤ 2 * √C + 2 * |B|) rfl ω1 ω2 ω3 (norm_nonneg _)
  rw [Set.mem_ofPred_eq]
  refine (hb.trans (le_trans ?_ hc)).trans
    (mul_le_mul_of_nonneg_right hi (zero_le_one.trans (hK i)))
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by norm_num)
  linarith [(hE i).trans (le_abs_self B)]

end Family

/-! ### The bulk -/

section Bulk

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {n : ι → Type u} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, MeasurableSpace (n i)]
  [∀ i, DiscreteMeasurableSpace (n i)] {H : ∀ i, Ω i → Matrix (n i) (n i) ℂ} {E : ι → ℝ}
  {C p r δ : ℝ} {L : ℕ} {μ : ℕ → ℝ}

/-- **The number of eigenvalues below a point in the bulk.** Let `H` be Wigner-type matrices of
dimension `N` with flat and uniformly primitive variance matrices and uniform relative moment bounds, and
let `E` be a point of the bulk. Then the number of eigenvalues of `H` in `(-∞, E]` is `N * ρ (-∞, E]` up to
an error `N ^ ε`, where `ρ` is the density of states of the variance matrix. The bound is uniform in the
family, hence in the matrix and in `E`. -/
@[blueprint "thm:counting-bulk"
  (title := /-- The number of eigenvalues below a point in the bulk -/)
  (statement := /-- Consider a family of random matrices $H$ of dimension $N$ that satisfy \cref{def:primitive-wigner-type} with the same constants $C,p,L,\mu$, let $r,\delta>0$, and let $E\in\mathbb R$ be in the bulk with constants $r,\delta,L$ for the variance matrix, \cref{def:qve-bulk-point}. Let $\rho$ be the density of states of the variance matrix, \cref{def:matrix-density-of-states}. Then $\bigl|\#\{l:\lambda_l\le E\}-N\rho((-\infty,E])\bigr|\prec1$, uniformly in $H$ and $E$, \cref{def:stoch-dominated}. -/)
  (proof := /-- Apply \cref{thm:counting-of-average} with $K=1$. The averaged law is \cref{thm:local-law-bulk-averaged} with weights one, the solution is bounded by \cref{prop:bulk-stability-matrix}, and $E$ is bounded by \cref{lem:bulk-energy-bound}. -/)
  (latexEnv := "theorem")]
theorem stochDominated_abs_eigenvalueCount_sub
    (hH : ∀ i, IsPrimitiveWignerType (H i) (P i) C p L μ) (hr : 0 < r) (hδ : 0 < δ)
    (hbulk : ∀ i, QVE.IsBulkPoint (varianceMatrix (H i) (P i)) r δ L (E i)) :
    StochDominated P (fun i ↦ Fintype.card (n i))
      (fun i ω ↦ |(((hH i).isWignerType.isHermitian ω).eigenvalueCount (Set.Iic (E i)) : ℝ) -
        Fintype.card (n i) * (densityOfStates (varianceMatrix (H i) (P i))).real (Set.Iic (E i))|)
          fun _ _ ↦ 1 := by
  obtain ⟨Φ, R, _, _, _, _, hst⟩ := exists_forall_isLinearlyStable_of_isBulkPoint.{u} C p L hr hδ
  refine stochDominated_abs_eigenvalueCount_sub_of_average (Φ := Φ) (B := 2 * √C) (K := fun _ ↦ 1)
    (fun i ↦ (hH i).isWignerType) (fun i ↦ (hH i).isFlat) (fun i ↦ (hH i).moments)
    (fun i ↦ (hbulk i).nonempty hr) (fun _ ↦ le_rfl) (fun γ hγ ↦ ?_) (fun i y hy a ↦ ?_) fun i ↦ ?_
  · have h := stochDominated_norm_average_sub_solution_of_bulk
      (ι := Σ i, {y : ℝ // (Fintype.card (n i) : ℝ) ^ (-1 + γ) ≤ y}) (P := fun q ↦ P q.1)
      (n := fun q ↦ n q.1) (H := fun q ↦ H q.1) (z := fun q ↦ E q.1 + (q.2 : ℝ) * Complex.I)
      (fun q ↦ hH q.1) hγ hr hδ (fun q ↦ by simpa using hbulk q.1)
      (fun q ↦ by simpa using q.2.property)
      (w := fun _ _ ↦ 1) (B := 1) (by simp)
    simpa using h
  · exact (hst (z := E i + y * Complex.I) (varianceMatrix_nonneg (H i) (P i))
      (hH i).isUniformlyPrimitive (hH i).isFlat (hH i).isWignerType.varianceMatrix_comm
      (by simpa using hy.1) (by simpa using hy.2) (by simpa using hbulk i)).2.norm_solution_le a
  · exact (hbulk i).abs_le hr (varianceMatrix_nonneg (H i) (P i)) (hH i).isFlat.sum_le

end Bulk

/-- **The counting function in the bulk for one matrix.** Let `H` be a Wigner-type matrix of dimension `N`
with a flat and uniformly primitive variance matrix and relative moment bounds, and let `E` be a point of
the bulk. Then with probability at least `1 - N ^ (-D)` the number of eigenvalues in `(-∞, E]` differs
from `N * ρ (-∞, E]` by at most `N ^ ε`. The threshold `N₀` depends only on the constants. -/
@[blueprint "cor:counting-bulk-matrix"
  (title := /-- The number of eigenvalues below a point in the bulk, one matrix -/)
  (statement := /-- For all $C,p\in\mathbb R$, $L\in\mathbb N$, $r,\delta,\varepsilon,D>0$ and all moment bounds $\mu$ there is $N_0$ with the following property. Let $N\ge N_0$, let $H$ be an $N\times N$ matrix that satisfies \cref{def:primitive-wigner-type} with constants $C,p,L,\mu$, let $\rho$ be the density of states of its variance matrix, and let $E$ be in the bulk with constants $r,\delta,L$, \cref{def:qve-bulk-point}. Then, with probability at least $1-N^{-D}$, $\bigl|\#\{l:\lambda_l\le E\}-N\rho((-\infty,E])\bigr|\le N^\varepsilon$. -/)
  (proof := /-- Apply \cref{thm:counting-bulk} to the family of all such data, \cref{def:primitive-wigner-type-bundled}. -/)
  (latexEnv := "corollary")]
theorem exists_forall_abs_eigenvalueCount_sub_le (C p : ℝ) (L : ℕ) {r δ ε D : ℝ} (hr : 0 < r)
    (hδ : 0 < δ) (hε : 0 < ε) (hD : 0 < D) (μ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ {n : Type u} {Ω : Type v} [Fintype n] [DecidableEq n] [MeasurableSpace n]
      [DiscreteMeasurableSpace n] [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Matrix n n ℂ}
      (hH : IsPrimitiveWignerType H P C p L μ), N₀ ≤ Fintype.card n →
      ∀ {E : ℝ}, QVE.IsBulkPoint (varianceMatrix H P) r δ L E →
      P {ω | |((hH.isWignerType.isHermitian ω).eigenvalueCount (Set.Iic E) : ℝ) -
          Fintype.card n * (densityOfStates (varianceMatrix H P)).real (Set.Iic E)| ≤
            (Fintype.card n : ℝ) ^ ε}ᶜ ≤
        ENNReal.ofReal ((Fintype.card n : ℝ) ^ (-D)) := by
  obtain ⟨N₀, h⟩ := stochDominated_abs_eigenvalueCount_sub
    (ι := Σ d : PrimitiveWignerIndex.{u, v} C p L μ,
      {E : ℝ // QVE.IsBulkPoint (varianceMatrix d.H d.P) r δ L E})
    (P := fun i ↦ i.1.P) (H := fun i ↦ i.1.H) (E := fun i ↦ i.2.val) (fun i ↦ i.1.prop) hr hδ
    (fun i ↦ i.2.property) ε hε D hD
  refine ⟨N₀, fun {n Ω _ _ _ _ _ P H} hH hN {E} hE ↦ ?_⟩
  simpa only [mul_one] using h ⟨⟨n, Ω, P, H, hH⟩, E, hE⟩ hN

end RandomMatrix

end

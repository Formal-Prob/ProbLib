/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Probability.Independence.Basic
public import ProbLib.RandomMatrix.DeterministicEquivalent.Basic

import Architect
import Mathlib.Tactic.Positivity
import ProbLib.Analysis.DifferenceQuotient
import ProbLib.Probability.Concentration.Freezing

/-!
# Products and derivatives of deterministic equivalents

The relation `RandomMatrix.AsymptoticallyEquivalentInProb` is linear and compatible with
multiplication by deterministic matrices. This file contains the two rules that need additional
hypotheses.

* Products. If `A` and `B` are independent and bounded, then the equivalent of `A X B` is the
  product of the equivalents, for deterministic `X`. Without independence this is false, even for
  `Aᴴ A`: a matrix with a single entry `1` at a random position of the first column is equivalent to
  zero, but its square `Aᴴ A` is deterministic and not zero. A resolvent is not independent of
  itself, and the equivalent of `G X G` contains a correction, see
  `RandomMatrix.asymptoticallyEquivalentInProb_inv_mul_mul_inv`.
* Derivatives. If the matrices are bounded holomorphic functions of a complex parameter, then the
  equivalence can be differentiated. The square of a resolvent is a derivative, so that its
  equivalent is the derivative of the equivalent, see
  `RandomMatrix.asymptoticallyEquivalentInProb_greenFunction_mul_self_sampleCovariance`.

## Main statements

* `RandomMatrix.AsymptoticallyEquivalentInProb.mul_mul_of_indepFun`: products of independent
  matrices.
* `RandomMatrix.exists_asymptoticallyEquivalentInProb_not_asymptoticallyEquivalentInProb_mul`: the
  counterexample.
* `RandomMatrix.AsymptoticallyEquivalentInProb.deriv`: differentiation in a parameter.

## Tags

deterministic equivalent, random matrix, resolvent, Schwarz lemma
-/

public section

open Filter Matrix MeasureTheory Metric ProbabilityTheory Topology
open scoped ENNReal Matrix.Norms.L2Operator

namespace RandomMatrix

section Products

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {l : Filter ι} {k m n q : ι → Type*} [∀ i, Fintype (k i)] [∀ i, Fintype (m i)]
  [∀ i, Fintype (n i)] [∀ i, Fintype (q i)] [∀ i, DecidableEq (k i)] [∀ i, DecidableEq (m i)]
  [∀ i, DecidableEq (n i)] [∀ i, DecidableEq (q i)] {𝕜 : Type*} [RCLike 𝕜]

omit [∀ i, DecidableEq (k i)] in
/-- **Products of independent matrices.** If `A i` and `B i` are independent and bounded, then the
deterministic equivalent of `A X B` is the product of the deterministic equivalents. The bound for
`B i` itself is not needed. -/
@[blueprint "thm:asymptotic-equivalent-independent-product"
  (title := /-- Products of independent matrices -/)
  (statement := /-- Let $A\asymp\bar A$ and $B\asymp\bar B$, \cref{def:asymptotic-equivalent}, where $\bar A,\bar B$ are deterministic, $A_i$ and $B_i$ are independent, and $\|A_i\|\le K$, $\|\bar B_i\|\le K$. Let $X_i$ be deterministic with $\|X_i\|\le L$. Then $AXB\asymp\bar AX\bar B$. -/)
  (proof := /-- By \cref{lem:asymptotic-equivalent-mul-right} it suffices that $AX(B-\bar B)\asymp0$. For a fixed value $a$ of $A_i$ the matrix $C_iaX_i$ has trace norm at most $KL$, \cref{lem:trace-norm-mul}. By \cref{prop:asymptotic-equivalent-uniform} the probability that $\operatorname{tr}C_iaX_i(B_i-\bar B_i)$ is large is small uniformly in $a$. Freeze $A_i$, \cref{lem:freeze-measure}. -/)
  (latexEnv := "theorem")]
theorem AsymptoticallyEquivalentInProb.mul_mul_of_indepFun [∀ i, IsProbabilityMeasure (P i)]
    {A : ∀ i, Ω i → Matrix (k i) (m i) 𝕜} {A' : ∀ i, Matrix (k i) (m i) 𝕜}
    {B : ∀ i, Ω i → Matrix (n i) (q i) 𝕜} {B' : ∀ i, Matrix (n i) (q i) 𝕜}
    (hA : AsymptoticallyEquivalentInProb P l A fun i _ ↦ A' i)
    (hB : AsymptoticallyEquivalentInProb P l B fun i _ ↦ B' i)
    (h : ∀ i, IndepFun (A i) (B i) (P i)) (hmA : ∀ i, Measurable (A i))
    (hmB : ∀ i, Measurable (B i)) {K L : ℝ} (hAK : ∀ i ω, ‖A i ω‖ ≤ K) (hBK : ∀ i, ‖B' i‖ ≤ K)
    {X : ∀ i, Matrix (m i) (n i) 𝕜} (hX : ∀ i, ‖X i‖ ≤ L) :
    AsymptoticallyEquivalentInProb P l (fun i ω ↦ A i ω * X i * B i ω)
      fun i _ ↦ A' i * X i * B' i := by
  have h1 : AsymptoticallyEquivalentInProb P l (fun i ω ↦ A i ω * X i * B' i)
      fun i _ ↦ A' i * X i * B' i := by
    simp only [Matrix.mul_assoc]
    exact hA.mul_right (K := L * K) fun i ↦ (l2_opNorm_mul _ _).trans
      (mul_le_mul (hX i) (hBK i) (norm_nonneg _) ((norm_nonneg _).trans (hX i)))
  refine AsymptoticallyEquivalentInProb.trans (B := fun i ω ↦ A i ω * X i * B' i)
    (fun C hC ε hε ↦ ?_) h1
  let c : ℝ := max (K * L) 1
  have hc : 0 < c := lt_max_of_lt_right one_pos
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  filter_upwards [asymptoticallyEquivalentInProb_iff_forall_eventually.1 hB (ε / c) (by positivity)
    δ hδ] with i hi
  have hS : MeasurableSet {p : Matrix (n i) (q i) 𝕜 × Matrix (k i) (m i) 𝕜 |
      ‖p.2‖ ≤ K ∧ ε ≤ ‖(C i * (p.2 * X i * p.1 - p.2 * X i * B' i)).trace‖} := by
    have hn : Measurable fun a : Matrix (k i) (m i) 𝕜 ↦ ‖a‖ := continuous_norm.measurable
    have h2 : MeasurableSet {p : Matrix (n i) (q i) 𝕜 × Matrix (k i) (m i) 𝕜 | ‖p.2‖ ≤ K} :=
      (hn.comp measurable_snd) measurableSet_Iic
    have h3 : Measurable fun p : Matrix (n i) (q i) 𝕜 × Matrix (k i) (m i) 𝕜 ↦
        ‖(C i * (p.2 * X i * p.1 - p.2 * X i * B' i)).trace‖ := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply]
      fun_prop
    exact h2.inter (h3 measurableSet_Ici)
  refine (measure_mono fun ω hω ↦ ?_).trans ((h i).symm.measure_prodMk_mem_le
    (hmB i).aemeasurable (hmA i).aemeasurable hS (c := δ) fun a ↦ ?_)
  · exact ⟨hAK i ω, hω⟩
  · by_cases ha : ‖a‖ ≤ K
    · refine (measure_mono fun ω hω ↦ ?_).trans (hi (((c⁻¹ : ℝ) : 𝕜) • (C i * (a * X i))) ?_)
      · have h2 := hω.2
        rw [Set.mem_ofPred_eq, Matrix.smul_mul, trace_smul, norm_smul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.2 hc), div_eq_inv_mul, Matrix.mul_assoc, Matrix.mul_sub]
        exact mul_le_mul_of_nonneg_left h2 (inv_pos.2 hc).le
      · refine (((hC i).mul_right zero_le_one (a * X i)).smul _).mono ?_
        rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc, one_mul, mul_one]
        exact ((l2_opNorm_mul _ _).trans (mul_le_mul ha (hX i) (norm_nonneg _)
          ((norm_nonneg _).trans ha))).trans (le_max_left _ _)
    · simp [ha]

/-- **Counterexample.** Deterministic equivalents of dependent matrices cannot be multiplied: `A`
and `Aᴴ` may be equivalent to zero while `Aᴴ A` is not. -/
@[blueprint "prop:asymptotic-equivalent-product-false"
  (title := /-- Products of dependent matrices -/)
  (statement := /-- There are random matrices $A_N$ of size $N+1$ with $\|A_N\|\le1$ such that $A\asymp0$ and $A^*\asymp0$, \cref{def:asymptotic-equivalent}, but not $A^*A\asymp0$. -/)
  (proof := /-- Let $A_N=e_ke_0^*$ with $k$ uniform on $\{0,\dots,N\}$. For $C$ of trace norm at most one, $\sum_k|C_{0k}|^2\le1$ by \cref{lem:trace-norm-hs}, so that $\operatorname{tr}CA_N=C_{0k}$ is small with high probability. But $A_N^*A_N=e_0e_0^*$, whose first entry is $1$, \cref{cor:asymptotic-equivalent-entry}. -/)
  (latexEnv := "proposition")]
theorem exists_asymptoticallyEquivalentInProb_not_asymptoticallyEquivalentInProb_mul :
    ∃ (P : ∀ N : ℕ, Measure (Fin (N + 1)))
      (A : ∀ N : ℕ, Fin (N + 1) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ),
      (∀ N, IsProbabilityMeasure (P N)) ∧ (∀ N ω, ‖A N ω‖ ≤ 1) ∧
        AsymptoticallyEquivalentInProb P atTop A (fun _ _ ↦ 0) ∧
        AsymptoticallyEquivalentInProb P atTop (fun N ω ↦ (A N ω)ᴴ) (fun _ _ ↦ 0) ∧
          ¬ AsymptoticallyEquivalentInProb P atTop (fun N ω ↦ (A N ω)ᴴ * A N ω) (fun _ _ ↦ 0) := by
  let P (N : ℕ) : Measure (Fin (N + 1)) := ((N : ℝ≥0∞) + 1)⁻¹ • Measure.count
  let A (N : ℕ) (k : Fin (N + 1)) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := single k 0 1
  have hP (N : ℕ) : IsProbabilityMeasure (P N) := ⟨by
    simp only [P, FunLike.coe_smul, Pi.smul_apply, Measure.count_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin, smul_eq_mul]
    push_cast
    exact ENNReal.inv_mul_cancel (by simp) (by finiteness)⟩
  have hAA (N : ℕ) (k : Fin (N + 1)) : (A N k)ᴴ * A N k = single 0 0 1 := by simp [A]
  have hA : AsymptoticallyEquivalentInProb P atTop A fun _ _ ↦ 0 := fun C hC ε hε ↦ by
    have h1 (N : ℕ) : P N {k | ε ≤ ‖(C N * (A N k - 0)).trace‖} ≤
        ENNReal.ofReal ((ε ^ 2)⁻¹ * ((N : ℝ) + 1)⁻¹) := by
      classical
      have htr (k : Fin (N + 1)) : (C N * (A N k - 0)).trace = C N 0 k := by
        simp [A, Matrix.trace, Matrix.mul_apply, single_apply, ite_and]
      let S : Finset (Fin (N + 1)) := {k | ε ≤ ‖C N 0 k‖}
      have hS : {k | ε ≤ ‖(C N * (A N k - 0)).trace‖} = (S : Set (Fin (N + 1))) := by
        ext k
        rw [Set.mem_ofPred_eq, htr]
        simp [S]
      have h2 : (S.card : ℝ) * ε ^ 2 ≤ 1 := by
        calc (S.card : ℝ) * ε ^ 2 = ∑ _k ∈ S, ε ^ 2 := by simp
          _ ≤ ∑ k ∈ S, ‖C N 0 k‖ ^ 2 := Finset.sum_le_sum fun k hk ↦
              pow_le_pow_left₀ hε.le (Finset.mem_filter.1 hk).2 2
          _ ≤ ∑ k, ‖C N 0 k‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
          _ ≤ ∑ j, ∑ k, ‖C N j k‖ ^ 2 := Finset.single_le_sum
              (f := fun j ↦ ∑ k, ‖C N j k‖ ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ 0)
          _ ≤ 1 := by
            simpa using (Real.sqrt_le_iff.1 ((hC N).sqrt_sum_norm_sq_le zero_le_one)).2
      have h3 : (S.card : ℝ) ≤ (ε ^ 2)⁻¹ := by
        rw [← one_div]
        exact (le_div_iff₀ (by positivity)).2 h2
      rw [hS, FunLike.coe_smul, Pi.smul_apply, Measure.count_apply_finset, smul_eq_mul, mul_comm,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < N + 1 by positivity),
        ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      gcongr
      rw [← ENNReal.ofReal_natCast]
      rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
      exact ENNReal.ofReal_le_ofReal h3
    have h2 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((ε ^ 2)⁻¹ * ((N : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (ε ^ 2)⁻¹
      simpa [one_div] using ENNReal.tendsto_ofReal h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le) h1
  refine ⟨P, A, hP, fun N k ↦ ?_, hA, by simpa using hA.conjTranspose, fun h ↦ ?_⟩
  · refine (l2_opNorm_le_sqrt_sum_norm_sq (A N k)).trans_eq ?_
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [A, hj.symm]) (by simp),
      Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [A, hj.symm]) (by simp)]
    simp [A]
  · have h1 := vanishInProb_const_iff.1 (by simpa [hAA] using h.apply (fun _ ↦ 0) fun _ ↦ 0 :
      VanishInProb P atTop fun _ _ ↦ (1 : ℂ))
    simp at h1

end Products

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A step for which the difference quotient has an error of at most `η`. -/
private theorem norm_deriv_sub_smul_le {f : ℂ → E} {c : ℂ} {r K η : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hf : DifferentiableOn ℂ f (ball c r)) (hK : ∀ w ∈ ball c r, ‖f w‖ ≤ K) :
    ‖deriv f c - ((min (r / 2) (η * r ^ 2 / (4 * |K| + 1)) : ℝ) : ℂ)⁻¹ •
      (f (c + (min (r / 2) (η * r ^ 2 / (4 * |K| + 1)) : ℝ)) - f c)‖ ≤ η := by
  set t : ℝ := min (r / 2) (η * r ^ 2 / (4 * |K| + 1))
  have ht : 0 < t := by positivity
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hz : c + t ∈ ball c r := by
    have : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    simpa [abs_of_pos ht] using this
  have h1 := Complex.norm_sub_sub_smul_deriv_le hf hK hz
  have h2 : deriv f c - (t : ℂ)⁻¹ • (f (c + t) - f c) =
      -((t : ℂ)⁻¹ • (f (c + t) - f c - (c + t - c) • deriv f c)) := by
    rw [add_sub_cancel_left, smul_sub _ (f (c + t) - f c), inv_smul_smul₀ ht', neg_sub]
  have h3 : t * (4 * |K| + 1) ≤ η * r ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  rw [h2, norm_neg, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le,
    inv_mul_le_iff₀ ht]
  refine h1.trans ?_
  rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg ht.le, div_pow, ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self K, mul_le_mul_of_nonneg_left h3 ht.le, mul_pos ht ht,
    mul_nonneg (sub_nonneg.2 (le_abs_self K)) (mul_pos ht ht).le]

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {l : Filter ι} {m n : ι → Type*} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
  [∀ i, DecidableEq (m i)] [∀ i, DecidableEq (n i)]
  {A : ∀ i, Ω i → ℂ → Matrix (m i) (n i) ℂ} {B : ∀ i, Ω i → ℂ → Matrix (m i) (n i) ℂ}

omit [∀ i, DecidableEq (m i)] in
/-- **Differentiation in a parameter.** If two families of bounded holomorphic matrix functions are
equivalent at every point of a disc, then their derivatives at the centre are equivalent. -/
@[blueprint "thm:asymptotic-equivalent-derivative"
  (title := /-- Derivatives -/)
  (statement := /-- Let $A_i(z),B_i(z)$ be random matrices that are holomorphic functions of $z$ in the disc of radius $r$ around $z_0$ with $\|A_i(z)\|,\|B_i(z)\|\le K$. If $A(z)\asymp B(z)$, \cref{def:asymptotic-equivalent}, for every $z$ in the disc, then $A'(z_0)\asymp B'(z_0)$. -/)
  (proof := /-- By \cref{lem:difference-quotient-rate} the derivatives are approximated in norm by difference quotients, uniformly in $i$, and the difference quotients are equivalent by \cref{lem:asymptotic-equivalent-sub,lem:asymptotic-equivalent-smul}. Use \cref{lem:asymptotic-equivalent-approx}. -/)
  (latexEnv := "theorem")]
theorem AsymptoticallyEquivalentInProb.deriv {z₀ : ℂ} {r K : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ ball z₀ r, AsymptoticallyEquivalentInProb P l (fun i ω ↦ A i ω z) fun i ω ↦ B i ω z)
    (hA : ∀ i ω, DifferentiableOn ℂ (A i ω) (ball z₀ r))
    (hB : ∀ i ω, DifferentiableOn ℂ (B i ω) (ball z₀ r))
    (hAK : ∀ i ω, ∀ z ∈ ball z₀ r, ‖A i ω z‖ ≤ K) (hBK : ∀ i ω, ∀ z ∈ ball z₀ r, ‖B i ω z‖ ≤ K) :
    AsymptoticallyEquivalentInProb P l (fun i ω ↦ deriv (A i ω) z₀) fun i ω ↦ deriv (B i ω) z₀ := by
  refine .of_approx fun η hη ↦ ?_
  set t : ℝ := min (r / 2) (η * r ^ 2 / (4 * |K| + 1))
  have ht : 0 < t := by positivity
  have htr : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hz : z₀ + t ∈ ball z₀ r := by simpa [abs_of_pos ht] using htr
  refine ⟨_, _, ((h _ hz).sub (h z₀ (mem_ball_self hr))).smul (c := fun _ ↦ (t : ℂ)⁻¹)
    (K := t⁻¹) fun _ ↦ by simp [abs_of_pos ht], .of_forall fun i ↦ .of_forall fun ω ↦
      ⟨norm_deriv_sub_smul_le hr hη (hA i ω) (hAK i ω),
        norm_deriv_sub_smul_le hr hη (hB i ω) (hBK i ω)⟩⟩

end Derivative

end RandomMatrix

end

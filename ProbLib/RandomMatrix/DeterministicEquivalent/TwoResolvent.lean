/-
Copyright (c) 2026 The ProbLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The ProbLib contributors
-/
module

public import ProbLib.RandomMatrix.DeterministicEquivalent.RidgeScale

import Architect
import ProbLib.LinearAlgebra.Resolvent.Basic

/-!
# Generalized ridge resolvents and the two-resolvent formula

Let `S = N⁻¹ X* X` be a sample covariance matrix with the population covariance matrix `Σ`, let `A`
be positive definite, and `G = (S + A)⁻¹`. The deterministic equivalent of `G` is
`Ḡ = (A + a Σ)⁻¹`, where `a` solves the scalar equation of `RandomMatrix.IsRidgeScale`. The
deterministic equivalent of `G M G` is not `Ḡ M Ḡ`. It is `Ḡ M Ḡ + v Ḡ Σ Ḡ`, where the number `v` is
`RandomMatrix.ridgeVariance`. The second term is the effect of the dependence of the two factors.

The proof uses that `-G M G` is the derivative of `(S + A + t M)⁻¹` at `t = 0`. For fixed `t > 0`
the difference quotients have an equivalent by the first theorem, and they are close to the
derivatives in operator norm, uniformly in the index, so that
`RandomMatrix.AsymptoticallyEquivalentInProb.of_approx` applies.

## Main statements

* `RandomMatrix.asymptoticallyEquivalentInProb_inv_sampleCovariance_add`: the equivalent of
  `(S + A)⁻¹`.
* `RandomMatrix.asymptoticallyEquivalentInProb_inv_mul_mul_inv`: the equivalent of
  `(S + A)⁻¹ M (S + A)⁻¹`.

## References

* [R. Couillet, Z. Liao, *Random Matrix Methods for Machine Learning*][couillet_liao2022],
  section 2.2

## Tags

deterministic equivalent, two-resolvent formula, ridge regression
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

universe u v w

namespace RandomMatrix

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type u} [∀ i, MeasurableSpace (Ω i)]
  {P : ∀ i, Measure (Ω i)} {m : ι → Type v} {n : ι → Type w} [∀ i, Fintype (m i)]
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {X : ∀ i, Ω i → Matrix (m i) (n i) ℂ}
  {Sig A M : ∀ i, Matrix (n i) (n i) ℂ} {a : ι → ℝ} {K κ : ℝ}

/-- **Deterministic equivalent with a general regularization matrix.** For `A i = λ` this is the
resolvent of the sample covariance matrix at `-λ`. -/
@[blueprint "thm:generalized-ridge-equivalent"
  (title := /-- General regularization -/)
  (statement := /-- Let $X_i$ be data matrices with $N_i\to\infty$ rows of length $p_i$, second moment matrices $\Sigma_i\ge0$ and a common constant, \cref{def:sample-matrix}, and $S_i=N_i^{-1}X_i^*X_i$. Let $A_i$ be positive definite with $\|A_i^{-1}\|,\|\Sigma_i\|\le\kappa$, let $p_i\le\kappa N_i$ eventually, and let $a_i$ solve the equation of \cref{def:ridge-scale} for $(A_i,\Sigma_i,N_i)$. Then $(S+A)^{-1}\asymp(A+a\Sigma)^{-1}$ in the sense of \cref{def:asymptotic-equivalent}. -/)
  (proof := /-- Let $T=A^{-1/2}$, \cref{lem:posdef-inverse-root}. The matrix $XT$ is a data matrix by \cref{prop:sample-matrix-mul}, and $(S+A)^{-1}=T(TST+1)^{-1}T$ by \cref{lem:conjugated-inverse}. Apply \cref{thm:sample-covariance-resolvent-equivalent} with $z=-1$, \cref{lem:ridge-scale-companion}, and \cref{thm:asymptotic-equivalent-mul,lem:asymptotic-equivalent-mul-right}. -/)
  (latexEnv := "theorem")]
theorem asymptoticallyEquivalentInProb_inv_sampleCovariance_add (hS : ∀ i, (Sig i).PosSemidef)
    (hX : ∀ i, IsSampleMatrix (X i) (Sig i) K (P i)) (hSκ : ∀ i, ‖Sig i‖ ≤ κ)
    (hφ : ∀ᶠ i in l, (Fintype.card (n i) : ℝ) ≤ κ * Fintype.card (m i))
    (hm : Tendsto (fun i ↦ Fintype.card (m i)) l atTop) (hA : ∀ i, (A i).PosDef)
    (hAκ : ∀ i, ‖(A i)⁻¹‖ ≤ κ) (ha : ∀ i, IsRidgeScale (A i) (Sig i) (Fintype.card (m i)) (a i)) :
    AsymptoticallyEquivalentInProb P l (fun i ω ↦ (sampleCovariance (X i ω) + A i)⁻¹)
      fun i _ ↦ (A i + (a i : ℂ) • Sig i)⁻¹ := by
  choose T hTh hT hTA hTn using fun i ↦ (hA i).exists_mul_self_eq_inv
  have hTκ (i) : ‖T i‖ ≤ √κ := Real.le_sqrt_of_sq_le ((hTn i).trans_le (hAκ i))
  have hS' (i) := (hTh i).posSemidef_mul_mul (hS i)
  have hκ (i : ι) : 0 ≤ κ := (norm_nonneg _).trans (hSκ i)
  have hX' (i) : IsSampleMatrix (fun ω ↦ X i ω * T i) (T i * Sig i * T i) (max K 0 * κ) (P i) := by
    have h1 := ((hX i).mono (le_max_left K 0)).mul_right (le_max_right _ _) (T i)
    rw [(hTh i).eq] at h1
    refine h1.mono (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
    exact (hTn i).trans_le (hAκ i)
  have hSn (i) : ‖T i * Sig i * T i‖ ≤ √κ * κ * √κ := (l2_opNorm_mul _ _).trans
    (mul_le_mul ((l2_opNorm_mul _ _).trans (mul_le_mul (hTκ i) (hSκ i) (norm_nonneg _)
      (Real.sqrt_nonneg _))) (hTκ i) (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (hκ i)))
  have h1 := asymptoticallyEquivalentInProb_greenFunction_sampleCovariance hS' hX' hSn hφ hm
    (Z := {-1}) isCompact_singleton (by simp) (z := fun _ ↦ -1) fun _ ↦ rfl
  have h2 := (h1.mul_left hTκ).mul_right hTκ
  convert h2 using 3 with i ω i ω
  · have h3 : sampleCovariance (X i ω * T i) = T i * sampleCovariance (X i ω) * T i := by
      simp only [sampleCovariance, conjTranspose_mul, (hTh i).eq, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc]
    rw [greenFunction, neg_one_smul, sub_neg_eq_add, h3, add_comm _ (1 : Matrix _ _ ℂ),
      (hA i).mul_inv_one_add_mul_mul (hT i) (hTA i), add_comm]
  · rw [sampleCovarianceResolventEquivalent, neg_neg, inv_one, one_smul,
      ← (ha i).eq_companionTransform (hA i) (hS i) (hTh i) (hT i) (hTA i),
      ← (hA i).mul_inv_one_add_mul_mul (hT i) (hTA i)]
    simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- The difference quotient of the resolvent. -/
private theorem norm_mul_mul_sub_inv_smul_le {n : Type*} [Fintype n] [DecidableEq n]
    {S A M : Matrix n n ℂ} {κ t : ℝ} (hκ : 1 ≤ κ) (hS : S.PosSemidef) (hA : A.PosDef)
    (hM : M.PosSemidef) (hAκ : ‖A⁻¹‖ ≤ κ) (hMκ : ‖M‖ ≤ κ) (ht : 0 < t) :
    ‖(S + A)⁻¹ * M * (S + A)⁻¹ -
      (t : ℂ)⁻¹ • ((S + A)⁻¹ - (S + (A + (t : ℂ) • M))⁻¹)‖ ≤ 39 * κ ^ 29 * t := by
  have hκ0 := zero_le_one.trans hκ
  have hMt : ((t : ℂ) • M).PosSemidef := hM.smul (by exact_mod_cast ht.le)
  have hA' : (A + (t : ℂ) • M).PosDef := hA.add_posSemidef hMt
  have h1 : ‖(S + A)⁻¹‖ ≤ κ := by
    rw [add_comm]
    exact (hA.norm_inv_add_le hS).trans hAκ
  have h2 : ‖(S + (A + (t : ℂ) • M))⁻¹‖ ≤ κ := by
    rw [add_comm]
    exact (hA'.norm_inv_add_le hS).trans ((hA.norm_inv_add_le hMt).trans hAκ)
  have h3 : (S + A)⁻¹ - (S + (A + (t : ℂ) • M))⁻¹ =
      (t : ℂ) • ((S + A)⁻¹ * M * (S + (A + (t : ℂ) • M))⁻¹) := by
    have h4 := iff_of_true (hA.posSemidef_add hS).isUnit (hA'.posSemidef_add hS).isUnit
    rw [Matrix.inv_sub_inv h4,
      ← add_assoc, add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul]
  set G := (S + A)⁻¹
  set G' := (S + (A + (t : ℂ) • M))⁻¹
  have h4 : G * M * G - (t : ℂ)⁻¹ • (G - G') = (t : ℂ) • (G * M * (G * M * G')) := by
    rw [h3, inv_smul_smul₀ (by exact_mod_cast ht.ne'), ← Matrix.mul_sub, h3, Matrix.mul_smul]
  have h5 : ‖G * M‖ ≤ κ * κ :=
    (l2_opNorm_mul _ _).trans (mul_le_mul h1 hMκ (norm_nonneg _) hκ0)
  rw [h4, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ ht.le
  calc _ ≤ κ * κ * (κ * κ * κ) := (l2_opNorm_mul _ _).trans (mul_le_mul h5
        ((l2_opNorm_mul _ _).trans (mul_le_mul h5 h2 (norm_nonneg _) (by positivity)))
        (norm_nonneg _) (by positivity))
    _ = κ ^ 5 := by ring
    _ ≤ κ ^ 29 := pow_le_pow_right₀ hκ (by norm_num)
    _ ≤ _ := by linarith [pow_pos (zero_lt_one.trans_le hκ) 29]

/-- **The two-resolvent formula.** The deterministic equivalent of `G M G` with `G = (S + A)⁻¹` is
`Ḡ M Ḡ + v Ḡ Σ Ḡ`. The case `M = Σ` gives the prediction risk of ridge regression, the case `M = 1`
the estimation risk. -/
@[blueprint "thm:two-resolvent"
  (title := /-- The two-resolvent formula -/)
  (statement := /-- In the situation of \cref{thm:generalized-ridge-equivalent} let $G=(S+A)^{-1}$ and $\bar G=(A+a\Sigma)^{-1}$, and let $M_i$ be positive semidefinite with $\|M_i\|\le\kappa$. Then $GMG\asymp\bar GM\bar G+v_M\,\bar G\Sigma\bar G$ with the numbers $v_M$ of \cref{def:ridge-variance}. -/)
  (proof := /-- Let $G_t=(S+A+tM)^{-1}$. Then $t^{-1}(G-G_t)=GMG_t$ is close to $GMG$ in norm, uniformly in $i$, for small $t$. For fixed $t$ the equivalents of $G$ and $G_t$ are given by \cref{thm:generalized-ridge-equivalent}, where the numbers $a_t$ exist by \cref{thm:ridge-scale-exists}. The difference quotient of the equivalents is close to the right side by \cref{thm:ridge-equivalent-derivative}. Use \cref{lem:asymptotic-equivalent-approx}. -/)
  (latexEnv := "theorem")]
theorem asymptoticallyEquivalentInProb_inv_mul_mul_inv (hS : ∀ i, (Sig i).PosSemidef)
    (hX : ∀ i, IsSampleMatrix (X i) (Sig i) K (P i)) (hSκ : ∀ i, ‖Sig i‖ ≤ κ)
    (hφ : ∀ᶠ i in l, (Fintype.card (n i) : ℝ) ≤ κ * Fintype.card (m i))
    (hm : Tendsto (fun i ↦ Fintype.card (m i)) l atTop) (hA : ∀ i, (A i).PosDef)
    (hAκ : ∀ i, ‖(A i)⁻¹‖ ≤ κ) (ha : ∀ i, IsRidgeScale (A i) (Sig i) (Fintype.card (m i)) (a i))
    (hM : ∀ i, (M i).PosSemidef) (hMκ : ∀ i, ‖M i‖ ≤ κ) :
    AsymptoticallyEquivalentInProb P l
      (fun i ω ↦ (sampleCovariance (X i ω) + A i)⁻¹ * M i * (sampleCovariance (X i ω) + A i)⁻¹)
      fun i _ ↦ (A i + (a i : ℂ) • Sig i)⁻¹ * M i * (A i + (a i : ℂ) • Sig i)⁻¹ +
        ridgeVariance (A i) (Sig i) (M i) (Fintype.card (m i)) (a i) •
          ((A i + (a i : ℂ) • Sig i)⁻¹ * Sig i * (A i + (a i : ℂ) • Sig i)⁻¹) := by
  set κ' := max κ 1
  have hκ' : 1 ≤ κ' := le_max_right _ _
  have hκκ : κ ≤ κ' := le_max_left _ _
  refine .of_approx fun η hη ↦ ?_
  obtain ⟨t, ht, htη⟩ : ∃ t : ℝ, 0 < t ∧ 39 * κ' ^ 29 * t ≤ η :=
    ⟨η / (39 * κ' ^ 29), by positivity, (mul_div_cancel₀ _ (by positivity)).le⟩
  have hA' (i) : (A i + (t : ℂ) • M i).PosDef :=
    (hA i).add_posSemidef ((hM i).smul (by exact_mod_cast ht.le))
  have hAκ' (i) : ‖(A i + (t : ℂ) • M i)⁻¹‖ ≤ κ :=
    ((hA i).norm_inv_add_le ((hM i).smul (by exact_mod_cast ht.le))).trans (hAκ i)
  choose a' ha' using fun i ↦ exists_isRidgeScale (hA' i) (hS i) (Fintype.card (m i))
  refine ⟨_, _,
    ((asymptoticallyEquivalentInProb_inv_sampleCovariance_add hS hX hSκ hφ hm hA hAκ ha).sub
      (asymptoticallyEquivalentInProb_inv_sampleCovariance_add hS hX hSκ hφ hm hA' hAκ' ha')).smul
      (c := fun _ ↦ (t : ℂ)⁻¹) (K := t⁻¹) fun _ ↦ by simp [abs_of_pos ht], ?_⟩
  filter_upwards [hφ] with i hi
  refine .of_forall fun ω ↦ ⟨?_, ?_⟩
  · refine le_trans ?_ htη
    exact norm_mul_mul_sub_inv_smul_le hκ' (posSemidef_sampleCovariance (X i ω)) (hA i) (hM i)
      ((hAκ i).trans hκκ) ((hMκ i).trans hκκ) ht
  · rw [norm_sub_rev]
    exact (norm_inv_smul_inv_sub_inv_sub_le hκ' (hA i) (hS i) (hM i) ((hAκ i).trans hκκ)
      ((hSκ i).trans hκκ) ((hMκ i).trans hκκ) (hi.trans (by gcongr)) ht (ha i) (ha' i) rfl
      rfl).trans htη

end RandomMatrix

end
